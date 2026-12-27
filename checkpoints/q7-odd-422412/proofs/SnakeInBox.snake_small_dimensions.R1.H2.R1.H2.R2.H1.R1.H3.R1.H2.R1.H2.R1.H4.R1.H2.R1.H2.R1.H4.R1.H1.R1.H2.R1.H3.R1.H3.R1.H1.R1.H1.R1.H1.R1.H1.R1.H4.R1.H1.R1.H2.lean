import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15704342592) (lf 548871) (lf 548871)) (lf 133603213615283) (lf 53332287332377) (lf 3359031)) (node (node (lf 936836693155233928) (lf 136355548954736) (lf 936836693155233928) (lf 936836693155233928)) (lf 4362477601) (lf 827491) (lf 3506535)) (node (lf 155037179789330) (lf 120410416455883) (lf 132507057856721) (lf 10200793112)) (node (lf 1400875) (lf 1080978823360118984) (lf 1056863) (lf 14362001443))) (node (node (node (lf 2617368583) (lf 15705071722) (lf 2617368583) (lf 2617368583)) (lf 31339772796951) (lf 1117012018962432152) (lf 3178821)) (node (lf 14161191059) (lf 1646787) (lf 1908841) (lf 3441009)) (node (lf 18144022437905) (lf 7315529805) (lf 1666395090623021106) (lf 1277982)) (node (lf 11879686315) (lf 120410953375891) (lf 3260675) (lf 102266258800686))) (node (node (node (lf 40133852274697) (lf 14362083414) (lf 40133852274697) (lf 40133852274697)) (lf 66524816023577) (lf 53332555817037) (lf 3539279)) (node (lf 47832447000599) (lf 5839052807) (lf 1630362445917470762) (lf 3506553)) (node (lf 1368227) (lf 12322848423038629232654) (lf 16712114357) (lf 16241623154)) (node (lf 96768768688270) (lf 14832804051) (lf 3277079) (lf 12214362166))) (node (node (node (lf 25840603750407) (lf 15704342624) (lf 25840603750407) (lf 25840603750407)) (lf 1532082) (lf 6376087583) (lf 3490139)) (node (lf 963853893275631750) (lf 14564270279) (lf 132507057873101) (lf 10939924496)) (node (lf 3154436103) (lf 53331750412305) (lf 13872528070710125199416) (lf 15704342558)) (node (lf 132503030800529) (lf 12617996333166656798742) (lf 3326245) (lf 117660227125306)))) (node (node (node (node (lf 1335431) (lf 13825065027) (lf 1335431) (lf 1335431)) (lf 8929043885775664726162) (lf 103971162662587912732344344) (lf 3506487)) (node (lf 936845490254913672) (lf 581699) (lf 1876195) (lf 3359083)) (node (lf 120957017759892) (lf 129206375243915) (lf 132506990739664) (lf 102264782405656)) (node (lf 102816082665643) (lf 63227757764691) (lf 8658034801) (lf 786467))) (node (node (node (lf 4765048839) (lf 16241942642) (lf 4765048839) (lf 4765048839)) (lf 11437260579666835849238) (lf 6241869907) (lf 3293509)) (node (lf 945853788350218387) (lf 1745097) (lf 66528037642313) (lf 3391859)) (node (lf 53328528793617) (lf 15906480331) (lf 16309313747) (lf 12215091254)) (node (lf 1433647) (lf 8929188018558074372242) (lf 3350935) (lf 113261375242286))) (node (node (node (lf 92919001391241) (lf 131955757547606) (lf 92919001391241) (lf 92919001391241)) (lf 101717107875993) (lf 14832853197) (lf 3293523)) (node (lf 30238650327047) (lf 118211393151111) (lf 130307900334251) (lf 3416479)) (node (lf 19596607522) (lf 114363102478534) (lf 2040023) (lf 11677319198)) (node (lf 35737416622097) (lf 16443449557) (lf 3277083) (lf 119858981978166))) (node (node (node (lf 9961593097067841052678) (lf 15704342629) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 4362592315) (lf 53332555800657) (lf 3375457)) (node (lf 1253401) (lf 15638077641) (lf 16175177933) (lf 9664200720)) (node (lf 96218610196615) (lf 62128917192777) (lf 16712114393) (lf 11677319203)) (node (lf 1080961229026295952) (lf 14430134471) (lf 3309867) (lf 128655343566906)))) (node (node (node (node (lf 1597579) (lf 14630469699) (lf 1597579) (lf 1597579)) (lf 12148170901) (lf 136903762043081) (lf 3244349)) (node (lf 188435) (lf 1630403) (lf 7047241799) (lf 3506539)) (node (lf 2214846487) (lf 129207314768011) (lf 1085497268139327664) (lf 117657945423896)) (node (lf 102816082649227) (lf 63227757748243) (lf 8657969217) (lf 15704809578))) (node (node (node (lf 10134610055) (lf 119860592590926) (lf 10134610055) (lf 10134610055)) (lf 100617327796375) (lf 121510733439179) (lf 3162443)) (node (lf 117108525670547) (lf 1876181) (lf 132506789159081) (lf 3277173)) (node (lf 88521223381137) (lf 1062970472298815690) (lf 2007157) (lf 13825704014)) (node (lf 25841409253391) (lf 6241820755) (lf 3514795) (lf 11677769774))) (node (node (node (lf 900812294115631238) (lf 14630559834) (lf 900812294115631238) (lf 900812294115631238)) (lf 1116994424494424216) (lf 14832738461) (lf 3424599)) (node (lf 84022336846697872777953286) (lf 5436416071) (lf 129758144315562) (lf 3441023)) (node (lf 1876137) (lf 113813011087502) (lf 1761463) (lf 548894)) (node (lf 1369155862660497424) (lf 9003002018649834406036) (lf 3473695) (lf 128655075131446))) (node (node (node (lf 96216999387271) (lf 16241279077) (lf 96216999387271) (lf 96216999387271)) (lf 4228341815) (lf 106390194929471084095537184) (lf 3539297)) (node (lf 7969714099905612644488) (lf 1663051) (lf 1974385) (lf 117657408552976)) (node (lf 819747502366670982) (lf 101553901283135817486237712) (lf 1121530463204868280) (lf 12482723875)) (node (lf 63225878470707) (lf 53332287348821) (lf 3457327) (lf 548928)))) (node (node (node (node (lf 1105927) (lf 827459) (lf 1105927) (lf 1105927)) (lf 16443154581) (lf 136903761928345) (lf 3473729)) (node (lf 679955) (lf 630857) (lf 196819561496646) (lf 3309933)) (node (lf 4228112407) (lf 5436448843) (lf 63228563054643) (lf 128653061865496)) (node (lf 6862972516324592599178) (lf 120410953392339) (lf 3195139) (lf 16241680498))) (node (node (node (lf 13355901063) (lf 131955220676686) (lf 13355901063) (lf 13355901063)) (lf 1515577) (lf 14765744330) (lf 3408207)) (node (lf 1237015) (lf 5839069255) (lf 1925227) (lf 3375481)) (node (lf 319523) (lf 44535523106831) (lf 16712114419) (lf 1278053)) (node (lf 11142112669538808283150) (lf 7852499029) (lf 3244303) (lf 133052584837166))) (node (node (node (lf 1171471) (lf 133055537627226) (lf 1171471) (lf 1171471)) (lf 483371) (lf 6510338127) (lf 3178841)) (node (lf 118207768879251) (lf 7047094345) (lf 62129722712141) (lf 83572547584016)) (node (lf 1026919682631073954) (lf 53331750412361) (lf 66528306077753) (lf 14630469662)) (node (lf 97318524493969) (lf 48934106488855) (lf 3195173) (lf 12482773050))) (node (node (node (lf 113811198697607) (lf 131957099724906) (lf 113811198697607) (lf 113811198697607)) (lf 4228309023) (lf 7718396003) (lf 3359079)) (node (lf 7969822190145161560200) (lf 58829979639883) (lf 13577380161132188991568) (lf 128652524994576)) (node (lf 12416589993) (lf 114912858284177) (lf 1999068) (lf 548899)) (node (lf 11289920815357025861650) (lf 53332287348761) (lf 3244337) (lf 14630469696))))) (node (node (node (node (node (lf 1161964990027153414) (lf 16107044928) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 102816619585683) (lf 66526963769417) (lf 3408183)) (node (node (lf 936845489248256136) (lf 136355683172466) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737953509409) (lf 860261) (lf 3178857)) (node (lf 121506840682645) (lf 129206509478091) (lf 132507057856689) (lf 10200834072)) (node (lf 58827831894059) (lf 941365585509941392) (lf 1056831) (lf 14362632278))) (node (node (node (lf 4764852231) (lf 16107044931) (lf 4764852231) (lf 4764852231)) (lf 31339772698647) (lf 1117012018828214424) (lf 3195205)) (node (lf 12013723795) (lf 1679555) (lf 8121098345) (lf 3457393)) (node (lf 35736342749209) (lf 7315628109) (lf 16443662547) (lf 1277987)) (node (lf 15906218155) (lf 133605361344659) (lf 3285391) (lf 11677466670))) (node (node (node (lf 84122371432583) (lf 14362124374) (lf 84122371432583) (lf 84122371432583)) (lf 1405189058262908952) (lf 1567303803656110156) (lf 3178833)) (node (lf 30238650327059) (lf 98530627489893313900199942) (lf 1630362445917274154) (lf 3539321)) (node (lf 1400995) (lf 114912858300615) (lf 16443416757) (lf 16644276344)) (node (lf 96768768655502) (lf 16443416787) (lf 3375385) (lf 13087719478))) (node (node (node (lf 43432789794823) (lf 16107044960) (lf 43432789794823) (lf 43432789794823)) (lf 1532074) (lf 6376054863) (lf 3244381)) (node (lf 963870386017198226) (lf 15638012103) (lf 132507057873069) (lf 95667175669776)) (node (lf 3691307015) (lf 62127843434513) (lf 13872528070710125068344) (lf 16107044894)) (node (lf 797232803100295312) (lf 12617996332616565440534) (lf 3211559) (lf 119859250413626)))) (node (node (node (node (lf 1597575) (lf 13826023502) (lf 1597575) (lf 1597575)) (lf 8929061900174174208146) (lf 103972048106303450790821912) (lf 3522871)) (node (lf 1204243) (lf 614467) (lf 1908965) (lf 3391851)) (node (lf 14765260957) (lf 129207314800843) (lf 132506990739632) (lf 10201071640)) (node (lf 129204361732267) (lf 63228026200147) (lf 8658034785) (lf 1335392))) (node (node (node (lf 9597689991) (lf 16643981379) (lf 9597689991) (lf 9597689991)) (lf 11437260579116744491030) (lf 6241869899) (lf 3342661)) (node (lf 151738241949714) (lf 1876169) (lf 13282196226605860028488) (lf 3424627)) (node (lf 53330676293663) (lf 14832771277) (lf 16309313715) (lf 12483526714)) (node (lf 26941189349415) (lf 8929206032956583854226) (lf 3416479) (lf 117659421818926))) (node (node (node (lf 110511187435657) (lf 133055269191766) (lf 110511187435657) (lf 110511187435657)) (lf 136901614280857) (lf 121510733389981) (lf 3342675)) (node (lf 47830836371463) (lf 963880284776317062) (lf 130307900137643) (lf 3359103)) (node (lf 1482915) (lf 936862535504150670) (lf 2039991) (lf 12214255646)) (node (lf 62126769446959) (lf 14564368533) (lf 3359007) (lf 12214599734))) (node (node (node (lf 9961593105863934074886) (lf 15705350250) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4362592311) (lf 53332555735073) (lf 3440993)) (node (lf 84628054252200188107210772) (lf 14027399305) (lf 16175177901) (lf 9664225296)) (node (lf 100616656707719) (lf 53331750363153) (lf 16712016089) (lf 11678277678)) (node (lf 1080961228892078224) (lf 14430134423) (lf 3359023) (lf 131953878499386)))) (node (node (node (node (lf 1335443) (lf 14631329882) (lf 1335443) (lf 1335443)) (lf 16443154611) (lf 119311441666201) (lf 3350935)) (node (lf 3422740499) (lf 1663171) (lf 7047241767) (lf 3539307)) (node (lf 2214846479) (lf 8043708269824413548682) (lf 1990771) (lf 119856968712216)) (node (lf 129205167055019) (lf 63228026183699) (lf 8657838145) (lf 16107044899))) (node (node (node (lf 11208351879) (lf 13825212494) (lf 11208351879) (lf 11208351879)) (lf 12282388647) (lf 120960977617098) (lf 3244363)) (node (lf 99516339658901) (lf 1026937276964864194) (lf 1117024664621449416) (lf 3309941)) (node (lf 10805805208) (lf 1695823) (lf 66528306159701) (lf 14362574934)) (node (lf 11142112670088899674150) (lf 7852433491) (lf 3547567) (lf 15369355310))) (node (node (node (lf 11476787339) (lf 15369715802) (lf 11476787339) (lf 11476787339)) (lf 1531963) (lf 995415378645057692) (lf 3473751)) (node (lf 84023517438318590189256710) (lf 5973286983) (lf 1062978719843958954) (lf 3473791)) (node (lf 1482925) (lf 1712209) (lf 136355683942582) (lf 1597470)) (node (lf 1369155863667154960) (lf 1761367) (lf 3490079) (lf 131953610063926))) (node (node (node (lf 113809185431687) (lf 16242221170) (lf 113809185431687) (lf 113809185431687)) (lf 4228341807) (lf 106390194929471084095471648) (lf 3162467)) (node (lf 7969822190145161576596) (lf 50033081294923) (lf 62129722695761) (lf 119856431841296)) (node (lf 11879653543) (lf 132505178595533) (lf 16443613405) (lf 12483584058)) (node (lf 63225610002451) (lf 66526426882133) (lf 3506479) (lf 1597504)))) (node (node (node (node (lf 1006706695) (lf 1597541) (lf 1006706695) (lf 1006706695)) (lf 1098979476296319124) (lf 1117012018962530504) (lf 3506497)) (node (lf 5570453523) (lf 696393) (lf 196819561496614) (lf 3342701)) (node (lf 4228112399) (lf 6241755211) (lf 1666395641519816786) (lf 131951596797976)) (node (lf 8633913991695816810658) (lf 118211795902611) (lf 3219847) (lf 16643981347))) (node (node (node (lf 13356032135) (lf 133054732320846) (lf 13356032135) (lf 13356032135)) (lf 35737953558553) (lf 14698561738) (lf 3440975)) (node (lf 47830433718291) (lf 5839118407) (lf 59930565173291) (lf 3424633)) (node (lf 352291) (lf 12322848423588720623686) (lf 16443662549) (lf 1876124)) (node (lf 97318524510351) (lf 6241820693) (lf 3178773) (lf 136351119769646))) (node (node (node (lf 25840603766799) (lf 136354072559706) (lf 25840603766799) (lf 25840603766799)) (lf 3959840811) (lf 6510338079) (lf 3211609)) (node (lf 100615582834823) (lf 5436416009) (lf 1639370194860933196) (lf 10470162448)) (node (lf 1368103) (lf 62127843434569) (lf 66528305946681) (lf 786462)) (node (lf 132503030849705) (lf 47834326425623) (lf 3227941) (lf 12482797626))) (node (node (node (lf 1187857) (lf 133056611369066) (lf 1187857) (lf 1187857)) (lf 4228243487) (lf 106994141370980030466244642) (lf 3408231)) (node (lf 3959676947) (lf 12175256455500821782594) (lf 13577380161132188991536) (lf 131951059927056)) (node (lf 11879653513) (lf 132505178595473) (lf 1933532) (lf 1597475)) (node (lf 102816619602099) (lf 66526426882121) (lf 3162419) (lf 786496))))) (node (node (node (node (node (lf 1138823) (lf 16241279040) (lf 1138823) (lf 1138823)) (lf 133603213631667) (lf 53332287234073) (lf 3424567)) (node (lf 936845490254913678) (lf 96718788228421268019740704) (lf 893029) (lf 3309929)) (node (lf 10738704532) (lf 129207314784459) (lf 132507057660081) (lf 95667712540696)) (node (lf 1342104577880973346) (lf 1728595) (lf 778303) (lf 14630469667))) (node (node (node (lf 2617434119) (lf 16107724912) (lf 2617434119) (lf 2617434119)) (lf 11437260579666835947558) (lf 1794139) (lf 3227973)) (node (lf 14161207443) (lf 1745091) (lf 7584161865) (lf 3482023)) (node (lf 53328528793625) (lf 14027432139) (lf 16443662515) (lf 1335452)) (node (lf 15906250925) (lf 8929206034056162730178) (lf 3293443) (lf 11677491246))) (node (node (node (lf 92919001325703) (lf 15369683030) (lf 92919001325703) (lf 92919001325703)) (lf 1405189058732695576) (lf 14832853205) (lf 3244369)) (node (lf 47830836371475) (lf 118211393167559) (lf 1630361895557480490) (lf 3187075)) (node (lf 1466531) (lf 114912858300559) (lf 9150688575524852891828) (lf 286750)) (node (lf 96218677297294) (lf 14295916693) (lf 3490073) (lf 113261912113206))) (node (node (node (lf 43433863536647) (lf 16241279072) (lf 43433863536647) (lf 43433863536647)) (lf 12550815914) (lf 6376054815) (lf 3342685)) (node (lf 963870386017198214) (lf 13490512009) (lf 15906726093) (lf 100065222246416)) (node (lf 10846928735012479320070) (lf 62128917192781) (lf 13872528070709319761976) (lf 16241279006)) (node (lf 1080961229026328744) (lf 14564384979) (lf 3162411) (lf 12483035194)))) (node (node (node (node (lf 1204363) (lf 14362001475) (lf 1204363) (lf 1204363)) (lf 8929061901273685835922) (lf 136903762043093) (lf 3211577)) (node (lf 172051) (lf 680003) (lf 1941733) (lf 3441003)) (node (lf 14765236372) (lf 120410416439435) (lf 132506990543024) (lf 10201096216)) (node (lf 102815948431499) (lf 63228026216531) (lf 8658034753) (lf 1335397))) (node (node (node (lf 11208302727) (lf 16644595832) (lf 11208302727) (lf 11208302727)) (lf 12416639155) (lf 6107586635) (lf 3211591)) (node (lf 86321931657363) (lf 1745101) (lf 136905372803273) (lf 3506547)) (node (lf 53330676293657) (lf 15906513101) (lf 16309182643) (lf 1278016)) (node (lf 26941189349391) (lf 1744981) (lf 3449251) (lf 119858445107246))) (node (node (node (lf 110512261243017) (lf 136353804124246) (lf 110512261243017) (lf 110512261243017)) (lf 136901614182553) (lf 14832853149) (lf 3359063)) (node (lf 47832447049751) (lf 963883583311200390) (lf 129758144512202) (lf 3383707)) (node (lf 1417385) (lf 114363102478478) (lf 1990871) (lf 12482723870)) (node (lf 62125695688721) (lf 16443482325) (lf 3408159) (lf 12214640694))) (node (node (node (lf 96216999387275) (lf 16107044965) (lf 96216999387275) (lf 96216999387275)) (lf 4362592303) (lf 53332287299617) (lf 3490145)) (node (lf 84628054252200188107210760) (lf 15638143177) (lf 132507057627309) (lf 13087408144)) (node (lf 100617059360903) (lf 62128917192721) (lf 136905641238745) (lf 12214255651)) (node (lf 1466419) (lf 972895731106496662) (lf 3408175) (lf 133053390143546)))) (node (node (node (node (lf 1597587) (lf 786499) (lf 1597587) (lf 1597587)) (lf 12416622741) (lf 136903762043033) (lf 3375425)) (node (lf 5570224147) (lf 1728707) (lf 7047012391) (lf 3178861)) (node (lf 18144022421519) (lf 8634004080183119200394) (lf 64329148555315) (lf 10201333784)) (node (lf 129204361715851) (lf 102157552558725185994768402) (lf 3162371) (lf 16107462768))) (node (node (node (lf 13355835527) (lf 13825253454) (lf 13355835527) (lf 13355835527)) (lf 12282388631) (lf 120960977617098) (lf 3342667)) (node (lf 117108525703317) (lf 1630279) (lf 1117024664621449384) (lf 3342709)) (node (lf 10805805200) (lf 44535523139655) (lf 1675403390463279188) (lf 14631010394)) (node (lf 11142112670088899674126) (lf 6241853525) (lf 3383707) (lf 128654538260526))) (node (node (node (lf 13624270987) (lf 128657491050586) (lf 13624270987) (lf 13624270987)) (lf 3959840811) (lf 6510338139) (lf 3490135)) (node (lf 84023517546404981246148614) (lf 7047028807) (lf 129207784521898) (lf 3506559)) (node (lf 1876141) (lf 53331750412365) (lf 2039929) (lf 13825064990)) (node (lf 97318524526737) (lf 48934106587207) (lf 3522847) (lf 133053121708086))) (node (node (node (lf 113811198713999) (lf 16643981413) (lf 113811198713999) (lf 113811198713999)) (lf 4228341791) (lf 106390194929471083827036192) (lf 3309923)) (node (lf 7969822186296669536392) (lf 58829174317131) (lf 62129722695729) (lf 9664462864)) (node (lf 12416524455) (lf 114912858316945) (lf 16376496348) (lf 524323)) (node (lf 63225878437907) (lf 53332287348809) (lf 3522863) (lf 13825065024)))) (node (node (node (node (lf 2617319431) (lf 1876163) (lf 2617319431) (lf 2617319431)) (lf 1499191) (lf 977398781112287384) (lf 3522881)) (node (lf 10134659219) (lf 696397) (lf 196819561267238) (lf 3285391)) (node (lf 86441664369572614550765582) (lf 7315497035) (lf 1666395641519816754) (lf 133051108442136)) (node (lf 8633859947400709554314) (lf 133605361361107) (lf 3227907) (lf 16644333688))) (node (node (node (lf 7305658333200028598407) (lf 136353267253326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 66524816023607) (lf 1810525) (lf 3457359)) (node (lf 30238650343447) (lf 47834057990151) (lf 58830516477995) (lf 3449251)) (node (lf 417827) (lf 12322848423588720623630) (lf 16443662517) (lf 15704752234)) (node (lf 96218744414351) (lf 7852433429) (lf 3162391) (lf 102266795671606))) (node (node (node (lf 43432789811215) (lf 827488) (lf 43432789811215) (lf 43432789811215)) (lf 12550815914) (lf 6376087639) (lf 3359067)) (node (lf 118207768879239) (lf 7047159881) (lf 1639371844329701452) (lf 9663922192)) (node (lf 30239724199943) (lf 44535523123217) (lf 66527500640313) (lf 827422)) (node (lf 132503030849681) (lf 12617996333166656897094) (lf 3260709) (lf 13087752250))) (node (node (node (lf 114910844690577) (lf 136355146301546) (lf 114910844690577) (lf 114910844690577)) (lf 4362543153) (lf 1053967672365564066) (lf 3424615)) (node (lf 6107160595) (lf 12175328513094859710530) (lf 13577380161132188794928) (lf 133050571571216)) (node (lf 15637815465) (lf 132505178579089) (lf 16376496348) (lf 1597603)) (node (lf 100617462112403) (lf 66526426882073) (lf 3277107) (lf 827456))))) (node (node (node (node (node (lf 1204359) (lf 16643981376) (lf 1204359) (lf 1204359)) (lf 133603213598867) (lf 66526963769369) (lf 3473719)) (node (lf 7674638256168252850312) (lf 1597507) (lf 958565) (lf 3342697)) (node (lf 120957017759892) (lf 120410282221707) (lf 132506789224625) (lf 100065759117336)) (node (lf 1342130966965346338) (lf 50033618231379) (lf 210015311609918) (lf 14631067738))) (node (node (node (lf 4764917767) (lf 16241279043) (lf 4764917767) (lf 4764917767)) (lf 11437260579666835947542) (lf 51133398278219) (lf 3260741)) (node (lf 14161436819) (lf 1679561) (lf 8121032777) (lf 3506545)) (node (lf 35736342749201) (lf 14832738507) (lf 134706483585203) (lf 11678220334)) (node (lf 129754184655018) (lf 8043744303020015894674) (lf 3326211) (lf 13087653934))) (node (node (node (lf 110511187370119) (lf 128657222615126) (lf 110511187370119) (lf 110511187370119)) (lf 101717107974297) (lf 121510733455517) (lf 3277139)) (node (lf 47832446984211) (lf 113812943986823) (lf 130307900334283) (lf 3219847)) (node (lf 1859747) (lf 113813078204559) (lf 2040051) (lf 1335326)) (node (lf 1450033) (lf 14832836821) (lf 3522841) (lf 117659958689846))) (node (node (node (lf 43433863667727) (lf 16643981408) (lf 43433863667727) (lf 43433863667727)) (lf 2588730) (lf 6375989279) (lf 3318163)) (node (lf 963870385950048390) (lf 14564335817) (lf 15906726061) (lf 102264245534736)) (node (lf 100617059377319) (lf 53331750395921) (lf 16712114409) (lf 16643981342)) (node (lf 1080961229026328720) (lf 14564384967) (lf 3260715) (lf 12483076154)))) (node (node (node (node (lf 1335435) (lf 14362894422) (lf 1335435) (lf 1335435)) (lf 12416622771) (lf 119311441764505) (lf 3309881)) (node (lf 3422724115) (lf 811075) (lf 2007269) (lf 3457387)) (node (lf 120957017759892) (lf 129206509461643) (lf 132506722107568) (lf 113259898847256)) (node (lf 129205167038635) (lf 50033618214931) (lf 8657969249) (lf 15704342563))) (node (node (node (lf 13355786375) (lf 117661569302606) (lf 13355786375) (lf 13355786375)) (lf 12416639143) (lf 12765570287955625001034) (lf 3293511)) (node (lf 99516071190675) (lf 1876173) (lf 136905372803241) (lf 3178869)) (node (lf 53330676293649) (lf 15906611405) (lf 1099011914909499570) (lf 1597596)) (node (lf 26941189316623) (lf 5973385299) (lf 3482023) (lf 11677728814))) (node (node (node (lf 756688309946753158) (lf 14630518874) (lf 756688309946753158) (lf 756688309946753158)) (lf 1116994424628740264) (lf 14832803997) (lf 3408215)) (node (lf 47832446984199) (lf 1646665) (lf 129758144512170) (lf 3408255)) (node (lf 1482921) (lf 114363102445710) (lf 1990839) (lf 524318)) (node (lf 62126769446929) (lf 16443416725) (lf 3440927) (lf 15369420854))) (node (node (node (lf 113809185431691) (lf 16108003440) (lf 113809185431691) (lf 113809185431691)) (lf 4362592287) (lf 106390194929471084095537232) (lf 3514795)) (node (lf 6789122479188201341064) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 113259361976336)) (node (lf 819750800968704162) (lf 101553310987325458780586000) (lf 136905641238713) (lf 12215148598)) (node (lf 32439284424723) (lf 1777753) (lf 3440943) (lf 136351925076026)))) (node (node (node (node (lf 873787397950750854) (lf 1597536) (lf 873787397950750854) (lf 873787397950750854)) (lf 16443187381) (lf 136903762026649) (lf 3440961)) (node (lf 417811) (lf 1859779) (lf 6644359207) (lf 3244397)) (node (lf 2080563215) (lf 8634058123378647646346) (lf 64329148424243) (lf 10201374744)) (node (lf 129205167022219) (lf 102158438020455122562727954) (lf 3187075) (lf 16241279011))) (node (node (node (lf 11208417415) (lf 128656685744206) (lf 11208417415) (lf 11208417415)) (lf 828762948696850582) (lf 14765744338) (lf 3359055)) (node (lf 954862087519248530) (lf 5302198343) (lf 1117020815994978472) (lf 3252619)) (node (lf 1335331) (lf 44535523139599) (lf 1675405039932047444) (lf 1278048)) (node (lf 11142112670088899641358) (lf 7852466261) (lf 3211535) (lf 131953073193006))) (node (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (lf 483379) (lf 6510338135) (lf 3539287)) (node (lf 100615582834835) (lf 5973352521) (lf 1941613) (lf 3539327)) (node (lf 1876149) (lf 62127843434573) (lf 66528306077785) (lf 14362001438)) (node (lf 132503030849709) (lf 48934106587159) (lf 3178789) (lf 136351656640566))) (node (node (node (lf 113811198697611) (lf 16644874360) (lf 113811198697611) (lf 113811198697611)) (lf 4228309039) (lf 1859683) (lf 3342691)) (node (lf 7969822190145161576584) (lf 58829979623499) (lf 62129454063665) (lf 9664503824)) (node (lf 15637749927) (lf 132505178595529) (lf 1999084) (lf 1335360)) (node (lf 11289668611578869858322) (lf 66526963769431) (lf 3211569) (lf 14362001472)))) (node (node (node (node (lf 1543626759) (lf 15704342595) (lf 1543626759) (lf 1543626759)) (lf 31339772796967) (lf 1117012018962530456) (lf 3547567)) (node (lf 12013707411) (lf 11953940565911115726914) (lf 196819158614054) (lf 3375473)) (node (lf 1318945) (lf 6241787981) (lf 1666395641519685682) (lf 136349643374616)) (node (lf 8633913990596238000266) (lf 133605361377491) (lf 3252619) (lf 100067235512366))) (node (node (node (lf 13745036271623) (lf 119861129461846) (lf 13745036271623) (lf 13745036271623)) (lf 66524279136281) (lf 53332555817045) (lf 3490127)) (node (lf 47830836387863) (lf 5302181895) (lf 1630362445917470794) (lf 3473785)) (node (lf 811043) (lf 12322848423588720590862) (lf 16712114389) (lf 16107405424)) (node (lf 96768768688294) (lf 14564368595) (lf 3211543) (lf 12214337590))) (node (node (node (lf 43433863553039) (lf 1876064) (lf 43433863553039) (lf 43433863553039)) (lf 12550815914) (lf 6376087631) (lf 3391835)) (node (lf 118209782161559) (lf 14027399367) (lf 16175177963) (lf 9663963152)) (node (lf 3691372583) (lf 62128917192783) (lf 13872528070710125199448) (lf 1875998)) (node (lf 132503030833297) (lf 12617996333166656897046) (lf 3309861) (lf 113262180548666))) (node (node (node (lf 792721505079378056) (lf 133057014022256) (lf 792721505079378056) (lf 792721505079378056)) (lf 4362543137) (lf 1089996469384528034) (lf 3457383)) (node (lf 6107389983) (lf 12175328519691929477186) (lf 13577380161131920359472) (lf 136349106503696)) (node (lf 8560118009301034123400) (lf 132505178546321) (lf 16376496348) (lf 13825064995)) (node (lf 102816485367955) (lf 66526963769429) (lf 3309875) (lf 1876032))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x221637a81cd0f5d 0x1e8a443c48509b5 0x1ba2444c1cd039e 0x222644486e30396) (w 0x222e1af84590675 0x2236144828f0931 0x223e09c813f0935 0xd32448c2e70565)) (q (w 0x13fa449c35105be 0x16c0da48959112 0x22663668678912f 0x17ba2e5c6cd0b95) (w 0x128c433489b8d7a 0x227e07f87ee913b 0x228e42d88a18ece 0x1d4452c3750699))) (q (q (w 0x18762d9861c914f 0x22a633e86bd0b9d 0x174c14285b10c35 0x22b635e86ba9157) (w 0x104c15948af8c2e 0x22ce36685ea9163 0x22d6136826b0f3d 0x22de35d86bd0cd5)) (q (w 0x22e6095845b08e9 0x161a45dc4a30abd 0x1ae245ec5b50d96 0x1b3436548bf8d9a) (w 0x230e2c386691183 0x226435c48c588ea 0x1d8c1b686dc9133 0x18a433385de918f)))) (q (q (q (w 0x10fc464c29f0292 0x23362d7867e9197 0x3fc3b148cf893e 0x1ae2468c8570fd6) (w 0x234e2c388c19182 0x1ae42b048d59176 0x22fe45f860091af 0x10ca46cc0ff0fc1)) (q (w 0x64c12f48db8616 0xa4c14b84cc91bb 0x2386192889091bf 0x1b3434f48e3869e) (w 0x161c27f86cb11cb 0xdd41bc82b28d97 0x177e2ef814891cf 0x10e2474c0ad021d))) (q (q (w 0xbac01e48eb861a 0x16cc2ea42eb868a 0x23be35b869691db 0x23c60a484db0bb6) (w 0xa7c26d88ef0c49 0x167c308826689b7 0x712133c1490bb6 0x57c0d9459f8326)) (q (w 0x23be0c082628c23 0x1a7a479c2630fc9 0x81412f48b39166 0x23de0e5828491eb) (w 0x98247cc36d0e7d 0x1b542c348fb840e 0x161c2d986d691fb 0x1a942e845d58baa))))) (q (q (q (q (w 0xad41a848ff8be2 0x240e15a834e9203 0x24163a481930e99 0x1d3a483c0ff0eb5) (w 0xd42484c7bf04f2 0x128c44a48e391c6 0x115422d8758912b 0x213c230875a88ab)) (q (w 0x60c0da445588aa 0x242e3a4874d08c3 0x243609581270de9 0x11d4487c55d09fd) (w 0x1854334869f050a 0x51410380169223 0x17ee36285fa840f 0x12da489c23d0449))) (q (q (w 0x239433c491585c6 0x49405e811c8cf3 0x68c2bb491784f2 0x246e26f85089233) (w 0x133248ec6b70c49 0x1e0c00b491f89be 0x9240774921901e 0x2496337866c9247)) (q (w 0x1a9431e49278c36 0x1d6c2c9874e8c7b 0x1c2c2c987149253 0x18fe337863e9257) (w 0x164c39b45f38be6 0x16b4302492d8e5a 0x1d32498c229125f 0x1b3432e427184e2)))) (q (q (q (w 0x1f92499c6690cbb 0x1fe249ac7d90b26 0x5a49bc84f0b26 0x5a3c3c8130f0e) (w 0x5a3bbc7f30eee 0x5a49cc78b102e 0x5a3b9c7dd0ee6 0x1b442c3493b8742)) (q (w 0x24f618084388da3 0x103c458493f8892 0x25062d785f09163 0x250e246848f0aed) (w 0x180249dc93b0875 0x251e30a89458d9a 0x174c11485b10c11 0x123424785749293))) (q (q (w 0x194635e86509297 0x1b34326494d8b9e 0x253e49785ce8c9b 0x9a613482750e9d) (w 0x1dbe3e1876f002d 0x17c44a8c6a50da5 0x254e0db85f18b0e 0x6dc2d9c5b30be9)) (q (w 0x2556328863a8beb 0x21324abc33f07c2 0x25663fb87c7047a 0x1f5a4adc4490565) (w 0x25763e587c707ee 0x174a4afc64d0cd1 0x8f443345d38b62 0x17624b0c7cb0ff6)))))) (q (q (q (q (q (w 0x18360a4860d0d8e 0x16c62d8866d08e5 0x17740fc85a30bf9 0x21143c181588b47) (w 0x1e0e310829e8bfb 0x16a60a485a90bc1 0x1d2a2f0c18904c5 0x115c3ad496384d6)) (q (w 0x64c0df496588ca 0x25a613b87a292cf 0x19a44b5c6cd0c6d 0x197e364865e92db) (w 0xb141a7496f8c9e 0x25ce31e85d092e3 0x25d62c4858f10cd 0x25de3fd858b100d))) (q (q (w 0x25dc2c9858d10cd 0x181644d860492ef 0x1e8244dc2910595 0x1d324bcc74904ea) (w 0x9ce4bc827b04e6 0x10ca4bdc6bd0c75 0xe34402497d861a 0x9b43a4497f8ff2)) (q (w 0x9ec3d149818e9e 0x12724c0c98104de 0x22ac08e49838946 0x183412148ab84de) (w 0x644131424390ea 0x1dac3d380168c1b 0x1fdc4ab87f4930b 0x210422d875692af)))) (q (q (q (w 0x11e43b0496592ca 0x21824c4c765130f 0x116c432898b88f2 0x116c42f498d9312) (w 0x116c3a3498f8ebe 0x6440e0478b8f16 0x23fc08e499180ee 0x12da47fc27b036e)) (q (w 0x264e286850b05d2 0x47236ac66f0da9 0x162c44045d58baa 0x106a4bac97510c6) (w 0x143a4cac2ab0562 0x1a8a4cbc2e705da 0xfdc3dd49998b5e 0x1b34344499b8f56))) (q (q (w 0x7c413087e48d13 0x72414246cd83da 0x267e1c2843a933b 0x13ea4d0c38507d9) (w 0x1af435548b39166 0x268e029807e8d57 0x9824d2c2c9069d 0x5e40f149a78406)) (q (w 0x26ae164803c9353 0xc041a388b107d9 0x26b61d080d90876 0x10ea4d7c2c906a1) (w 0x15924d8c293052a 0xd4c1a749b38d72 0x26de1078260936b 0x60c0dc86050449))))) (q (q (q (q (w 0x982302c58503e2 0x1b142ca49b983da 0x52400185d71377 0x26fe2998562937b) (w 0x16662cd85990005 0x1aa22cdc4070ac5 0x60c0dc49c18d92 0x1aa4364867a9387)) (q (w 0x1c044d68016938b 0x1dc4c7878b0ea6 0x21f411e8800935b 0x27262a4884a938f) (w 0x153442649cb8a8e 0x212a4e6c9cb1106 0x1f524e7c7c70a9e 0x273e4e785510a9a))) (q (q (w 0x16562cb85950005 0xd3a2cbc2df1135 0x165c1a649d18072 0x6840cf459786a2) (w 0x275636485ec93a7 0x275e0e289d30385 0x7124ecc0a304c1 0x275e4eb81410286)) (q (w 0x276e11d823d0e3d 0x1eea0b7c14102dd 0x1e8a4eec7ef0306 0xaca4efc79f047a) (w 0x57c0dc49e186ee 0x20bc2a4883c93c7 0x166e11f859a93cb 0x127a4f3c0a704c1)))) (q (q (q (w 0x122423f49e982be 0x16bc30349eb828e 0x27be185835093db 0x27c6029805509a9) (w 0x1cc24f9c23d0509 0x27de21b89f5889a 0x27e61b681cd09fd 0x15da4fdc4df099d)) (q (w 0x14c428e49fd8a62 0x18de472863693ff 0x239622c845b0ea9 0x239441984670eb5) (w 0x280622a830b11cb 0x70a501c5310ae9 0x64c0e04a058076 0x28262988578940f))) (q (q (w 0x1c52505c4df0ae9 0x1d3a506c70108b6 0x116c3b38a0f847a 0x8744b2854912c2) (w 0x1f2c2a588669423 0x1f2c22d874a9427 0x28444b28551142b 0x1fcc11e882c942f)) (q (w 0x286e0f885209433 0x11fa50ec54708fd 0xa5c23f4a1f8a9e 0x11144ad4a21828e) (w 0x6d2511c43312b7 0x16043d788851166 0xe8421d48858b0a 0x221403c893a9167))))))) (q (q (q (q (q (q (w 0x135c0c0878b08aa 0x1354029805911ca 0x137c431889d102e 0x15344c78a21099a) (w 0x22164b285491402 0x221449dc0731275 0x23943c58455102e 0x263c51084d500a6)) (q (w 0x221650089650a9a 0x278a49dc0531275 0x1e44d649e38b0a 0x159420389e30e92) (w 0x16d42d685eb0d76 0xdb427c869f0d42 0x1d8c251893b0dba 0x116c3a9874b0ece))) (q (q (w 0x285c2c08059110a 0x15242a8878b08aa 0x137c26b84d50302 0x15344c78a21099a) (w 0x16b64728a0112ca 0xb1421984450565 0x16b41a8829107d2 0x288426684e511ca)) (q (w 0x28044b2898f0a9a 0x116c3a945ad88aa 0x17ae3c580171272 0x1aee0a985451231) (w 0xfb2442c44d086d 0x24ee00a88b101b2 0x1154442845b0e41 0x18124d6c8850e6e)))) (q (q (q (w 0xe844d6460582be 0x26b622a85eb12ca 0xd2422284491121 0x8fc3024a018866) (w 0x1d9c3b2874d0e92 0x1cdc22d87610e96 0x54c0ce82628c0b 0x113430282610412)) (q (w 0x15443c584550b5a 0x18164b2854d0a92 0x10da50bc2130af1 0xc044588a0d0c0a) (w 0x263c22a83e51402 0xb24005800700b2 0x23944d6807912ca 0x278c4ea86a88c0b))) (q (q (w 0x1aa60f881830a42 0x1d2c3b2874d0e92 0x1aa43d749e38ec2 0x21843e588650fca) (w 0x1aa64c689e308b6 0x280a4f1c0c31379 0x672500c51b09ae 0x28861318a038d76)) (q (w 0xfb41c283990d52 0xb2403c80310c0a 0x263c22a85ad135a 0x15242a888e50f16) (w 0x181602c89650a9a 0x10ec1c282630d51 0x1814029807700aa 0x239422a85ad00b2))))) (q (q (q (q (w 0x18164b2854d0aa2 0xe641a8830d1441 0x1aa62a6854907d2 0xacc2ba837709dd) (w 0x116c3a449ad8a8a 0x10f45044a218f5e 0x289e2228436944b 0x24ec1f680dd0bd5)) (q (w 0x259418083431162 0x28a6472898f08aa 0x10dc13184451405 0x1814354854d0a92) (w 0x11544c7878b11ca 0x10ea501c5ad12ca 0x1aa45018a2b861a 0x263c22a89650b5a))) (q (q (w 0x1aa630288e50f16 0xfa4162895b12f9 0x25f6008830d06a2 0x10cc14882c512b5) (w 0x128c43c4a0386a2 0x19fc25f849b10fa 0x181c2d585af0d16 0x284426b82290c06)) (q (w 0x16140a985450aee 0x16b44c68549131e 0x25942a88a150a9a 0x218422d87608b5f) (w 0x27742cd87e4945b 0x1ae434584c50306 0x180430185b50b56 0x15dc2988a110452)))) (q (q (q (w 0x16142c085af09de 0x28b42a6898d0a92 0x154450a815f0b5a 0xddc17886a91442) (w 0x18144b282c5069e 0xc04149898f0566 0x2e450688e508aa 0xd3c51488e107da)) (q (w 0x25f422282b3058a 0x181450183010526 0x239422a8965131e 0x16ae352868e8b03) (w 0x160622a8581086d 0x5bc0a6814f1359 0xc0421882b305d6 0xe641a8834f0bd6))) (q (q (w 0xa541f583e90742 0x15242a885ad0b02 0x2394302897d0a9a 0x5be4b28455131e) (w 0xacc1bb84ef0af5 0x7040d2857485d7 0xbac0a986bb0a8a 0xfa41cc8431069e)) (q (w 0xc04149854d0a92 0x68c0d281c085d7 0xbac21b45818af6 0x25944c788e508aa) (w 0x16be302816f0b5a 0x5c22dac1730381 0x7040e28173006e 0x15dc10985448bd7)))))) (q (q (q (q (q (w 0x1aec277819f04c2 0x23841bb83ed0bd6 0x111415982c5069e 0xa4c18082eb0b5e) (w 0x15242a8878b0b5a 0x2394302897d0a9a 0x5bc4b28455131e 0xd441f48a0282df)) (q (w 0x263c472860502de 0x19fa0b7c96508aa 0x135c2ba42eb93da 0x1156364868a87d3) (w 0x256c21c45ad8c06 0x17ae1e185788b5f 0xd3a300c3c30751 0x1414277460586ee))) (q (q (w 0x1aa623c84c48d1f 0x1cca35dc4d70af5 0x275434546c9889a 0x1e2e26b84be8d17) (w 0x15ea472c4d70a11 0x128424c4965879a 0x18c6362863092fb 0x200a4c6c53f0af1)) (q (w 0x72437d498f8a1e 0x6a40e589ad8f6e 0x26b644489ac93ab 0x201a4f6c18104c9) (w 0x116c3a7423f847e 0xe7c21d4a038ff6 0x1af635e867c941b 0xd22508c3c70565)))) (q (q (q (w 0xc9c21b4a15858a 0x14340be84b69443 0x98c3ec4a298a12 0x13544004a2d8306) (w 0x28c613087d8945f 0x79e0f4814d03cd 0x10da0f4c4791001 0x280425f4a33873e)) (q (w 0x127417582289403 0x28de2d584c2946b 0xa7c00189bb0c41 0x26ee0f789bc8c43) (w 0x1eb251cc3c90ae9 0x11f251dc7ab08ba 0xdb423a447d8912 0x1a9e33786a6947b))) (q (q (w 0x98a51fc20504c1 0xc2c1a44a41832e 0x291602d86e49487 0x168c0a44a478f3e) (w 0x2886510843a8b47 0x23062c388c10ac5 0x1b3a461c8c308e1 0x29262c3842f0cbe)) (q (w 0x47223fc54d08fd 0x15124a7c227129e 0x1482525c2130a4e 0x157a526c4c504b6) (w 0x11d2527c4a10a62 0x19124afc3e112be 0xdbe1b7829f123a 0x24761c783870c41))))) (q (q (q (q (w 0x71c528c4a10a1d 0x294e12082850aca 0x13322dac5b50389 0x19b252ac30309ca) (w 0x3fc3d0466d8d4e 0x295e09887268d4f 0x128c52cc4df0f6d 0x29662c48a5894b7)) (q (w 0x126252ec35f09f1 0x1d2252dc68114b6 0xd6423a4a5f8d4e 0x161c36a865494c3) (w 0x161a531c3e10dab 0x68c0cc46cf8d9e 0xf1c2bc4a65840e 0x29a621e857894cf))) (q (q (w 0x1c12315c62b053d 0x254433f4a6b81e6 0x1edc25184990b0e 0x254606f87048cff) (w 0x128c24c88990ac9 0x14c5324a6d8f6e 0x297a295c52b09aa 0x14ac29784c904ca)) (q (w 0xb2c1a8876b0a76 0x13263d6854d0f4e 0xd7c27c86790931 0x19bc32a452b8946) (w 0x3341f08a5b0cab 0x1abc29a88ba8cf3 0x19cc35286c50d7e 0x14ac27c847b0d46)))) (q (q (q (w 0x1e943db84a306be 0x135c25c87b10ed2 0x9e4531452b875a 0x137c29546a3819a) (w 0x1eac15d85131336 0x19e43a4452b8f76 0x151c29587ae8cf3 0x10ec26487a90a9a)) (q (w 0x14ae22787268993 0x1dac00b809f07a2 0x1a8c3a446a58f4e 0x1a9418787a90576) (w 0x15343d5854f0f3e 0x153451d8a670a5e 0x131e26484c70a76 0x1b5c264c61f0c15))) (q (q (w 0x1eba305c587044e 0x151c2a684c71336 0x4b446144c7944e 0xd3401a83488d4b) (w 0x11ba3b5c7a90d7f 0x1daa513c4f90cda 0x29a4513835306be 0x1ebc26b87b70946)) (q (w 0x131c29d87bb09be 0x151c3d7899b1476 0x11ec33c476b8a9a 0xd3c33382b50cea) (w 0x1b8c14f80730c52 0xd4c1b4836d06ca 0x12e43d887690f4a 0x289a33ac7b70f3e)))))))) (q (q (q (q (q (q (q (w 0x135c3db86750946 0x1dac1898a6909be 0x144c3d387af1336 0x153c00283ad055a) (w 0x14ec2a387bb0f56 0x131e2a68a3b098e 0x18dc27c46758876 0x128c3d7835f1116)) (q (w 0x151c3dd84d70f6e 0x15343d587a90576 0x19d4178830b09be 0x151c3dd44c7898e) (w 0xb2a263c4c714b2 0x13f2165c3490d7e 0x1394159467586be 0x131e3d987a7098e))) (q (q (w 0xacc1e183c10af1 0x131c3d387b309ca 0x13962518498898f 0xf7a33cc12b0f45) (w 0x13523b5c66b0ca2 0x189414f4a3b85e2 0x296629c85768c4b 0x1c9a52dc5390ae9)) (q (w 0xc0c1654a5f88a2 0x18a6314829e94c7 0x1e9c1598a5f0af5 0x126252fc4c70f66) (w 0x4ac3a44a658956 0x1986337866094cf 0x89a263c4c70aed 0x23543db4a6f819a)))) (q (q (q (w 0x131c29d8a5e94e3 0x297e2228574898f 0x1e8c4ef824112a1 0x19f64bd867c92a3) (w 0xcea4bdc4a10a15 0xaec4454a738576 0x27ae14b89ea94eb 0x82a23ec14708f9)) (q (w 0xa541d3420b828a 0x15162478544874f 0x822166c2910599 0xa541d54209828a) (w 0x6660a181988757 0x67a0cdc1430335 0x50c0ce419f8286 0xc4e1498312833b))) (q (q (w 0xea21d2c2950749 0x5040b843a9852a 0x8360a2820c82e3 0xc5a48ac48b1229) (w 0x123427743178526 0xc56149831489df 0x12d2470c29311c1 0x122c25944b58916)) (q (w 0x12de24584b68967 0x2872300c2950c01 0x50c4e94a1d828e 0x287e0a38a1e93a7) (w 0x11fa525c48f1495 0x162445d4147828e 0x14d6243853488ff 0xbfa45cc5931171))))) (q (q (q (q (w 0xa2c17e42ff8516 0xbee14582fa85fb 0x12aa0c3c13b030d 0x121c29b44ab8906) (w 0x7e609e81f88a6f 0x5920fbc13d03ed 0x121426e41658272 0xe5e146839689bb)) (q (w 0x6121cac28d0729 0xa2416141858276 0x11ee09f847a8587 0x166a45dc45b122d) (w 0x1234347459b8b16 0x244e13589128d1f 0x90a48bc58f1479 0x9cc48542438f36))) (q (q (w 0x28f609d89bc9217 0x257a4a7c279129d 0xa3448e495f88ae 0x289e2c78a26923b) (w 0x255a488c58d1221 0x169400149579406 0x169e2d380028b4b 0xa2cec59d0005)) (q (w 0x175c0a440038b42 0x175e2ec81488b43 0x5222ecc5db0291 0x188c14f41498bba) (w 0xa7e313829e8bb7 0x161a2eec6d70b0d 0x19bc2e245878da6 0x171e30f85c68b8b)))) (q (q (q (w 0x16f230fc6c50ce5 0x1b142f245bd8d8a 0x175e36385d68bcb 0x16722edc6c70bb5) (w 0x1adc2ec459d8d6e 0x188e35b86248bb3 0xa2f3c69d0bcd 0x1a740a440038d3a)) (q (w 0xa7e34e829e8293 0x1922312c6670c5d 0x199c2d246278cce 0x18a633386288b4b) (w 0x5a2d3c6130b4d 0x52c00b41418282 0x4de09b80168297 0x5a0a1c143002d))) (q (q (w 0x1e3400b4145828a 0x18be3a380168c27 0x5a324c799002d 0x1c9400b46678f2a) (w 0x19ce3ce80168cdf 0x5a34ec791002d 0x240ac40178dc2 0x3e00781588013)) (q (w 0x562009c01302b1 0xa3c23d41598efa 0xa5c23e447b8902 0x1ade0bb891488fb) (w 0x287a362c2971439 0xf0c52546c7852e 0x51e14b81468da7 0x184a09bc77b026d)))))) (q (q (q (q (q (w 0x20740ac46139036 0x1a3e196868e82b3 0x1922317c7530c5d 0x209433346499052) (w 0x19be397866e8ccf 0x1a72339c82d0ce5 0x1bb400b469d9042 0x1b5e2c48894802f)) (q (w 0x18a2351c4650d45 0x29ca1fdc3fb07e6 0x197c31c46e185f2 0x3c00481448c73) (w 0x1d1e197850c8e4b 0x23223bec4e90af5 0x22f430a44a7894e 0x1e4629382608f1b))) (q (q (w 0xb2a2ffc5a50bfd 0xfec2ef47958602 0x1e6629d857887f7 0x1a9a3cec4e91451) (w 0x15418b46a784c2 0x169a44ac34f0692 0x245608e80cb018a 0x6721d3c0a5074d)) (q (w 0x1e341424a0380a6 0xa144578564943b 0x14240e384a1115f 0x169c3254a1f8a1a) (w 0x4c00489849497 0xcb42bd4a73801e 0x29e629c857894ef 0x10da53dc385086d)))) (q (q (q (w 0x19843404a7d873a 0xbe415d8499085e 0x1444d834e94ff 0xb2c18b8a8180aa) (w 0x1c9c1e781089507 0x9045354a858af2 0x25463d1823912a2 0x1a12535c5310a35)) (q (w 0x16ac3294a878c52 0xaec23c83dd097e 0x15e2544c38d05f2 0xc2c21c4a8b8792) (w 0x2a3e1df8436951b 0x240a548c2f10871 0x10da481c3e100b2 0x3744c24a938732))) (q (q (w 0x14fc2ba493b9276 0xe141788432952b 0x18fc1f1833b152f 0x2a6636888fd0ca2) (w 0x12fa54dc2bb0931 0xc9c2664a9d8d76 0x2a8621e857a953f 0x137425f4aa389d2)) (q (w 0x29ce3d98a72954b 0x2a9e31580910b4d 0x13e2554c2f91491 0x22f434f835f0946) (w 0x2ab626f857a9557 0x1a5c557c4791549 0xbe4554838b0c46 0x12fa558c6cf08aa))))) (q (q (q (q (w 0x137c3da82f908f2 0x11441594ab389ae 0x1c9c2bd8ab5889e 0x135c55bc7b30f4e) (w 0x14ac5424aab9556 0x1ecc3d384e90566 0x254410c85768a57 0x77c53987a3050a)) (q (w 0x143437181c703c2 0x2546239835306c2 0x2aac3db852b156d 0x299c3d1452b8f52) (w 0x14ae29587ba94e7 0xcf423981130e91 0xbe447e863f124a 0x14ae29587ae950b))) (q (q (w 0x157a555c5a90d35 0xd4c28484a113fa 0x1b4449288ad08de 0xf1c51c4ab791fa) (w 0xd641aa8ab09473 0xccc2954ab188de 0x1e8c44489108a57 0x101c39387050262)) (q (w 0x11ca55cc11f08ea 0x2aee47e892514e6 0x11044654abd86be 0x2ae429582cf157a) (w 0xd7c47e88bd124a 0x1eec3b487a50f62 0x29cc26f89508a57 0xfbc2ee861d0f6e)))) (q (q (q (w 0x232e3da87bb1336 0x11cc1b08a570dc5 0x11545574951823e 0x188c34b82f90d9e) (w 0x25444658a8506aa 0x100c1ff84070e0a 0x249429587a50f62 0x2ada465c7bb11fa)) (q (w 0x1284472495189be 0x254455887b491cb 0x1ec447e89251196 0x14ac3db87bb0f4a) (w 0x254610982609197 0x1b3c22a8ab31541 0x14ae29587b71196 0x14ac3dc854d1335))) (q (q (w 0xb8c16f85089197 0x1434174850a94af 0x2abe53988c2950b 0x7c1a04ab19196) (w 0x42a15ec2bd07c2 0x15343dc4ab3887a 0x14d42af452b8a56 0x194421483dc956f)) (q (w 0x14ac3d582bb0da2 0x1882295c8cb1562 0x19e423a835906aa 0x1e943d887490196) (w 0xec447e89250ed2 0x19441ee83e1012a 0xcea33cc2bb0da2 0x169a465c31f0636))))))) (q (q (q (q (q (q (w 0x1eaa558c33f003e 0x110a33cc99b0cf2 0x192a331c6230cc6 0xf8404a83971562) (w 0xca418a464b87ba 0x88611081f69573 0x2af627e82830f45 0xe5255fc6630646)) (q (w 0x26e28e851b0136 0xe5627083050999 0x12fa17fc2ff0675 0x137c3da84791522) (w 0x115421e857b09ae 0x2b0629587ad0d9e 0x23042af84a9157d 0x1b4445687a50f62))) (q (q (w 0x249423a85871332 0xd7c21e8a0911fa 0x15ec26b8abc8953 0xd7c23a84a9137e) (w 0x10f43dd8ac10f6e 0x23f449286d1115a 0x12a629585871332 0x10f42548a330f71)) (q (w 0x12a629587ad0cf2 0x136a312c6250bbd 0x128c26dc4f90646 0x2af455687b6957b) (w 0x1eec3d287b10972 0xc6c25f4abf887a 0x11e44648ac18646 0x11544cc8abf0f6a)))) (q (q (q (w 0x1e943d886cf0b0e 0x11a41ff84030ed2 0x28cc3dc87bb0952 0x14ac3d6843d0cf2) (w 0x1c9a33ccaaf0953 0x16a43434abf889a 0x2b1626f85769587 0xfb2563c95b086d)) (q (w 0x10dc4ad8a571276 0x15ea49dc7b30f4e 0xc14188893b0862 0xc1626f89eb099a) (w 0xa7c17a81850989 0x26c0f886470bce 0x179e3d287b10a3a 0x182c323c1f30b29))) (q (q (w 0x24ee3b487a50172 0xfb41c286470a41 0xad415f85a11276 0x179c2ab855b0932) (w 0x115423c85510f3e 0x1b4436786bd0d56 0x1ec43dc83050f6a 0x100c1f787690f4a)) (q (w 0x1c144cd83ff07ee 0x1eb43dd8679080e 0x2afc51945e78a56 0x14ac3d6899b0bce) (w 0x113408545e78cf2 0x1eb408f87270c8f 0x23f449284730a56 0x12a42f387b706be))))) (q (q (q (q (w 0x14ae178843a8953 0x10e22f3c3110871 0x132c1314679887a 0x2b2610985449277) (w 0x40600185c90201 0x11c22e4c7910af1 0xa7455b476b8ed6 0x16a434d86b5110e)) (q (w 0x11bc513866b115a 0xbb448d466b8946 0x22b455b479185ce 0x2af431486a10d66) (w 0x128c3358441087e 0x1a8630a82848cd7 0x289e06e80d91309 0x10e2565c2bb07b9))) (q (q (w 0xea40068acd862a 0x27405b4acf886e 0x230204ec0f701f2 0x16a435a40b79412) (w 0x12a625487ae95a3 0x112e22584470565 0x2b4e17f86310f05 0x29d41fa82bb0636)) (q (w 0x23f256ac3b506be 0x13a42ba45b18b62 0x2b5e53d85208aeb 0x10e41c282f11401) (w 0x1aac22a8a01886e 0x2b6623c86d10d9e 0x10dc1c28a090a3d 0xe4406283e295b7)))) (q (q (q (w 0x2b7e27084cc95bb 0xaca570c4ad0565 0x11ca208c411081a 0xcfc08a847515aa) (w 0x18f425c82bb1532 0xd7c47e89250b0e 0x106420b82b29533 0xf1c195889095ab)) (q (w 0x2b8e504851a9123 0x2a64572c5490f55 0x2ab43db87a50f62 0x1d243d784a90f5a) (w 0x1ee254cc7ad157e 0x1eb454c87b515b2 0x15e254cc7ad157e 0x2fc4af4ae78a82))) (q (q (w 0x169c31a495f824a 0x2b7419f82ff00c6 0x1aac28d42ff8576 0xe4431046358da2) (w 0x12407b4ae98712 0x78a576c24d15d7 0x3343a44aef8342 0x134e17884d295e3)) (q (w 0xf8c2a58af10f3d 0xe3415d88fd0caa 0x2b9425487b91532 0x135c5504a998952) (w 0x42a572c4bf1543 0x10f45564af1823e 0x2b2e1c68aca95e7 0x77c28846d58daa)))))) (q (q (q (q (q (w 0x2bde19582b295eb 0x98a57cc95b0af1 0x13ac2bb4afb9232 0x12a42a38a9895fb) (w 0x2a6604885a48953 0x2bfe23d861f0b41 0x1d22580c20f04bd 0x1e541594b03824a)) (q (w 0x1c141a98419082e 0x230c3348b0308de 0x1ea43d987a7117a 0x236a581c3ef0952) (w 0x4443a44b05877e 0x230c32a83df160f 0x22442bc4b0991fa 0x2c261c68b089617))) (q (q (w 0x2c364ad893d0565 0x1eac5848b030f59 0xfbc3dc87af0a92 0x2c3e0d181989607) (w 0x7460e885d70bed 0x15da2fbc44f1319 0x1bc4c24b118a7e 0x137c5884b1380e6)) (q (w 0x1e0c31882fc962b 0xad458383e285fb 0x14dc28d46318692 0x2c5e2a08576960f) (w 0xf0e1e683c311b5 0xaca480c0591201 0x2a541594b19931a 0xa143d14a9592b6)))) (q (q (q (w 0x19a430a847309ee 0xbf258dc239117a 0xbc4318847306ca 0xfd41f88669085e) (w 0x2c2445e86510cbe 0x1ec43db86d10d9e 0xe3425487a90f4a 0xe401780f485fb)) (q (w 0x159c2bb46319136 0x1eac17e84df1236 0x2aea17ec4b90a92 0xbf617e8abb86a6) (w 0x165416080cf07c5 0x10bc0f982f70f06 0x197c1fa83f10a42 0x1b3c58486510d56))) (q (q (w 0xbf43da84790da2 0x1da43d287b1071a 0x15243d5854b0f3e 0x197e4f3843a85fb) (w 0x1afc02989850332 0x135426681a3069a 0x19b427e4b098616 0x1b8c444812f08e6)) (q (w 0x1edc3d185af06f2 0x13341a984d70f4e 0x1b1425487a90616 0x133458484df0f66) (w 0x1b1425487a90616 0x1ee417e87ad0f66 0x29ac2b84b098f5e 0x1b443558b1b133e))))) (q (q (q (q (w 0xf543588b06933f 0x13cc1f88499053e 0x1262279c47308e2 0xad41718a67133e) (w 0x1ea43d382cb0692 0x267e36886bd0952 0x2a541678a6709e5 0xc0425f84d709b2)) (q (w 0x1edc3d1899f05e2 0x1e943d887b30f4e 0x1eac2aa84a90f52 0x1b4435586bd08f2) (w 0x22f433486cf08aa 0x10e2279c7b90f6a 0x12b454a499f957e 0xc0425f84d70a12))) (q (q (w 0x1e9c279899f05e2 0x11e425487a90f66 0x1ee43da86cf08aa 0xbf43d68b091576) (w 0x1ee43d78b030a92 0x13ce029834c85fb 0x15f24cfc3c71609 0xc0c56f4a678da6)) (q (w 0x22de45b847094d7 0x2aee31683650bb5 0xd9455fc5331191 0x1ec43db8a7106d2) (w 0x18b256fc7690f4a 0x2aec161462d8bb6 0x128448d4abb88e6 0x2c1655787ae9607)))) (q (q (q (w 0x11cc584c3651191 0x29cc3b487a50f62 0xffc20188bd0cd2 0xd0c5144b1b8f6e) (w 0xe145244b1d858a 0xc3c5138b1d07da 0xc1426687ad05e2 0x101c38283ef09be)) (q (w 0xbf43dd8b051636 0x1ea43d981470f5e 0x29cc55d43058952 0x19fc251849b0052) (w 0x12a43d287b10f6e 0x22f4334847907a6 0xffc20186d10d7a 0x87c2b0467f955e))) (q (q (w 0x27b42604a278936 0x11cc1a9850909ae 0x1e8451384a114e6 0x19a428e81ed03e2) (w 0x19fc36784550d72 0x22f436886ab0d7a 0x19fe2a8879f08f2 0x189601486250585)) (q (w 0x19fc2ab84990936 0x1b4435e8aaf0806 0xf4c18287b508f2 0x1ebc25487690f62) (w 0xc163dc82fd0f76 0x282a33fc0cd0239 0x2aba1e1c95b0786 0x1ebc17e83051336))))))))) (q (q (q (q (q (q (q (q (w 0xc161938a1085fb 0x2614508c30f0699 0xe8c21d4a279626 0x229618188a49493) (w 0x2782557c3030691 0xddc50a49e186e6 0x298e1538a62942b 0x137c3c88a390565)) (q (w 0x2c16176841a9577 0x230a469c8d30ac9 0x29cc2a3854d1336 0x148217ec7af05fa) (w 0x18a43594a7383da 0x19b633684749637 0x10da4dac2b51369 0x80c3534b1d8746))) (q (q (w 0x3fc45d87a10f3e 0x289c58989a48d4f 0x269609881088f43 0x1d243538705015a) (w 0xf9c1e846a780b2 0x17dc3dd8a710a62 0xb14159839b0162 0x1a9c1a6834f0606)) (q (w 0x10f43d987a70f42 0x12a43d482fd0e4e 0x11d41a988fd0ba6 0x22f433489170dc6) (w 0x2b92058c7af0f6e 0x11e456f8b07084e 0x1acc36789c108aa 0x1ec43db83690c52)))) (q (q (q (w 0x1ebc220843f0f4a 0x2c43da43d185fa 0x22f4334847507a2 0x2252058c7ab0f5e) (w 0x10ac25f43d19546 0x1264250850909ae 0x11d41a983d1056a 0x1b4433484550d7a)) (q (w 0x1ed423c88bd0d9e 0x1eb43dc80b115e6 0x12a43d482fd0f5e 0x11a42018abc8163) (w 0xf442a487ba87a3 0x2bcc3db88bd0d3e 0x10fc3d287b10972 0xf4617e87af0f5a))) (q (q (w 0x11e43d6842b15c9 0xf4436784550f6a 0xbf43dc87ab0162 0xf4653482fc8163) (w 0x1ab21f3c6a71625 0x9c55345f78caa 0x11d41ef83dd06d2 0x22f447e86690caa)) (q (w 0x1e943d88af30f6e 0xbf421f84410ed2 0x1ee4058838d0f5e 0x24c31046a78f5a) (w 0xf7429080270572 0x1b3c32a89c107be 0x1a9c3da847911fa 0x11043b487a50f62))))) (q (q (q (q (w 0xe343d782fd087e 0x1a9e3d687b90162 0xf8c06380cf0b4d 0x2c1c2a584910f3e) (w 0x1a7c32a89c109b6 0x1edc45e88fd0d9e 0xe343b484b915e6 0x1ec431486b30c56)) (q (w 0x1ebc220843f0f4a 0x270458344db85fa 0x136c3da84790d9e 0x266c1fa86290d66) (w 0xe34353846907ee 0x110421f80b107a6 0x1ebc3d287b10f5a 0x29ea058c7b905fa))) (q (q (w 0x2b643da44db887a 0x2c417e843d151a 0x2c63dc84a90f52 0x23b415a83e7069d) (w 0x2adc4ef86c314da 0x187c35986e308f6 0x1e0c314835306da 0x1eec16784a30cd6)) (q (w 0x1edc2a78547098e 0x1e943d884b915e6 0x10f425487a90ed2 0x10fc22080b10a26) (w 0x1ebc17e87ad0e4e 0x13a452d8a2887cf 0xab418b44c78566 0x153416584c71502)))) (q (q (q (w 0x128c4ef8564898f 0xf84067891c8cd7 0xb3c44a82b507ba 0x19ac3db84c7054e) (w 0x2494456847506a6 0x1eec47e86d10caa 0x15342a3879f0f56 0x1ecc3d383e70a9e)) (q (w 0x12a43d487690f62 0x1eb422080b1087a 0x266a1f3c7af05fa 0x1ebc1f3854d0a8e) (w 0xab427743e78162 0x159427b82848953 0x2494456861508ea 0x131e47e86d1117a))) (q (q (w 0x13bc335c1a304c5 0x10f429184368d4f 0x2c41e883e705fa 0xf461c683de8163) (w 0xf721f3c0b50211 0x47c5594523871a 0x2c605882fd0e4e 0x98217ec4a309fd)) (q (w 0x25bc1f146ad840e 0x15b42bf46e3885e 0x2252382c4e90a12 0x1c9e15382e10f22) (w 0x137c3b4c56d0aed 0x164c3d1479f9236 0x2f44a747a18f5e 0x1e9e29e85788f47)))))) (q (q (q (q (q (w 0x2c23d4c53d0aed 0xcbc28440b18f42 0x2a3c15947a18566 0x1ece05383a88f63) (w 0x10da3daca8b0565 0x169435946018c02 0x245e4ad8b188f6f 0x15da4a7c1a50aed)) (q (w 0x604260496f842e 0x277e4b085609337 0x289e2d085e5030d 0x1f5a52dc19509a1) (w 0x1dc1a64a698482 0x29c607d85a694db 0x1372545c0fd0b49 0xc0c4534aa38642))) (q (q (w 0x2a9e0c98262914f 0x1f3c009800f0edd 0x2a3e1e38a8e95b3 0x70a56cc00915b1) (w 0xf245854adf80e2 0x16d40b881c49617 0x2c7e07f87c89627 0x7740e14b218f7a)) (q (w 0x26ce32689b29647 0x10ba592c325062d 0x14d2499c4711266 0xca41894b2795a2) (w 0x1082594c4d5099e 0x2ada20fc41f0552 0x172421b44219636 0x1f3c56c45c9889a)))) (q (q (q (w 0x2c6e095874a95b3 0x2cae137859311f9 0x22ba596c0750385 0x1272457c1cb0946) (w 0x15ea44cc5651132 0x5dc0b84b2f834a 0x2cce33484709663 0x2cd61648073069d)) (q (w 0x2a4a59bc44d0e41 0x135c2604a9392b6 0x2cee10982089673 0xbee17d85d90c65) (w 0x264a319c6bb09f9 0x1cda59ec14d03ae 0x28c0a24b3f889a 0x10e41e08af68147))) (q (q (w 0x2d0e16f8b418876 0x712592cb25069d 0x1bd25a2c1430282 0x72c0e4886306f6) (w 0x135458784cc968f 0x2d2634584c2961f 0x3c25a5c44d1411 0xad424f4b4d85ca)) (q (w 0xd445a1834c969f 0x2d4618584d49687 0x1b9a5a9c1611379 0x7c428f4b55839a) (w 0x2d662f285a096af 0xb0e144862d0585 0x6ca316c9c10a3d 0x7c41124b5b8b66))))) (q (q (q (q (w 0xa3c24089bc96bb 0x2d8622a867a96bf 0x98a5b1c4490ef9 0x5ec07a4b6580a6) (w 0x2da6226843896cf 0x10e41e08a3f0751 0xf0421c4b6b8876 0x4325b6c43b0752)) (q (w 0xb1c3024b6f8142 0x11142f58ac68c0b 0x2942563c9b10552 0x11e42604a5186a6) (w 0x2dce171889a96e3 0x14725bac2e11135 0x12b42844b7788f2 0x133c19484d496f3))) (q (q (w 0x17c03386dc96f7 0x1d5402d86ee96fb 0xaec19f4b7d96fa 0x22d44b487be96ff) (w 0x25a603385d4916b 0xf7a5c0c15f0f95 0x4a43744b83819a 0x133a5c2c7fb0e9e)) (q (w 0x24345c244e389c6 0xcf25c3c11f0112 0x163c52e4b8986be 0x1fd4033874e94bb) (w 0x6142d285e89717 0x3c0048648971b 0x9c43a54b8f90e6 0x50c0a081be84e3)))) (q (q (q (w 0x5060ac800f0012 0x9d613c82750f79 0x98a5c8c1a104c5 0x9d41384b93831a) (w 0x506009814084e3 0x9d6484826f12c5 0x1d7c004800f0c5d 0x1512484c75f0026)) (q (w 0x258e2bd8577079a 0x1d342f0c5e11211 0x924123898104d2 0x4c3bb4b9584ea) (w 0x6240c88009172f 0x9241318b998ffe 0x1f644c08275048e 0x2e561348b9504de))) (q (q (w 0x1ffc004800f172d 0x22de45b8562972f 0x28c25cdc3f70fed 0x8b412f4a31841e) (w 0x2e7e15d87f6973b 0x5d40df4ba18a9a 0x25942a24ba382f2 0x2e962758b3c92cb)) (q (w 0x2e9e0c584e7099d 0x2ea61b0836d1071 0x142a5d5c96b0679 0xbe419d4bad89be) (w 0x10ec5108314975f 0x26dc1048260862b 0x1ebc13b87ca9443 0x2ece15d87c49763))))))) (q (q (q (q (q (q (w 0x13ba5dac2f31239 0x7fc12e4bb7865e 0x2eee05981049773 0x1352594c1931651) (w 0x2edc2bc4bbd8326 0x85e10b8bb78aee 0x70a56fc16915bd 0x24225dfc031006e)) (q (w 0x2bda5e0c1db03ae 0x62c2714af7879a 0x2f161af84729787 0x2e8c0e18053033d) (w 0x5d60bc8175029a 0x72c5e3c4a309f5 0x77c0f089089793 0x2f3602580f09797))) (q (q (w 0x25561ee89550675 0x15ea110c0930441 0x1c8257bc57715ee 0x1d4c28784ad156a) (w 0x23125e7cae70ebe 0x1c042c9812d07f2 0x92c3ab874f04ea 0x5bc3ad854b0a92)) (q (w 0xd4c28088910ae2 0x2cca5e8c75f0ea6 0x164c45e812d07f2 0x92c3a782750e02) (w 0x9ac3524b3382de 0x1d3c352c16f0b26 0xfbc5e9cad50e02 0x1d2c3ab8b330ae2)))) (q (q (q (w 0x1d7c3a9854b0a92 0x140c3ad843d0a82 0x2c5c1978bd1179e 0x15c2599c54115ce) (w 0x1424287857302f2 0x13a45e94bcf895e 0x1d4c1f788910a12 0x1d6c21e84af0ebe)) (q (w 0x19c45be85f497a3 0x164c29f847313c2 0x1d3c2b8812f02be 0x5e436e8749116a) (w 0x1d4c0e38bcb1782 0xd4c3a584af0ebe 0x1c041fc86a48beb 0x15cc2b8824d0e9e))) (q (q (w 0x2f445e785f50a16 0x152c2a4874b0eae 0x12bc21e816f0eb6 0xacc1e785788beb) (w 0xdfc024824d01f2 0x4bc09686dd0e02 0xf3e3af8753023e 0x1a1458383d514c9)) (q (w 0xfd414f86290d62 0x11cc462831b076a 0x270433484bf079e 0x1b3c45e88cd0b56) (w 0x1d3c13a85930b0e 0x1554278875d0ea2 0xcb426b83530a96 0x1d944c4850f0a16))))) (q (q (q (q (w 0x12bc5d687610a8e 0x1d6c2a4875708ae 0xbbc4668b4e853f 0x262427482b30b0e) (w 0x1d7c3a9891b0a12 0xf3c282857a879f 0x14fc0b7875b0b26 0x22d43a7857102be)) (q (w 0x2f040bc817b0e92 0x151c2fa84af053e 0x15e214fc54b0e96 0x24242fa829f0ad2) (w 0xbe43ac429f9666 0xf561bf82b2879f 0xd322fac1830981 0x8ec50e46a58616))) (q (q (w 0x161a3a4c12d0b26 0x1b8a467c479119e 0x15443ab46e3871a 0xfdc1fe87149667) (w 0x1c7c1fc8866969f 0x101c3884b4f969e 0x101c3804bad9082 0x2d3c5d6884c979f)) (q (w 0x2f462a88920975b 0x2f4e43083f90e31 0x201a5eac053037d 0x2e6e2a585511736) (w 0x1d9c5ebc3f70ead 0x70a5ecc54b0aa2 0x17dc2904bd597aa 0x70a2fbc38d07a2)))) (q (q (q (w 0x224a5edc17d02ee 0x28a5eec2a7062e 0x2f7e13082630322 0x243436e812f0eb5) (w 0x1a7c21e8632921b 0x1f4c1af87c48c67 0x2f8e05980f897c3 0x1ca25f2c0670f89)) (q (w 0x150c1594be7889a 0x2b541258be297d3 0x1b1624486c497d7 0x51a363c4890d8d) (w 0x69434741478912 0x1a3e4868b848913 0xc125c2c03b02e1 0x14ec52f43058526))) (q (q (w 0x1c96009872494bf 0x2e0a5f6c37716f1 0x11741e84b8388ca 0x2e960aa8ba487a3) (w 0x2b2a370c45f0dc1 0x119456e4acb88be 0x1c9e173872695bb 0x2caa33fc4650cfd)) (q (w 0x4fc5af445b88b6 0x2d7e2c78bc49657 0x28a25e2c5891791 0xfe44af4bc98a92) (w 0x1b5622f86d492bf 0x2e325a0c9b11681 0xac45634b8d8276 0x23562c488d4958f)))))) (q (q (q (q (q (w 0xaf25f5c15717d5 0xa9c3ca42bd88c6 0x2fbe22287988f2b 0x129a5a9c13916a5) (w 0x118c4aa44a78906 0x1d26135874892ab 0x22ba232c4651229 0x118c53f48af84da)) (q (w 0x287e2c68a1e922b 0xbfa529c58d14a5 0x1c07242ff88ce 0x15c18940e381c6) (w 0x1c92072c4cd099e 0x1174291472582b2 0x19fe13c867e8a47 0x2d7a53fc4591711))) (q (q (w 0x55459e4b5f88b2 0x2aa622f8aa8967b 0x2a22371c45d0dc5 0x16444574a8988c6) (w 0x2af62c48abc915f 0x7da5c4c1a309dd 0x16e403541f78bfe 0x1494564406b8b3a)) (q (w 0x16e623c849a8b3b 0x2322564c30b1685 0xec5984bf189b2 0x2fce0d1819e9663) (w 0x2fca5fac4cb00ae 0x12725f9c1bf17aa 0x56c0e14bf78576 0x12342854bf980b2)))) (q (q (q (w 0x59c4c94bfb8916 0x2ffe02b859697fb 0x68c600c9651231 0x128c4d983e09807) (w 0x26ce2c285830576 0x301626680570331 0x152c4034c07899e 0x274603c89d09813)) (q (w 0x2d12605c4a31105 0x4c3394b458026 0x303643b8009001e 0x303e002830f0b2d) (w 0x2102608c30d1685 0x304e432884f07a2 0x178a60ac2f90989 0x13320b2c1650bae))) (q (q (w 0x13ac2bd4345868a 0x178e1c6851a8baf 0x2596275896515f9 0xd4260bc1fb0e49) (w 0x2a6a502c079140a 0x158254dc7571312 0x305c1304c198946 0x30760ee81c09837)) (q (w 0x97260fc0710389 0x2f044c04c218406 0x9a4130874c9783 0x8b613a822d1847) (w 0x1d3210bc153042d 0x1512612c26904c6 0x12a65db89630952 0x14722a2c16d0389))))) (q (q (q (q (w 0x6944b14c279382 0x1b72615c4a91853 0xa40b24c2d839a 0x30c624d8c2f89ca) (w 0x12a248ac38d1229 0x9a43a681930312 0x30ce13a854b184a 0x2f040e1802b02fd)) (q (w 0x305c119862f1866 0x8b43af81fb0406 0x30940c8818904ea 0x260413082690e9a) (w 0x28a2116c2690e9a 0xcfc260835309ae 0x1a0433d863f08aa 0x1643aa8a9b0576))) (q (q (w 0x18bc5ed84b100f2 0x7ec1018c171866 0x262411684a11846 0x1d7c2a585510eae) (w 0x6240c082750b0a 0x26040c987610322 0x153c61282690e9a 0x7ec254422d84ea)) (q (w 0x2624251849a8b0b 0x1a0615d87548cf7 0x89a325c2bb0c95 0x18fc1a04a9b83e2) (w 0x2434e4bc191fa 0x308e4358013001e 0x309600980090285 0x2c2619c15f0f89)))) (q (q (q (w 0x3fc39a497992f2 0x245623c89148e6b 0x9a40c18b4908c1 0x8ac1ed85209693) (w 0x2a1c2554c35893e 0x20cc17c884e986f 0x30ee1be82b29873 0x8922b7c56f0aed)) (q (w 0x11e40af85f50b5a 0x2a1a2d6c1f104ee 0xb54255831d0766 0x127c26285210a3a) (w 0x11e40c185ad0936 0x270430385ab119a 0x57c0f882250c06 0x2f438845ad84ee))) (q (q (w 0x57c51a4603819a 0x1ef40c187d0946b 0x30f62c585b0950f 0x3c00980090cdd) (w 0x4c00489388cdf 0x162c4624c3f801e 0x2d761348b5c9883 0x14019819f0381)) (q (w 0x1c1c05f87c69887 0x217c61f46038c06 0x2e3e0098b8e987f 0x1f5a5adcb5b0bb9) (w 0x3fc3b24c4582be 0x31261bd850e988f 0x312e15d80670681 0x126a626c0cd0451)))))))) (q (q (q (q (q (q (q (w 0x7bc11542eb85d6 0x313e24385de83df 0x314606c80dd0285 0x213a629c54112ed) (w 0x19c4194c5581fe 0x316603388fe98af 0x2d5a62dc6551825 0x9bc1164b57871a)) (q (w 0x317e13d822c98bb 0x22264ea88891005 0x6dc230815f0fa1 0x2040bd81e498c3) (w 0x8f450e4c63810a 0x31960b481c2943b 0x13fa633c05b0ead 0x2af42394c699612))) (q (q (w 0xffc201862b06ca 0x249445685650b52 0x161c47e86d11332 0x15841ff8b2698d7) (w 0xc4426a4b278aca 0x31be0c381b298db 0x2322530c40314c1 0x64412f4c7187fe)) (q (w 0x31d607f883e98e7 0x11fa63bc15f0935 0x18ac1ff88c30772 0x128c6184c798b52) (w 0x31ee03a86a49863 0x70263ec36511e1 0x1ae45934c7f832a 0x32062d584c0964f)))) (q (q (q (w 0xd32641c07913ad 0x942642c06f061a 0x2102128cba31602 0x1640e14c878256) (w 0x322e06485949913 0x13ac2bd8a851569 0x92c50e884c991b 0x17f429e80b30436)) (q (w 0x1f8413481d703b6 0x2a84239421b838e 0x186c4cc892509fa 0x151c4ac46198c32) (w 0x18661b68619050a 0x9a40e3821b1092 0x1fdc2c987c70fc2 0x323e13485dc8437))) (q (q (w 0x2fcc0ad82571225 0x14e426f84c9109a 0x1f842bc857b191e 0x53c0b84c8f8f8e) (w 0x14bc1d380f49923 0x17f423e804d02ea 0x137c5f98c431922 0x40c4cb8a850ae6)) (q (w 0x323c226844f156a 0x164c4078845191a 0x4c4378821b0fee 0x1862081c16f1082) (w 0x164c0818849039e 0x4c40b788410de2 0x40e3fb87e104d2 0x15e40bac44d18e9))))) (q (q (q (q (w 0xe9e05681048437 0x42a23ec0ad01cd 0x1d5c3f0810302ea 0x2eb446041038e66) (w 0x9a42988539109a 0x21042c9821b02de 0x1fdc388823b0fc2 0x1ccc08187570f8e)) (q (w 0x86e06489e28207 0x20fa297c3b30a6d 0x147c1c280ff086e 0x14c413486cf1382) (w 0x1f1c42581f10af2 0x18642c988408c33 0x1d5c0b787e10fee 0x27c08641038206))) (q (q (w 0x14942bc420d841a 0x40e0818733041a 0x1f8408181750e65 0x1fdc3ab8c870eae) (w 0x5d62c48c188207 0x2d0a106c6c9107d 0xb54255461993e2 0xaca364c49b093e)) (q (w 0x1cce2868997065e 0x16844f1c0fb0b29 0x310e0618c8a9833 0x1d5a63ac47b0935) (w 0x14fc4f04c8b8256 0x14742978520991b 0x6e400f89ba8a5f 0x2034489822904aa)))) (q (q (q (w 0x323e13487811086 0x1e04421880d1375 0x26ec54c860a9377 0x1324647815d0bbe) (w 0x164c13485dd0b66 0x21043fb884d12b2 0x1f1c08187ab02de 0x203442187810fc2)) (q (w 0x9f412c81b282bb 0x13242a3884b16ba 0x9a40af85dd0b66 0x574420859302de) (w 0x1eac3e387e10fee 0x1842d241038206 0x1eae26f850c82bb 0x1cca3e3c6030ead))) (q (q (w 0x5742ef4733878e 0x176c32d840a92b3 0x6840d284d09377 0x143c2768ae09533) (w 0xdf41ea4ae18a1a 0x15da570cae107ab 0x9642604c8f8a06 0x324e23c85209923)) (q (w 0x83646c820d1559 0x30f412a8aa30981 0x15ec298843d0a3a 0x324246cc2690aee) (w 0x16a434d88d909ae 0x270422a87811086 0x1f8413485930d9e 0x273c106884708f2)))))) (q (q (q (q (q (w 0x21040b7821d0eae 0x1fdc42688490206 0x8342a58102841b 0x23662c98b26841b) (w 0x30c2593c4a318d5 0x1b4446c86bd08f2 0x1e0442184a3117a 0x164c081821d04d2)) (q (w 0x2f1a46cc7e1109a 0x22f434f891118fa 0x210c618c59304d2 0x31ae25c87e10f02) (w 0x9f42c98269164d 0x12e43c08843101a 0x21040b787e118d6 0x10f44614b27909a))) (q (q (w 0xffc29888d498d7 0xda426b8c690aee 0x1a7c2518911178e 0x236413e8593117a) (w 0x9a43c08843101a 0x1f84426884102de 0x8343fb8b27108e 0x236621e85b0841b)) (q (w 0x2c9e0a98541176d 0x836081854b0419 0x1ea44f58c0513f5 0x83426f81a902a6) (w 0x30162a781028f53 0x133402b89650331 0x1ea460289eb13f6 0x66626f820d0352)))) (q (q (q (w 0x1e0425c81cb1861 0x212442687e11086 0x8343fb816f1082 0xedc29a41998332) (w 0x1bc229ac5610aca 0x2aac26e47a998ce 0x17d4262831d1557 0x13c4602884b08f2)) (q (w 0x11540c187811086 0x1f84134816f0d9e 0x31e2602c8410b26 0x72c488836506d2) (w 0x22f435c8c051092 0x9a43c08843101a 0x2134420859302de 0x1372602c8470fc2))) (q (q (w 0x4c40854c31863a 0x1fdc0cc8c0498cf 0x666081854b041a 0x11e436784550989) (w 0x21046458198841b 0x944f141998fee 0x250403381b90baa 0x1b22602c2690b0e)) (q (w 0x31e62d48c698d0e 0x15fa63ec2691179 0x321c3ab4c918426 0x2f8e1238be2990f) (w 0x7e264ac23d0e51 0x7244f941f98bfe 0xaec467887c8bff 0x326603c81c2992f))))) (q (q (q (q (w 0x326e144828d07c5 0x56c0d781c30161 0x7e264ec1c700b2 0x16d20fcc13d012e) (w 0xaec4f44c9f80ee 0x328e02480f49943 0x307a652c0630201 0x2e2c2ea4c1f8326)) (q (w 0x712653c74f0162 0xd7c37d4ca980f2 0x22025d4cba90dde 0x11cc238836d07ee) (w 0x32b60308a8a9957 0xdec25781e10a1d 0x6240ea81c0995f 0x2f965f2874a9963))) (q (q (w 0x29a64ed8a690e0d 0x8fe4ed823f0e15 0xf4c30180c10e01 0x138e0c784e293b7) (w 0x70a659c0670239 0x309265ac1d902ce 0xaca612c159001e 0x254a65bcab50efa)) (q (w 0x784392495382be 0x10a41ef4cb983be 0x32ee47e88c30caa 0x32f60af82bb119d) (w 0x1b925c7c873171d 0x2ae265fc6ff047a 0x19d255cc0570996 0x325c44146758396)))) (q (q (q (w 0x1fec13687ae992f 0x261413687769983 0x1d143ae8266930b 0x21042c987f69987) (w 0x10bc04c8594998b 0x1caa19bc065066e 0x3fc3a7472b8e6a 0x18aa663c7f90e6b)) (q (w 0x3fc3794cc988ca 0x1f9c3b882669997 0x333e62a87e4999b 0x157a668c44d1559) (w 0x1fe2669c4870906 0x9640da4cd581fe 0x331e66387d899af 0x1f2266cc9b90455))) (q (q (w 0x313266dc83f019a 0x10c03f4947928e 0x9bc4a3828499bb 0x99a4a3c12b0b26) (w 0x1dca66fc8430f02 0x2ad40834ce181fe 0xcbe197810a99c7 0x3ba672c44707cd)) (q (w 0x3fc42d4ce78166 0x188c322837099d3 0x27764ee887c8c8b 0x2bda63ac61f18e9) (w 0x9245754ceb89be 0x21b43c9826695d7 0x16fc06a4ced84a6 0x16fe438826681ab))))))) (q (q (q (q (q (q (w 0x3ca677c0c91831 0x9646024cf18166 0x301609585930b42 0x2872679c3730e09) (w 0x312267ac58d0396 0x2fda258c1e10962 0xfdc2b24bf782be 0x127a624c593047a)) (q (w 0x32543a14cf78576 0x1f1411e883c992b 0x33ee226857a99f3 0x33f61fa83591189) (w 0x3c00480130ccd 0x7c41c6852099ff 0x71c02c80849a03 0x341602580809a07))) (q (q (w 0x1482683ca090ac1 0x342e2168d099372 0xd640b083890c41 0x2b7446783dd05ea) (w 0xaec1fb8c4b16fe 0x1b4432885870c7a 0x343607f87d885eb 0x3092687ca5913d5)) (q (w 0x344e0be8d118342 0x16e264bcc971079 0x4a436d4d1582be 0x34660a98bb69a2f) (w 0x21e2616cc2d0ec5 0x1c8268dc7eb0306 0x311c3f64d179a2e 0x2d565aa87ea9a3b)))) (q (q (q (w 0x1fc192804b0701 0xfdc3a14d1f810a 0x348e23c85f49a43 0x1c2a692cce90fdd) (w 0x1c02693c12b024a 0x32ea694c12b025a 0x1e1a65dc3f9017e 0x34ae009800f0012)) (q (w 0x20f267fc86f19fd 0x1b9a696c70f080e 0x3fc42b4ccb9996 0x34aa698c7eb1a5f) (w 0x101c36c4d2b90a6 0x11cc69683610dfe 0x3fc4184d3388e2 0x34343fc4d358fbe))) (q (q (w 0x19be39d866e9a1b 0x1b442ea86511205 0x240e1858b0e8e77 0x1cee46283530e75) (w 0xc7c45683b90841 0x1b4425188d506d2 0x259269bcc411186 0x137c603496582a6)) (q (w 0x27c64f88c0e980f 0x10dc1308ac70f65 0xd7c46247b3889a 0x47402d8cca958f) (w 0x108e15684229997 0x34e641d83610df9 0x34ee2a8854b1099 0x2eae33483611755))))) (q (q (q (q (w 0x130269ec19709a9 0x11e421e84550d76 0x253c5db46bb8306 0x34fe25188d2929f) (w 0x1fb2635cc6b0af1 0x19541e84d4181fe 0x27e625189f89a87 0x2802365c4a30d95)) (q (w 0x1d0439e8a0188f2 0x1aa60c186a89a8b 0x211a47cc8f90db5 0x6a44444d4797a6) (w 0x313e09c8c4e9113 0x11824edc21d13b5 0x118c5bf446184d2 0x2ebe22f8bae96ff))) (q (q (w 0x298a3cac2a30f29 0x118c6254a638546 0x31662338c589897 0x298247bc59111ed) (w 0x16245e3445988b2 0x2676136899c94c3 0x264a4fcc58913f1 0x9b42ff499397f6)) (q (w 0x254e13b89528bff 0x2aaa5e3c27719e9 0x9a46304aab890a 0x28d613b8a3498c3) (w 0x2b8250ec26b1439 0x119c4b44ae182aa 0x115e22b8caa88cf 0x2f024b4c4631979)))) (q (q (q (w 0x117c19b4bc188be 0x10866698420866f 0x2a6a22fc2791899 0x9b447b4a9b84d2) (w 0x11662c5845891ef 0x19d2537c27914dd 0x16342ff46758b22 0x117622e85f68bff)) (q (w 0x1cca2fbc58d1439 0x77c570473397f6 0x119e13d8466943b 0x192a4b4c27712d1) (w 0x8d4130446388c6 0x192e1b0833c846b 0x2b32570c36116fd 0xc541d483c1055a))) (q (q (w 0x209c291880c959b 0x68c6124c4d8512 0x15e43be8be89957 0x8da5f4c15712b6) (w 0x6840ce4cbd82b6 0x13fc31b8b7e99eb 0x1bfc1fe86d88c6f 0x352631e8b7e8db3)) (q (w 0x60c68d81cd0df1 0x350e6a188fc9a97 0x2dfa6a6c2bb07c1 0x326c4064d4f86c6) (w 0x35460b389669937 0x1f926a9c2030289 0x21323f0c7e107ee 0x345c39b4c97992e)))))) (q (q (q (q (q (w 0x126c01482c29a2f 0x19ee33d87629aab 0xd326abc5330585 0x13462688d598376) (w 0x30fa485c90b0ec1 0x356e2fe8c0d07ee 0x220442483f710c5 0x1f863f087ee9abb)) (q (w 0x2f7a6afc15b13ad 0x3865df80e1002a 0x2f525efc1891849 0x1b463f4bd582ce) (w 0x35861af8b7e98ff 0x1d3a6b1c241115d 0x302a693cd271a52 0x269c4c24d2987a2))) (q (q (w 0x23541dc88c8930b 0x3596251888d111e 0xfdc6b3c5510331 0x35ae62e87d89ad3) (w 0x1bc6074d6d84d2 0x35be4d38776981f 0x35ce62e8d718c1a 0x35ae1348d6b1302)) (q (w 0x319a6bac9a70ccd 0x328a6bbc72d087a 0x63460d4ca38492 0x6342544c1b84c6) (w 0x7ec10281451482 0x1fcc13182610406 0x10f41f48bc49af3 0x2354461869f0a62)))) (q (q (q (w 0x98c5c4857c9af7 0xb161628b0c9afb 0x1d943ab8d430eb1 0x65c0c68584961b) (w 0x63651f826304c2 0x50c1028d431051 0x6d22c2c26304c2 0x17742c285b3022e)) (q (w 0x6041018bd10f0e 0x94c661826304c2 0x50a2c2c0b10396 0x330e13182610406) (w 0x35e40c685851362 0x22f46bd45859ad6 0x35e600a8cc29a87 0xfdc0c68bd197a2))) (q (q (w 0xbd20c6cced0b0a 0x10f447542f580ce 0x10f43b545858fea 0x1dae21d8439070a) (w 0x2842336c66d09fd 0x121446448eb80de 0x2f141b2888d111e 0x1b4434f89110d7a)) (q (w 0x284625181cb117a 0x42a6a1cd691a85 0x35ee040804b156a 0x35ac0588d43198d) (w 0x2b1c2c24d7f831a 0x2c22c2cb9b1186 0x35ac6bf85851a86 0xf9c1594585831a))))) (q (q (q (q (w 0x35ec1bc8375156a 0x1b2a1bac01100de 0x1d7c1ba875506be 0x4ac693868f0e42) (w 0x2c466383e78396 0x71c3654d43823e 0x1fd402a8d1f06be 0x1cb422683750872)) (q (w 0x47c3ff8d270d1e 0x161408f83e71a86 0xdd60c68d6b0162 0xbc418586a91001) (w 0x11c469b843d0872 0x22f433487fd0fe2 0x1fd21f3c6cf08aa 0x1fe45cd83e7158e))) (q (q (w 0x1f64058874f01fe 0x16160258ce287cf 0x47c69383a70e59 0x6346b5877707ce) (w 0x14cc46a43e786ea 0x284424283ff1a6e 0x1af41b48bc5111a 0x22f436886cb0d3e)) (q (w 0x3ba354c4a30396 0x2c2508c0ad0262 0x1aa66b583e70d52 0x284468fc0ad0b09) (w 0x1a3c3af872101ae 0x8e431780151a4e 0x11b4251811f11a6 0x72c354812b0d96)))) (q (q (q (w 0x35ac058837507ce 0x6e424b834086eb 0x346c41c84c500ce 0xbc4188830d10f2) (w 0x1aa6226873e87cf 0x1d8c69883e70872 0x1b3c31f85b308aa 0x35ac05888fd0bba)) (q (w 0x8321f3c375031a 0x20e452188791a36 0x21fc1ee8c4b056a 0xe141d083a30332) (w 0x10f421c843705e2 0x18fc62088c306a6 0x1d8c6b488fd0caa 0x10da6a1c66711a2))) (q (q (w 0x21fc1d18d7b8d52 0x2c41f38d429aff 0x6361ba818d1ad6 0x6341f3c12b0ec5) (w 0x35920c6c3751006 0x1ae466986d10d7a 0x230c1b28369117a 0x2b4429a43759882)) (q (w 0x35966b483749a87 0x35926c0c4791499 0x6546364d838c1a 0x6346b58d82832b) (w 0x360e4078cc298db 0x35941ba83f717a1 0x30821bacc6d1ad6 0x4ac3904bd18326)))))))))) (q (q (q (q (q (w 0x4ac3174c6d8e5a 0x36166b8860d1acb 0x84408f810518d9 0x4ac4bf41058416) (w 0x25fe1fb83df161a 0x2004586c4791009 0x1d5233dc67b0256 0x27c46c3c7f50256)) (q (w 0x127424d82bb0cf6 0x19ee4f5823702b6 0xf7c4bf83851109 0x31b4082867b0172) (w 0x19542a7819907ee 0x128c36886bd11fa 0x6641fb8d3f0472 0x1dda082cd850aa2))) (q (q (w 0x416082867b9aca 0x3cc025899519c5 0xfdc69f82391422 0x154405680150332) (w 0x349c06b8c6d0d1e 0x540068cc3023e 0xdd40c68d6b020a 0xdd63068d30820b)) (q (w 0x90438d81311a09 0xeb41dc82b31182 0x2ea422c873f0cc6 0x15418683071072) (w 0x10f41a9831f0872 0x21b441188c31882 0x22f4334801110de 0x15446ae4307884a)))) (q (q (q (w 0x1d8c4018375060e 0xdd60828d74860f 0x20e41858d8110f1 0x212443f83dd0576) (w 0xbc41c283a10746 0x10f46978439086e 0x115447e86551186 0x199c6b486cf1382)) (q (w 0x1d8c18383750fd6 0xf9c6b5818d020a 0x14ba082c1051006 0x21f423c818d95a2) (w 0x7b410281971106 0x1b3c4e0826104c6 0x1eec13688750f36 0x2d6a0cbc82d1986))) (q (q (w 0x277444584c5092e 0xc34188883d10fa 0x228c226843905e2 0x1b3c31f84550e86) (w 0x1eec0e5826d11fa 0x201c0cb88071102 0x27741064205820a 0x29d441e830b10fa)) (q (w 0xbc41d08883109a 0x113421c8437163a 0x18fc3a188a110b6 0x201c3dd826d11fa) (w 0x22040cb82050ce6 0x18340cbc105100e 0x8144168cc2840b 0x4144518205820a))))) (q (q (q (w 0x21dc03b8c10860f 0xc1c0828197105a 0xaec465866286eb 0xed447e863f19fa) (w 0x2b1c45e866916be 0x129433143e784d2 0x125e27e84ff0646 0xe7c43e8a011105)) (q (w 0x66421c84370622 0x20f45af843d07ce 0x2704183842506ea 0x22f4367866908aa) (w 0x9a444088751056 0xc4608282050fde 0x220a1bac44d0e85 0xad40ad88cf0a9e))) (q (q (w 0x1a941a7887d13ae 0x115c1a986ff00ea 0x9a445e86690b62 0x29ec1ee44578fde) (w 0x1bfc03a834f056a 0x10f41a9836d08d2 0x73c4d286fe894b 0xfc43a18497015a)) (q (w 0x10f425288c5175a 0x201c43a882b08ae 0x21341888673032e 0x23f432a88bd0d3e) (w 0x220410287ef04d2 0x65e1838425020a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(53,193138595101796551330933891078),(77,916177787583101432530488442964),(78,534854176828936409132123234440),(81,873796744135131270),(88,95663820357678),(91,66495642990274712118476856),(106,118477903405421912725274630),(112,7896048733446774915223),(113,117659959230615),(114,8707921672962785788108),(128,3320711202731244797958),(129,117660227911766),(130,614090801786837377805076668510),(155,80273610948643),(160,8412526042313250930856),(161,873792345753075846),(162,873796743799586950),(163,1859799),(164,26911473698),(165,873797843311214726),(172,107214464712872),(174,122406174417886809864421391),(178,3689592034413173293062),(183,95),(184,100066833784966),(186,1693419988130340920),(194,163831125229611),(195,163834346553387),(198,111830066050899828258783266),(202,1058470171944280203),(203,41210936177538173938339464628633583648),(204,14362820694),(205,1053944579064430763),(206,1053937981860438154),(207,1053944578930204810),(232,4132521059414798778384),(243,131953275027600),(244,128650578780224),(247,93694038682141518159069203),(251,19949416089176351397003270),(252,513446645296685062),(258,614090801934632010075498881118),(259,8965991420966902775942),(260,1089971177462849682),(261,1089973376486105234),(262,38689869460741928929181738),(267,131957100322997),(269,3689646082556168495127),(272,1378133375638200343),(278,516126),(282,12550856855),(287,136349642858551),(289,1116958682111197208),(296,9150427335406826897560),(307,6711361570),(308,516155),(312,12483739711),(313,12483674175),(314,1491007),(335,136905372303390),(350,103375480398456633684475911),(353,247614002861602096447494873094),(354,68916852360328629752225986),(357,7896143326083192258754),(358,117661570228358),(373,170981038243878),(378,95792025192688874986586170666134926315425238509436959),(381,3689754181594428039202),(382,13577380165530570850352),(383,3813882065300745528671451802935509176373493791),(386,1026942225639629000),(387,614090803078330142645491081310),(393,981897982156300426),(394,1053962723422486666),(395,1053962173263995018),(407,130305886519453),(411,64640729236572871077548868048787881999),(418,8707921672962181816463),(439,2028478670243140771177216585777168),(442,136354274697336),(458,1085496717980950733),(459,12470512453668838203410),(466,1089990970954121427),(467,87971467567251),(468,1089988771796639890),(469,1089990970819895442),(481,596758131740157355007223070914),(487,981843547941068830),(488,12618090910408166268950),(490,8892357580805304238225),(499,174243349237442104375818538181503387918368),(500,16376365165),(509,36573695793025475137781794),(520,9187505488733838868674),(527,136354006220952),(528,62476312249936261170533370821792563266),(529,1117012018358452376),(549,8412710713539151020189),(554,3416427),(556,12987052816778052313120),(557,235301998436383),(558,34760233285634986286137366),(559,11437373169657520111647),(560,11142315338119512449038),(561,465561775529085388878530137027915878514722),(562,8296213655892576266989453028089870),(563,4722722293080878473238),(573,194621209395299),(574,64684246671374755394920582),(575,1693419988130340952),(580,130307833077937),(595,4464584989983174574114),(596,9150675063626861543596),(597,1621361844068098120),(600,1085481323140030609),(601,136355549880520),(602,136355549880488),(603,136355079848104),(611,21270102383924464616588045829473239072),(612,3547447),(616,71335294263840300300902575),(617,1062978719843696715),(621,14697603155),(622,200118633341004),(625,1085496717980688557),(626,1612355194636222534),(631,1080994218401956012),(633,936862535503929483),(657,12618090910408166268998),(661,14698561611),(663,13726043988680449474610),(666,113652751997893262736949304),(667,204517216788564),(674,824254950485901447),(695,136905037258937),(698,134156593627341),(704,120958024523918),(706,564559296720049967720100405385),(707,233105055793214),(714,1751936541212688390),(715,963884133267914886),(716,1769950939722170374),(717,13872496542762679066649),(718,136355885252787),(719,1058448728514674830),(720,26039058466),(721,4206308040657774854162),(722,1823994135250616326),(723,1842008533760098310),(724,27448344610),(725,3481963),(726,19940752691209069290901817502598619183),(727,1026941125121343682),(728,38689205319407381120532512),(729,3547439),(730,96218677321870),(732,1612351895698735142),(734,3186967),(735,133048557846562),(738,3514649),(739,3547417),(740,133605361148061),(741,3383583),(745,3514655),(746,38689094494794762149871630),(747,16175038637),(748,26643038242),(749,14499591248083033849922),(750,237503102304318),(751,27112800290),(752,842272098110210078),(753,13651113095330339184727),(754,3186987),(755,129207382007947),(757,14765695187),(760,166584602312766),(761,2744623),(762,13355929156955920621615),(763,4464535439940503601184),(765,3186995),(766,963869287847886934),(767,96718529974000387191210001),(768,9039994588188481601682),(769,963870386016215063),(770,1085481323139809415),(773,38689094494807957900247062),(774,12550791307),(776,11142112673937257521194),(777,80273610948709),(780,581900735574761486513669161099),(782,3547457),(783,3187043),(784,247613398103517356855681761286),(785,14647165200672710262850),(786,30226318681666765529079842),(787,3318099),(788,14942313105852063088706),(789,15052993570294320398402),(790,1878064824006098994),(791,80273610948638),(792,65289890366482862352572564),(793,15200693639617622704176),(794,38689906390261073732845630),(795,316946806048776088133296324622),(796,2842959),(798,3481935),(799,3514703),(802,2271877489007275099306782794203152),(803,14698152093),(804,1089951383434608754),(805,100948885029553636389298190),(806,3383639),(808,3449175),(810,3514711),(814,3383643),(815,120410080764051),(816,3514715),(817,30226576990133590396829762),(819,1080944184179867760),(821,15906332845),(822,2596428235151942711924782415609888),(823,98967590600860),(825,1116972981198831736),(826,111225344855148633803726895),(828,14698496093),(829,657601420891791393),(830,2941263),(831,10551929453568162258958),(832,113255536713758),(836,3383659),(837,2973999),(839,1179681),(846,1053922586415644778),(848,124524082079557739037982752),(849,4722762847470307696671),(850,1058466322915647630),(851,1080994218401956027),(852,131956228186224),(853,3449203),(854,1094481374629412998),(859,136355079839911),(861,15385102530261027348527),(862,3449191),(863,114363102478471),(866,2040035),(867,1859767),(868,13283268087715690463270),(869,38690090848692411610677296),(870,63228361498675),(871,228707009282110),(872,230906032537662),(873,136355885244595),(874,38689869388681037228924990),(875,13577587343758350753872),(876,9150269686874108518416),(880,12322906976431727312975),(881,34760011924705551143452694),(898,9187564037178396377293),(914,1026919683100868776),(915,1085487371528036553),(917,119859250954271),(921,8892326058356624605360),(922,6107430971),(925,34396370779552746250343794276424736790),(931,1085489020191482032),(932,3579091724402445123609),(948,136905037258969),(949,4442347869664792435880689844617238),(951,819735405792378934),(953,837749804301860922),(955,80273610948672),(958,16175038669),(961,14315123807345938333762),(963,981864992377716826),(965,1630433364417462346),(966,176480206962750),(968,132506923507913),(970,986405980098650317),(972,16309256405),(974,9150670553428419780808),(975,1121528814138761424),(976,596757225045801650684908077250),(977,232749654376493142173167067150),(979,16309256373),(980,963849490866233359),(981,132506923434160),(984,68916889271833924258562242),(985,1089991520709730461),(986,8412706208840280506562),(987,1679878947174760454),(995,963870386016665623),(1008,1117010367815032890),(1090,14698561693),(1091,200118431989836),(1092,131951059410991),(1094,24025825347),(1095,24025825315),(1096,1026942225639678146),(1097,113813011112078),(1098,8634058125577939419334),(1099,91276186993368266130579473),(1100,38690090808156715758321702),(1101,117661167575174),(1102,136347026006112),(1103,1116994970223075359),(1105,136354073100408),(1106,1058459725644046478),(1107,1058459725644292241),(1108,2941215),(1109,2596381181641910286021285139103758),(1110,3449209),(1111,36574175403855695988514848),(1112,8412692696941886718105),(1113,120410953302163),(1114,12215238719),(1115,2596448045819348736855267885908000),(1116,12986944725439260139551),(1117,10551974489564368805902),(1118,227057741840446),(1119,3088695),(1120,38690090862203211029659704),(1121,38689205319407381657403424),(1122,38689205319405182097276960),(1123,1080943081916342302),(1124,3689727158896883679266),(1125,12322848430735546228806),(1126,3481959),(1127,38689869460741928660746278),(1128,131956026589296),(1129,38690090808160015501213752),(1130,4464634545523202392126),(1131,15200693644017212915768),(1132,66797874337091977818390560),(1133,1058466873409683663),(1134,129205167079599),(1135,15839617219),(1136,1026940026280878283),(1137,68916778559838786648817806),(1138,132505110683753),(1139,8412670175645416308881),(1140,990879889489076371),(1141,1058460275534078091),(1142,3547423),(1143,1531947),(1144,490950640211165218),(1145,11409293370),(1146,133603213631658),(1147,11806425149669892284448),(1148,1080949682140356689),(1149,16308986003),(1150,235304079048766),(1151,232747236229651964539936358414),(1152,113813010046991),(1153,71032730817082911062605962),(1154,1058439924568932382),(1155,6443196475),(1156,98967590600734),(1157,91282533294896190184472590),(1158,9664208929),(1159,911162559004888571988586995760),(1160,68457696234288978104637167672406442016),(1161,11437526296992653131814),(1162,34760565385577307505877071),(1163,9187505489832612266178),(1164,16375980203),(1165,132506923630800),(1166,247615514129579597174357114886),(1167,132506923581642),(1168,963850593868234838),(1169,55314591967526261657600136),(1170,3514721),(1171,2892097),(1172,1056798),(1173,10201604120),(1174,1278081),(1175,3449143),(1176,15532437764030356307990),(1177,2596388618048186549767876863672352),(1178,12483305530),(1179,14630789210),(1180,80273610948704),(1181,130307900137659),(1182,120960977592525),(1183,14698537165),(1184,3481903),(1185,229),(1186,3383607),(1187,240186664156269352916145717279),(1188,10588710352276196474902),(1189,1876188),(1190,2810143),(1191,134156526633137),(1192,16443203765),(1193,4722789851474409414670),(1194,26599578134329822517215302),(1195,529900599740840194489595379726),(1196,30225580672271335293075471),(1197,1026942225773822146),(1198,1117010367546597430),(1199,38689205287875585987829785),(1200,136351656443961),(1201,136355684122804),(1202,136355684163757),(1203,1058448728581857446),(1204,38689869460738080973971503),(1205,3383631),(1206,2892111),(1207,15839207605),(1208,968388282987126926),(1209,2744607),(1210,16644964481),(1211,2031745),(1212,102266259095598),(1213,132506990280809),(1214,196828218540102),(1216,1425471),(1217,1612355194635993126),(1218,6899906537965954842687),(1219,128650578780190),(1220,133056611246110),(1221,128650578780256),(1222,16711909589),(1223,1044949474571321408),(1224,932347939015483531),(1225,1117025214578163880),(1227,132505715417264),(1228,3481969),(1229,1630397080600928354),(1230,96718788228417968880746513),(1231,1058466323519676623),(1232,972895730300797011),(1233,6494024117452704669832),(1235,12550856851),(1236,833263249520951440),(1237,64987400504012844940984455),(1238,1080959577744744497),(1239,968387732895285383),(1240,1794243),(1241,299615644908484953375173443606),(1242,113808983597127),(1243,12550873269),(1244,1531955),(1245,2434136767347830231678982132613144),(1246,450396248902615046),(1247,113643749955256794804297784),(1248,3416435),(1249,91277847263391892178780174),(1250,3039591),(1251,1117021357562339383),(1252,136905438937174),(1253,16711041110),(1254,8053997654),(1255,7651115062),(1256,936862533691826311),(1257,1053944579265749130),(1258,1080943079768596527),(1259,8633913992245169733770),(1260,12550594707),(1261,83568722632727),(1262,9150639005139001606187),(1263,931005869658613443843792371808),(1264,8892357580805304344770),(1265,14351864159359312584710),(1266,113257751429198),(1267,14161502355),(1268,1612342547366469679),(1269,1982691),(1270,12550815787),(1271,1058466322848465038),(1272,1058470171608998027),(1273,792320315233275877971072516128),(1274,121510733398094),(1275,120410617790542),(1276,13577348635934058733585),(1277,132506923581610),(1278,1933429),(1279,1666466560019808306),(1280,13652221038571153154155),(1281,1053937981860438159),(1282,932356185352691847),(1283,1058448728581857422),(1284,1802357),(1285,134156593750236),(1286,133605361377482),(1287,66524279136286),(1288,55616380669045303061651592),(1289,8053850166),(1290,1085485721589465289),(1291,14765433011),(1292,136352528539703),(1293,13651108582383788974135),(1294,9187564032778806075537),(1295,4888645085047202400040100240490528),(1296,1089973926577488018),(1297,8412701701392228221122),(1298,958557),(1299,477436539975327778),(1300,9150670557827808493768),(1301,120410617798795),(1302,765670764820422699),(1303,1017924577869512768),(1304,101716972798010),(1305,133605428519127),(1306,3837238050095519621142),(1307,1914089222441615402),(1308,15839469781),(1309,129207784259659),(1310,450396249506594822),(1311,16308986039),(1312,15772115083),(1313,1058466322915647686),(1314,6715263390866586460175),(1315,6715398548333900587023),(1316,133605361270931),(1317,1526756559844163590),(1318,916185041101089603360561643579),(1319,13873055053439984148568),(1320,132502963167313),(1321,62480206769714182103696266515259326489),(1322,129207784562893),(1323,132506990485703),(1324,16712098028),(1325,1062978718233125003),(1326,13577312604388730871887),(1327,133606502260949),(1328,1657391190910009392),(1329,1058463574136578253),(1330,891425031574052343069222174790),(1331,1117022464725639347),(1332,1116992773347090489),(1333,1085496717980852429),(1334,936862535503962251),(1335,11437373169657520209951),(1336,15089733922307694649350),(1337,1666430276136091730),(1338,12322934001328026411082),(1339,14765662413),(1340,16712098012),(1341,14765744211),(1342,133605428519125),(1343,12322934001327489499150),(1344,7896143326083259367563),(1345,579421832738870292026138099906),(1346,132506990485680),(1347,8633913996085943459883),(1348,34760602292575703849951311),(1349,14942272563556993196038),(1350,129207382008015),(1351,14698619093),(1352,14765744203),(1353,8412701704141745488066),(1354,75264340161154582289383618),(1355,120960976576587),(1356,129206173704365),(1357,11437499272096421175318),(1358,1630424018568626250),(1359,1062978719844114637),(1360,893021),(1361,200118633341009),(1362,110025605532102609328504906),(1363,15772115119),(1364,38689574245281106435366974),(1365,61579966644258),(1366,16175161564),(1367,1058460275534569670),(1368,67963555842068352477073370509482319890),(1369,10738704477),(1370,1026942224498704541),(1371,931043344366741608341088960596),(1372,130305953980587),(1373,8892389114799325806786),(1374,61146942257474661108179847882746691650),(1375,299616854830487293131156373538),(1376,1630361895557636173),(1377,24227119138),(1378,16376537323),(1379,316946805790553200696800821280),(1380,8670996655768946098318),(1381,12618090910408166269007),(1382,73148646149317541103812746),(1383,599233709292125307270466224332),(1385,3724368744495445259213762556098501381221564482),(1386,9187505488733100589209),(1387,13651581526867331268658),(1388,819754099772031030),(1389,1666452823103922226),(1390,12618090908207934595091),(1391,792729753027223687),(1392,12322861938235892965390),(1393,1666452816124461138),(1394,1630361895557636170),(1395,16711909557),(1396,2332724718724998253256492586385414),(1397,65288746528717261354746001),(1398,75263602025646816876478609),(1399,797232803033186448),(1400,14765236257),(1401,16175161437),(1402,8892393620597372199057),(1403,1062974870412394690),(1404,1099003668102447298),(1405,16376094893),(1406,16376537261),(1407,513468638348206114),(1408,102816753819818),(1409,132506923434089),(1410,1117020815256895700),(1411,112443752355270242096283730),(1412,279804675603033005059975168034),(1413,1026940026347987138),(1414,133048088420416),(1415,8670987639222433071242),(1416,16712040661),(1417,819751350858530950),(1418,136905372819669),(1419,16712040629),(1420,9187505490382368080066),(1421,819708462857895969),(1422,133605428519059),(1423,981884778284761119),(1424,981886985562406943),(1425,1085463728604979342),(1426,70730204160228680669446282),(1427,136905305702581),(1428,71032730812578761746538634),(1429,6643924998),(1430,932341891634348177),(1431,14765400237),(1432,128106460790951),(1433,12281626654),(1434,968388282986668167),(1435,14832853022),(1436,1630433364417462314),(1437,1103514961828012178),(1438,1117025214578155693),(1439,14832853088),(1440,1026941125591122120),(1441,8412701699742960730254),(1442,4624869764775942602002249773301894),(1443,7711671320714378879023),(1444,32644945066125572801159182),(1445,14698127477),(1446,65289410746611903719719060),(1447,136349643120727),(1448,1058470171944542378),(1449,450396249775202322),(1450,8855274904080005603375),(1451,111829918476942290041921591),(1452,20066369570),(1453,38689094494803559316799526),(1454,11437499272096421175334),(1455,12987016787981905813536),(1456,2974055),(1457,16175030477),(1458,12550529163),(1459,65288783458239153595138196),(1460,14698496157),(1461,8080637785668266156178),(1462,1089991520709853330),(1463,120960440311955),(1464,1630366294275350570),(1465,128107467563142),(1466,119311374540934),(1467,1666395641519890482),(1468,1121528814205796553),(1469,129207784546474),(1470,113259361722383),(1471,1504250109666910222),(1472,100062000963623),(1473,12617969311018801094687),(1474,109413622153383),(1475,936845488643383327),(1476,1080994218401956011),(1477,113253993013263),(1478,2435231451799701569542),(1479,1089970077414260850),(1480,12550807725),(1481,12550774923),(1482,12416393279),(1483,98967590600768),(1484,6899893027719043416128),(1485,100611824230464),(1486,102816753836202),(1487,117653046353984),(1488,133595964956736),(1489,101716571013289),(1490,136355616514221),(1491,129207784300717),(1493,106691282672723124969152526),(1494,136353804386393),(1495,12322906976431257542726),(1496,100067235856447),(1497,927841584635502646),(1498,2028466291749516073564784185065478),(1499,134156526633132),(1500,102816485294227),(1501,99516541018265),(1502,1058470170803527855),(1503,96768768532615),(1504,38688983890914605919617038),(1505,1085496717980590253),(1506,13577348635934797078575),(1507,36574175430877293685628960),(1508,8892393618398818992328),(1509,1085466478122246174),(1510,65289410570967669760229521),(1511,684613670324084766),(1512,1058448729051619475),(1513,1053925882802675799),(1514,824255500577480843),(1515,963836847221055518),(1516,100611824230430),(1517,128104850071694),(1518,8634058125027780444298),(1519,8412557569709665771688),(1520,8855364996965891448886),(1521,65288746582760457151651976),(1522,927841582420713487),(1523,121510733201462),(1524,1085487920142893237),(1525,616555801939071663091001532552),(1526,1121528814205788361),(1527,16309248213),(1528,279807396055134078693114658850),(1529,8744810635517526139046),(1530,130305752514731),(1531,13208337178971343347759),(1532,96768767614991),(1533,16175112368),(1534,614091105974070521880817033383),(1535,7896138802688328556678),(1536,9150675061424214352043),(1537,1117025760575856811),(1538,16617317573799608729180575888302161951),(1539,8892389113697733558444),(1540,12281905216),(1541,1117025756146180201),(1542,1116991675178483832),(1543,1058463574068961419),(1545,103372086783084842814472214),(1546,13355924648408021327914),(1547,8412557571359201657000),(1548,3689646084755191750662),(1549,1026923531659968651),(1550,1085463728873414798),(1551,8670811983992216232071),(1552,102816619511955),(1553,1053941280395296874),(1554,1026919682631098536),(1555,1878064824006230066),(1556,1117025760575889581),(1557,9150675063626861543601),(1558,1080943078694838302),(1559,7261402253752649268110111027814434),(1560,200118633341003),(1561,927841584031326247),(1562,61484056675248051010016226383361359910),(1563,297139463225707137219013705794),(1564,981897975645864011),(1565,72846193301957052722593937),(1566,36573585135081780064796704),(1567,98967590600800),(1568,36573585135079581041541152),(1569,14351864157160289329175),(1570,1116992771199459367),(1571,133048558116923),(1572,113643491624268673533354039),(1573,12322816897841237450783),(1574,12618662935181008764995),(1575,27112939559),(1576,7932973744041330139274),(1577,16443154561),(1578,119853210361887),(1579,927794302950825999),(1580,23878056036510077672480790),(1581,129666223359703027364331542),(1582,532543),(1583,516143),(1584,91282533276818569756532750),(1585,72543223806133317556904078),(1586,792729753027199111),(1587,120956816400529),(1588,15054155518791807418406),(1589,73749197799876096109821984),(1590,10469777441),(1591,747805852612919974604967370790),(1592,299611716231621604707718938658),(1593,102816284008587),(1594,14353179240691906969638),(1595,1612345847780401199),(1596,108203288578545141852454946),(1597,8670956117324985655441),(1598,227057741840443),(1599,1058442681200550027),(1600,1914089222441812010),(1601,70729798237268071574225031),(1602,986402681496150155),(1603,117653516066849),(1604,96768768655375),(1605,963823652343128097),(1606,75264672261099652355055810),(1607,134156593733809),(1608,129757137510579),(1609,1666395091227000882),(1610,1116992773615525945),(1611,41210976791877099281803050514783911974),(1612,932341891634348167),(1613,1540348726613663766),(1614,423372453121941519),(1615,932341341543014539),(1616,13208310157373579124783),(1617,65288746528713412862705809),(1618,222853085791537283609869303823),(1619,510083889181519766050690039830),(1620,932341341542989959),(1621,1067478468093370536),(1622,122407096840666035289055247),(1623,1121528812259319953),(1624,842269349196734606),(1625,708130115142863273691581767702),(1626,824254950418817166),(1627,8892357580804700258461),(1628,8892357563211104788625),(1629,2596388618048149638251033928130585),(1630,828762948696719399),(1631,9150404794861318774800),(1632,11677728831),(1633,873801144329126022),(1634,14362353750),(1635,14631256128),(1636,3189142690793705849381308992356526462511341582),(1637,47524322875161557932398246693529968662),(1638,1523770),(1639,119859250462751),(1640,132506923524253),(1641,1693423836756484184),(1642,119851062878239),(1643,11142112676136280776718),(1644,11437823532918792044566),(1645,8043744286519219970071),(1646,6493974574008512921735),(1647,14362001466),(1648,6862846396840844943391),(1649,8412616124200396234900),(1650,986405427121201305),(1651,55617266144289887205113992),(1652,1117012562408857631),(1653,8892389114798788903106),(1654,16107659376),(1655,30225580726326075895046167),(1656,65288783476248604570755222),(1657,9187564037178396369101),(1658,1053939631262097546),(1659,1612342548507516966),(1660,9150512902143969075257),(1661,15839486109),(1662,316941969976562747592248115232),(1663,1080962878159519856),(1664,111829881506892948957519927),(1665,936836693154471951),(1666,7674750846159474008206),(1667,13872942405724469526584),(1668,1666434674182602834),(1669,13651432850903882489931),(1670,119859250200607),(1671,16712040675),(1672,1026919682966642856),(1673,1049464069583937707),(1674,13208386729564038422575),(1675,10470162465),(1676,134156526633141),(1677,8855491099955487432747),(1678,133053390143579),(1679,564559296720049967720033296521),(1680,1116978476005138519),(1681,13355960682703672008751),(1682,1117012566838542367),(1683,10201341985),(1684,6937198175852538357380027893080086),(1685,981883686357368922),(1686,9150512885652569923662),(1689,58491062362195244701993486051009331232),(1690,981897980947316767),(1691,174244678749431239637718975461742847967264),(1692,8929151952371149709393),(1693,12281905238),(1694,1058470170803527819),(1695,38690090848692412147548216),(1696,1089973372056199199),(1697,930969599633459168234279731234),(1698,111838994847062331825545372),(1699,1053959970750283865),(1700,1914077675757625358),(1701,594281947880267333963476230187),(1702,12617996333166656872470),(1703,12322933995829930893326),(1704,8670811988390934077609),(1705,7158178974346951868550),(1706,59485062429591394799044395789080657991),(1707,20106946762926915177428815806558953478),(1708,7674777890848593273003),(1709,9150548929847785488473),(1710,1117024663345430617),(1711,8633913992243559088167),(1712,12322934001328026411022),(1713,36574175403855695384412185),(1714,5387070839945555353633),(1715,12483747926),(1718,1523775),(1719,842273744894345280),(1720,842273747377373248),(1721,842273747377373247),(1723,84122371072064),(1724,842273745498357894),(1725,131956093894768),(1726,9003092100538456178875),(1727,1080984316958097520),(1729,7896048737292582436950),(1731,113256207859745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10940cb83e71079 0x21d4415884d060e 0x41410287ef1102 0xdd421c41978aa2) (w 0xc1e0958766840b 0x4160828807032e 0x65e136878d1339 0xad44f8877d1129)) (q (w 0x19541a9843d0a46 0x1d5447e8c411186 0x1d5c3b283f70daa 0x28fc4f5822d0eb2) (w 0x1482188c551020a 0x169c1f3c13d027e 0x32c06282b90c56 0x115e1c683d10a46))) (q (q (w 0x10ac0c084d70985 0x115c43d82630af6 0x1b3c22a86ab0caa 0x10f436888ad19a6) (w 0x24942388441087e 0x60459c449791fa 0x11e4131857b094b 0x10f424b884b108e)) (q (w 0x249432a8471189a 0x125e367845511fa 0x98c0a784a512c5 0x211c252c4791836) (w 0x125c1fb88451096 0x18344c086cf08aa 0x4c40424497947e 0xc4452084968f1b)))) (q (q (q (w 0x32c0628100892f 0x204417a88310e76 0xfdc42a878510a2 0x18343d642f5907e) (w 0x2904137825305ea 0x28fc24b87f910b2 0xbe454e42f58622 0xbd62a882f48623)) (q (w 0x1ffc40284a51001 0x13ce02b84f2892f 0x3072252c9430949 0xe3464947ad80da) (w 0x208441481ed10df 0x15446618261101e 0xbd44c286d10d56 0x13341498cc29117))) (q (q (w 0x27ac082888b09be 0x512445cd7305ea 0x64c13284d50526 0x167463548a197a2) (w 0x222c66182a504c2 0xfdc6c142a585ea 0x2002152c2f5054a 0xa922cec805119e)) (q (w 0x1e1a152ca3f0aa2 0xa9615282f5134e 0x225456584570ea9 0x347429182b50efa) (w 0x10f432a8c4d0d56 0x31041a98441087e 0x1b444568cd311fa 0x35b40cc83f71186))))) (q (q (q (q (w 0x1d8217ac105054a 0xaca22bc7551552 0x293c48d479d8f3a 0x22b421e83531416) (w 0x222e36888c31882 0x18ba4bfc1db17a9 0x301a3b9c77301fe 0xca4514498592ca)) (q (w 0x22541a482a7055e 0xe345798932932b 0x137c26682f10fda 0xe3462349a593d6) (w 0x2694556843d1266 0xbd426f84cd05e2 0x414152819907ee 0xdcc3ce42f593d6))) (q (q (w 0x154417a49a5855a 0x324410542f58a9e 0x230c35d8854949f 0x1f8c134888b0d9e) (w 0x313a35dc3f710b2 0x1bcc24d836b0c52 0x13040c087ad094e 0x148428e84d70712)) (q (w 0x214440881ed149e 0x1b4435586bd0f0a 0x1f8c13486cf08aa 0x20c2527c85908f2) (w 0x2e46a687590e76 0x20c239dc8fd0caa 0x233c15a82bb132a 0x293c39d823702b6)))) (q (q (q (w 0x34ac42a8713048e 0xd4c5d2888b14a6 0x185435c843d063e 0x1fe445e88c3118a) (w 0xfdc42c87e304d2 0x1aec4bc878712fe 0x6fa39dc1050332 0x20c2527c1db02ce)) (q (w 0xaa418b82bb0596 0x56c1d2877d119e 0x91c05782370152 0x35c527801303fa) (w 0x294c0cf88550e26 0x10f41a98ba51116 0x230c46286150d72 0x214c40987f9117a))) (q (q (w 0xfdc42c87e304d2 0x25e439d800d0332 0xbd408281990d76 0x2be2a78551054a) (w 0x7f602b800d16d9 0xa964d882631986 0x2ba17ac60d1985 0x2002152c551054a)) (q (w 0xe644f043a59402 0xa5614a8597069a 0x201235dc2a51ad9 0x4346a243a5874a) (w 0xc3434e873b8142 0x10dc15d8a01106e 0x1cec32449798872 0xaec4bc883b061a)))))) (q (q (q (q (q (w 0x10dc21c838507ba 0x19543558455087a 0x1b44367888b1186 0x6641fb86bb11fa) (w 0xa9405781050aa2 0xb8417280f4815f 0x1aee5cf87f4854b 0x2282057c54f015d)) (q (w 0x25fc60d473b832a 0x22864f083489117 0x25e640286d50fe9 0x20043ec8d231009) (w 0x2a7664587f692ff 0x25e609589790ff1 0x1d82568c3f71539 0x125c0958765094a))) (q (q (w 0x125e4c086cf08aa 0x2bc24b8d651add 0x204172889a892f 0x12961bd806f132a) (w 0x1d643b286d50ea9 0x1a3c252897992f2 0xfdc0578105023e 0x19ec24b82730332)) (q (w 0x279c0544273815e 0xb845a644978406 0x25e41bd89951136 0x2a7406b80ad07ee) (w 0x349c3478c6d1302 0x2bc08f810504e6 0x19ec6bc898484e7 0x2a741fb8979181e)))) (q (q (q (w 0x1a3c4f5810504e6 0x2e5a139c0af1302 0x154413944a58256 0xea444242738a9e) (w 0x47c6938ce50aa2 0x25e6057827318da 0x349c05680d7092d 0x26141d2449798da)) (q (w 0x1aac22a89eb089a 0x31b44c086d10d9e 0x2bc1398979092e 0x28043b04995820a) (w 0x11543b2844d130a 0x4ac36886cf0d56 0x27ac4bc8497132a 0x9cc4c08c6d020a))) (q (q (w 0x3052139c54f015e 0x20043fa849788f2 0x1d524bcc8050ff2 0x1d643b08989182a) (w 0x11542a789790256 0x2146b6837b0d9e 0x1b463f81810322 0x1a3c0ee811f0f5a)) (q (w 0x26566bc867a92f3 0x31b44bc83a70cf5 0x9cc057811f1a4e 0x4ac3ff4979820a) (w 0x12c61d4a018ebe 0x1b44d18ce5010a 0x1eb60ee80110f5a 0x1a3c6368a01132a))))) (q (q (q (q (w 0x47c13989791a4e 0xd3a4cac105015e 0x2ce603a8a9d86f6 0x6641ee82b50d76) (w 0x194444283850742 0x31b25a6cb9b0da2 0x2ea60578979110a 0xad415d8b390ea9)) (q (w 0xe141d0819907ba 0x4ac36886511752 0x47c3d6867b169a 0x349c3478c6d1402) (w 0x26546b6810504e6 0x2b42139c0af12f2 0x2be05782730aa2 0x330a139c2391979))) (q (q (w 0x90a4bcc82d001a 0x65c2ea8d3b017e 0x2a724cac21d00b6 0x20f402c8ad1856a) (w 0x195423385d507c6 0xb945404b3991fa 0x1bc2cb834f0102 0xfc43c142e586f6)) (q (w 0x312c36a8cfd05e6 0x32c2ca82e5107a 0x1c7c0988b39018a 0x1e6c426838d1976) (w 0x18fc44188751056 0x1bfc2a8874311fa 0x4ac42d8105132a 0x201c62e86730ece)))) (q (q (q (w 0xbce05787bb015e 0xbc41868c4b1079 0x321238fc84d16da 0x154438f499586f6) (w 0x1eec47e863f0ce6 0x2ce6602883c8e3f 0x201c3b38c5d0e3d 0x227a179c2f3015e)) (q (w 0x2bc3b3885b147e 0x72466b471f85e6 0x26545a186ff00b2 0x16cc4168877061a) (w 0x20ac3cd8b390bba 0x28fc3f787bb10ea 0x317408282f30e3e 0x2bc33988070ece))) (q (q (w 0x227c43b888a85e7 0xbcc339876710b6 0x10d238fc0af020a 0xd3414a835311b2) (w 0x119214ac30d00ee 0x1a0c34385950042 0x33f415d8a6515ba 0x20ac3cd884d192e)) (q (w 0x19542e9847910ea 0x21f436886bd11fa 0xa542a8883d1106 0x13c44f5871f032a) (w 0x1d9c0958c5d10ee 0xbcc0578673100e 0x2bc4bc854f020a 0x2bc3b3885b113e))))))) (q (q (q (q (q (q (w 0xa560bc81ea832b 0x2f7a179c16d1905 0x10d60e181c502f2 0xd2238fc04f05dd) (w 0x22123ddc2910526 0x1234284487796de 0xe8421b488b8916 0x1dfc40488c8913f)) (q (w 0x1f1e4ed87c691b3 0x143c177817b009d 0x25e60c88b12809f 0x3924edc2390ae1) (w 0x8fc3df4b3989be 0x2d365f9850c847f 0x1d6236dc05d0db5 0x361c419445788ae))) (q (q (w 0x2184095880096df 0x2f5609587f89753 0x2f7e3fd81230e29 0x1d825eacbd50eb1) (w 0x2eac2394c059752 0x2eae0b7836100be 0x5bc0af85f10371 0x2f565ea884e8be3)) (q (w 0xc9c54c832b0e8d 0x303e63687368e8f 0x304605680d901e1 0x1d8a60dc4df1509) (w 0xf261dc75506be 0x164c4014c4782b6 0x2bdc5144c4d8b1e 0x250c55a4c4f89be)))) (q (q (q (w 0x31b60af86e498d7 0x317c5c585f10f7d 0x8040c4872498ff 0x1ab2100c26104c6) (w 0x4ac3a646ad8c1a 0x50a641c7d90fca 0x57c3e94c858322 0xbde17b86209917)) (q (w 0x25260b789491965 0x1f2a183c30710cd 0xf3c3b04b1b9636 0x313e4a18c4e879f) (w 0x47245bc16f116d 0x5bc1ee411d82de 0x11d60b7847487bb 0x10ba238c16f08e1))) (q (q (w 0x5bc239442f82de 0x11be0b7846e88e7 0xf8a1f0c16f07c1 0x5bc1ef43e382de) (w 0x24460b7891087bf 0xcfa19ec16f0679 0x5bc19d433f82de 0xd060b783408677)) (q (w 0x23fa2eac16f0ba9 0x5bc45548ff82de 0x230e0b788c29157 0x22f2305c16f0c15) (w 0x5bc46048bd82de 0x17760b785dc9183 0x1b3a368c16f0da1 0x5bc47e46cf82de))))) (q (q (q (q (w 0x161e0b7858691fb 0x232a558c16f1561 0x5bc56948cb82de 0x31f60b78c7c95a7) (w 0x2312058c16f0161 0x5bc46748c582de 0x18d60b78634919f 0x16c23a4c16f0e91)) (q (w 0x5bc46a45b182de 0x17de0b785f691ab 0x30f2620c16f1881 0x5bc1064c3d82de) (w 0x2d6e0b78b5a841b 0x32724a9c16f12a5 0x5bc6534c9182de 0x32760b78d32992f))) (q (q (w 0x2f1a653c16f1975 0x5bc3d14bc782de 0x32ee0b78d368f47 0x192a65ec16f1a7d) (w 0x5bc665464b82de 0x234e0b788d29997 0x19b264dc16f1935 0x5bc057466d82de)) (q (w 0x65e0b78196815f 0x4122cec16f0b39 0x5bc563410582de 0x131e0b784c6958f) (w 0x32ca365c16f0d95 0x5bc3b54cb382de 0x2de0b780b68ed7 0x652499c16f1265)))) (q (q (q (w 0xc42a2416f82de 0x15162c98864832b 0x19541f04cd7900a 0x180c3e3874a99cb) (w 0x1f1e4a683e28c07 0x1c7a67ec2bb07c5 0xac17742cd859a 0xcc0b8402b806a)) (q (w 0x17408e471f8382 0x348e02d811c9a3b 0x100620084050c55 0x1016142892708e9) (w 0x13f2697c06f069d 0x19a434f84730646 0x13b4198432386ca 0xd5422084728663))) (q (q (w 0x25ce4b9833e89db 0x34c61d880990c41 0x1882699c0fd10b1 0x26f2046c3bb011a) (w 0x4740db8091004a 0x2e3a1ddc8ed0b66 0x25b42394d3789d6 0x34ee0ef8b8e92db)) (q (w 0x11ba69fc12b0ec9 0x162c1fb88fd124a 0x41c44880f89a9b 0x35a61a4883a9acb) (w 0x22269fcd3f1009 0x17726b5c0f11122 0x34fc4324d6d91da 0x35be03780809a7f)))))) (q (q (q (q (q (w 0x16fa086c3cb0219 0x23222dfc2530f2e 0xb8452148c986d2 0x73444b4d7385ce) (w 0x4c4078489798be 0x18f408d83409aeb 0x46e08c83e30ca6 0x35e615d82f90e9e)) (q (w 0x10d26c0c16d0b3d 0x23c17b4d83936e 0x13144df8041007e 0x16ac35c80ed01d6) (w 0x195c329864d0b8e 0x2fc2c183d108ba 0x9a4518403f8242 0x9a43ec87ff086a))) (q (q (w 0xd8c37440419302 0x354452781d91006 0xcfc17c88010326 0x260413487d90682) (w 0x4641f142f784ea 0x1d3c17b863b0ca2 0x9d42a78805071a 0x200417c811a8233)) (q (w 0x2e7c08c80590b3e 0x20143fb838d0e9e 0x9d44c081670a9e 0x127a08cc2690fb2) (w 0x2c941a8411b82ca 0x8dc06b80e082cb 0x1e40dd87770406 0x4643fa819102ca)))) (q (q (q (w 0x9d44c08167084a 0x1dda070c2690fb2 0x59c6548c9f1842 0x9a43ec82751302) (w 0x4643fa80e105ef 0x156428d40e1856a 0xfc46689c10932 0x1c2c329864f07fa)) (q (w 0x2e406b880707c6 0x80c11b84790a96 0x1d403c86e90eee 0x1d3c3f887750ffa) (w 0x9d42a78805071a 0x64c40081910302 0xfe13487d91302 0x201c29089c509c9))) (q (q (w 0x11e411b854b03da 0x76c44d88030072 0xfc0e18bdd02ca 0x6440c9880101c2) (w 0xe3408c87f505ee 0x59c2a78805084a 0x9a43ec82751302 0x2d84272403f8fee)) (q (w 0x76c1788803098a 0x201c03c8c651686 0x8dc2a58203028a 0x9d40b387f30ffe) (w 0x9a43ec81910302 0x2bc3fd40d79302 0xe42a5880701c3 0x35a08cc2750b06))))) (q (q (q (q (w 0x201415a811908f2 0xfc3fc82750a9e 0x9a411a87d881af 0x5ec01e411984ea) (w 0x80c0a2807918ca 0x1fcc06b8119046e 0x64413a81671002 0x35e4c082690fb2)) (q (w 0x255a08cc2031599 0x200c1fe805d06c6 0x32d40ed870b0dd2 0x1d3c0188bbf01b6) (w 0x1fd43fb82751302 0x29418a44358172 0x117421a877688bb 0x46411b854b100e))) (q (q (w 0x64406b87f5173e 0x9d44c081670a9e 0xfc3fc82690fb2 0x1ba433e8d4e807f) (w 0x11e40ec805909ca 0x152c0df81c5100e 0xbdc40187f5173e 0x2014400803f149e)) (q (w 0x9d44c081670a9e 0x1b1c267403f8fee 0x25ac34f84fd09ae 0x2e7c3748363067e) (w 0x71c0ec88030fea 0x354452782f700b2 0x160c01f81930b3e 0x26040b382690fb2)))) (q (q (q (w 0xfe13a855104ea 0x1f640028d7104e9 0x1f6206bc98104d2 0x35e208cc26904ba) (w 0x2ca43fb8801071a 0x9a43ec89eb0aa2 0x35c19982751302 0x9d42a78805084a)) (q (w 0x2e6461481be82cf 0x8dc2a581fb182e 0x9a43ec803f0ffe 0xbd217bc2751302) (w 0x1f643f982f702da 0x153c13a898104d2 0x2f4422e42f784ea 0xd4c02e8b7e86c7))) (q (q (w 0x135c0ee85090dd2 0x126426088030942 0x18f446685ab09ca 0x11e41fe83e10ca6) (w 0x2efc35d88070302 0x1c2c400854b032a 0x5b401880db0b3e 0x20143fb83630eee)) (q (w 0xbdc05c854f0aa2 0xccc06b81670ff2 0x26043a782690fb2 0x11d43fd416784ea) (w 0x4861a986e90242 0x4841bd82fd1005 0x1a241fe89250d3e 0x152c26288070d22)))))))) (q (q (q (q (q (q (q (w 0x1c2c0e382f108f2 0x2efc0c0835106a6 0x1e401c89d101b6 0x1d3c2c1816d1952) (w 0x1fdc40281670fea 0x9d42a788010aa2 0x28c13041219302 0x9a43ec87f30242)) (q (w 0x30840ca87768243 0x9a43ec81210326 0x201a090c2751302 0x8c408c4195815e) (w 0x4840c88077038a 0x9d44c082690fb2 0x462090c1670fea 0x1dc0e282750466))) (q (q (w 0x9a43ec81910fea 0x32a208cc1671302 0x99410181450466 0x260408c81670fea) (w 0x9d43f982690fb2 0x8dc0b680e08233 0x201c08c8189182e 0x1ffc01f81210a96)) (q (w 0x260413487d90b06 0x25f4287403f84ea 0x200c3298353119a 0x1aec4d983e112ae) (w 0x1c07041198fea 0x9d42a588070b06 0x1ddc03c811881c3 0x6ec400847901c2)))) (q (q (q (w 0xff402c82510326 0x201c40280bf0082 0x152c2a7822f0fee 0x1d3c13487d90aa2) (w 0x1c2c11c82751302 0xfe06b803f172a 0x2a52020c9e70629 0x148a06bc37f06fa)) (q (w 0xa7c3b340e18caa 0x48623c887c8233 0xbba0a2c3270625 0xb60b8802d170a) (w 0x195419d8a9707c5 0x59e30386090c7a 0x80e00780091689 0x3472117ca910675))) (q (q (w 0x8c62c1805d12e6 0x9465cb8593187d 0xbde48385930e69 0x313443185910ff5) (w 0x20142d687be8627 0xd8e3fe87f11002 0x218443285ad0f95 0xd8a1fec85d102a)) (q (w 0x9421b1c3fd0b26 0xff60ab815102aa 0x10d640b85930fe5 0x25da22ec7690a11) (w 0x35640ce451b8a92 0x16460d084f3062e 0x15c40bc896f1849 0x141c28289e10a7e))))) (q (q (q (q (w 0xc9c16545058342 0x10d42828591054e 0x15d2283c31307fa 0xc4c27485090ace) (w 0x10d428245758b22 0x15d4189850587fa 0x15d64bb851b0a0e 0x67c002807717fd)) (q (w 0x145ff419b8336 0x24b20cfc19d1406 0x2fec21a8377156a 0x15fa2d6c3130aea) (w 0x2dc45e9467d89d6 0x151c66b468987a2 0x115432886890d23 0x16408e85cd0b9e))) (q (q (w 0x165c34781190c06 0xc5c2b88a05049a 0x50426b85010a96 0x67c57385771322) (w 0x14fc2d6867d0336 0x10d4662893713c2 0x160c189837317f6 0x6044bb85550a36)) (q (w 0xc5c165419b8aea 0x1eec27984e9095a 0x66c189850d0a1e 0x66e28d89770aea) (w 0x15d6126824b1849 0x2fb44f08a630565 0x237c28d89771622 0x66e0cd831309be)))) (q (q (q (w 0x66c5fd85051115 0x2bda0cdc9770626 0x2002282c4350912 0x24d22d6c8610b26) (w 0x152c2a3836304c6 0x2bda1b1c2390aaa 0x6fa33ec5710a02 0x2c45d186898e3e)) (q (w 0x13c42c1854b06c6 0x14fc0cd85050cfa 0xff41bb83730566 0x10d46758977086a) (w 0x143a282c3fd06ee 0x2a0a38fc4af02f2 0x143428784e9095a 0x15ba3b4c7bb0f56))) (q (q (w 0x24d22b7c7690a06 0x944107825f05ee 0x24dc2b7850909d6 0x141438f851b0336) (w 0x11e42a242f792ee 0x60c260897f0a8b 0x1efa2b7c9350b5a 0x57c496c7cb0b26)) (q (w 0x15bc34985b30366 0x16b40ed80b10306 0x1504131893504a2 0x137c28185710a96) (w 0x71c2c184d709d6 0xc9c2bd456f8a8e 0x27ac54089fb062e 0x151c2b78bed0596)))))) (q (q (q (q (q (w 0x14143dd876905ee 0x66e0cd89770a36 0xc4a17bc1f10fd5 0x11142bc419b8336) (w 0x1c7c2b843278a7e 0x180c1f14505895e 0x4722b7c34f056a 0x255e34789290c06)) (q (w 0x15c24b9c98d12ed 0x2d9a4becc530496 0x143c4be82510e3e 0x260623c886492ff) (w 0x27041d28545097d 0x15bc329864f0b56 0x2944bf804f068e 0xe141d480a1000e))) (q (q (w 0x2784662854b086e 0x12b418585ad05e2 0xacc5f684eb09ae 0x146c2a384390602) (w 0x66c21a897307fa 0x1812050c31312ee 0xc3453640a58056 0x24bc54d8728874b)) (q (w 0x16449a811d0b9e 0x197c34789290c06 0x335c2a585831126 0x15c412582390a8e) (w 0x143c0f183a50296 0x1414128851b089a 0x2945f684eb0ae6 0x256c1bb8977095a)))) (q (q (q (w 0xff40cd84350142 0x26dc4eb45458626 0x13c1d28545068e 0x94401681e30496) (w 0x143c05285050ae2 0x12b4275857309be 0x2844ad8bed06ee 0x152c18983fd086a)) (q (w 0x255a027c9770336 0x1a4c47680a18b06 0x135c66b8479097e 0x290c2d682f100b2) (w 0xa8415582a911c6 0x152c20c851b05c2 0xc4c173850912ee 0x25dc2a3804f05da))) (q (q (w 0xb8418988a10e4e 0x13c15082a90556 0xff44ad87b48337 0xc04149819b009e) (w 0x66c21a85ae8543 0xb2a150c3fd0542 0xaae28d819b086a 0x2782165c0270f6d)) (q (w 0xff415584351616 0x13a155c313009e 0x43415942ed99e6 0x66c3ff830505da) (w 0x1cb402782ab0526 0xc4a086c9770626 0xa4c02783031576 0x2ec16543a58556))))) (q (q (q (q (w 0x1aac1e88523160e 0x12fa05dc38d0ca2 0x11e405d868d07d2 0x105c38a854719ae) (w 0xfbc47083ad0792 0x33144bb858d05e2 0x205415089370a36 0x13c15583050f12)) (q (w 0xff41d288610336 0xc5a05dc10d0b26 0xe9405d8a8105da 0x25dc18983fd060a) (w 0xa840cd804f0a36 0x314c2bc404f8556 0x15ec27580bb84a2 0x25dc1898caf021b))) (q (q (w 0xdec189419b809e 0x67c1b142a1809e 0x15cc0ee85710162 0x2fb450e850f1236) (w 0x160c4ad8445095a 0xff44bb82a1009e 0xaae18984f1086a 0x140c28383630ae1)) (q (w 0x77405884f109be 0x77c1288c530b06 0x32bc15082ab0ed2 0x2c5c4bb8313009e) (w 0xaac3b481df04a2 0xc4c65782a10336 0x25dc2a48977009e 0x2d245dc89348557)))) (q (q (q (w 0x1640398a030296 0x22844718d2f05e2 0x137c15985ad05c2 0x71c1fe84d709d2) (w 0x32bc1e38a1d04a2 0x1ccc0ee80b112ee 0xa840cd84350556 0x15dc2c18313009e)) (q (w 0xf1c50e825118a6 0xc4c21a8caf0556 0x13e0cd804f12ee 0x13c3fa85931065) (w 0xa8634a84dc8337 0xaae42e85930ff9 0xb2e4ad87050f61 0x127c53281391585))) (q (q (w 0x1e7c4bb42ed919a 0x11744bb43a58626 0x2a2434843c98626 0x66c4bb83ef126e) (w 0x180c1f043e9998a 0x15541f782ed0ca6 0xaec155831309e2 0x152c167819b198a)) (q (w 0x25dc2a38cd708f2 0x7f40ce42ab8b5a 0x104456a82aa833b 0x25dc21a831309d2) (w 0x15cc56741fd87fa 0x7f416542ab8a72 0x135c274841107d2 0x25dc1d285ad0792))))))) (q (q (q (q (q (q (w 0x7f621a83fd0626 0xe0a165c1df04a1 0x135c54442ed94ee 0x1034662819b07de) (w 0x2aec21b89370b5a 0x151c66b889106fa 0x7f421a83d5077e 0x28e44bb83fd0626)) (q (w 0x10d41fe81fd07aa 0x224417382ed0626 0x13c1fe843503fa 0x8fe534823e83fb) (w 0x10ba176c54b0f7d 0xaec1c6833b0c72 0x8c6066823086fb 0x20821c1cae704a1))) (q (q (w 0x13ac5bc43a591be 0x194408b83e2877f 0xf2615d86e10c76 0x5e0088015002d) (w 0xfa637a85930dd1 0xbe42a3837d19ad 0xd4c1ea8b150b5a 0x24dc21a83fd12ee)) (q (w 0x335a1bec43d0626 0x12842d68547122a 0x10f41be850f0f56 0xc4c0ee893712ee) (w 0x12bc275838286fb 0x25dc189850f0a1a 0xf241c686908707 0xf5429f8a0b0b5a)))) (q (q (q (w 0x7741be838306a6 0x19c02e80b107d2 0xff421a8929126e 0xdf64bb83130b06) (w 0x25dc1c1c5491989 0x1524407437d86fa 0x14fc4ed845e8793 0x35c1ea81670a02)) (q (w 0x5020b3c0cd06a6 0x59c28784af15ce 0x24b4662815b0576 0x152c2a485810386) (w 0x77421a83fd00b2 0x19c058805d07d2 0x7f44bb837d1252 0x143a0a0c3130b06))) (q (q (w 0x256c1ea8167895a 0xfa40ee8141088a 0x24a4033805d0162 0x160c1be83fd086a) (w 0xd8a0a0c9770626 0x314c2b88549033a 0x77c0f080b104a2 0x246c278858303ba)) (q (w 0xacc256850f0a8e 0x10d41fe8449088a 0x6760fe831312ee 0xbbc2a482ab14ad) (w 0x78c4d4817b0ae2 0x12b4287891b009e 0xff422484450566 0x7f41898977086a))))) (q (q (q (q (w 0x111415983bf033a 0x25dc21a83fd0892 0x11544cd42ab8626 0x28401585cd038a) (w 0xb42a48479059a 0x94426b897d0a96 0xaac0ed81d716f2 0x246c2d6850f033a)) (q (w 0x151c66b8141009e 0x112422282b3095a 0x7f4189843507fa 0xaec118402b92ee) (w 0x152c2a4892d198a 0xdfc1f4892912ee 0x303c159802b06a6 0x113422283fd086a))) (q (q (w 0x25da015c3130892 0x2a5c1a0402d8a96 0x1744328863d07c6 0x13e33f80cd0b9e) (w 0xaec027802d1259 0xe0c494802b0282 0x48c3fd402d92ee 0x24a4495804f9a4e)) (q (w 0x3dc01b847c8143 0x1242a4817f01f2 0x12bc2a581e1049a 0x175c05080bb006f) (w 0xb408f868f181e 0xac4bb831303fa 0x50433f892c8057 0xc4c0a6829f0a96)))) (q (q (q (w 0xbe42d6402d92ee 0xd041a9891b126e 0xb42e8863d16fe 0x12bc01581410576) (w 0x152466289770626 0xdc050402d92ee 0xc4c0fe868f181e 0xb6016811f12ee)) (q (w 0xdfc4be82cb0a1d 0xc4c0fe8ab5095a 0xff421a802d12ee 0x4340508c0f0d1e) (w 0x1f1a016c02d0626 0x19fc066838d0576 0x152c2a4892d198a 0xb40a0854719ae))) (q (q (w 0x25dc01589371252 0x22f4350402b8336 0x31844a987bc805b 0x28602c85d4806f) (w 0x2ee3f686e30fc5 0x15243b48567191d 0x47c0168cd4821b 0x140e281e305ca)) (q (w 0x71c0158317068e 0x50601585d48247 0x2ea0cdcd2717bd 0x1641a682f10246) (w 0xa7c301819b0282 0x2e1415a84eb0a8e 0x92c11c8895029e 0x2c040cc854b04e2)))))) (q (q (q (q (q (w 0x246c28484e90b22 0x15e421e85490ed2 0x2ee2a0810d0ae2 0x9940588d6d1995) (w 0x3c5898209195e 0xd3418b8005001a 0xf8a091c5470a96 0x284091419d871a)) (q (w 0x9d414f86030336 0x13ac2a5888b0056 0x13a42a487690b22 0x2ec086891b0a12) (w 0x34ac066819c8143 0x7f65c78ad90bfa 0x76c0588263006d 0x161c328894103fa))) (q (q (w 0x71c2a580590da2 0x1da42c884eb0a8e 0x13a444a82b50a92 0x334523803683fb) (w 0x47c2c381231282 0x99405880f70332 0x824657871f02f6 0x340078b1301ce)) (q (w 0x7f41a68317000a 0x222c0158275053e 0x13ac2a381c70a96 0x15243b484e90b22) (w 0x246c28480bb0142 0x2fb454a40a1821a 0x15243ca89168177 0xea421b410d9116)))) (q (q (q (w 0x1aac22a8d448247 0x48c43b86d10d9e 0x137c2a485470056 0xb2091c54b04ea) (w 0x14142b88b970472 0x48c2268573181e 0x152c13a84eb0056 0x2a2091c50f038e)) (q (w 0x1640a0417b8862 0x28aa0bdc17b069a 0x66c0bd814b0752 0x92c2bc860301c6) (w 0x15042b8820f042a 0xaa425680a50246 0x13ac13a829f021a 0x152405087950176))) (q (q (w 0x1eec44585470a96 0xfd42e98cc88143 0x231447e843f0882 0x2d0440940a58b62) (w 0xf241a88059014a 0x2074148837706a6 0x206c3bd8293050e 0xe3431a40a5902e)) (q (w 0x1d4c62e80a48177 0xdec347802b0fe6 0x38e62e803e814b 0xddc0aa84eb15ed) (w 0x2632086c66f014a 0x48e1bb89e1156a 0x284052810d1286 0xac2d88736821b))))) (q (q (q (q (w 0xdec34783530246 0x434052815101c6 0x26dc395410d8142 0xa7c0918af90cfa) (w 0x4340a981570a82 0x43605080a506ee 0x2942bc848f1919 0x286050810d087a)) (q (w 0x29626f88df15ed 0x2312086c8b50161 0xc94072412387f2 0x1d1c2bd414b899a) (w 0x1aac368417b89d6 0x20c20fec51d0337 0xe144f2838d13ee 0x1aac2aa81f10a42))) (q (q (w 0x1fd43e2826b0da2 0x8c601580a10a96 0xe3441887b30e61 0x2842aa89e51076) (w 0x1b443558d090a92 0x152c3fa87c504d6 0x20ec11887df0056 0x151c41d84790142)) (q (w 0x27d40a242318142 0x27ec26680570af6 0x284118883709be 0x8c441b84df1a1e) (w 0x22f434f41458142 0xae424c423189fe 0x9460be84b4849b 0x243a135ccf90fe9)))) (q (q (q (w 0x9c62c3802d1332 0xf8a155c65511f9 0x72c01642cb8caa 0xb9631686ce859b) (w 0xbbe09d813f0989 0x10ea189c37b0a19 0x10c04343638616 0x10c044437d80e2)) (q (w 0xf2651b85868707 0x248a1f4cc870fed 0x337a022c04501b6 0x792081c10304a6) (w 0x161a0f2c14f02a6 0xdb423943f98b56 0x8a404985a287fb 0x10362ee84c9044a))) (q (q (w 0x27ea20bc35f08e9 0x22f446b44198326 0x117610f86c8886b 0xcf423ec63f11f9) (w 0xf2617c83c8891f 0x6dc0dc8d4b16a9 0xfc41fa862a89bb 0x140623e86e089d3)) (q (w 0x140e30a86b914a5 0x14161ad83570c55 0xaec283cce511f9 0xd9c1b587828a37) (w 0xd3c170830486d7 0x58424f42e1869a 0x209417a430588f6 0x2e7411b453982da))))))))) (q (q (q (q (q (q (q (q (w 0x159e4b384a88a8b 0x5342b38aa71855 0x6942678c2a8acf 0x159c67f8189037e) (w 0x14e42a789eb0a96 0x14e42a2856783f6 0x62410b84a88a8b 0x8dc2a585450326)) (q (w 0x8d429c854f0ace 0xac07186ce842f 0xfe61fc84c4846b 0x148c1f08cdb0eb1) (w 0x1fbc11e87d88a73 0xac016874e8a8b 0x34fc33f456781c6 0x1eca2b7c7d50eca))) (q (q (w 0x149457d45738b92 0xfec46a452584c2 0x130c26c85770a62 0x218c4ba85870b56) (w 0x6040d081a31326 0x21743c48815029a 0x1534420854710ce 0x15821fdc86104d2)) (q (w 0x219c431889d13fa 0x57c5ad45818a8e 0x160459e87af0306 0x25843e581c7034a) (w 0x22f435c85470a9e 0x69a2c0c26910c2 0x1ebc0c184c309ae 0x161c2d585810d12)))) (q (q (q (w 0xbc41fd8269029a 0xac2a788610fca 0x135c4b143fb8a4a 0x68c0a98c008a4b) (w 0x1b3428e458387f6 0x155450989190a62 0x131434686ab0b06 0x219423c82f10302)) (q (w 0xfe22c1c86107f6 0x1f940c185ad8056 0x1a2413187af1762 0x16be23c814d0a96) (w 0x1b3c22a8525097d 0xac23c815304d2 0xbc443285830b5e 0x160c47983fb10c2))) (q (q (w 0x54c1fd8c290a4b 0x253c4e089fe8b07 0x11e40eb802b0d9e 0x1f940f8826910c2) (w 0x155450981a104c6 0xfec43285250b06 0x131434586108b5f 0x9a42d787af0306)) (q (w 0x284c13187e508f2 0x71c0d085830aaa 0xbc41fd88650a4a 0x54c4b143fb90c2) (w 0x30d2292c513034a 0x17bc4e0892f0d7a 0x7c4308815f0bda 0x15542a48a131082))))) (q (q (q (q (w 0x98c3f281830a4a 0x14960d081c710c2 0x328415a83511065 0x57c4668059093e) (w 0x1f2c420858712a6 0x21942a7854d0056 0x14960e383fb0a4a 0x8922c1c54f1301)) (q (w 0x57c12f81ed12c2 0x21942a385810fca 0x6842ee84c908f2 0x330429285830f96) (w 0x149601588610f5e 0x219c3e5868f0bed 0x1fec0e385470a9e 0x1472292c52503aa))) (q (q (w 0x155450981f113fa 0x1b3c23c89c112c6 0x21945c887e504d2 0x54c0d2802b0a4a) (w 0xac36741a590c2 0x14742c0c9c10a4b 0x115429245af8a62 0x68c34487af0bea)) (q (w 0x11e42d7857709ae 0x15542a58a1303e2 0x1eba2d7c269029a 0x6fc26b85c98bea) (w 0x147429889190aee 0x11e42e6c9c108aa 0x219c0f8891302b6 0xac2ee84c90d9e)))) (q (q (q (w 0x9a443081a50b5e 0x128c43145ed8ff6 0x17340ad849b12ca 0x161c46686cf10ce) (w 0x173613485130056 0x205446782c11379 0x17f6134885d0f12 0x258c26b8bf30b91)) (q (w 0x17340fa85fd02b6 0x1f2c2a885831082 0x115412981530bda 0x6942d7802b0d9e) (w 0x7d6134851310c2 0x17c446789011065 0x1ebc660815f12d2 0xac13181810312))) (q (q (w 0x15542a48a131082 0x300c0fa88f28b07 0x144c0fa87e50b06 0x7d61fd886102a6) (w 0x16427c84bb0371 0xad41a4835106a6 0x2fdc24d89831066 0x161c4cc8941119a)) (q (w 0x12ee3d78cc102be 0x1f9413489610869 0x1a2448c81890a62 0xfec0a6889d0976) (w 0x151c433802b034a 0x1534420854f0f96 0xfee43081f510ca 0x218c21ac4eb1325)))))) (q (q (q (q (q (w 0x7d4432854707f6 0x10d20d2c1a5029a 0x72c0d941f5829a 0xfee55d81448367) (w 0x175221ac0631831 0x10d425dc02b19de 0xddc1e189e0886b 0xf0e13c822c86ef)) (q (w 0x1022c1c30b0c31 0x11c07a4041801a 0x17260988bcc8b5f 0x5f63d5817d1235) (w 0x224a2e6c1c50161 0x5cc2cf45ed8616 0x21fa0b9c1930382 0x17a40c345fd83b6))) (q (q (w 0x1f603e810e8c07 0x23fa087c0670681 0x49c691461980b6 0x3343e3867e8c5b) (w 0x18ee44887328c73 0x6fc327c1d70e49 0x1472337c1fb149e 0x11e40fe467d8d56)) (q (w 0x1c54027875a83fb 0x136c1ef468b9a4e 0x136e36886511186 0x21520cec2bb0339) (w 0x1a4642c868d96ee 0x23f2349cb770e79 0x1a42350c02b18be 0x303a28fc51f071a)))) (q (q (q (w 0x217a348c11f020e 0x309c11a46cd9402 0x22da370c7651312 0xec0b246e38b16) (w 0x1c7e4a88d188e0b 0x1cce148829306a1 0xc961a88325069d 0x1b6602d86d90f51)) (q (w 0xd3a39ec0ff10a9 0xe141ee474780ea 0x1b5e36b87668ed3 0x1fdc402886f0ff1) (w 0x7f4402479f9002 0x11fa0fec02b1002 0xfdc23847af87ee 0x1ece0ee850e8f63))) (q (q (w 0x143a3dac2a91525 0x92411b44af895e 0x4ca3dbc0db02d6 0x1f1e04280830086) (w 0x32aa407c0730c09 0x72c68d448d891a 0x18f45488340903b 0x113457848258ca6)) (q (w 0x13e074804e90ef 0x184213dc27b1965 0x163c1fe461184ee 0x18b6137862c87fb) (w 0x2ba20bc58f082d 0x163c19140af8b16 0x6ce13681b28647 0x1ed2136cbfb0c75))))) (q (q (q (q (w 0x222c51442b18562 0x1ed64a18af68c77 0x1672336c58f0cd9 0xa44162459d807e) (w 0x6560158194858b 0x329a0acc1590405 0x16243654203824a 0x9e613c89488d97)) (q (w 0x34c222bc22d08ad 0xf4c29c48b5851a 0x22de1468ae88a73 0x7f246bc2a90701) (w 0xfc64b41fd807e 0x131e2c984c691c3 0xeea2c9c1310f59 0x163405b426f84de))) (q (q (w 0x2be2aa80ae816f 0x16721ddc5891979 0x9dc2f845898056 0x160e00885828b1b) (w 0x26922c7c58f158d 0xab446b42a38546 0x17c601588e08b3b 0x31923d6c02b18fd)) (q (w 0xfdc37148d780f2 0x2386507874a8dc7 0x3222471c0cd19f9 0x120c24d48f3838e) (w 0x243e2a681029203 0x74e2ec85f903a5 0x1c9228fc9c10a3d 0x344c28445d9942e)))) (q (q (q (w 0x2dec270814b0a1a 0x62e0c586888297 0x17e609483610b61 0x303a247c2f9091d) (w 0x277a392c11f0216 0x25d44318867113a 0x245e1838806922b 0x1ef248cc8e10ecd)) (q (w 0x8f444045458a8a 0x2202491c7d31006 0x249447e49298b1e 0x1d8c0e786dc9257) (w 0x284249ac74f125b 0x22c4608493781b2 0x253e62b875a9293 0x1c3c41e8d2d1ac5))) (q (q (w 0x19c41c49519072 0x306c05249578ec6 0x2a606c80a892cf 0xf72327c1db0c9d) (w 0x72437949698576 0xfec1718a2892e7 0x2bbc0dd8a6b069e 0x246c3d584df02fa)) (q (w 0xccc3ff87f313f6 0x133424684d492eb 0xd2c15a849c891b 0x18440af805909ee) (w 0x20e21a5c3530b1a 0x57c2e649778576 0x22443d045cd82b6 0x250c4ad47a1878e))))))) (q (q (q (q (q (q (w 0x200c1af87f492fb 0x12be0ed84ae92ff 0xcec18d828b15a5 0xf745c18bb29303) (w 0x1d9a4c6c3dd0d02 0x2422380c7010482 0x115a4c8c1d503b2 0x21c3ab838d00ea)) (q (w 0x114444888b10eb2 0x3c43b2843d089a 0x2b44ec86ad0212 0x1d4c553875f000e) (w 0x18bc038807e9327 0xac607860d1326 0x47c34580491322 0x60460a499b829e))) (q (q (w 0x246405c860a934b 0x7b40fd80ef0e96 0x8b45938261136e 0x98a077c0b30056) (w 0x3bc12981a9120a 0x1d4c3af81dd0b0a 0x2a9c38f40ef8166 0x264c62880e68b0b)) (q (w 0x12c2e48be306fa 0x113c55a826d07aa 0x2cc01587530ebe 0x3bc2c282630212) (w 0x3372073c60d0166 0x39c2f040ef80e2 0x47c345899b0e42 0xdf6251863681cf)))) (q (q (q (w 0x161615d80cd1469 0x20043e889f310f9 0x200c17e88068bc3 0x18f41a042fd8056) (w 0xbe419e46378b0e 0xaec23c84e48e3f 0x3dc10a80f0920b 0x55444581ea842b)) (q (w 0x29e4403415182a2 0x1fe409386f29327 0x26a61c688e29337 0x2ee3ac80bb0ec9) (w 0x222437d812704dd 0x200c3c9886d1046 0x1d9c34084e49367 0x72c27e49b78ec6))) (q (q (w 0x19ac2a58962938b 0x241441f466b82a6 0x19aa4ebc85b10aa 0x355424c466b947e) (w 0x20f4494886693b7 0x277e169862a9253 0x12fa0f7c0c703dd 0x59a4f2c3190642)) (q (w 0x1e620b3c2b313c2 0xe540a54799889e 0x27ce23c87e88297 0x23124fac4790fa1) (w 0x27f63b389f787ee 0xd8402e8d490ba1 0x60c30845d19a3a 0x267c6b982b293ff))))) (q (q (q (q (w 0x280616d808c933f 0xd02501c6870955 0x5f40f14a058c7e 0x1af465041e38f56) (w 0xd042c686d1097a 0x18da25ec2bb08fa 0x18de01f802b173e 0x163454580ff0c05)) (q (w 0x28462a787be941f 0xac3ba87f1141e 0xfc25c80590162 0x283e3fc874f0032) (w 0xd745da82ab07c5 0x33423e8b7f0682 0x1fd435d854f0f7e 0x283c03880790dd2))) (q (q (w 0xfc01580590fee 0x1d3c00c87750ffa 0x16c21aec54d0ff2 0xd4c1858439087a) (w 0xac01f87fb1486 0x284201ac35d006a 0xf5c2384a0f8c72 0x25ac4768669023a)) (q (w 0xbc421e83410c82 0x283c1c2843b086e 0x1d3c01f802b00b2 0x153435d87f50fee) (w 0xd63fd803506ba 0xfdc088882507c1 0x1fd43fd87f71326 0x1d3c34780730d76)))) (q (q (q (w 0xd402c835d0a9a 0x19061238b9687af 0xd4607844d07ad 0x11342f3403586ba) (w 0xd444283a30eee 0x2a7c59c40358e5a 0xafc310435d89be 0x279416883930716)) (q (w 0x1c7c55484790682 0x161c2d5863d05f2 0xbc423b8a2e8727 0x1fdc31b849f097a) (w 0x23343fa854d1742 0x6040af803f0b0e 0x16221d1c02b0b1a 0xf4c15d86371476))) (q (q (w 0x28b440043d793d6 0xe8c4f582f109aa 0x12f6015858d0302 0x179e25084a3131d) (w 0x20044fd897f0ff5 0xcf41a985e71a2a 0x1fdc2a48807097a 0x71c40289eb07ae)) (q (w 0x16344a983a30302 0x161c466863d0fea 0xe8e0af802b007e 0xac1ebc8ef0b19) (w 0x12f602c85510f7e 0x1774264821b0455 0xfc01587d903e2 0x20143ba87f10ffa)))))) (q (q (q (q (q (w 0x1d3c25e821b82be 0x12f62a685510f7e 0x3fc3ec811719b1 0x13242a887bf02be) (w 0xac01f87f90bba 0x179c1eb821a8bcf 0xac3a785510f7e 0xdec401421b8a9a)) (q (w 0x345415a84a3069e 0x201c01f802b119e 0x57c2a688050a92 0x20021ebc5510f7e) (w 0x1fcc3ff83d71592 0x142c178878a87af 0x345415a84a106a2 0x2d44400858908f2))) (q (q (w 0x254c0c081c71112 0xf5c374805b0b1a 0x86c2c388cd0b56 0x20140a3803f0056) (w 0x15443df815f0a9a 0xe8a0a3c4bd0e9e 0x15443df81471716 0x137c1a281e2828f)) (q (w 0xd1656487f88437 0x48a1d1cbfd0385 0x38c06d870b0d16 0x48a1ebc7fb0056) (w 0xbf2027c02b009e 0x126c26b84f5152a 0xf423c815b097e 0x16ac027870b0086)))) (q (q (q (w 0xc5c2c3869f119a 0xac07184b9117a 0x1fec17887f30ffe 0x13e039880307ae) (w 0x1c2c3308d77085d 0x1fe41c6820311fa 0x38c02788010616 0x20143fd82f10056)) (q (w 0xd3c1a9837b06f2 0x1ddc039832506a2 0x126447284be809f 0x11e42c388cd0b56) (w 0x2d46ba41238056 0xfbc05f870b0e5a 0x23f432a852307c6 0xacc17ec7f9071a))) (q (q (w 0x48c40088a50d4a 0xac1bd86bf05e2 0x20143fb87f30ffe 0xbf2091c0e300e6) (w 0x1cc01580e30d4a 0x328c32042fd900a 0x13341e284e701ea 0x1ffc159899f1446)) (q (w 0xaac29143258fe6 0x1c2c19287f91736 0xd4c1a187fb12be 0xac45282b305fa) (w 0x20143fb87f30ffe 0xe4071807313d6 0xaae15a82c7005e 0x161c46684e51811))))) (q (q (q (q (w 0x200c155880108f2 0xb1c01780390246 0xac071804f056a 0x1d3c40287f70eee) (w 0xbc45b6404f8a9e 0xc2c66a4123841a 0x2e6c46242ab8fb2 0xac07187fb0d1e)) (q (w 0x2c217ec6bf06a6 0x153c586432585e6 0xac3ec818307f2 0xc9440080e305e2) (w 0xbf63bb80e305fa 0x1fcc3ff87350689 0xbf43ec877700f2 0x331c3638902864b))) (q (q (w 0x1fea17ec2fd064a 0x200c2a5880713f2 0xac45e869f0dd2 0xd4c4ba432581c6) (w 0x1a3c5cd8474868b 0x19a419283450ff6 0x2c451f89eb117a 0x13c17e802b01c6)) (q (w 0xd1603c8d80864b 0xc921ebc30b16d5 0x13c17e8777068a 0xf6c5a988ce864b) (w 0xac3f887fd0baa 0x38c3a7868f0722 0x7b4290874f00b6 0x1b3c4e086e904c2)))) (q (q (q (w 0x28fc40284790056 0x13c17e80e30162 0xf6e19288010fee 0x1fc410e809703ed) (w 0x12f612980190eea 0x12f451f819b0f3d 0x20120cdc02b01c6 0x6040cd8a3f0246)) (q (w 0x20041ed816d1952 0x1ddc02782fd064a 0x1012027c02b01c6 0x21f438c88610482) (w 0xbc44868b4f041a 0xe44e8835106a6 0x38c0fd823701b6 0x71c65481810056))) (q (q (w 0x152c1a280790386 0x152c615412382da 0x624091815903b6 0xd1403c81c31952) (w 0x30aa091c16d147e 0x36c11b81fb0c9e 0x220c01682410e3a 0x360c2a581231a7e)) (q (w 0x70c0e3802b01c6 0x28fc1a2807902da 0x8341788b6a8247 0x38c439886b0337) (w 0x5b465481810056 0x212a17eca3f068a 0xbf409188470336 0x5b465483450302)))))))) (q (q (q (q (q (q (w 0x48e51f802b01c6 0x66e242831d05f5 0x1bf417dc05b04dd 0x29ca17ec8270eca) (w 0x60451e825f0722 0x1b3c4e08479041a 0x1ea4242828f05fa 0x6040da84c307f2)) (q (w 0x17742d980b104c6 0xac2c385ab05de 0x645b682f10d1e 0x28fc071804f0246) (w 0x135c4bd849a864b 0xbc410684bf0356 0x72437e847916da 0x233419281c713aa))) (q (q (w 0x48c05885870b56 0x28fc01580e3009e 0xbee0e482fa864b 0x1e3c37c8761024e) (w 0x1774192881f10d2 0x13c09180b10056 0xc2c5b6412381c6 0x3102091ca3f0246)) (q (w 0xc9644088631aba 0x256c51f86010af1 0x252a1c8c00b06f2 0x217c09585b1087a) (w 0xac07183910ebe 0x33d4041439186a6 0x20a202c26307b7 0x101225ec88b1972)))) (q (q (q (w 0x30ac0e144058352 0x7ec25e84050162 0xbc01c854b046e 0xf5c51f80e30076) (w 0x1cc02783910472 0xf5e00280070246 0xd3a202c94b0bb1 0x1cc027839107ae)) (q (w 0xf5e00280070246 0x303c01681c70f8d 0x1cc01580e30ae6 0x14027839107ae) (w 0x1c0028123000e 0xe460e3802c8247 0x135c27d89b30ec5 0x1a7c0da8181099e))) (q (q (w 0x177445e80590b66 0x2c44d6834f112a 0x235c15382c705d2 0x152c25a84b304a2) (w 0x28fc4f5802b01c6 0x178c42142518942 0x121c240885110e2 0xf7c04981f685d3)) (q (w 0x1be41c6886f07ee 0x1bf437986ff0dea 0x223444782fb0de2 0xdaa1ebc2e9043a) (w 0x21bc29982210bf6 0x2ec4ce89fd07a2 0x1d6c3b38bd90eb2 0x1d5c3b287611312))))) (q (q (q (q (w 0x24341eb86dd0ea2 0x177430e88fd0caa 0x27041748587119a 0x2ee058802b0d9e) (w 0x38c5ee84b717b6 0x128451f82530032 0x14003804f0a96 0x1e405d42218246)) (q (w 0x94c00c80e30442 0x13c2a584a1147e 0x2ee0918005000e 0x86c0f186050149) (w 0x48c12884e30916 0x2ec1a28a3f13d6 0x2960028007009e 0xb205dc99b0eb1))) (q (q (w 0xac07188890d1e 0x8e40028007009e 0x70c0c4829483c7 0x2c403c816d1952) (w 0x1b3a0f1c0e303c6 0x53c615421b8a3e 0x70c2a5818903d6 0x1e40b68ca9068a)) (q (w 0xbec3ab41eb947e 0xfa4110c80d0f02 0x14003804f0de2 0x270417485dd0162) (w 0xac07181eb0d9e 0x1be2128ca3f0246 0x49c4c4429590de 0x2ec1c68521052a)))) (q (q (q (w 0x1d6443787608177 0x207c3c7826e86d7 0xa5614a886f00b6 0x1e1440882fb0de5) (w 0x94405d836b052a 0x1c02789ad0162 0x270417485dd000a 0xac07181eb0d9e)) (q (w 0xbf205dca3f0246 0x2c405d87971a7e 0x14003804f135a 0x1b3c4e082e90bba) (w 0x28fc01580e303d6 0x6045ad40bb8246 0xac11b815b04be 0xc401c816484a3))) (q (q (w 0xcc3824295800a 0x2ec0f68295046e 0x2ee0f18123000a 0x38c4d682510161) (w 0xd44017817e852b 0x132c4b142fd891a 0x6d402c82fd07af 0x38c2ee85b30302)) (q (w 0x2c40f180a504c6 0xac07181e7135a 0x2ec11981fb0a96 0x13c51f89eb03d6) (w 0x97a0f3c005000e 0x16c3b142338996 0x34a437942fd8df6 0x8c436b862d0db2)))))) (q (q (q (q (q (w 0x6040da87a905fa 0xd441a98233099e 0xc406d8039069e 0x152c0f382950172) (w 0x19542d9869f0176 0x23f42ee88bd0ba6 0x78c0f580b1135a 0x1c027802b01c6)) (q (w 0x28fc4f58123000a 0x23f44628c5a8177 0x1a3c2a58bad03c7 0x36c01c834f06a6) (w 0xac07180b90062 0x1d6a018ca3f0246 0x1bd440a878905f6 0x14003804f118a))) (q (q (w 0x270417485dd06a6 0xac071868f0d9e 0x9420f3c123147e 0x156c11c82e503da) (w 0x219c5a38197071a 0x38c37a884f10ca 0xbec3b341978056 0xfdc41586ff0f36)) (q (w 0x1c02781e7032e 0xba42ee8031000a 0x38c34786cf1382 0xc60918a3f0056) (w 0xba401882210de1 0x38c2ee86cf1382 0x14003804f0056 0x152c3478123147e)))) (q (q (q (w 0xca449d83168063 0x2c401886bf0a12 0x294091800501c6 0x310461f40318176) (w 0x8dc0fd8c0d1ab6 0x296015802d0472 0x65e00584890f69 0x65c0a882a30b21)) (q (w 0x5b40e18ca90c0a 0xc41a280790246 0x218a018c54b0176 0x1c5205dc867115e) (w 0x231419288671ac6 0xd4c1bd868b175a 0x14003804f0056 0x54607180b10062))) (q (q (w 0x219c38a82410175 0x65e1dc84a68177 0x358c2b188230f26 0x22f435c82410aca) (w 0x79e46288c3063e 0x216c0f5c2030ecd 0x1c02781e7109a 0x38c091802b000a)) (q (w 0x1c6c21f88c883cf 0x79c38987030e1a 0x2ec46288c3063e 0xba40028007009e) (w 0xac07186cf1382 0x2c45d6868b0246 0x191205dca3f01c6 0x230c15c831f087e))))) (q (w 0x2eb438a8523118a 0x1c7435086550d16 0x1c4c38887170e1a 0x1ec015833301c6) (w 0x79e27881230062 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134342),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,107212048482320),(21,129),(22,4722659250934043246624),(24,7896138811487173083271),(26,1094503916765306944),(27,747786512751825662769891762190),(31,524351),(32,1053962723153895571),(34,6752269527285920596103),(39,7896138809285666750528),(53,193138595101796551330933891078),(62,8117508742071639507089),(70,247616118186611489771324874758),(77,916177787583101432530488442964),(78,534854176828936409132123234440),(80,136905372664015),(81,873796744135131270),(82,22655661812926858045089259707397539369040050782240),(84,7933045805483658739859),(87,100614307520609),(88,11677450286),(91,8117112376369988747320),(93,5030631857609640391373793810120839),(106,118477903405421912725274630),(107,616566986052641302224039329937),(112,15827824379233628250182),(113,63),(114,8707921672962785788108),(115,842269347316768798),(119,6494042131851751071879),(128,3320711202731244797958),(129,14362787926),(130,9150666025084814098529),(134,12215238702),(135,12322780866295170981919),(140,132502694854686),(141,886395294889699762668029886470),(142,10551816850933027094542),(144,1117021358502338659),(145,8080637788417045225607),(155,80273610948643),(160,279240771163570190),(161,873792345753075846),(162,136905372663886),(163,14428930095),(164,26911473698),(165,72846451628441024945823924),(168,5030567483216440277081212587278471),(172,8412526041763293757582),(174,122406174417886809864421391),(178,8634058125027579117706),(179,616566985757421332853243265200),(183,9150566945893011947617),(184,100066833784966),(185,1058448728514699406),(186,1693419988130340920),(189,132506923409581),(190,132506923434153),(194,163831125229611),(195,163834346553387),(197,8670789466544439402664),(198,111830066050899828258783266),(202,1116993321895206976),(203,36574323054384873835348002),(204,14362820694),(205,490941842641739810),(206,12618090910408099094550),(207,8634040110627459268779),(210,15704891488),(217,11142342363015744405542),(232,4132521059414798778384),(233,4132521067661337313296),(241,4908882930623086780621373156098070),(242,131953543487662),(243,337600322021034064846500737247762847227928),(244,128650578780224),(245,614056949539431761371321581593),(247,93694961032858202682998803),(250,136355616522413),(251,19949416089176351397003270),(252,513446645296685062),(254,1089999760469262386),(256,1094500066327388328),(257,38689205305893832251138073),(258,136354140340344),(259,8965991420966902775942),(260,1089971177462849682),(261,1089973376486105234),(262,4722884455655631470634),(266,7969808679346279465096),(267,1080966727188471920),(269,4908922545913269858524831800606770),(278,516126),(279,12323415953557894586438),(282,416),(287,136351656902713),(289,1116958682111197208),(294,1612345847780663369),(307,6711361570),(308,516155),(309,1117005969499996217),(310,1085489020795371696),(311,71946493676246668789299004826024402958),(312,2596448044912359161173876716994592),(313,824256598410469415),(314,1491007),(316,195611453197918226425913270294),(317,10551893420373096783894),(335,136905372303390),(336,213312772874316),(337,9150670553428352671944),(338,7416487435122425118868),(341,8670902071379267944479),(344,120410953392322),(350,103375480398456633684475911),(353,247614002861602096447494873094),(354,8412701704141678436551),(357,1932092074401251350),(358,38689795484596856347287584),(368,8412710712440176369806),(370,4722888963653842223154),(372,1666464917665529957),(373,170981038243878),(374,16710631478),(375,199018785882147),(377,70729798237272470224715911),(378,873801144329429126),(379,8855274888140710928435),(381,8782530966338704681682979587874833),(383,3813882065300745528671451802935509176373493791),(386,108211921663782133833261063),(387,136347495440417),(392,13356433560114186379343),(393,1085497266461343889),(394,1053962723422486666),(395,1053962173263995018),(401,15200626076826045120544),(402,74962256217094287694217248),(403,16711901397),(407,130305886519453),(408,8892321549808993648813),(411,64640729236572871077548868048787881999),(413,1504246261309063238),(414,1504246261309063182),(415,1504246261309030414),(416,1504245711217672206),(421,59489078611643519857826804760444264490),(430,8892389113700082729166),(433,129207314825423),(437,111834272372427641254723614),(439,2028478670243140771177216585777168),(442,136354274697336),(443,72846451628437176856469698),(446,316949224232456710718417666062),(449,7674638256168789745799),(456,6530723898583773806624),(457,174243681686425344866158117027437330317326),(458,1085496717980950733),(459,12470512453668838203410),(465,614091105974070521880817033358),(466,15839289450),(467,87971467567251),(468,1089988771796639890),(469,1089990970819895442),(477,544997683224887352),(479,1121528812326690989),(481,516151),(484,38689611206323248063561770),(487,1053962164874338334),(488,12618090910408166268950),(490,8892357580805304238225),(491,9150675060876002099371),(493,579418808948415062281202778248),(494,1540279456911474758),(495,1540279456911474710),(496,1540279456911376406),(497,1540278906820018198),(499,203417369329699),(500,14362001441),(508,4722848421910810181674),(509,75264524660125464578768974),(510,12987016787981905428497),(512,123314123386405014953541657),(514,120958292951208),(518,2596430709821804028838362921353250),(520,9187505488733838868674),(523,12987016787981637378080),(524,1085496717980688559),(527,136354006220952),(528,62476312249936261170533370821792563266),(529,1117012018358452376),(535,1558296054712647754),(538,2028436574840937818127297423867935),(549,8412710713539151020189),(554,3416427),(555,70730204155683842242002974),(556,12987052816778052313120),(557,235301998436383),(558,891425031574052341966958944307),(559,11437373169657520111647),(560,11142315338119512449038),(561,465561775529085388878530137027915878514722),(562,8296213655892576266989453028089870),(563,4722722293080878473238),(567,12987084341976316444752),(568,12987084341976316444704),(569,12987084341976316379168),(570,12987084341976047943712),(573,194621209395299),(574,22482518078),(575,1693419988130340952),(583,38689574240771459292577806),(587,13355960682152842616874),(594,6641602578036832870431),(595,4464584989983174574114),(596,9150675063626861543596),(597,1621361844068098120),(599,1121528812326477993),(600,1085481323140030609),(605,2028404387190879880135135098822670),(611,299615645240530842604924239904),(612,3547447),(616,71335294263840300300902575),(617,1062978719843696715),(621,542256426412288943439185444886),(622,6125881982250684735367682497757198),(625,1085496717980688557),(626,1612355194636222534),(628,123314123386405015691821122),(630,106390194929469433955590176),(631,1080994218401956012),(633,114363102224523),(640,38689574240775307650523198),(641,8356949506672030896337829201444889),(642,123314603015258981840576578),(643,4722762847470307754006),(653,4722762847470911733782),(657,12618090910408166268998),(658,3407934),(661,14698561611),(663,13726043988680449474610),(666,113652751997893262736949304),(667,204517216788564),(668,103371201177185291808202822),(674,1116994974383554617),(691,30789547065374),(695,10552627581334896435214),(697,120410886070429),(698,9187505471138766872729),(704,3039294),(705,8670996659618042208395),(706,31435281399264344583561247),(707,28455206974),(708,1089999757382254630),(710,576490992027648014),(711,4169401058206027333664),(712,70730204164734479723012267),(713,596756015787733446905841197195),(714,1751936541212688390),(715,963884133267914886),(716,1769950939722170374),(717,13872496542762679066649),(718,131955691233486),(719,1058448728514674830),(720,26039058466),(721,4206308040657774854162),(722,1823994135250616326),(723,1842008533760098310),(724,27448344610),(725,3481963),(726,481939041164967978),(727,65289410679054060817121415),(728,4722803382616404246560),(729,3547439),(730,96218677321870),(732,1612351895698735142),(734,3186967),(735,16241877106),(738,3514649),(739,3547417),(740,65289410557456870878118033),(741,3383583),(742,765690006139756583),(744,240186664672805195932252684305),(745,3514655),(746,4722645723640808783886),(747,16175038637),(748,1026941673333424296),(749,14499591248083033849922),(750,28992077886),(751,27112800290),(752,6490985162156895723097137955078176),(754,3186987),(757,14765695187),(758,1058466322848489614),(760,927837185045168150),(761,2744623),(762,13355929156955920621615),(763,544971292731113504),(764,38689205310393033831997457),(766,8929021365028077322352),(767,96718529974000387191210001),(769,222108462825515),(770,1085481323139809415),(773,4722645736836559159318),(774,12550791307),(776,1360117327257264170),(777,80273610948709),(780,14508844000472858901004305),(782,3547457),(783,3187043),(785,14647165200672710262850),(786,30226318681666765529079842),(787,3318099),(788,14942313105852063088706),(789,15052993570294320398402),(791,80273610948638),(792,65289890366482862352572564),(793,15200693639617622704176),(794,4722888963654916128830),(796,26297162157928485549760526),(797,1117025214578426056),(798,3481935),(799,3514703),(803,14698152093),(804,1089951383434608754),(805,12322861933837510909966),(806,3383639),(807,8892357563211104788655),(808,3449175),(810,3514711),(814,3383643),(815,120410080764051),(816,3514715),(817,30226576990133590396829762),(819,1080944184179867760),(821,12550856877),(822,34155991763778153507848224),(823,596756014607177867081553363110),(825,1116972981198831736),(826,111225344855148633803726895),(828,14698496093),(829,657601420891791393),(830,1896079222515712050),(831,10551929453568162258958),(832,113255536713758),(836,819751900950118568),(837,1245217),(838,111834272372428192889913394),(839,1179681),(840,14765162529),(841,13651644542627565428786),(846,1053922586415644778),(848,3506223),(849,4722762847470307696671),(850,1058466322915647630),(851,1080994218401956027),(852,131956228186224),(853,3449203),(854,1094481374629716102),(859,136355079839911),(861,117661569179712),(862,3449191),(863,114363102478471),(866,2040035),(867,1859767),(868,13283268087715690463270),(869,544997682688016432),(870,1876001),(872,28186771518),(873,136355885244595),(874,38689869388681037228924990),(877,702640712008851471),(880,1089999760469147678),(881,36574286124867380379582496),(896,1116976274834137118),(898,70730204160208885702017159),(911,12322906976431257542670),(914,1802273),(915,1085487371528036553),(917,119859250954271),(921,13893132430),(925,71032730817071915745009798),(926,1053962166686146591),(931,936862535235526801),(932,436884901674221593),(948,1540347076943732806),(949,542278792683690479596989579286),(951,819735405792378934),(953,837749804301860955),(958,16175038669),(961,14315123807345938333762),(963,981864992377716826),(966,7674638254519522304142),(968,132506923507913),(970,986405980098650317),(972,16309199005),(974,74962293173687814068961474),(976,72846340947973834647601346),(977,16926990841650492131713038),(979,16309256373),(981,132506923434160),(982,927841583091802154),(983,13872496542763753152599),(984,106390195037559124419862560),(985,1085495067505189009),(986,129756399468738),(987,824256599686324359),(989,13960339651),(1008,1117010367815032890),(1031,1085481323139833991),(1038,72544183090809514660061227),(1079,13651108587332195508274),(1083,14698127393),(1090,14698561693),(1091,200118431989836),(1092,131951059410991),(1094,24025825347),(1095,24025825315),(1096,1026942225639678146),(1097,113813011112078),(1099,11142342353119804121105),(1100,38690090808156715758321702),(1101,117661167575174),(1102,136347026006112),(1103,120960977658003),(1104,72846193301955953345216706),(1105,136354073100408),(1106,1058459725644046478),(1107,1058459725644292241),(1108,2941215),(1109,316932297167877614730114940942),(1110,3449209),(1111,36574175403855695988514848),(1112,8412692696941886718105),(1113,120410953302163),(1114,30226576958603994689978374),(1115,284756435391235138336973930502),(1116,12986944725439260139551),(1117,10551974489564368805902),(1118,27717009470),(1119,3088695),(1120,4722911482202137542712),(1121,4722803382616941117472),(1122,4722803380417380991008),(1123,1080943081916342302),(1125,1504253408134668358),(1126,3481959),(1127,4722884455655363035174),(1128,131956026589296),(1129,4722911475605067776056),(1130,544999334170263614),(1131,932341891634372743),(1132,7600508964515795796040),(1133,1058466873409683663),(1134,129205167079599),(1135,15839617219),(1136,100063678767134),(1137,12617964804670193328159),(1138,132505110683753),(1139,8412670175645416308881),(1140,990879889489076371),(1141,1058460275534078091),(1142,3547423),(1144,490950640211165218),(1145,96218407903247),(1146,133603213631658),(1147,11806425149669892284448),(1148,1080949682140356689),(1149,16308986003),(1150,28723642430),(1151,14508844000472858901004302),(1152,196819360170022),(1153,71032730817082911062605962),(1154,108203325485551235583631439),(1155,6443196475),(1156,98967590600734),(1157,91282533294896190184472590),(1158,9664208929),(1159,16308944982),(1160,8356652372349728709480075435048992),(1161,11437526296992653131814),(1162,13873068568090780794976),(1163,16643981345),(1164,136351656124446),(1165,132506923630800),(1166,247615514129579597174357114886),(1167,132506923581642),(1168,963850593868234838),(1169,1117024661197946937),(1170,3514721),(1171,2892097),(1172,74962256181069889258635296),(1173,23690477630),(1174,1080943079768596510),(1175,3449143),(1176,15532437764030356307990),(1177,316941969902793790644325793824),(1178,131951059410974),(1179,64986551913254707258335368),(1180,80273610948704),(1182,120960977592525),(1183,14698537165),(1184,3481903),(1185,229),(1186,3383607),(1187,240186664156269352916145717279),(1188,4624921765511848427887129443590280),(1190,2810143),(1191,113256140496911),(1192,5030631855189759204914729270501408),(1193,576490992094797838),(1194,26599578134329822517215302),(1195,1080977167783157775),(1196,30225580672271335293075471),(1197,1026942225773822146),(1198,1117010367546597430),(1200,136351656443961),(1201,136355684122804),(1202,136355684163757),(1203,1085496718115086512),(1204,1540279456911474767),(1205,3383631),(1206,12359895043470191624224),(1207,15839207605),(1208,968388282987126926),(1209,8043428983966091583535),(1211,1080977167783485511),(1212,6899902034916351762566),(1214,121510733349058),(1215,1080977166776803392),(1216,55497419007054343473973257905663180870),(1217,1612355194635993126),(1218,74962330125735402235445422),(1219,128650578780190),(1221,128650578780256),(1222,12618500788002036047954),(1224,810745251450986526),(1226,1085487920612253835),(1227,132505715417264),(1228,3481969),(1231,71032804604064704868483266),(1232,972895730300797011),(1233,6494024117452704669832),(1234,13356212883732445225039),(1235,12550856851),(1236,103367400738063147782823967),(1237,64987400504012844940984455),(1239,968387732895285383),(1240,1794243),(1242,113808983597127),(1243,108208011521547037917765662),(1244,1531955),(1245,2434136767347830231678982132613144),(1246,450396248902615046),(1247,113643749955256794804297784),(1248,3416435),(1249,91277847263391892178780174),(1250,111225898279994890608189487),(1251,1117021357562339383),(1252,136905438937174),(1253,16711041110),(1254,8053997654),(1255,7651115062),(1257,1053944579265749130),(1259,7261716727096987752094959770746959),(1260,12550594707),(1261,7261360159862230810430224095346760),(1262,9150639005139001606187),(1263,123314123350373469155549250),(1264,8892357580805304344770),(1265,14351864159359312584710),(1266,1630361895557537869),(1267,14161502355),(1268,1612342547366469679),(1269,1982691),(1270,12550815787),(1271,1058466322848465038),(1272,1058470171608998027),(1273,1053944575104409658),(1274,1053942376081154102),(1275,38690090776630969282052128),(1277,132506923581610),(1279,11142315338119982219311),(1280,2028471241696026172677569518837766),(1281,1837534626181881928),(1282,1932087675817869326),(1283,1058448728581857422),(1284,1802357),(1285,134156593750236),(1286,133605361377482),(1290,1085485721589465289),(1291,14765433011),(1292,136352528539703),(1293,13651108582383788974135),(1294,9187564032778806075537),(1295,4888645085047202400040100240490528),(1296,1089973926577488018),(1297,8412701701392228221122),(1298,958557),(1299,477436539975327778),(1305,133605428519127),(1306,3837238050095519621142),(1310,450396249506594822),(1311,16308986039),(1312,15772115083),(1313,1058466322915647686),(1314,6715263390866586460175),(1316,133605361270931),(1317,1526756559844163590),(1318,916185041101089603360561643579),(1320,132502963167313),(1322,129207784562893),(1323,132506990485703),(1324,16712098028),(1325,1062978718233125003),(1326,13577312604388730871887),(1327,133606502260949),(1328,1657391190910009392),(1331,1117022464725639347),(1332,1116992773347090489),(1333,1085496717980852429),(1335,11437373169657520209951),(1336,15089733922307694649350),(1337,1666430276136091730),(1338,12322934001328026411082),(1340,16712098012),(1341,14765744211),(1342,133605428519125),(1343,12322934001327489499150),(1346,132506990485680),(1347,8633913996085943459883),(1349,14942272563556993196038),(1350,129207382008015),(1351,14698619093),(1352,14765744203),(1354,75264340161154582289383618),(1356,129206173704365),(1357,11437499272096421175318),(1358,1085481322938507406),(1360,893021),(1361,200118633341009),(1362,110025605532102609328504906),(1363,15772115119),(1364,38689574245281106435366974),(1365,61579966644258),(1366,16175161564),(1367,1058460275534569670),(1368,8296332496021207130562548075782162),(1369,10738704477),(1370,1026942224498704541),(1371,931043344366741608341088960596),(1372,130305953980587),(1373,8892389114799325806786),(1374,61146942257474661108179847882746691650),(1375,299616854830487293131156373538),(1376,1630361895557636173),(1377,24227119138),(1378,16376537323),(1380,8670996655768946098318),(1381,12618090910408166269007),(1382,73148646149317541103812746),(1383,599233709292125307270466224332),(1384,1085481319381712967),(1386,9187505488733100589209),(1387,13651581526867331268658),(1388,819754099772031030),(1389,1666452823103922226),(1390,12618090908207934595091),(1391,792729753027223687),(1392,12322861938235892965390),(1393,1666452816124461138),(1394,1630361895557636170),(1395,16711909557),(1397,65288746528717261354746001),(1398,75263602025646816876478609),(1401,16175161437),(1402,8892393620597372199057),(1406,16376537261),(1407,513468638348206114),(1409,132506923434089),(1410,1117020815256895700),(1411,112443752355270242096283730),(1412,279804675603033005059975168034),(1415,8670987639222433071242),(1419,16712040629),(1420,9187505490382368080066),(1421,100059920646177),(1422,133605428519059),(1423,981884778284761119),(1424,981886985562406943),(1425,1085463728604979342),(1428,71032730812578761746538634),(1429,6643924998),(1430,932341891634348177),(1431,14765400237),(1432,128106460790951),(1433,12281626654),(1434,968388282986668167),(1435,14832853022),(1436,8892389113699881304268),(1437,1103514961828012178),(1439,14832853088),(1441,8412701699742960730254),(1445,14698127477),(1446,72846414644858892733243558),(1448,1058470171944542378),(1449,450396249775202322),(1451,111829918476942290041921591),(1452,20066369570),(1453,4722645732437975711782),(1454,11437499272096421175334),(1455,12987016787981905813536),(1457,16175030477),(1458,12550529163),(1460,14698496157),(1462,1089991520709853330),(1463,13825064993),(1465,128107467563142),(1466,119311374540934),(1468,1121528814205796553),(1469,129207784546474),(1470,113259361722383),(1471,1504250109666910222),(1472,100062000963623),(1473,12617969311018801094687),(1475,936845488643383327),(1476,1080994218401956011),(1477,113253993013263),(1478,2435231451799701569542),(1479,1089970077414260850),(1481,12550774923),(1483,98967590600768),(1490,136355616514221),(1491,129207784300717),(1492,128649974259743),(1493,316941969902739739749866799121),(1494,136353804386393),(1495,12322906976431257542726),(1498,2028466291749516073564784185065478),(1499,134156526633132),(1501,99516541018265),(1502,1058470170803527855),(1504,38688983890914605919617038),(1505,1085496717980590253),(1506,13577348635934797078575),(1507,4464621008333423632416),(1508,8892393618398818992328),(1509,1085466478122246174),(1511,684613670324084766),(1514,14630469665),(1515,963836847221055518),(1516,100611824230430),(1518,8634058125027780444298),(1520,8855364996965891448886),(1521,65288746582760457151651976),(1522,927841582420713487),(1523,121510733201462),(1524,1085487920142893237),(1525,616555801939071663091001532552),(1526,1121528814205788361),(1527,16309248213),(1528,279807396055134078693114658850),(1530,130305752514731),(1531,13208337178971343347759),(1532,96768767614991),(1538,15704342561),(1539,8892389113697733558444),(1541,1117025756146180201),(1543,1277985),(1544,65289927079803932852248712),(1545,103372086783084842814472214),(1546,13355924648408021327914),(1547,8412557571359201657000),(1548,3689646084755191750662),(1549,132506923376816),(1550,1085463728873414798),(1551,8670811983992216232071),(1553,1053941280395296874),(1554,1026919682631098536),(1558,1080943078694838302),(1559,7261402253752649268110111027814434),(1560,200118633341003),(1561,927841584031326247),(1563,297139463225707137219013705794),(1564,981897975645864011),(1565,1080977166776803358),(1566,4464548965584470523936),(1567,98967590600800),(1568,4464548963385447268384),(1569,14351864157160289329175),(1570,1116992771199459367),(1571,7305586271207541497895),(1572,113643491624268673533354039),(1573,12322816897841237450783),(1575,1117025214511251650),(1576,7932973744041330139274),(1578,119853210361887),(1580,23878056036510077672480790),(1583,516143),(1585,72543223806133317556904078),(1587,120956816400529),(1588,15054155518791807418406),(1589,121509458231453),(1590,819734300173066256),(1591,747805852612919974604967370790),(1592,299611716231621604707718938658),(1593,102816284008587),(1594,14353179240691906969638),(1595,1612345847780401199),(1596,108203288578545141852454946),(1597,8670956117324985655441),(1598,27717009467),(1600,1914089222441812010),(1601,12482723873),(1602,7158178969948368552070),(1605,1080963973643624487),(1608,34088149114895),(1609,1666395091227000882),(1610,1116992773615525945),(1612,932341891634348167),(1613,188030850195478),(1614,7140022261010161706786314215194656),(1616,13208310157373579124783),(1618,222853085791537283609869303823),(1620,932341341542989959),(1622,122407096840666035289055247),(1623,1121528812259319953),(1624,842269349196734606),(1626,824254950418817166),(1627,8892357580804700258461),(1629,21270102386405180619838738821783470112),(1631,9150404794861318774800),(1633,873801144329126022),(1638,1523770),(1639,119859250462751),(1640,132506923524253),(1641,1693423836756484184),(1645,8043744286519219970071),(1648,6862846396840844943391),(1649,8412616124200396234900),(1651,55617266144289887205113992),(1652,1117012562408857631),(1654,16107659376),(1656,65288783476248604570755222),(1659,1612342548507516966),(1661,15839486109),(1664,111829881506892948957519927),(1665,936836693154471951),(1666,7674750846159474008206),(1667,13872942405724469526584),(1669,13651432850903882489931),(1670,119859250200607),(1672,1026919682966642856),(1674,13208386729564038422575),(1675,10470162465),(1676,134156526633141),(1677,8855491099955487432747),(1679,564559296720049967720033296521),(1680,1116978476005138519),(1682,1117012566838542367),(1689,1089990964241752083),(1690,981897980947316767),(1691,8929309629489828135026),(1692,8929151952371149709393),(1693,73148904228073844054827122),(1694,1058470170803527819),(1695,16241279009),(1696,1089973372056199199),(1697,930969599633459168234279731234),(1699,1053959970750283865),(1702,4464548965584940433470),(1705,7158178974346951868550),(1707,20106946762926915177428815806558953478),(1709,9150548929847785488473),(1710,1117024663345430617),(1711,8633913992243559088167),(1712,12322934001328026411022),(1714,4624906907208693519405783526310024),(1715,12483747926),(1716,8929160991461878939726),(1717,37887480772766443279360020708420886664),(1719,7674777867756701311112),(1725,131956093894768),(1726,9003092100538456178875),(1727,1080984316958097520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2c5d688bd0a05 0x13c0f3802b01c6 0x219a110c005000e 0x884426885b03d6) (w 0xac0a880bb03ce 0x28fc09180e30162 0xca426f83168177 0x1430286bf0c76)) (q (w 0xc41bd80730246 0x79e19088f082a3 0x79413183d707b5 0x54451f80050d7e) (w 0x2ec01880730086 0xc403980430106 0x1b2c12140838176 0x87419281cb11ee))) (q (q (w 0x79601585dd0c3a 0x7ae18381cb0d95 0x8863b1812b10c5 0xd4c0f281eb83d6) (w 0x2ec07481510106 0x2c40028007009e 0xabc60b408381c6 0xd4c11c8591046e)) (q (w 0x38c34580a5005a 0x32a4003804f0056 0x32d40e181c71962 0x48c00281650072) (w 0x1cc041816d183e 0x91c11b404f8062 0x148a052cd11182e 0x211443988531ab6)))) (q (q (q (w 0xf415a80a502ae 0x13c06d80430a9e 0x70c65888fd0caa 0x20c0b68ca9196a) (w 0x1cc091802b01c6 0x1772018c54b0062 0x91c673404f85f6 0x3c41e3807c8107)) (q (w 0x1fc04088e7016a 0x1fe2a7820a80fb 0x1f2052c2c70835 0x1cc0218c0f0d9a) (w 0x36c005811f0d1e 0x2ee19781a680fb 0xbca03fc07f046d 0x72c3364123800a))) (q (q (w 0x1f603e868a82a3 0x25e20abc30f14b5 0x130a0f2c00500ee 0x9c46204231866a) (w 0x18e2119c1cb18be 0x2392121c2b500b2 0x30543c7424786a6 0x311a128c13b027e)) (q (w 0xda45844271856a 0xabe2c18902852b 0xb1e01580e31255 0xc7c460819711a5) (w 0x1e5c163847108ea 0x4b401580e3104e 0x1c7420388050482 0x32bc69b8312832f))))) (q (q (q (q (w 0x57c0608930858f 0x27343ea86d10476 0xac3dc80e30a96 0x1c740cb8883100a) (w 0x32bc69d82c6832f 0x18aa163c88315ce 0x230c462843f06b2 0x23f449284ed0802)) (q (w 0x65e0cb886485e7 0x111c22588e71a09 0x1d0417ec13118ce 0x1640cb882910e6) (w 0x177413780671076 0x34fc0e5882701c6 0x201401588710f2e 0x34cc4ac43078f72))) (q (q (w 0x38c2ee826f060e 0x21c469f81cb104e 0x1e5c3dc88050056 0x18c405a8740860f) (w 0x19244078b350566 0x3f442c89950602 0xd3c41488730116 0xc1c43f837b069a)) (q (w 0x38c0168239032e 0xfbc402802b1a7e 0x1d0417e88588603 0x21c441387830882) (w 0x21940cb882910e6 0xc96050888285fb 0xc042ca82fd0806 0x11cc46283ef076a)))) (q (q (q (w 0x21fc47e892510ca 0x209c1378061060e 0x1e5c69f80e30bba 0x1ee4402802b10e2) (w 0x8f405787d485fb 0x2014425840b0592 0xca60cb886501d2 0xa7419487b10649)) (q (w 0xfbc16b846906e2 0x249443f8d3f10ca 0xccc071802b11fa 0x21fc55b82c6853b) (w 0x10f436888ad060e 0x23f4492886508e2 0xb6469f802b01c6 0x11c418f83710536))) (q (q (w 0x1acc3218659053a 0x1ec432815d0b2a 0xd3c19988fd124a 0xb4183887f06f6) (w 0x1774413826f00c2 0x21c43cb8d3f01c6 0xbf43dc88050056 0x212c06283e08537)) (q (w 0x21644ca8649166a 0xa6c04580fd0602 0x38c01588fd0caa 0x21fc1bd834f056a) (w 0x292c1cb429b860e 0xdec3c68740853b 0x71c183887f032e 0x4c41d3429b8536)))))) (q (q (q (q (q (w 0x1cc32481970e82 0xe0a14dc29b00de 0xcc45c742c78262 0x15402580490566) (w 0xb1c32480850112 0x42405680b50166 0x23142388353087a 0x21fc432882910e6)) (q (w 0x9bc0e38925060e 0x21c43cb85dd104e 0x1ee414d883b00ce 0xac47e88051a7e) (w 0x1560cb813101c6 0x12415980bb171d 0x21404480530096 0x2cc1ea82c70c92))) (q (q (w 0x20a443980ad016a 0x172467140bb8262 0x4c402a83ef0176 0x21fc0cb882910e6) (w 0x71c23380b9060e 0x1e5c2ee882704de 0xa6c41d806710e2 0xac4028d3f0f72)) (q (w 0xf8202ac74101c6 0xcf205dc2bb07ee 0x10dc178843d12da 0x1e5c02741978876) (w 0xac0718871104e 0x15437e88051a7e 0x30da02ac7650f72 0x18ca14dc2dd0aba)))) (q (q (q (w 0xac07185b1117a 0x2162163c1cf06da 0x350a17ec0ff16d2 0xbf43a0430184fa) (w 0x1d9402a8bbd0fda 0x1e5c18042fd93d6 0x79c27f430190e2 0x21c43cb830109f6)) (q (w 0x15ea180c4b90946 0x113418585cd1572 0x3fc12b88590456 0x16455387ed0e82) (w 0x27343ea80cd0ade 0xc0444182fd0a96 0x1a7c35c88ed0992 0xac40288bd0bba))) (q (q (w 0x1d9443f805501c6 0xc064b387aa85fb 0xcfa183c4270675 0xc962c7835f07b2) (w 0x38c46284071399 0x169a194c02b1a7e 0x18f438f806301fa 0x18f45d789df0b0e)) (q (w 0x15c0b2432f8b0e 0xb744dd433186a2 0x1af4194849d1306 0x16c41da84410da2) (w 0x38c69f802b118a 0xb7615a882710e2 0x226c2cb805717b9 0xcc401d82dd07a6))))) (q (q (q (q (w 0x20ec21281c302b6 0x11043b2887b065e 0xac46285b1076a 0x209c43880e31a7e) (w 0x1d40e080550f2e 0x1e5c43d832f1076 0xed402a8871104e 0x23142d887650882)) (q (w 0xee69f802b01c6 0x15403a8a071a81 0x1540c98d4085bb 0x1642158a7e8653) (w 0xb7441d83290382 0x18f402a87650076 0x34fc07185b10b0e 0xb1c402403b8056))) (q (q (w 0xee01d86fd1a7e 0x302c2018bf109f1 0x21c441387971106 0x16c41da88bd0d3e) (w 0x34fc01580e3118a 0x2e240a68688858f 0x152c49e857b09de 0x16c421e8055058e)) (q (w 0x13c40158d3f01c6 0xb7601d885910f6 0x272c41d8a9114e9 0x161c31e82c705ba) (w 0x34fc07185b1087a 0x21ec01d88590056 0x16c201dc4f105fa 0xac69f80e315e6)))) (q (q (q (w 0x341a163c03b10fe 0xb762508805047a 0xbf6261831b094d 0x56c3f682551225) (w 0xbf40c081bf04c6 0x8f42bc85310ac2 0x22b402a88270f2e 0x161c2d586d1125e)) (q (w 0x135c402843d01c6 0x1b4445682dd0a16 0x21ec2d883b5087a 0x231401d887f058e) (w 0x273c69f802b01c6 0x38c462888307ee 0x216216ecd3f0056 0x272c28082bb045e))) (q (q (w 0x161c31e82dd028a 0x16c421e88c507de 0x21fc0158d3f01c6 0xee163887b0076) (w 0xec0e385f7139d 0xac07188c507ee 0x8be44188051a7e 0x150427e85fd171d)) (q (w 0x15ec597857909ae 0x71c21e802b00aa 0x34fc2d8803b045e 0x38c01588bd0d3e) (w 0xad435189c88077 0x10d402c883b069e 0x152c3ea87650976 0xd4c43888270f2e))))))) (q (q (q (q (q (q (w 0x38c2df87ed0076 0x1762117cd3f0056 0x1fc11b814f02a6 0x1fe00380db02da) (w 0x9043ea871d015e 0x16fc11788830bee 0x15443988c3087a 0x38c015802d0472)) (q (w 0xfdc4e7422f9a7e 0x8bc10e854b1106 0xc8c27489ca846f 0x1d9421a814510fe) (w 0x1f542fb88830b52 0x209c3cb87ed046e 0x38c01588bd10e2 0x16fc11783ef1a7e))) (q (q (w 0x8de287887e845f 0xd3c0ad82b51305 0x20ec37e8075165a 0xd4c02a835f06da) (w 0xcc05786888483 0x8c441d4033837a 0xcc0e0834f0302 0x1540bb86b7093a)) (q (w 0x143426b85870b56 0x90443f850f0942 0xac36886bd1106 0xce01d835301c6) (w 0xd4c15a83351ad1 0x130c24e817785e2 0x15401981bf0302 0x143426b85870b56)))) (q (q (q (w 0x143c25087ab10f6 0x1af4441824110fe 0xd4c071802b0da2 0xce11781c70076) (w 0x6f646982d718e1 0x2bc01880711a71 0x6f411e87d50aa2 0x70c0c084c30632)) (q (w 0xcc0ad8b4d037e 0x143c26b887b0942 0x90443f850d0f56 0x21c441387971106) (w 0x16ac36886bd00aa 0xd4c071802b0b0e 0xce11781c70076 0xdb441d87470df9))) (q (q (w 0x6fe1a9805506be 0x1274648856f1395 0x1a240c084c302ee 0x14343d584d710f6) (w 0x1b4435e8055095e 0x23f42e985870b56 0xec1a980e30056 0x12720bbc1c70a96)) (q (w 0xad403a81c302b6 0xdb40df883b0dfa 0x1540bb887f06be 0x38c01586d10d7a) (w 0x8da02ac1c70076 0xcc02a84a109ee 0x8bc0e3803b06a6 0xee0b680ae8067))))) (q (q (q (q (w 0x1560e18b31069d 0x143a019c0331009 0xcc432405580aa 0xac12b860a8067) (w 0x10e41788a4c82ef 0x6fe442844d070a 0x16e45ad84f51555 0xfe418e8587119a)) (q (w 0x11f45d741c188f2 0x8c63598b06845f 0xfd42368bb50675 0x18fc15d851b07c6) (w 0x1e0a11bc8fd0caa 0x11ba120c43f0882 0xc145da42c7860e 0x187c19b834105f2))) (q (q (w 0xd641aa846b0f06 0x198449288cd058e 0xe3462f86a10b0e 0xca163c2bb070e) (w 0x153401942dd8a8e 0x1b9402e87c485fb 0x1bfc02e883c860b 0xa5c1498bbc860f)) (q (w 0x8b4620875a8633 0x162c23a422d8ece 0x1c540608c128653 0xa9401780508183) (w 0x1b22017c3ed01ea 0x243c01940518d06 0x143454287b481eb 0xcbe2898962854b)))) (q (q (q (w 0x224a198c1a9161d 0xcd65a8830b0376 0xac43e848f10b5 0x1065538040866f) (w 0xcfe038806d0ce5 0x10f431e8a910c95 0x219c01585870bf2 0x20f43b380e300b2)) (q (w 0x106020833f0dfe 0x16419b836110cd 0x104553883d01c6 0x2aa41d788c2868b) (w 0x9c2ca82410f06 0xd641aa863d0682 0x16419b85870baa 0x38c3cd88751056))) (q (q (w 0x10442d82f90ece 0x22c41e8aa710fa 0x245c1a286ff067e 0x19ca020c8670056) (w 0x10403b807911f6 0x10ec216885a866f 0x9840f680a70a42 0x1b441fc86ab05e2)) (q (w 0x604071887d08f2 0x1dc03c867304c6 0x2a9c19b80330082 0x24b42b340418056) (w 0x264219bc9190e9e 0xcfe0ea81d9094a 0xd160cc8a3f0205 0x1faa1b8c4e51005)))))) (q (q (q (q (q (w 0x19c405438389ca 0x2f3c3b343978ea6 0xe7e1cf8032878f 0xca105c5130415) (w 0x14f401943d78a9e 0x81e103803287b7 0xa121fcc5290065 0x144c10442858056)) (q (w 0xeae28983aa8413 0x11c2200c02b08e9 0x14ec019440b8056 0x109e01585628837) (w 0x157a223c02b0ac9 0xac2b0444b8056 0xe761ce803288d7 0xca1d4c5130751))) (q (q (w 0x149c019446d8a5a 0x11d601584fc88e3 0x13ea23ec02b09f1 0xac23944898056) (w 0x11be015846e88e7 0x13fa245c5130aa5 0xac455448d8056 0x12965068032891f)) (q (w 0x26fa253c51313d5 0xac46144af8056 0x12d6015860a8967 0x22f225bc02b0d45) (w 0xac46044bb8056 0x139e01585dc897b 0x23f2277c02b0da1 0xac2c344f98056)))) (q (q (q (w 0x13f60158aa889f7 0xca27fca5f0065 0x144c567450394b2 0x148e52480328a3f) (w 0x31f2293c02b0da9 0x2fbc01945298056 0x14ee58e80328a5b 0x108229ec02b1189)) (q (w 0xac46744218056 0x15362898a208a8f 0x16c22a7c02b0c69 0x144c4b245538056) (w 0x157647a80328ab7 0x2f02254c5130951 0x29e4019455f8056 0x14d601585348ac3))) (q (q (w 0x2d6a106c02b0419 0xac66945638056 0x159e01589528acb 0x3272233c02b08cd) (w 0xac101456f8056 0x161e01588988407 0x234a2c5c02b1975 0x144c2c445918056)) (q (w 0x41601581048b13 0x1daa2cbc5131309 0xac49945b18056 0x5be015816e8b7f) (w 0xca2e4c02b1755 0xac2c645cd8d5a 0x175653e80328b1b 0x115a100c2010065))))) (q (q (q (q (w 0xac27644578056 0x17662898acc89db 0xda016c02b0059 0x144c59d40378056) (w 0x1036015840c8bbb 0xf2228dc02b0a35 0xac28043c98056 0x178e01587b08a03)) (q (w 0x141a26dc02b09b5 0x144c0fe45078056 0x179e28986e083fb 0x2db2172c02b05c9) (w 0x28cc01945fb8a26 0xd2e015834a8bfb 0xdf2300c7a70065 0xac2f0437d8056))) (q (q (w 0xe4601583908bc3 0x13a305c7990065 0xd4019404f8056 0xb3601582cc806b) (w 0x17e21c9c02b0725 0xac11945f98056 0x144c015821a8467 0xba628982e88437)) (q (w 0x2712179c02b05e5 0xac0cb461f8056 0xac28981e2832f 0x6f601581bc83c7) (w 0x702310c02b13ed 0xac11741c18056 0x8de0158236845f 0x302015c02b058d)))) (q (q (q (w 0xd1401940c18a26 0xb1e65f86e88067 0x154a1a2c39f0629 0xb2289c7f506c2) (w 0x11e4640462d94d2 0x151c3f4463389f6 0x1d6c46384748c6b 0x128c2dc46378ec6)) (q (w 0x1fa468a87bc8c83 0x191668a87be8c87 0x2002324c6b10a5d 0x163c3ef46458c8a) (w 0x12d232cc7eb0fca 0xa9c211466d83e2 0x1a8e2c787d28847 0x1ab61e8865109dd))) (q (q (w 0x12cc16885950481 0x1efc09588b90d6f 0xfbc3e0876d0f9a 0x1b3625d86690f96) (w 0x31406586b71881 0x1b3429c46b78d5a 0x13e406580c50caa 0x1d2c1f781030d5a)) (q (w 0x4ac3df46cd8f92 0x2acc25946cf8f96 0x1f2c39483ef0d9e 0x1efa367c74b04ea) (w 0x348425946d19636 0x17dc3fd46d59a2e 0x1b5c1fb84b28daf 0x77c68b87430786)))))))) (q (q (q (q (q (q (q (w 0x2a14226843d038e 0x256c275821d0206 0x129236bc2fd02aa 0x1b8a36cc6d70526) (w 0x2bf42988a19181e 0x20b440b86d90206 0x87421e844d0dae 0x13ac28184eb0af6)) (q (w 0x154c1a98b788daf 0x43402f85668db3 0x17e10e81c703ae 0xefc1ea86f5054a) (w 0x256c22281450db2 0x55421e844d0e5e 0xe4236cc3c309d6 0x144438a87fb0476))) (q (q (w 0xfbc4488ad50816 0x256c25684490db2 0x13ac21e844d0e5e 0xf0c25d866902aa) (w 0xdfe1bf8af48477 0x12b41bf8d170475 0x13ac0aa872f12b6 0x156c275857b089a)) (q (w 0x77c0fa423b8dae 0x26940d344498d1e 0x16ac0ef83131016 0x4bc23c84fb002e) (w 0x204c1d288170fe6 0x5e27585030016 0x175a0d3c4ad06fd 0x13ac0aa81a7156a)))) (q (q (q (w 0x303c00b868f034f 0x5e11d84490786 0x11e427781f10cf9 0xf0c27583a50fba) (w 0x12b64f685ac8893 0x82417c851188f2 0x5440983a50892 0x15dc29883bf156a)) (q (w 0xf0c0aa8153043a 0x175c11d84eb0a06 0x1743ad43bf828a 0x21840d3871f0dea) (w 0x154c31e884f102e 0x140c253835d09f6 0x514199843d09d6 0x5c11d83bf06a6))) (q (q (w 0x205a0d3c5d70786 0x194406043bf8966 0x2b5408184ef0966 0x69c1f783bf0822) (w 0xf0c2eb843d08a2 0x13ac0aa821d0a06 0x156c060c0170476 0x1fec2f180f4834f)) (q (w 0x15ec21e84bb0cd2 0xf0c00b84eb034e 0xe440fa43bf843a 0xf0c00b83bf047a) (w 0x2fdc08141f58182 0xdfc41e82fd0942 0xdfe10e81df0626 0x1bfc0e489ff04cd))))) (q (q (q (q (w 0x13bc2d986bd06fe 0x201c43e8cb709ce 0x7d443a879b105a 0x55410e8ba5021a) (w 0x13ac0d3860b0182 0x144c37441f58786 0xdfe1e185f70ff6 0xf0c27786bd18ed)) (q (w 0xdfc4f085090942 0x233427d437f88ee 0x1284224c49b077f 0x172441e89e10a12) (w 0xdfc43386ff188a 0xbc408689fb08ee 0x71c0ef81d71a22 0x12e418083a51532))) (q (q (w 0x54c10e83c303ea 0x30400b8155029a 0x69c2bd843d0c16 0x1b543fd40c189d6) (w 0x1d320d3c3c3005a 0x14ba0fac45f16ba 0x16a4358868708ba 0xe44152437f8292)) (q (w 0x1f743f3877106fe 0x1af400b84eb09e2 0x11761e184ef0d56 0x1a222e4c15f18f1) (w 0x172233ec14d0312 0x19f4086815f1202 0x1af410e84f10722 0x2402086c3c309de)))) (q (q (q (w 0x4f4086837f043e 0x11742bb85310a3a 0x1af400b84eb09e2 0x4361e184ef0d56) (w 0x2ce41d2833307f5 0x13ac0aa84b902f6 0x15b45f687a082f7 0x13ac0aa8145106e)) (q (w 0x17c37c41559042 0x208427582a5143a 0x15ec2bb853f02aa 0x1554275810d08f2) (w 0x1cb411d84a702f6 0x1a4a02fc55b0182 0x15dc2ad853102f6 0x7c427786ab09d6))) (q (q (w 0xf0c06084a700be 0x19a4239405f8476 0xbf436a8102821b 0x10f41e1821d12c2) (w 0x114c195850d03be 0x15ec11d8577079a 0x17c27585030182 0xbf40d3810282ab)) (q (w 0x14340e381df02aa 0x10f41e684530656 0x17c2bd85770a06 0x13ac11d80170182) (w 0xd942374017843a 0x4433d881680bf 0x13f45d440c18016 0x25220aacb6f08ae)))))) (q (q (q (q (q (w 0x47c1d3417b802a 0x77c04441a78d16 0x69e0d38c0e83bf 0x1a3c345804b170d) (w 0x18ac15e85a6843f 0x18fc32a80fd070e 0xbe4350815506aa 0x2ea41f48b6f1a9a)) (q (w 0xfbc3c884130e4e 0x1dd4167868b01c6 0x55609587f10ffa 0x139c264815f0451) (w 0x1b4411c823b8172 0x5545f180f901e2 0x2e5c0598beb122e 0x87c0ee81e10162))) (q (q (w 0x1144071843d0256 0x69c060844d17aa 0x1a3c345804b03be 0x30fa07cc11f181e) (w 0x77c5c381e11776 0x3e408f868b0096 0x304159868f07aa 0x303c2278451034e)) (q (w 0x2dbc015845681f3 0x2c435087270c7e 0x1d443ae80e303ba 0x1a3c3ac875b0e8a) (w 0x104c1f4879107de 0x113421e89970d16 0x113c3a984510566 0x8ea015c0f9181e)))) (q (q (q (w 0x2f8c10a86d11232 0x2240ee8bcb0162 0x12c0ef829f0056 0x47c347868b07aa) (w 0x3e43a982b301c6 0x250c607844f08a2 0x3e61fb83ba8057 0x25a20aacbe70bf9)) (q (w 0xe2433141a78762 0x1f043e689691596 0xc7c3e583ef06b2 0x1f3c3e184110206) (w 0x8ee101874a843f 0x1044081899f0f92 0x1f0c3e78ad50e0e 0x13bc328821f0f8a))) (q (q (w 0xfbc3e584b30a7a 0x8ec3e5421f8da2 0x2b5438384110206 0x153a11dc7c30f9e) (w 0x8c21c4c3890772 0xe243318629071a 0x1f341b4821f13ea 0x14f4259831f0f82)) (q (w 0x1aac3e583ef0da2 0x1044081855509de 0x93210fc7cf0f86 0x27d41c4866305b2) (w 0x1f4c55d823b0463 0x1f342088103043e 0xc7c3e787c30f82 0xfbc368853d0966))))) (q (q (q (q (w 0x87e27786bd0f96 0xc7c3e087cd0461 0xfbc368853d0966 0x8c627786bd0f96) (w 0x164425e82d9157d 0x93635b85388477 0x40c458823f0475 0x19443eb874b049a)) (q (w 0x13bc29e821f0882 0xfbc3e480e30966 0x1b443e0876d0f9a 0x8ee3e587cf0f86) (w 0x12bc2c882d90cc5 0x22b43e087cd047e 0x12cc29e831f09de 0x1f5c36883ef0f96))) (q (q (w 0x10943e787c31162 0x8c211fc21f0476 0x1b941b087c5133e 0x40c20f86cf0262) (w 0x1ca43e787c3047e 0x1b4429e823b084a 0x38c10f87cb07de 0x108c2a4841c843f)) (q (w 0x8c610f82ad054e 0xd4c10f87950d99 0xfbc13a86d10a7a 0x1054151423b8f96) (w 0xdb43e287d30476 0x1b441f7853d06c2 0x87c15387cb0f9e 0x8c409886e504ea)))) (q (q (q (w 0x82210fc6cf0e52 0x9840848211013e 0x1f1435187ca813f 0x9fc54d42318da2) (w 0x8fe09180ae8477 0x93611e83f7098d 0x11d213ac2950aa5 0x24e21c4c36d039e)) (q (w 0x1a3c03783918cf6 0xb2e16584f8874b 0x201a1d8c12b1005 0x345a1e6c7fb0c42) (w 0x246416644118c8e 0x27fa20ac7630e9e 0x1bd43f28863039a 0x154c2d987cb10c2))) (q (q (w 0x60c2c641cd89ce 0x322c0d58896883b 0x29ac4a1814a883f 0xace4a182b28297) (w 0x4a211c9431161 0x250c00740139286 0x264a18008801f 0x2a52227c9431791)) (q (w 0x250c58c44519286 0x115e4a18aba88a7 0x2b5222ec9431121 0x250c5a144739286) (w 0x14fe4a18a2289d7 0x305a2adc94313c1 0x250c612456d9286 0x191e4a1879c8b93))))))) (q (q (q (q (q (q (w 0xa8a33dc9431141 0x250c16242a39286 0x164e4a18592858b 0x35a100c9430401) (w 0x250c2ba40d79286 0xf564a183d48aeb 0x562343c9431ad5 0x250c6b241599286)) (q (w 0xb864a182e08d13 0x239a349c9431a21 0x250c1bb46a39286 0x160e4a1858286ef) (w 0x19ba1fdc94307f5 0x250c0b3466f9286 0x1b364a18cb682cf 0x193a367c9430f41))) (q (q (w 0x250c564464f9286 0xe8e4a183a28dab 0x1fa157c943055d 0x250c180407f9286) (w 0x1b5e4a18d1e8603 0xa720bdc94302f5 0x146c16583af0132 0x2660a080630576)) (q (w 0xc7c0758a0101d9 0xebe21e8560853b 0xb22b0c0e71219 0x33464d46d98446) (w 0x3fc40846e1901a 0x1bc60e383008dc7 0x286a37ec23d050a 0x1c0e2c0828d051e)))) (q (q (q (w 0x167c36a86e30fb5 0xa2431c80590dc7 0x1b8a383c28d050e 0x2052371c751050e) (w 0x1b8c03a86eb0252 0x132422f815b0e0e 0x1d440668c9b0cae 0x1ecc3754657901a)) (q (w 0x126402e83530942 0x18f446683410676 0xa240668c9b0ca6 0x1b8e406828f0516) (w 0xcec24c83531605 0xa24329863d119a 0x1d42383c28f0516 0xbf432b88090dc6))) (q (q (w 0x1f6a371c7030caf 0x195c25386e30832 0xefe1df849e8833 0x195e0af8289051e) (w 0x1fc220cc4190f4a 0xfec20c882b047a 0x13442864287850e 0xa1c1b984e10606)) (q (w 0x152464d42879012 0x13bc35e849f0446 0xa3c144823d1056 0xa1c38387f10447) (w 0x57c1df42878832 0xa3c14482870f4a 0x1f6c55387a4850f 0xa1e143826904ee))))) (q (q (q (q (w 0x126419d8247097d 0x13ec35e863d0b56 0xa3c145828909de 0x91e143881f0786) (w 0x1944111812f0509 0x142c0e384e70c3a 0x142440a837b0dd6 0x13bc35e84990942)) (q (w 0x16ac25f84d70512 0x207c14780e309f6 0x91c404828b050e 0x1394415412f8fe2) (w 0x88e147828905ba 0x91e3d282770cad 0x88a13bca270c21 0x1d443708653119a))) (q (q (w 0x4be097882305fa 0x207a111c2690e05 0xa3c14588dd095a 0x1482123c2470786) (w 0xa3c12381ed0b02 0x1f6a123c3c3051a 0x4be09782470446 0x88e09783d70f81)) (q (w 0x330a123c44508a5 0x23cc08e42699482 0xa1e30e88ed050a 0xa2e09785510f81) (w 0x1af41ee85571119 0x13e42a784ef0caa 0xa2c406854b1056 0xa3c14487a518be)))) (q (q (q (w 0x88c09787c1051a 0x13bc35e811a8447 0x1de440c828f0512 0x88c0d4812f0002) (w 0x5b439d400181c6 0xfc0f485ac8237 0xf54286403f8972 0x73c093802c825f)) (q (w 0x148415a89a082db 0x85c3f542238932 0x167c0b981708513 0xacc1cc853e82e3) (w 0xa2e50b820882e7 0x2cd2146cc6b0af5 0x5340c5428f86f6 0x62e45a83de829b))) (q (q (w 0x1f0a060c0150181 0x9d2181c7530cfe 0x16b213ac0010502 0xdce07184791522) (w 0xefe41c826b0599 0x4e436c87cd04dd 0x139c2338067036e 0xf0e00084fb1282)) (q (w 0xefc16681cb1232 0x403285948833 0x11160008c4280cb 0x60412a825d0fd5) (w 0x24c2d080650372 0x248c114822503da 0x21b43c987d31916 0x13bc49783bf0832)))))) (q (q (q (q (q (w 0x1052032c4fb1282 0x24bc11485a11886 0x1e4c4368c8b09de 0x97600089230fa6) (w 0xefe0008cad0239 0x2ab2017c385005d 0x4fc67b435d86ba 0x38c224413f8272)) (q (w 0xca61fb83288833 0x112607186210ecd 0x14f2229c0e309cd 0x310c12044ad81c6) (w 0x429e84b306b2 0xb4c11744d181c6 0x407184690482 0x17e4215864a88d3))) (q (q (w 0x138607184f90c7e 0x38c28383390a79 0x9840538d7a8673 0x4a6094886289cf) (w 0x324a218c43109d5 0x21e41c285251382 0x38c6bf80150daa 0xa2412a820c8a13)) (q (w 0x35fc00a86d510f2 0x38c02c850905e2 0x14360c0820c8a17 0x1f4c0f885110fd5) (w 0x29c17885090a16 0x5402c86d510f2 0x10c421c80e31afe 0x1432285c01500b2)))) (q (q (q (w 0x1fac21c826505e2 0x21e421880a703e2 0x14246bf80150daa 0x96c1b9426581c6) (w 0x142413287d30512 0x5436a843110f2 0x27040df425b9afe 0x13ec292873f0b56)) (q (w 0x2a32132c0e308f2 0xa2413288790d52 0x4a40a042659afe 0x96c03a86fb0a16) (w 0x1d8c13287d3019a 0x4a607183a11092 0x90e36a82431485 0x218a12dc4a71205))) (q (q (w 0x996003854b020a 0x9943e981f11925 0xe1443c85251382 0x38c6bf89e70fd6) (w 0x3409489e704b6 0x21e2094cd7b1afe 0x232c2a9425b88f2 0x169c27483550576)) (q (w 0x18fc0a080630672 0x99600080e309f2 0x6da144c2f91549 0x38c0da41b781c6) (w 0x6e607181b8836b 0x472142c0e30509 0x38c113411d81c6 0x8a60718228844f))))) (q (q (q (q (w 0x8921b9c0e31221 0x38c115422581c6 0x50607181408457 0x12ca1d0c0011479) (w 0x38c25a443181c6 0x12d607184ba8967 0x13ba25dc0e30979 0x38c27c44bd81c6)) (q (w 0x13e607184fa89df 0x287a27dc0e309f9 0x400144fd81c6 0x142600085a48007) (w 0x1192285c0010b4d 0x2af2232c0e30002 0x4331450d8002 0x149600086228a23))) (q (q (w 0x1e0a29ec0010c51 0x4315454f8002 0x167e00085da8b03 0x16622cac0010b29) (w 0x455845998002 0xbfe00082fe8b4b 0x2c2293c0e30a4d 0x454540b181c6)) (q (w 0x176e0008a708b4f 0x1082311c0011719 0x45a944218002 0x151e07185468c53) (w 0x23522a9c0e30aa5 0x38c637462b81c6 0x194e00089bc8c97 0x157a231c00108c5)))) (q (q (q (w 0x38c61e455f81c6 0x576000815c8caf 0x832331c00113c5 0x38c2b1420d81c6) (w 0x40600081008ac7 0x32920fcc00103f1 0x38c10146a98002 0x4071858a8407)) (q (w 0xeee07183ba8b17 0x163a2c8c0e30b21 0x38c263458f81c6 0x1b2e07186ca898f) (w 0x9ba05bc0e3016d 0x38c016426f8002 0x236000808c805b 0x103226ec0e309b9))) (q (q (w 0x460c440d81c6 0x146e071851a8db3 0x10d600080e30869 0x13a21b7c00106dd) (w 0x428244e98002 0x16b607185ac8a0b 0x14021e4c0e30791 0x38c26d450181c6)) (q (w 0x141e071850689b7 0xb92035c00100d5 0x38c49442e581c6 0xa5600082948dc3) (w 0x17820f7c0e303dd 0x402745e181c6 0x38c0f5404f81c6 0xb3607182cc83d7))))))))) (q (q (q (q (q (q (q (q (w 0xe4e07180010725 0x86a2fcc0e30bf1 0x38c179421b81c6 0x414d42f38002) (w 0xbee00082fa8537 0x17420fbc00103ed 0x38c0f145d181c6 0x8de071823683c7)) (q (w 0x6f607180010379 0x9020e0c0e30381 0x38c0bb42418002 0x8be071822e82ef) (w 0x1882192c0e30649 0x38c1e6462181c6 0x10560718414879b 0x932316c0e30c59))) (q (q (w 0x38c07c424d81c6 0x144e071851281f3 0x19b2165c0e30595 0x38c0e6466d81c6) (w 0x19660718658839b 0x270a319c0e30c65 0x38c31a46e381c6 0x8c607182308c6b)) (q (w 0x1ade00080e30d6d 0x26600080e30131 0x1bf2000c0010539 0x38c143429d81c6) (w 0x5b6071816c850f 0x1ab213ac0e304e9 0x38c1e146ad81c6 0x19607180648787)))) (q (q (q (w 0xefa12ec0e304b9 0x173405840e381c6 0x173630680b0877f 0x199a306c0fd0b29) (w 0x120c14d46eb80ee 0x16cc12c81b48537 0xf4c2fd46fb88a6 0x1bf61eb830d001a)) (q (w 0x1d3c36e81c91215 0x1bf46b347038162 0x1bf45b284ea8dfb 0x13aa37ec30d0022) (w 0x1de186801100ee 0x137602c806f09b9 0x1f4c3e583fd0dc9 0x4418684ea8e0f))) (q (q (w 0x13ac037841089d7 0xfe42c14411823e 0xd4c13181cc87f3 0x14c037867b0692) (w 0x4425385830732 0xc342528439087a 0x1dc05884eb0822 0x7361cc82c50dfa)) (q (w 0x1374616841f18d9 0x73421d406f80de 0x2dcc28741cd861a 0x71c037855b0cf6) (w 0x1422985b3006e 0x16403b80b10022 0xf0437e81cd09d6 0xde186843b0872))))) (q (q (q (q (w 0xfe401b8b6509d5 0x73400685fb0876 0x172c0864037861a 0x1be121867f06a6) (w 0x232c1fa83f10a21 0x13e431e85531172 0x153a03bc4b50cd2 0x89c25781f30b2a)) (q (w 0x7363118c14821b 0x13e2121c5a90b01 0x2c2186c5b9119a 0x232c2744399954e) (w 0x31c1ec85a50783 0xb4418f88b487f3 0x109c28b82268823 0x1c4591441f847a))) (q (q (w 0x1cc415d8340884f 0xaec56e86a88683 0x11143b1443b833a 0x12963c9886d0b42) (w 0x232110c2211005 0x100416d801b0882 0x249407680eb0816 0x1e8c11386090b8a)) (q (w 0x2046c0bd024a 0x22ec20584010036 0x17142e9892501da 0x16ea000c0bd024a) (w 0x23c1de80ab0b2a 0x49407680eb003a 0xb6408681f88037 0x102c20080210882)))) (q (q (q (w 0x171c2e586711176 0x111c114801b0b86 0x436086090b36 0x101c09280bd011a) (w 0x6e2ca82408003 0x1d8a00ec1dd1005 0x24bc11d408d8762 0xd7c0cb408f897a)) (q (w 0x2f60e086328157 0x2c42c683970161 0x163402c835081d7 0xa440c0876f01d6) (w 0x3ae0a182930162 0x24e4057854b1059 0x2482075c14301d6 0x49c3f940ed85fa))) (q (q (w 0xc0c076410d8dda 0xf5c08684ef0ba6 0x18bc399805900ea 0x43607581431016) (w 0x16b2092c42d14e5 0xc6434e84791a16 0x3fc25e87dd0d56 0x43431781810f0e)) (q (w 0x50c4d8814301d6 0x20840c98ce0821b 0x60427c85ab092e 0x1e1c08680eb0286) (w 0xb5c48e82ca824f 0x140415d851b0642 0xbf434e89210792 0x45c07f87dd0632)))))) (q (q (q (q (q (w 0x50c30981370302 0x1e1c086806301d6 0x49e0a18753024e 0x49a09bc4d70c65) (w 0x50a093c1431362 0x281427741c19362 0x125c076823b8576 0x60418c869d05f2)) (q (w 0x13e42d58787024e 0x4340a180eb0382 0x3ae0e087870ee6 0x177a076c2f70fa5) (w 0x10f405b410d8b4e 0xcf418d8552816f 0x49e277863f06aa 0xcf401182d30035))) (q (q (w 0x6e07e842b0676 0x17da06ac59901a9 0xffc2a741c183a2 0x114a169c44509a2) (w 0x10c10a42d984de 0x5742ef42db81ba 0x15442b386d085ef 0x16403881c70162)) (q (w 0x1a3c02180810112 0x1a2a044c68b023e 0x51a181c68f0086 0x5e456f80b103d6) (w 0xd4c2a88549049e 0x2d41ea80f705b6 0xc0c08f80dd01e2 0x2c3478c0f0d16)))) (q (q (q (w 0x117439240dd8112 0x22606e80890016 0xeaa06ec877181d 0x3c6156832b11d2) (w 0xa320a3c6d71821 0x93e607829105be 0x93c19684df0701 0xd4c15a822f180a)) (q (w 0xb7c06e8bd516de 0xcb422e857a845f 0x2c8a127c68b0846 0x56c0af80b100da) (w 0x13242a489171226 0x1b4417e81f108a6 0x19b2036c68f0aa2 0xeac11e83ed0172))) (q (q (w 0xbf42a4859d122e 0x1b42a886d101ba 0x30412780890722 0xaca036cc83045e) (w 0x12c17e839b01e2 0x1b406c8c1107da 0x37408f822f049e 0x3043478c0f0d16)) (q (w 0x1d3c06e8d0c80db 0x15fa036c06d01e3 0x5d426b853118d6 0x12d434f86b908fa) (w 0x245c08289190946 0x2340958c0f0182 0x3c448380890a92 0x320c5ea837b06f2))))) (q (q (q (q (w 0x1b41a980dd0d1e 0x3c603a80b080db 0x1d431d8bf51839 0xe6c10780a882eb) (w 0x229c05982b301e6 0x31444e986930722 0x70c0e281d909e6 0x1d46078089023e)) (q (w 0x260c0ad806d0d1e 0xd3c15a81750442 0x12f435e8075069a 0x2a648b806d0d1e) (w 0xbf20bac0af120d 0x1544368815f16ba 0x36405680f30472 0x22408f83a501e7))) (q (q (w 0x2c422984c9181e 0x2c408f80f28387 0x27fc0ba86d081e7 0x23ac0428c05038e) (w 0x2c40e180f30722 0x114c2d984c90152 0x1b43478089023e 0x3745ea8c83181e)) (q (w 0x5ec1c840a9922e 0x2a4153804b1ade 0x1a3c044811f181e 0x2a603687bb00da) (w 0x3745ea81751905 0x2dea079c9170112 0x163424f818108ee 0x22945578059056a)))) (q (q (q (w 0x5d60af84bd0d7a 0x30144ff8d030dc5 0x3cc368815f02ea 0x47c05884530b66) (w 0x104c20782b31906 0x2a4036868f0182 0x1d4170810a81e7 0x1b4347811f01e6)) (q (w 0x1b634580a9181e 0x1474054c5330485 0xadc2a886d103e2 0x223c23c84d909ca) (w 0x121425e86bd0946 0xc240a3839081e7 0x22408f84cd01ca 0x396060868f181e))) (q (q (w 0x11e417c80f3097d 0x10242cf865a81e7 0xd6c1dd846b076e 0x21743fd828306ae) (w 0x135c52e8a6108fa 0x128c0798c0501ca 0x2f5425380e907a6 0x12d435c869f122e)) (q (w 0x2dbc11a89c108aa 0x374036868b1906 0x11e418840e58442 0xac3be8b39180a) (w 0x8d422a8bd5094e 0x31ac39240f396de 0x30407980e50826 0x1a2c03680dd181e))))))) (q (q (q (q (q (q (w 0x2c2036c54905fa 0x77405840e5867e 0xe9c5c9839081e7 0x1a2c0368089023e) (w 0x98c0364147981e 0x37e06f8aea82eb 0x1b440bdc15f0ac5 0x1a2c08f82e701be)) (q (w 0xcac39240df8d1e 0x1a2405a80df0566 0x2c404081c702f2 0x6040c880531346) (w 0x2eec007804902ea 0x303c345806d023e 0x3e0a380c10d1e 0x12449b81790d0d))) (q (q (w 0x2b45dd81070026 0x47c007839101b2 0x1a3c607868b0112 0x158a007c1470182) (w 0x72c16c40138c52 0x14e201850c8093 0x176a036c4ed05a5 0x357c115408180c6)) (q (w 0x114c0a084c900b2 0x12b452885908113 0x26c2498b5c816b 0x189c29e844104ce) (w 0x1e3c512846b0bbe 0x270425a86b910d2 0x100c22984c9046a 0x21e204dc3f707fe)))) (q (q (q (w 0x11ac25084f70a1e 0x126a060c353038e 0x114c26489130a2a 0x155c40084bd0d7a) (w 0xd9c0af81d081b3 0x155c13a80d9037a 0x178404d85530182 0x21a43c783ff1002)) (q (w 0x12d435c8615043a 0x8c2a3409b8aaa 0x7c411540c18042 0x3141ec85a481b3) (w 0x41e0c480b081bf 0x2620a3c8dd0161 0xf4442d41758f0a 0x2de05b843082f3))) (q (q (w 0x13f20c4c3390281 0x80405841bd86a6 0x194420f83de8387 0x3820e8c8ad125e) (w 0x62a070c45b0d6e 0x19541688023063e 0x13bc28381410862 0x1e1442881e3109e)) (q (w 0x1dfc208418b8d5a 0x62421884ad106a 0x19541ef81410046 0x195441983e109de) (w 0x1d620c4c4ef0a36 0x78e3ab87550a4e 0x8060c486810a0d 0x232c1ac88b712d1))))) (q (q (q (q (w 0x12b406586510c7a 0x146c25e84f90862 0x92c678420f8576 0x19440e88178845f) (w 0x36606680d882f3 0xd7c15d88cb05fd 0x92e6ae81d196be 0x195431f813f0b1e)) (q (w 0x93e25e86bd09de 0x93c125886d041d 0x13bc32a863f027e 0x2b82125c4bd0d7a) (w 0x992127c6e5060a 0x93c06685d10dee 0x3ec31f86bd027e 0x1f2a127c4ef097a))) (q (q (w 0x217441987e5086a 0x71c05a428d8f12 0xa4c07584d48523 0x131c3b14015802a) (w 0x3ae3a787671232 0x1654035824107f9 0x6641fb88a28527 0x1db410787c4854f)) (q (w 0xade06687cd019a 0x22da0ebc1d70cf9 0xaec03182cb1196 0x20f43cd887516be) (w 0x18fc25a86691aba 0x5041fa83f709de 0x37c1e08b5e85a3 0x1e6c43a835f07b2)))) (q (q (q (w 0x19a46ae82d1107a 0xfdc277863f096a 0x1e4c070885681bf 0xadc10042d19006) (w 0x1654241854e8403 0x2dfc23c80630932 0xd7c0e888cb15ba 0xade09f8b5f0576)) (q (w 0x12b2169c323116d 0x165434142d986d2 0xa04089874e85b7 0xa0626684d708ea) (w 0x4461c681110595 0xb7e09d81390371 0x162a118c95d0461 0x162c3eb42e187ee))) (q (q (w 0x7540a642e78f9a 0x7564638552829b 0x140217fc3db1589 0xfdc183430386be) (w 0x2d7c2f1883c860b 0x1e6c04c883c860f 0x6e440e81b68613 0xc662b288748623)) (q (w 0x153a18dc4350f91 0x5e2195c7cd0c1a 0xa7406686170fc2 0x6643ec87ef0f7a) (w 0xcb60958cce82f3 0xce60e7836d06e5 0x1fbc2a284c70fc9 0x120c24284888677)))))) (q (q (q (q (q (w 0xcfe03c86ea867b 0x25841638af30bf1 0x17a21abc02d04d6 0x6432943598a12) (w 0xd9e21a87d686b7 0xdce02480610db1 0x2a321bcc97d1519 0xd7c32b4381967e)) (q (w 0x1f7c3f787e50fd6 0x178c18388808723 0xe5e2f5851e860f 0x29721cdc94f0091) (w 0x112a1d2c483090a 0x2b0428843a79696 0x113454885ac8757 0x21743c4839a8763))) (q (q (w 0xede064811c8737 0x1e4a1dec0c30ca5 0x16b21e0c1390366 0x2040a043d18a56) (w 0x324061850a8103 0xffc1d543d98102 0xf6e03380488757 0x1a521efc09700d5)) (q (w 0xa2407e80190b2a 0x1ef44f984ed015e 0x1f7c3f787e50fd2 0x12d433487e30ee2) (w 0x1e1410788308813 0x1aac17482a701fe 0x15446678199097a 0x8d422a84091642)))) (q (q (q (w 0xa9e27884a706ba 0xe8c0ee86db0e61 0x13bc31f834100b2 0x66426f84cd05e2) (w 0x334425385970aa2 0xd0466887288683 0xfdc1074341854e 0x1af409f87430e72)) (q (w 0x1cc42a88199097a 0x21d42d043a38e6e 0x15441cb44098b2a 0xd041d1844d086e) (w 0x2b8a1cbc2a716c6 0x1ca42268437070a 0x12f4355839713ea 0xd5a153c2a70682))) (q (q (w 0x87418081c703ba 0xd062538597054e 0x1742fc81270a21 0x1a340e084590a66) (w 0x3fc3c2885110b6 0x12f435584b50cd2 0x19c20e41c183e2 0x333c07f81c110aa)) (q (w 0xef20e0cccd1a6a 0x3254489817702c6 0x8743a187230e72 0xd5e0f884bd125e) (w 0xe5e25e86ab15b5 0x7c41cb844d06ad 0xa9c1a081c1199a 0x2bcc2df41c189e2))))) (q (q (q (q (w 0x15440cc87e1071a 0x247c18587e305e2 0x10ba153c7e5094e 0x2bcc4b780b3005e) (w 0x6ec384815918a2 0xc0400081db03ba 0xa7430a865d0e56 0xa9c3de854502f2)) (q (w 0x1f9c3b887ef0fca 0x55c5e189fb0fc6 0x237c22b82f10b2e 0x247c1858a6b09be) (w 0x313a000c1c1094e 0x213c05780790c0a 0x237c2cb80ff10b6 0x129c48f830b09be))) (q (q (w 0x247c1858b1e805f 0x1b62017c02f094e 0x18544a2891302c6 0x1e14428885b053a) (w 0x401781f101fe 0x704253891f0616 0xbe50a81728003 0xd4c16486210331)) (q (w 0xa8c18b834d06a2 0x1bea059c0050c0a 0x16403980ff12e6 0x2bc09180b10166) (w 0x333400081c119d2 0x2ce6668c551642 0x1a3423c85570445 0x6641f7809b01fe)))) (q (q (q (w 0x71c05c80cd016a 0x17dc0bb86bd0d56 0x33a411e81f1097a 0x333c66680b30002) (w 0x135c1ba857a8167 0xbc41024157897e 0x11e411a845502ae 0x29ec1ee415790fa)) (q (w 0x6644be82b507ee 0xa3c039880f069e 0x2c402786f906f6 0x21a43c780af0246) (w 0x13bc32a89b10fa2 0xfb41c28a4c82e7 0x2e42a8821f13ea 0xb141a78059023a))) (q (q (w 0x13bc2e982b10ab6 0x1b620bcc4bd0d56 0xfdc18c84db0196 0x26c417781790332) (w 0x5ce0b984b50d72 0xbc0cc86790bc5 0x26c45b1817305e2 0x12fa0b9c4b50cd2)) (q (w 0x135c01782f11656 0xa9404d80c30332 0x2dc0bb8a6f004a 0x17dc11e8913038e) (w 0x24bc22a817303e2 0x26c45b184bd046a 0x466680b302ae 0x6fc39b402f8382)))))))) (q (q (q (q (q (q (w 0x8d4355845502af 0xbc4c58861097a 0x60008ccd0166 0xda429980ff0a21) (w 0x178c18f82d108fe 0x664174862107ee 0x12d435c86690aa2 0x1682017c4bd0d56)) (q (w 0x2ce07f866310a2 0x244c0bb8139004a 0xbc59081f1047a 0x333c25e892f1a4a) (w 0xd9a017cccd0002 0x20f40e881990aa2 0x22043f7879b10ea 0x195431f84b50cd2))) (q (q (w 0xc2c102417389de 0x109425c886702e6 0x1a7c1ff805282e7 0x1f9c25a83910b1e) (w 0x12e43f587df06be 0x14e000802f02e6 0x11f4373835318f5 0x135c25a869f0672)) (q (w 0x14c157830b099a 0x5cc25387eb0946 0x662029c001005e 0x12940bb41798496) (w 0x15440dfc7d31246 0x14a4334883902f2 0x8e403f870e8383 0x6241dd843d017e)))) (q (q (q (w 0x6640bc83f7060e 0xdca03fc0af0aa2 0x8cc1af88350efe 0x11641ff850c817f) (w 0xe941af858f16be 0x9d414a850c82f3 0x17dc26383ff0806 0x5e441a87c504d6)) (q (w 0x2c403f84a3111e 0x109425c81c1017e 0x19a4000802f02e6 0x12f435e85290d3e) (w 0x35743b4407f80a6 0x26bc29f82b50332 0xcfc33385ed13de 0x2fe18580370252))) (q (q (w 0x2a3403a844d11f1 0x128c23e83530d4a 0xc2c26684d7017e 0x1a7c32a807f055e) (w 0x129c029852909de 0x401781731362 0xb2c08b823a80a7 0x221421c838505e2)) (q (w 0x66415d8737089a 0x11f203fc8330aa2 0x15f42d484d70a0a 0x245422685310a66) (w 0x1e24419807f0e6e 0xbc0b984a310ba 0x1ae434f800110c6 0xe0402987e50a52))))) (q (q (q (q (w 0x2ca029c02f00a6 0x15442ec407f8192 0x4140028007017f 0x5ce017800100a6) (w 0xe4432c84590755 0x1fbc3f489f30fbe 0x70625a86690fce 0x2b0422183d90cc9)) (q (w 0x1f5c23c8b5f076a 0x21f4440883d0dc2 0x8ce25a86690f36 0x1f344fa8c2f0c81) (w 0x1af4251888f0fa2 0x11e4111424b897a 0x66405c83ef0136 0x9341138275898e))) (q (q (w 0x128c12581f1047a 0x1940e08233037e 0x1aac35e892f02e6 0x14c11a8455097a) (w 0x5ce01784250002 0x6c40dfc19b0b59 0x27cc0248bc50c82 0x1dc43f787e90fd6)) (q (w 0x1af425a869f0fce 0x66c26041c1897a 0x21f44ee84790b5a 0x11e41d8419b8f36) (w 0x21e439f8d1b044f 0x223c24286d88467 0x66c11984a3178a 0x6409180b10382)))) (q (q (q (w 0x1af425a869f020a 0x109411a8455097a 0x100c312419b8666 0xcec1c18641049a) (w 0x1fa43f589f30f7a 0x1af43f387710fde 0x113456b41c1897a 0x1f5c3a1847903e2)) (q (w 0x8ce25e86ab10fa 0x2c45ae80791abd 0x97449187d30cce 0xdc25e892f0252) (w 0x100c56082c28253 0x12b43108657075a 0x92e19983530d46 0x2c454381bf1789))) (q (q (w 0xad4014824b0e8e 0x1b944fa864109ca 0x115434f87d10f9a 0x12d419c8333046a) (w 0x12f435e84a3111e 0x93413a81768053 0x128c01481f1047a 0x66c0e082330252)) (q (w 0x1aac35e81730666 0x10940008053097a 0x1f92000c02f1362 0x44c5886102ae) (w 0x8d43558455005e 0xa82000c053097a 0x8fc05840298cc6 0x130461885ac805f)))))) (q (q (q (q (q (w 0x1a6c35a852f04aa 0x11e425e86ab0b52 0x1ad412b852e80a7 0x4a625e86ab0b52) (w 0x79c246415788f2 0x5ce251827d14c2 0x66e4f284d908f9 0x3fc28983350ff1)) (q (w 0x15ec00e843d0dd2 0x13c43f98301189e 0x1f64253859709be 0x964319401d8002) (w 0x400e87fa837f 0x343467d872c803b 0xffc29e86988383 0x10c44f282d71546))) (q (q (w 0x6fc40041e78aa6 0x6fc26b81c0837f 0x400e81bf8fb2 0x1b5403a82ae803b) (w 0x14920e0c7f31a1a 0x7043744233887e 0x8fe251847d06da 0x8fa125c2ab0999)) (q (w 0x5e43fa824b09ae 0x201c40184a70ff6 0x7425a869f0cd2 0x40df80010972) (w 0xd7c00d8b5e8003 0x8f403f81768037 0x2c8200ec0ff0f0a 0x3fc42d801d07ae)))) (q (q (q (w 0x1f8200ec001199a 0xf5c2a280b705fa 0x1fe3f287ef0002 0xad441e855b069d) (w 0x19fc04c82cb00b2 0x10941eb87d7019a 0x26627785d30f36 0x2c44ee81cb0025)) (q (w 0x73c191401390ea 0x2e0c33f84e900d6 0x4c0d481230fae 0xdc33980190bb6) (w 0x3ec53a883d0616 0x12d4178879b10ea 0x13bc32a863f0ba6 0x66404c888110ce))) (q (q (w 0x17f429d8385073a 0x8143a1844d110a 0x1db436c40139362 0x136c18c80cd0196) (w 0xf5c17e819907ee 0x1cda035c4b50d72 0x3340bb4099910a 0x6641eb89610f96)) (q (w 0x40358099073e 0x400e807f0026 0x1a8c4b882b28027 0x16a435a8534803b) (w 0x246c171863a80d7 0x1c4058407f89be 0x26620d8a0a80e3 0x3432091c0590da9))))) (q (q (q (q (w 0xf5c3df41778026 0x6641fb84db019a 0x40bb880705fa 0x600987fb0026) (w 0xbe411d4013865a 0xa6418f850c82ef 0x136418f847c837f 0x47c59f810a839f)) (q (w 0x4c095810b981e 0x13fc1ea40138002 0x6520bec4df02fa 0x3432102c7fb00fa) (w 0x2c140bf423f8026 0x9240b58aeb0796 0x20c5cb804503c2 0xd4c4bf804303be))) (q (q (w 0x4543688b7f032a 0x146c25b863f0172 0x1a3c345811f09de 0xfa440387fb07ee) (w 0x11600786bb0fea 0x175c300817d172d 0x1cb208ac44d0fe6 0x1160008013008a)) (q (w 0x1f6406c8495074d 0x201c3fd83f70e5a 0x8143df800f07d2 0x1b8a0b5c0130002) (w 0x2004058805902be 0xdec5218747069e 0x17c0e7880082fb 0xecc226842111b6)))) (q (q (q (w 0x5f440184a30c56 0xae45c1838502d6 0x195449785b3056a 0x12dc334869f0d72) (w 0x12d427784bd08a6 0xfdc347872d0fb2 0x3c1f488070ff6 0x11410287bf047e)) (q (w 0x9ba000c0130002 0x10d2009c5b305be 0x2c8407f878510a2 0x17e03183b6808b) (w 0x16540c282bf021d 0x13b414486950bca 0x19a431f85ad08aa 0x13bc17c823501fa))) (q (w 0x1f7c4f987e9096a 0x152c000410f8ee2 0x5f6253835c82d7 0x1f7c3f5801b0cb1) (w 0x19a43f387710fc6 0x5fe277863f096a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,220454363217926),(4,98967590600839),(7,1761313),(9,1072086299564922611997035716622),(10,1058470170333364358),(11,16174653495),(13,479173070185665279334429849109688018534431),(14,64987585156130857062375566),(20,33853944681723695129157638),(21,16175046689),(22,35737886392352),(23,70729798237272466600501294),(24,963884132261617799),(25,14362230870),(26,1058466318552809536),(27,14698537099),(29,824254950284402785),(31,517972785986273322),(32,1116995523670302840),(34,65893320177491276825100319),(36,279804674422274725315143262222),(39,30225543778783187941187601),(40,14316285755843425353766),(41,896304860460459356844252946466),(42,72845455409661261185933454),(47,10551893424771143294983),(50,74962256181103972575469600),(53,113643491669308518970097698),(54,3925095868224296973498571404080281983113224215),(55,2620635682578480379810423573958250192481542158),(56,79724190687278),(59,16617317563898506783108653454631108639),(62,113811735502881),(63,1117025214511317191),(64,123615579906890551083130902),(65,55315034689386229911437448),(68,4746544413844701197895758948589590),(70,131948912320545),(71,4243043903368260231190),(76,1085496717578248306),(77,4746383463504526401792493467656224),(78,534854176828936409132123234440),(79,8117409665628817825907),(80,136905372664015),(81,873796744135131270),(82,74961407666921881160179847),(84,36574323099424718399799330),(85,66196436765371994835517454),(87,100614307520609),(88,1425454),(89,981817156641742854),(90,72844274430684240670031904),(91,4464548963384440586272),(93,12618117935304398200854),(94,4243233047954667651106),(95,70730241049202229855207539),(96,63229099368455),(106,25993897523210070901538822),(107,75264524664624116739358865),(108,93695994163116321102151711),(110,1794081),(111,41210936177537869197960712319479840799),(112,164715775270654772721044123430213499748383),(113,1002817873374779577945752330262),(114,6641625083390586109985),(115,842269347316768798),(117,74962256072970853817778206),(118,8855274924974552252467),(119,6494042131851751071879),(120,113809185431598),(121,132503030603822),(122,12214747222),(124,544997683829071928),(128,405355854582398982),(129,14362787926),(130,1117024661265236065),(131,102815948431406),(133,14697627681),(134,450409992798068742),(135,38884097513635596890526644204678152223),(136,4243161012352741285919),(138,72846451587870691053944896),(140,132502694854686),(141,71032730817071915745009831),(142,1288047087694561294),(144,1117021358502338659),(145,1058466322848432143),(146,13651396822106863525963),(147,436892599731879950),(148,4427736546629598535714),(151,8892393609601316421777),(155,130299846287402),(159,196818420490275),(160,17594266599438),(161,873792345753075846),(162,136905372663886),(163,129205167079470),(164,26911473698),(165,1085496717980836020),(166,1058445979735662737),(168,279805884528870633537433624608),(170,986406528108871734),(171,4427736550478023450658),(172,810744151738220686),(174,14942074387581001416719),(178,8634058125027579117706),(179,75264524556531128277156016),(181,12483747871),(182,508942495779119121),(183,1117012566637330529),(184,8670811987841110884486),(185,911160443089524822057094160418),(186,539776314835090606655654846486),(187,481935193746825230),(188,911230258850787000569360408608),(189,30239791374378),(190,1085496717443973235),(191,594277112915047810470833815583),(194,163831125229611),(195,163834346553387),(196,7600454922966447415318),(197,539806538902922684068173963286),(198,111830066050899828258783266),(202,1116993321895206976),(203,66196436693305054948753422),(204,14362820694),(205,111234531356220838533414989),(206,12618090910408099094550),(207,8634040110627459268779),(210,15704891488),(211,12617991829567029551183),(217,11142342363015744405542),(218,1360113478899417102),(219,1360113478899384334),(220,1360112928808026126),(222,596758430023418982762189094944),(223,911160443089524822058973429837),(224,71032730763028167909703711),(225,102815612420142),(230,7342497225312352008643822783447046),(232,32156849903345165088026222101063507026525687119903),(233,4132521067661337313296),(234,8855085727059414351902),(235,1085470326748733613),(239,8892267487368991350920),(241,8043744299715037691934),(242,932347939418136715),(243,60150021258161001077581892936666939424),(244,128650578780224),(245,9150665968455334092833),(247,11437373171306787553299),(250,93698613726890970654892070),(251,2140065534970014351366),(252,62676055515142),(254,1053906092197150770),(256,510086306553557173387290476575),(257,436899197472727065),(259,7158178972145177116786),(260,819754100241612915),(261,837768498751094899),(262,63229099851818),(263,2332724721747497319277244662939679),(266,7969808679346279465096),(267,1080966727188471920),(269,8634058074994229567538),(271,119309226369078),(272,16107044897),(273,7505377983709173423882154294394930),(274,1396146674501828646),(275,986374637775314986),(276,1396146674501730326),(277,1396146124410372118),(278,1116941091468476446),(279,75263602079690012673384598),(280,9150666042132076609590),(281,119989577382466984753070152),(282,416),(283,2028481148239060891672759219961862),(285,47834058014734),(288,14315123814493904920648),(289,450406147326279714),(291,9187464954137431048386),(295,4178627032051452552086749238788127),(296,1630431714076123171),(301,1080992561147805795),(302,9150666024533581226016),(306,2028481147029839721489867814912018),(307,6711361570),(308,1058452577610817670),(309,1117005969499996217),(310,1085489020795371696),(311,8782530966035846037480816169443342),(312,5534662808035803062311),(313,824256598410469415),(315,747747823952199527472289931298),(316,195611453197918226425913270294),(317,10551893420373096783894),(320,911194901644780352358991536143),(322,1441187618644951072),(323,1072108970650359255324858507286),(324,901329760518984575620118863948),(325,990891985593319539),(326,7600896327961027018783),(328,72842245180744791612596256),(329,32154296149512646684405254918941967258340066189318),(333,4132543599405718667321),(334,96722957958226299228446752),(335,136905372303390),(336,213312772874316),(338,132506990428336),(343,8670987648569691291822),(344,120410953392322),(345,116561924391106),(347,267919560966108526460150619034628437862734549255192607),(350,103375480398456633684475911),(354,986406530122899655),(355,1116992772810154000),(357,47834259308566),(358,508942495779250208),(361,4594110059563465920458517808717843849694937094),(364,508960090112991264),(365,198464130662406),(366,2039922),(367,166029410197518),(368,36574212409953078297157664),(370,63779392602162),(371,614073269816707690873305350176),(372,1666451723256750181),(373,170981038243878),(374,16710631478),(375,199018785882147),(377,123314123386406114666217497),(378,873801144329429126),(379,3689560502618174930959),(381,1072086299564918101250582765585),(382,1761394),(383,132506923212914),(384,16175161520),(385,4169446099150908874831),(386,614080524478357961078774947855),(388,5030547649273780693271655143956502),(390,63229100097574),(392,747788327911460495553596801038),(393,1085497266461343889),(394,1053962723422486666),(397,4422015933996830290956369585766431),(401,15200626076826045120544),(402,826978101976098343806891646990),(403,16711901397),(404,12987052816778589241376),(405,3691623878342000397663710161920006),(407,136355281010803),(408,8670987639222432776239),(411,9150666024535728586782),(412,124523824041332731275378705),(414,202317723639856),(418,8634062633025789837426),(421,7261850416460390540073285286486058),(428,164379270201350),(429,74223746039826),(430,1085496717980942542),(433,129207314825423),(437,111834272372427641254723614),(439,247617025176164644919093821456),(440,13208949687213638598720),(443,8892389109850986635458),(444,1058466322848481474),(446,36574175399360344241864718),(447,61484056204830836598139122572060975138),(452,13577312604388260847633),(457,284758551491075350497931313166),(458,1085496717980950733),(460,15772114990),(461,62263849106695362365882399),(464,54978467217414),(466,1657386792058101839),(468,963886882650996851),(471,16711041117),(477,66528037503032),(479,873801141040594990),(480,11142914320168420458531),(481,55009039670789640770813983),(483,1116976276981882910),(484,486447589735653418),(486,1116940541712924704),(487,1053962164874338334),(488,986403774296506410),(490,1085484072456175761),(491,1499250),(493,279804674938864631319263182879),(495,23575935257565062911614982),(496,1540279456911376406),(497,1540278906820018198),(499,203417369329699),(500,14362001441),(508,454633859523945113938808465196839636058135),(509,9187564045423861055566),(510,12987016787981905428497),(512,1585320401054597152),(514,120958292951208),(516,1116958680567398406),(518,34458075469071241793814562),(522,9150666024529219026974),(523,12987016787981637378080),(524,6980124710),(531,1085463728604979335),(535,1558296054712647754),(536,53332488683552),(541,6936868836954958345862489563119631),(546,1751930493898842135),(547,1693419987324829752),(548,9150021957557917319198),(551,1085497266998477000),(552,9187541518629631230146),(553,432),(554,3416427),(556,12987052816778052313120),(559,11437373169657520111647),(560,11142315338119512449038),(561,56831271426890306259586198367665512482),(562,123623216985037856403873806),(563,355810211233259542),(564,960673812940915499691307376719),(566,14161436786),(567,1585320401323098192),(568,134704335839346),(569,1121515617918664857),(573,194621209395299),(574,1657386792527921232),(580,1657386792527921200),(581,136353804632179),(582,1657386792259289136),(583,19647110820264355939139598),(587,13355960682152842616874),(595,1859699),(596,9150666053125447975027),(597,1621361844068098120),(598,53332220182560),(600,1085481323140030609),(601,30790016974870),(602,413),(603,396364600662482975),(605,66528238829624),(606,420),(612,3547447),(617,1062978719843696715),(621,8080110801832988901398),(624,3579078221298533539854),(625,1085496717980688557),(627,1080984319642722416),(628,15052993577442018517068),(630,12986944727088460570656),(631,428),(636,424),(637,481935743771099215),(639,129757070663794),(640,481935193746833487),(641,16712040562),(644,222653386473478),(645,224852409729030),(653,48384350740502),(657,120410080436338),(660,3383355),(662,14698586226),(663,13726043988680449474610),(667,204517216788564),(668,103371201177185291808202822),(669,120960977100914),(675,63229099819046),(678,842274847358861427),(679,1747451636638908488),(681,53332488618016),(685,1085484072456282306),(686,102816619511922),(687,409871001766641678),(688,842269341948059678),(689,26391433527334),(691,30239791374350),(694,842273747646120104),(695,871584748658467005220858331168),(697,120410886070429),(698,1121498023584948377),(704,1837523629186318408),(706,31435281399264344583561247),(707,4464580488582167724070),(708,1053905539421437990),(709,36574212409953078297165856),(710,30239724224526),(711,508960090113040416),(712,66527433523256),(713,72845861093901949281116299),(714,213857293451270),(715,74962293205220706565341299),(716,216056316706822),(720,26039058466),(721,4206308040657774854162),(723,1824007879146070022),(724,27448344610),(725,3481963),(726,58830449360938),(727,65289410679054060817121415),(728,66196141545404274179309590),(729,3547439),(730,96218677321870),(732,1612351895698735142),(734,3186967),(740,98967590625448),(742,12550496302),(745,3514655),(746,120960977641586),(747,16175038637),(748,70730241085243671257890931),(749,1842004685469507590),(750,1103481976277581939),(751,27112800290),(753,12987052816778924843040),(754,3186987),(755,1053906092197036062),(760,927837185045168150),(761,2744623),(762,13355929156955920621615),(763,544971292731113504),(765,986405979695497331),(767,96718529974000387191210001),(768,14765432946),(769,222108462825515),(770,1085481323139809415),(773,14295474290),(776,1360117327257264170),(780,14508844000472858901004305),(782,3547457),(783,13577312604387119996975),(784,544988887064903712),(785,261234070040756230),(788,54978735824914),(790,9150404799259365212192),(792,65289890366482862352572564),(793,63229167231018),(794,8633913959253377761318),(795,13577884581332884258846),(796,26297162157928485549760526),(797,1117025214578426056),(798,3481935),(799,3514703),(800,13208413755560453562406),(801,886435797151788246415526281263),(802,108207494751454168286232623),(803,9150670544632326717634),(804,14759061656808184365106),(805,91284894117785883143168038),(806,3383639),(807,1085466478256726191),(808,3449175),(809,54977863237638),(810,3514711),(815,120410080764051),(816,3514715),(817,1751932692922097670),(821,12550856877),(823,72844680538322124993282214),(826,111225344855148633803726895),(831,10551929453568162258958),(837,1245217),(838,111834272372428192889913394),(839,1179681),(840,14765162529),(841,98967926169768),(848,3506223),(850,1058466322915647630),(851,1080994218401956027),(853,3449203),(861,117661569179712),(862,3449191),(863,114363102478471),(866,2040035),(867,1859767),(868,13283268087715690463270),(869,66528037437488),(870,1085484071852195997),(871,8892375600152152965314),(872,12214255649),(873,136355885244595),(874,1058466322848432270),(876,450392400612024326),(880,9150666037728257966112),(888,16175161393),(896,1116976274834137118),(897,91282533294896196626923534),(898,70730204160208885702017159),(899,106394327382977051152007200),(915,1085487371528036553),(926,1053962166686146591),(931,936862535235526801),(932,436884901674221593),(951,819735405792378934),(970,986405980098650317),(981,132506923434160),(982,927841583091802154),(983,13872496542763753152599),(986,129756399468738),(987,824256599686324359),(1031,1085481323139833991),(1079,13651108587332195508274),(1090,14698561693),(1091,200118431989836),(1092,131951059410991),(1097,113813011112078),(1099,11142342353119804121105),(1101,117661167575174),(1102,136347026006112),(1103,120960977658003),(1106,1058459725644046478),(1107,1058459725644292241),(1108,2941215),(1111,36574175403855695988514848),(1113,120410953302163),(1115,284756435391235138336973930502),(1119,3088695),(1123,1080943081916342302),(1126,3481959),(1128,131956026589296),(1131,932341891634372743),(1132,7600508964515795796040),(1136,100063678767134),(1137,12617964804670193328159),(1142,3547423),(1147,11806425149669892284448),(1151,14508844000472858901004302),(1154,108203325485551235583631439),(1156,98967590600734),(1161,11437526296992653131814),(1162,13873068568090780794976),(1163,16643981345),(1164,136351656124446),(1167,132506923581642),(1169,1117024661197946937),(1170,3514721),(1171,2892097),(1175,3449143),(1178,131951059410974),(1180,80273610948704),(1183,14698537165),(1184,3481903),(1186,3383607),(1187,240186664156269352916145717279),(1190,2810143),(1191,113256140496911),(1192,5030631855189759204914729270501408),(1194,26599578134329822517215302),(1195,1080977167783157775),(1198,1117010367546597430),(1200,136351656443961),(1204,1540279456911474767),(1205,3383631),(1211,1080977167783485511),(1215,1080977166776803392),(1216,55497419007054343473973257905663180870),(1217,1612355194635993126),(1219,128650578780190),(1221,128650578780256),(1222,12618500788002036047954),(1224,810745251450986526),(1228,3481969),(1235,12550856851),(1236,103367400738063147782823967),(1237,64987400504012844940984455),(1240,1794243),(1242,113808983597127),(1243,108208011521547037917765662),(1244,1531955),(1248,3416435),(1251,1117021357562339383),(1259,7261716727096987752094959770746959),(1260,12550594707),(1261,7261360159862230810430224095346760),(1267,14161502355),(1268,1612342547366469679),(1272,1058470171608998027),(1273,1053944575104409658),(1274,1053942376081154102),(1277,132506923581610),(1279,11142315338119982219311),(1281,1837534626181881928),(1284,1802357),(1290,1085485721589465289),(1291,14765433011),(1306,3837238050095519621142),(1313,1058466322915647686),(1314,6715263390866586460175),(1322,129207784562893),(1323,132506990485703),(1328,1657391190910009392),(1331,1117022464725639347),(1335,11437373169657520209951),(1338,12322934001328026411082),(1351,14698619093),(1352,14765744203),(1357,11437499272096421175318),(1358,1085481322938507406),(1360,893021),(1366,16175161564),(1372,130305953980587),(1376,1630361895557636173),(1377,24227119138),(1378,16376537323),(1384,1085481319381712967),(1388,819754099772031030),(1390,12618090908207934595091),(1391,792729753027223687),(1394,1630361895557636170),(1395,16711909557),(1398,75263602025646816876478609),(1407,513468638348206114),(1411,112443752355270242096283730),(1419,16712040629),(1424,981886985562406943),(1428,71032730812578761746538634),(1429,6643924998),(1430,932341891634348177),(1433,12281626654),(1435,14832853022),(1448,1058470171944542378),(1451,111829918476942290041921591),(1452,20066369570),(1454,11437499272096421175334),(1455,12987016787981905813536),(1460,14698496157),(1463,13825064993),(1466,119311374540934),(1470,113259361722383),(1472,100062000963623),(1473,12617969311018801094687),(1476,1080994218401956011),(1477,113253993013263),(1491,129207784300717),(1492,128649974259743),(1499,134156526633132),(1506,13577348635934797078575),(1507,4464621008333423632416),(1509,1085466478122246174),(1514,14630469665),(1515,963836847221055518),(1516,100611824230430),(1518,8634058125027780444298),(1520,8855364996965891448886),(1522,927841582420713487),(1524,1085487920142893237),(1525,616555801939071663091001532552),(1531,13208337178971343347759),(1532,96768767614991),(1538,15704342561),(1539,8892389113697733558444),(1543,1277985),(1549,132506923376816),(1553,1053941280395296874),(1561,927841584031326247),(1564,981897975645864011),(1565,1080977166776803358),(1570,1116992771199459367),(1572,113643491624268673533354039),(1573,12322816897841237450783),(1575,1117025214511251650),(1576,7932973744041330139274),(1580,23878056036510077672480790),(1585,72543223806133317556904078),(1588,15054155518791807418406),(1589,121509458231453),(1590,819734300173066256),(1593,102816284008587),(1594,14353179240691906969638),(1601,12482723873),(1602,7158178969948368552070),(1605,1080963973643624487),(1612,932341891634348167),(1616,13208310157373579124783),(1623,1121528812259319953),(1631,9150404794861318774800),(1633,873801144329126022),(1638,1523770),(1639,119859250462751),(1645,8043744286519219970071),(1654,16107659376),(1664,111829881506892948957519927),(1670,119859250200607),(1674,13208386729564038422575),(1676,134156526633141),(1694,1058470170803527819),(1699,1053959970750283865),(1705,7158178974346951868550),(1707,20106946762926915177428815806558953478),(1710,1117024663345430617),(1712,12322934001328026411022),(1715,12483747926),(1726,9003092100538456178875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fc07f80451061 0x5f60b5817d008b 0x20baccdb02e9 0x20c20bec17d05ba) (w 0x5fe3c288510636 0x43e278810f0fc5 0x114087817f01fe 0xf82022c17d02d6)) (q (w 0x66415d80cd09d2 0x13b402f850b05fa 0x19a42e9865501fa 0x1f7c3de84b509de) (w 0x43e07f87e70ee2 0x20c417e81750331 0x333c0b58045021e 0x301c0d08300808b))) (q (q (w 0x13a4107410f93f6 0x10f4548823a82eb 0x18fc192814082fb 0x21b40ba417f89de) (w 0x5040bf80cb0bb6 0xd5403b41a1824e 0x5d615d886d02ea 0x5d41af83a500ed)) (q (w 0x142c15d84b50d3e 0xaec56e81a100c6 0x2c1a03bc4ef0caa 0x624357838507e2) (w 0x1cc408b8663110a 0x12f4355877f0fbe 0x137c06b87aa82eb 0x33421d867e81af)))) (q (q (q (w 0x174c3b887df0f7a 0x1f420d0c4ef0caa 0x4fc2aa87cd00a6 0x14ba029c4bd0d7a) (w 0x3ec35a82650902 0x1aac0f880cd0102 0x35c0298081897a 0x155409f824f03ba)) (q (w 0x26c425e86bd09e2 0x5141f7820080a7 0x17d4065802881af 0x1f444fa8467024e) (w 0x204058810f17ca 0x68406b813f00a6 0x13c42aa85490332 0x8d422a84bd0d7a))) (q (q (w 0x4022816b094e 0x14622280508053 0x2029c3270565 0x282428e40cb8a92) (w 0x1f143b6807681af 0x204595817480ef 0x36407d81390042 0x6640d080770cfe)) (q (w 0x12f42e9892f0196 0x1094000855509de 0xa6014816b008a 0xfdc26d404585ba) (w 0xc2c1fb85b080ef 0x32e2268c0e8103 0x83207dc1130b19 0xffc4ed413f85e2))))) (q (q (q (q (w 0x504011898282eb 0x12f435e80c902c6 0xd940df85528343 0x73e4ae82e6837f) (w 0x1520eec40305b1 0x8aa03ac37b00ea 0x12f4497814117f2 0xe1421e806e83c3)) (q (w 0x2240f9810080df 0x3043b88425006e 0xe82080c7e90282 0x504115806103e6) (w 0x7e2102c4bd125e 0xe820fcc22b00c2 0x18d40f980bd0582 0x1dc43f3815f0456))) (q (q (w 0x12f449787e90f7a 0x7e60af81f8847f 0x45c2c685090c05 0x6fa08bc0c30192) (w 0x4720dfc4b50d3e 0x47647684c903f2 0xa5c00580110029 0x1a42cc85b68017)) (q (w 0x137c52b8a428023 0x260200ac37706f2 0xd7c5af82bb074a 0x1122034c3f507e2) (w 0x30445b42499876 0x15240cc8d6107ea 0x2d7c4c38ac10a42 0x1d543b181f10b1e)))) (q (q (q (w 0x18fc3ae87450e9a 0x12f435584ef124a 0x154a125c23508aa 0x6fc2a7424d875e) (w 0x93e0ee858b07fe 0x1aac290838507a1 0x2e41114257897a 0x13244c381f11536)) (q (w 0x12f435586bd08a6 0x96626b84d28447 0x2c20c9c1930161 0x5a4058407980f2) (w 0x76e0ed80b082d3 0x2c20e2c1c50161 0x6ec05841918322 0x7660ec80b08377))) (q (q (w 0x2c2132c5b50161 0x2ca40584275914e 0xa560d48c62851f 0x165a14bc1a90be1) (w 0x6a415742998352 0xa9e17a80b08547 0x2c2087c1a9021d 0x6a40cf42ab8b26)) (q (w 0x5660ac80b0833f 0x2c210bc2170161 0x2cb405842af974e 0xb4663980b08587) (w 0x2c216bc66f0161 0x39c05842d991ae 0xb8e32780b081cf 0x2c2077c0ef0161)))))) (q (q (q (q (q (w 0x264405842f595be 0x7960f280b0860f 0x2c218bcc990161 0x15405840418082) (w 0xee01d80b080ab 0x2c218ccc850161 0x158405841d783ae 0xa1e14380b08637)) (q (w 0x2c208dc11b0161 0x6a4381417182e2 0x22604480b08353 0x2c218fc4270161) (w 0x1d405841018202 0x7860f080b080eb 0x2c2192c7470161 0x3c1f440b1829a))) (q (q (w 0x100c0df8242829b 0x3e41dd814d07fe 0x24643b1875d0e8a 0x43ad8767043a) (w 0x69c23141bf8972 0x249420b846f029a 0x1ae4360896b0c9a 0x1a3a0d3c4a3088e)) (q (w 0x185414e830101e6 0x1d3425382990a52 0x6fc000874f0ece 0xbfc5e5812e8487) (w 0x26426f87530d1e 0x12d430a829d0056 0x1d3c3b381bf0486 0x1af463a40998002)))) (q (q (q (w 0x6fe25184bd049e 0x8f425a86b900d5 0xfdc0de832880d7 0x1af465080f4837b) (w 0xd3a121c21d097a 0x15243fb407f80fe 0x19fc0918d0c849f 0x1d3c005824f0533)) (q (w 0x93e04c845311da 0x152408180ff03a1 0x93c3fa897f049a 0x1d3c3ec84b9043a) (w 0x19a440187fb0eea 0x13bc32a863f096a 0x129c0e040ff8132 0x10ca0e0c09905ba))) (q (q (w 0xbc41c28d0d0196 0x2dbc35d8a750596 0x53434780cd0382 0x13bc31f80ff001e) (w 0x3fe3a787fb1006 0x19fc537816307bd 0x23b43a687eb02da 0x58e09c84530992)) (q (w 0x7c453782c31269 0x71c0fa815b02c6 0xccc22984c9005a 0xb2c011829282c7) (w 0x1f8c1fa80fd071a 0x33402c86d50316 0x1d343f287eb0cfe 0x12d433487710fce))))) (q (q (q (q (w 0x40c199845311da 0x1b540594023843a 0x36402c81390042 0x2ce10e81030cfe) (w 0x3c424886a50a71 0x100431b848906a6 0x1a6c274852f110e 0xc8c0a485a90d62)) (q (w 0x1d743ad876304fa 0x8c0f880b30e8a 0x8742a4810302c6 0x3fc00585550972) (w 0x1a7c33482351382 0x114c26488ed096a 0xb7404c84ef0caa 0x152404c40238132))) (q (q (w 0x58e014828c8167 0x2d7c03483f90339 0x1d8c3aa8c3b0b1e 0x58c3a2875d0eb6) (w 0x12e410e80b30206 0x12d434f866901fe 0x8c27786550c7e 0x333a011c09905ba)) (q (w 0x2422034c12b0216 0x23a059c22f15da 0x229423980b30172 0xabc08f800b01e2) (w 0x35841788280811f 0x23c3aa8c3b14ea 0x3fc25380690eb6 0x320c345868f029a)))) (q (q (q (w 0x18fc25a869f181e 0x264011822109de 0x1d3a011c09905ba 0x3f417b40698532) (w 0x1dc43a687e30cfe 0x194a047c45311da 0x7bc09d80b3819e 0x2e60af86110456)) (q (w 0x72c0d9808f04aa 0x57c22984c90b66 0x40c174806911a2 0x1b1416e85490546) (w 0x1aac22988ed043a 0x2c04c8023097a 0x1654357853680d3 0x7bc21783b9019e))) (q (q (w 0x57c1c68b570456 0x1f643ba87f903e2 0x13bc33084530992 0x9da047c4bd0d56) (w 0x7c405c40ff8ee2 0x13242d981cb01fe 0x152408140b988a6 0x2d7c11583f901ff)) (q (w 0x25fc0f8815f0b1e 0x1ff43fd88030fea 0x19a410e87d90eea 0x18fc22984c9096a) (w 0x120428e410b89de 0x2fdc41a4163890e 0x152408180b90906 0x42c25e86bd043a))))))) (q (q (q (q (q (q (w 0x7bc06785948217 0x8ac2d085490206 0x21b43f58c8b01da 0x132410e810b0f26) (w 0x12e403482dd08a6 0xd62034c0990046 0x7c09d81870126 0x18445ae82250452)) (q (w 0x9fc0e5815f0ace 0x13242d984b9003f 0xcc4178808f08a6 0x1a40a6800f13e2) (w 0x155401184a70546 0xb7403482210132 0x2e2c6b0408f8132 0x18fc3fd88030fea))) (q (q (w 0x96453a40ed89de 0x42e3f287df0cea 0x7bc0b180b30455 0x4ec0c0810b03e2) (w 0x72c253815f0c22 0x9fc5ae40b3829a 0x3b405987eb1916 0x16cc25a869f043a)) (q (w 0x13bc31f84530992 0x53401184bd0d56 0x262011c08f00d2 0x8c16e406985ba) (w 0x4e436c40238132 0x8633f80d90042 0x1ba047c0b901fd 0x1b541b1843900b2)))) (q (q (q (w 0x18c11b406f8616 0x200c3a78d61019a 0x18fc0a687fd0ff6 0x29541fd40b389de) (w 0x129c05cc00b0666 0x3b603480990046 0x2faa03ac0f300e9 0x1504562410b8086)) (q (w 0x114460d81db0d26 0x2c1ca84df13f6 0xd740118099094e 0x1a40768023094e) (w 0x1a61f8829a8017 0x2c01184a7021d 0x140a005c09905ba 0xfdc075402389be))) (q (q (w 0x1d6a04cc7670eb6 0x249c0de40eb81d6 0xac55640ed853a 0x61e49281bc8273) (w 0x1d320cec1cb0911 0x320c3ec87e50052 0xfbc25182228383 0x26407587630206)) (q (w 0x43b3874d1232 0x222075c00b043a 0x3340804089819a 0x1524081800b0e9a) (w 0x91a080c21d01d6 0x2c04441ef8552 0x261c59b80d68113 0x7c404484bd0d56))))) (q (q (q (q (w 0x40c00580370202 0x40610e80eb0a92 0x2c3ad824b0ec1 0x15c0e241f581d6) (w 0x1640ad800d0bf6 0x3340a080d90112 0x4040e081f103ea 0x132410e85490206)) (q (w 0x55a006c0eb08a6 0x1aac0f881630aaa 0x15e005873d097a 0xf9c177842d0f09) (w 0x12f4355873d00ae 0x15e005823508aa 0x87402b836b01fd 0x33340f8800d01d6))) (q (q (w 0x3600584bd0d56 0x34045ea80cb01ad 0x3014641847903e2 0x12f4355800d029a) (w 0x5e441b400d8016 0x19a4430887910fa 0x14ba02bc4b50d3e 0x125c3bf40898d66)) (q (w 0x1922065c13b0f0a 0x3041d0814903e6 0x57c25183110366 0x190c3f487d90fd6) (w 0x8743b887e713e6 0x1aac35e84530b66 0x306006800b097a 0x19144ff84f50be9)))) (q (q (q (w 0x874401880103d2 0x874047887881af 0x35c35581f102c6 0x8d422a800d0182) (w 0x114c2d984bd0d7a 0x21e45e3887d0016 0x115400680c101ae 0x16cc25e86bd046a)) (q (w 0x2d72047c00b08a6 0x3660af89ff04fa 0x16cc06080d7011e 0x12f435e84530992) (w 0x34005823508aa 0x16cc06b87d8811f 0x115425e86bd08a6 0x306006800b046a))) (q (q (w 0x33c06383a10365 0x1f9c3f5823f02be 0x2c22985b3043a 0x21e206bc0c1001a) (w 0x114c26485b3003e 0x23c060800d0016 0x23c0a680d701b2 0x3422984c90b66)) (q (w 0x24fc029400d8182 0x14e09d83c0803f 0x4241e280ad0751 0xb72047c44d110a) (w 0x128c03540ad801a 0x1d3c3b387450eba 0x1d8a006c001001a 0x2452006c00d0002)))))) (q (q (q (q (q (w 0x2b4006406b8f5e 0x2b6000874e801b 0x2d42de83f701a5 0x42fb81c70b42) (w 0x114c2648913004a 0x9600681f10966 0x534015843706d5 0x14841c28095004a)) (q (w 0x1d143b0875b08f2 0x87448c84b30eba 0x2c00684bd0d56 0x7c405680010ece) (w 0x101c14840c1999a 0x2b4060812d0e92 0x87448c875b001a 0x3d2060c0010ece))) (q (q (w 0x874069c0b707ee 0x8743ad89190ece 0x35e06080ad0002 0xf542ea850117a9) (w 0x1644250850f06a6 0xfdc079807516de 0x1d9c3a9868f0056 0x30140a6875b1232)) (q (w 0x4005821d01ae 0x92060c0c1001a 0x2a6c04880b5080e 0x13243ae87450ece) (w 0xb40e3874d08a6 0x4006821d1232 0x1640434025815a 0xf1c025858d0262)))) (q (q (q (w 0x182c05b86cd07aa 0x1b7439081c7004a 0x246405685ff005a 0x60c3a98767043a) (w 0x1d8425a86150e9a 0x2c000800d0182 0xfdc50484ba804b 0x1d6c012814d0056)) (q (w 0x343b3821d1232 0xfdc05b40258002 0x21e56184aa8097 0x58c3ba81e90319) (w 0x82056c4bd0d56 0x58c22984c911da 0xa7c25e86ab03e2 0x5c10e85490206))) (q (q (w 0xb740128ccd001a 0x3066418021804a 0x3400b8a6f053d 0x53401284530992) (w 0x3606081f10042 0x7c4006827f0159 0x2c01285550182 0x2e01282dd0042)) (q (w 0x66434f817301f1 0x1d343ad85510a52 0x1d9c3a787450eba 0x4005874b0ec6) (w 0xbc3ad400d8972 0x4005874b0ece 0x1b52006c00d0043 0x135c1c486e501e2))))) (q (q (q (q (w 0x1f4c3e1830b099a 0x1d2c294869f1642 0x2c3df87bd0f96 0x152c0064025894e) (w 0x4a2012c025005f 0x1f343b687bd0aaa 0x2c4fa800d0016 0x3416e802f004a)) (q (w 0x9615681ee801b 0xbe0b28bdd1135 0x4005821f0289 0x34199800105ba) (w 0x313a056c00b0e96 0x2bc03c86050ea6 0x4056800d0ece 0x2b42a580010eb6))) (q (q (w 0x36056854b0042 0x1d9c03e80af0eb5 0x12d434f81728043 0x2c3a540ad859a) (w 0x2b43a740c18002 0x1d8c3b387450eba 0x35e00684b90002 0x35c06cc0010041)) (q (w 0xeb405240d78182 0x4c42c0803d01ee 0x77402180db1356 0x1643ad8105118e) (w 0x16a40ad846109b2 0x1a7c2d9819d0e42 0x1b2c11c87010ac6 0x60c25a84530946)))) (q (q (q (w 0x1d843a781cb059a 0x1d9c3a687450eba 0x35c00680010ec6 0x9cc0d9403d8182) (w 0x8401e40a5859a 0x43a010c0010182 0x1d2c010800d0d8e 0x18ea01ec0010016)) (q (w 0x1afc17884c309ae 0x18140cc862106a6 0x2bc11a84550aa2 0x1d2c3b380210eb6) (w 0xf43b081830016 0x86000874d001a 0x8402c80730351 0x16cc3ad80af007a))) (q (q (w 0x2c3a5876708a6 0x1b42010c001001a 0x86005802101b2 0xe06880030b81) (w 0x1d2c25382a31641 0x8416e800d0016 0x1db44fa8128801b 0x842aa82dd0f9a)) (q (w 0x152c006800b0f7a 0x7dc044400d8042 0x4a010c06102ba 0x9246b3403d80b2) (w 0x2c000874b0eb6 0xa43e54073801a 0x1cc2a587bf0e96 0x1ca014c00d0016)))))))) (q (q (q (q (q (q (q (w 0x3ba014c02905ba 0x36c0218083060e 0x7ac08f800b0da2 0x303c3478c3b020a) (w 0x2c368875b0d16 0x4006874f0052 0x2c01486d10a96 0xee01d831e8053)) (q (w 0x77c1a98bd90959 0x82c01487b70012 0x10c06d8083000e 0x1d2c057800b0e96) (w 0x43b3875b0016 0x2c000874b07ae 0x1d6c1e380b48013 0x1c043b3802d038e))) (q (q (w 0x4039c0290e9e 0x4c403940098012 0x8b2004c0010012 0x2c3a5875b17b2) (w 0x1d543ad83610002 0x400486dd001a 0xee01d80ae8013 0x2439040738eb6)) (q (w 0x1cc34740098002 0x43a587670052 0xa014c0090016 0x146c32a8969012a) (w 0x640a6800b0d42 0x1d9c3ad80af07ee 0x1d543a2800b0e96 0xa4004814d001a)))) (q (q (q (w 0x2434580e90002 0xe00582ec8003 0x2c0b580450f95 0xc0004009801a) (w 0x1d2a001c0010012 0xc000800b0a96 0xc2a586d08007 0x24e2000c00b0002)) (q (w 0xd843104003815e 0x21f441b86f90013 0x3612980008017 0x2014c3990001) (w 0x2984403404584c6 0x5d425640739006 0x66c1a48353079a 0x77425182f1056a))) (q (q (w 0x1fec0f4803f06e2 0x200440387fd1006 0x16ac46684b50d3e 0x12a2041c33309f2) (w 0x4130844d142e 0xbc410686f88113 0xff41a98349064a 0xb142bd843d0aa6)) (q (w 0x19a449f82b10d4e 0x2d6000848b096a 0x68424c819b1aad 0x218444e898b122a) (w 0x1f2c3ad886710ba 0xacc167873f016a 0xf4c044893f0562 0x12d435c869f0916))))) (q (q (q (q (w 0x41c27c85ab119a 0x401481810666 0x24fc3698d7c8113 0x4130844d110a) (w 0x11e44dc8256816b 0x30602b81810002 0x11344428ab914cd 0x3460008b6904c2)) (q (w 0x22601480890181 0x22460780b501a1 0x112044c0450052 0x7b40f040b58302) (w 0x27409a826103b2 0xfbc6a38575009a 0x1f443b080cd09b6 0x172460785490206))) (q (q (w 0x1c1a026c001020e 0x10f402c80f10cfe 0x83417884391126 0x23b425a8669013b) (w 0x306607810308a6 0x10e4078843d03a9 0x30410682f11126 0x7c0128181009a)) (q (w 0x1a9c58b8573181e 0x2240148549127e 0x27443040258002 0x7c60780250eb6) (w 0x19a42a481030ae6 0xa422988ed096a 0x7e00081810112 0x4273813f0bf5)))) (q (q (q (w 0x1360fd8000804b 0x204ec1ff0001 0x64c00040c1831e 0x366103800081af) (w 0x2074c25f0001 0x340c240eb84c2 0x3de083800081df 0x207cc1910001)) (q (w 0x279c0004101934e 0x4262e68000820f 0x2087c00d0c45 0xa3c00041298a9a) (w 0x4c62b68000825b 0x209fc55d0001 0x3432541498cbe 0x5ae006826682af))) (q (q (w 0x20bac2a70001 0xefc00041799986 0x6160e180008307 0x20c6cd3d0001) (w 0x342064147828e 0x64610b8000831f 0x20c9c9d90001 0xb5c000419985a2)) (q (w 0x67600685a28337 0x20d4c4e30001 0x19ac00040e781ce 0x70e0f280008383) (w 0x2018c0310001 0xc6400040418082 0x27e04f8000838b 0x20eac1d70001)))))) (q (q (q (q (q (w 0x46c00041d78636 0x77e6a980008237 0x20b8c1710001 0x33b400041e584d2) (w 0x73600681cc8003 0x7e20f5c00d0875 0x3408b41ef801a 0x476006811c822f)) (q (w 0x3aa006c00d0041 0x211c21e889f0516 0x1d8441b81d116be 0x109443088790f1e) (w 0x13e431e84b50cd2 0x7c01484ef0caa 0x22cc10480ea8043 0x2d7c46c41d1962e))) (q (q (w 0x80421e83f507e2 0xbc40e881030872 0x16b426b848509b2 0x12d433484790c66) (w 0x7c04480210302 0x2d7c550863283e3 0x12d433481f10eaa 0x7c6010801f0302)) (q (w 0x135c17881d10049 0x60412d86330b5a 0xf8c1c28314804b 0x74408180cd0576) (w 0x18cc2d684d705e2 0x1f2c3ad88331316 0x13bc32a802503e2 0x3e40c080890052)))) (q (q (q (w 0x303a00fc021003e 0x60400f8c05044e 0x9940ac401f8052 0x2544fa85208043) (w 0x112012c0c30126 0x11c42bf401f803e 0x113449f88851712 0x1dc3a1408981d6)) (q (w 0xbf408181cf019a 0x22439b873f0112 0xa400f80890e42 0xc22049c01f05ba) (w 0x264066873700ee 0x1de08184250462 0x1da04ac1d905e9 0x3e4049834501a2))) (q (q (w 0x7c16e8029003e 0xfdc0d34077808a 0x1d543b38c3b1232 0x112049c7630e8a) (w 0x1dc00f8c0f0112 0x34460740898052 0xb74022808900ee 0x1544018401f803e)) (q (w 0x22607c817900ef 0x41400380f9017d 0x1544420409987ae 0x13e44668861120a) (w 0x264433883307ae 0x7c0c880290112 0x7e00f854b008a 0x20f2044c1db05b1))))) (q (q (q (q (w 0x25741fb876711c6 0x85204cc103131a 0x4d462880470826 0x3e40e380f30c5a) (w 0x18143ca82b2808f 0x15205fc0790ab6 0x9b41f683470686 0x10dc18a82e30916)) (q (w 0x28c053809d0292 0x3ac07c801f038a 0x18145f4405581ae 0x15403c80070412) (w 0x95a051c01f01d6 0x212053c8611316 0x4cc2b7835300e2 0x10f402385af0aa6))) (q (q (w 0x10145f483e507d6 0x8440a7812901a2 0x1c2ec83150412 0x35c25a866901f2) (w 0x12f4355852103d2 0x29c0518315070a 0x60400f81d500aa 0x3ac0f680f901ae)) (q (w 0x2242368314808f 0x3ac02380d9030a 0x11400f80d701f2 0x156007848a808f) (w 0xc5415d83850595 0x39c066807516de 0x1a2c607868f0556 0x11c0a686d10052)))) (q (q (q (w 0x2dd41a74047803e 0x59c05f855b0376 0x152449f80a1151e 0x1c600f8047008a) (w 0x4242ec81070629 0x1c402382dd0a92 0x129c08d40478052 0x35c0a3813f0336)) (q (w 0x11c03b817480e3 0x17640038174810b 0x11403880f90aa2 0x28609880ea80e3) (w 0x7c042807107ad 0x12c3a7401f808e 0x1c604e84a8808f 0x71401480f701d6))) (q (q (w 0x1e43828316810b 0xa40848085013b 0x1c40e24085803e 0xfbc318407181ee) (w 0x82408182110a72 0x3ac03880070592 0x20c31682850472 0x114c27786550c3a)) (q (w 0xad45ee81c70302 0xa404281bb02ca 0x27a041c109003e 0x20c08f8c0f18d6) (w 0x42404281bb17ba 0x20e022801f0052 0x129c096807101d5 0x1c600f80830212))))))) (q (q (q (q (q (q (w 0x1c400385dd176d 0x129c09680eb01ee 0x11400f80830212 0xfdc25b82e6800f) (w 0xcdc15a82c90066 0x61403c809502ca 0x35c00081c30306 0x33421483e280e3)) (q (w 0xb2437f803307fa 0xad40c18185012a 0x13bc0b286690caa 0x1043eb885b096a) (w 0x70c03888810ece 0x2540c2403381ae 0xb0a038c68f0306 0xb437a815b038e))) (q (q (w 0x25843fd816d031e 0x218c3ad885d0f12 0x1c400f80330f96 0x162a019c045000e) (w 0x1fe43ba874f0036 0x12d433487fd0fea 0xa1a041c4ef0c7e 0x1bcc37b86ef00da)) (q (w 0xcdc65f86df0dca 0x12d43348453012a 0x614041833902d2 0x425a81dd0306) (w 0x1b60198007003e 0x1b8441e801b10b5 0x21d43cd88810ece 0x13bc334863f00da)))) (q (q (q (w 0x1b6019801f096a 0x2dbc5ea83030119 0x7c036814d180a 0x2caa036c0d70066) (w 0x219c3e581a101fa 0x213c61c85ad00e2 0x1b4431875b10c2 0x1c00f818101ae)) (q (w 0x20d2003c0450066 0x125c3e24033874a 0xfbc10a406d8f92 0x1e14169885680e3) (w 0xad40e382cb071a 0xbc0b28019013a 0x19fc0c5805907ea 0x114c47684b5019a))) (q (q (w 0x20e25e86ab05d2 0x21bc042c1ed01d5 0x20c3e887c9011b 0x12f435581030386) (w 0x20c042836a8107 0xa425e86ab0206 0x4b2041c2dd0a92 0x16b204ac6c50212)) (q (w 0x20dc23c80eb024a 0x1140c084bd0d56 0x20c415b8856813f 0x6c4d487d28147) (w 0x28c1c683e7013e 0xba410083f507e2 0x233435585490206 0x12f4334863f0caa))))) (q (q (q (q (w 0x25425a84ef09f2 0x3ba00dc2dd0106 0x11a42d584970bca 0x12b42a984f9049a) (w 0x1d5461d87610eb2 0x20c04a801b0eba 0x73200dc01f000e 0x11e402f808381fa)) (q (w 0x5c408580208147 0x2c406b80f104ea 0x1a2c607868f012a 0x6c08f8007003e) (w 0x2560eb874e8043 0xe40728071096d 0x59404e8043056a 0x2dbc0e180f1005e))) (q (q (w 0x1a2c34787750166 0x254095802117aa 0x47c007814d0da2 0x40a00dc01f0036) (w 0x213c16e8549011a 0x1aac43080070043 0x6c00f8029097a 0x135c0c08632800f)) (q (w 0xa9200dc2a5008a 0x71c00d4039826e 0x216c42a87f90bee 0x28543da844e8037) (w 0x18cc038c2f109ae 0x26a01fc801007e 0x17dc05b81c70072 0x604245803f047a)))) (q (q (q (w 0x135c3da834c8073 0x2f742d6863305e2 0xe4020812110fa 0xe602281c30302) (w 0x16ac26080710989 0x1f444fa80b509f2 0xa400f848b0072 0x8f40254039800e)) (q (w 0x61201fc85b0ff2 0x50402c802f0112 0x1814366402f85fa 0x1060c1860b00f2) (w 0x11a017c0cd005d 0xbc023c7671232 0xbf408180410e52 0xa40e1801f0072))) (q (q (w 0x1b3c2bc402f800e 0x51439385690ad6 0x29bc08140398666 0x22c319819d05fa) (w 0xa940c0893909ae 0x13240e38045013a 0x258443084530bee 0x21743c487fb10ce)) (q (w 0xe401787cb0eb6 0x1c01481c3003e 0xbe00380750d1e 0x200201cc01f0ff1) (w 0xe43df87f50146 0x13e42d5845311da 0x1f2201cc029005e 0x26c05b401b8036)))))) (q (q (q (q (q (w 0xa9426b863310fa 0x20a020c0450302 0x271c02f804b8242 0x23b4020826b047a) (w 0x6c27c85ab08a6 0x1f4405a806c8083 0x16ac00380390082 0xa4017801f09f2)) (q (w 0x32fc02e84e08083 0xe400d802d04d6 0x1c02081c701e6 0x6e014802f003e) (w 0xa2434b823303cd 0x116417c84ed097e 0x1d843ac8755130e 0x16ac00d875d0ece))) (q (q (w 0x7c25a84f90cd2 0xa4017800709e2 0xe601f87c88037 0xfe066808503c1) (w 0xbe427682bd0655 0x1f5c3e2895d08b2 0x19a4081876d0fa2 0x13bc32a863f096a)) (q (w 0x62407983048083 0x104066867f007e 0x195404c8039070e 0x40c22984ef11da) (w 0xbf4081804705fa 0xbc003801f0036 0x135c152401b8052 0x17c0e3810f0792)))) (q (q (q (w 0x1fec07e88ed0bee 0x20cc430886708a6 0x6c3e5875b109e 0xa40178007003e) (w 0x336c0f5867e8037 0x19543e488310f0a 0x13bc22988ed0206 0x142c03184648073)) (q (w 0x13b44c683e709d2 0xe41c680fd013e 0xba432a84b50cd2 0x23b408184bd0d56) (w 0x218201cc4ef08a6 0xa7c2a480390042 0xb7425e86ab03aa 0xe623c80828043))) (q (q (w 0x1c00f80210035 0x8ea003c029005e 0x2dbc07382f90226 0x5346028bd50d1e) (w 0x7c014802f000e 0x6e03b816e800f 0x66403b81010005 0x1544420886f03da)) (q (w 0x218442784bd0d56 0x7c014801b10ce 0x15444eb4003800e 0x64427c88cd1062) (w 0x20bc06f80e08037 0x32c2a880390fea 0x64401984f90b56 0x41400c84b50d3e))))) (q (q (q (q (w 0x84025883c8043 0x41400c84f90b56 0x2414599401b8036 0x15c00d87670eaa) (w 0x6e0c884f9119a 0x30145b78905122d 0x23340c8801b029a 0x2c423401b89f2)) (q (w 0x1bcc004883e8017 0xfdc07040099062 0x863bf87f5105e 0x1604120838b09f5) (w 0x116407e850b0b2a 0x24010825109da 0x12d433482e90016 0x12f435584f90b56))) (q (q (w 0x245eb81e28013 0x2bc01d80190aa2 0x2e05a84968013 0x16ac42d883d10fa) (w 0x1a3c004402189f2 0x7c00d80210076 0x260018029000e 0x73403182bf0abd)) (q (w 0x262c61c883301fa 0x243ad884f10c2 0xa400184f90b56 0xe00383d7003e) (w 0xa004c18101d1 0x8aa001c0070a96 0x48c2c6400785d6 0x6e00187bf0f5a)))) (q (q (q (w 0xf200fc00300ca 0x1a7c0e586d5067a 0x114c00d8415003e 0x1efa00fc003096a) (w 0x2e2c35d874f0c72 0xd2c23e40218206 0x201c3df87ad0946 0xcf40568c448053)) (q (w 0x1a7c0e581b300a6 0xbe27c8941096a 0xad41a884cb065d 0x57c2c6898300b2) (w 0xbc40387bf0f5a 0x13e446684b90302 0xe6001825d0006 0x6d41a980590529))) (q (q (w 0x132c01481cb0c3e 0x3040c0832f09ae 0x23344a084b50d3e 0xe408f800309f2) (w 0x322c491845e8053 0x1b44014803b8ec6 0x12f44978039029a 0x68c25440298006)) (q (w 0x1052014c029065e 0x322c63688970d1e 0x222427c85631282 0xa60c080290006) (w 0x97201cc0650f59 0x1efa00fc003003e 0x2d440328297022e 0x105425c801f0276))))))))) (q (q (q (q (q (q (q (w 0x26d423e401f8006 0x128c0af8059093a 0xbc40387bf0b1a 0x13e446684b50d3e) (w 0x502017c4d704ba 0x135c039403d822e 0x1efc01e81ad099e 0x12d434f84150972)) (q (w 0xa4022403f8276 0x106428a806a8053 0x3340af84a30456 0x12d435c874f100e) (w 0x10600184bd125e 0x912023c1ed01d1 0x169c30787fb0406 0x15243fc810308be))) (q (q (w 0x1645c580610daa 0xa42aa84b9007a 0x1dd43a784bd125e 0x12e00187bf02be) (w 0x81402ec0cd01fd 0x57c0258801017a 0x1d3c3df87750ffa 0x1842025c0030052)) (q (w 0x250405a80030396 0x38a02fc04b09f2 0x6cc2ef8629018a 0x72c19e84f91282) (w 0x40c05a84b50d3e 0x1f1436a85490f92 0xf0c137805900be 0x1a842e984530052)))) (q (q (q (w 0xcf427c894100a6 0x12d434f804b0396 0x2d640ab40638006 0x18c3a5815f00cb) (w 0x13e44a080530972 0x1a7c02581cb067a 0x95a031c003096a 0x1143e48181012e)) (q (w 0x27d43e8800d01fa 0xa42aa826f00be 0x14c11a89c108a6 0x72c19e84f91282) (w 0xc25a869f0096 0x2d4308400d80c6 0x12c0e5800d0e96 0x400184f91282))) (q (q (w 0x3a40c080fa801b 0x534066822b03da 0xa60af84bd125e 0xa43a780b50365) (w 0x57c27c89410442 0x7b400440298da2 0xa601480028097 0x23c345400d801a)) (q (w 0x137c197405f981e 0xe82035c00d00c7 0x2f410280250192 0x1dd43fe880102be) (w 0x12f4355874f0f7e 0x1c60af800280db 0x177c48981f302b9 0x1ce3c7887d10d2))))) (q (q (q (q (w 0xbc405e83510efd 0x11e42a385ad056a 0x163402c806700e6 0xe82039c4bd125e) (w 0x94064830d0906 0x12f43558141007a 0x4841bf40758276 0x6b401685f710ea)) (q (w 0x13c4039813b00ea 0x12f435584f9119a 0x1c6001807100e7 0x1e631984d7065d) (w 0x4e0d881ab0025 0x94041c0270741 0x12f435581ad0282 0x114c3e68013093e))) (q (q (w 0x22627c88cd13ea 0x9bc3e280591539 0x127c15a80890786 0xbec37280790026) (w 0x1db43e689f50fa2 0x13e4466845300e2 0x12c11240718006 0x1d84470815f00f2)) (q (w 0x1b4038874b0ece 0x3403584bd125e 0x71c60d404b8006 0xfec228801b0786) (w 0x137c1ae829f0302 0x2e40d489fb0296 0x144102401b8006 0x20040f4815f017a)))) (q (q (q (w 0x1d3c3df87750ffa 0x14627c88cd09e2 0x1be46118caf106d 0x1dfc18986de80d7) (w 0x1ac31980bd09ae 0x1844033805b038e 0xdfa038c15f0b1a 0xb423c8d150906)) (q (w 0x19c02d81ad00d6 0x57c038813b00ea 0x23344a0855509e2 0x5c25e86ab09f2) (w 0xc742ca82a080d7 0x6e431985ad02c2 0xb6a038c4f91282 0x6ac2a386c9057e))) (q (q (w 0x19c1e1809100e2 0x27d43e8814508ce 0x13c4035876d043e 0x1ae27c88cd0aaa) (w 0x1ac3a580170231 0x12c2aa801b00a2 0x5e00684a70006 0x13e44a082df0079)) (q (w 0x3242858c688037 0x12f43558141004a 0xf627c88cd02be 0x8f41638ad10b11) (w 0x57c02e822a8097 0x14600184bd125e 0x3fa035c15f0d91 0x11e401e40758596)))))) (q (q (q (q (q (w 0x13e44a082df0036 0x1be45688074807b 0x1a1403584790a32 0x14409e81f302ba) (w 0x23342aa84f100ba 0xc02d805909f2 0xb542858a0280bb 0x1ae2a3830d004e)) (q (w 0x159c14187fd03a5 0x26004858c80eb 0x52c004806707f5 0x24bc11581ed00aa) (w 0x334001815f097a 0x129c00b814d0da2 0x1ec03a4009801a 0x1b2202ac4f10d1e))) (q (q (w 0x271c13584790096 0x1a145b7805d09e2 0x164033805b02ba 0x8ac09e81f300aa) (w 0x1b44066815f0452 0x24bc27c88cd029a 0x340048003097a 0xa7c0314009802e)) (q (w 0x2f2025c4a70352 0x238411480c70742 0x12f4497875d0e8a 0x21c0af85470582) (w 0x1d8468a854705aa 0x57c27c88cd0096 0x1b4400487450eba 0x13c40018017029a)))) (q (q (q (w 0xbc2bb4009801a 0xe452a801d0a86 0x12e40018889035a 0x43442d400d80b2) (w 0xfc12e85f7067a 0x158c09d8181003e 0x12d434f84a7001a 0x6c030815f0012)) (q (w 0x1022006c0030972 0x2f1c115809700a6 0x40c01d80cd0082 0x6c0af8061001a) (w 0x12f449784f91282 0x142006c4b90006 0x192006c00d010a 0x1d3c0af80178396))) (q (q (w 0x343a2875d0ec6 0x12e400184f91282 0x15c42508488801b 0x1f5c58b854109ae) (w 0x8e43e6876d02e6 0x1f4c3df81cb11ee 0x2425c800d043e 0xc25a869f0c2a)) (q (w 0x3ac1098d18801b 0x2b12006c009001a 0x3400480eb0426 0x7605a817a8037) (w 0xf4033826d0289 0xc2aa829f15ce 0x7e0e384f102a6 0x8a405e81f30105))))) (q (q (q (q (w 0x46448c85471226 0x1cc3a2875d0ec2 0x57c00e801f00da 0x24bc006800902a6) (w 0x76001801b097a 0x6dc0a080250c51 0x12f435584f91282 0x13140098546803f)) (q (w 0xd341a782f1056a 0x2f9452287bf06f6 0x16ac229801f00b2 0x27d43a587cd09f2) (w 0x9c24f401f8fa2 0x50401285090c52 0x12f435584f9119a 0x6bc0d680bc804b))) (q (q (w 0x7c2ef8025004f 0x1f343a589f50fa2 0x3400d801d0eda 0x864348400d8006) (w 0x34004802b0af2 0x1dd2004c00d0052 0x123a006c13b0782 0x344022401b8de2)) (q (w 0x7e2a88008803b 0x352012c1731079 0xa6048850b05e6 0x1fda015c54b0011) (w 0x1fd45c587fb02fe 0xf6c012402f9006 0x1a7c16681cb067a 0x35741074025896a)))) (q (q (q (w 0x21b441c88631092 0xbc2d9800d004a 0x7c25c800308a6 0x2f642c740258056) (w 0x9400487630eaa 0xba012c0250eb6 0x9c424c402f8aa2 0x190425180db0086)) (q (w 0x254402c8b7d08f2 0x341ed8049107a 0x1a7c35e8033020a 0x12d425e839b0b66) (w 0xbc015805708a6 0x3601280030012 0x504048835b0209 0x1e4c4ab88630056))) (q (q (w 0xc004800d10da 0xbe0e080a0801b 0x704017814f0951 0x152c4db8b32805f) (w 0x1d8423c84bd0d7a 0x360048025001a 0x11e403881ab00d5 0x114c2d982df0122)) (q (w 0x312c2f981b4804b 0x60418087f7038e 0x247c4fd855105e2 0x7f2019c7f50006) (w 0x16540f6854f0a66 0x49c22c801901d6 0x201c3fe8775032a 0x2443fd84ef124a))))))) (q (q (q (q (q (q (w 0xc253803308ce 0x340048b8b0fea 0x2ea019c02b0006 0xcba01cc27b129a) (w 0x6a426f80a1029e 0x129c015800d0012 0x21f4012826e8077 0x19c16f846710ea)) (q (w 0xb92012c4530b66 0x7b41c281630152 0x116400280eb062a 0x13bc49280af024e) (w 0x19c16f84bd0d56 0x7439b84530b66 0xa43464005804a 0x7b40b180a90436))) (q (q (w 0x49c22c801901d6 0x13bc492821d015e 0xb7c23384bd0d56 0x6622985b300ce) (w 0x64430800b109d 0x9411a8455000a 0x151a002c00309e2 0x24403881ab0106)) (q (w 0x11e4229814104de 0x156400985b88017 0x7b4026851d00f2 0x2c013802d01d6) (w 0x1dfc41e883708f2 0x1af43558005106a 0x2401d8453097a 0xac001800d09e2)))) (q (q (q (w 0x7439040058066 0xe4a005c0050056 0x2c3ac83cf15ca 0x261c3b0875d0e8a) (w 0x1d5401d823508aa 0x6c42dc400b800a 0x1342f380790ab2 0x9c01680eb03da)) (q (w 0x243a787450016 0x1af43b0802b0ece 0x14001803b097a 0x2e01b8178800b) (w 0x292006c30f0319 0x3a40c081430326 0x1fec43181df0006 0x3422985b3020a))) (q (q (w 0xac0178077094e 0x50a009c009000a 0xc400689fb0202 0x1400984a70aa2) (w 0x23442d400d8012 0x12f4355887d109a 0x21bc0cf80468027 0x21844278841034a)) (q (w 0x12f43558013015e 0x7c018800b0062 0x140048003001a 0x47c02f40058056) (w 0x2f52006c005001e 0x2dbc15d800d0222 0x2a006c005029a 0x14006800900fa))))) (q (q (q (q (w 0x7940468ba88017 0x12f4355800b17aa 0x340a6800900fa 0x1d140b54005800a) (w 0x1600280098eba 0x141eb400b85ba 0x4e00282fc801b 0x8a00cc0670035)) (q (w 0x3b43b3401b800a 0x7626f874b0eb6 0x2e0200fc11d08a5 0xa011cc450102) (w 0x23fa00fc005003e 0x2e044a788630396 0x30ca012c75b0ff6 0x9e4a3848f00ce))) (q (q (w 0x25dc33f88a913d1 0x21b457f876312ae 0xe1405540298f26 0xc5c587f50042) (w 0xc00280288043 0x8f46228c588053 0x840e5802704d6 0x40c00180cd004a)) (q (w 0x84049875a8043 0x1400981030052 0x8600584250972 0x72c5f0837d0205) (w 0x1f5c3e987c517ca 0x843df87cb02aa 0x8600580050006 0x21743c48961031d)))) (q (q (q (w 0xc066802300de 0x8e0098103000a 0x1d8c3b383f7115d 0x963a789190eb6) (w 0x128c0a883530d7d 0x1f5c4ae87d30ede 0x9401187bf0f96 0xdc29180130206)) (q (w 0x1400180210616 0xe440340218016 0x1a41f040238fea 0x57c15d8bf704f2) (w 0x2641c2819706aa 0x9ec2e786510d7a 0x40c066800300ce 0x9ac37880268053))) (q (q (w 0x13c400180230052 0x840098103019a 0x9e441940238016 0x33401189611702) (w 0x2c00981030006 0x1d3c48c801c8047 0x8400981030046 0x4bc37240238016)) (q (w 0xf0c00181c70392 0x1400184df09fe 0x8c3a587bf0f8a 0xf5c01080150042) (w 0x24bc0f74015800a 0x33400280030bde 0x1db43e6816a8043 0x201c0af81be8047)))))) (q (q (q (q (q (w 0x143fe87bf0ff6 0x9e00580030972 0x311447f8021002d 0xc0e588750f36) (w 0x4c0818bc7019a 0xc013800b0972 0x1f3405687d6802f 0x12e401380170eda)) (q (w 0x3d200bc00b0006 0x2c0028017004a 0x141eb80010006 0x40c066801e8003) (w 0x7e3df80178026 0xc3eb82431079 0x6c1ae8477000a 0x186c0c388328043))) (q (q (w 0x33411e829d0032 0x10ac11d401989be 0x1f145f2895d0862 0x8400c87cb0f92) (w 0x6c00180130206 0x72418986fe8033 0xdec03f4021838e 0x186447f86ff00b2)) (q (w 0x1f5c62280cd0042 0x6f45c0402189be 0x186c4a2892508be 0x137c11e829d0c2a) (w 0x4c08180210046 0x54001801f0032 0x40a00ac0010036 0x1d3c48c801d0026)))) (q (q (q (w 0xf5c000801b002a 0x1aec4aa4001800a 0xe141788b6f12fe 0x10dc5b481150daa) (w 0x1a3c0078035089a 0x245c0a687fb07ee 0x40028c0f0016 0x111c45f8228801f)) (q (w 0x1c07e819c802b 0x142d4867708f6 0x334001815f0946 0x1dd43fe800f17aa) (w 0x2c48b814d0972 0x1e00081390442 0x2f14246832106dd 0xae430383f31332))) (q (q (w 0x28d411480150b0a 0x72c42e8b81113a 0x334003812b047a 0x534368868f00f6) (w 0x4e4110800b122e 0x6da003c0030002 0x31c15d85b30022 0x542c386c3019e)) (q (w 0xfdc0af84a31892 0x1d3c3ad89190396 0x4e411080070e8a 0x1ec001800b122e) (w 0x40a686d10d1e 0x5dc3e24001801a 0x5f4218400797ca 0x1f2c0018be50f8a))))) (q (q (q (w 0x140aa895d0206 0x1dba007c00b002e 0x14ec2968647101e 0x1b941a987d3087a) (w 0x13c310858b0862 0x40c4ae800f006e 0x1efc3e587d702aa 0x1400b876d0f9a)) (q (w 0x2b62007c00b0006 0x180430586470962 0x1f4c21e83530bae 0xb842f18621000e) (w 0x19a400981030e52 0x1f2402784b50dca 0x1efc3e587d10fae 0x1400b876d0f9a))) (q (q (w 0x3c00580010006 0x1d3c00280d28003 0x43ad87671232 0x374000c00d0016) (w 0x57c0ce822a800f 0x1fec1fb8b83071e 0x2c48b87750ffa 0x12f4328892f019a)) (q (w 0x2f540a686d10006 0xe0028001000e 0x4ac3c4885d02d5 0xf5c00480010006) (w 0xe3bd8001800a 0x5aa000c81b0001 0x10006 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h51 h55 h59 h61 h62 h79 h95 h96 h112 h123 h125 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u115 := (R u51 Z2594 51)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4074 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1268,Z2236,Z3572⟩,⟨⟨(R Z401 u70 70),Z4163,(R Z401 u70 70),(R Z401 u70 70)⟩,(R u30 Z1620 30),(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),Z1880,Z2897,(R Z3919 u79 79)⟩,⟨Z1023,(R Z2058 u112 112),(R u63 Z3235 63),Z3995⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4094,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1344,(R Z2274 u112 112),Z3632⟩,⟨(R u65 Z441 65),(R u98 Z1730 98),Z2647,Z3828⟩,⟨Z782,(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),(R (R Z3940 u14 14) u79 79)⟩,⟨(R u82 Z1103 82),Z2103,Z3323,Z4018⟩⟩,⟨⟨⟨Z159,(R Z4115 u112 112),Z159,Z159⟩,Z1413,Z2331,Z3688⟩,⟨Z522,(R u51 Z1766 51),(R (R Z2722 u55 55) u61 61),Z3863⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1984 u55 55),(R u126 Z3004 126),(R Z3958 u14 14)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3427,Z4036⟩⟩,⟨⟨⟨Z317,(R Z4136 u112 112),Z317,Z317⟩,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R u63 Z2398 63),Z3739⟩,⟨(R Z560 u79 79),(R u98 Z1827 98),Z2782,Z3899⟩,⟨(R u51 Z936 51),Z2020,(R Z3093 u59 59),(R Z3976 u79 79)⟩,⟨Z1227,(R Z2195 u59 59),Z3496,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1285,Z2245,Z3578⟩,⟨(R Z405 u70 70),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3801⟩,⟨(R (R Z720 u77 77) u94 94),Z1888,(R (R Z2906 u119 119) u128 128),Z3924⟩,⟨Z1051,Z2067,(R u63 Z3269 63),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4098,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1366 u59 59),(R u13 Z2283 13),Z3639⟩,⟨(R Z455 u77 77),(R u98 Z1736 98),Z2664,Z3835⟩,⟨Z786,(R u98 Z1937 98),(R u123 Z2952 123),(R Z3944 u14 14)⟩,⟨Z1129,Z2114,Z3328,Z4022⟩⟩,⟨⟨⟨Z184,Z4120,Z184,Z184⟩,Z1428,(R u126 Z2363 126),Z3704⟩,⟨Z529,Z1790,Z2733,Z3875⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3050 123) 127),(R Z3963 u79 79)⟩,⟨Z1190,(R u98 Z2157 98),Z3446,Z4040⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4143,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u63 Z1557 63),Z2446,Z3758⟩,⟨Z565,(R u98 Z1837 98),(R u126 Z2793 126),(R Z3903 u96 96)⟩,⟨Z949,Z2028,(R u123 Z3100 123),Z3981⟩,⟨(R Z1233 u96 96),(R u123 Z2210 123),Z3524,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4083,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1322 82),Z2257,Z3601⟩,⟨(R u13 (R u1 Z417 1) 13),(R u98 (R u65 Z1689 65) 98),(R u51 Z2597 51),Z3808⟩,⟨(R u13 Z725 13),Z1898,(R Z2911 u128 128),Z3929⟩,⟨Z1063,Z2080,(R u63 Z3273 63),Z4008⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1381,Z2307,Z3661⟩,⟨Z492,(R u98 Z1742 98),Z2692,Z3847⟩,⟨Z814,(R Z1955 u70 70),Z2965,(R Z3949 u14 14)⟩,⟨Z1141,(R u34 Z2122 34),Z3337,Z4026⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4125,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1446 u96 96),(R u126 Z2375 126),Z3719⟩,⟨Z533,(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125),Z3883⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3063 123) 127),(R Z3967 u79 79)⟩,⟨(R (R Z1205 u20 20) u22 22),Z2166,Z3464,Z4045⟩⟩,⟨⟨⟨Z332,Z4147,Z332,Z332⟩,(R u63 Z1566 63),Z2458,Z3764⟩,⟨Z613,Z1852,Z2859,Z3907⟩,⟨(R Z967 u115 115),Z2034,(R Z3123 u128 128),Z3985⟩,⟨Z1248,Z2224,Z3540,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4087,Z88,Z88⟩,(R u82 Z1334 82),Z2269,Z3617⟩,⟨(R u13 (R u1 Z424 1) 13),(R u34 Z1719 34),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3816⟩,⟨(R u13 Z736 13),(R u34 Z1906 34),Z2932,Z3935⟩,⟨Z1070,Z2091,Z3319,Z4012⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4110,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1394,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3682⟩,⟨Z512,(R u51 Z1754 51),Z2700,Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),Z1965,(R u126 Z2992 126),(R Z3953 u14 14)⟩,⟨(R Z1155 u55 55),(R u34 Z2134 34),Z3385,Z4031⟩⟩,⟨⟨⟨Z300,Z4130,Z300,Z300⟩,(R u30 (R u13 Z1455 13) 30),(R u63 Z2390 63),Z3725⟩,⟨Z542,(R u34 Z1811 34),Z2756,Z3895⟩,⟨(R u82 (R Z916 u66 66) 82),Z2016,Z3086,(R Z3971 u79 79)⟩,⟨Z1214,Z2179,Z3489,(R Z4050 u96 96)⟩⟩,⟨⟨⟨Z345,Z4158,Z345,Z345⟩,(R u63 Z1572 63),(R u51 Z2499 51),Z3784⟩,⟨Z617,Z1866,(R Z2880 u55 55),Z3913⟩,⟨(R u82 Z1007 82),Z2044,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z3989⟩,⟨(R Z1260 u26 26),Z2230,Z3547,(R Z4069 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4075 u96 96),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1273,Z2240,Z3574⟩,⟨⟨(R Z402 u70 70),Z4165,(R Z402 u70 70),(R Z402 u70 70)⟩,Z1623,(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨Z710,Z1881,Z2898,Z3920⟩,⟨Z1038,(R Z2059 u112 112),(R u63 Z3236 63),Z3996⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4095,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1349,(R Z2275 u112 112),Z3633⟩,⟨(R u65 Z446 65),(R u98 Z1731 98),(R u51 Z2652 51),Z3829⟩,⟨Z783,(R u34 Z1922 34),(R u123 Z2941 123),(R Z3941 u14 14)⟩,⟨(R u82 Z1109 82),Z2109,Z3324,(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z172,Z4116,Z172,Z172⟩,(R (R Z1418 u20 20) u26 26),(R (R Z2354 u14 14) u62 62),Z3689⟩,⟨Z524,Z1768,(R (R Z2724 u55 55) u61 61),Z3864⟩,⟨(R u82 (R u65 Z862 65) 82),Z1985,(R u126 Z3010 126),(R Z3959 u14 14)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3432,Z4037⟩⟩,⟨⟨⟨Z318,(R Z4137 u112 112),Z318,Z318⟩,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u63 Z2399 63),Z3745⟩,⟨(R Z561 u79 79),(R u98 Z1828 98),Z2783,Z3900⟩,⟨(R u51 Z937 51),Z2021,(R Z3094 u59 59),(R Z3977 u79 79)⟩,⟨(R Z1229 u96 96),(R Z2196 u59 59),Z3500,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1286,Z2247,Z3579⟩,⟨Z406,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3803⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z1892,(R (R Z2907 u119 119) u128 128),(R Z3925 u96 96)⟩,⟨Z1053,Z2070,(R u63 Z3270 63),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1367 u59 59),(R u13 Z2285 13),Z3641⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),(R u98 Z1737 98),(R Z2673 u20 20),Z3837⟩,⟨Z787,(R u98 Z1942 98),(R u123 Z2953 123),(R Z3945 u14 14)⟩,⟨Z1130,Z2115,Z3331,Z4023⟩⟩,⟨⟨⟨Z185,Z4121,Z185,Z185⟩,Z1436,Z2364,Z3706⟩,⟨Z530,(R Z1796 u115 115),Z2736,Z3880⟩,⟨(R u82 Z903 82),(R Z2006 u111 111),(R u127 (R u123 Z3051 123) 127),(R Z3964 u79 79)⟩,⟨Z1191,(R u98 Z2158 98),Z3460,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4144,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u63 Z1560 63),Z2450,Z3760⟩,⟨Z588,(R u98 Z1838 98),(R u126 Z2794 126),Z3904⟩,⟨Z951,Z2029,(R u123 Z3105 123),Z3982⟩,⟨(R Z1234 u96 96),(R u123 Z2212 123),Z3536,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1323 82),Z2258,Z3613⟩,⟨(R u1 Z420 1),(R u98 (R u65 Z1692 65) 98),(R u51 Z2598 51),Z3809⟩,⟨(R u13 Z726 13),Z1900,Z2912,Z3930⟩,⟨Z1064,Z2083,(R u63 Z3274 63),Z4009⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4105 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u123 Z1382 123),(R (R Z2323 u111 111) u125 125),Z3665⟩,⟨Z497,(R u98 (R Z1745 u66 66) 98),(R Z2694 u115 115),Z3848⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1958,Z2968,(R Z3950 u14 14)⟩,⟨(R Z1151 u55 55),(R u34 Z2125 34),Z3339,Z4027⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4126,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1447,(R Z2377 u112 112),Z3721⟩,⟨Z534,(R u34 Z1801 34),(R Z2751 u125 125),Z3884⟩,⟨(R u82 Z910 82),Z2011,(R u123 (R Z3068 u115 115) 123),(R Z3968 u79 79)⟩,⟨(R (R Z1208 u20 20) u22 22),Z2170,Z3465,Z4046⟩⟩,⟨⟨⟨Z333,Z4148,Z333,Z333⟩,(R u63 Z1568 63),Z2459,Z3765⟩,⟨Z614,Z1854,Z2871,Z3908⟩,⟨(R u82 Z997 82),Z2040,(R u126 Z3220 126),Z3986⟩,⟨Z1251,Z2226,Z3542,(R Z4066 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4089,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1337 u94 94),(R Z2270 u112 112),Z3618⟩,⟨(R u1 Z426 1),(R u34 Z1720 34),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3817⟩,⟨(R u13 Z738 13),(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),Z3936⟩,⟨Z1071,Z2094,Z3320,Z4013⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4111,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1400,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3683⟩,⟨Z516,(R u51 Z1763 51),Z2707,Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1979 u55 55),(R u126 Z2997 126),(R Z3954 u14 14)⟩,⟨Z1158,(R u34 Z2135 34),Z3412,Z4032⟩⟩,⟨⟨⟨Z308,Z4131,Z308,Z308⟩,(R u13 Z1464 13),(R u63 Z2392 63),Z3726⟩,⟨Z546,(R u34 Z1812 34),(R (R Z2778 u22 22) u62 62),(R Z3896 u14 14)⟩,⟨Z917,Z2017,Z3087,(R (R Z3972 u79 79) u112 112)⟩,⟨Z1215,Z2185,Z3491,Z4051⟩⟩,⟨⟨⟨Z353,Z4159,Z353,Z353⟩,(R u63 Z1573 63),Z2513,Z3786⟩,⟨(R u13 Z630 13),(R Z1874 u5 5),(R Z2881 u55 55),Z3914⟩,⟨(R u82 Z1008 82),Z2047,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z3990⟩,⟨Z1262,Z2231,Z3553,(R (R Z4070 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4076 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1274,Z2241,Z3575⟩,⟨(R Z403 u70 70),Z1631,(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z1886,Z2901,Z3922⟩,⟨(R (R Z1044 u5 5) u22 22),Z2064,(R u63 Z3246 63),Z3997⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4096,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1363 u59 59),Z2276,Z3635⟩,⟨(R u65 Z447 65),(R u98 Z1732 98),(R u51 Z2653 51),Z3830⟩,⟨Z784,(R u98 Z1932 98),(R u123 Z2942 123),(R Z3942 u14 14)⟩,⟨(R u82 Z1115 82),Z2111,Z3325,Z4020⟩⟩,⟨⟨⟨Z175,Z4117,Z175,Z175⟩,(R (R Z1420 u20 20) u26 26),(R u126 Z2361 126),Z3691⟩,⟨Z525,Z1777,(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨(R u82 (R u65 Z864 65) 82),Z1988,Z3015,(R Z3961 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3437,Z4038⟩⟩,⟨⟨⟨Z319,(R Z4138 u112 112),Z319,Z319⟩,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u63 Z2401 63),Z3749⟩,⟨(R Z563 u79 79),(R u98 Z1829 98),(R u126 Z2787 126),Z3901⟩,⟨(R Z938 u20 20),Z2025,(R Z3096 u59 59),(R Z3978 u79 79)⟩,⟨(R Z1230 u96 96),(R u123 Z2199 123),Z3517,(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4081,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1287,Z2252,Z3582⟩,⟨(R u13 (R u1 Z411 1) 13),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3805⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z1893,(R (R Z2909 u119 119) u128 128),Z3926⟩,⟨Z1057,Z2076,(R u63 Z3271 63),Z4003⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u123 Z1371 123),(R u13 Z2294 13),Z3644⟩,⟨Z486,(R u98 Z1739 98),Z2690,Z3840⟩,⟨Z796,(R u98 Z1943 98),(R u123 Z2954 123),(R (R Z3946 u14 14) u96 96)⟩,⟨Z1132,Z2117,Z3333,Z4024⟩⟩,⟨⟨⟨Z187,Z4122,Z187,Z187⟩,Z1440,(R u126 Z2365 126),Z3716⟩,⟨Z531,(R Z1798 u115 115),(R (R Z2747 u119 119) u125 125),Z3881⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),(R Z3965 u79 79)⟩,⟨Z1192,(R u98 Z2160 98),Z3462,Z4042⟩⟩,⟨⟨⟨Z329,Z4145,Z329,Z329⟩,(R u63 Z1562 63),Z2453,Z3762⟩,⟨Z590,(R u98 Z1839 98),Z2795,Z3905⟩,⟨Z960,Z2031,Z3111,Z3983⟩,⟨Z1235,(R Z2218 u111 111),Z3538,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4085 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1328 82),Z2259,Z3614⟩,⟨(R u1 Z421 1),(R u98 (R u65 Z1694 65) 98),(R u51 Z2604 51),Z3810⟩,⟨Z729,Z1901,Z2921,(R Z3931 u112 112)⟩,⟨Z1065,Z2086,Z3317,Z4010⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4106,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u123 Z1383 123),(R (R Z2324 u77 77) u111 111),Z3670⟩,⟨Z498,Z1746,(R Z2695 u115 115),Z3849⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1959,(R (R Z2990 u26 26) u62 62),(R Z3951 u14 14)⟩,⟨(R Z1153 u55 55),(R u34 Z2128 34),Z3341,Z4029⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4128,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u30 Z1452 30),(R u63 Z2385 63),Z3722⟩,⟨Z536,(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),Z3885⟩,⟨(R u82 Z912 82),Z2013,Z3071,(R Z3969 u79 79)⟩,⟨Z1211,Z2172,Z3467,Z4047⟩⟩,⟨⟨⟨Z336,Z4149,Z336,Z336⟩,(R u63 Z1569 63),Z2460,Z3773⟩,⟨Z615,Z1855,Z2872,(R Z3909 u112 112)⟩,⟨(R u82 Z998 82),Z2041,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z3987 u96 96)⟩,⟨Z1254,Z2228,Z3543,(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4090,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1341,(R Z2271 u112 112),Z3619⟩,⟨(R u65 Z434 65),(R u34 Z1723 34),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3823⟩,⟨Z749,(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),Z3937⟩,⟨Z1072,Z2096,Z3321,Z4014⟩⟩,⟨⟨⟨Z139,Z4112,Z139,Z139⟩,Z1401,Z2329,Z3684⟩,⟨Z518,Z1764,Z2719,Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1982 u55 55),(R u126 Z2998 126),(R Z3956 u14 14)⟩,⟨Z1167,(R u34 Z2137 34),Z3422,Z4034⟩⟩,⟨⟨⟨Z309,(R Z4133 u112 112),Z309,Z309⟩,(R (R (R Z1494 u77 77) u94 94) u95 95),(R u63 Z2394 63),Z3733⟩,⟨Z547,(R u34 Z1813 34),(R (R Z2779 u22 22) u62 62),(R Z3897 u79 79)⟩,⟨Z934,Z2018,Z3091,(R Z3973 u79 79)⟩,⟨Z1218,(R Z2191 u59 59),Z3493,Z4052⟩⟩,⟨⟨⟨Z399,Z4160,Z399,Z399⟩,(R u30 Z1617 30),(R Z2537 u115 115),Z3787⟩,⟨(R u13 Z631 13),(R Z1875 u5 5),(R Z2883 u55 55),Z3915⟩,⟨(R u82 Z1009 82),Z2053,(R u126 (R (R Z3228 u94 94) u125 125) 126),Z3992⟩,⟨Z1264,Z2233,Z3559,(R Z4071 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4077 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1280,Z2242,Z3577⟩,⟨Z404,Z1659,(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨(R (R Z719 u70 70) u77 77),Z1887,Z2904,Z3923⟩,⟨(R (R Z1048 u5 5) u22 22),Z2065,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z3998⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4097,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1364 u59 59),Z2281,Z3637⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),(R u51 Z2655 51),Z3831⟩,⟨Z785,(R u98 Z1936 98),Z2948,(R Z3943 u14 14)⟩,⟨(R (R Z1126 u70 70) u94 94),Z2112,Z3327,Z4021⟩⟩,⟨⟨⟨Z176,Z4119,Z176,Z176⟩,Z1423,Z2362,Z3703⟩,⟨Z528,Z1779,Z2732,Z3868⟩,⟨(R u82 (R u65 Z866 65) 82),Z1997,(R u127 (R u123 Z3045 123) 127),(R Z3962 u79 79)⟩,⟨Z1182,(R u98 Z2154 98),Z3439,Z4039⟩⟩,⟨⟨⟨Z320,(R Z4139 u112 112),Z320,Z320⟩,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u63 Z2402 63),Z3756⟩,⟨(R Z564 u79 79),(R u98 Z1836 98),(R u126 Z2788 126),Z3902⟩,⟨Z948,Z2026,(R u123 Z3099 123),(R Z3979 u79 79)⟩,⟨(R Z1232 u96 96),(R u123 Z2204 123),Z3522,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1316 82),Z2253,Z3586⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨(R (R Z723 u70 70) u94 94),Z1894,(R (R Z2910 u119 119) u128 128),Z3928⟩,⟨Z1058,Z2077,(R u63 Z3272 63),Z4007⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4103,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u123 Z1376 123),(R Z2297 u61 61),Z3649⟩,⟨Z488,(R u98 Z1740 98),Z2691,Z3842⟩,⟨Z797,(R u98 Z1948 98),(R Z2963 u125 125),(R Z3948 u14 14)⟩,⟨Z1135,(R u34 Z2119 34),Z3335,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4124 u112 112),(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1442 u96 96),(R u126 Z2374 126),Z3718⟩,⟨Z532,Z1799,(R (R Z2748 u119 119) u125 125),Z3882⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3057 123) 127),(R (R Z3966 u79 79) u96 96)⟩,⟨Z1202,(R u98 Z2163 98),Z3463,Z4043⟩⟩,⟨⟨⟨Z330,Z4146,Z330,Z330⟩,(R u63 Z1563 63),Z2456,Z3763⟩,⟨Z612,Z1850,Z2802,Z3906⟩,⟨(R Z965 u115 115),Z2033,Z3112,Z3984⟩,⟨Z1247,Z2223,Z3539,Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4086 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1329 82),Z2265,Z3616⟩,⟨(R u13 (R u1 Z423 1) 13),(R u98 (R u65 Z1695 65) 98),(R u51 Z2610 51),Z3813⟩,⟨(R u13 Z735 13),Z1903,Z2922,Z3932⟩,⟨Z1069,Z2089,Z3318,Z4011⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4109,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1388 u95 95),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3680⟩,⟨(R Z510 u66 66),(R u51 Z1752 51),(R Z2697 u115 115),Z3854⟩,⟨Z830,Z1962,(R (R Z2991 u26 26) u62 62),(R (R Z3952 u14 14) u112 112)⟩,⟨(R Z1154 u55 55),(R u34 Z2131 34),Z3384,Z4030⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4129,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u30 (R u13 Z1453 13) 30),(R u63 Z2388 63),Z3724⟩,⟨Z541,(R u34 Z1810 34),Z2753,Z3886⟩,⟨(R u82 Z914 82),Z2014,Z3085,(R Z3970 u79 79)⟩,⟨Z1212,Z2174,Z3488,Z4048⟩⟩,⟨⟨⟨Z342,Z4150,Z342,Z342⟩,(R u63 Z1571 63),Z2488,Z3774⟩,⟨Z616,Z1860,Z2878,Z3910⟩,⟨(R u82 Z1000 82),Z2043,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z3988 u96 96)⟩,⟨(R Z1256 u26 26),Z2229,Z3546,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4093,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1343,(R Z2272 u112 112),Z3620⟩,⟨(R u65 Z440 65),(R u34 (R Z1729 u2 2) 34),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3826⟩,⟨Z777,(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),Z3938⟩,⟨Z1074,Z2102,Z3322,Z4017⟩⟩,⟨⟨⟨Z146,Z4114,Z146,Z146⟩,Z1404,Z2330,Z3686⟩,⟨Z519,(R u51 Z1765 51),(R (R Z2721 u55 55) u61 61),Z3862⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1983 u55 55),(R u126 Z3003 126),(R Z3957 u14 14)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3424,(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z310,(R Z4134 u112 112),Z310,Z310⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 Z2396 63),Z3735⟩,⟨Z548,(R u98 Z1826 98),(R u126 Z2781 126),Z3898⟩,⟨(R u51 Z935 51),Z2019,(R Z3092 u59 59),(R Z3974 u79 79)⟩,⟨Z1224,(R Z2193 u59 59),Z3495,Z4053⟩⟩,⟨⟨⟨(R Z400 u70 70),Z4162,(R Z400 u70 70),(R Z400 u70 70)⟩,(R u30 Z1618 30),(R Z2538 u115 115),Z3789⟩,⟨(R u13 Z634 13),(R Z1877 u5 5),(R Z2884 u55 55),Z3916⟩,⟨Z1021,Z2056,(R (R u126 (R Z3229 u94 94) 126) u128 128),Z3993⟩,⟨Z1267,Z2235,Z3560,(R Z4072 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
