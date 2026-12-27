import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2577777 : Store4 := (node (node (node (node (node (lf 155655) (lf 66524816023605) (lf 1974385) (lf 16241361010)) (node (lf 7674638256168252850316) (lf 1745101) (lf 3178789) (lf 7674638256168252850316)) (node (lf 121508719763613) (lf 132505178579089) (lf 10469769244) (lf 121508719763613)) (node (lf 102816082649227) (lf 14832730268) (lf 133053390143546) (lf 102816082649227))) (node (node (lf 13355901063) (lf 103916399648939) (lf 63228495937586) (lf 13355901063)) (node (lf 10182981059645553156114) (lf 15638077641) (lf 3162467) (lf 10182981059645553156114)) (node (lf 18144022437905) (lf 14295916693) (lf 827422) (lf 18144022437905)) (node (lf 96768768688270) (lf 127558852821190) (lf 1597530) (lf 96768768688270))) (node (node (lf 11476885643) (lf 68723570860077) (lf 136905641320661) (lf 11476885643)) (node (lf 819738705199775878) (lf 15906480331) (lf 113259361976336) (lf 819738705199775878)) (node (lf 106113677861009) (lf 118761350283414) (lf 13087653934) (lf 106113677861009)) (node (lf 16174686353) (lf 16175145161) (lf 133054732320846) (lf 16174686353))) (node (node (lf 113809185431691) (lf 106115490054304) (lf 16846315707) (lf 113809185431691)) (node (lf 7969822190145161560200) (lf 936862535504150670) (lf 113259898847256) (lf 7969822190145161560200)) (node (lf 127005875364007) (lf 1117012018828214424) (lf 12214599734) (lf 127005875364007)) (node (lf 30790016974886) (lf 68727060930667) (lf 15704342629) (lf 30790016974886)))) (node (node (node (lf 1597575) (lf 136902151184567) (lf 132507057856689) (lf 1597575)) (node (lf 3422724115) (lf 13490512007) (lf 3326245) (lf 3422724115)) (node (lf 8117414157133615939724) (lf 1080978823225868432) (lf 133051376877596) (lf 8117414157133615939724)) (node (lf 102266259726474) (lf 53332488618016) (lf 113262583201856) (lf 102266259726474))) (node (node (lf 10268844169) (lf 138001260109995) (lf 134706483716275) (lf 10268844169)) (node (lf 116558702747794) (lf 58829979639883) (lf 3285391) (lf 116558702747794)) (node (lf 53328528793617) (lf 14832803989) (lf 16241279006) (lf 53328528793617)) (node (lf 35737416622125) (lf 127008761233574) (lf 15705071722) (lf 35737416622125))) (node (node (lf 86321394720907) (lf 68723839311901) (lf 66528238960728) (lf 86321394720907)) (node (lf 3246879176145877778440) (lf 14027432077) (lf 128652524994576) (lf 3246879176145877778440)) (node (lf 352291) (lf 66526963769429) (lf 11677769774) (lf 352291)) (node (lf 63225878470707) (lf 130307900334251) (lf 15435874394) (lf 63225878470707))) (node (node (lf 113811198697611) (lf 680003) (lf 68727262249020) (lf 113811198697611)) (node (lf 50031738724379) (lf 1712209) (lf 128653061865496) (lf 50031738724379)) (node (lf 1450151) (lf 50583642390554) (lf 133053121708086) (lf 1450151)) (node (lf 101717107957911) (lf 15906717900) (lf 131956831289446) (lf 101717107957911)))) (node (node (node (lf 106662426919046) (lf 12953526425) (lf 132506990739632) (lf 106662426919046)) (node (lf 14161191059) (lf 15503777927) (lf 3350935) (lf 14161191059)) (node (lf 17594266632206) (lf 14295916691) (lf 11677319198) (lf 17594266632206)) (node (lf 3288703019) (lf 133606435250403) (lf 128655746220096) (lf 3288703019))) (node (node (lf 2885804043) (lf 1126003273486450842) (lf 133605898215603) (lf 2885804043)) (node (lf 30238650327047) (lf 129206509461643) (lf 83572547584016) (lf 30238650327047)) (node (lf 53330676293661) (lf 14564352151) (lf 13825064995) (lf 53330676293661)) (node (lf 12953460911) (lf 13282160193960349040712) (lf 1015875) (lf 12953460911))) (node (node (lf 1171471) (lf 1581121) (lf 136905641238745) (lf 1171471)) (node (lf 119309428007063) (lf 8707854109071898132620) (lf 9664692240) (lf 119309428007063)) (node (lf 1368103) (lf 66526963769369) (lf 133052584837166) (lf 1368103)) (node (lf 133603213631667) (lf 129207851638955) (lf 16643981402) (lf 133603213631667))) (node (node (lf 927837190414786698) (lf 1728707) (lf 2048222) (lf 927837190414786698)) (node (lf 102814874558611) (lf 53331750412305) (lf 10201563160) (lf 102814874558611)) (node (lf 1515697) (lf 68725987057755) (lf 13087752250) (lf 1515697)) (node (lf 828762948696850582) (lf 925775) (lf 131957099724906) (lf 828762948696850582)))) (node (node (node (lf 10134610055) (lf 1531963) (lf 1990771) (lf 10134610055)) (node (lf 12013756563) (lf 14027399367) (lf 3293509) (lf 12013756563)) (node (lf 18144022470681) (lf 7852433429) (lf 1597470) (lf 18144022470681)) (node (lf 97318524510375) (lf 827491) (lf 12885917760) (lf 97318524510375))) (node (node (lf 13624254603) (lf 35738222026805) (lf 1099011914909499570) (lf 13624254603)) (node (lf 10268893319) (lf 1679437) (lf 100065222246416) (lf 10268893319)) (node (lf 53330676293649) (lf 14161600663) (lf 100067235512366) (lf 53330676293649)) (node (lf 132504104607919) (lf 136904835915977) (lf 13825253454) (lf 132504104607919))) (node (node (lf 43433863553039) (lf 35737886392352) (lf 136905573990584) (lf 43433863553039)) (node (lf 7969714099905612644488) (lf 114912858267791) (lf 100065759117336) (lf 7969714099905612644488)) (node (lf 15503581351) (lf 14564270233) (lf 105565330604086) (lf 15503581351)) (node (lf 133053122240658) (lf 1062978719843958954) (lf 16107044960) (lf 133053122240658))) (node (node (lf 114909770817677) (lf 1679555) (lf 3326211) (lf 114909770817677)) (node (lf 102264984453258) (lf 114912858316945) (lf 105563585773596) (lf 102264984453258)) (node (lf 1908873) (lf 68725987057741) (lf 12483076154) (lf 1908873)) (node (lf 35737953558553) (lf 876591) (lf 133057014022256) (lf 35737953558553))))) (node (node (node (node (lf 9518817198302440800262) (lf 66524816023577) (lf 7584194641) (lf 16644014200)) (node (lf 7674638256168252850312) (lf 116561924391106) (lf 3195173) (lf 7674638256168252850312)) (node (lf 121508719730837) (lf 132505178546321) (lf 126454307012636) (lf 121508719730837)) (node (lf 129205167055019) (lf 1827023) (lf 136351925076026) (lf 129205167055019))) (node (node (lf 13356032135) (lf 138001394393267) (lf 138005152948435) (lf 13356032135)) (node (lf 86321931657363) (lf 15638143177) (lf 3211625) (lf 86321931657363)) (node (lf 35736342749209) (lf 14832836821) (lf 15435874334) (lf 35736342749209)) (node (lf 96768768655502) (lf 127558852821158) (lf 786499) (lf 96768768655502))) (node (node (lf 13624369291) (lf 68723570860061) (lf 16443654356) (lf 13624369291)) (node (lf 1253401) (lf 13758980237) (lf 9664413712) (lf 1253401)) (node (lf 88521156264080) (lf 122060287819926) (lf 113261375242286) (lf 88521156264080)) (node (lf 132504104607889) (lf 1925227) (lf 136353267253326) (lf 132504104607889))) (node (node (lf 96216999387271) (lf 106115489988768) (lf 16846250171) (lf 96216999387271)) (node (lf 1269787) (lf 999913480378728590) (lf 10201284632) (lf 1269787)) (node (lf 127005338427527) (lf 51133398278171) (lf 126456051843126) (lf 127005338427527)) (node (lf 30790016974870) (lf 110016382146554406048989228) (lf 16107044965) (lf 30790016974870)))) (node (node (node (lf 1204363) (lf 12416639129) (lf 132507057660081) (lf 1204363)) (node (lf 10134659219) (lf 15503843527) (lf 3162407) (lf 10134659219)) (node (lf 8117414155484147122316) (lf 1728595) (lf 136349911810076) (lf 8117414155484147122316)) (node (lf 128655344124075) (lf 53332220182560) (lf 12885639232) (lf 128655344124075))) (node (node (lf 110511187435657) (lf 138001260044443) (lf 134706483585203) (lf 110511187435657)) (node (lf 1237015) (lf 129206509478091) (lf 3252619) (lf 1237015)) (node (lf 53330676293663) (lf 16443416725) (lf 16643981342) (lf 53330676293663)) (node (lf 35737416622097) (lf 1908841) (lf 16107724912) (lf 35737416622097))) (node (node (lf 112710479093899) (lf 106115557187741) (lf 66528238960696) (lf 112710479093899)) (node (lf 84122774184073) (lf 15906611405) (lf 131951059927056) (lf 84122774184073)) (node (lf 417827) (lf 53332287332377) (lf 126455514972206) (lf 417827)) (node (lf 92484965266054652776169490) (lf 138004616011947) (lf 15704342618) (lf 92484965266054652776169490))) (node (node (lf 113811198697607) (lf 811075) (lf 68727262117948) (lf 113811198697607)) (node (lf 50029859659795) (lf 53331750412365) (lf 131951596797976) (lf 50029859659795)) (node (lf 1515687) (lf 1810525) (lf 136351656640566) (lf 1515687)) (node (lf 100617327796375) (lf 16108069068) (lf 133056342933606) (lf 100617327796375)))) (node (node (node (lf 2617319431) (lf 16711688377) (lf 132506990543024) (lf 2617319431)) (node (lf 10403111059) (lf 8486430125394151096454) (lf 3178821) (lf 10403111059)) (node (lf 17594266599438) (lf 133604958691475) (lf 12214255646) (lf 17594266599438)) (node (lf 7315365933) (lf 128658297348290) (lf 131954281152576) (lf 7315365933))) (node (node (lf 9597722763) (lf 1126003273486385306) (lf 1126034063570518226) (lf 9597722763)) (node (lf 100615582834835) (lf 1053955576194228418) (lf 85771570872336) (lf 100615582834835)) (node (lf 35736342700049) (lf 14967054535) (lf 15704342563) (lf 35736342700049)) (node (lf 11879702673) (lf 136905372803303) (lf 1597564) (lf 11879702673))) (node (node (lf 17043571204107) (lf 35738154893360) (lf 136905641107641) (lf 17043571204107)) (node (lf 119307280490633) (lf 1695823) (lf 85772107743256) (lf 119307280490633)) (node (lf 10847144907794593103878) (lf 16711885013) (lf 136351119769646) (lf 10847144907794593103878)) (node (lf 133602945163411) (lf 138004481532075) (lf 1015898) (lf 133602945163411))) (node (node (lf 927837190414786694) (lf 1859779) (lf 3162371) (lf 927837190414786694)) (node (lf 102814874558603) (lf 62128917192721) (lf 10469228572) (lf 102814874558603)) (node (lf 1908913) (lf 53332555816989) (lf 113262180548666) (lf 1908913)) (node (lf 101167352037526) (lf 925743) (lf 133056611369066) (lf 101167352037526)))) (node (node (node (lf 11208351879) (lf 32989308665882) (lf 64329148424243) (lf 11208351879)) (node (lf 14161240211) (lf 14564270279) (lf 3342661) (lf 14161240211)) (node (lf 18144022470673) (lf 14564368595) (lf 13825064990) (lf 18144022470673)) (node (lf 97318524510351) (lf 860261) (lf 13825065027) (lf 97318524510351))) (node (node (lf 10403045515) (lf 35738222026797) (lf 1126033512673722546) (lf 10403045515)) (node (lf 12282175639) (lf 7315529805) (lf 102264245534736) (lf 12282175639)) (node (lf 88521223381137) (lf 14966907031) (lf 102266258800686) (lf 88521223381137)) (node (lf 132503030849681) (lf 16712016103) (lf 126457662455886) (lf 132503030849681))) (node (node (lf 43432789794827) (lf 106115557171377) (lf 1121530463204868280) (lf 43432789794827)) (node (lf 7969822190145161576596) (lf 122609439694991) (lf 102264782405656) (lf 7969822190145161576596)) (node (lf 15503646887) (lf 16711884953) (lf 13087719478) (lf 15503646887)) (node (lf 133053390676114) (lf 1126029664986939562) (lf 16241279072) (lf 133053390676114))) (node (node (lf 114910844559497) (lf 1745091) (lf 3350935) (lf 114910844559497)) (node (lf 103914654638235) (lf 132505178595529) (lf 13087506460) (lf 103914654638235)) (node (lf 1044936280432230536) (lf 68725987057693) (lf 126456320278586) (lf 1044936280432230536)) (node (lf 66524816023607) (lf 843855) (lf 136355548954736) (lf 66524816023607))))) (node (node (node (node (lf 1138823) (lf 12953526455) (lf 7584194609) (lf 1138823)) (node (lf 7674638256168252833928) (lf 13893181639) (lf 3227941) (lf 7674638256168252833928)) (node (lf 8117288054694580748428) (lf 1080978823360118984) (lf 128653330300956) (lf 8117288054694580748428)) (node (lf 129204361715851) (lf 53332488683600) (lf 12483264570) (lf 129204361715851))) (node (node (lf 7305658333200028598407) (lf 138001394393259) (lf 138005152948403) (lf 7305658333200028598407)) (node (lf 117108525703317) (lf 8560262142083443769480) (lf 3244397) (lf 117108525703317)) (node (lf 53328528793625) (lf 16443449557) (lf 15704342558) (lf 53328528793625)) (node (lf 96218677297294) (lf 1044962122311188646) (lf 1597536) (lf 96218677297294))) (node (node (lf 13624500363) (lf 68723839311925) (lf 16645005524) (lf 13624500363)) (node (lf 48932092846103) (lf 14832771277) (lf 9664462864) (lf 48932092846103)) (node (lf 105563922038928) (lf 122059885166742) (lf 11677679662) (lf 105563922038928)) (node (lf 1466419) (lf 7315742795) (lf 13825441870) (lf 1466419))) (node (node (lf 113809185431687) (lf 106115221553312) (lf 138004951548090) (lf 113809185431687)) (node (lf 32437673631771) (lf 999913480378695822) (lf 10201333784) (lf 32437673631771)) (node (lf 127005875298439) (lf 50583642456138) (lf 128655075131446) (lf 127005875298439)) (node (lf 30790016876566) (lf 132507057873101) (lf 1015909) (lf 30790016876566)))) (node (node (node (lf 1597579) (lf 16711622839) (lf 132506789224625) (lf 1597579)) (node (lf 10403094675) (lf 13893165191) (lf 3244331) (lf 10403094675)) (node (lf 8117414157133615890572) (lf 63228026200147) (lf 10469998620) (lf 8117414157133615890572)) (node (lf 128654538793098) (lf 1859683) (lf 12885688384) (lf 128654538793098))) (node (node (lf 13490069641) (lf 846779546229620890) (lf 138005018599635) (lf 13490069641)) (node (lf 30238650343447) (lf 113813212455051) (lf 3187075) (lf 30238650343447)) (node (lf 53328528777241) (lf 14967054547) (lf 1015838) (lf 53328528777241)) (node (lf 62126769446959) (lf 66528037642343) (lf 16241942642) (lf 62126769446959))) (node (node (lf 112710479126669) (lf 12886450362) (lf 66528238829624) (lf 112710479126669)) (node (lf 119307280507029) (lf 14832738445) (lf 133050571571216) (lf 119307280507029)) (node (lf 811043) (lf 66526963769417) (lf 128654538260526) (lf 811043)) (node (lf 92487031319405306755432466) (lf 138004481728715) (lf 16107044954) (lf 92487031319405306755432466))) (node (node (lf 783705509597364358) (lf 1630403) (lf 68726725247036) (lf 783705509597364358)) (node (lf 50029859659787) (lf 53331750412361) (lf 133051108442136) (lf 50029859659787)) (node (lf 1368201) (lf 53332555817045) (lf 12214829110) (lf 1368201)) (node (lf 101167352135846) (lf 925803) (lf 136354877866086) (lf 101167352135846)))) (node (node (node (lf 1543626759) (lf 136902151184537) (lf 132506722107568) (lf 1543626759)) (node (lf 12013723795) (lf 5973352521) (lf 3227973) (lf 12013723795)) (node (lf 17044175241230) (lf 16309182611) (lf 12482723870) (lf 17044175241230)) (node (lf 1433647) (lf 133056343859394) (lf 133053792796736) (lf 1433647))) (node (node (lf 10403029131) (lf 1126002723126591642) (lf 1126034063570518194) (lf 10403029131)) (node (lf 10268893331) (lf 927853687049044106) (lf 9663922192) (lf 10268893331)) (node (lf 53328528744465) (lf 14564253847) (lf 16107044899) (lf 53328528744465)) (node (lf 16174686383) (lf 132506789404873) (lf 13825163342) (lf 16174686383))) (node (node (lf 25840603766799) (lf 35738154893344) (lf 136905574121688) (lf 25840603766799)) (node (lf 119309428007049) (lf 5436465227) (lf 10200793112) (lf 119309428007049)) (node (lf 12282355879) (lf 14564368537) (lf 11677958190) (lf 12282355879)) (node (lf 133603213598867) (lf 1126029664987136202) (lf 15435874400) (lf 133603213598867))) (node (node (lf 88520417992841) (lf 11953940565911115726914) (lf 3187075) (lf 88520417992841)) (node (lf 102265051635858) (lf 101553901283135817486237712) (lf 95667980976156) (lf 102265051635858)) (node (lf 1515657) (lf 68725718605853) (lf 12482986042) (lf 1515657)) (node (lf 100617260679318) (lf 876647) (lf 136355146301546) (lf 100617260679318)))) (node (node (node (lf 13355835527) (lf 32989308600346) (lf 63779392733234) (lf 13355835527)) (node (lf 14161436819) (lf 15638012103) (lf 3244369) (lf 14161436819)) (node (lf 35736342749213) (lf 14832804051) (lf 737310) (lf 35736342749213)) (node (lf 96218744414351) (lf 893029) (lf 13826023502) (lf 96218744414351))) (node (node (lf 11476787339) (lf 35738222026781) (lf 2007157) (lf 11476787339)) (node (lf 12282159251) (lf 14027432139) (lf 105562780467216) (lf 12282159251)) (node (lf 106113677893785) (lf 122060287918278) (lf 105564793733166) (lf 106113677893785)) (node (lf 12953460881) (lf 136905372803273) (lf 128656685744206) (lf 12953460881))) (node (node (lf 43433863667727) (lf 106115557171361) (lf 136904768684216) (lf 43433863667727)) (node (lf 7969822186296669536392) (lf 122609439662223) (lf 105563317338136) (lf 7969822186296669536392)) (node (lf 15503515783) (lf 136903762026649) (lf 113261912113206) (lf 15503515783)) (node (lf 7852171315) (lf 1126029114627145898) (lf 16643981408) (lf 7852171315))) (node (node (lf 6493974569610265067656) (lf 1679561) (lf 3178773) (lf 6493974569610265067656)) (node (lf 121508719730843) (lf 114912858284177) (lf 113260167282716) (lf 121508719730843)) (node (lf 1400875) (lf 14832795852) (lf 128655343566906) (lf 1400875)) (node (lf 66524279136281) (lf 843823) (lf 16107143280) (lf 66524279136281))))) (node (node (node (node (lf 1204359) (lf 106115288719513) (lf 7583965233) (lf 1204359)) (node (lf 1204243) (lf 15503794375) (lf 3309861) (lf 1204243)) (node (lf 8117414157133615939732) (lf 941365585509941392) (lf 131951865233436) (lf 8117414157133615939732)) (node (lf 129205167022219) (lf 53332488683552) (lf 13087801408) (lf 129205167022219))) (node (node (lf 84122371432583) (lf 102816351084699) (lf 134706483716307) (lf 84122371432583)) (node (lf 116558434312338) (lf 1663051) (lf 3309933) (lf 116558434312338)) (node (lf 35736342749201) (lf 16443482325) (lf 16107044894) (lf 35736342749201)) (node (lf 1450033) (lf 127558852591782) (lf 15436636262) (lf 1450033))) (node (node (lf 7453250302387237781643) (lf 68723839311917) (lf 2039929) (lf 7453250302387237781643)) (node (lf 3246879176145877778452) (lf 15906513101) (lf 126453501706256) (lf 3246879176145877778452)) (node (lf 319523) (lf 1777753) (lf 11677728814) (lf 319523)) (node (lf 32439284441139) (lf 130307900334283) (lf 786522) (lf 32439284441139))) (node (node (lf 113811198713999) (lf 614467) (lf 68727262249052) (lf 113811198713999)) (node (lf 50029859676187) (lf 999912930287337614) (lf 126454038577176) (lf 50029859676187)) (node (lf 1035927981531652230) (lf 50583642456090) (lf 131953610063926) (lf 1035927981531652230)) (node (lf 30239925518358) (lf 16108069098) (lf 128658296356966) (lf 30239925518358)))) (node (node (node (lf 1597587) (lf 136901614297241) (lf 132506990739664) (lf 1597587)) (node (lf 12013707411) (lf 127007486173319) (lf 3162419) (lf 12013707411)) (node (lf 17594266632214) (lf 16309199059) (lf 286750) (lf 17594266632214)) (node (lf 128655344099466) (lf 106993846205060452603936802) (lf 126456722931776) (lf 128655344099466))) (node (node (lf 1138699) (lf 1126003273486450858) (lf 138005018468531) (lf 1138699)) (node (lf 30238650327059) (lf 129206375243915) (lf 3219847) (lf 30238650327059)) (node (lf 53328528777233) (lf 14564352199) (lf 12482723875) (lf 53328528777233)) (node (lf 62126769446929) (lf 66527500755017) (lf 16644595832) (lf 62126769446929))) (node (node (lf 112159850864778) (lf 12685099164) (lf 66527433523256) (lf 112159850864778)) (node (lf 119307280507017) (lf 15906480269) (lf 136349106503696) (lf 119307280507017)) (node (lf 1315106070263595042) (lf 53332287234073) (lf 131953073193006) (lf 1315106070263595042)) (node (lf 102816619585683) (lf 138004481728683) (lf 16241279066) (lf 102816619585683))) (node (node (lf 927820697673220230) (lf 1663171) (lf 2056415) (lf 927820697673220230)) (node (lf 50031738740763) (lf 62128917192783) (lf 136349643374616) (lf 50031738740763)) (node (lf 1908903) (lf 53332555817037) (lf 105565599039546) (lf 1908903)) (node (lf 101167352135830) (lf 925799) (lf 15436054630) (lf 101167352135830)))) (node (node (node (lf 2617434119) (lf 16711622809) (lf 1085497268139327664) (lf 2617434119)) (node (lf 14161207443) (lf 7047028745) (lf 3260741) (lf 14161207443)) (node (lf 1318945) (lf 1089987672217763986) (lf 12885426206) (lf 1318945)) (node (lf 3288719375) (lf 133056612294850) (lf 136352327729216) (lf 3288719375))) (node (node (lf 11476770955) (lf 1548349) (lf 1126034063570387122) (lf 11476770955)) (node (lf 100615582834823) (lf 1053954476615417994) (lf 95667175669776) (lf 100615582834823)) (node (lf 53330676293657) (lf 14967005383) (lf 1015843) (lf 53330676293657)) (node (lf 106114751783057) (lf 16175145191) (lf 13825212494) (lf 106114751783057))) (node (node (lf 43432789811215) (lf 35738154827808) (lf 136905574121656) (lf 43432789811215)) (node (lf 6789122479188201341064) (lf 114912858300615) (lf 95667712540696) (lf 6789122479188201341064)) (node (lf 11745419399) (lf 16711885001) (lf 102266795671606) (lf 11745419399)) (node (lf 102266796662930) (lf 1126029664987136170) (lf 15704342624) (lf 102266796662930))) (node (node (lf 114909770817679) (lf 1646787) (lf 3293443) (lf 114909770817679)) (node (lf 102265051635850) (lf 132505178595533) (lf 102265050841116) (lf 102265051635850)) (node (lf 1908921) (lf 68725987057749) (lf 12483035194) (lf 1908921)) (node (lf 1515577) (lf 876623) (lf 15704490090) (lf 1515577)))) (node (node (node (lf 11208417415) (lf 32438948806682) (lf 63779392602162) (lf 11208417415)) (node (lf 7748434236364146507923) (lf 14564335817) (lf 3318163) (lf 7748434236364146507923)) (node (lf 53328528793629) (lf 16443416787) (lf 786462) (lf 53328528793629)) (node (lf 96768768688294) (lf 1892455) (lf 737347) (lf 96768768688294))) (node (node (lf 13624270987) (lf 68723839311931) (lf 68727597867123) (lf 13624270987)) (node (lf 12282159239) (lf 14832738507) (lf 13087408144) (lf 12282159239)) (node (lf 106113677893777) (lf 122060287918230) (lf 11677491246) (lf 106113677893777)) (node (lf 16174817457) (lf 16712081641) (lf 131955220676686) (lf 16174817457))) (node (node (lf 96216999387275) (lf 106115490054320) (lf 16846315755) (lf 96216999387275)) (node (lf 7969822190145161576584) (lf 999913480378728646) (lf 13087473688) (lf 7969822190145161576584)) (node (lf 100617059360903) (lf 136903761928345) (lf 12214550582) (lf 100617059360903)) (node (lf 1499191) (lf 1941613) (lf 1015904) (lf 1499191))) (node (node (lf 7674566190327676371080) (lf 1745097) (lf 3277077) (lf 7674566190327676371080)) (node (lf 103914654638221) (lf 132505178595473) (lf 10469720092) (lf 103914654638221)) (node (lf 90068884478223274941366282) (lf 14832795804) (lf 131953878499386) (lf 90068884478223274941366282)) (node (lf 35737953542169) (lf 647215) (lf 136355683172466) (lf 35737953542169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18161f783f10b75 0xb8a303c29f0505 0x152a304c2e70532 0x153a305c5e907e6) (w 0x182e30583ef07fa 0x139a0d5c1ab04b1 0xd44275460d86a2 0xb8a307c5fb0bb2)) (q (w 0x184e033861185f2 0x18362f6860d0ba9 0xe8230ac0ef0aed 0xd6414146178722) (w 0x1724077857a8c33 0x7d40b581ee8c37 0x187e0fd81e08c3b 0xb92310c1f703dd))) (q (q (w 0xaf430346238032 0xa0a313c2e50c4b 0x69217ec2f905fa 0xba41c546298306) (w 0x18b611e85068c57 0x18be28881830a29 0x17a2318c0b90685 0x442319c3ed07ea)) (q (w 0x18de095863581de 0x1312313c62705cd 0x4231cc12b024e 0x12b4247463b83aa) (w 0xbdc15682de891f 0x8fc129463d88de 0x18fe056811284a7 0x8fc12a4641824a)))) (q (q (q (w 0xe8a322c12b0c87 0xd6c22e464782c2 0x192e0df82648c93 0x42326c5a10021) (w 0x161c008464f8b66 0x194e2d280108ca3 0x126a32ac5710021 0x195e244827508f6)) (q (w 0x186232cc28b05bd 0x2c07a461986aa 0x71410d40f581ee 0x196e0b081f481ef) (w 0x177232ec35b08b1 0x197e2b0858d03f6 0x146a249c49304e9 0x1622330c52707e2))) (q (q (w 0x19962c9866387e2 0x11ee0a7847b0911 0xd12244c16f08b9 0xf6a333c26d04e2) (w 0x97a334c4630306 0xe441eb466b8372 0x5641db83a68cdb 0xca408180a88cdf)) (q (w 0xfb429240a98116 0x5841d341038a4e 0x19c60b081a48653 0x19ce29183fb0a35) (w 0x19d628d83f70a49 0x19de11f823d0a19 0x14f433cc3ff0b11 0x9b413983a88cf7))))) (q (q (q (q (w 0x19fe2a080108cfb 0x171a340c59d0021 0xcfa341c50101ce 0x1a1e1aa86858622) (w 0x1a261fa83ef0be1 0x1a2e0aa81b10345 0x1a3605981cf03dd 0x1a3e14f82a30829)) (q (w 0xb9c14f82bd0611 0xfe42a7469185ca 0xfb42a646938be2 0x175a349c69307e6) (w 0x171a34ac54707f2 0x1a5e28085df06ea 0xc2234cc2c707d5 0xb9234dc27f0502))) (q (q (w 0x72410d469d851e 0xdc01e807c8d3f 0x104416383e8806f 0x1a8e0bb86a1882a) (w 0xa92352c3510899 0x90c23646a782ee 0x1aae1d5844a8d53 0x1ab6296843f0a55)) (q (w 0xa357c24308d5 0x1a92239c47508e6 0xf84236447583fa 0x1ac601082e48d4b) (w 0x872359c43f083d 0x95a35ac1a102fa 0x69c12c46b7834e 0x7e40fd84ee8d73)))) (q (q (q (w 0x6fc127825e8d77 0x1afe17d82828d7b 0x1b06020804307b9 0x1b0e01e803f07b9) (w 0x1b160a8817d0349 0x78a363c1fb0a2d 0x1b2e0fe86c9815a 0x1082366c1690341)) (q (w 0x81412f44218616 0x1b4611b82568d9f 0xd0a369c43f0b89 0xa2c17346d5850a) (w 0x1b6612184f88daf 0x104a36dc3230505 0xd1236ec40f02e6 0xf7c23346df851a))) (q (q (w 0x1b8e18e82828dc3 0x1162372c44308a9 0x42373c45502ee 0x74411a44df89be) (w 0x195e32b814e8dd3 0xa0a375c43d08d5 0xa041c0402d805a 0xbcc1c5437f86fe)) (q (w 0x18c630c86308703 0x86a376c3270865 0xa641d346ef847e 0xb2c1f442a18542) (w 0x1bce0df84108de3 0x43a37ac3b30829 0x4f413046f781de 0x1bee07783688df3)))))) (q (q (q (q (q (w 0x44237ec6f1081d 0x39408746ff80ae 0x1c0e23084708e03 0x1c161c1828b0689) (w 0x692383c37106d1 0x111421946cd8d9a 0x1c2e0b783a88e13 0x1c3e1c8870d8742)) (q (w 0x1554388c37108cd 0xcdc2198547087a 0xf5c1ef85450e1e 0x75a389c39108be) (w 0xe44389843b030e 0x135a389c00b08be 0x2ac056834106aa 0x1c5e073810e8e2b))) (q (q (w 0x155238cc0570225 0x494288471b86e2 0xe0c1fd85428e3b 0x1c4c390c54b0e3f) (w 0x1c8e02480468e27 0x56c392c3b70745 0xa041c883eb0e4f 0x1cae176838a8e53)) (q (w 0x1c4e38987290e41 0x992394c371070d 0x49426b472d837a 0x1cc61fd854a8e5f) (w 0x18ec21d83c90469 0x2d41a0473388be 0x38c399473586aa 0x49437b810f0a76)))) (q (q (q (w 0x151c38a873509ae 0xe0c28882930a8a 0x1c562a087130022 0x1512399c37b070d) (w 0x18ec0c447358e22 0x1cde22f843b07ba 0x10f42aa87350a8d 0x14e40e984370e6b)) (q (w 0x117c39b83910e2a 0x1504389801107be 0xf1c39a84328e27 0x1c4e1ef845f0e26) (w 0x9d237cc24b0df1 0x574392449b8936 0x1c84140839107d6 0x117c238415d8e26))) (q (q (w 0x9520aec15d0e27 0x44a38ac23f026e 0xba41c4472180a2 0x1cd61df84568e4b) (w 0x62239bc1870c75 0x99239cc1d70016 0x3a410d473b8422 0x8419f473d8486)) (q (w 0x3bc3774021867a 0xb8c00e82de8ddf 0x1d0617483848e7f 0x9923a1c01905cd) (w 0xa4c19e474582ee 0xd1c1c247478042 0xa0c1f2860a8e93 0x1ce23a5c54102ba))))) (q (q (q (q (w 0xe8c011815b0e6e 0xf7422283bb0742 0x1d2c1c884330876 0x15040ae82830582) (w 0x3bc1b3415d88be 0x1d2e15383648e73 0x1cea3a6c17103e5 0x8140f6474f8386)) (q (w 0x1d4e18782828ea3 0xbbc1c2475587ca 0xe8c0b5845c8eaf 0x56c1d147598776) (w 0x9d23aec3bb0eb7 0xfc42a14495892a 0x1d7e389854f0706 0x11523b0c28f0751))) (q (q (w 0x1d543af47638766 0xd920aec15d0a82 0x1cbc288475586e2 0x150400880b50e5f) (w 0x1d96056810e8ebf 0xcf41a280bb06c1 0x126624c82748ecf 0x11223b4c3710a89)) (q (w 0x4941c343ad875a 0x14423b6c5110ed7 0xdc41c4476f8256 0x1dce1a383868ee3) (w 0x1c7e2a5871f0e25 0xf5c1ea80450569 0x1142a082b48eeb 0xa2c19e47778502)))) (q (q (q (w 0x1ddc3bdc3830ef3 0xf54219866d064a 0x1c7c22f815d0722 0xe8419987588cdb) (w 0xe4433687090776 0x117c238871f08be 0x1c7e1d9840e8cdb 0x11623bbc20304a9)) (q (w 0x9cc1ca44598412 0xc5e1388316872b 0xa4a15ac26f0569 0x9bc15b429384da) (w 0xace13782b2856f 0x1962312c26f0c49 0x5240bf46598706 0xec61cd83b082ff))) (q (q (w 0x72a0e6c14b0399 0xe741f1414b8296 0x51e0a381528397 0x1a1a0a6c14d071d) (w 0xe0c36f4153816a 0xf8e23b8002871f 0x53a001c4790005 0x120c0a744778902)) (q (w 0x1206242814e88f3 0x9d20a7c487029d 0x12b42504275892e 0x1216256848a8907) (w 0x120223cc4af08f1 0x12ac24a44818956 0x9d62548274890f 0x12621f1c49f07c5))))))) (q (q (q (q (q (q (w 0x1244001448b893e 0xe64135814c8007 0x9ae1398392829b 0x421ccc2730021) (w 0x169c00844918a32 0x125e2d68010892b 0x4224cc5ab0021 0x16a4008449f8b5e)) (q (w 0x12a625f80108943 0x12ae2a087530cd9 0x12b6171803d0cfd 0x12be04e82910021) (w 0x104a25fc1e903ad 0xebc32b46878596 0x1b7e11f82568caf 0x10ea376c31d0dd9))) (q (q (w 0xada3a9c435063e 0xfa4207477d807e 0x1e0622087628eff 0x104a3c1c16503e5) (w 0x84413047858d72 0x1e2618584368f0f 0x18823c5c3b30df9 0x1adc20a4621838a)) (q (w 0xa441a246b78766 0x1e3e08d86fe8f1b 0x1e4621f86e10db9 0x1e4e23683df0825) (w 0xdd43cac24908d5 0x6c0084797887e 0x72c24584a68f33 0xec23cdc193094f)))) (q (q (q (w 0x19fa1d8c4790946 0x10fc1d64479807e 0x128e1ba86ae875b 0xcfa357c3f10a9d) (w 0x234053479d8616 0xd12046c10d0212 0x1d5c2a7479f803a 0x1e8e18583648f43)) (q (w 0x119a3d2c32d08e1 0x25c18b47a7887e 0x14f23d4c343067a 0x72a3b7c76f0f0e) (w 0x64e233846b0326 0x72e14383b50741 0x1dba1dac1170711 0xe2421f846b046e))) (q (q (w 0x121c25281928edf 0xfdc29f854905d6 0x1eac1da876e8f57 0xd341f88555087e) (w 0x154c1a884d70692 0x1dbe0e18262876b 0x1294243830d06c9 0xb5417682eb0326)) (q (w 0x15541c2843f07ee 0xfc42a9853f0a92 0xe820c9c71b076a 0xe440e543b5850e) (w 0x15440ae8731094b 0x103a29fc3f70a9a 0xf543ba82bd076e 0x14fc1fd854b0722))))) (q (q (q (q (w 0x15041fb854d08be 0x1abc0c9855105a6 0x14fe0e184148327 0x1cba2a4c39107a9) (w 0x1e32357c75f0172 0x4ac12a471b817e 0x64e0c985448e5f 0xe2a0bdc02902f5)) (q (w 0x7dc12a475f85de 0x152415f87748f1b 0x76411a47758722 0x61c07982328f57) (w 0x2e405a867e8f5b 0x1ec623184708f5f 0x98406f80a901c1 0x9fc14387a88153))) (q (q (w 0x1ed6185841e8f67 0x151a3dbc0ab0225 0x7440f641938326 0x1eee0e182648f73) (w 0x1ada3dec2cb07d5 0x12340bf46b78e4a 0xbbc1c4417f8902 0x12360ed81f48903)) (q (w 0x1042312c31b0c49 0xf941ea47bf82e2 0xd5c1a982828f83 0xed61dc83b48f87) (w 0xd761af835d0505 0x1b921afc21504c9 0xecc3b183b9864e 0xc8c16286068f8b)))) (q (q (q (w 0x9fc1de86e48c0f 0x1f1e10a845c877b 0x8bc119809903b1 0x10f437087be8f93) (w 0x15541d9876308ba 0xfec1f8854b0a9e 0x15142aa83710326 0x83422e46e18a8e)) (q (w 0x37a3e5c3bb0f7f 0x3bc37f47cd8052 0xd1c1d987a08f9f 0x1b840c9854506e2) (w 0x14f409b87728f43 0x12dc1ad84d70a7e 0xba417782f10a9e 0x15141b887a1070a))) (q (q (w 0x15540c986e1068e 0x7ba0c9c7310a8e 0x1e94219453f8662 0x1b8611f86b68a9f) (w 0x1c1e28880ef0e0d 0x1e0a398c0ab021d 0x5c420a4783816e 0xed61c883b48f43)) (q (w 0xfd434983b30a95 0xf9414147a58a9a 0x1f4e14583a08fa3 0xd6c3b6c76d09ad) (w 0x1f5e1a387d58a8e 0x150c32c83bf0c15 0xa9c38347d98326 0x1554231853b0fb2)))))) (q (q (q (q (q (w 0x188c1a1453b8f4a 0x14ec2384623851a 0x1de43d0860a8a77 0x115422e86e5063e) (w 0x14ee0c985430a76 0x1c1e26b87c70a79 0x19fa3d0c06105cd 0xb9a3d2c06500c2)) (q (w 0x1a6c3a5c7a50e96 0x1ea418f83110ec6 0x1f1e3bc828b0616 0x4e426b835f0a79) (w 0x103439281170e3a 0x64c2a182ff096e 0x1c7409c870686bf 0xbfc25b835f0e4a))) (q (q (w 0x150c29d87c70c16 0x15143eb85470326 0x188c23c82e486bf 0x1532206c28b0cb2) (w 0x18643b6453b87ea 0x150432c82ab0e0f 0x151c1a381930a86 0x103404b83428e3b)) (q (w 0x1c74206c7790516 0x1d2238ec1930a86 0xc443a5474985d2 0xa2c18587a90d36) (w 0x1c743a485450ef2 0x182c2a381930a86 0x9fc14287a88623 0x154c3c885548e3b)))) (q (q (q (w 0x4a428847498aa2 0x1d2417f84b70e4a 0xb8a25bc1930a86 0x12dc1884749807a) (w 0x1f02188c35f0a8e 0x1c2c3e9435f8556 0xc441cb84b78516 0x1c2e0c985430a82)) (q (w 0xd123a5c43f08d5 0xfc1b286af0616 0xd9616f82e5054e 0x153438583f50a95) (w 0x100c23343118622 0x19b2201c43f070a 0xafc36d454d850a 0x1c2e3ce83668d5f))) (q (q (w 0xb8a3b6c45f0d25 0x2f419f47918562 0x153419e479d862a 0xc443b684708a9b) (w 0x184615586108edb 0xecc32c82c1081d 0x117c29d47c185ee 0x19b419782de8f8f)) (q (w 0xaac16f466d8556 0x1afe17b86be8faf 0x1d8c3bc84270fa5 0x188c25647d98766) (w 0x57414183db05ee 0xc54187845f0a82 0x1c4c29d415d8a9a 0xc44256c7d90a96))))) (q (q (q (q (w 0x1f540c985430eda 0x154c1a384ac8fab 0xc443ea81930a86 0xea2256c76d0aa6) (w 0xc54216867f0036 0x189c31e87af0e0a 0x6e14085410516 0xd8400d87c70a95)) (q (w 0x150c3b6827d0502 0xc4425684470326 0x19643be82e48037 0x6c383442d8516) (w 0x6e1a385470a82 0x1ebc2a287a30e09 0x18f632c82a7055a 0xe1c19783650a89))) (q (q (w 0xd8431e83930e12 0x150413e82810cda 0x64c2a183110a8e 0x6c1a384ad088e) (w 0xd1c2a385410e0e 0x6e1a385470e82 0x1de4206830f0d7d 0xaac25543658a82)) (q (w 0x11e416f415d82ba 0xbec142862305ca 0x14ec2a6831502ba 0x64c2a183650a96) (w 0x1b7416083e882bb 0xd961db86f285f7 0x5721c9c1d50469 0x6e3b683110036)))) (q (q (q (w 0x6a0aec2bf0dc5 0x6e0c985430706 0x15520c9c1650ec1 0x6e00d85470ed2) (w 0x1de2188c31b062d 0xa2c1c18343012e 0x26c0498704881b 0xa0c165840e88f3)) (q (w 0x12b6109845c8957 0x115c29dc3250885 0x7c04b80108a87 0x151e14683428a8b) (w 0x152e2b283f70ab9 0xe2a2a6c2030ad5 0x60c11a4555868e 0x19b61a887288c7b))) (q (q (w 0xada33fc39107b9 0x189a371c2e705f2 0xe3c14683430636 0x1c1e1b8855e8de7) (w 0x806100824504a9 0xf8a3a0c1a908ed 0x952075c0eb01da 0x53a1f1c23903fe)) (q (w 0xaac30947618352 0x12e409483808c27 0x1c1e383856c8ed3 0x15623b6c37306cd) (w 0x4ac26c84b90e9e 0x144c08b81250252 0x157c1a385610e52 0xfec2ae474f8ada)))))))) (q (q (q (q (q (q (q (w 0xc9418d84328ef3 0x14e403387688efb 0x15742b0851307e6 0x354132476987e2) (w 0x12e426c81b70106 0x4ac09481250ab2 0x1da43838387022e 0xfcc29c85130ac2)) (q (w 0x3563a78567068e 0x68229cc0630345 0x1c1c1c2474f8376 0x158406a82e9068e) (w 0xe1620581a081ab 0xb9a205c3910ef9 0xe0c238470780d2 0x1e8e0c781a48ed3))) (q (q (w 0xada3d7c1590745 0xb0415a47c7857a 0x1cea3eac3dd07ae 0x19c0d147d9837a) (w 0x15261f585488fb7 0x8ba3eec159033d 0x1b72117c2330132 0x13c08247df8596)) (q (w 0x1f861548368809f 0x13ca3f1c0e70221 0x19417247e5825e 0xee422a47e7851a) (w 0xcf42a283428773 0x1fae18883428fd3 0x10ea3f6c0950021 0x1f1c17247ef83ae)))) (q (q (q (w 0xb9431283428f8f 0xcfc14d82928c4b 0x6043d547f1868a 0x1fce0d786de8f57) (w 0x11d23fac16103e5 0xc6c1a147f7887e 0xf723fcc28d071e 0xa2c1d447fb8312)) (q (w 0x1ffe14382828ffb 0x1c12400c2c50611 0x189614586d70c4a 0xe8a401c28b074d) (w 0xf3415b48058766 0x1f4634787d0879b 0x201e1eb82c107b9 0x16602c805d0969))) (q (q (w 0x16428d80550981 0x171439485b480b3 0x202e02e81129013 0x12f2406c7290b15) (w 0x203e2c685170252 0x15cc28d80e509f9 0x171439984fc9023 0x153e2a786e69027)) (q (w 0x205640383eb07ad 0x205e26681b70b29 0x1e62251c43f0945 0x1e660d0819f0076) (w 0x8cc116846103b1 0x8cc1178798845b 0x10d43a98444845f 0x206617883888f33))))) (q (q (q (q (w 0x67a40dc3910745 0x16fa40ec17102d6 0x143240fc2f105e6 0x134a410c37106e6) (w 0x138a411c50b06a2 0x13da412c5d106a2 0x7d2413c57706e6 0x118c3ea482982be)) (q (w 0x20ae1b883668fab 0x208427f837b0ba5 0x1b4e36985c0905b 0x1dc2417c82d070d) (w 0x60c3ea483185e6 0x20ce0c183dc8fab 0x1a5a3c4c43d0f11 0x60c40e4697905a))) (q (q (w 0x20d61098264905b 0xe8a41bc1630345 0x20e62318461072e 0x20ee00c801f0345) (w 0x7cc0f6883d8fda 0xf6422f8394907f 0x5bc22b484187b6 0x110c19284889087)) (q (w 0xa0418348459086 0x68c01e818e860f 0x5c40b5881d108f 0x212e01580d89093) (w 0x1492426c3b30821 0xc0c141484f87ea 0x214e1b8851c90a3 0xa8e151829b0c2d)))) (q (q (q (w 0x5640eb800b0ff5 0x10ec39b885582b6 0x215e1c8845f0a32 0xe8a42cc3bb0745) (w 0x152439b83b710aa 0xe4422f851907ba 0x21560bb81f28a93 0xad414084af0e11)) (q (w 0x1464145804508be 0xc5424844af8722 0x12bc21d885b8522 0x12be1c8845f008a) (w 0x56442ec3ff0a21 0x201c1f583b70746 0xe4422f84af07ae 0x1d4a257c28b0a36))) (q (q (w 0xe4422f82810a92 0x56c42a83a28a93 0xce4222843503ae 0x2c0c385490e12) (w 0x117c25783dd000a 0x1524384485f8722 0x12bc1c8829110b6 0x215a257c85f08be)) (q (w 0xe441dd83a30046 0x1c7c3304549895e 0x201c2a482bd0582 0x110414585190506) (w 0xa1c1c8845f095e 0x216c219454990b6 0x15261c8845f0a92 0x1c7e1c8875d095d)))))) (q (q (q (q (q (w 0x201c141829b0eb1 0x146422081d70e6e 0x2c002839108be 0x153c38f84af0a92) (w 0x12be257839108be 0x1c7e28d818510b9 0x1d4c28c88070ffd 0x12be1c8845f095e)) (q (w 0x1524257828b0e3d 0x10c07c44af8e1e 0x1c3e104845c8a93 0x99238fc35109a9) (w 0x2740ed4737840a 0xa743a3442b8856 0xf40cf4753867a 0x7b404a81da8eb3))) (q (q (w 0x6c413241db83e6 0x201e0aa81f28fff 0x215e0b480bb03e5 0x1d640d1485b84ca) (w 0x217625785288eb3 0x1a8422b83250fa1 0x117c2a747d188ba 0x76c11181ec8a9f)) (q (w 0x21860b781a290bf 0xefc350486382e6 0x219e08c876490cb 0xa7619e829d08b9) (w 0x8c411981810fd9 0x12d409c851e8463 0x39410d46398c72 0x4c412b48698486)))) (q (q (q (w 0x9cc1cb423d847a 0x15161388544872f 0x102a3d2c0670f49 0xe0c36b440b88be) (w 0x18e631c880e8daf 0x1aba407c1410fb1 0x9c40ae46af84de 0x1eb623187ac82bb)) (q (w 0x1f9a1c9c4610725 0xe0c3fc47e78706 0x20a605f88288ff3 0x1c72311c3830c45) (w 0xd5c14e471d8706 0x18c60048630853b 0x1892216c3830859 0x117c3ba46258706))) (q (q (w 0x1bce00486f28eeb 0x1ca32bc39b0cad 0xad2038c071000a 0x1ce1ea83d7008a) (w 0x1eaa15ac3570e39 0x4dc3bb43d78016 0x1bce1c186f28f57 0x12323cfc0190f3d)) (q (w 0xbc4268486b82be 0x211c0cf486d8b8a 0x682437c155108f 0xa4c1a1487187a6) (w 0x21d604d843a90e7 0x115a1e7c3cf072d 0x1a424848778766 0x5540f6487980d6))))) (q (q (q (q (w 0x21f611b866a90f7 0x67a43fc1550eb1 0x150c387488182aa 0x1b3a442c3bf1107) (w 0x2ec0f746cf837e 0x22261e48410910f 0x110a445c85f08e1 0x10fc2fc488d863e)) (q (w 0x6c412f488f8bfa 0x118c0c1822e9123 0x22561b886a49127 0x12d244bc3830f61) (w 0x145c08b812f0e5a 0x1ef41ed412f8262 0x22660da88808f7b 0x1b6a44dc0bd03dd))) (q (q (w 0xcfc1a286670536 0x22760da819e8db7 0x1352399c73309e5 0x5840f6489f8176) (w 0x228e1c182e29143 0x11aa452c15b03e5 0x14aa3c4c3670f12 0x6c43ee48a78e96)) (q (w 0xfcc31785111153 0x1352317c5270206 0x13cc096812f0422 0xfbc291412f8496) (w 0x2272317c5270c5e 0xfd428885250306 0x5bc1db852307fa 0x22743928414913b)))) (q (q (q (w 0x864097862f037e 0x13cc296851f06f6 0x12bc292412f8496 0x14ec22e462f8a52) (w 0xeec44ec4570a77 0x8dc3a548ab8426 0x1e5621f8794915b 0x16d2457c20b100d)) (q (w 0xfe42f348b18706 0x39427f48b387fa 0x22de0888635116b 0x22e62db82a90b8d) (w 0x1bea45ac0ef1169 0x5f40cf48bb8552 0x7240f148bd82a2 0x3a407784f2917f))) (q (q (w 0x230607384f681d3 0x230e09081250989 0x1052462c0550fc5 0xc9422248c785fe) (w 0x7e40918254864b 0x2d405c80109193 0x23361dd84ac9197 0x16da467c3fd0ba9)) (q (w 0x1f8c2e348d18706 0x15408948d38a02 0xffc1fc85bc91ab 0x23660db826291af) (w 0x9cc138827b0e11 0x237602a811091b7 0x14431a48df81de 0xde41bb849a91c3))))))) (q (q (q (q (q (q (w 0x1cae1a6872a86ef 0x51a471c41903b5 0x19434e4017802e 0x1a760c281a0828f) (w 0x1a40d048e58d86 0x1e8e03587a291cf 0x23a6035815f0345 0x2162475c1a70dbd)) (q (w 0x23b61c8885982b2 0x23be1f282ab07b5 0x187a478c1fb0c85 0x2c423948f382a2) (w 0x1216242847691eb 0x2006304880105c5 0xb8a0d6c1ad0dbd 0xb2c14148f78556))) (q (q (w 0x19fa47cc4130d1e 0x70c463467f88be 0x2be05788f491f7 0x23e247ac09d03ad) (w 0x3bc3c448f98646 0xdc43a5478986e2 0x58447581a291fb 0x8fc47e48ff91c2)) (q (w 0x3bc07b878891fb 0x1e26180885081ef 0x1fd40f687591079 0x1d6441f483d82c2) (w 0x214635c819e907f 0x10423adc1770eb5 0x17431a490182ee 0x24160aa81da9207)))) (q (q (q (w 0x179a3e8c7d10821 0x18ce31986898d12 0x1702483c1fb04a9 0x1662484c5f307ee) (w 0xdc42e8480d901a 0x57c41f490b8c06 0xbc41c5490d8012 0x24461db88c6921f)) (q (w 0x68a489c3f50be9 0xefc20a491580d6 0x20de0358836922f 0x11aa48cc0690d99) (w 0x12042f8491b86e2 0x247e1df87d0923b 0x248633a84af0ce5 0x692491c6970711))) (q (q (w 0xfb42e6492580d6 0xfdc1f685be924f 0x24ae0df891e9253 0x207c26082ef0995) (w 0x24b61d986a0903f 0x24be1ff83fd0b75 0x16d2498c3bb074d 0xe1c1c5837105e2)) (q (w 0x1aec2a684d89267 0x1aee1d9845c8a9b 0xe2a49ac62b0829 0xdac3b94937903e) (w 0xffc1f985be8ee7 0x24ee1e084149273 0x24f62fe83710b99 0x24fe26883710985))))) (q (q (q (q (w 0xd02429c8530a59 0xffc2db49418526 0x144c483852a9287 0x7441c88798928b) (w 0xffc00d494788de 0x251c3cb85c09293 0x171446b83fd0b76 0x1e5e2e188b109fa)) (q (w 0x4424a5c6350b9d 0x18bc29148119022 0x253639485848c5f 0x1b7a4a7c15b03b5) (w 0x11724a8c635032e 0xdc42c24953877e 0x22c44a885c492ab 0x146a4abc38307fe))) (q (q (w 0x256e1c1895987fe 0x119c23582bb0f35 0x9cc13683a088cf 0x1e6e09581128743) (w 0x3e24aec27906f9 0x1a4a4afc005000e 0x17f24b0c60b0722 0x3bc2ab49638dbe)) (q (w 0xecc10b864892cb 0xffc1fe85bb1272 0x4424b3c3830036 0x4ac122876101d6) (w 0x1e6c05885c501d7 0x7ec12a8259032e 0x166c458812b0aba 0xe0c2e185b90a62)))) (q (q (q (w 0x1e0c34040b187fe 0x1eb412c81f70d1a 0xff42dd88d70f2e 0x1b4400d83ff0706) (w 0x52c20e468d8256 0x123c21f80eb0002 0x120c0a6846b0e82 0x8042e08741087e)) (q (w 0x65c2e2894706e2 0x170c05881df0d1a 0x14c42dc85bb12ce 0xfe446b88b10b36) (w 0x4ac00d83ff07fa 0x1922000c2190706 0x9b41a040b1877e 0x1f32075c0ab04e2))) (q (q (w 0x255c2b9414b8416 0xe0c095801b07fe 0x8fc2e940018002 0x8061ff8572829b) (w 0x250a1a0c1c11221 0x6000801b0706 0x120e0bb816b0745 0x6000895b0a21)) (q (w 0x16fa288c21712a5 0x170a2cdc5bd07c2 0x172a346c55d03f6 0x10d2368c5f706e2) (w 0x10d6237843311ea 0x9cc006826f0ff5 0xe0c000867a8e83 0x13e608f84f88003)))))) (q (q (q (q (q (w 0x1d86125813d0f0d 0x12ca324c2150c91 0x2259c11f0252 0x235c00d47878c96) (w 0x1e6e12782628f2f 0x1eb62c286350a59 0x98a3e6c81f1245 0x1cea3fdc24b037e)) (q (w 0x1f9425a48f5837e 0x4f442d44b38966 0x216e1f885d88fcb 0x146a488c7e30ae9) (w 0x24e400d48119022 0x13da3c3c7871247 0xffc40849119222 0x50402c813d022e))) (q (q (w 0x844000801b0f0e 0x4f413141418002 0xd6c28847878496 0x20461b2892e8a23) (w 0xf7c1ff846d0b89 0x97c11b86971022 0x6c0df82110f0e 0xe223c3c1410002)) (q (w 0x84437c881f0966 0x1a0c3c74811901e 0x20442db8501098a 0x84437c87870d2e) (w 0x504000812f101e 0x1f34469851e8d07 0x98408b80590df2 0x1e1c108880f0d06)))) (q (q (q (w 0x6000801b0282 0x97a08dc11b0a01 0xe0c000414190ae 0x1a0e09488de8003) (w 0x1be6095812509b9 0x1e1e095813709a9 0x134e092811f09a5 0x134c26a812d09e5)) (q (w 0x13841a885c2825b 0x1743f1882489a7 0x160a3c7c82309a6 0xd4425847cd86a2) (w 0xe2426982f1099e 0xe0c2b94811870e 0x13c41a8860290af 0x1f363e684da91a7))) (q (q (w 0xe1c1b8838310d9 0xdc440848df8716 0x446f88d30706 0xdc443648df832a) (w 0x2092436c38b070e 0x41a3870f11be 0xe0449e4943832a 0x250c1c0c387127e)) (q (w 0x45c0de81bf02e6 0x24f6102826104be 0x21b4408837111a5 0x251e34b874a9287) (w 0x20d24a9c1bf122d 0x254a4abc1bd027e 0x255c1c5838105d2 0x2ac089851c92a7))))) (q (q (q (q (w 0xd1c387816f03e6 0x255c02c820512a6 0x16143e785c492a7 0xe241b88853127e) (w 0xd1c38783bf103e 0x92c4ab895310da 0x1643db481f927a 0x9940b7813f03e6)) (q (w 0xba410281bf082a 0x440f88250716 0x4fc1324059832a 0xe024adc1bd12a7) (w 0x2094102895b00b2 0x1660ca8001103e 0x16425a890f0a35 0x207c412820512b6))) (q (q (w 0x207c46f81950002 0x1661c1820512b6 0x5a40b987b91105 0x12042e647b9840a) (w 0x16d434b85a11256 0x13f240fc059040a 0x44c087805d01ce 0x1c3c0b781f30156)) (q (w 0x4bc1028387068e 0x164410893d049e 0x20ba02ec383103e 0x654000878f00b2) (w 0x17449e824f025e 0x135202cc38300b2 0x12c202ec129026a 0x4d602e84b5024a)))) (q (q (q (w 0x81402c812d12b6 0x192a02cc1950002 0x166c236464b840a 0x12042c9459b8b8a) (w 0xd442cb87bf077e 0x16241b8880d068e 0x145c37c83830b16 0x402c84dd0b32)) (q (w 0x4fc3dd4059832a 0x1e3e37b85b48903 0x4fc3b747bb8ae6 0x94402c84708f7f) (w 0x1eee40587ba903f 0x7cc1a280230fe1 0x97c0de81429043 0x24ca417c24f04c2))) (q (q (w 0x250c49f85d3104a 0x1eb42e948119022 0x10bc29f84588f5b 0x2ac3dd44238846) (w 0x14fe102815b03e6 0x2046417895b1021 0x20840b7842b08ad 0x219222bc1ef03e6)) (q (w 0xd1c49b8821837e 0x108c14e8293067a 0x115c05f881f08be 0x94402c882f12ae) (w 0x20ba14ec53f040a 0x2042211c1bd12a6 0x494061829d040a 0x115e09286f6853b))))))))) (q (q (q (q (q (q (q (q (w 0x14fe2c280ef0ba5 0x183c408c3ed0be9 0x494061838106a2 0x1964160841291bf) (w 0xbfc0e1842d885a 0x183c41884ce921f 0x30c4698351104a 0x11c421787049257)) (q (w 0x24f6162837c9267 0xe02495c92b0701 0x5a4244834710ca 0x16438982050ea2) (w 0x1094238448984a2 0xe041a38459084b 0x16438984891042 0x115c326438184a2))) (q (q (w 0x155419e44578caa 0xb5e17d82e905ae 0x10bc16b8721008d 0x3fc07d816f0ea2) (w 0x11c4132825f0d42 0x62c102882f037e 0x65412880590e26 0x130c07784ba81f7)) (q (w 0x3fe089810f00aa 0xe0422b80fb1255 0x49405580bf017a 0x30c1028423053a) (w 0xa76212884281f7 0x5a414e86a111bd 0x3ec0f781f302de 0x94402c87130846)))) (q (q (q (w 0xd8207dc2050186 0x2fc1cc41ef8502 0x1c0c07d429d817a 0x220a07dc25100b2) (w 0x27438242d78412 0x15fc31a85cc85f7 0xe2c49f82f300aa 0xac43d04381870e)) (q (w 0x76c0b78934884b 0x8140df80fb024a 0x30c211838088af 0xe061028457024a) (w 0x1c3c22bc3fd0c19 0xe041a381db02de 0x3ec0618205129e 0x11663d888d68703))) (q (q (w 0x6fc12f815b1115 0x8144424489840a 0x94402c84588987 0x231c0b7885e88b3) (w 0x92c0a1845908e2 0x1640df825f04ca 0x204a22cc20504a2 0x6f412f824b1016)) (q (w 0x2ac1cb87fd126e 0x1640ad88a50f62 0x182a2aac20504a2 0x11642aa8751832a) (w 0x30c09280fb0702 0x1556145834288b3 0x16424484c308ad 0x116407d80c304a2))))) (q (q (q (q (w 0x196434c83da88af 0xe5c23182b1030e 0x1fb440585c30ffa 0x7b42d780ab017e) (w 0xd1c0ad88cd114a 0xd4422b860b040a 0x65407d838108b2 0xa6c1b040fb824a)) (q (w 0x97a14dc33f068a 0x9bc313438182d2 0x116614586d708af 0xe1a261c8270ae9) (w 0x1a6607d862790a6 0x12d410280c30845 0x3ec061869900ba 0xefc1f9852680bb))) (q (q (w 0xd1c1a8852b0e1e 0x148a02ec0fb00ba 0xedc350469987fa 0x14923d0c1bf0e1f) (w 0x94402c87b107f2 0x138a02ec0fb00ba 0x3ee25884db0d06 0x142222bc45705cd)) (q (w 0x17407d44b18e96 0x204e42281da81f7 0x1f9407dc42301f5 0x1f9643485028847) (w 0x108c07d824f0281 0x6fc1f6852681f7 0x17426a813d04ca 0x50607d84af0a4a)))) (q (q (q (w 0x221a211c6a50a4d 0xaa428d80bb1266 0x149428e80e906d2 0x504279837b095e) (w 0x17426a825100b2 0x253c07d85150a5a 0x3ee10280fb0d32 0x50638086f709fd)) (q (w 0x1643d883f909d1 0x17602e80fb04a2 0x56c257c1730745 0x7cc11183809043) (w 0x81c40f80bb110e 0x173202ec0fb00ba 0xe0c22c40fb8d4a 0xe761ce84a68703))) (q (q (w 0x1c5a22cc12711a9 0x9fc18344a7823e 0x1e7c00e87ea860f 0x1c5e0de87368d4b) (w 0x177a39bc7b10d25 0x1e7e2ee85db128e 0x16fa16bc17305ad 0x17a630285e907f6)) (q (w 0x18160b0867d1079 0x1fae2f983f50bd5 0x207e2fb83f50bdd 0x209e2ea83fb0b6d) (w 0x147a417c3fb0b89 0x46e25984c50236 0x211a259c7130c65 0x15ea421c6a102de)))))) (q (q (q (q (q (w 0x1412423c57d07ea 0x172a42fc50307ea 0x210a441c5c907ea 0x1c4c381801b0372) (w 0x221608c85009087 0x1d9e136827b0ecd 0x76a445c7b10c65 0xdc42e441db82d2)) (q (w 0x208e4118500914b 0xb8a463c8310975 0x11aa420c8410336 0x128c2e4437586ea) (w 0xdd42e648cd8a06 0x15ea1bac5070486 0x15fa466c5eb119a 0x23341f7888f06ea))) (q (q (w 0xfbc2f743759116 0xdd446fc5fd119b 0x100a1bac6330e26 0x24ce2e4892b86e2) (w 0xfbc2f585d50c1a 0x99249bc13d126b 0xdd449b81db83b6 0x173249bc2051116)) (q (w 0x4f42ec860f0e52 0x76e44581db022e 0x81c0fb860f0899 0xdd449b888f03b6) (w 0x76e319871311be 0x81e2fd83ef0bd9 0x23142ba41db83b6 0x20f21bac4f70976)))) (q (q (q (w 0x8140b0867d0362 0x13b408c8508907b 0x175c1f685d88233 0x24de1f985d8918b) (w 0x20f449fc01b00ba 0x22cc00d41db83b6 0x6c02e88ce907b 0x250e31a85c6919f)) (q (w 0x12260ed8489119d 0x1e8424487131079 0x12260ed84890e26 0x16ea427c84f0a45) (w 0x88c43d494787ee 0x122423886cf04ba 0x88e0ed864b03b6 0x241212ec82f0bdd))) (q (q (w 0x210c2448223040a 0x76e0ed8489032a 0x34137806d05cd 0x15ea111c00904da) (w 0x1752244c57f07de 0x1452367c5d907de 0x9c43b3437586ea 0xeb42c0427784ee)) (q (w 0x1d9e2c2857f0af6 0x1a72417c1d31135 0xfbc307469d80be 0x1e1c28b48438c1a) (w 0xeb42ca46f98df2 0xeb62c785930b32 0x173443dc23f1235 0x1872447c5fd111e))))) (q (q (q (q (w 0x17ba30ec1cf017a 0x1eaa44dc3ef126a 0x17f42758935847e 0x210c3b383ad1136) (w 0x210e44584b303b6 0xfbc2f789330bd5 0x222c3b383ad111e 0x27424643ad83b6)) (q (w 0xcfc0aa876783ea 0x210c05d888f868e 0x12cc305888b075a 0x12ce0958526875b) (w 0x35a3c8c0610f21 0x145a06bc0a30276 0xd1c19f44f989f2 0x60c0e782349087))) (q (q (w 0xe2c20382589117 0x226e13b8010880f 0x13e4098812b09e5 0x13e609584908263) (w 0x24ce2c4812b0a35 0x254e2c7812b0a45 0x1fa27cc4f90ca1 0xbd41c5402b8056)) (q (w 0x126c24e800300a6 0x5422783af090e 0xdbc10186370dee 0x1c72001c38706da) (w 0x3c30c82830f3a 0xeb4103401582a6 0xebe23086e8875b 0xe1c1a387310e15)))) (q (q (q (w 0x17442c1852b01de 0x1ba41b886028dd3 0x74c0aa81f48dd3 0xc9421c471d817a) (w 0x256e095852a864b 0xc5c13f831b10e5 0xe1c1b8881e90e7 0x163c1fa859092cf)) (q (w 0xfdc48c85ba92d3 0x1143a445bb8bce 0x25ae02f874e8e93 0xfd41fd89190b79) (w 0x20f40c085bb0302 0xff42e445bb8f62 0x16ec30e889a92db 0xf7413780108b77))) (q (q (w 0x1876231888b0306 0x128624a83f50941 0x148a3f8c8730fe1 0x15ec00d85ef12a2) (w 0x76c00d83fd0b1e 0x55424648738b76 0xfd4274888b8176 0x18324b7c3510016)) (q (w 0x2c4b3896f1116 0xf62445c8730b76 0xac403482e3070a 0x23f42764385830a) (w 0x1f341a888d309ba 0xe143f880bb10da 0x21cc445818512d6 0x16ec1d681db072a))))))) (q (q (q (q (q (q (w 0xfd427443d98016 0x3bc38547f18c1a 0x222e1fa852310db 0x2ec445886d0a49) (w 0xd441a383710fe2 0x16ec4238967103e 0x21b60da887e8fe3 0xf661ec87130fe1)) (q (w 0x16223f8c8fd103d 0x21ee2e286d310f6 0x23da3f8c7f112d1 0x13c40a980150d7e) (w 0x10043d6800300a2 0x16c429b85e5010e 0x16641fd887b10a6 0x1fc41c383710bde))) (q (q (w 0xe0ed894d04ee 0x16ec00187290c01 0x223c1ec889b075a 0xf642dd889b017a) (w 0x1c7444d400390e6 0xf644398003010f 0x9de4b6801a8007 0x8fc12a81f71209)) (q (w 0x9dc2c585750ba6 0x9de2dd800303b6 0xc13b87131105 0x15ec1fd85728007) (w 0xf664a385e684ef 0xb61e0802d0549 0x16f2152c6bf05bd 0xf061ec83f507f6)))) (q (q (q (w 0x254a1ecc09910e9 0x76c001801b07fa 0x179e17f87908b77 0x5238ec6ed06f9) (w 0x162400ac0670c22 0x13e431c896907f6 0x16ec4a9886d0df2 0x18460ed83ad0006)) (q (w 0x4ac42780150ce5 0x13e431c86f90c22 0xc1d685bb10da 0xff42a9400383b6) (w 0x1ba200ac0030bda 0x154e2e8852b0256 0x244a2ddc23f01ed 0xfec2e14385870a))) (q (q (w 0x5424f85ed070a 0xe160018395075a 0xc0ed85530b2d 0x244a1c2c3850e06) (w 0x86a1d6c00b0c3a 0x180c11f82550c42 0x2f41d6858301de 0x165c295812b0bda)) (q (w 0xe5400a838503b6 0x2c04380030ba2 0x6aa00ac015070a 0x57c3d140878406) (w 0xeb60b881a2870b 0x1c3fc8317071d 0x184600386a48aa7 0x10c41d3817703e1))))) (q (q (q (q (w 0xfc17241f18ffa 0x9b413782de8c3b 0x9c4136833c8c43 0x1fa41cc87fc8d4b) (w 0x253a206c28b081a 0x72435946e98eb6 0x1e8e05688be8d67 0x188c32c82b10819)) (q (w 0x115637584548f5b 0x17c2375c1810d99 0x21ce49487f187e2 0xd0a07dc0fb0b95) (w 0x174a43ac01d0032 0x14b42fb85c51176 0x10bc0b781f490f7 0x19d2217c46f067e))) (q (q (w 0x1fcc28b487f88be 0xb2c47584128fe7 0x1d4c18e837d058a 0x1eac2e184550dc2) (w 0x16dc2c484e1047e 0x13a222ac46f06d6 0x175c2c885f5126a 0x1eae183893c8ea7)) (q (w 0x1cbe11f868d0e5d 0x1cbe397878b0781 0x1622217c0bb085d 0x1cbe2db851b0e5e) (w 0xfdc29287cf0991 0x222e1fb85ca8f9f 0x1bec28f47cf8f9e 0x1cba447c5d71172)))) (q (q (q (w 0x1f3e31c87ab0f9e 0x145c295893509a9 0xfdc3a9489b8a3e 0x145a45cc42f08be) (w 0xefc45c48d38dbe 0x18e43e7842f08aa 0x1f3e22f87ab0dfa 0x4d427288c30a3d)) (q (w 0x1bc40df8412826b 0x1f3e22f87ab0f9e 0x22e62fb83f70b89 0x25123e7c45f0f9e) (w 0x67a461c517047e 0x6c0dd88f782de 0x8fc10e895102fa 0x24f607788bb0b22))) (q (q (w 0x17442c581fb0c89 0x230c49e85c70abe 0x1bf439783bf08be 0x1cbe3e7845f06d6) (w 0x21fc3c786f71115 0xdf418e833f0156 0x117c237872f058a 0x1e3e49985b68e5f)) (q (w 0x21fe2eb812b0b21 0x21fa445c12b0b15 0x1e3c22f892107ee 0xefc44d472f8e5e) (w 0x24ce22f86fd085e 0x17442c5893509c5 0x1d4c45d89358b8e 0x11541df842f08be)))))) (q (q (q (q (q (w 0x117c37e842f06d6 0x139249ec72f1266 0x24f437c858d0246 0x117c37e842f1266) (w 0x1e3c22a442f8e5e 0x1d4c44d89351176 0xcfc3a380bb0ec6 0xc0c1be831d064e)) (q (w 0xdac397842f058a 0x10be3e7845f08de 0x117c0e186a30901 0x1154217887a88ab) (w 0xdfc22f836b0f9e 0x162411f859a885f 0x166e44785c688ab 0x2472397c8bb0a4d))) (q (q (w 0x166c22a875387ee 0x1bec28b47cf88be 0x222e445851c911f 0xfdc43fc87f0a49) (w 0xdac3e7878f1137 0x117c45c842f08be 0x247649485bc8f9f 0xdac48e87530b35)) (q (w 0x844054475388be 0x138426080a98052 0x16dc28d81250252 0x2a4264491d822e) (w 0x1494092812909d2 0x45c48e859b07ee 0x1f3c22f836b0ea6 0xfdc2b940a9885e)))) (q (q (q (w 0x2a422f842f8afa 0xdac2cd40a988c2 0x22ec296475388be 0x8fc07d47cf8ba6) (w 0x5cc47c40fb8b16 0xdf4162845f0dfa 0x171245dc0a90646 0x4ac211445588aa)) (q (w 0x21fc154888f047e 0x17da07dc0fb070e 0x22ec22a80fb0f9e 0x2a41a3845f06d6) (w 0x6fc47c42a98ea6 0x2a4191837d058a 0x6f404244238552 0x49426084e10052))) (q (q (w 0x146c3b981170252 0xc8c1be82cd058a 0x1d5c39785cc859b 0xb341a3836b0fe2) (w 0x117c3a982a90846 0xfc42bf40a98152 0x2a42b988bb0553 0x9ec4ae40a988c2)) (q (w 0x1bda054c0a904f7 0x2a423842cd815a 0x9f413f837c8847 0x13060df883488ab) (w 0x16243a9c3f70b21 0x172c1fb85b48ee7 0x1fc62dd85b68f9f 0x1fc41fb85bb0bad))))) (q (q (q (q (w 0x171a3f8c9210ee6 0x1fc43e748359116 0xb2c38e47f18152 0x1a1a38ec7750722) (w 0xfec2c74687858a 0xfec2e447758b12 0x1dd42dd888b8b6a 0x1fc438e8673104e)) (q (w 0xb143ef47f18152 0x223e3a284108fbf 0x192c08082050cd5 0x4061bf805d0036) (w 0x2502325c7a10781 0x75a45dc007012a 0xc9c21b88bb0202 0x6e4343837d063a))) (q (q (w 0x1c7449788270036 0x40622a80a90c96 0x75e37687df06f9 0x40610c81010fe1) (w 0x17ba343c36b10f5 0x2a4343871d07f6 0x40608086878b8a 0x1bb649488730b79)) (q (w 0xfc42e647df8202 0x1c742f4487b8b6a 0x4063ef81010152 0x146a25fc095097d) (w 0x221a2ddc5890b76 0xfc42fe47df841e 0x17a2494c5c5123b 0x3ec2cd49338dba)))) (q (q (q (w 0x16dc2dd85b481f7 0x13843b5851a8b77 0x147249ac34706d6 0x19bc07d476b8ed6) (w 0xccc1a3836b0b76 0x9ac22a83610002 0x108c19680a90e12 0x1ffa07dc1010646)) (q (w 0x1ffe09e85bb8422 0x1ffc07d871d1265 0x181c1bf83610002 0xdf416584550152) (w 0x3ee08083230846 0x103c13584510865 0x24d42db437f8f16 0x1d5c39785f0881f))) (q (q (w 0x1dac2e344518b36 0x103c228836b09c6 0xc8c1be82cb06fe 0xdac1a3832d0c0e) (w 0x40421180fb06b6 0x24bc00d40fb8152 0x17a447c81b9065b 0x181c07d871d0fe2)) (q (w 0x3ee34381010152 0x147a080c2890c61 0x4c42c68501023a 0x16dc1fb85d6823b) (w 0x28c05a80d886ff 0x146c1778526881f 0x108e02f84f885df 0x114608b88d90269)))))))) (q (q (q (q (q (q (q (w 0x164a22ac13f11b1 0x9ec07d459b8c5a 0x15f41f6857e81f7 0x1eac1db86fc8be3) (w 0x18b40e0870e8c5b 0x14e60b185388c5b 0x15bc2bb812b0a29 0x9ac05481d68d0f)) (q (w 0x24c20ebc6ed0c5a 0x58c1d4462d82b2 0x60400842918522 0x2a438e82768dfb) (w 0x8ba07dc0fb03ae 0x8be12a81a7046e 0x95616582bf0cd1 0x5bc02f87ab0829))) (q (q (w 0x67c0d081570022 0x10dc0ea85e9036a 0x9541be831d064e 0x75c05481830e3a) (w 0x75c38e832d01f6 0x8bc12c40a98152 0x75e4ad85dc81f7 0x8be2b0812b0a25)) (q (w 0x170a054c27b0151 0xfdc2fa42558da6 0xb541c4427b8b86 0x2f400842d586d2) (w 0x14ea193c1f51052 0x7ca196c8770766 0x12b229dc155103a 0x39408844ad877e)))) (q (q (q (w 0x84c2a184ac8cd3 0x22dc48844ad877e 0x43c37b88c08a87 0x1c7607385ce8da7) (w 0xbe403087c30819 0x1cbe36b86590706 0x1032308c0190c21 0x1d8a3abc38310ea)) (q (w 0x124082476b911a 0x1eae1b885ce8f17 0xd2e1a5834f0935 0xd3e2e780e710cd) (w 0x180224dc7ab0711 0xb923d5c5810dbe 0x2f434247f180c2 0x20a61b886008d0b))) (q (q (w 0x151e1c180bf0a8d 0xcfa422c84503e5 0x2412433c8bb0706 0x4ac294487782e2) (w 0xedc105817a911b 0xe0c2aa417b82b6 0x2943c4807e8aab 0xffc2e048bb8196)) (q (w 0x41430380e09183 0x456077811491f3 0x4a427687d90999 0x165408b8529024a) (w 0x181c042488d911a 0x176a498c0d91223 0x3bc2e7488d911a 0x24d632085289267))))) (q (q (q (q (w 0x24f649280690021 0xb9a090c12109b9 0x25160ce89418f8e 0xea231ec4630c79) (w 0x1642c6494782c2 0x253e0da801a929b 0x15621d0c3b30741 0x7e445f495b8d3e)) (q (w 0x3400784a892bb 0x1be4091858c92cf 0x504369857492d7 0x1b4e1fa85d68283) (w 0xf561ea82bd00e5 0x2242346c68d0b11 0x1d640374891840a 0x1152345c68b02aa))) (q (q (w 0xbfc20944558496 0x18c013808292db 0x25c6028811092df 0xc0602683010109) (w 0x8ca4b9c0a30209 0x12bc3ee42338496 0xb641d244af82b2 0x113216cc1a3082a)) (q (w 0xf141b443a583fa 0x8fc10e436988da 0x25d60c0853a878b 0x5540d88205107d) (w 0x7dc42849778b56 0x18c2658527024e 0x12644038155075a 0x25dc2c98975039e)))) (q (q (q (w 0x21440c186ec90a3 0x73c24c83ad00d6 0x7d40aa880712ea 0x48c08941f582aa) (w 0x2f405f84988247 0xcd4316480783ea 0x49c08947cb8f96 0x6c426585270b26)) (q (w 0x6940cf805100be 0x201c0fa80ab0302 0x7ec2b741f582aa 0x3bc2bf48078b06) (w 0x1ee413248518b9a 0x6d43ee47b98412 0xa7e14f830892eb 0x212a4bbc0ab0c49))) (q (q (w 0x5a4314484b8276 0x1f524bcc1830342 0x19c02f87dd072a 0x25ee4bc81830366) (w 0x36a4bec1f90d91 0x1c203ac0dd00ea 0x4ba038c7890d7e 0xb5c08b825f0226)) (q (w 0x7a402880ab0f72 0x44c24842d783a2 0x226403485e88f73 0x16923e5c7cb0302) (w 0xb5c3dc897f89f2 0x1440e780110156 0xff4314854085af 0x7ac33e84950942)))))) (q (q (q (q (q (w 0x2fc16b81cf0022 0x175409284e6839f 0x25ac28f42d78a46 0x22722a0c6f909ca) (w 0x7a60e881e9077e 0x73c0c081eb0349 0x6c0e7c1cf0f96 0xf6a0f5c1e91272)) (q (w 0x214c28f42af855e 0x18e4079878a8cfb 0x1cda3dcc117023a 0x7ac1c181e9039e) (w 0x7441068844839f 0x1543db41e9839e 0x5a4262851f03e6 0x45c12f805d037a))) (q (q (w 0x224400d41bd84c2 0x1743cf41bd837a 0x9860d8888083d7 0x92c13081eb0035) (w 0x7440de82370442 0x233a0dec1e9040a 0x6f40f6815502b6 0x236c41f415b840a)) (q (w 0x6c40aa8205120a 0x231c2ba41bd88de 0x1a2a0f4c57f0b0a 0x6c4127890d12ae) (w 0x6f41c182091122 0x240c46841bd82b6 0x81602e851e83d7 0x93e08b87170269)))) (q (q (q (w 0x93a0f5c1eb0b8d 0x812127c1bd0002 0x56c2bb801b03d6 0x6c02e824f037a) (w 0x6dc132405d837a 0x204c389886e837b 0x7ae0d881db0412 0x816136826f05cd)) (q (w 0x82617382bd05c9 0x21920f5c1eb127d 0x6fc0ed84ad0e26 0x1760ad805d03d6) (w 0xa920adc1cf03e5 0xc3c0e7c6bf0c3a 0xd120edc28b0ef6 0x7ae1458315017a))) (q (q (w 0x7b2127c8d50979 0xb4c439415b82b6 0x986231883283db 0x1fa20bdc1c102f5) (w 0x9f408043458d4a 0x187635287468203 0x1eb2206c3830819 0x5240bf468b8d4a)) (q (w 0x27604e88668293 0xb20bfc39b0761 0x7c4382402d84fe 0xe6e09d88ba83e3) (w 0xa0edc38303b5 0xe0c3454003888e 0x25604a809c8763 0x7c2016c3030059))))) (q (q (q (q (w 0x340ed409d8516 0x7c61d987d083b7 0x1f9a181c6c70a25 0x1444a0444785fa) (w 0x109e213833c8d17 0x7c2363c3ed0bad 0xaf415941f18742 0x4b444284e48567)) (q (w 0x1c5e07382d4857b 0x1b0e3ea86c312f1 0x23b413b863d0852 0x11bc1c183ff0036) (w 0x60c40e87348853 0xffc00d85e904ee 0x1cd41c8854e8e6b 0xb5a214c3830852))) (q (q (w 0x175408b89530b76 0x158c47987748a9f 0x744119819f038a 0x140c13b81830c7a) (w 0xb5438b80e301de 0x6c49081b50a9e 0xfec2ea85e907fe 0x17242ea85ef06e2)) (q (w 0xfec1c1846f0bda 0x1c5e1db87ae8467 0x1d40e286cb09d5 0x1264037843b011e) (w 0x159c19d8333066e 0x218c41f83a90eb2 0x1ebc0ac848302e6 0xa441c1892108de)))) (q (q (q (w 0xfc42d583ff0036 0x8cc1c887170bf6 0x1d61ff801b07e2 0xb5407180ef0851) (w 0x17542f7854f06e2 0x248403a88ed0b92 0xffc00d83fb0706 0xf040da870e80eb)) (q (w 0x6c03a86ed0467 0x6a03ac38307fe 0xe0c37688d70466 0x45c2dd84e08467) (w 0x1742ae86350c82 0x16dc2da86370b12 0x1df404a433b80a2 0x44222879904fe))) (q (q (w 0x5ac0ab84350fa2 0x6141e4815502b2 0x218c0d081a30822 0xcec237859d036a) (w 0x248403a82330ae6 0xdc423640958706 0x8dc20883df0b8a 0x60c0da889311ee)) (q (w 0x16dc2da859d012a 0x256119838300ea 0x1c2414083eb00e5 0x11bc340831511da) (w 0x17a41c8829100ea 0x1ce1198383012a 0x11bc03981851029 0xe0c04a85e90722))))))) (q (q (q (q (q (q (w 0xedc30b40738466 0x24e4119892f066e 0x2561c180730036 0x55e1f283d50db9) (w 0x171422084d30e51 0x25421981570506 0x24e40928391094a 0x400d84e1125e)) (q (w 0x16d42db823300e6 0x11bc49080750b3a 0xd408640738706 0x160a01ac0f901ea) (w 0x99203ac4db0406 0x234c29640959092 0x3bc2b940f58a2a 0x22ba0abc51b0b6a))) (q (q (w 0x75421d42338176 0x5a43a641d5862a 0xcee01d80f8866f 0xea6003800b00dd) (w 0xf5614187891275 0x472119c2330001 0x165a1f5c1170212 0x201c2ab41d783ae)) (q (w 0x164c0fd85fa8823 0x1d7c2fd44298ace 0x1c52219c5c30bba 0x159221ac4d503f2) (w 0x1372222c55f112a 0x177a241c58b059a 0x6bc25a44a58dbe 0x3d607a85170a4e)))) (q (q (q (w 0x103a06bc0b501ad 0xf24480454f8c32 0x9cc0aa8899107e 0xccc22e4617836a) (w 0xdc42e2462d8c5a 0x1b761a387288c83 0x161204fc0b5013d 0x92633b84f70492)) (q (w 0x16d201ac035020d 0xfec2f646418c82 0x11843b446778b86 0x61449e81a48e13) (w 0x22840b080b30fda 0xff400d470f8fea 0x1c5e15582610e2b 0x1cd62c983ef0b1d))) (q (q (w 0x87c11f81c90c01 0x181c2554737843a 0x6d448b43238646 0xe2c17683768957) (w 0x6440a442ed870e 0x1354101852a86ef 0x1d36475852c8e8f 0x74c41784530871)) (q (w 0x10ec192846f0f3a 0x74c18a81eb04d6 0x6a192c0730f3a 0xc9443c843b87f2) (w 0xc8c3e244538a4a 0x1aac20a43238766 0x14ac45682628d57 0x1e661fd84e08efb))))) (q (q (q (q (w 0x13da3cfc3f70a09 0x22d42ba80e701d2 0x3a63cf84fc81cf 0x10323cfc9650abd) (w 0x188c32c82e5007e 0xef620c83bc8f5b 0x1f2e42682c70de9 0xf661c8845f07b1)) (q (w 0x1cc1878355067d 0x1fa603987128fa3 0xa2c383c2b10e0d 0xa8c1414807881a) (w 0x1742a042a38816 0x48609081128817 0x362409c3710b31 0xdc43d3482f8636))) (q (q (w 0xa7404e85528f4f 0x2760c98165000a 0x13420b2c00710d5 0x64358419380aa) (w 0x1ac61fe85ee853b 0x20ce29189510b91 0x4141ba88b708a5 0xc44381895f014e)) (q (w 0x1f5c161840b0036 0x574028806b028a 0x1cfc3e1835b06ae 0xe3c3fc86f30fce) (w 0xe0c2a380bf051a 0x1e02e8009000e 0xbdc00487c30a8d 0x2743a88007800e)))) (q (q (q (w 0x29e05f86f2813b 0x1a44012807b05c9 0xe0c2a380bf051a 0x1c035815f0346) (w 0x1c04e801a800f 0x1ee190882e800f 0xe1204ec6170311 0x1d241ed415d800a)) (q (w 0x1a4375415f8562 0xdd60dc88648587 0x13f21c2c1770745 0xfc42828503100e) (w 0xe3e27d83ed07de 0xe3a1edc7b5067d 0x140c2aa83830172 0xfc41f784f509fa))) (q (q (w 0x100c1a3882307e6 0xe3e28585010d2e 0x11b2205c1831029 0x1fcc2934405880a) (w 0xa6421381ca88a7 0xed4039877f0506 0x1f0c3c087630506 0x72e1d983a10f96)) (q (w 0xa0a1dac1690ff9 0x4943b244278412 0x13d647082e488db 0x62227dc45f11dd) (w 0xaac1f284131082 0x109a0c4c2f709f6 0x1c2425844278516 0x8dc09787e30a16)))))) (q (q (q (q (q (w 0x5dc431866b00a2 0x4f434b864b10ca 0x4be350873b022e 0x12c63fe828b1289) (w 0x50c12581770cd5 0x1e4a097c12f0d42 0x19ac11b886300ee 0x4bc22a86970d46)) (q (w 0x102a03bc6a10e8a 0xd3c276412f88c6 0x13b21a7c05d0ad2 0x223446e440b8eca) (w 0x11562a8880f099a 0x11543b0871d0a11 0xfcc2fc44558a52 0xfcc2a844fb8aa2))) (q (q (w 0x185e12587be8a07 0x18042ff866d0bb5 0x4641fe85eb0766 0x13b447d85290c2e) (w 0x15431f41198b9e 0x1742b481170a52 0x13ec08c84cd09da 0x13ea02ac55108aa)) (q (w 0x14a202ac0550ff6 0x115402a8509069e 0x17ca02ac5511182 0xd042f5411987f2) (w 0x17041f983fd0bf2 0x1a0c26643418aa2 0x16042a885290682 0xffc2ed85cf00aa)))) (q (q (q (w 0xffc2a840558aa2 0x46608c85508683 0x17ac1c383470761 0xbfc1fc83fd0be6) (w 0x17e441483410b82 0x13b409b855107e6 0xd062e780550b2a 0x7dc101832d0bfd)) (q (w 0xff42f580550b2a 0x13b409b81ab0aa2 0xd0426680550b2a 0x1562a885030bf2) (w 0x176a043c137010d 0x1ec42c0405580aa 0xffc32c85c0826f 0x6ae2a883fd0bd6))) (q (q (w 0xaac14586190f59 0x15400085ad0356 0x17041fe85eb0232 0x180202ac55107fe) (w 0x173c02a82e90ee2 0x101a02ac88d0bb6 0x1c844bc411986a2 0x14a444680550156)) (q (w 0xcb61da87ea8357 0x1540c088e7072e 0x6ae0d589090356 0x17e21a0c2570b29) (w 0x1543f583ed12ea 0x6d416c434f8be6 0x1da16cc3b702b2 0x66435040778372))))) (q (q (q (q (w 0x242425887ea8763 0x6ac02a834f072e 0x7c00c8628869f 0x1fb4049863c88ab) (w 0x6ac1a78455092e 0x17e2049c0550b5a 0x17cc48483ed05b2 0x6ae02a8183072e)) (q (w 0x39412186b500a9 0x160430085090a52 0x17e40dc834085b3 0x90c02a85eb07de) (w 0x18042848117034e 0x69c12182568683 0x17044bb8700869f 0x16540dc85f907e2))) (q (q (w 0x15416c8341069e 0x14242948601022e 0x14433442d98b02 0x142408b852905b2) (w 0x44429442d98b02 0xf142ca434180a2 0xf164bb810e869f 0xbcc24d44cd8682)) (q (w 0x1540dc88170bf2 0x1e6a179c2510bb6 0x102c29442d985b2 0x68c0b58265027a) (w 0x15410c82d90682 0xd3c179805d0ad2 0x205c39d42d98c02 0x4ac09484ed0b2a)))) (q (q (q (w 0xbce02a8117024a 0x1540c181ab0fd5 0xe5413087ea8357 0x6ac0d087dd05b6) (w 0x6ae077858100aa 0xfec0c187dd0bd5 0x16040d585c11212 0x6ae2e7805501de)) (q (w 0xb6e0d581b500a9 0x5a40b982dd074d 0x173c077858112f2 0xfc41f685c10be6) (w 0x6ac02a82db0bf2 0xfbc0da85f885b7 0x1540d582db0bd6 0x173c41482d48357))) (q (q (w 0xe0c2e081ab05e6 0x25020d5c5290bb6 0x105216dc2e7008a 0x24cc16c42dd90c2) (w 0x2234049858105b3 0x24e0be85290356 0x1fac1cb81ab0961 0x1892179c0551212)) (q (w 0x15404982f300d2 0x1afa049c7eb1212 0x10b40d585ad02a6 0x1442b4893509da) (w 0x20dc47384970342 0x1fac02a819f02c2 0x24242f983ed0bf2 0x5f416c40938126)))))))))) (q (q (q (q (q (w 0x14a444680550342 0x684028894a8343 0x1ec4294888d0b02 0x1eaa049c0930356) (w 0x6e42ca847108c6 0x69c0d5888d00aa 0x223426640558126 0x17ac1f885c10a52)) (q (w 0x15602a85f907de 0x14a40d58933026d 0xcb4484405580aa 0x176c0498055072e) (w 0x24e40e88a080ab 0x10fc2cb881d02b5 0xe3404981c5083a 0x60c4ba8161025e))) (q (q (w 0x74402a859900ba 0x24e0c1809300ba 0x15bc28b81150b15 0x19c402880ab0126) (w 0xc9a08ac05d0cb6 0x5842c38115030a 0x5dc302411580ba 0x4de0b0881b02e6)) (q (w 0x68609b809310ed 0x16241f8809d0b25 0x12fc3b387050eb6 0x684302819f0eb2) (w 0x5840498115026e 0x1ba2049c05d0a7a 0x20ea04ec093072e 0x89c42a82311042)))) (q (q (q (w 0x161c04e82290442 0x24c1cb864702c2 0x228204ec05d0a7a 0x24c1cb809d070a) (w 0x12bc02e853d02c2 0x174049853d072e 0x2ac0598120813b 0x145c32881d30cb6)) (q (w 0x17429e806b00d2 0x21b403740b3813a 0x14f40bb8329003a 0x7602e84bd0166) (w 0x74037c1b50c09 0x164200ec05d0a7a 0xfc42c9411587da 0x2cc2c4801d0243))) (q (q (w 0x162200ec05d097a 0x5cc19483f10516 0x58400e81a30b26 0x68c0da805d0a7a) (w 0x17429e8161003a 0xa2c02b8588803b 0x1740b983290a2e 0x740b080510346)) (q (w 0x7602e853d097a 0x7402e81b30a79 0x19440e983268167 0x7405987590a72) (w 0x161c29e8161013a 0x2f4328401d80ba 0x1cd2059c05d017e 0x2f620083f3003a))))) (q (q (q (q (w 0x112209bc3f109d5 0x1c4c02a41a1887e 0x74614587ac8357 0x1d2c34f8363083d) (w 0x124a110c43f0392 0x1392113c36d06de 0x1e6427342318f0e 0x13ac1f984d685b3)) (q (w 0x152179c76f11b2 0x15c2ae40f781ee 0x15c2e143298972 0x9bc130432d899e) (w 0x118402a426184e6 0xd3e38180548683 0x174a1b1c1c312d9 0x1fa402a440b90d2))) (q (q (w 0x107e3a286a0883b 0x38c36689710a55 0x142c08f85dc88c3 0x1186078852b08c2) (w 0x49c02881130a55 0x14ac0cf81b10b2e 0x49e3668067099e 0x124e0cf81b5040d)) (q (w 0x124c41c82fb0469 0x67c0b981270156 0x1ac24f84610b5e 0x244a093c9190d9a) (w 0x13bc06e86190e2e 0x79c04785af015a 0x16bc11a81c50fda 0x5b40a8852b103a)))) (w 0xe4c0ac83950bda 0x1b34035849f08c2 0x49c0aa856b1232 0x11f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14966702233),(1,8486502173637977514081),(3,136903090692231),(10,74961887318280648151580769),(11,1324114368627269655),(13,1425454),(14,127005874454574),(16,122060287918215),(21,62871558931738411075223692),(22,72845750544066088493662353),(26,66497856892333821558685842),(27,6494024117452704669832),(39,544755278406032920444406988938),(42,1982578),(44,1004403328727646255),(46,1581239),(55,1085494516138827951),(56,8892285521560992071823),(57,1990879),(58,9150422813657874776121),(59,72846414577305448010981467),(61,7859263322892843270280),(67,4464548950738848653329),(70,66498742345056558871937164),(71,75567014243322822305071224),(73,1058472918306521134),(74,8633945523490546639008),(78,1089998115698114606),(79,7748434236364347834515),(83,113811735560327),(84,16309264590),(87,117570471175457090184601610),(88,136905372401817),(89,100615448510528),(94,105565398114368),(106,14564114486),(107,6789108968389117878408),(115,102265050619931),(116,128656686153756),(117,14497112087),(122,8855301948773285232670),(123,619007802780847642612710465567),(125,619028659444811953929548398624),(127,6862837339606965542934),(128,122059280818311),(129,16108044318),(138,128655746277440),(140,36574175444388092634726425),(141,10470162465),(142,12886179873),(144,131954280882240),(145,292751019887214606),(147,74961038610422873581731960),(150,85772108308513),(151,1080993118353318063),(152,105563586043937),(154,10201727009),(155,131951596527640),(160,837755294745616406),(163,8523395675534191108231),(164,32040223802814887383883786),(165,7969817686545534206097),(166,49482385825851),(167,1819509228529090594),(169,122060086124691),(171,113262180548635),(173,1121499123901980838),(174,8634008573885799587975),(175,75566571647585086510588043),(178,8929061901823173116039),(189,1085494516071473297),(191,33853797224871843798024226),(196,4929222291819169870857984336674954),(201,648586519216644111),(208,563016481593163864),(213,15772401778),(214,4612194960923368480800),(222,869295894897623185),(229,1121529914053157040),(230,11289920815357093109778),(231,72845971941027068562129035),(232,8523395679932305236162),(234,1126033512673534099),(235,136352327729185),(237,8966203114341128593547),(244,8855274904082622922784),(245,8966158073396448387219),(246,16108044367),(247,1117012018358452376),(248,1121528813870055600),(250,1080966727188471920),(256,113262180384815),(258,122059683815566),(259,136355549855864),(260,999912930488664206),(272,37783396492986988374745143),(273,999912929817378960),(275,117269494288334069109948482),(278,6936818044912077586578),(279,100059920646177),(280,83567246057496),(281,14966775961),(286,436884901942657053),(292,102265050898493),(295,58033752292051645559463958),(297,562985691509096496),(298,1117025762320228430),(302,15436726396),(304,129205704024239),(309,15705358563),(314,14794739153262386675778),(315,126457663143994),(317,136355147006072),(328,127008761045127),(329,1035941177416278150),(333,9150584976239540502678),(334,999913480378310791),(335,1080983221607956624),(336,127007620407462),(337,8966176092743431454914),(338,72845971941027068830597314),(340,131953878229050),(343,9224435015573210218635),(345,128656887890123),(346,136905439699145),(347,128656552321162),(350,85772107784223),(353,113812004266123),(358,3357573164031870754841),(362,3579082731498452025370),(363,126454038577185),(364,126457662865432),(365,8634076139426088837262),(366,1085481871218172046),(374,1010196854678518973768973959200),(375,1080977166776803358),(377,7121289977152964534296),(382,954878033860771985),(384,72845344589573134576918664),(385,864791192133902366),(387,117112015798416),(392,133055471313042),(395,133055135768722),(401,75264561580636860170436802),(402,1094503366204514451),(403,7158160957199395111050),(404,7600878292668978028559),(406,9150512881256066441231),(411,12282372246),(413,102264984453263),(416,16845856882),(418,999917877820973194),(421,123314123386405014953541657),(423,14899699826),(430,1121515617918664857),(431,9224457533572756660429),(433,1085497266461483153),(434,132506990731457),(436,4612167954171158822938),(442,1121528814071455919),(443,32040223802816536785543178),(447,15705161824),(448,1040450825162973326),(450,127008761127078),(455,9150287690829002579996),(458,16242229475),(459,16242262243),(460,124804368777350),(461,4888541082671279103404165731303564),(462,277331515939597768003812868140),(464,136905372786883),(466,544999332492271641),(468,113259563843727),(470,101716570980494),(471,1094477526070542490),(472,8892384613395902849191),(474,127008761307313),(476,1121529363693281496),(478,1121528812863561843),(480,15705358542),(482,8523328085244151848986),(486,1130528314731618442),(487,138004951490731),(490,8892285518812213018769),(491,75566792792319196463841419),(492,1094503917570711699),(493,8191327228717710598194),(497,292766414929133593),(501,8117432186925086769185),(513,37783396492999085485949016),(514,563012082002788401),(515,4169401058205087760416),(517,405356405412061213),(518,8523368653385798598790),(519,7969714102104837218440),(520,9150449853955188408377),(526,1925234),(527,1085496166010192032),(528,116006195052594),(529,475421870977296535680889659425),(530,8670969627573507727499),(531,69823657391990495759581326),(532,9150666030035837517881),(533,134704335896755),(534,8892384612848361922736),(535,128656686399546),(537,9150666037728257966112),(538,45943793268259237969453086),(541,1425515),(546,70728875625310719335432246),(547,954876933476327559),(552,869298093920813089),(553,72542633289584446112251921),(554,1058448728514551943),(555,8191331766408306016398),(556,292759816382890001),(563,20771540470983943131799324541116284994),(566,436879402505289753),(569,14351864145614343323654),(570,544999333096251417),(571,1747451634491162658),(572,127007485812883),(573,1842027226665943074),(576,1085473625417687185),(577,58034047439963423525568543),(578,1328616869145706530),(579,14647165200672710262850),(580,131956831895610),(581,14942313105852063088706),(582,8929061901822569136274),(583,3186995),(584,80273610948638),(586,1035908187906162790),(588,1080944184179867760),(592,1053968766440915078),(593,4612231017210325721117),(594,432381302315286560),(595,436899193714614294),(596,657604719695413264),(597,136905372598447),(598,136905439977665),(599,127008761045162),(600,579425762190568947732821926026),(601,1080925489730166817),(603,15503999183),(608,136905372475552),(609,102265051127866),(617,9150512885652569923662),(623,684627416971264024),(634,549708249223172612046008352799),(636,7084207325725359611937),(648,16712081561),(668,1040428282691068039),(669,100617059385494),(671,102262903136283),(672,12886147105),(673,837755294745616398),(674,116009685147786),(675,118761148833927),(676,111612913737874),(677,128656686366774),(678,1116992773347090489),(679,61662374857708949526962312),(681,133054799724679),(682,127008090218646),(717,8855301932278463569979),(733,106114617442457),(755,8892389111500119351435),(756,16108011726),(760,131957100331066),(770,1040432681274704047),(771,121510599205058),(772,999912930287362190),(773,16108011694),(774,1117019161626460249),(775,1117024659184681049),(776,133055806300295),(777,8670969627573977735313),(778,837722313356206107),(780,119310703411353),(781,1035930175721955355),(782,8486502191785020342472),(783,544971292731129894),(784,122059751022787),(785,118761216139399),(786,127007485771918),(787,53332219789342),(788,1058448728514674830),(789,114905475383328),(790,9187523510829466452143),(791,62679277158430),(792,999911280751091847),(793,16108044518),(794,409860003831472142),(795,3579078213603831308302),(796,12886081569),(797,8965991420966902775942),(798,1058448728716075162),(799,247715573772001294),(800,113256207982670),(801,562985691509096480),(802,4612122903329330626591),(804,136904768495769),(806,80273610948698),(807,80273610948732),(808,864771402066083904),(809,80273610948704),(810,837749804301860922),(811,2454431560583041301546289728946210),(812,127007553347786),(813,1040432131183337622),(814,136905573728409),(815,1116998272918749241),(816,16107814942),(817,113262583488576),(818,131955221332032),(819,14899765398),(822,4612231007314720849945),(823,132506654916783),(824,1040432130981970062),(825,15436726302),(826,15705161758),(827,136354878570616),(828,113262583087151),(829,113262583988288),(830,761886),(831,1094503917571096746),(832,927821796849270862),(833,3579078210304491118609),(834,999917878827737235),(835,105565598990369),(836,131957100691562),(837,8634076139426088566799),(838,9150512907648506642489),(839,132505715417264),(840,72543740508641409404895374),(841,16108044462),(842,15704899680),(844,15435423774),(845,131955691233424),(846,1058442681200550027),(847,517946946456313882),(848,132506856521904),(849,132506856136880),(850,14899937475),(851,7969930299079227023496),(852,563009333223710749),(853,8892267489015641309240),(854,136347294523422),(855,121510599155912),(856,15436054575),(857,4612231017209721741367),(858,6494042121949904592922),(859,616566985867583820107105140768),(860,97311141593120),(861,1121528813870317752),(862,1085473625552126108),(863,1085484072456282306),(864,1126029114626760843),(865,9224430507025847771311),(866,96216797241383),(867,15704399968),(868,252231819058208793),(869,544965794837291033),(870,11745443982),(871,16108011616),(872,128649974784093),(873,15704318048),(874,999917878425231510),(875,127007486197902),(876,7084252354570109820987),(877,999920627405652118),(878,977349845126438944),(879,562985691509030944),(880,5050916748228279694518374927654944),(881,579423041480217957366827696266),(882,1121529363693240532),(883,16712106200),(884,1089998118584795319),(886,16108044494),(887,4612095881731566354463),(888,15906717917),(889,113809520967815),(890,1121528813870252208),(891,409860003831472150),(892,105563317608481),(893,414381198463688735),(894,7158178969948368552070),(895,355801964828901393),(898,127007687565462),(899,8670969627573507973259),(900,16309149883),(901,8191327228716099788826),(902,15503999174),(903,4766938247725361725835215040094342),(904,563013732344275035),(906,1425511),(908,355801964828868625),(909,1040453573807628423),(911,684613670324084766),(912,78617229123606),(913,61057026490673648194666635),(914,114905475416096),(915,132506655146167),(916,563003285842886688),(917,544988886527975456),(918,106115221422225),(919,75264155599128906498711686),(920,83015275634714),(921,5755947154283021205534),(922,131956831944768),(923,8928516898090486415386),(924,414381199000559647),(926,562999985160208413),(927,999913480378728583),(928,1126029112546640046),(929,8191286724913869807751),(931,1116976274834137118),(932,999913480378474635),(933,563016481593065532),(934,797172872132165662),(935,1085463728873414798),(936,16108011567),(937,128655745998912),(938,563003285842837578),(939,8523368653385798639754),(940,96768768655499),(942,136904701657271),(943,508960090113040416),(945,1121530463808970968),(947,8929174493463661822102),(948,2048207),(949,9187568552323835429075),(950,436899197137166362),(952,563003285842821152),(953,128656686448704),(954,126457663193152),(955,544971293066526745),(956,113261912318006),(957,127008090243279),(958,614076596650319580820981645342),(961,1040432681274515591),(962,8892393607393635139616),(964,1085484072456175761),(965,66496823744058005491163275),(966,101709188136992),(967,113262583201825),(968,8670969628123867521163),(970,4612231017210392879133),(971,15705161902),(974,1094496769738727571),(975,837769589873172507),(976,132506856513729),(977,4243016880121228550169),(978,932325396946477102),(979,4612231017211466883163),(980,1089993170111594694),(982,69823657410005444494672066),(983,127558852821167),(984,15772401851),(985,1089998118316605641),(987,83015275634702),(988,8117432186374928293921),(989,7600896253739697168406),(990,9224453029972793704618),(991,1085473625686122641),(992,1121528813870244045),(993,136903761952962),(994,9187568552323835470040),(995,70730351734181270345859210),(996,9224462011331243327658),(998,9150422813660022513722),(999,15705161818),(1000,133604958216342),(1001,127558852821199),(1002,8670987641421523443850),(1003,8670969628123868012742),(1004,106113610752145),(1005,932341891634348177),(1006,127005405601962),(1007,136901480038553),(1008,481935743771074586),(1009,409845160357371918),(1010,69518990574998207399870495),(1011,114363102011527),(1015,75566829861463123251609746),(1016,8191291231262276198539),(1018,1040432681274695830),(1019,4612231017210728341529),(1022,127008761307302),(1023,106114617417881),(1024,72543740526655808182812814),(1025,127558852665510),(1026,1121528813870399654),(1028,927794855458488352),(1029,355810211233259542),(1030,864744460675186720),(1031,12953264273),(1032,136355146301553),(1033,864744461010952256),(1036,436899746691678225),(1039,15705358460),(1040,127008761110705),(1042,1116976276981891161),(1043,15436726368),(1045,563003285842837530),(1046,129205167136943),(1048,4612194978517701885969),(1049,69517846773262505013010464),(1050,12885639201),(1054,15705358510),(1056,4787230567801684267853193982386351),(1057,122059884773465),(1059,128658297012282),(1061,65289410557456870878118033),(1063,15705358366),(1064,1080966172666748955),(1065,6510321694),(1067,122608029384762),(1068,136904701657263),(1069,16106913871),(1070,129208119345182),(1071,128658296766492),(1076,562982392370028573),(1078,132503433502859),(1079,1053944579668443311),(1080,9261323982526869790862),(1082,122060287369351),(1083,1089973376687415471),(1084,932341339932188702),(1085,16107815002),(1086,1085473625417834557),(1087,128655746220065),(1089,15705358426),(1091,101167352135833),(1092,8892389116999019921579),(1093,15436726362),(1095,1085497265521819808),(1097,8670843516337842946223),(1099,15772278971),(1100,132503433502890),(1101,128655745998881),(1102,136905439903928),(1103,100615447625752),(1105,114363102478478),(1106,1035896640617848925),(1107,9150148073741452017694),(1108,127006546452650),(1109,136905439895745),(1112,14966014030),(1113,15705358383),(1116,15705161852),(1118,96768767647783),(1119,517946396499173398),(1121,74960485185555168917454878),(1122,16108044384),(1124,292766964819157017),(1125,106662896787594),(1126,15436054641),(1131,15705161775),(1133,137455598461123),(1135,16108011644),(1136,644064778452729887),(1137,837770698042949747),(1138,9224430507023834407051),(1139,932341891634380939),(1140,932345739992227975),(1144,4612230989720387510304),(1146,132504104468633),(1147,128104917229738),(1148,34730016632954332886450009156426498184),(1150,37783396492990288990052411),(1151,4685689757393031021134186086137887),(1153,3357663238224448061471),(1154,1089973376754573487),(1155,544971293066715168),(1157,136347495702621),(1159,8892384612848294699153),(1160,547235088747981597242526105736),(1161,136355146301543),(1162,932341891634348167),(1164,113811198918795),(1165,563013731606028348),(1166,16107143247),(1167,1121528811387027632),(1168,16309141534),(1169,16107815086),(1170,932341341542989959),(1171,16107003994),(1172,16107815036),(1173,37783396492999085485940824),(1174,1121528814071767216),(1175,15436726319),(1176,36723858606824665919647665611294736520),(1179,16106913839),(1180,16107814959),(1184,8634076139426088599690),(1185,432378001968324622),(1187,1040455772025577647),(1188,1425487),(1190,1004408282301333551),(1191,16174686254),(1192,37782289463144991374442527),(1193,1035933474257379361),(1194,837722863246729274),(1195,136902150955153),(1196,13824811038),(1197,58035154474294176209395738),(1198,4243043903368260165654),(1200,133606770761902),(1201,8854941594276937990176),(1203,107212048482320),(1204,128658297061440),(1207,62870636662092568835793031),(1208,78617229123610),(1209,66496823744058005826723980),(1210,132506654728362),(1211,127007485706263),(1212,129205167054990),(1213,1090000314990715025),(1214,292764215704543257),(1215,7195094960148791214113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577777,get4 s2577777 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577777 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17b404784631225 0x6a047c12702b2 0x25442b941278c7a 0x5b61ff85c50b6a) (w 0x114a0f3c23109b9 0x14b425a85150266 0x1a7a099c4d50a2e 0x17c3914231847e)) (q (w 0xbee12a844c846b 0x1521c9c71f0a55 0x10e402a4437886e 0x114e22f80548873) (w 0x110a1c8c39100a9 0x18ec02a44438832 0xe5e20c839688bf 0x762218c43100a9))) (q (q (w 0x106418b41d98832 0xc3e1878054862f 0x152189c31300a9 0x10642324315862a) (w 0x1106220805488c3 0xe520e9c1d300a9 0x106437243958832 0x124e20c87a888cb)) (q (w 0x1eca24bc4190f89 0x1e7402a449b8832 0xad620c82b4893f 0xf5a246c4190919) (w 0x10641dc43d78832 0xf3e20c83ce8773 0x22aa25fc8db00a9 0x1fbc02a44cd8832)))) (q (q (q (w 0x135e33f8054899f 0x152276c92100a9 0x106448244ef92c2 0x140e20c861089f7) (w 0x154a284c4190ecd 0x1064374450b8832 0x2a605480548a53 0x12b212ac41904a9)) (q (w 0x10643b544ad8832 0xebe1d780548a7b 0x1f222a8c41910ed 0x10644bd45538832) (w 0x160620c889c8ad3 0xc420edc1db00a9 0x7ac02a43118832 0x1656384805483d7))) (q (q (w 0x1522d6c4190e6d 0xc9402a407380e6 0x7560ea8054864b 0x152191c4190645) (w 0xa8c02a43d987b2 0x59620c81648547 0x1522d7c7d100a9 0x62402a41cb8396)) (q (w 0x27620c809c80ab 0x15fa0c4c41905f5 0x6e40f842fb8b36 0x107e0dc841e8833) (w 0x6e43ac816f0d41 0x17061e583c08b37 0xf2c23081810f2d 0xc9e0b083268b9f))))) (q (q (q (q (w 0x1dc2c881fb0895 0x20141d585f5087e 0xf9c2e583970746 0x8a419385650bee) (w 0x16a42e7818d031e 0x6340ac83cb0b82 0x176e1e585c10b9e 0x24b22f5c1f710f9)) (q (w 0xe8a0ccc8050332 0xd6c06043a38762 0x10fc346844a8763 0x176c45c83f704f6) (w 0xeac11483270332 0xe5c0c683a304f2 0x63c1f483e70b82 0x1aaa114c3cb0b9e))) (q (q (w 0x7dc45c827b087e 0x664163822904be 0xe5c0c683a30812 0x8941f483e70b82) (w 0x6661e585cf031e 0xd040c5886d031d 0x1dca114c3cb07ce 0x62c0d381b904a6)) (q (w 0x22e41a0842f07ce 0x1d62129c3cb0332 0x63c0c5825302b2 0xf040cc83410796) (w 0x1d4c34642538796 0x62c2a581fb0b36 0xd041e5818f07ce 0x9ec0cc82530452)))) (q (q (q (w 0xf9c16384ab0796 0x6641a0818b07d2 0x1f8c427418b8796 0x12ac0c6419990be) (w 0xfa423782f70e92 0xa6a114c3cb0316 0x42c048808b0146 0x5dc12f86390332)) (q (w 0xb3c37888830452 0x4403380510502 0x89411582790e7e 0xb8c0cd86a1031e) (w 0xbdc3a4818d0582 0xf2c0c5846f07d2 0x6341a083970962 0xfa417b8749031e))) (q (q (w 0xf9c0c583cb08de 0x249c2e5408b8796 0x15941f685668123 0x6361b983868317) (w 0x7ba0c7c3df08d1 0x34c03f419984fa 0x7be09285128337 0x8962b081290a25)) (q (w 0x8a6117880f0ab1 0x89611482250971 0x89426c81ef0ac1 0x7dc321856c83df) (w 0xdcc07442258d76 0x3c4bf40e98f9e 0x782114c009001a 0x175200bc1e3002e)))))) (q (q (q (q (q (w 0x344bf422b92a6 0x3c2a7422f8012 0x194c09484a884a7 0x9f605c865284f3) (w 0x6a14dc12d0a3d 0xfc42b342c787e6 0xc9e3b684fc859f 0x721d1c7290bf9)) (q (w 0x242c2ee43cb929a 0x986130889287d3 0x102612486d90b31 0x11c2258c0ef0d3d) (w 0xa25cc34100e6 0x2fc0b2454f82ba 0x2fe05f850a82cb 0x1842cdc4f90ca5))) (q (q (w 0x1c5429145c18c72 0x124a2e7c09710f2 0x14ac145853d0d36 0x196425a889f010e) (w 0x6c28b8491007e 0x173c00c83830662 0x21e02e809710f2 0x21c1a781db01e9)) (q (w 0x145c09c85cf0662 0xe0c24884b500ba 0x462043c0970032 0x149c373852b0e8e) (w 0x150428f889f0a2e 0xcc418f80bb00ba 0x13cc1b983888233 0xe402182e9020a)))) (q (q (q (w 0x21c0a282e705ca 0x151c24883390706 0x150428f80970662 0xc7419080bb00ba) (w 0xbfc3f841398a3a 0x124419c83830272 0x46404b83310a8e 0x4e61c181ce8233)) (q (w 0x4cc1c182fd0fe1 0x1140218317075e 0x46409c80bb00ba 0x25c19885470922) (w 0xb9a099c2710672 0xe0c099851f010e 0xbf417040878672 0x4cc04381cf80c2))) (q (q (w 0x151c19c84910232 0x21e04b82710662 0x137a08cc38305cd 0x14403086510246) (w 0x17404b80ab0232 0x48e05d83310a8e 0x17405586390225 0xb9c02880870246)) (q (w 0xff426341238706 0x4ce02e824f08b2 0x21c02e8639049d 0x10ec26441db8156) (w 0x103415881db08b2 0x18e413881950266 0xcc42a3812300ba 0x2462043c0ab010e))))) (q (q (q (q (w 0x151c1388011008a 0x21c00d80970662 0x1b4c2ea40458246 0x4ce1f9857e810f) (w 0xc3c1cb84b70c65 0x9c417282fd05fe 0xac402280610706 0xcc42a380110246)) (q (w 0x1ac2022c09704e2 0x10c08241239066 0x4ec3c540438072 0x11619c804483b7) (w 0x92620482490add 0x93e2e683ef0b91 0x21c214ec7250539 0x1452170c4710372))) (q (q (w 0x145c28984d512ba 0xb840a2804f0282 0x4d4055845501f2 0x25c0608019000a) (w 0x147c429829c809f 0x3e405580fe81f3 0x25c02280c1026a 0x13c00d87b10706)) (q (w 0x6431182e70d36 0xa0404b80450182 0x1074249831d0642 0x13e1c183310672) (w 0x195207cc13d0209 0x3fc00d87070dee 0xb9a07fc383112e 0x3fc32682b10e42)))) (q (q (q (w 0x1c9416f40ff8706 0x147c42984910562 0x3e207fc38301fe 0xac4173803b0066) (w 0xcc13c84908067 0x2e407f86390236 0xc8404b80ab009e 0xce420e8493063a)) (q (w 0x232a019c3830662 0x1ff4305404f84e2 0x3e61e683d3124a 0x3fe28a812509b5) (w 0x6417380f908e1 0x13c06087e705fe 0x151402280970066 0xcc419c84930502))) (q (q (w 0xcc212841d0706 0x213c00cc3390706 0x1d5c15084268067 0xce419887ad0a8a) (w 0x40a027c38304e2 0x1eb400c830f0d7e 0x9c401983390662 0xe5c25b40f98706)) (q (w 0x6401980f90237 0x1a416d86cc8067 0xe0c1a2811b02ce 0xce400c8045003e) (w 0x10c08e401f8662 0xb6c0d24043822e 0xe0c19c883d00d2 0x641cb801f0ffa))))))) (q (q (q (q (q (q (w 0x1ff43a184a0808b 0xa0415b8397003e 0xe0c19883390926 0x7e04b80450032) (w 0x1bdc2f840458b2a 0x74431940f98122 0x9c409c80f882cf 0x640558045061e)) (q (w 0x11619c801f0066 0x1a416d81b111cd 0xe0c17e86390d26 0x7c18781390032) (w 0x11602282710672 0xab401c802b0505 0x59a015c061039e 0x641988383008a))) (q (q (w 0xce400f830f0272 0xbf4015404584e2 0x9e405c81348057 0x3e4345811281f3) (w 0xce41c180970156 0x111c02280330032 0x128400f830f04e2 0x1140278019012e)) (q (w 0x115a00cc01f061e 0x7e1c1833506aa 0xce229826b0871 0x84413281bf0c15) (w 0x1dec06087ff027a 0x11602e80050032 0x4f447c86590c15 0x12e02582ad001a)))) (q (q (q (w 0x4e4025803b003d 0x344067861906aa 0x1ffc0228335019a 0x17400280c1001a) (w 0xec2dd89228077 0x17400280c1027a 0x11609e88f48077 0x17400280c10076)) (q (w 0x12e36883868077 0x13e1f281bf111d 0x25e46287a1010d 0x6c21d83fd0c5d) (w 0xce0198436819b 0x196420982c10c31 0x642aa40cf83a2 0x3e63e180d18ef6))) (q (q (w 0x65c12c41398f82 0x1f7444487ae82cf 0x84c20c4197876e 0x9a41338754834b) (w 0x73e1c18840837f 0x115a0e8c391096d 0x1bca133c06b051a 0x6fc2d8426980d6)) (q (w 0x19620dfc5a30b3e 0x442138c0d10c0e 0xe5a02dc05b01da 0x15fa14ec34108c6) (w 0xbfc03641f583ea 0xe0c36b86590a06 0xdf418e86da8543 0x24bc4a785e8856f))))) (q (q (q (q (w 0x1634415858a8583 0x1f5c31585d885c3 0x155414583470c32 0x2ac05684eb0002) (w 0x44c2b385ab032a 0x10a40ca869302ce 0x148a0b3c75104a2 0x1192172c5ef0fca)) (q (w 0xf5a173c6f5060e 0x6c23787d50d82 0xe5416983ff0782 0xb5c3ff8952860f) (w 0xb9429180ef05aa 0x15ec0e4825d06e2 0xb4c1ff83070036 0x1e42183c5c90ac6))) (q (q (w 0x1f1c36b431f85fa 0x149c09585d88663 0xffc09343358b26 0x7e43d1412783da) (w 0xd1620e869283db 0xb8c31282ab0c65 0xdf620e86ec85c7 0xebe2bf823f1191)) (q (w 0x11c21e6c8bf0afd 0xe8c2e643d388c2 0x149c02e85930256 0x1cc24f83470bb2) (w 0xf5e09e872c8747 0x127402d805305e9 0xdb41138487015e 0xb8c2df405b837e)))) (q (q (q (w 0xe2c174805b0e56 0x2ac2e685e30a6a 0x186408880510572 0xc54055833f001e) (w 0x43c05684eb00e6 0x159c29385d90bf6 0xe1c2ec405b8746 0x8441eb405b80b6)) (q (w 0x164c27584cb0a0e 0x4ac0928129023e 0x16e2ec852700b6 0x183c08fc0b5067d) (w 0xc54039805b068e 0x13ac1ad811e80b7 0x1cc18a805b08da 0x176429383a30ace))) (q (q (w 0x27e18a809e80b7 0x122a08fc1bf04e9 0x6fc2394211837e 0x9d60df8656844f) (w 0x2ba15cc1bf0739 0x6fc23340af837e 0xbd60df834a85c7 0x164a0dfc1bf05d9)) (q (w 0x59c00d42ed8966 0xc5424c80690a4e 0x126218ac6250e0a 0x17405e434b80d2) (w 0x7561a081d4817b 0xea1cec05d0795 0xaf414d403b8016 0x7ae1c181ea8537)))))) (q (q (q (q (q (w 0x1c2a15ec1290e31 0xc4438243a388de 0x256c2b7431181a2 0x1ec0ba80da8797) (w 0x17d203dc31b0642 0x15942c8857d11e2 0x1a8c35e41758bee 0x13c440785988643)) (q (w 0x4a4092812b09a2 0x1c6a1ebc5df0a5a 0x1026039826b0862 0xbdc1f2815f00a9) (w 0x114c03982f70cb2 0x6d417340558556 0x1bbc271415f8766 0xffc2e242e789e2))) (q (q (w 0x28c0138498881b 0x36e09d80db01be 0x4ee0fc80ad0799 0x15fa1e6c9770799) (w 0x132a20cc8510d3e 0xd6c017805301b6 0x44408780ab015e 0x7dc21484770a6a)) (q (w 0x21440ef85350bc6 0x8ec11c813b09d6 0x15fc20c825105f6 0xdbc20d8366805f) (w 0x89c08f81cd01da 0x28423e847f091e 0xa5c00980890632 0x77409280c9018e)))) (q (q (q (w 0x1b2423a844f03ca 0x1382009c351015a 0x1eba044c5c303fa 0x5dc45483650792) (w 0x13a427381b904ca 0xffc1fb83fb0036 0x9940bb84148143 0x19f43a540af8372)) (q (w 0x69411b852d0a56 0x13b433086730f7e 0x31e0db81a300ce 0x2ba064c1590ce5) (w 0xb5c1f7852705fe 0xa6c06380c902b2 0x30c08b8541026a 0x7f435540af824a))) (q (q (w 0x7bc37a86ad0a56 0xb5c02e82ff0386 0x33409a851b0a4e 0xfcc1ff80c30a82) (w 0x494057801b07fa 0x1a041f88498815f 0x31e08b88f48187 0x4a429340c9826a)) (q (w 0x45c2dd40cd8996 0xfcc00d813501b7 0x18e4064c0c9019a 0x3b61c884ce819b) (w 0x179c17f814709f1 0x58c05c8024823f 0xa2c38384f9004e 0xfcc00d80af03ce))))) (q (q (q (q (w 0x1e94066811f05da 0x33408f82ed07e6 0x47e0318422804b 0xbb40dd869d09f1) (w 0xffc00d80cd07e2 0x6ec29c80250f1e 0xffc1f8801b05da 0x9606680250f1e)) (q (w 0x4a6296812b0b31 0x38610b835d01c1 0x25bc09dc04909f1 0x4c437c81170102) (w 0x1f20b1c639023e 0x36408f80b90276 0xc04052835504a6 0x6d409886f90052))) (q (q (w 0x58a08fc1170c72 0x4ee31c822f0f12 0x47c09d800f07a9 0x1be409880290602) (w 0x47e08b81b50c72 0x4413683990e19 0x4c438a84948263 0x4c41fe84948277)) (q (w 0x70e31a85a082c7 0x4640288067019a 0x12840c186550ca6 0x1244098826f04da) (w 0xfec09d80110b3a 0x12d2098c131092a 0xe2417882ef0382 0x4ee28f83830a36)))) (q (q (q (w 0x4ea0e6c7f50035 0x65c00d413b8cfa 0x19cc33a866107fe 0x4ee1c1851b0276) (w 0x16220eec58100e5 0x79611f80ef05aa 0x7720f3c2a910ad 0x11bc47241dd8776)) (q (w 0xb542ce891e842f 0x85c3ea827701de 0xe5449785e90036 0xe0c03981dd0782) (w 0x7c42e441dd8276 0x16d41f883fb0b9a 0x9da0eec38303ba 0x84c3ea87750c8a))) (q (q (w 0x24bc00d825d042e 0x7c60fb83c1072a 0x7740f887250de9 0x85e1c180730276) (w 0x20b40d188e103cd 0x24e443d801b02b2 0x7740f882170dda 0x56609d838300e6)) (q (w 0xdc448e83830c81 0x7760ac838310f6 0x11bc0cb83950d85 0xe5c3d783c083e3) (w 0x9741fd88a4842f 0x85c0cb82278c82 0xe0c03981dd077e 0xffc32041dd82b2)))))))) (q (q (q (q (q (q (q (w 0xdc448e8640845f 0x77400d425190f6 0x5661c18159045e 0x6c0b881730c59) (w 0x5641c185e91272 0x1aec19983a683bb 0x5c40b481730582 0x5660ac81dd0706)) (q (w 0x65a0b4c3ff129d 0xffc2ec801b036a 0xdfc2db882707e2 0x209a0acc38302b2) (w 0xdfc1ff801b032e 0xe0c2db83f10bb2 0xffc2ec801b036a 0x5ce1c185b707e2))) (q (q (w 0x72430f86c5043d 0x444028832d0652 0x8be40982d483bb 0xa5e2c4868d04b1) (w 0x132a0eec1dd0b11 0x6cc0ee83f10dfe 0x3bc0ac80730362 0x4ec1c181b510f6)) (q (w 0x77610c80730aa2 0x1b2a160c21902d9 0xe742ae82d78392 0x24bc27085c30582) (w 0x77400d800107fe 0x56409d838300e6 0x1574160805883bb 0xffc27085c305ae)))) (q (q (q (w 0x166039801b0002 0x138426982030311 0x1742c485c30583 0x5640b980730466) (w 0x89c16a42338706 0x68a177c3fb0b92 0x8cc177816112e2 0x5640b981dd00b2)) (q (w 0x1722119c3830276 0x1f3c43d83fb032e 0x86411980ef02ae 0x5640b981dd00b2) (w 0x138a119c3830276 0xbbe2af85d10d96 0x21ec1fd8197060d 0x86407781570f9e))) (q (q (w 0x5360a6869e8433 0x162c3ff840b09fd 0x157c0e482ef029a 0x14143ff84e8829b) (w 0xbbe12881970ee6 0xbc630f88bd043d 0xfdc0e482d705de 0xb541b983fb060e)) (q (w 0x1641198219029a 0x1cc09d815903ba 0x15b448581730706 0x8640a682d506e2) (w 0x5cc0ee80590466 0xe0c039813b02b2 0x170c1788588829b 0x782177c55d0392))))) (q (q (q (q (w 0x97c0cf81f702a2 0x1a7c10f823702fa 0x157417781e18392 0x1641198219029a) (w 0x4ec1c1807303ba 0x85a02cc17302b2 0x1f740c186ed076e 0xf040f885e8829b)) (q (w 0xe0c039814d829a 0x16220eec05910ae 0x7dc101823704be 0x171412a81891236) (w 0x77400084e109a6 0xe0c03988b10b86 0x6a0c4c17302b2 0x1cc0c483ff029a))) (q (q (w 0xe9426d414d8706 0x112a0eec5830f9a 0x65c217417f82fe 0x6c0a681e704ee) (w 0x1641c1818907fe 0x12ec4aa8818829b 0x15cc1ff801b0376 0x5320c4c1e70aea)) (q (w 0xea40ec419782d2 0x1bb409389790ad2 0x5340c48073032e 0xffc00d838300b2) (w 0x79e0b982d501c6 0x6c0f381b503e9 0x1640a683f107fe 0x6d60da814c83cf)))) (q (q (q (w 0x1cc0da80010581 0x16240ac85c302e6 0x6d61c181e700ba 0x18a429d80510f6d) (w 0x24e400d81610306 0x6240da85e90dda 0x4ec0b98059029a 0x241c2e141b58706)) (q (w 0x16220f8c2370aba 0x24e400d81f10362 0x24e400d81830aa6 0x624039846f0dda) (w 0x5640b98059029a 0x1ce1c181e7036a 0x5340d381b9052d 0x6d41c1815903ce))) (q (q (w 0x129c009407380e6 0x42708089015a 0x170c0da855d00e6 0xe0c0f385b90a62) (w 0x1640b981590276 0x16d40b4887a80b3 0x1661c1814d00b2 0xe0c0b9819704a1)) (q (w 0x5cc02c864100b2 0x181400d40598706 0x162c077856e80e7 0x4ee05a827c8113) (w 0x94a0a6c74b03ad 0x1d2c1eb41598052 0x1a7c0f7416983ae 0x65e06d80008313)))))) (q (q (q (q (q (w 0x1e3c1f8811f05d9 0x1641c18001032e 0x12c426d400182e6 0x4da0cbc2370496) (w 0x49427080a18142 0x15040b981170706 0x1352092c0590002 0x5cc0008125015e)) (q (w 0x6f400d400180b2 0x13a40e884e680b3 0x49600d843b07fa 0x4de09a81170e59) (w 0x5ce050812509c1 0x6c622880af022e 0x2840b987db09c1 0x4dc0d8825b02d6))) (q (q (w 0x28609a80af022e 0x1354050819705e5 0x7bc08b8135025a 0x28605784e300ba) (w 0x982057c4a3071d 0x22fc20e412d8496 0x13944ab85dd03fa 0x25c0db812d0aee)) (q (w 0x4d414d851f015a 0x284272805d03de 0xfcc24085d8825b 0x4de096801b0142) (w 0xff42db88030ba9 0x4dc0bb816b07fe 0xa6c096801b0142 0x423840a1826a)))) (q (q (q (w 0x4402f8922825b 0x1f404282f90a06 0x430c804d0602 0x1f6405041358052) (w 0x7c0684137822e 0x9e428c401f8c4a 0x5ce004800d001e 0x24da063c0c70141)) (q (w 0x16ec00d81370192 0x28606381170142 0x20e04182c900f9 0x13414182890d4d) (w 0x21d403f40c78012 0x18e408b8001004e 0x32605085410142 0x31a09bc0a10a81))) (q (q (w 0x9c06f80d9014a 0x32409b80b90c72 0x28408e80a1022e 0x1e3c0318948818f) (w 0x45c013807f00ca 0x4740048619009a 0x150406380a10c72 0x28431c40638142)) (q (w 0x194013854080cb 0x5c406f40278142 0x4041418083018f 0x2e406c80a510ea) (w 0x2408e8541004e 0x45c05086390002 0x20e1f88334804f 0xbf43c780b98f12))))) (q (q (q (q (w 0x9c1aa80090c72 0x9e050854100c6 0x422031c1290bbd 0x342064c049049a) (w 0x8fc11040d9868e 0xb244b9831681bf 0x166a080c281058a 0xadc34280a503b6)) (q (w 0x45c00081010506 0x2ec31c811d004e 0x2522094c0a10a82 0x166c19d80410ce2) (w 0x21fc20e81290136 0xa4c136878f07ee 0xcbc0508299004e 0xcfc1aa80b88083))) (q (q (w 0x150400080bb0082 0x9b4050878f0c72 0x21fc110841c8083 0x15041ad81d707ee) (w 0x4a605080630f1e 0xcfc20e830b0d65 0x114c07641378002 0x2d419c80df01db)) (q (w 0x20d43438541026e 0x37e050806303de 0xee4052824d0069 0x4742a0811708ca) (w 0xecc04141378142 0x2d419c80ed026e 0x4a406f81d70f1e 0x1040f78063047e)))) (q (q (q (w 0x9c1498687106a 0x20e05085410532 0xa04080809b062d 0xcfc20e853d060a) (w 0x406f81d70106 0xa4c08e8541022e 0x8fc0948299004e 0x20d402081ef00c6)) (q (w 0x1e3c44d80a10d0e 0x2e431c40418142 0x2842a083550f1e 0xd411b869e8107) (w 0x1e240f7830f063a 0x1764338839b01de 0x17c1a1833d0a3e 0x21fc00d8025030a))) (q (q (w 0xfec1fb83ff0456 0x150408b800107e2 0x1043c788350d0e 0x166c02482290106) (w 0x28431c811d004e 0x26c05a83428137 0x150400080410106 0x226a020c0a10452)) (q (w 0x1e24090408387b2 0x8a431c878f0082 0x2843ba409b8142 0xcfc05d83ca8173) (w 0x150400087390616 0x37e05085170d0e 0x8dc06f837100c5 0x163441a8117006a))))))) (q (q (q (q (q (q (w 0x28408e85170112 0x1f84012887e806b 0x20d4000803506d6 0x28428b80890b1a) (w 0x37e0128772806b 0x405c81530069 0x150405283550f1e 0x187201ac0a1023a)) (q (w 0xd4187815301be 0x163404d827f06aa 0x28400085410082 0x8ac1f782ec806b) (w 0xca020c0a101a2 0xfbc2ec40338882 0x1864068822b0082 0x18e411482f905fe))) (q (q (w 0xd601a80a10a82 0x197a00cc0190679 0x6a020c1f7110e 0x19c16e409b80ce) (w 0xcd400d81bb0173 0xd403283ef07fa 0x1632032c0a10456 0x10fc3d38469047e)) (q (w 0x1e3c1fd822a81db 0x1c52032c0a100ca 0x12406580850366 0x45c014840e8203) (w 0x105c1d584488243 0xfc419a81bb068e 0x18c21f82710f1e 0x4a64a480a103ae)))) (q (q (q (w 0x1e3c054812106b6 0xa0c16582bf04e2 0x54c00780350142 0x212a090c00100ca) (w 0x20c3c7413786b2 0x6c32d81888107 0x1a1c3c7808307fe 0x38c04c8479046e)) (q (w 0x4840268105021a 0x28408b81370506 0x1940a980b5001e 0x28431c80a30002) (w 0x1232041c0a1023a 0x2ec107845d02de 0x1a1c0b4869f03de 0x344054836b0106))) (q (q (w 0x20d407780a100ca 0x2840318687047e 0x147c01286748133 0x406880830132) (w 0x1632012c0a100ca 0x4041802501be 0x9603280d10142 0xfe404cc1bb0035)) (q (w 0xcec014807e81bf 0x12401a8117020a 0x47401380830b36 0x9601280a10c72) (w 0x32c04281b31291 0x3443c78035022e 0x20c2cd804900ca 0x4740128639004e))))) (q (q (q (q (w 0x31c04240258142 0x45c01280858052 0x20c2cd8049006a 0x28408e8639004e) (w 0x43419d819a804b 0x18e408e811707d6 0xb2c0948638818f 0x9c43c783550506)) (q (w 0xd6c11483590d5e 0x1abc13880a90142 0xd640328035018e 0x20c2cd80490452) (w 0x9431c811d004e 0x1d2c03140c78142 0x47408b80c906d6 0xfe443f40c98c72))) (q (q (w 0xcec00d80c909ae 0x19401f803d00be 0x20c2cd835b03ae 0x2840128639004e) (w 0xf9a02fc0c7046e 0x10c43f82d101be 0x47402480a9083a 0x3b2065c0a10c72)) (q (w 0xb4206fc0a107be 0x18e408e80490086 0x10c07e80c88087 0x34c03180cb01be) (w 0x17c213807f0102 0x75c02480c7046e 0x20d4114859b0506 0xd6c08e86390d0e)))) (q (q (q (w 0x20c012835506b2 0x9c05081170002 0x2842a08065006a 0x3c4051809e804b) (w 0x94013859b08be 0x284114811d0a82 0x47411a8948806b 0x25e44a440438c72)) (q (w 0xc7c3c78043007e 0x61c31c82290002 0x28408e803501e6 0x179c3de4043804a) (w 0x2943dc80a90562 0x150400081870086 0x47401a80250682 0x226c021c0a10c72))) (q (q (w 0x9c02385c10f1e 0xd402480f30016 0x28408e80250c72 0xbf41ff878e808f) (w 0x1fc0b888f9014a 0xf400d8029006e 0x18e402482290302 0x150408e803501e6)) (q (w 0xf608b80250142 0x5c417e80a511f1 0xa403f807d0566 0x10c01e8047007e) (w 0x45c01a80f30092 0x18e408e8541004a 0x244201ac0a10452 0x8b405d814b066e)))))) (q (q (q (q (q (w 0xa408b80250212 0x2ec19b8134807b 0x4741148639022e 0xfe01a80a10a82) (w 0x1e3a021c1c10601 0xfb443f831f024e 0xfc0ec8043066a 0x45c00083550c32)) (q (w 0x3cc00580350452 0x9431c85410052 0xaba01fc0a1023a 0xfb443f8463031e) (w 0x1b9c0eb4047887e 0x10c19a8035008e 0x47431c85410052 0x10e01280a1022e))) (q (q (w 0x10a023c0bb0295 0xd403182810886 0xdac0a640438142 0x8a408b87b901c2) (w 0x17e31c85410052 0x8aa015c2850055 0xa6414380850202 0x18c02f80a50506)) (q (w 0xf411b803f0086 0x3cc31c80350016 0x45c0128541023a 0x49a032c0a10452) (w 0xac3c78065005a 0x10c02f80a50506 0x18c01f804703b2 0x8a431c803d046e)))) (q (q (q (w 0x474079800b006a 0x45c01280a10a82 0x7041f683348057 0xac0c3803710fe) (w 0x150401281170052 0x24c2015c0a10c72 0x41401480d702e2 0x166c07880b50146)) (q (w 0x9401381170056 0x8a431c811d0a82 0x5642cd40258142 0x18e40128049009a) (w 0x28408b8541023a 0xa3c3714025804e 0x22ca013c005028e 0xa61a388d701a2))) (q (q (w 0xf6a015c0770035 0x1dc2e5402d887a 0x3940f040358bee 0x1ffc28280350afa) (w 0x18cc01ac01b0372 0x149402e85651166 0x235c01a86ec806f 0x1742b2803701a2)) (q (w 0x9402540358a4a 0xd601a8347006f 0x12e201ec7ff0641 0x6e401e403f806a) (w 0xdc01f80290036 0x238400f40298d12 0x149401286ed007f 0x1a0c00d40438052))))) (q (q (q (q (w 0x132417b842d0372 0x1494068890f0c32 0xa601485a90b96 0xb5400d87ff01d1) (w 0x10c01485bd11ae 0x149401285cb01de 0x401a834f0afa 0xd61ba85f48053)) (q (w 0xa427483510dda 0x3443194043806e 0xd1c1a880350086 0xd601484e9006e) (w 0x824028863f0a49 0x942d4828b01f2 0xa4274805d0aca 0xd400d88b30002))) (q (q (w 0x6c012880a806f 0x2b401b85bd006a 0xa4274805d0aca 0x1bdc00940358a4a) (w 0x17842998525015a 0x1742b281fd004a 0xa427480350bea 0x6342e540378b96)) (q (w 0xd42fa8351004a 0xa601484e9006e 0x6a01bc6430a59 0x5b433d404381f6) (w 0x7e432140478036 0xd601a85d68093 0x171a025c4ab0035 0x23c42e9404d8c2a)))) (q (q (q (w 0x18e202825680bf 0x149a032c7790ac5 0x17b203bc52307de 0xfd42b2407d9226) (w 0x159c1f7856280ff 0x20e1d687f48103 0x2162fe83ed0bed 0x20a00bc485002d)) (q (w 0x1e34037408382c2 0x27e2e98575047e 0x165c2b582310c05 0x67c1e787268143) (w 0x1232054c1610376 0x2ac063c0830752 0x58416984bb057a 0x32405484708193))) (q (q (w 0x210a054c0010aee 0x32e05580c98a12 0x34e2ee83e905a9 0xffc00d86f70151) (w 0x2ac4b8808281af 0x6c05480ef01ae 0xd340bf40a987fe 0x11ac2268245048e)) (q (w 0x10442c2843f06e2 0x15dc297856f0b06 0x5a06bc401073e 0x7ec34f823b0472) (w 0x14dc2f2856d0392 0x3bc1ff82d506e2 0x177c1188560802f 0xb5200bc0ef002e))))))))) (q (q (q (q (q (q (q (q (w 0x8bc2c640df86e2 0x35c07780d3002e 0x2a6012839f0152 0x22e2050c0ef0141) (w 0x7420e842f11fe 0x37c2b640d38036 0x10740ba40d78ac2 0xffc1fb82d301a6)) (q (w 0x138a054c0250152 0x238a069c5d10eee 0x190a070c1610416 0x174c07084e30406) (w 0x157a070c5d10aea 0x15d4070805f80be 0x241c2af40e58ba2 0x39420e40e9847e))) (q (q (w 0x2a42c587cf106a 0x2a616983ff0036 0x170c2ae88f10b89 0x1572072c5890ae6) (w 0x11c11f88ff0d3e 0x16242b981570b8a 0xd1c394857681db 0x3b4078c58501a2)) (q (w 0x23fc00d40f38152 0x64c08840fb92a2 0xa2c33740fd85fe 0x254407e84f48203) (w 0xa2c07781010036 0x2cc38240fd8002 0xb8425e830b0bce 0x2742c685990d06)))) (q (q (q (w 0xf4c00080ef01fa 0x405480ed01e6 0x186435f87d6813b 0x16cc27880b386aa) (w 0x2cc26e40fd8002 0xb5c07e82310b0e 0x4068828b01aa 0x187c0d085988167)) (q (w 0x1ff43e981510756 0xd1c06a83970392 0x3bc05080d10166 0x2a4076809d01e6) (w 0x188417f8222813b 0x3ec2e240b38002 0x2a42b980e50b12 0x12fc15180d081cb))) (q (q (w 0x3ce1c8845306be 0x40603482db0ce1 0xe62082c0f101c9 0x40ae89470202) (w 0x414584f48203 0xc3c3988704821b 0x394077810d0d7e 0x81204ec105013a)) (q (w 0x39404e857111c2 0x1c43eb409d8002 0x34c00f861906aa 0x42d080d10516) (w 0x172a038c575047e 0x38400d807107f2 0x7ac08040718ba6 0x10ec2e540d38516))))) (q (q (q (q (w 0x16d4038809f01e6 0x17c04e858b0152 0x2742ba858b0ba2 0xaa42b9405f804a) (w 0x2ec0b080c880e3 0x1d7c49c88250036 0x42da85cd0b8e 0x6c47f891c813b)) (q (w 0x27402f80ed1206 0x17ea04ec05f00e2 0x17c1cf801707e2 0x157411885c4802f) (w 0x27403880ef002e 0x5e02f887b00be 0x7dc03a87830e1d 0x17c400d80d9080e))) (q (q (w 0x15fc2b8857707e6 0x17f203ac01700be 0x364203409d81f6 0x9640d784c5013f) (w 0x2a40fb88e28153 0xf3c23840c982c2 0x14a406480670ce2 0x17c04e83f30036)) (q (w 0x1d60008075002e 0x7dc08980cb080d 0x326000805111c6 0x173406485510345) (w 0x171c1f9801b02c2 0x1d602f80750b9a 0x15fc21488e10799 0x1d400b805f0ace)))) (q (q (q (w 0x104420385768193 0x32405080cb81b2 0x342050c01700ea 0x2a40fd80e181aa) (w 0x39600f854c8153 0x189406a80ab117d 0x2a403380e501a2 0xfcc00d80cb0142)) (q (w 0x28603a80170192 0x171c2af81fb013d 0x17c05085d10b9a 0x5e0128075002e) (w 0x137403ac971003d 0x22405e855905ae 0x164c01286630ade 0x5e02f80170b2e))) (q (q (w 0xdf2050c1ab0dd9 0x6a054c01700be 0x5c20e40838106 0x27604e857e817b) (w 0x27420e80d3058d 0x276054801700be 0x27400b841d0121 0x2c060409d80be)) (q (w 0x9c312801f0662 0x17c200fc00100ce 0xc52013c0bd00be 0x1bdc34880ab00d6) (w 0x6c068828b003e 0x5c02f800102ce 0x9c05e809d0152 0xfe01f854c8183)))))) (q (q (q (q (q (w 0xd1c01f84070d8d 0x27405480c101a2 0xd2a013c027017a 0x744048403f80d6) (w 0x5c02f80a9004e 0x9e02f8665002f 0x162c31a80510789 0x9c00b856f0112)) (q (w 0x5840634017804a 0xbac1bc8388804f 0x11ec17a81be80bf 0x157202fc05f03fe) (w 0x7ec408409d859e 0x42a740a98852 0x1fe03f8562817b 0x30600081650005))) (q (q (w 0x97411f874b0ced 0x5c413822704ee 0x1b7c0d386b4818f 0x3bc31a8051047e) (w 0x6c2c186030ba2 0x32600b85ed07fa 0xd2420082e30711 0x10441b8844d069a)) (q (w 0x6c21f85790182 0x16142ba857b07fa 0x32e06483c3002e 0xe8c1ee817d0b59) (w 0x1bec1c382a7068e 0xd34108814e81cb 0xdbc1b68275089e 0x8e411d80ab01ca)))) (q (q (q (w 0x7240fd869f03c6 0xff400d80c10ada 0x17bc29f85e50a6e 0x32400b83950ba6) (w 0x2fc00140e58196 0x23f407440bf8002 0x32400b80e5017e 0x1bba05fc0cb018e)) (q (w 0x80c2728041038a 0x15dc2ef85c70bba 0x15dc2ef8643017e 0x23f41274041817e) (w 0x122446f8017040e 0x1043678041002e 0x5c40f8041802e 0x5c020807c817f))) (q (q (w 0x22cc05e801a818f 0x23c403f40bd8782 0x2fc06380bd817a 0x21c00b8041108e) (w 0xdda020c0170082 0x1042cc40318062 0x31e0208088817f 0xe1c15d82950571)) (q (w 0x90418687110712 0x15640e4821b06ce 0x10fc2b783710182 0xff400d83ef07ea) (w 0x2fc063858b0b1e 0x163400b80410b2e 0x2fe20e80418082 0x6a060c2690035))))) (q (q (q (q (w 0x1040d540c791d2 0x3260008017108e 0x5c020841d103d 0x32e1fe88328083) (w 0xa0a072c0f70abd 0x16bc074c6190daa 0x1f405e808681db 0x3240208017017e)) (q (w 0x10405f89688083 0x1612020c025002e 0x12aa05ec5750ee2 0xd5c24b40bf85d2) (w 0xd5c1de40c98646 0x3de10684fa81e7 0x1a92080c0d50449 0x2400786670762))) (q (q (w 0xb432e41058002 0x2b4270821506b6 0x42b981c90156 0x3441a98426805b) (w 0x16da086c001040a 0x1d4275411190b6 0x1d642885fb05ae 0xa7a08ec4210e09)) (q (w 0x34436b865900ce 0x4841e888a88243 0x1c1c08e88cb0332 0x72403a83f30036) (w 0x354139838d072e 0x174068828b096e 0x24ac2c240758002 0x160c2ba80d90afe)))) (q (q (q (w 0x16c01f411d80ea 0x7c07783ed0d22 0xe4427780910052 0x174068828b096e) (w 0x17c200fc001023a 0x408e801f0356 0x476315842c803f 0x3441a38397076a)) (q (w 0xa941e38362824f 0xc6c00584b700da 0x189438283110a16 0x4a6000828b01a2) (w 0x174427187f70ba5 0xdc40fe80fc826b 0x4d437d81e31216 0xec15088cb054e))) (q (q (w 0x2cc09480ab0282 0x3540e481270516 0x3f600f805d01a2 0xc6c35f80cf06c1) (w 0x34434787050cce 0x3bc09a40cf8002 0x2ac0a0810f0ffe 0x7c07e81b9019e)) (q (w 0x3f602e80d101aa 0x5040ee803b1195 0x4a42c280ab087e 0x35400f843b0052) (w 0x160c2b8805d01a2 0x7f4009412781fa 0x129c27b87ff09b6 0x49c0dc80cf0156))))))) (q (q (q (q (q (q (w 0x15e429785830aea 0x17406880d501fa 0x7440144013803e 0x6ac08e40fd8876) (w 0x3441a380fd0372 0x4e000801f0026 0x4c00d83ff1011 0x13c03d8282803f)) (q (w 0x419f859d027a 0x126c19f830b064e 0x1eec055801f068e 0x16d40ab82d709c2) (w 0x235c2b9855d0b86 0x17400d83ff1272 0x35a00fc0010026 0x1742ae855f0f3e))) (q (q (w 0x16fc20185c4809f 0x3bc219825105aa 0x2ba03dc01310f6 0x8405a86810076) (w 0x134c1b3830b067e 0xb542e185bf0b8a 0x3bc03d834704a2 0x1c4000801310f6)) (q (w 0x3bc0f040218026 0x39c0f0407b826a 0x13c0dc807b0ffe 0x8600f80210026) (w 0xb540ee87ff01cd 0x15cc2c28371087e 0x13c01085830aea 0x235a00fc013003e)))) (q (q (q (w 0x19b42704021883a 0x13f41218368809f 0xfdc1b8804f0ffe 0x10bc01488b901de) (w 0x6c0d587cf04f6 0x4009801f0042 0x6c1f985d90027 0x13e02e80e0803f)) (q (w 0x1394280803b0275 0x17742ef82d70946 0x1a5405981290b8e 0x15dc009801f009e) (w 0x4c34a401f8026 0x15da00fc01f083a 0x33a027c01300ea 0x171c077810f0156))) (q (q (w 0x7c02781b90026 0x25a00fc0130aee 0x4c00f804f8356 0x128c280401f8002) (w 0x6c27287ff0bbe 0x171c2ee83ff05ae 0x4c02e85b70ac2 0x7e0098577003e)) (q (w 0x4c00f8001009d 0xba41c589428027 0x4341a387d700a2 0xa2c08280f9056a) (w 0x4c02e811b01a2 0x3c42ba401f8002 0xb4087401f803e 0x274088825105aa))))) (q (q (q (q (w 0x7c43d80ef00ba 0xb600f80710026 0x1382027c3a10271 0x15743dd80ad0c92) (w 0x6a03ac05d07fe 0xecc00f8075034a 0xd1400fc013005a 0xfb402d8498805b)) (q (w 0xe0401a826700d2 0x17c407780d106a6 0x4c01681ab0122 0x7c0508001003e) (w 0x4c027802d8002 0x6c0d588d6806b 0x6e40e5405b8002 0x7c016803500b6))) (q (q (w 0x782009c0250026 0xa42eb401f8372 0xb600986328053 0xd600980ef049d) (w 0xb943ff82cd09cd 0x1ffc275405b87de 0x43c02e8081015a 0x16c2fe88690a0e)) (q (w 0x93c02e80810392 0x17a201ac013006a 0x4c01a84530ed2 0x94009860b005a) (w 0x4c0778882805b 0x2b401e84e6806b 0xfd408780130372 0xd60168029006a)))) (q (q (q (w 0x1fa01ec05d0f3d 0xd6009805d006a 0x10ea02dc2ff0171 0x4d201ac029006a) (w 0x3bc07387ff095a 0x401a81ab005a 0x1d400f802c80eb 0x1d600080350356)) (q (w 0x2ac385403d807a 0x113203dc00106e2 0x15b204bc74b0bd6 0x1bdc02e80d500f6) (w 0x17401e80750abe 0x6c1fe861a807b 0x139c02282e480eb 0x6c05681c907fa))) (q (q (w 0x43c009803d005a 0x116009803d00ea 0x24bc02a80ed0249 0x6c00980ab015a) (w 0x15600084530e82 0x43c01e801300e9 0xd4022803d00aa 0xff42b14045805a)) (q (w 0xf4022801b00ab 0x13401ec05d0026 0x17400f8560808b 0x1c54022802d007a) (w 0x7e009803d0baa 0x400f81ab0069 0x4c244401f804a 0x1ffc2a1402d803e)))))) (q (q (q (q (q (w 0x1742ab80ad09b6 0x4c2bd83fd0036 0x130c1c44035803e 0xd402882dd05d2) (w 0x155c05684db0ffe 0xff400d81b90aee 0x17401680130af6 0xba405e4035803e)) (q (w 0xd4089805105ba 0x15ec1fe801b0372 0xb400f85770026 0x3fc06d8714805b) (w 0x15dc009857b005a 0x40744013803e 0xa0c14286190032 0x5ac02c40198002))) (q (q (w 0x65403381b70346 0x149c418852c803f 0x7c016c51d096a 0x7e29383f30036) (w 0x98c1098237114d 0xff400d81b904ca 0x6e43be40358a46 0x135201ec52d034a)) (q (w 0x4a401d87f71196 0x145428e84a309e6 0x13c295403b8026 0x14b401a803d0076) (w 0x19f40d58013003e 0x7e00080130a3e 0x40c21d81b90129 0x144c009801f0052)))) (q (q (q (w 0x198200fc01300ba 0xe4a01ac01f0026 0x6c27980970ffe 0x14ac35683ff0946) (w 0x146c296851d0cfa 0xd400f80130a2a 0x4c01a84c10a3e 0x7c00984ec806b)) (q (w 0x4c28f401f806a 0x4c28c801e806b 0x100c09e8392803f 0x214c266852b015e) (w 0x14741f785230a5a 0x4c28a851f0a4e 0x344306403b803e 0xad4086403d868e))) (q (q (w 0xf841bd86a8808b 0x401d81aa809b 0x13602685268077 0x134279813f0059) (w 0x7c00985150a5a 0x4c28f803b0052 0x1ab41c983a48053 0x4f425684d50a56)) (q (w 0xb60098029003e 0x14b427984a30a39 0x14ac10a86bc8077 0x7c01681430076) (w 0x6c0dc805b0a2a 0x148c1fe80290ce6 0xb600081ab0026 0x217429687f70a55))))) (q (q (q (q (w 0x13c28d403b89aa 0xec0d2801b07fe 0xb4014801f027a 0x1cf428e403b8026) (w 0x21740e4803b09e6 0x4c28a852d005a 0xb4009884e805b 0x13600082de8077)) (q (w 0x54a02cc001067d 0x433340678002 0x1ee000863080eb 0x1ec204ac0010c25) (w 0x430440978002 0x2ae00088008143 0x52001c0010005 0x44a040158002))) (q (q (w 0x2be0008204815b 0x1472000c00105b5 0x1ccc09e84d50cda 0x14b400f852b01b2) (w 0xec02780130076 0xb400986750052 0x55400d401f806a 0xb60c2801a8053)) (q (w 0x6a01ac1830035 0x654036403b80d6 0x1b60b0801a80d7 0x6a059c19d0035) (w 0x654349406980d2 0x25604a801a816b 0x6a05cc7d50035 0x21e400d40bd8eb2)))) (q (q (q (w 0x35e3a7801a819f 0x6a06dc1cf0035 0x21b400d40e79132 0x3b642c801a81d3) (w 0x6a078c2910035 0x196c00d40fd91ee 0x40e4ba801a81ff 0x6a086c86f0035)) (q (w 0x12bc00d410f8e1e 0x496161801a823b 0x6a093c12f0035 0x23c00d4129922a) (w 0x1be037801a811f 0x6a097c6fd0035 0x107c00d41358366 0x4e60af801a826f))) (q (q (w 0x6a023c195008d 0x2fc00d411f823e 0x16e02d801a817f 0x6a013c0270035) (w 0x3dc00d403f807e 0x486090801a81ef 0x6a09dc6cd0035 0x9400f401b81a6)) (q (w 0x4e009805d0a26 0x7e009804100ed 0x14b411f82210a39 0x230c1fe811e80bb) (w 0x145429685230a3e 0xfbc00980410a4e 0x4c02081df0a46 0x47e009873481a7)))))))) (q (q (q (q (q (q (w 0xcd209ec0130ee9 0x17ba09fc22b07de 0x50600987350c86 0x5041f786450bf9) (w 0x4c39a86cf0912 0xdc4031414180ee 0x4c39a823f049e 0x1dc0a0802f119a)) (q (w 0x122400986cf0e6a 0x149c0d6852c805f 0xbc009813e80ef 0xa3403d402f883a) (w 0x1a4016813a80f7 0x12c1748770805b 0x15d42c285770277 0xaac06d8412827f))) (q (q (w 0x4fa06dc3e505ee 0x34c017857b07fa 0x19c03d864e827f 0x5044be84f08283) (w 0x50600985990a5a 0x147a0a1c1ed05cd 0x420a3c517086a 0x120a033c06700f6)) (q (w 0x51c0e481430026 0x3cc141814100ce 0x4fc0e48013020a 0xb4069802f01b6) (w 0x48c2c7402f83be 0x4c09f802f07fa 0x26402d402f883a 0xbe012802e80b7)))) (q (q (q (w 0x1ee1fe80cb0b1d 0x19cc44586ef04b9 0xbc13b81c9027a 0x174295402f883a) (w 0xbc00b85170a2a 0xc0c01b405d8026 0x26628b81df0a56 0x174009801710b9)) (q (w 0x3440884017805e 0x139400b802f06b6 0x724009858d12fa 0x9bc090405d8aee) (w 0x32e017801701f2 0x9440f280630831 0x44449486650cc2 0x18e038801310f6))) (q (q (w 0x4ac33040d38196 0x32c06981110cca 0x4c07a40cb8026 0x1741a3862a81a7) (w 0x34c01780d10cb2 0x18e406580950556 0x1760658013012a 0x17602e802500c5)) (q (w 0x17f42e689510a4d 0x4c09983f30b26 0x4c1f9833480c7 0x13c02ec05d00c6) (w 0x41a031c02f002e 0x1bd4195810b00f2 0xa0c4a787630272 0x3cc1d080c90f86))))) (q (q (q (q (w 0xa0436e846480f3 0x92411b83b300f2 0x38c00983710d6e 0x17400b802f05aa) (w 0x18c2b980130ade 0x15d42c2857706e2 0x162404480de80f3 0x145c2c685990b16)) (q (w 0x144427840898026 0x72402e852d12fa 0x5c031808900f2 0x7b428884e2812b) (w 0xdc437040c98a3a 0x32c377851e8197 0x17404480950192 0x7240318017005e))) (q (q (w 0x14442a0407980f2 0x5c02e801300f2 0x226031840d00f3 0xffc2db86410dc1) (w 0x18c04486790402 0x17400b802f0026 0x5e20e802500f2 0x17c2017c1150b25)) (q (w 0xd6c068405d802e 0x163406c880c80c7 0x27c36340798026 0x1ca40484089802e) (w 0x2242fe85d901b2 0x5c0ef80790152 0x5c376801f0026 0x5c0174079804a)))) (q (q (q (w 0x5c319402f8026 0x21600b80848113 0x1bb4031804909d1 0xbc044808507da) (w 0x12600b805d00f2 0x1bb4044806300f1 0xebc275405d802e 0x124042802f00ba)) (q (w 0xbe01280490a4e 0x12600980410a29 0x6440a480530c6d 0x3bc0e3821d0dbe) (w 0x178426488830dde 0x25a4423881f047e 0x22cc1e0805b0026 0xda2029c02f002e))) (q (q (w 0xfd4441861b06e2 0x211c40f823f00a6 0x21c009801712d2 0x14e00b884f002e) (w 0x16c02980cd010d 0xbc00b88b30782 0x4c020809880a7 0x1472024c0250092)) (q (w 0x17628f852d0196 0x14c017804f0091 0x10bc06587ce80c7 0x18c45c877306fe) (w 0x14c01780170026 0x43a00bc0250092 0x7dc3a381cd016e 0x146428b851f013e)))))) (q (q (q (q (q (w 0x10400b85130a4e 0x382017c01f0026 0x14a40c54049802e 0x7c00b802f072e) (w 0x107400d8512805f 0x4c020801f005e 0x5c040401f802e 0xbc07b801e805f)) (q (w 0xbc22980e4805f 0x15b411f85130ac2 0x5c00985590aae 0x8fc2b08567088a) (w 0x4c2ac85570ada 0xbc20e4053802e 0x1e611e850c80c7 0x42c0a280a50031))) (q (q (w 0xab437d836b0212 0x4c15385490072 0x5bc215845a8033 0x2ec1ad81f300b2) (w 0x23201cc7df041e 0xc241648039028a 0x28445180ab0d36 0x16642e980790032)) (q (w 0x45200cc0af0026 0x34c00980190dbe 0x644b185928033 0x12942c640198026) (w 0x93409a85f10032 0xc94008810d034e 0x18c00380af0026 0x66029801f005e)))) (q (q (q (w 0x193c32988310951 0x1a404d803f0c9a 0x1c00c8063064a 0x6600f802f00a6) (w 0x7c07b802f8092 0xbc20e801a803f 0x66012801f0032 0x193406786350ca9)) (q (w 0x136406286428037 0x1bdc1b88067070e 0x15b4079855f0506 0x156c00c85130082) (w 0x158400985590aae 0xb400c80db002e 0x1fa00fc049083a 0x144a00fc01f002e))) (q (q (w 0x15642ab81010082 0x7c00b80130032 0xc3a680c6803f 0x145428b852b003e) (w 0x10428f80130082 0x3dc00f402d8026 0x70c28c402f805a 0x1260748018807f)) (q (w 0x14e05783250021 0x12a019c3130065 0x3c0e980330d7e 0x12402980510036) (w 0xbc0168007083a 0x145200dc01f0032 0x7dc00e802d806e 0x64009804100de))))) (q (q (q (w 0x1bc106801b003e 0x9400c801f0036 0x4c02086990033 0x147c06c86268037) (w 0x9400980410036 0x35406880548037 0x6200fc0170032 0x1840f4402f8ea2)) (q (w 0x162c47080448067 0x6c009856f0a2e 0x1cbc0354037805e 0x3e402282ab0066) (w 0x1c00c85710aee 0xce017801b003e 0x1ac00587b70621 0xfc07c82ab0e5e))) (q (q (w 0x1c00c804500a2 0xcc017801b003e 0x6401b803300ee 0x1c1c8875c800f) (w 0x9400d801f005e 0x1c05a8018800f 0x641fe857a800f 0x1ec35880188017)) (w 0x13c00c80130016 0x1e01280070036 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1053956125547126926),(1,1035928528602734689),(3,1695930),(9,1581242),(10,9150620989089882620001),(11,1523767),(14,127005874454574),(16,13825359919),(18,33),(19,571990564692568877030691463214),(20,12282290222),(21,72846414577305444655259694),(22,837705268577173534),(24,32040223802816536785543183),(26,129205167022126),(28,136901681406105),(29,113809051148334),(30,1117006517242740825),(32,136352328269855),(33,619028659444789378206447026208),(35,7600923351754526162975),(38,114363102478534),(45,132505043869742),(46,75264524642021446139510814),(47,20771215915283921985799001251179135001),(50,126457663111222),(54,127005875298350),(56,131955221282874),(57,1040432681274703918),(58,1597590),(62,136355147202680),(63,128658296979510),(65,1040432129304018990),(67,15705358432),(69,16846266539),(71,9150517408498549981230),(73,1058472918306521134),(75,1925307),(77,113809185431598),(78,131955221250102),(83,113811735560327),(86,1053956125546889354),(88,136905372401817),(89,94019452526638),(92,8670987641421523140654),(94,96768164454446),(95,136905371557934),(96,113809520910382),(97,1080977170065604742),(107,1085460978416599086),(115,132503433461806),(117,14497112087),(118,136904701657134),(120,127008760717358),(123,1121498574078500910),(125,571983611118188938019704406047),(126,128104917188654),(127,1040432131183132718),(128,616566985867966611231621955616),(129,132506654687278),(140,113813011087502),(141,128658364293235),(142,127008761004078),(143,131956831895616),(146,113812003971118),(147,1080993118353317934),(148,932341891030114350),(150,250),(151,7158178967747667476526),(152,94018043199622),(155,1085496166010060846),(157,75264524164657479971880992),(158,126457663144000),(173,1121499123901980838),(177,80273610948655),(185,13087408161),(189,1085494516071473297),(229,1121528813869990002),(234,124257364500594),(275,126457662414941),(302,15436726396),(309,15705358563),(315,126457663143994),(317,136355147006072),(334,16846184635),(362,3579082731498452025370),(364,126457662865432),(416,16845856882),(447,15705161824),(450,127008761127078),(458,15436898419),(459,15705333875),(464,136905372786883),(468,113259563843727),(480,15705358542),(497,292766414929133593),(516,8634098644228810793074),(603,15503999183),(604,1532018),(677,128656686366774),(756,16108011726),(793,16108044518),(794,409860003831472142),(796,12886081569),(801,562985691509096480),(816,16107814942),(825,15436726302),(848,132506856521904),(849,132506856136880),(860,97311141593120),(864,1126029114626760843),(871,16108011616),(879,562985691509030944),(886,16108044494),(916,563003285842886688),(931,1116976274834137118),(952,563003285842821152),(953,128656686448704),(962,8892393607393635139616),(970,4612231017210392879133),(976,132506856513729),(987,83015275634702),(999,15705161818),(1022,127008761307302),(1039,15705358460),(1040,127008761110705),(1043,15436726368),(1065,6510321694),(1070,129208119345182),(1071,128658296766492),(1085,16107815002),(1089,15705358426),(1093,15436726362),(1113,15705358383),(1116,15705161852),(1125,106662896787594),(1131,15705161775),(1172,16107815036),(1175,15436726319),(1180,16107814959),(1191,16174686254),(1196,13824811038),(1203,107212048482320),(1204,128658297061440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577777 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x2e00380170139 0x660058093023d 0x19842f480fb10f5 0x2c00c892900e2) (w 0x1bb40038939000e 0x19ca005c025000e 0x6600380130082 0x4c020817b0a25)) (q (w 0x6e00c800b002e 0x145c00fc7470059 0x6e00d80130082 0x2f4008840901e1) (w 0x9c4a783a910ba 0x1c05d808301fe 0x5c289806d0016 0x6400980410036))) (q (q (w 0x4c0208517003e 0x4400389588023 0x4601280130082 0xe4003801700c9) (w 0x83c05840198022 0x7e003813c8037 0x1b7c10e85b90061 0x18d407782d507c6)) (q (w 0x97411f888b044e 0x9dc16c88270786 0x64003801f0782 0xe2200cc007125e) (w 0x440058853017e 0x7e00c851f0032 0x1b7a00dc01b09a9 0x143c321805f0352)))) (q (q (q (w 0x145428f852d0a42 0x1c28d80130a2e 0x5c289801f0036 0x6600580110032) (w 0x6e00b80f70aad 0x5c009801d0ab1 0x7407b8100803b 0x11c00580170036)) (q (w 0x6400880070026 0x72c4a7800a802f 0x1c00b80210016 0x2a00bc0190022) (w 0x1454008801900ba 0x9400b80130a2e 0xfec1d085a68023 0x2c00985190082))) (q (q (w 0x1e00380110b3a 0xd4003400b88c6 0x4e1a080068023 0x1a00bc4b9000d) (w 0x2e40034019812e 0x7602180068037 0x1a00fc15b000d 0xac003402183aa)) (q (w 0xae0928006804f 0x1a016c127000d 0x4bc003402f811e 0x1e14e80068063) (w 0x7a019c03b014d 0x21a00fc20d0052 0x2b2014c07d0006 0x8e01d81290046))))) (q (q (q (q (w 0xc2016c02d0c65 0x8646580210182 0x2e00586c10035 0xb600b83950059) (w 0xd627483f50079 0xc40bc80a301b9 0x253c01186a10d46 0x3f435040239196)) (q (w 0xd4401a80230d72 0x1e54226885f068e 0x10fc1b8896903f6 0x1f4441881f004e) (w 0x1fc00c802d0056 0x8401a40238032 0x8603e826b06a2 0x72018c7291105))) (q (q (w 0x25a40fd80310042 0x1f4441881f004e 0x4c0158019005a 0x4e00c807f0046) (w 0x4c441813b103d 0x640438019005a 0x45c09b86388027 0x64016805b0026)) (q (w 0xba009c0190782 0x52001c0330006 0xc00d800b000a 0x39c36740038022) (w 0xe5400180110026 0xa2001c0170026 0xf0400980030066 0xe009801f0006)))) (q (q (q (w 0x1bb400c8397096e 0xa002c0170032 0x2e00880050f42 0xa2c3fe80b30001) (w 0xc00883970022 0x4e00888b88003 0xba41bf87710f9d 0x7ec00980110f0a)) (q (w 0x14096808b0ee6 0x2e008800b0002 0x9ea009c0110a95 0x4400080130016) (w 0x40c0024001804a 0x600b80010006 0x1b41c2882100e5 0x14003812c800b))) (q (q (w 0x3b2000c0030002 0x40018011072e 0x641cb811c8003 0x46a000c0010006) (w 0x400b40038032 0x400c88b28003 0x6446b8000800b 0x235a000c0050006)) (q (w 0x400b40038032 0x2002c0090003 0x34000400784da 0x2e00780008013) (w 0x4c2006c26f0001 0x3e00480050016 0x2c00280090185 0x4e06b89668023)))))) (q (q (w 0x9428c87b700e9 0x15c00940158002 0x4008859d00a2 0xc00a800f000a) (w 0x58a001c0010a32 0x16002800b0012 0x3400381190005 0xc003804c8013)) (q (w 0x14640004007801a 0x3602880088017 0x2400180050135 0x1617480068007) (w 0xe2c089834701d5 0x2c00081730b4a 0x18005001a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h55 h79 h84 h95 h107 h109 h112 h119 h123 h126 h128 h136
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577777 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1407,Z2859,(R Z4166 u126 126)⟩,⟨Z403,(R u98 Z1739 98),Z3488,Z403⟩,⟨Z713,Z2053,(R Z3952 u112 112),Z713⟩,⟨Z1063,(R (R (R Z2379 u109 109) u112 112) u126 126),Z4062,Z1063⟩⟩,⟨⟨(R u65 Z129 65),Z1478,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u65 Z129 65)⟩,⟨(R Z484 u2 2),(R u98 Z1837 98),Z3765,(R Z484 u2 2)⟩,⟨Z782,(R u98 Z2152 98),(R Z3973 u79 79),Z782⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),(R Z4084 u109 109),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1509,Z2994,(R u65 Z237 65)⟩,⟨(R Z559 u79 79),(R u98 Z1937 98),Z3906,(R Z559 u79 79)⟩,⟨Z820,(R (R u107 Z2220 107) u123 123),Z4021,Z820⟩,⟨(R u84 Z1227 84),(R u84 Z2692 84),Z4111,(R u84 Z1227 84)⟩⟩,⟨⟨Z330,(R (R Z1655 u95 95) u128 128),(R u127 Z3163 127),Z330⟩,⟨Z617,(R Z2007 u119 119),Z3928,Z617⟩,⟨Z961,(R Z2275 u112 112),(R Z4041 u112 112),Z961⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z2755,Z4143,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1427,Z2898,(R u65 Z27 65)⟩,⟨(R u1 Z414 1),(R u107 Z1781 107),Z3496,(R u1 Z414 1)⟩,⟨Z721,(R Z2063 u112 112),Z3958,Z721⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4067,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z184 84),Z1491,Z2947,(R u84 Z184 84)⟩,⟨(R (R Z510 u66 66) u90 90),Z1866,Z3823,(R (R Z510 u66 66) u90 90)⟩,⟨Z786,(R u98 Z2161 98),(R Z3978 u79 79),Z786⟩,⟨Z1184,(R (R Z2646 u119 119) u123 123),Z4094,Z1184⟩⟩,⟨⟨Z275,Z1516,(R (R (R Z3092 u59 59) u64 64) u188 188),Z275⟩,⟨(R Z590 u140 140),(R u98 Z1944 98),Z3913,(R Z590 u140 140)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2235,Z4026,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1248,Z2733,(R Z4127 u109 109),Z1248⟩⟩,⟨⟨Z342,(R u34 (R u1 Z1668 1) 34),(R (R (R Z3199 u61 61) u64 64) u190 190),Z342⟩,⟨Z628,Z2011,Z3935,Z628⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R (R Z2300 u47 47) u61 61) u173 173),Z4047,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1370,(R (R (R Z2804 u86 86) u114 114) u126 126),Z4154,Z1370⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u84 Z1437 84),(R (R Z2907 u119 119) u128 128),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u65 Z441 65),(R u107 Z1792 107),Z3613,(R u65 Z441 65)⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u107 Z2094 107),(R Z3963 u79 79),(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1077 18),Z2525,Z4074,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1496 u95 95),Z2958,(R u1 Z206 1)⟩,⟨Z529,Z1894,Z3895,Z529⟩,⟨Z793,(R u107 Z2200 107),Z3993,Z793⟩,⟨(R u84 Z1213 84),(R Z2670 u20 20),(R Z4101 u126 126),(R u84 Z1213 84)⟩⟩,⟨⟨Z300,Z1606,Z3111,Z300⟩,⟨Z601,Z1955,(R Z3917 u126 126),Z601⟩,⟨Z917,Z2242,Z4031,Z917⟩,⟨Z1274,Z2745,(R Z4131 u109 109),Z1274⟩⟩,⟨⟨(R Z350 u79 79),(R u98 (R u65 Z1694 65) 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R Z350 u79 79)⟩,⟨Z650,Z2020,(R Z3939 u126 126),Z650⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2332,Z4052,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R Z1391 u123 123),(R u63 (R u55 Z2814 55) 63),Z4158,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1447,Z2912,(R u65 Z125 65)⟩,⟨(R u65 Z449 65),(R u98 Z1826 98),Z3639,(R u65 Z449 65)⟩,⟨Z778,(R u34 Z2137 34),(R Z3968 u79 79),Z778⟩,⟨Z1156,(R u34 (R u18 Z2551 18) 34),(R Z4078 u126 126),Z1156⟩⟩,⟨⟨(R u65 Z227 65),Z1501,(R Z2962 u123 123),(R u65 Z227 65)⟩,⟨(R u107 Z547 107),Z1905,Z3901,(R u107 Z547 107)⟩,⟨Z797,(R u107 Z2211 107),Z4017,Z797⟩,⟨Z1217,Z2681,Z4106,Z1217⟩⟩,⟨⟨Z310,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z3120 u123 123) u128 128),Z310⟩,⟨Z613,Z1991,Z3923,Z613⟩,⟨(R u84 Z950 84),(R u107 Z2258 107),Z4035,(R u84 Z950 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2749 u119 119),(R Z4137 u112 112),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z394,(R u98 Z1731 98),Z3327,Z394⟩,⟨(R (R Z670 u79 79) u109 109),Z2041,Z3946,(R (R Z670 u79 79) u109 109)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2343,Z4057,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1400,(R u63 (R u55 Z2821 55) 63),Z4162,Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1413,(R u55 Z2862 55),(R Z4167 u126 126)⟩,⟨Z404,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3489,Z404⟩,⟨Z716,Z2056,Z3955,Z716⟩,⟨Z1064,(R u127 (R u107 Z2425 107) 127),Z4063,Z1064⟩⟩,⟨⟨(R u65 Z130 65),Z1480,Z2944,(R u65 Z130 65)⟩,⟨Z486,(R u98 Z1839 98),Z3794,Z486⟩,⟨Z783,(R u98 Z2154 98),(R Z3975 u79 79),Z783⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R Z4085 u112 112),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1510,(R (R (R Z3016 u90 90) u114 114) u126 126),(R u65 Z238 65)⟩,⟨Z565,(R u98 Z1938 98),(R Z3908 u109 109),Z565⟩,⟨(R (R Z825 u79 79) u112 112),(R (R u107 Z2221 107) u123 123),Z4022,(R (R Z825 u79 79) u112 112)⟩,⟨Z1228,Z2700,Z4112,Z1228⟩⟩,⟨⟨Z332,(R (R Z1656 u95 95) u128 128),(R u127 Z3165 127),Z332⟩,⟨Z618,(R Z2008 u119 119),(R Z3930 u109 109),Z618⟩,⟨Z962,Z2283,Z4044,Z962⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z2776,Z4145,(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 Z1428 84),Z2901,(R u65 Z28 65)⟩,⟨(R u65 Z434 65),(R u107 Z1789 107),Z3498,(R u65 Z434 65)⟩,⟨Z722,Z2064,Z3959,Z722⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z4069 u109 109),(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨Z185,Z1493,Z2948,Z185⟩,⟨Z512,Z1881,Z3854,Z512⟩,⟨Z787,(R u98 Z2163 98),(R Z3979 u79 79),Z787⟩,⟨Z1190,Z2647,Z4096,Z1190⟩⟩,⟨⟨Z282,Z1529,(R (R (R Z3093 u59 59) u64 64) u188 188),Z282⟩,⟨Z593,(R u98 Z1948 98),Z3914,Z593⟩,⟨(R u18 (R u1 Z838 1) 18),Z2236,Z4028,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1256,Z2735,(R Z4128 u109 109),Z1256⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1669 1) 34),(R (R (R Z3200 u61 61) u64 64) u190 190),Z345⟩,⟨Z631,Z2013,Z3936,Z631⟩,⟨(R u84 (R u82 Z998 82) 84),Z2329,Z4048,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1381,(R (R (R Z2805 u86 86) u114 114) u126 126),Z4155,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u84 Z1438 84),(R (R Z2909 u119 119) u128 128),(R u1 Z91 1)⟩,⟨(R u65 Z443 65),Z1795,Z3632,(R u65 Z443 65)⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),Z2100,(R Z3964 u79 79),(R (R (R Z749 u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1094 18),(R (R Z2537 u81 81) u114 114),Z4075,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1497 u95 95),(R Z2959 u123 123),(R u65 Z221 65)⟩,⟨Z541,(R Z1899 u109 109),Z3896,Z541⟩,⟨Z794,(R u107 Z2201 107),Z4007,Z794⟩,⟨(R u84 Z1214 84),Z2678,(R Z4102 u126 126),(R u84 Z1214 84)⟩⟩,⟨⟨Z302,(R (R (R Z1628 u31 31) u64 64) u160 160),Z3113,Z302⟩,⟨Z606,Z1958,Z3918,Z606⟩,⟨(R Z940 u20 20),(R u107 Z2252 107),Z4032,(R Z940 u20 20)⟩,⟨Z1277,Z2746,(R (R Z4132 u109 109) u126 126),Z1277⟩⟩,⟨⟨(R Z351 u79 79),(R u98 (R u65 Z1695 65) 98),Z3317,(R Z351 u79 79)⟩,⟨Z652,Z2031,(R Z3940 u79 79),Z652⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2333,Z4053,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 (R u55 Z2815 55) 63),Z4159,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2922,(R u65 Z126 65)⟩,⟨(R u65 Z450 65),(R u98 Z1827 98),Z3641,(R u65 Z450 65)⟩,⟨Z779,(R u98 Z2145 98),(R Z3969 u79 79),Z779⟩,⟨Z1158,(R u34 (R u18 Z2557 18) 34),Z4079,Z1158⟩⟩,⟨⟨(R u65 Z231 65),Z1502,(R Z2964 u123 123),(R u65 Z231 65)⟩,⟨(R u107 Z548 107),(R u34 Z1917 34),Z3902,(R u107 Z548 107)⟩,⟨Z814,(R u107 Z2214 107),Z4018,Z814⟩,⟨Z1218,(R u84 Z2682 84),Z4108,Z1218⟩⟩,⟨⟨Z315,Z1643,(R Z3121 u123 123),Z315⟩,⟨Z614,Z1999,Z3924,Z614⟩,⟨(R u84 Z952 84),(R u107 Z2259 107),Z4037,(R u84 Z952 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2750 u119 119),(R Z4138 u112 112),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z398,(R u98 Z1732 98),Z3328,Z398⟩,⟨Z700,Z2043,Z3948,Z700⟩,⟨(R u84 Z1021 84),Z2345,Z4059,(R u84 Z1021 84)⟩,⟨Z1401,(R u63 (R u55 Z2823 55) 63),Z4163,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z1425 84),(R u55 Z2863 55),(R u65 Z24 65)⟩,⟨Z405,(R u107 Z1777 107),Z3491,Z405⟩,⟨Z719,(R Z2058 u112 112),Z3956,Z719⟩,⟨Z1065,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z4064 u126 126),Z1065⟩⟩,⟨⟨Z139,Z1482,Z2945,Z139⟩,⟨Z498,Z1850,Z3813,Z498⟩,⟨Z784,(R u98 Z2157 98),(R Z3976 u79 79),Z784⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2643 u119 119),(R Z4086 u112 112),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1513,(R (R (R Z3017 u90 90) u114 114) u126 126),(R u65 Z239 65)⟩,⟨Z575,(R u98 Z1942 98),(R Z3909 u112 112),Z575⟩,⟨(R (R Z828 u79 79) u112 112),(R (R u107 Z2222 107) u123 123),(R Z4024 u109 109),(R (R Z828 u79 79) u112 112)⟩,⟨Z1235,(R u55 Z2703 55),(R Z4113 u126 126),Z1235⟩⟩,⟨⟨Z333,(R (R Z1657 u95 95) u128 128),(R (R Z3175 u109 109) u126 126),Z333⟩,⟨Z621,(R Z2009 u119 119),(R Z3931 u112 112),Z621⟩,⟨Z963,(R (R (R Z2297 u47 47) u61 61) u173 173),Z4045,Z963⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z2782,(R Z4151 u126 126),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u84 Z1429 84),Z2904,(R u65 Z30 65)⟩,⟨(R u65 Z437 65),(R u107 Z1790 107),Z3521,(R u65 Z437 65)⟩,⟨Z723,Z2070,(R Z3960 u126 126),Z723⟩,⟨(R (R Z1072 u81 81) u86 86),Z2488,(R Z4070 u112 112),(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1494 u95 95),Z2955,(R u84 Z186 84)⟩,⟨Z518,Z1882,Z3866,Z518⟩,⟨Z790,(R u107 Z2197 107),(R (R Z3980 u79 79) u126 126),Z790⟩,⟨Z1191,Z2652,Z4098,Z1191⟩⟩,⟨⟨Z288,(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z3094 u59 59) u64 64) u188 188),Z288⟩,⟨Z595,(R u98 Z1949 98),Z3915,Z595⟩,⟨(R u18 (R u1 Z840 1) 18),Z2240,Z4029,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1260,Z2743,(R Z4129 u109 109),Z1260⟩⟩,⟨⟨(R Z347 u79 79),(R u98 (R u65 Z1689 65) 98),(R (R (R Z3201 u61 61) u64 64) u190 190),(R Z347 u79 79)⟩,⟨Z633,Z2016,Z3937,Z633⟩,⟨(R u84 (R u82 Z999 82) 84),Z2330,(R Z4049 u126 126),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R u55 Z2808 55) 63),Z4156,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1439,(R (R Z2910 u119 119) u128 128),(R u1 Z99 1)⟩,⟨(R u65 Z446 65),(R u34 Z1810 34),Z3635,(R u65 Z446 65)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u107 Z2106 107),(R Z3965 u79 79),(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨Z1129,(R (R Z2538 u81 81) u114 114),Z4076,Z1129⟩⟩,⟨⟨(R u65 Z225 65),(R Z1499 u95 95),(R Z2960 u123 123),(R u65 Z225 65)⟩,⟨(R u107 Z542 107),(R Z1900 u109 109),(R Z3897 u79 79),(R u107 Z542 107)⟩,⟨Z795,(R u107 Z2205 107),Z4009,Z795⟩,⟨(R u84 Z1215 84),Z2679,(R Z4104 u109 109),(R u84 Z1215 84)⟩⟩,⟨⟨Z308,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z3118 u123 123) u128 128),Z308⟩,⟨Z611,(R u55 Z1961 55),(R Z3919 u79 79),Z611⟩,⟨(R u84 Z948 84),(R u107 Z2253 107),(R Z4033 u126 126),(R u84 Z948 84)⟩,⟨Z1280,(R Z2747 u119 119),(R Z4135 u112 112),Z1280⟩⟩,⟨⟨Z384,(R u34 (R Z1729 u2 2) 34),Z3318,Z384⟩,⟨(R (R Z667 u79 79) u109 109),Z2034,Z3943,(R (R Z667 u79 79) u109 109)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2339,(R Z4055 u109 109),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 (R u55 Z2817 55) 63),Z4160,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z127 65)⟩,⟨(R u65 Z452 65),(R u98 Z1828 98),Z3691,(R u65 Z452 65)⟩,⟨Z780,(R u98 Z2148 98),(R (R Z3971 u79 79) u109 109),Z780⟩,⟨Z1167,(R u34 (R u18 Z2560 18) 34),Z4080,Z1167⟩⟩,⟨⟨(R u65 Z232 65),Z1503,Z2965,(R u65 Z232 65)⟩,⟨(R u107 Z554 107),(R u98 Z1932 98),Z3903,(R u107 Z554 107)⟩,⟨Z815,(R (R u107 Z2217 107) u123 123),Z4019,Z815⟩,⟨(R u84 Z1225 84),Z2690,Z4109,(R u84 Z1225 84)⟩⟩,⟨⟨Z320,Z1644,(R (R Z3122 u123 123) u128 128),Z320⟩,⟨Z615,Z2002,Z3925,Z615⟩,⟨(R u84 Z953 84),Z2265,Z4038,(R u84 Z953 84)⟩,⟨(R u18 Z1297 18),(R Z2752 u119 119),(R Z4139 u112 112),(R u18 Z1297 18)⟩⟩,⟨⟨Z400,(R u98 Z1735 98),Z3412,Z400⟩,⟨Z707,Z2044,Z3949,Z707⟩,⟨Z1023,(R (R (R Z2376 u109 109) u112 112) u126 126),Z4060,Z1023⟩,⟨Z1404,(R u63 (R u55 Z2824 55) 63),(R Z4164 u126 126),Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1426,(R u55 Z2869 55),(R u65 Z25 65)⟩,⟨Z406,(R u107 Z1780 107),Z3495,Z406⟩,⟨Z720,(R Z2059 u112 112),Z3957,Z720⟩,⟨Z1069,(R (R (R Z2458 u47 47) u64 64) u176 176),Z4066,Z1069⟩⟩,⟨⟨Z172,Z1490,Z2946,Z172⟩,⟨(R (R Z509 u66 66) u90 90),Z1852,Z3816,(R (R Z509 u66 66) u90 90)⟩,⟨Z785,(R u98 Z2160 98),(R Z3977 u79 79),Z785⟩,⟨Z1182,(R (R Z2645 u119 119) u123 123),Z4092,Z1182⟩⟩,⟨⟨Z244,Z1515,Z3071,Z244⟩,⟨(R Z588 u140 140),(R u98 Z1943 98),Z3912,(R Z588 u140 140)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2223,(R Z4025 u112 112),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1236,Z2732,(R (R Z4124 u109 109) u112 112),Z1236⟩⟩,⟨⟨Z336,(R u34 (R u1 Z1666 1) 34),(R (R (R Z3198 u61 61) u64 64) u190 190),Z336⟩,⟨Z622,(R Z2010 u119 119),Z3934,Z622⟩,⟨(R Z969 u81 81),(R (R (R Z2299 u47 47) u61 61) u173 173),Z4046,(R Z969 u81 81)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2801 u86 86) u114 114) u126 126),Z4153,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1430,(R (R Z2906 u119 119) u128 128),(R u65 Z32 65)⟩,⟨(R u65 Z440 65),Z1791,Z3553,(R u65 Z440 65)⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u107 Z2093 107),(R Z3961 u79 79),(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2511,Z4073,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z194,(R Z1495 u95 95),Z2957,Z194⟩,⟨Z524,Z1888,Z3868,Z524⟩,⟨Z792,(R u107 Z2198 107),Z3985,Z792⟩,⟨Z1202,Z2655,Z4100,Z1202⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z3096 u59 59) u64 64) u188 188),(R (R Z296 u66 66) u86 86)⟩,⟨Z600,(R u98 Z1950 98),Z3916,Z600⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2241,Z4030,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1273,Z2744,(R Z4130 u109 109),Z1273⟩⟩,⟨⟨(R Z348 u79 79),(R u98 (R u65 Z1692 65) 98),(R u127 Z3255 127),(R Z348 u79 79)⟩,⟨Z634,Z2019,Z3938,Z634⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2331,Z4050,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u55 Z2811 55) 63),(R Z4157 u126 126),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u84 Z1440 84),(R Z2911 u128 128),(R u1 Z102 1)⟩,⟨(R u65 Z447 65),(R u34 Z1815 34),Z3637,(R u65 Z447 65)⟩,⟨Z777,(R Z2115 u109 109),(R Z3966 u79 79),Z777⟩,⟨(R u55 Z1139 55),(R (R Z2539 u81 81) u114 114),Z4077,(R u55 Z1139 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1500,(R Z2961 u123 123),(R u65 Z226 65)⟩,⟨Z546,(R Z1903 u109 109),Z3900,Z546⟩,⟨Z796,(R u107 Z2207 107),(R Z4015 u126 126),Z796⟩,⟨Z1216,(R u84 Z2680 84),(R Z4105 u112 112),Z1216⟩⟩,⟨⟨Z309,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z3119 u123 123) u128 128),Z309⟩,⟨Z612,Z1985,Z3922,Z612⟩,⟨(R u84 Z949 84),(R u107 Z2257 107),Z4034,(R u84 Z949 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2748 u119 119),(R Z4136 u112 112),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z388,(R u98 Z1730 98),Z3325,Z388⟩,⟨(R (R Z668 u79 79) u109 109),Z2040,Z3945,(R (R Z668 u79 79) u109 109)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2341,(R Z4056 u112 112),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1394,(R u63 (R u55 Z2820 55) 63),(R Z4161 u126 126),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u65 Z128 65)⟩,⟨Z455,(R u98 Z1836 98),Z3756,Z455⟩,⟨Z781,(R u98 Z2151 98),(R (R Z3972 u79 79) u112 112),Z781⟩,⟨(R (R Z1177 u95 95) u119 119),Z2594,(R Z4083 u109 109),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1504,Z2966,(R u65 Z233 65)⟩,⟨(R u107 Z558 107),(R u98 Z1936 98),Z3905,(R u107 Z558 107)⟩,⟨Z817,(R (R u107 Z2219 107) u123 123),Z4020,Z817⟩,⟨(R u84 Z1226 84),(R u84 Z2691 84),Z4110,(R u84 Z1226 84)⟩⟩,⟨⟨Z329,(R (R Z1654 u95 95) u128 128),(R u127 Z3161 127),Z329⟩,⟨Z616,(R Z2005 u119 119),Z3927,Z616⟩,⟨Z960,Z2269,(R Z4040 u109 109),Z960⟩,⟨Z1341,Z2753,(R (R Z4140 u112 112) u126 126),Z1341⟩⟩,⟨⟨Z401,(R u98 Z1736 98),Z3417,Z401⟩,⟨Z711,Z2047,(R Z3951 u109 109),Z711⟩,⟨Z1046,(R (R (R Z2378 u109 109) u112 112) u126 126),Z4061,Z1046⟩,⟨Z1406,(R u63 (R u55 Z2826 55) 63),Z4165,Z1406⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
