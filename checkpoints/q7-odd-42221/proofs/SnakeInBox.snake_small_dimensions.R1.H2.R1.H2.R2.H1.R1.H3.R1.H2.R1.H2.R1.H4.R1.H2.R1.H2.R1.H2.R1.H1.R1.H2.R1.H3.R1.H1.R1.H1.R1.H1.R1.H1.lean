import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2353632 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105564391079976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391493) (lf 954873085387358340) (lf 7986667575)) (node (node (lf 385041) (lf 13087752250) (lf 385041) (lf 385041)) (lf 3288719399) (lf 46734814781461) (lf 3277089)) (node (node (lf 117110136316053) (lf 2080975) (lf 117110136316053) (lf 117110136316053)) (lf 34638307581975) (lf 1794203) (lf 3473749)) (node (lf 10478020867438799962132) (lf 35738356244527) (lf 66528037642343) (lf 1597575))) (node (node (node (lf 4630814725) (lf 102266124582956) (lf 4630814725) (lf 4630814725)) (lf 88858040197222780681601030) (lf 44535120453641) (lf 17114710206)) (node (node (lf 5435957257) (lf 13893107776) (lf 5435957257) (lf 5435957257)) (lf 8781505959783715651750) (lf 1761367) (lf 3440941)) (node (node (lf 100615582834835) (lf 1835120) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719541) (lf 123710025195735) (lf 3424613)) (node (lf 14966579355) (lf 140200686117023) (lf 1925227) (lf 917511))) (node (node (node (lf 22541666164741) (lf 102266661453876) (lf 22541666164741) (lf 22541666164741)) (lf 10920940888539839889416) (lf 876623) (lf 3449251)) (node (node (lf 14161191059) (lf 1835075) (lf 14161191059) (lf 14161191059)) (lf 91882494582086001678942224) (lf 48934106603545) (lf 3359035)) (node (lf 18143619751945) (lf 106115288604825) (lf 7181475939) (lf 3539313)) (node (lf 123705863954589) (lf 96718788228421268288176160) (lf 140203773485287) (lf 10201194520))) (node (node (node (lf 110512261177481) (lf 105565330604086) (lf 110512261177481) (lf 110512261177481)) (lf 10994736881380318601250) (lf 12396576851988690042896) (lf 3326223)) (node (node (lf 46732801155093) (lf 125357748158536) (lf 46732801155093) (lf 46732801155093)) (lf 3691405347) (lf 119311441666201) (lf 3227975)) (node (lf 1269787) (lf 12550750362) (lf 1892455) (lf 10200743943)) (node (lf 1335331) (lf 1630403) (lf 974931) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 11274936360) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 56630687899719) (lf 1693423836756623464)) (node (node (lf 9961593105864873607174) (lf 116560715481146) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 12544182333624451366932) (lf 3227943)) (node (node (lf 6641530511650192507012) (lf 126458065109076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437512784544503578646) (lf 1843419) (lf 3408215)) (node (lf 2214846487) (lf 34638576148527) (lf 66527500754985) (lf 1105999))) (node (node (node (lf 13221601413) (lf 109962706092076) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 99135754527523827993837576) (lf 70926621089857)) (node (node (lf 10805715085) (lf 125357211287616) (lf 10805715085) (lf 10805715085)) (lf 35737416622121) (lf 103367511405016791359471638) (lf 3375413)) (node (node (lf 118209782161559) (lf 15301738596) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719529) (lf 140202699612375) (lf 3359079)) (node (lf 1318945) (lf 140200551866543) (lf 1925291) (lf 2080775))) (node (node (node (lf 40134926016521) (lf 109963242962996) (lf 40134926016521) (lf 40134926016521)) (lf 828759099802173576) (lf 128657491869890) (lf 3383707)) (node (node (lf 945840594210685075) (lf 15435874371) (lf 945840594210685075) (lf 945840594210685075)) (lf 106114751766697) (lf 66526426865737) (lf 3211583)) (node (lf 10330573011789929414664) (lf 7084382990303170461848) (lf 15772459235) (lf 3408249)) (node (lf 88521223381137) (lf 106115691389089) (lf 1144045712696787118) (lf 125354526933016))) (node (node (node (lf 7379454317793297612932) (lf 12214460470) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1053937981860438178) (lf 5839167571) (lf 3375385)) (node (node (lf 46732801122309) (lf 17047289928) (lf 46732801122309) (lf 46732801122309)) (lf 11363464594523139899412) (lf 136903762026697) (lf 3457353)) (node (lf 50031738724379) (lf 35738222026781) (lf 108203214782563847118569510) (lf 11274616839)) (node (lf 2886000675) (lf 55530505183301) (lf 1007667) (lf 116558702215196)))) (node (node (node (node (lf 1597587) (lf 15033761832) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 127008023060679) (lf 2040024)) (node (node (lf 1302663) (lf 126456320278586) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 119311307530437) (lf 3408169)) (node (node (lf 30238247673875) (lf 15034138710) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091735) (lf 1843413) (lf 3539291)) (node (lf 6375596055) (lf 106115691405495) (lf 62129454227497) (lf 14362001415))) (node (node (node (lf 188423) (lf 117659287601196) (lf 188423) (lf 188423)) (lf 127005875298467) (lf 972891882211819716) (lf 3195139)) (node (node (lf 11879587985) (lf 17047224384) (lf 11879587985) (lf 11879587985)) (lf 26941055115281) (lf 999917878962176198) (lf 3506485)) (node (node (lf 6715326495144419672198) (lf 136354877866086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297257) (lf 15101321425) (lf 3457387)) (node (lf 18143888220177) (lf 7084410014100092207262) (lf 15772459181) (lf 94568200896536))) (node (node (node (lf 84122371432581) (lf 117659824472116) (lf 84122371432581) (lf 84122371432581)) (lf 828759099802173576) (lf 647239) (lf 3293449)) (node (node (lf 29139004465171) (lf 16643981379) (lf 29139004465171) (lf 29139004465171)) (lf 864788446912544936) (lf 123709622509781) (lf 3408193)) (node (lf 88520954929289) (lf 9150449853405299277976) (lf 15772442787) (lf 3506553)) (node (lf 123705863938193) (lf 106115624206496) (lf 13577380161132323209296) (lf 17046896664))) (node (node (node (lf 42334217805837) (lf 15033876534) (lf 42334217805837) (lf 42334217805837)) (lf 11068316686594672508964) (lf 14430150867) (lf 3522841)) (node (node (lf 117108257235091) (lf 1835087) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 123709622395033) (lf 3195211)) (node (lf 102814874558611) (lf 35738221977645) (lf 130857387704486) (lf 12080021511)) (node (lf 15235113123) (lf 55531042021381) (lf 13651140118577370775602) (lf 126454307012636)))) (node (node (node (node (lf 1409359877) (lf 136350717116456) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 1646665) (lf 8255266875)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 14564368581) (lf 3195179)) (node (node (lf 47832446984211) (lf 136353804124246) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168982) (lf 123159933780124) (lf 3342687)) (node (lf 12819112095) (lf 106115691372719) (lf 66528037642313) (lf 15301640199))) (node (node (node (lf 1237127) (lf 11543642156) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 972891882211819656) (lf 3293443)) (node (node (lf 1204243) (lf 14227767363) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 999917328870719638) (lf 3424567)) (node (node (lf 13745439023113) (lf 17047683192) (lf 13745439023113) (lf 13745439023113)) (lf 136902151184565) (lf 15101206689) (lf 3375473)) (node (lf 10625473221738958618640) (lf 70922862567457) (lf 1957999) (lf 105563317338136))) (node (node (node (lf 110511187370117) (lf 12080513076) (lf 110511187370117) (lf 110511187370117)) (lf 32438613270563) (lf 1695943) (lf 3211535)) (node (node (lf 29139004497941) (lf 13422420040) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 123709622509769) (lf 3547567)) (node (lf 7969822190145161576596) (lf 94905178124558541550665754) (lf 1603338648727339044) (lf 3416479)) (node (lf 123708011454617) (lf 581699) (lf 111225898279995991730552880) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 14430134419) (lf 3522845)) (node (node (lf 99516339658901) (lf 1695856) (lf 99516339658901) (lf 99516339658901)) (lf 12349513876) (lf 9150593986187708924056) (lf 3211601)) (node (lf 1286173) (lf 11658630518499585720348) (lf 62129454243941) (lf 12482723847)) (node (lf 55528088969251) (lf 117111478853765) (lf 8121147479) (lf 94569274638376))))) (node (node (node (node (node (lf 1106053) (lf 11274838056) (lf 1106053) (lf 1106053)) (lf 55528357437477) (lf 1026930679425286276) (lf 2039929)) (node (node (lf 647185) (lf 109963645616186) (lf 647185) (lf 647185)) (lf 4228259887) (lf 48933972254741) (lf 3359011)) (node (node (lf 99516339626117) (lf 117661971955796) (lf 99516339626117) (lf 99516339626117)) (lf 65424633159703) (lf 14967070875) (lf 3490133)) (node (lf 10478020867438799912972) (lf 35738356244511) (lf 62129454243913) (lf 13422362631))) (node (node (node (lf 10000343173) (lf 105564659515436) (lf 10000343173) (lf 10000343173)) (lf 88859811084653856798556166) (lf 44535120437257) (lf 17114579134)) (node (node (lf 3288604689) (lf 116561118134336) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 48934106488855) (lf 3457325)) (node (node (lf 118207768879251) (lf 16644833400) (lf 118207768879251) (lf 118207768879251)) (lf 101717107974313) (lf 140202833862875) (lf 3457381)) (node (lf 12819095703) (lf 105015911309487) (lf 13355992209000575549482) (lf 1106032))) (node (node (node (lf 40133852209157) (lf 105565196386356) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 3482023)) (node (node (lf 10403111059) (lf 1835203) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 66526426882121) (lf 3440955)) (node (lf 48930482233365) (lf 136902151184553) (lf 6778806307) (lf 3359091)) (node (lf 106113677910169) (lf 11806492703664705503264) (lf 140203773485231) (lf 116558433779736))) (node (node (node (lf 110512261243017) (lf 12214362166) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 123709085524113) (lf 3178773)) (node (node (lf 29139004465157) (lf 126457259802696) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 136903762043033) (lf 3342663)) (node (lf 32437673631771) (lf 104466155389082) (lf 108203214782563847118798918) (lf 10201653272)) (node (lf 2617548835) (lf 1728707) (lf 974899) (lf 109961632350236)))) (node (node (node (node (lf 1204359) (lf 13892911144) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 98530627489893313900199942) (lf 1693423836756623448)) (node (node (lf 1187975) (lf 117660227125306) (lf 1187975) (lf 1187975)) (lf 4228243495) (lf 1531270608053633044) (lf 3309863)) (node (node (lf 7822122132367603810436) (lf 14227996756) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437512780695877238806) (lf 15101288605) (lf 3473751)) (node (lf 4228128799) (lf 34638576148511) (lf 57731273269289) (lf 1695879))) (node (node (node (lf 13221666949) (lf 11543371820) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 99135754527527676485877768) (lf 211114890494016)) (node (node (lf 10805715081) (lf 126456722931776) (lf 10805715081) (lf 10805715081)) (lf 62125695688745) (lf 103367511432038939215052822) (lf 3391797)) (node (node (lf 100615985488019) (lf 136354743648356) (lf 100615985488019) (lf 100615985488019)) (lf 106115288719513) (lf 140202699579551) (lf 3408231)) (node (lf 18144022470681) (lf 140200551866527) (lf 16040943843) (lf 2080903))) (node (node (node (lf 40134926082057) (lf 12080242740) (lf 40134926082057) (lf 40134926082057)) (lf 101166882300070) (lf 5436448837) (lf 3178761)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 48933972287513) (lf 3277119)) (node (lf 10330573015638421454856) (lf 9150449853405433594008) (lf 15369789603) (lf 3424633)) (node (lf 106113677893785) (lf 869299194036617376) (lf 70926084202545) (lf 126454038577176))) (node (node (node (lf 1155085) (lf 13893025846) (lf 1155085) (lf 1155085)) (lf 1053944579064430763) (lf 6107603027) (lf 3408153)) (node (node (lf 83418980732527781374738436) (lf 14227767375) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141674136125476) (lf 119311307448473) (lf 3490121)) (node (lf 10404368998033204142098) (lf 33539064504365) (lf 108203214782563297027211302) (lf 11275395112)) (node (lf 87650737709102135901454371) (lf 55531042054213) (lf 811091) (lf 117658213859356)))) (node (node (node (node (lf 1597603) (lf 125355600674856) (lf 1597603) (lf 1597603)) (lf 88255274378863047984037892) (lf 7896134315035445444742) (lf 2039992)) (node (node (lf 1433735) (lf 12483166266) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 119311307530389) (lf 3424553)) (node (node (lf 30238650343447) (lf 125358687682646) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 15101239453) (lf 3244383)) (node (lf 6375858207) (lf 106115691405487) (lf 66527500738633) (lf 14362402902))) (node (node (node (lf 319495) (lf 15033794604) (lf 319495) (lf 319495)) (lf 127005875364007) (lf 7969930299079227113608) (lf 3227907)) (node (node (lf 14027071633) (lf 13423370312) (lf 14027071633) (lf 14027071633)) (lf 62125695672361) (lf 999917878962176150) (lf 3522869)) (node (node (lf 7895918115861830975622) (lf 17047535718) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297241) (lf 15101321377) (lf 3211631)) (node (lf 35736342732825) (lf 9371810785588751483038) (lf 1925293) (lf 98966247473176))) (node (node (node (lf 92918464454789) (lf 15033860148) (lf 92918464454789) (lf 92918464454789)) (lf 101166882300040) (lf 778319) (lf 3178765)) (node (node (lf 46731190509587) (lf 16644595832) (lf 46731190509587) (lf 46731190509587)) (lf 864788446912544912) (lf 119311441764553) (lf 3440961)) (node (lf 119307817394327) (lf 1531963) (lf 8634112179769926238370) (lf 3539321)) (node (lf 123708011454621) (lf 869299194036617376) (lf 13577380161132323209264) (lf 92369446043676))) (node (node (node (lf 9887797112474236461060) (lf 125356540198966) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068316686594672508940) (lf 14698586323) (lf 3277083)) (node (node (lf 99516339626131) (lf 15301640271) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136010772) (lf 136904298930329) (lf 3244363)) (node (lf 120409073885339) (lf 35738221977629) (lf 127008761233574) (lf 12080701492)) (node (lf 124256223805603) (lf 97926090784102505085681668) (lf 1859795) (lf 10469900316)))) (node (node (node (node (lf 2483101701) (lf 17047027752) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 44535120453701) (lf 8255135803)) (node (node (lf 3288473613) (lf 13087801408) (lf 3288473613) (lf 3288473613)) (lf 12819226791) (lf 14564368533) (lf 3244331)) (node (node (lf 47832447049751) (lf 17047404630) (lf 47832447049751) (lf 47832447049751)) (lf 101167352037526) (lf 1826911) (lf 3514795)) (node (lf 14966595743) (lf 106115691372703) (lf 66528037642281) (lf 15301927012))) (node (node (node (lf 1368199) (lf 136350985551916) (lf 1368199) (lf 1368199)) (lf 1384489) (lf 972891882211803272) (lf 3326211)) (node (node (lf 1543675923) (lf 14228676692) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 1777753) (lf 3473719)) (node (lf 48929945346069) (lf 101716973658265) (lf 1013431976446263456) (lf 3441009)) (node (lf 10625612834976808763408) (lf 11806208975238779502624) (lf 62129856929839) (lf 10201096216))) (node (node (node (lf 110512261111941) (lf 136351522422836) (lf 110512261111941) (lf 110512261111941)) (lf 58827831877675) (lf 1827023) (lf 3244303)) (node (node (lf 46731190542357) (lf 116561655005256) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 136904298930391) (lf 3227973)) (node (lf 7969822186296669536392) (lf 104466155389082) (lf 13134550210374361710628) (lf 3383707)) (node (lf 123708011454609) (lf 680003) (lf 13577380161131920359472) (lf 102265050841116))) (node (node (node (lf 95118293049477) (lf 17047142454) (lf 95118293049477) (lf 95118293049477)) (lf 96768634470540) (lf 14698569875) (lf 3178785)) (node (node (lf 117108525703317) (lf 16643981391) (lf 117108525703317) (lf 117108525703317)) (lf 12349513876) (lf 12765696389844703002650) (lf 3244369)) (node (lf 18143888236565) (lf 11658630518499585654812) (lf 66527500755045) (lf 12483354682)) (node (lf 29140078338083) (lf 125907571875973) (lf 8121147447) (lf 98967321215016))))) (node (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 1026937276495052932) (lf 70926621139033)) (node (node (lf 647199) (lf 12482895930) (lf 647199) (lf 647199)) (lf 7449485359) (lf 1531272257522516036) (lf 3178789)) (node (node (lf 117110136348821) (lf 15034122324) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 14698569883) (lf 3539285)) (node (lf 10537361557) (lf 35738356211759) (lf 62129454243881) (lf 13422878792))) (node (node (node (lf 13221568645) (lf 11543273516) (lf 13221568645) (lf 13221568645)) (lf 88859811120685952352403462) (lf 99135754527527676485877828) (lf 140203706269886)) (node (node (lf 5436088337) (lf 117660629778496) (lf 5436088337) (lf 5436088337)) (lf 26941189365801) (lf 103367511432038939215151174) (lf 3522861)) (node (node (lf 100615985504407) (lf 2080992) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974297) (lf 140202833862871) (lf 3506533)) (node (lf 14966579351) (lf 105015911309471) (lf 1958123) (lf 16643981319))) (node (node (node (lf 22541666230281) (lf 12080144436) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331913224) (lf 1794243) (lf 3514795)) (node (node (lf 14161207443) (lf 15301640259) (lf 14161207443) (lf 14161207443)) (lf 106114751783085) (lf 48934106505241) (lf 3244349)) (node (lf 48930482233353) (lf 136902151184537) (lf 6913024035) (lf 3252619)) (node (lf 123705863954585) (lf 11806492703664571285536) (lf 140203773452463) (lf 117657945423896))) (node (node (node (lf 7379382255801213173892) (lf 13087719478) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102815948431523) (lf 123159329751240) (lf 3211543)) (node (node (lf 46731190509573) (lf 13422690376) (lf 46731190509573) (lf 46731190509573)) (lf 1482805) (lf 136904298930389) (lf 3375433)) (node (lf 32437539397651) (lf 35738222026805) (lf 108203214782563847118798886) (lf 10469212167)) (node (lf 2885984291) (lf 1859779) (lf 1007715) (lf 10469629980)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 98531217785703672605851654) (lf 1693419988264484952)) (node (node (lf 1302673) (lf 15033909306) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 1531272257522401300) (lf 3326247)) (node (node (lf 7822230220957683957892) (lf 136353669906516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437512784544503480342) (lf 1794261) (lf 3490135)) (node (lf 6375612447) (lf 11732417495893935505438) (lf 66528037642341) (lf 14227767303))) (node (node (node (lf 882786900221427845) (lf 13892943916) (lf 882786900221427845) (lf 882786900221427845)) (lf 127005338443943) (lf 99135754527527676485861384) (lf 3162371)) (node (node (lf 11879456905) (lf 12885819456) (lf 11879456905) (lf 11879456905)) (lf 62126769446959) (lf 103367511432038389123694614) (lf 3424565)) (node (node (lf 118209782145171) (lf 17047519332) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184567) (lf 8265145767599913156766) (lf 3457383)) (node (lf 35736342749213) (lf 140200551833775) (lf 16040943787) (lf 85772107743256))) (node (node (node (lf 79791760533807327459983364) (lf 13893009460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96768366002312) (lf 5167947789) (lf 3211529)) (node (node (lf 29138736029715) (lf 917571) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 66526426865689) (lf 3350935)) (node (lf 10330573015638421438472) (lf 9150418326558640242840) (lf 15772475619) (lf 3449251)) (node (lf 123705863938201) (lf 106115624272048) (lf 70926084153393) (lf 10201464856))) (node (node (node (lf 24740957921293) (lf 116560447045686) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064422562) (lf 5704933395) (lf 3424537)) (node (node (lf 86321931657363) (lf 14228774996) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136125460) (lf 136903762026649) (lf 3539273)) (node (lf 87421711769747) (lf 33539064504349) (lf 131407143297191) (lf 11543085063)) (node (lf 11476983971) (lf 55530236715013) (lf 811059) (lf 15033663516)))) (node (node (node (node (lf 873787397950718084) (lf 126455112319016) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 8486430125394151096454) (lf 16711876792)) (node (node (lf 1433759) (lf 136351925076026) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 14295916741) (lf 3457321)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552431766) (lf 1843357) (lf 3277151)) (node (lf 10805829787) (lf 106115691405471) (lf 66527500738601) (lf 1835015))) (node (node (node (lf 581639) (lf 125355869110316) (lf 581639) (lf 581639)) (lf 6715398561535624495238) (lf 936859236700815496) (lf 3252619)) (node (node (lf 14027202705) (lf 647235) (lf 14027202705) (lf 14027202705)) (lf 35737416605713) (lf 972895731106496662) (lf 3359031)) (node (node (lf 7896026205551422750854) (lf 16643981424) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288703145) (lf 123710025113761) (lf 3285391)) (node (lf 35736342732817) (lf 1581121) (lf 1876141) (lf 100065759117336))) (node (node (node (lf 110510650499205) (lf 125356405981236) (lf 110510650499205) (lf 110510650499205)) (lf 1400875) (lf 909391) (lf 3244301)) (node (node (lf 46732801122323) (lf 2080835) (lf 46732801122323) (lf 46732801122323)) (lf 864788446778294416) (lf 136903762043093) (lf 3473729)) (node (lf 6789122479188201341064) (lf 94902964506261946789871642) (lf 1876069) (lf 3187075)) (node (lf 106113677861009) (lf 106115221553312) (lf 13577312605488242360368) (lf 94568469331996))) (node (node (node (lf 9887797121270329483268) (lf 126456051843126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11068316686594672459788) (lf 14295916691) (lf 3391773)) (node (node (lf 117110136283283) (lf 15435874383) (lf 117110136283283) (lf 117110136283283)) (lf 12349513876) (lf 136903761928345) (lf 3342667)) (node (lf 102815008776339) (lf 35738221912093) (lf 130857387475110) (lf 12214255623)) (node (lf 24741763391523) (lf 97926681115943859833552900) (lf 1851602) (lf 136349911810076)))) (node (node (node (node (lf 4630585349) (lf 98967589650476) (lf 4630585349) (lf 4630585349)) (lf 56628540137507) (lf 48933166964805) (lf 140203773386943)) (node (node (lf 2214731785) (lf 109964048269376) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 14295802005) (lf 3309867)) (node (node (lf 84022336846697872777953286) (lf 15302656100) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855785096552431766) (lf 12913148743045081579550) (lf 3375461)) (node (lf 10671579287) (lf 140200686117047) (lf 62129453998121) (lf 15435874311))) (node (node (node (lf 1630343) (lf 17047060524) (lf 1630343) (lf 1630343)) (lf 22542605918217) (lf 647245) (lf 3350935)) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 48934106603593) (lf 3506487)) (node (lf 48930482233367) (lf 136901614280873) (lf 1859683) (lf 3457393)) (node (lf 88521357631641) (lf 11806492703664705601584) (lf 62129856897071) (lf 13087473688))) (node (node (node (lf 92919001391241) (lf 17047126068) (lf 92919001391241) (lf 92919001391241)) (lf 10994736874783114616866) (lf 1958095) (lf 3260687)) (node (node (lf 29138736029701) (lf 117661166649416) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 123709622509721) (lf 3342661)) (node (lf 7969822190145161576584) (lf 12752216234) (lf 1603338648727093284) (lf 3277185)) (node (lf 8265006124671624773784) (lf 811075) (lf 1007735) (lf 105563585773596))) (node (node (node (lf 94568470151309) (lf 105565599039546) (lf 94568470151309) (lf 94568470151309)) (lf 1433647) (lf 8043744303020015894674) (lf 3211553)) (node (node (lf 99516071190661) (lf 16644694136) (lf 99516071190661) (lf 99516071190661)) (lf 1482900) (lf 1827035) (lf 3375445)) (node (lf 18143888187405) (lf 1564735) (lf 57731273498697) (lf 12885426183)) (node (lf 55528894275619) (lf 125908377182341) (lf 7986798679) (lf 100066832859176))))) (node (node (node (node (node (lf 1335429) (lf 109962437656616) (lf 1335429) (lf 1335429)) (lf 55528894308389) (lf 1630279) (lf 13872528070710259417176)) (node (node (lf 647215) (lf 13893058618) (lf 647215) (lf 647215)) (lf 3154468903) (lf 1531272257522515988) (lf 3211559)) (node (node (lf 117110136283269) (lf 125358553464916) (lf 117110136283269) (lf 117110136283269)) (lf 11437512784544503578662) (lf 15101288661) (lf 3359063)) (node (lf 720662262378037388) (lf 35738356211743) (lf 66527500755017) (lf 647175))) (node (node (node (lf 10000375941) (lf 13087637548) (lf 10000375941) (lf 10000375941)) (lf 100616656707747) (lf 99135164195684672269221896) (lf 140203706269886)) (node (node (lf 5436219409) (lf 15033958464) (lf 5436219409) (lf 5436219409)) (lf 35737416622125) (lf 103367511432038939215151126) (lf 3309873)) (node (node (lf 118208171548823) (lf 126459138850916) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297269) (lf 140202833862815) (lf 3539301)) (node (lf 14966841503) (lf 140200551866551) (lf 1925347) (lf 16644104312))) (node (node (node (lf 40133852274697) (lf 13087703092) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824393) (lf 1925339) (lf 3547567)) (node (node (lf 14161240211) (lf 15302418532) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 66526426882073) (lf 3309885)) (node (lf 10330573015638421454868) (lf 136901614182553) (lf 15504023779) (lf 3375481)) (node (lf 123708011454623) (lf 106115691389105) (lf 1076488969238724782) (lf 15033630744))) (node (node (node (lf 7379454313395251101828) (lf 109963377180726) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167038635) (lf 1728595) (lf 3277079)) (node (node (lf 46732801187861) (lf 136352864600136) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 123709622493337) (lf 3408201)) (node (lf 50029725442067) (lf 35738222026797) (lf 108203214755541699262988326) (lf 10470088732)) (node (lf 6644080675) (lf 1613893) (lf 1007699) (lf 13892812828)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 55528357404677) (lf 98531217821735768159698950) (lf 1693423836756508760)) (node (node (lf 1433745) (lf 125356808634426) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 14564368595) (lf 3375401)) (node (node (lf 1237015) (lf 17047388244) (lf 1237015) (lf 1237015)) (lf 105015777091751) (lf 1794205) (lf 3539287)) (node (lf 4228112407) (lf 11732412989545260630046) (lf 62129454227529) (lf 14228185172))) (node (node (node (lf 73735) (lf 116559775957036) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 114912455614601) (lf 3187075)) (node (node (lf 14026940553) (lf 136352327729216) (lf 14026940553) (lf 14026940553)) (lf 35737416605737) (lf 122610110881991) (lf 3473717)) (node (node (lf 118209782210711) (lf 15435956326) (lf 118209782210711) (lf 118209782210711)) (lf 101717107875993) (lf 15101321433) (lf 3539303)) (node (lf 35736342749209) (lf 140200551833759) (lf 1925349) (lf 92369177608216))) (node (node (node (lf 79791760605864921497911300) (lf 116560312827956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101166412513416) (lf 663631) (lf 3227913)) (node (node (lf 46730922074131) (lf 1597552) (lf 46730922074131) (lf 46730922074131)) (lf 106114751733905) (lf 66526426767385) (lf 3375425)) (node (lf 119307280507029) (lf 9150449853405433495704) (lf 15504007331) (lf 3473785)) (node (lf 106113677893777) (lf 106115624272032) (lf 70926083956785) (lf 136349643374616))) (node (node (node (lf 24740957888517) (lf 117659958689846) (lf 24740957888517) (lf 24740957888517)) (lf 1417261) (lf 5839151123) (lf 3490073)) (node (node (lf 99516071190675) (lf 14362001487) (lf 99516071190675) (lf 99516071190675)) (lf 1387137825643986964) (lf 136904298930377) (lf 3162443)) (node (lf 102815008792731) (lf 33539064438813) (lf 130857387704518) (lf 11543830572)) (node (lf 15235080355) (lf 55531042086981) (lf 679987) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 11275206696) (lf 1089541) (lf 1089541)) (lf 30239321546787) (lf 8486466157489704943750) (lf 16711876792)) (node (node (lf 927837191354318982) (lf 17047175226) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 14295916693) (lf 3522857)) (node (node (lf 47832447000599) (lf 14362214486) (lf 47832447000599) (lf 47832447000599)) (lf 104465954168998) (lf 1745053) (lf 3318163)) (node (lf 10805829783) (lf 140200686117051) (lf 57731139051561) (lf 1835143))) (node (node (node (lf 1122439) (lf 126455380754476) (lf 1122439) (lf 1122439)) (lf 8486285992611741450374) (lf 972888033719779464) (lf 3260675)) (node (node (lf 7674638256168252833928) (lf 1597519) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 999917878962077846) (lf 3408183)) (node (node (lf 1253401) (lf 2080880) (lf 1253401) (lf 1253401)) (lf 106115288703129) (lf 15101272225) (lf 3342703)) (node (lf 35736342700049) (lf 35738221944865) (lf 15705342124) (lf 102264782405656))) (node (node (node (lf 92919001325701) (lf 126455917625396) (lf 92919001325701) (lf 92919001325701)) (lf 32438747504683) (lf 1712335) (lf 3162383)) (node (node (lf 15944596496389) (lf 2080963) (lf 15944596496389) (lf 15944596496389)) (lf 3691421747) (lf 119311441764505) (lf 3522881)) (node (lf 7969714099905612644488) (lf 94905178124558541550665770) (lf 1603338648727339076) (lf 3219847)) (node (lf 123705863905425) (lf 565315) (lf 13577380161132323012656) (lf 98966515908636))) (node (node (node (lf 86321394720901) (lf 12214730806) (lf 86321394720901) (lf 86321394720901)) (lf 11879686315) (lf 14698602707) (lf 3490077)) (node (node (lf 86321931657349) (lf 917583) (lf 86321931657349) (lf 86321931657349)) (lf 1507509) (lf 8265118743802991411352) (lf 3178833)) (node (lf 981871590655615122) (lf 33538661785629) (lf 1071983720075411622) (lf 12214919222)) (node (lf 29139809902627) (lf 125908377215173) (lf 8121147495) (lf 17046929436)))) (node (node (node (node (lf 2483200005) (lf 100067101294636) (lf 2483200005) (lf 2483200005)) (lf 56628540203047) (lf 40136939708425) (lf 17114710238)) (node (node (lf 3288473609) (lf 12885549120) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 972894631594852500) (lf 3391789)) (node (node (lf 84023517438318590189256710) (lf 15436873830) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104465886920854) (lf 1576312102422429726) (lf 3391845)) (node (lf 12819095707) (lf 140200686117039) (lf 66527500509225) (lf 15436144742))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 745551) (lf 3416479)) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (lf 62126769446929) (lf 66526426882133) (lf 3522871)) (node (lf 48929945346057) (lf 136901614280857) (lf 6913040483) (lf 3482023)) (node (lf 106113677910173) (lf 11806492703664705601568) (lf 13503516619794991923246) (lf 109961363914776))) (node (node (node (lf 110511187435657) (lf 102266795671606) (lf 110511187435657) (lf 110511187435657)) (lf 10994736881380318609451) (lf 1712209) (lf 3293455)) (node (node (lf 46730922074117) (lf 15034024008) (lf 46730922074117) (lf 46730922074117)) (lf 3959873587) (lf 136903762043081) (lf 3211591)) (node (lf 7969822190145161560200) (lf 12752216218) (lf 15369781444) (lf 3342721)) (node (lf 8265006124671490523280) (lf 1614019) (lf 974947) (lf 10469531676))) (node (node (node (lf 94568470126724) (lf 12482797626) (lf 94568470126724) (lf 94568470126724)) (lf 3288719403) (lf 1744981) (lf 3244321)) (node (node (lf 117108257235077) (lf 2080847) (lf 117108257235077) (lf 117108257235077)) (lf 1499191) (lf 1794259) (lf 3391829)) (node (lf 33537319477269) (lf 35738356244535) (lf 57731273498665) (lf 12886007872)) (node (lf 29140078370853) (lf 1026937276696404162) (lf 7986798647) (lf 102265856147496))))))
set_option maxRecDepth 65536 in
private def p2353632 : Prog := (q (q (q (q (q (q (q (q (q (q (q (w 0x21da49dc2b70779 0x24ba49ec8730b1a 0x24a249fc58d0af6 0x250649f89270b02) (w 0x250e48884c311bd 0x251625385ef0611 0x251e10f85bd0ac9 0x25a4a4c33b05ed)) (q (w 0x1aaa0e0c1d10382 0x252e3a481d18eb2 0x192408d86b50611 0x25363ac87488c93) (w 0x1bca320c6410d59 0x422186330e8a 0x253e06582fc8d5b 0x1bfa4a8c5090891))) (q (q (w 0x255636889538eb2 0x11224abc10f0611 0x191c36b49598a1a 0x257616b82ec92b7) (w 0x1c8a4afc4770971 0x258e35789618e7e 0x18d431949658ab2 0x1d5c32c46338002)) (q (w 0x18d600080890c62 0x1d2c4b3c74d0da5 0x1ad24b5c3bf12d3 0x25be367896d8eb6) (w 0x1c74394c75b0e51 0x25ce19e861292e3 0x184a23dc47b0be9 0x25b43a34975864e)))) (q (q (q (w 0x25e6276861492ef 0x1914381497b8666 0x25f610382ea8e07 0x12224aac955090d) (w 0x191c3a9497f87ce 0x260e359860d1303 0x26160e381db012d 0xbaa4c3c20d05d5)) (q (w 0x18f4330498983fe 0x1986371863d8112 0x17fc2b285ed0615 0x263608282fc9317) (w 0x13c32b87550c95 0x1d0c2f8464b8112 0x1d0e0eb80968be3 0x1ac24c7c4bf11b9))) (q (q (w 0x1d6433549918e06 0x524355c6ab1327 0x265e23884b0932b 0x11224ccc6470d65) (w 0x86c2b2450b8a16 0x267622f85d49337 0xf1235cc74d0d71 0x1ca43a3499f8366)) (q (w 0x268e2a385709343 0x1afa4d2c74d0e95 0x11c425a46bf8c8e 0x25662d98958934f) (w 0xc5c18d81a30265 0x19643ab86f09353 0x19a24d5c0890886 0x1ad60a386b50eb6))))) (q (q (q (q (w 0x17d24d6c1a102ed 0x25b434749af8aa2 0x26ce19386149363 0x26d619b833b1001) (w 0x26de440877b0029 0x322390c74d0e41 0x23b404b49b988ea 0x160430449bb8f1e)) (q (w 0xd1c1a088ae937b 0x270625f860a937f 0x22ec00a49c38c52 0xcec1a088429177) (w 0x271e4a98748938b 0x1d5c34c49c98912 0x272e1b983ba8d33 0x273627580f102b5))) (q (q (w 0xba44e7c1d10da1 0x1832174c3731396 0x3bc17c49cb8e92 0x1a7e3ac869e93a3) (w 0x18224e9c4110ae5 0xf0a36bc6d71302 0x18a4304898192d2 0x11a424449d58b1a)) (q (w 0x55a4ecc4bf13af 0x1d6438f49db83b2 0x277e163809693bb 0x1a8a4a6c94d0e3d) (w 0x191c33c46a38e7e 0x278627a86168cf3 0xc524f1c6430d5d 0x66404b49e58732)))) (q (q (q (w 0x27924f4c29313cf 0x1cfc38049eb8456 0xe5404b49ed8e46 0x27be4b1855a872b) (w 0x541ef83e1086d 0x27ce1ce862093e3 0x27d629f857b0ab5 0xbba4fbc2d705dd)) (q (w 0x89c18d49f99332 0x27f61fb855e93f7 0x159a36bc6d70789 0x25a41e249ff92e2) (w 0x280e20884b49403 0x1824502c6430e9d 0x13cc30b47238e46 0x2826117824e940f))) (q (q (w 0xbca505c3af0631 0x1d6433a4a0d939e 0x283e4a589f68ceb 0x252c3044a118c12) (w 0x28462fd8a109427 0x122250ac525096d 0x8ac04b4a179322 0x286e1c883189433)) (q (w 0x28761cf83a1012d 0xd944104a1f879e 0x18a44904a2186e2 0x289639189f49447) (w 0xf024acc9590fa9 0xe8c18a43c186fa 0xe9c18c4a278456 0xe4e1c983949453)))))) (q (q (q (q (q (w 0xd821cac3a50631 0x14943114a2b84ca 0xea41d58096945b 0x217c1b5881e945f) (w 0x28ce500860a9463 0xd72322c6450ced 0x1bc422146778746 0x28d620884b88de3)) (q (w 0xd7a33bc2630ced 0x19dc04b816f074a 0x28de23384b2874b 0x94251cc1d907a9) (w 0x229a51dc29d052a 0x24aa51ec1cb039a 0x183a51fc85b040e 0x258c1754a418b3e))) (q (q (w 0x1222522c55b1487 0x132c523c2ed0bde 0x11a42534a4981c2 0x77404681de9497) (w 0x77e3ab863083bb 0xbaa526c53f0ab1 0x280a527c2d906ca 0x1bbc2214a518252)) (q (w 0xa5404b462f8c5e 0x10444cb46ef8162 0x133c26687e30fd2 0x13243f14a538976) (w 0x11c42088a558fd2 0x1eb409484b3096e 0x188a529c4bb14a6 0x18a43ee8a57873a)))) (q (q (q (w 0x1f642928a530c1e 0x17e42fd87f10fd6 0x2952529c7f70bee 0x76c29d84630a22) (w 0x188c14f83a1012e 0x1fcc31487dd0c3e 0x12ec3f387670a4a 0xe7c3104a558fda)) (q (w 0x296e28887e894b3 0x29543f587ed097e 0x1fb252ac60d0c12 0x29543fb4a5b94b6) (w 0x295452987f294ab 0xfe421b4a538fda 0x3fc24f4a5580b2 0x297e0d483be94bb))) (q (q (w 0x27f2530c125012d 0x11dc2584a638a8e 0x1f844a84a658a42 0x29a63f68a678fce) (w 0x16343f785af12a1 0x1fb43f387e10fe6 0xff42af495194a6 0x29ae23885f494a7)) (q (w 0x151c2af4a6d8a8e 0x18b43aa866294df 0x25a075c00101d6 0x66e0cd86638162) (w 0x1b2e32e87350d95 0xf4a1c7c089071e 0x29c60ea82cf0682 0x1122539c50102ed))))) (q (q (q (q (w 0xe441af4a758b52 0x1c1e3ad870694ef 0xbaa53cc0e105e5 0x162c1204a7b9296) (w 0x86c11f4a7d8436 0x252c1764a7f8afe 0x17fc10d83069503 0x274e2a389d29507)) (q (w 0xc6a542c4cf0c1d 0x7143a14a878252 0x157c01284008e87 0x2622544ca53049e) (w 0x2a361b58a8b85b2 0x19b2547c4e30c21 0xfec2af4a9192ce 0x19be38d866e9527))) (q (q (w 0x183c0a38a958ea2 0x8641c48306952f 0x2a6e1b383bc9533 0x183a54ec2010489) (w 0x89c18b4a9f9502 0x24cc528887a9543 0x922551c5f70bf6 0x2a04305415182a2)) (q (w 0x2a9631489369503 0x161c3064aa79162 0x2aae2fb84c91553 0x1222556c37f1161) (w 0xcbc18c4aaf81c2 0x17dc4994ab18252 0x183c4a58a4e9567 0x2ade1998a06956b)))) (q (q (q (w 0x2ae6265804b0299 0x185255dc4ef0c21 0xdf418b4abd89c6 0x2b060948318957f) (w 0x2492561c4f30c21 0xfac4eb4ac589e6 0x2b2627987d0958f 0x2b2e2ad85eb0911)) (q (w 0x1572566c4f50c21 0x2492567c3eb0b1e 0x2b46474861109de 0x155a569c1290969) (w 0x27743484ad58a7e 0x264e4c986fe95af 0x1c7e37f871f1595 0x21ea379c6f30885))) (q (q (w 0x27b42444ad98bf6 0x18342ef85e10ab6 0x18fe38f863f0e92 0x184238fc9670d25) (w 0xcd417b49678976 0x1a4e3a6869295b7 0x11a430689c7090d 0xce43094add8bf2)) (q (w 0x2806500860e95bf 0x1832570c22f062d 0x25cc49c4ae392ee 0x2b9e3148a0095cb) (w 0x22437b87550cad 0x190e32186948def 0x1842502ca050d29 0x41417c4ae989be))))))) (q (q (q (q (q (q (w 0x2bae53d860c820b 0x25e24b1c96305e1 0x13b43084aed868e 0x196632c808895df) (w 0x19c2573c2b715cd 0x252c30746478c8e 0x1d34336467185de 0xb3416280968cdb)) (q (w 0x2bce204856695e3 0x2bd608b86010611 0x1a5257bc4db0c29 0x278e53c869593c6) (w 0x2b5257cc5ef090d 0x81c4fb4ad587d6 0x44c088863495f7 0x2bfe2f3848695fb))) (q (q (w 0xb7c1dd896f15e9 0x18c21b4b0186fe 0x2c164f685569607 0x11a425e83eb0912) (w 0x2c26070814c960f 0x182a585c37d063d 0xa6c4f3496b92d6 0xc2a4f3c31b0632)) (q (w 0xd941764b0d85ae 0xce430b4b0f85b2 0x53435582ec8c2f 0x29fc56b85589623) (w 0xc62589c53f0afe 0x16441224b15864e 0x1bd42214b17840e 0x1fdc1b988b08887)))) (q (q (q (w 0x39c57c8a808deb 0x182c3a487590dfe 0xbb44c884869633 0x2c76394868e9637) (w 0x21ea58fc2c90799 0x27aa590c91b0c02 0x13fc53a49eb8652 0x1c1c3724a7587c6)) (q (w 0x17d2591c425094a 0x271c2424b258a9e 0x193e3a2864e938f 0x1cea593c1110291) (w 0x181a3a5c74b0e9a 0x1b6a3a6c5f90b1a 0x18412846db8e8a 0x2cae13281f29653))) (q (q (w 0x25a596c5ad04d1 0x178458d4b2f8ef6 0x16c1274b318bc6 0x2cd62cd86089667) (w 0x2cde11685c50ae1 0x2da59cc4690951 0x1c1c3a34b3b80ba 0x2cfe50e8622967b)) (q (w 0x14ea5a0c12902b9 0xebc04b4b4388c6 0xb3c4ef4b45875a 0x2d1e16b898893bf) (w 0x2d2610681ff1025 0x2cfa5a5c4bf1225 0x2cfe292853b08c6 0x2d361cd8399012d))))) (q (q (q (q (w 0x2d3e27f84fd0961 0xc6418b81251431 0x2d4606581589433 0x156a5a9c469090d) (w 0x8fa5aac5eb0902 0x182a5abc2ef0d2a 0x2d6623484bf138e 0x17ec2ca820715d5)) (q (w 0xd041ea4b5b85ae 0x2cfe26c8b3e96bb 0x142e440850b0fb5 0x1012440c39707a1) (w 0x1e40c3440587be 0x17e42fd886e96bf 0x2d8e280835e96c3 0x2a0a5b2c4bf1221))) (q (q (w 0x81c41a4b6785ae 0x2dae26687c696d3 0x22232ec7350cb9 0x12da365c38d0d96) (w 0x2cfc4454b6d8822 0x17043104b3f8ef6 0x195c3aa867a96df 0x2dc626488de8cf7)) (q (w 0x183233dc67b0111 0x16943104b738b26 0x17dc2c0860696eb 0x2de6103892896ef) (w 0x1f225bdc59b153d 0xd725bec7af040e 0x169430f4b7f84ce 0x2e0e031815e9703)))) (q (q (q (w 0xc52597c887165d 0x12da5c2c0390076 0x4840864b878252 0xe401d831e821b) (w 0x1bfc57c82ec9713 0x1d2436c87590d66 0x13f431146b38ea6 0x1d6609783188dff)) (q (w 0x2be625f84cd0f89 0x2cec0af802700fd 0xf9c242402780ba 0x2cee132835c80ff) (w 0x18322f8c75b0be1 0x17b41774b8b8b3e 0x1d543424b8d8ab2 0x84e00082130c5a))) (q (q (w 0x7ca316c5ed0ab1 0x2c44f446858a96 0x1b063ad86c093d3 0x2e3e3a789610ab9) (w 0x2e462ca859b1251 0x9225c9c21b0481 0x18c40004b9580a6 0x2e5e2cd89208c63)) (q (w 0x77e00081df0cc9 0x199c32ec65d0111 0x2c0e2088b029733 0x2e6e2348117094d) (w 0x21da5cec39d07a5 0x15925cfc8670b32 0xa645964ba18a7e 0x1a601b8068965b)))))) (q (q (q (q (q (w 0x104a20ac3e10829 0xf8420b441387c2 0x14b622d852c882f 0x17222a9c3e50aa5) (w 0xf7c20145c988ba 0xffe1ef83fe8807 0x241223ec3e308f9 0xec11c4b6596ca)) (q (w 0x8d601d82348473 0x8da2e3c45d0b8d 0xe409842378076 0x4d601c81348263) (w 0x1192099c0390265 0xdc032445788ae 0x19e01b806680cb 0x66a200c3df0801))) (q (q (w 0x1174377419b88b6 0x1bbe1d3862688cb 0x118208fc031023d 0xd42054461889e) (w 0x103601a840c8817 0x132207c035081d 0xbc027404d805e 0xfce1eb83f2809f)) (q (w 0x147a1fac3d707e9 0x114c28e451f88a6 0x16fe22a85be8a3b 0x472111c0330445) (w 0xcc110411d8062 0x89601982248443 0x29525d1c57b1499 0x221c2854a5589d6)))) (q (q (q (w 0x251e2ff89468a17 0x270a5d2c34513c1 0x133458449c38bf2 0x2e6e2608b9a9613) (w 0x2b72325c02f0c95 0x1f844ac4add897e 0x2a260048a8892b3 0x286257ec03115f9)) (q (w 0x18ec0004a19865e 0x18de31b80008c77 0x222000c6390001 0x195c04446398cb6) (w 0x22632f80888caf 0x13ea0f5c68303d5 0x1cc42d144fb8e22 0x7ae3ad81ea8b47))) (q (q (w 0x1cb232dc73f0dd1 0x1cfc39e465f8e7e 0x168e39f85a28d07 0x1c32374c71b0dd5) (w 0x1b6435246eb8e36 0x1a5e36c86968d4b 0x18c232bc7550cad 0x1d5c37846318eae)) (q (w 0x1b863a286e08db3 0x18da344c7450d11 0x1c5c32846378e6a 0x638b80008ca3) (w 0x1a32044c7170111 0x1b3431d468d8d9a 0xf961f280148c77 0x521efc3df0029))))) (q (q (q (q (w 0xf8400a43e387c6 0x1116222801487c3 0x52366c8b70029 0x209c00a46f19166) (w 0x1c4640280148e1b 0x5238bc8d70029 0x1f8400a471b918e 0x1cc646580148e5b)) (q (w 0x5239ac8bf0029 0x226c00a473d908e 0x1d1643280148e7f 0x523aac8d30029) (w 0x230c00a47578f7a 0x5646780148eb7 0x1122008c0110891 0x4c22440098012))) (q (q (w 0x11263c084488027 0x1032205c3d90815 0xf64207440d87b2 0x102e228840a881f) (w 0x103a206c4510819 0x116420a440f88a2 0x104e22c8412882b 0xf8220bc459082d)) (q (w 0x1e2436643e1807a 0x11263c5844888b3 0x1c32366c7850de1 0x1dac38846f18ede) (w 0x1c463d587168e1b 0x1cb238bc79b0e35 0x1e7c398471b8ece 0x1cc63c987348e5b)))) (q (q (q (w 0x1cf239ac78f1175 0x1dfc39f473d8ee6 0x1d163bb87448e7f 0x1d5a3aac7a70ea9) (w 0x1e5c3ad47578ec6 0x563d180148eb7 0x2a8a3b3c6011735 0x1f9c4ac476f89c2)) (q (w 0x1e164438b3e8f03 0x243c4c0110e69 0x1e2e476826504ce 0xc223c7c2d7060d) (w 0x81c3f747bd85ae 0x14041b047e18fa6 0x25c0b7835a900b 0xd6e16282cd0726))) (q (q (w 0xd72413c053016d 0x8c43884847874e 0xb7431948659566 0xe9c1b1489b85b6) (w 0x15262a485f486c7 0x22ce3e384cf11bd 0x22de3e884cf11d1 0xbb445dc1d10d6d)) (q (w 0x1f1a45fc2d70f7a 0x1cc2461c911098e 0x42463c757098e 0x49418c48cb96fe) (w 0xe4419583cb15e2 0x233e16582488797 0x4941d1809700ba 0x234e113831b062e)))))))) (q (q (q (q (q (q (q (w 0x230447887950c69 0x24742ca881091af 0x2a8e2e0856e92b3 0x241259fc2030489) (w 0x228a5cdc90309b6 0xdd44104ba795be 0x10042af4ba986d2 0x20ea5d5c5470803)) (q (w 0xd9c3ed4bad8c22 0x29325d4cba90faa 0x19842074a4d8406 0x7d4120466188a2) (w 0xa941214baf842e 0x22c25d8cafd0432 0x85c57e4bb38672 0x4c0088754976b))) (q (q (w 0xdf428d8622976f 0x1c1c5dccaf50ece 0x8645da4bbb92da 0x1e260098788976b) (w 0x2ef600980110e35 0x2efe0098011136d 0x185254dc2af1535 0x17cc2584bc18692)) (q (w 0x4400986f09787 0x2f1e08182fc978b 0x976000869d04b9 0x11dc23c801307c5) (w 0x1a7625b84b3007a 0xbb25e4c0f305f1 0x2439f4bcb81c2 0x1cf25e6c0130022)))) (q (q (q (w 0x2f3e00980110012 0x2f125e8c46d090d 0x1b413a4bc58012 0x1041204bd38562) (w 0x12c2ce824497ab 0x22ee45d82ee97af 0x2efa5dbc009176d 0x14fc2b34bbf8012)) (q (w 0x17fc10d857f17b3 0x18e4370840c97b7 0x2f7e26d87c697bb 0x16e42e94be18c22) (w 0x2f961f5855a97c7 0x17225f3c32d0c25 0x274c2b7829d0b4a 0x17225f4c4110a8e))) (q (q (w 0x2fae2b78573053a 0x2fb600780070215 0x19a25f7c0c50be9 0x443a24bf18e0e) (w 0x1d1643580130012 0x1842435c1b30fd9 0x2f40994bf389b6 0xc5c18d81a317eb)) (q (w 0x2fe62d285c697ef 0x2f3a5fdc2030ab1 0x2774373484d909a 0x14fc2bf8558979f) (w 0x2ffe32f86ae97fb 0x3006018802f0291 0x2ef25b4c1ff16d1 0x13bc4904bbd8012))))) (q (q (q (q (w 0x2f32601c61111ca 0x2f9c40f48a19142 0xe6c5784bcd9046 0xcb4602c3d5079e) (w 0x96c3178652980f 0x18be13a827100e6 0x1c0c17785ef155d 0x156c39387251332)) (q (w 0x1a440e88a8c9813 0x303627789049817 0xdf4607c5b90c41 0x1e22609c5d31823) (w 0x273c17547898012 0x305e29e8558982b 0x156260cc10f028d 0x13bc4084c1b8a82))) (q (q (w 0x4c008870c983b 0x1b62386c80b0012 0x202e60d855d07de 0x121a60fc0e1161d) (w 0x6440a34c2188d6 0xe041de4c23835e 0xe0c1df42a98552 0xf5c2444c25835e)) (q (w 0x2d4c28e4c2787b6 0x1476610865d0e2a 0x174a363c0010d8d 0x30a61558715851e) (w 0x30ae1f183e50be9 0x166c15d89810c1d 0x30be2da8928985b 0x1762618c44b0919)))) (q (q (q (w 0x52a619c44f08aa 0x159a61ac031005e 0x16ec3794c378a8a 0x16ee31886330cb2) (w 0x30e611f801b0485 0x156261dc32105ed 0x81c5c64c3d83f2 0x31062da888f187f)) (q (w 0x310e15982bb1045 0x292a622c5fb107d 0x4400a4a4b8bf2 0x23e647c80130012) (w 0x311e02281b10299 0x11823c4c8ed0f11 0x174c2ed828d0dee 0x23b61ce83168def))) (q (q (w 0xc22624c7330b7d 0x78c121438b8716 0x6dc31c4c4b848a 0xc1c5da8308989b) (w 0x7d410b823e989f 0x2a760208a9c98a3 0x17d2629cc510c66 0x25a41de4c5588ee)) (q (w 0x2abc1f3855e98af 0x316e1ce8a2c98b3 0x23cc46287991355 0x317e065897e98bb) (w 0x20ac3b688251355 0x300461389aa98c3 0x30f62a18c3c984f 0x318e22784550ba1)))))) (q (q (q (q (q (w 0x236a632c39d0631 0x6dc1e24c67899e 0xb7c54142b98572 0x31ae0fb863098d3) (w 0x254c1f882091595 0x1f7c4d54acb93ba 0x150c3194c6d8eca 0x17ac2b346f38de6)) (q (w 0xb7c089838a98df 0x2a6616f8a988717 0x31c61468285047d 0xf3c1ea82cd1439) (w 0x31d62a08bfa98e7 0x244263bc46d0911 0x60263cc8df0822 0x2d4a63dc1630356))) (q (q (w 0xaec4cf4c7d8982 0x31fe19382fa933f 0x275a640c0f305f9 0x11e450149d78982) (w 0x1c2004c83825a 0x15cc2b785c5046a 0x1bac35e4c858a8e 0x36c0d98ab88d7b)) (q (w 0x155c2f58484990f 0x15bc14e82349913 0x16e42b14c8b8ae6 0x31ce19c8c72991b) (w 0x265a647c5c30c41 0x324e2738c918a4a 0x18c264ac10105f9 0x2c4a64bc2e105c6)))) (q (q (q (w 0x269a64cc2030566 0xc9418d4c9b8252 0xc641198a60993b 0x29861958b4d062e) (w 0x327e06c836d05d9 0x35e02080d70299 0x15a4650c65f0d75 0xbb2651c21b1506)) (q (w 0x81c6044ca59426 0x2afe10a8abe9813 0xbba653c2d716ad 0x17b42f58ca9942e) (w 0x2922604c2071812 0x292636881d112a6 0x4c2583c53f160d 0xcb430a4cab8346))) (q (q (w 0x2bd435e8766995b 0x32be0b8835e8d7b 0x32a600d801d1951 0x102a658c21105dd) (w 0x1882659c6310dbe 0xbb214ec29b053a 0x199c08f4cb59322 0xc2c1838637031e)) (q (w 0x32e62a38572996f 0x17d238fc71f0485 0x323430f4cbb8a8e 0x32f615d8bd6991b) (w 0xeea65fc5111119 0xcfc5034cc18da6 0x221c2868bbe9987 0x27f62a589fc998b))))) (q (q (q (q (w 0x331e2538bf1028d 0x222a662c5b31989 0x139430a4cc98812 0x33364c981469997) (w 0x1842604c0e11811 0x1a5c5eb4ccf89ca 0x1a545eb4cd18e4e 0x33564f6848499a7)) (q (w 0x38445f4cd78aae 0x336e14f85c699b3 0x337629186230c3e 0x14242978b81177d) (w 0x337e3088897110e 0x1c22670c2b317ad 0x11a424384a512a6 0x339616783d499c7))) (q (q (w 0xe7c2e34ce7839e 0x33ae274861099d3 0xbb24bec2d712f9 0x18ec36e4ced939e) (w 0x336e2d28cda8dbb 0x33be2f785e1189d 0x158a5fec20717f9 0x15342fa4cf18e52)) (q (w 0x33d62f5856299e7 0xbe267bc10f096d 0x1ca43724cf981f2 0x129267dc4250ac6) (w 0x194c0394cfd88d2 0x2f409840738cae 0x194e25a84b1034a 0x223232bc6b50f79)))) (q (q (q (w 0x28b444b46b599be 0x33fe2a5840099bf 0xf02680c231063d 0xf9c2ab43c18352) (w 0x341608082fa9a07 0x2782569c5f315a5 0x2ec08e49e1867e 0x278e4f18cbc9a0f)) (q (w 0x9b613d85a904d9 0x1ab2684c023049d 0x81c11f4d0b8b42 0x343e15d8d0d8b22) (w 0x3022688c0b30865 0xcc43094c0987d6 0x34560cb83189a27 0xbb268bc62d05d5))) (q (q (w 0x18e4318889b019a 0x146c6464d198cb2 0x346e087831a991b 0x159a591c3eb1645) (w 0x17fc10d8a7d083e 0x347e4a984849a3b 0x155c5e7cbcf0849 0x33c06f86309a43)) (q (w 0x34962048b389a47 0x1962693c5ff022e 0x68c3114d29992e 0x12c425b84790262) (w 0x17b42b34d2b8a4a 0x1afc32f830b1a5b 0x34be2ff870f0e16 0x17ac1858ca10acd))))))) (q (q (q (q (q (q (w 0x102469784a90bde 0x34be2ff8117098a 0x18d2698c23d0291 0x2f2a699c219042e) (w 0x45c16b80e1132a 0xd0c30949958982 0x34de10a824e9a6b 0x2aac69cc9a10ad1)) (q (w 0x4945054d3b8812 0x34fe4a6860c9a7b 0x2a0c10d85ed0ac9 0x17dc2c486089a83) (w 0x1bfc674861e9a87 0x34542324ce989fa 0x35161ce83cf079a 0x176a0e5c1cb16b9))) (q (q (w 0x224a5aec09f0142 0x6fc04b4d478c52 0x35262c68892837f 0x6fa6a5c6b5112a) (w 0x81c2ae41bf839e 0x39c1f589d8839f 0x35361068aea93b3 0x18ca160c20d0581)) (q (w 0x81c1604d4f83fa 0x354606882ec8583 0x7f4108889b0c62 0x355615688929aa7) (w 0x39c6abccbf1111 0x18243a9899905da 0x22541b985ed0bbe 0x1ad444a8d490d6a)))) (q (q (q (w 0x356635a88951a8e 0x356e35a8d471129 0x13246aec5111111 0x357e35a88951402) (w 0x8bc6b0c32f150d 0x17e42fd888b10be 0x12226b1c6b5112a 0x222407383eb0992)) (q (w 0x1ad444a846708e2 0x337e1be8cde9acb 0x359e117832f062d 0x35726b4c2d710be) (w 0xef466f888b13b2 0x1d4c3a4895b12a6 0x6cc3db8d630c12 0x81c3ff8d5b1abe))) (q (q (w 0x1ad444a8593111a 0x358c3db49d986e6 0x1ad444a8609150a 0x2cbc13e863899bf) (w 0x49402e81ad036a 0xdf418d8249077e 0x1de44428d69065e 0xb5c42f822f06e6)) (q (w 0xefc0878b0a9abf 0x1edc0d984cf152e 0x226c42f822f1abe 0x1de443f82ed05ae) (w 0x1d4c4cc895b06e6 0x2a5e35a889519be 0xe1c31c82bf1125 0x1de44428d6710be))))) (q (q (q (q (w 0x1ffc141837d0f6e 0x355432c4b0b9122 0x2c2c1df81ad036a 0x34406c86330c62) (w 0x337c3a9895b152e 0x22446ad89d90546 0xdcc3bc887f110a 0x1ad444a88830b26)) (q (w 0x81c3ff821103fa 0xa14140856493b3 0x18cc44d8d50850b 0x6b40da82850c72) (w 0x1ca44ad8999077e 0xdcc30487470ea6 0x254c5234a978bee 0x13243a987491332))) (q (q (w 0xdcc55580e707d6 0x6d404d8182948f 0x1d40d681828137 0x155c1f4809b0cb2) (w 0xb7444d86310caa 0x7f4106837305da 0x27740e886750422 0x324c6644075850a)) (q (w 0x225c110888d0ace 0xb043148a97070e 0x1de443f88850cb2 0x222410881fd040e) (w 0x1d1c3948285148e 0x22542c985f70c1a 0x127a04dcd590d6a 0x10244458d6509ae)))) (q (q (q (w 0x27c216842b07ce 0x1a9c345809b014e 0x36400086310f6e 0x1ba403a80cb01a2) (w 0x18343a387510e52 0x35643bc887f110a 0x17dc10881fd0b26 0x1ad444a8a471112)) (q (w 0x324c44b400192a6 0x222c44680758f6e 0x1ad444a84c3099e 0x183400087488137) (w 0x22242fb85930136 0x635a8895148e 0x6b40da83850c71 0x18ca04dca33077a))) (q (q (w 0xb5c04d82ed01a2 0x1a2431c409b86e6 0x158c2b3828f0442 0x217c64d888b0812) (w 0x6d43db84e70136 0x28cc1de81ad0366 0x1d4c394895b1332 0x21fc442860d0e8e)) (q (w 0x225444685f70ef2 0x222a04dc3730d6a 0x26c26184cf00ea 0x2224000888d1ab6) (w 0x27642b08415148e 0x1dec10381fd0422 0x225444185931ab2 0x149444b40018d6a)))))) (q (q (q (q (q (w 0xb5c42f81290966 0x46ac896505d6 0x12ec1b98593111a 0x222c23884cf0f6e) (w 0x220c26488890986 0x183a03ac6b5112a 0x26e35a88951a8e 0x29e17980e71ab9)) (q (w 0x1d404d87531332 0x220c2c98373111a 0x600086b5112a 0x8bc12889e902bd) (w 0xb5c6b4885f065e 0x56a03ac8870ef6 0x5720cbc15f032e 0xe3a160c32f024a))) (q (q (w 0x2a5c1de43e9813e 0x18243a9895b06e6 0x3524304442d8bee 0x324232ac1d10e92) (w 0x178c30546758822 0x1b4c0e889a505da 0xcbc50446898da2 0x1ad432a88948d4f)) (q (w 0x3424086465585da 0x217c197822f0636 0x356c32a82d700ea 0x5e4172888d09e2) (w 0x32fc44480e706e6 0x15ca03ac00100c6 0x1044270822f15a6 0x17e42fd888b10be)))) (q (q (q (w 0x435a889500ea 0x13642928bc280eb 0x1044117888d0ae6 0x17ec445885f112e) (w 0x43635a88950bf2 0x191c1178c19063d 0xefc3a9885f06fa 0x2a04344860b05ae)) (q (w 0x6cc266810d1ab6 0x1ad444a80750f6e 0x2224073800106e6 0x285444b4075997e) (w 0x356c508885f0252 0x223444587b70822 0x26c25d84bf099a 0x81c17981d10e92))) (q (q (w 0x225403a87ff0b2a 0x39c00083730d6a 0x1eda000ccbf1112 0x12fc266888b1562) (w 0xdf458c86b5112a 0xb5c3ff842d10be 0xbb410381fd0422 0x18243a9899905e6)) (q (w 0xdcc3bc887f110a 0x17dc2bd80e71ab2 0x32fc44480011122 0x22546a386b5112a) (w 0x1e1444b40018d6a 0x1d2430684bf00eb 0x165407382f303a2 0x443e81d9040e))))) (q (q (q (q (w 0x357435a88950bee 0x2e74056815e8137 0x32c42f832b14c2 0x221c3bd82f312fa) (w 0x2962086c1d9040e 0x12fc6ae442d8b8a 0x17b42ef8aeb0f0a 0x43435789610ab2)) (q (w 0x1ad444a8595112e 0x443e81d9040e 0x26e04d889109e2 0x1ad444a8add00e9) (w 0x39c662888903b2 0xddc4108cc51112 0x1ad444a85950136 0x156203ac00110fa))) (q (q (w 0x1d4446409b929a 0xfac264863e80eb 0x81c2ca80e7021b 0x1956502860c8b8b) (w 0x17146ab4785847e 0x22543ff80751106 0x316c44b40758d6a 0x17e42fd888b10be)) (q (w 0x35722e2c6b5112a 0x1edc44689d9899a 0x27a635a889500ea 0xbcc1bb8c411041) (w 0x1d4c3a4899913ba 0x22342e289e90c1a 0x81c03a87b701b2 0x1ad444a87ff0b2a)))) (q (q (q (w 0x2e3203ac00110fa 0x1d244ee87531332 0x11ac1f78d0a93d3 0x121c2468bbf08da) (w 0x1de443f88850a12 0x20846628889110e 0x27a410681fd0422 0x27a63a4895301b2)) (q (w 0x28261a082c91471 0x20841bb820d014d 0x1d4c4cc80751412 0x27a2053c00110fa) (w 0x225405387b713b2 0x1ad444a8d490d6a 0x352c4ec860c814f 0x171405386b5112a))) (q (q (w 0x28e2053c00110fa 0x1d405387b70682 0x2efa053c00110fa 0x149c28486250b4a) (w 0xb1c04b8897143a 0x221c3bd80a7059e 0x603a800110fa 0x269a03ac2470629)) (q (w 0x2732053c12909ae 0x49418e42478242 0xb1c5a68097063b 0x1bca2e2c341059e) (w 0xddc6a645418a82 0x2232379c5fb05ae 0x26c30640018002 0x155a04dc5e30bda))))))))) (q (q (q (q (q (q (q (q (w 0x269e244877b8bd6 0x2b724eccd310615 0x116c30f49e981ce 0x1124615445b88ba) (w 0x2baa22ec0110012 0x1ff2508c2d70bf6 0x240844a1583fe 0x4c22e41098022)) (q (w 0xf8401c895e9473 0xd62222c4450e62 0xcdc4e84a4786de 0x2986208857494b3) (w 0x2eda0cac1950cc5 0xef2331c8fd0b5e 0x1f9c5de4a978576 0x39c06c87c28fcf))) (q (q (w 0x92c056824e95a7 0x132c2cb8c089617 0x2e760128404971b 0x2ef60ac802302b9) (w 0xc6a604c06702b9 0x148c3114c198462 0x4ce0ce81329883 0x24140cec4c11221)) (q (w 0x15e42b24c918f8e 0x15e42ac4c938a7e 0x16a41344c9b8a7e 0x33161c883cc997f) (w 0x332601b803b04a1 0x337e45182b7105d 0x342645282b71061 0x94a685c4470a31)))) (q (q (q (w 0x1845a64d3180b6 0x3326664831704a2 0xc6a061c0c30265 0xfec21a4133845e) (w 0x31bc254405b80b6 0xb2c0298252886b 0x351e2d585f498df 0x352611583ad062d)) (q (w 0x352e1258b0b05a5 0x353601c803b0635 0x14b26aac403093d 0x355e310861f034e) (w 0x326a257c4af0c3d 0x1c924b1c20d12c6 0x9412446eb8dd6 0x336e66d861e804b))) (q (q (w 0xe9c3104d598c46 0x25c64b885629ab7 0x357618d81a3062d 0x2bce2be853f15e5) (w 0x6fa5ecc57d17b1 0x357e1e683cf058e 0xc6264dc20d1935 0xc5a6b1ca770186)) (q (w 0x93a1d1c22b0746 0x25a032cb0b00ca 0x104a3accb4d0eb2 0x16945f54413807a) (w 0x26a26b2c5470ade 0xe446b149a99a9a 0x17ac4bf855e9ac7 0x339c5a6497f8a7a))))) (q (q (q (q (w 0x8bc6644ce79abe 0xb3c16387589993 0xe4418b47599992 0x357e1f584889993) (w 0x12a26b3c22f1971 0x33d6383872919ea 0x175e05280a30bad 0x240400980110e21)) (q (w 0x1c6638c851e9ad3 0x572697c58b1a5d 0x86c6974d6b826a 0x35b61bf83be9a5f) (w 0x4d26b7c26706c1 0x347c3734d71832e 0x35d607e82fa9ae7 0x1bd26bbc69505d5))) (q (q (w 0xc2a37ac1d9039a 0x22ee16b80e11176 0x34a602280411a51 0x16146bcc2bb047d) (w 0x24040048d689af7 0x225635a88949ad3 0x105a20ac03d0829 0x23f45db4417807a)) (q (w 0x221e4438bbe91fb 0x2a8a416c82d1789 0x30bc41c4aa38a9a 0x2efe2d788f8976f) (w 0x2b625e2c5b311f1 0x2f1441c486590ca 0x198601a8660978b 0x2b52525c4bf1495)))) (q (q (q (w 0xb2c5ca4ad58afa 0x30be16c8c9e972b 0x182264fc4bd1a4d 0x13845284d278bf6) (w 0x2a265998a8894a3 0x234a4f3cd4d13cd 0x1f9463648d3865e 0x2c1e2c18b069667)) (q (w 0x339a636c00719fd 0xca43ac4ce78652 0x33d62fe8cf48eb3 0x328a654c0e91951) (w 0x17fc6a04ca38bfe 0x33be1ed8cee99ff 0x2512699c0331a65 0x111c67449458c02))) (q (q (w 0x34a60178d2899d3 0x3472614c5911851 0x11542dd4d1d8b16 0x1476229851c8b77) (w 0xb5237bcc330ded 0x2d62168c2d1011e 0x3446942d58bf2 0x2d663148c2c91a7)) (q (w 0x159a37bc0330ded 0x17fc10d8afb17fe 0x156a5ffc57f0a7e 0x2774321865f1a3a) (w 0x86c18586b70d76 0x81c29f82d70bfe 0x2cfe2cb8b3e985b 0x188a595c54f1655)))))) (q (q (q (q (q (w 0x2b5c5674c3386fa 0x33063498cc09a3b 0xc6233dc67b0371 0x34fc5fd4d418656) (w 0x7dc3194d3f8a7e 0x16a41ae41f7840a 0x35fe0b9835e9afb 0x281a6c0c26304f5)) (q (w 0x27e43a94d83868a 0xfac26489a693f3 0x361e105889a9b0b 0x1a26c4c9611745) (w 0x1a1c11240238046 0x2a145028bd680d3 0x33c5e84a058b36 0x37e06f8aca950b))) (q (q (w 0xbba565c0e1090d 0x5cc5154bd18136 0x226e071889a9457 0x362e27184f50825) (w 0x3636494859711c9 0x36342c8859d11c1 0x15fc2c8892e9b1b 0x36462d980129b1f)) (q (w 0x24826c9c2d715e9 0x1fea6cac8110576 0x2a5a6cbc8590576 0x2de442c4d9992d2) (w 0x25344fa4b79902e 0x349c16b8a7a93eb 0x2cae1148b2a94f7 0x341a515ca2b1b21)))) (q (q (q (w 0x77e07480d503be 0x26c653f89b116cd 0x341e2f685df060d 0x366e23481170951) (w 0x366a6cec9dd17f9 0x1aac0a34d9b8982 0x241c2ca890c8d57 0x31c46244d9f901a)) (q (w 0x31262e986311836 0xc1618685e30609 0x273c4ae430d92da 0x241c07087c89b43) (w 0x36960c781469b47 0x369e40b8b911269 0x36a627784db0825 0x36ae6ae83a3012d))) (q (q (w 0x290a6d6c2d705d5 0xb5c6d7cc9b041a 0x4441854db186e2 0x7fc1384db385c6) (w 0xd1455e4db5855e 0x36e619182f69b6f 0x28ca6c4cd890d5d 0x2e8a6ddc1b3098e)) (q (w 0xc2a391c57b0e46 0x27fc56a4dbd8176 0x9024ffc53f0812 0x26943054dbf840e) (w 0x370e08784b89b83 0x13241f58b8f0c19 0x371610d8304971f 0x371e026864f0c71))))) (q (q (q (q (w 0xbca6e4c32505f1 0x48418d4dcb83fe 0x116e22d89009b9b 0x7aa0f6c1ed0469) (w 0x193c02642358a86 0x373e07c8dc89203 0x14720bfc17f090d 0x226c179451d9a46)) (q (w 0x348e1038bd09137 0x18d26e8cd330615 0x10242524dd383c6 0x375e2c68d269bab) (w 0x12e26ecc11719b1 0x18ec37141318262 0x377608783149bb7 0x121249dc3711275))) (q (q (w 0x39c5874ddf8976 0x378e1bf83bc9bc3 0x379631482b706ce 0x2aba6f3c365077d) (w 0x145c3fa4de987d6 0x177c2ac4deb86e6 0x145c28687e69bdb 0x244c2da88309bdf)) (q (w 0x178c60a83c49be3 0xdcc676899e982b 0x9124cfc5e301b2 0x242a676c5e31aee) (w 0x2b5c2ad4d77971a 0xbbc34a8cbc9be7 0x16cc47e4df58bc6 0x2fea6fcc5091bef)))) (q (q (q (w 0x29943314dfb8b22 0x24c4473841109b2 0x15626fec92b1232 0x177c6fd4dff8b22) (w 0x24a46bb88e49bf7 0x38064c882ee9aef 0x23744818b8d1225 0xdac1598cec9c07)) (q (w 0xfac5824e0583fe 0x2d41284b059bd2 0x132c56540af815e 0x178c0708e010bc2) (w 0x2c162c78b049c03 0x1962a38a8900c9 0x23f2544c9911bd1 0x104453285730a9a))) (q (q (w 0x20ea703c22f09b2 0x2a245e54df99bf2 0x246154a898996 0x232e22d8b7f1196) (w 0x232c59686211079 0xd9444a835d16c6 0x2e2459d860306e2 0x232e3018365112a)) (q (w 0x225446583a71249 0x20b2465c60306ca 0xe9c42386ff0b52 0xd9444a88cb107a) (w 0x2252465c60306e2 0x143c1d387dd06da 0xdac44a4e098dfe 0x16cc2d48823108e))))))) (q (q (q (q (q (q (w 0x180c4588e091142 0x1f9c2d987d49c13 0x383628a8e0b8a12 0x38241b883731196) (w 0x2d8c22e48cb865a 0xf84645445d88b6 0x1d1400485ff0e5a 0x2492704c45b0dfe)) (q (w 0x3822707cd690a12 0x44004844907ca 0xe5c37f8b3b1c13 0x143c3f64e1188b6) (w 0x28e41b68e138a12 0x16cc7078e11112a 0xb9446583490c06 0x23a2708c45b026e))) (q (q (w 0x145c574890f1c02 0xddc30087f71236 0x206c41e887b03fe 0x1bfc0098e089c2b) (w 0x38541cb845b16ea 0x4dc17288cb0692 0x2da47004e099c22 0x20bc51c88290b5e)) (q (w 0x20c428b850f15d2 0xdb430087f90faa 0x382444a8a3106d6 0x116c30188cb1c22) (w 0x1f6430087ea9197 0x143c2d98d689463 0xdcc5b4c83d0fee 0x38264588e0186e2)))) (q (q (q (w 0x2292708c8cb0686 0xdcc70ac8610c02 0x2c144514a319462 0xdcc45488ad113a) (w 0x184425d84d50fda 0x17842ef8ae917e6 0x143c51c4b059462 0x116c2da85b3160a)) (q (w 0x2c1646583430662 0x385e40f86011061 0x385e70b83711c29 0x170455184af0c21) (w 0x17fc2878837105a 0xdc41b9881f0faa 0x17042578aa29c33 0x1f7428786111142))) (q (q (w 0x208c2ff83771156 0x2c1470b8e1910c2 0x232c19883431c22 0x232e4b282ea895f) (w 0x24b449b82070b22 0x2c162ef85e30b6a 0x2fcc4924e11895e 0x206a70cc91b1c2f)) (q (w 0x116c0e04e119c22 0x25e22d80968383 0xe921c9c45b0725 0x116c50f43a588b6) (w 0x261622d8984943f 0x29d23a1c45b0e85 0x116c4f34a7588b6 0x286622d8a1893cf))))) (q (q (q (q (w 0x28ba50ec45b1439 0x116c5a24a2f88b6 0x2d3622d8b4c968b 0x4a1e5c45b0795) (w 0x116c1ad401388b6 0x1a7622d869c86b7 0x2bc2469c45b11a5 0x116c0084af188b6)) (q (w 0x2622d80088023 0x31ca602c45b1809 0x116c6034c7388b6 0x6fe22d81be980f) (w 0x28e2673c45b19cd 0x116c0844a3988b6 0x171622d85c48213 0x28aa0cac45b0329))) (q (q (w 0x116c6c84a2b88b6 0x277e22d89de9b23 0x36aa3acc45b0eb1 0x180470c445b88b6) (w 0x38441988dab90f6 0x23a46fa89369c23 0x24da6fac0e11576 0x21ec18182410b3a)) (q (w 0x12c265832d0292 0x2aec6fa88e91162 0x190c667890f01c2 0x262435886af0cde) (w 0x20f425785e303fe 0x246a181c9251c22 0xcc443d860117e6 0x37d4181881a9beb)))) (q (q (q (w 0x12442fa4303924a 0x37d62a3855f0923 0x247a708c5af1bdd 0x139448885fd1bea) (w 0x32f270cc61109aa 0x204446f891d040e 0x386430884e509d2 0x1f8270cc6af0c86)) (q (w 0x3647088e1b8a2e 0x178c70c82ed05d6 0x18044384e11895e 0x13542728e199222) (w 0x387e2fe886e9c3b 0x38441988e1d0c21 0x20c42fe88369c23 0x184427289209c43))) (q (q (w 0x180448b4e119c22 0x180448a4e2390ee 0x17fc70f4e2590ea 0x389e0ff8df09c3f) (w 0x2442714c04b1621 0x203a715c91f0bfa 0x245a716c8150bfa 0x30aa717c92f0bfa)) (q (w 0x38c600884490012 0x38ce43986011225 0x38d6433860111b9 0x1b4c2ec8c110779) (w 0x304635786410d06 0x38de47185fd11b9 0x38e644e832d1c69 0x203c19686010ff9)))))) (q (q (q (q (q (w 0x15644544e3b9002 0x38ca71ec5df065a 0x22aa71fc8a9065a 0x3892720c8a50bfa) (w 0x39041968e439c3e 0x37d626a8df51c83 0xbac35789611c79 0x38fc2cb82070bc6)) (q (w 0x38e471d84af1bea 0x384430884d509d2 0x18426fac6111c3a 0x18044528e1d89aa) (w 0x37d4198834310c2 0x2c6c4834df59c22 0x17842f182071b46 0x81c4b24e11826e))) (q (q (w 0x178c46d88e11796 0x132c48349658bbe 0x12c67682071c22 0x25966bb82bb12ca) (w 0x20ba6bbc5b51c41 0x38458d4e118b6a 0x17842f18e111c43 0x28b271ccdf5095e)) (q (w 0x37a271ec4b70622 0x17fc4844de98996 0x37d46064e4590da 0x33b42ce890a9c8f) (w 0x12c70881ff055e 0x37d42578e4711b6 0xcb43088df51146 0x1ac43818c589c8f)))) (q (q (q (w 0x178c7238c599796 0x184425d84af0bc2 0xc3c2b94e478a8e 0x1c344088da91882) (w 0xc0c72385470b5e 0x17f45cd43038c22 0x13bc7154b9b9212 0x7fc4f14da989be)) (q (w 0x12bc46f8e391c57 0x38dc7158d769c73 0x2e6c6d48e3909b6 0x2e6e25d8df5095e) (w 0x2e6c7208bf3114d 0x2e6e181832d0c22 0x2e6c7178bf31241 0x2fcc4084b9b8606))) (q (q (w 0xc0c5cd8e2d1aef 0x164460689648607 0x241c19688a30c22 0x242c25783031bea) (w 0x12ec58d49659bea 0x38425786111737 0x25962f085e312ca 0x1c0c6f48c1d100d)) (q (w 0x20344098bcb0d62 0x12bc2f085e312ca 0xc0e18186111bea 0x259648e8b8d11bd) (w 0x240c606cbf31209 0x30766fa886d0c02 0x13bc70c4da98606 0x31646d444df89be))))) (q (q (q (q (w 0x12bc2f085e30a8e 0x391262cc6110976 0x17842f18c591c42 0x184425d8df5095e) (w 0x2e3471f4c598606 0x2fcc4b24df59c6a 0xed430884df1bea 0x4dc17283030692)) (q (w 0x38ea4b2cda918b2 0xd241da89651aee 0xc0e09b82e50606 0x259618183311839) (w 0x18424afc52912bd 0x29bc71944df89be 0x38d470f8de91c4a 0x29bc48e4c1d8bc2))) (q (q (w 0x237c2ff8de9123e 0xf9c60e8bf310e2 0x178430884bb155e 0x25945e586b10e06) (w 0xcc426f85e3095e 0x17f448d43038606 0x52e0c7814a895f 0x137e2d9850f0f11)) (q (w 0x24944b2c5150fed 0x241428a87e8983b 0x35de4c88de898b3 0x206c4968b8d121d) (w 0xc0e18186129b53 0x37d6481860110d9 0x23a26a2cd4513e5 0x16543384da99b52)))) (q (q (q (w 0x3072338c5e3040e 0xc0c49c8629133e 0x14444924e19926e 0x22c470c881a9c3f) (w 0x388618189229c33 0x2442712c59b1401 0x38b67108e2b8bf2 0x127c28b8aa30211)) (q (w 0x1044269847107ee 0x1abc4b08dec8213 0x145c3f680d905de 0x4245c8891d040e) (w 0x178c20889970a52 0x38b4269813705ca 0x17dc48f8e211c32 0x2392084c8111c42))) (q (q (w 0x24421fbc59f0b36 0x38842fc854714d6 0x165455a88829bdb 0x219c47083a7040e) (w 0x36545028920956b 0x229c46f82071446 0x4247108ded123a 0x38842fb891e8213)) (q (w 0x42640881091bdb 0x20ea717c0130d99 0x389271bc3710b6a 0x8546874e258576) (w 0xc5c34b890b1a1f 0x222430783a70ea6 0x38e6483886d1b3e 0xe9c22ecb7f08b9)))))))) (q (q (q (q (q (q (q (w 0x1fb4419888d1456 0x38ee1b9837106ca 0x38ec5118b7b1241 0x3842fd88710bc6) (w 0x229c4828811099a 0x42670c81091c42 0x144448680e11661 0x37f25bdc3031c6e)) (q (w 0x16bc2e34dfd8ac2 0x187c14f8dfd1c6f 0x132c48c8525145a 0x14444868b7b0982) (w 0x386418188af0aaa 0x164449a4b7b8212 0xbac35789610ab2 0x37ae2ef85e31bd6))) (q (q (w 0x38fe35887031595 0x243407082ef0bc2 0x28fc2f1892b1bd6 0x206445782e516f6) (w 0x14543fa4e418606 0x2c5c0a282e91c8b 0x1abc32183030576 0x23f20a2c5e305de)) (q (w 0x51449a4e478a12 0x130448c8a2d06fa 0x37ac48680e11c82 0xb945bd892b147e) (w 0x22bc40c81091c32 0x298c48141458606 0x274c1898d2a96f7 0x1364516841116da)))) (q (q (q (w 0x1fc25bdcb7b0a4a 0x2dec720c9090a26 0x244c70d855896f7 0x316270dc5df1206) (w 0x13642928411132e 0x2dec70d89979c82 0x17dc0848e19026e 0x1d244ee899f0bf2)) (q (w 0x514314859b0c1e 0x23747138a0496f7 0x1e0628b87809c83 0x28b41be893b1c22) (w 0xaec2fc85551c82 0x183c3a9895b133e 0x38e2720c6290b36 0x28141b287e10a2e))) (q (q (w 0x28b41be8ab5152e 0xd445bd8e411c36 0x386409b830305ca 0xaec2fd85f90212) (w 0x27743a9895b133e 0x18a42cd860f0e92 0x14444854a05828a 0x2dee2fc8916956b)) (q (w 0x28165028ab50211 0x183c3a489531595 0x386e2f086290b36 0x224c71cc3651661) (w 0x17ec43b8a2d074e 0x38642fc891701c2 0x4240a28a051c36 0xdb428a87dc940b))))) (q (q (q (q (w 0x188c1d3887d1662 0x229429285fb10c2 0x144445180e10bf2 0x5140848e19140a) (w 0x240c28b87ea940b 0x17dc55a899f132e 0x181630284cd0bf2 0x1334302851111b5)) (q (w 0x28140848e19099e 0x19d444e4605828a 0x181445588a51146 0x281425d84cd099e) (w 0x17e42fb81091c32 0x14440844605828a 0xe9c71c87fe8ceb 0x17ec3fe8801145a))) (q (q (w 0x42470c85f9101e 0x19d440684cd01c2 0x1fd2084c1450c0a 0x198c41d850f06ee) (w 0x17044f941458b6a 0x4c004872c8c0b 0x4c1ef46638022 0x19d61fe84490022)) (q (w 0x1cb62cf859511c1 0x4400480130eb5 0x17044cfc529132f 0x21c41ce89f30c46) (w 0x17dc084891f1222 0x249471085fb0bf2 0x2ad671f82ee940b 0x38418181451661)))) (q (q (q (w 0x17fc1ce8878828b 0x246470cc931145a 0x51426084cb1bfa 0xc0c49c8511121a) (w 0x16bc5f541458aaa 0x151c2fc891b0822 0x16d441e4beb9566 0x24da70dc3771bfb)) (q (w 0x20f40ff8ced0566 0x167c0258e1b160a 0x14543fb8beb11d2 0x4c3984b05828a) (w 0x170470dc0090022 0xe744f98e399882 0x17e42fb8b61122a 0x170462a87449c7f))) (q (q (w 0x187c1ce88750a8e 0x17dc71f8525145a 0x5145828e418bf6 0x3842668ab4828b) (w 0x24b41038511121e 0xc0c2f085e31272 0x2ad60848a05028a 0x3104582c5c111f9)) (q (w 0x24c443c839d13e6 0x392618185fd0c02 0x24c4725c4111a55 0x21e447385ff09b2) (w 0x28b4486839d171a 0x24ac72489190a22 0x39260a28303026e 0x219c23184d90a75)))))) (q (q (q (q (q (w 0x1ddc5c68985012e 0xe841cf887310da 0x14942888a2d073a 0x2ad472485fb1c7e) (w 0x5165028109028a 0x274c2318233012d 0xe745168a04956b 0x17e42fd880f0ffa)) (q (w 0x4240a288191036 0x14346b441098606 0x2816061831e828b 0xd7a71fc22b012d) (w 0xd9444583a7140a 0x16642c688e0940b 0x39361d3831e9c93 0x1e061b983710f01))) (q (q (w 0x3924494859311c9 0x12c4551899e9c9f 0x134e23884d30822 0x364728c5170fd9) (w 0x22cc46f8599153e 0x4dc2f1892109a6 0x1e0448f8a23124a 0x134e71085f71c5a)) (q (w 0x2d8448a822f1409 0x229a3c0c5f90bee 0xca418b44d389a6 0x38b6117839d140b) (w 0x394e48c860110f2 0x127a72ace2d16c1 0x38b443846538ca6 0x24940848e210bf6)))) (q (q (q (w 0x24c2269c4d31caf 0x245272cc9190bfa 0x396672c85f70bf2 0x23f2269c4d31bd9) (w 0xe9c5bf835f02e6 0xd943fa883b112a 0x22926f6c37306e2 0x1f723c0c5f90f02)) (q (w 0x1d1243ec87d06da 0x5cc0044e5b8a1e 0x2cac1af8b7f0eb6 0x20cc44683a7195e) (w 0xdcc1b883650fda 0x237a72ec871114e 0x16342cc891d13a6 0x39744908a23153e))) (q (q (w 0x241411780e1099a 0x229c48f891110e2 0x134c49281090bc6 0x38842fd85f90bee) (w 0x38842fb891f1cae 0x38866f688ae89a7 0x395e1b983650fb5 0xe9c28a887d90fa)) (q (w 0x38247108781145a 0x134c0848303026e 0x382656c89388f03 0xc0c45783731c89) (w 0xdcc28a87d89c43 0x134c71085fb10c2 0x2acc49c47818f02 0x3842668b309c43))))) (q (q (q (q (w 0x134c288890f1c8b 0x397618189390f02 0x15da72fc51109a5 0x2cc2730c5c10a9a) (w 0x397c48680e10982 0x398e18187811232 0x239c07084cb1661 0x398c2888e07121a)) (q (w 0x134c3c081090606 0x28b471c86209663 0x37c2703c5f909a6 0x2a7c344858d1276) (w 0x245c07084cd0c52 0x1e042f188a51206 0x381e703837d0bf2 0x13642088bc30ae5))) (q (q (w 0x2a7c06c8c589787 0x236c31484cf0b32 0x1e042f188a31216 0x3431480149c73) (w 0x38e2731c00b0006 0x381c2928bc31c8a 0x134c72e8b311cbe 0x2cc6084822f0f02)) (q (w 0x187a633c4cd18cd 0x370a703c4d30a4a 0x30cc47e830508ee 0x381c2e0856d0a4a) (w 0x134c18186011232 0x178c5e586a912da 0x13647254dc3842a 0x17846f488e71c0f)))) (q (q (q (w 0x180448c8e09026e 0x19271cc30310f2 0x38e44958dc31786 0x246435885250e06) (w 0x21e448686011796 0x1e0426981090bc6 0x382417281370696 0xd2e72f83031662)) (q (w 0x1c0c55783e714dd 0x17842f18bcb0d62 0x17ec4368781099a 0x370e5988e5f0696) (w 0x10445328aa30e89 0x21cc6f4886709b2 0x2f2c35887031b86 0xd2c2fd8b6110da))) (q (q (w 0x178c5988e091cbe 0x1e0426983030bc2 0x28b41d68e368697 0x388472c85250c3e) (w 0x24c42ff887909a6 0x26aa598c3030696 0x31ec0b483ef0b42 0x1fd424588fd04fe)) (q (w 0x6a40e085090776 0x239c26c84630a76 0x1b4c1ac83571bd2 0x190436086450e06) (w 0x225404c86a90d62 0xeb45a280e11796 0x28b4486837d074e 0x17842ee85e30a22))))))) (q (q (q (q (q (q (w 0x388472c85250f02 0x1e9446888fb09a6 0x17fc43c88af0f4e 0x2cc4495834b1262) (w 0x391448441c18606 0x17dc26987810a22 0x391a0e0c34b0382 0xc0c269827f8b5e)) (q (w 0x14541b687f48697 0x24e45168397112a 0x37a438289991796 0x381c473834b1256) (w 0x397c4868e531c5a 0x42409b85e10bc6 0x70426983031272 0xd2c70c8e588697))) (q (q (w 0x70426983031272 0x8bc3ac80648697 0x339c3fb45dd8652 0x2a223c0c7ab06da) (w 0x24b447485e10bc6 0x1eac3ac87810bba 0x225c09b85f91236 0xca4559822f1992)) (q (w 0x4240e0834b15b2 0x177472f890e8bbb 0x14541b687d88bbb 0x38b4516839710be) (w 0x21b454488728f03 0x17842f185111c82 0x1e047168e0710ce 0xd2c2fd85dd1caa)))) (q (q (q (w 0x4dc08484d30382 0x396462d88748213 0x17dc2fd85dd0212 0xc0c26981c10696) (w 0x143c2d98e308213 0x1eb43d887b71456 0x7061b9837106ca 0x184c08483330f8d)) (q (w 0x42419987d08607 0xd2c56486148697 0x2f921a5c3030212 0x24e2269c5df0b2e) (w 0xcbc099434b8696 0x1e0668989388bbb 0xd2e1a58dab1271 0x25a544c1c902bd))) (q (q (w 0x17c5444ac980be 0x2cc6028815e9513 0x242c49484d311c9 0x177c2f18a4498b7) (w 0x31ee10383eb148b 0xbac00f80d518d5 0x1f2a635c5e305da 0x19d2664c7c50bfa)) (q (w 0xccc55e46758a92 0x36ae1998614957b 0x31042fa801108f9 0x2a8c2b984e5061e) (w 0x151c30986110826 0x165c2ac4dc39576 0x1abc4b08abb0f7e 0x177c2f181c105d6))))) (q (q (q (q (w 0x370c3e48b7d0212 0xc0c55b81090f5e 0x2adc3dc4dc38696 0x370e18181091b86) (w 0x4246e18ab71991 0x273c1dd4cc98606 0xc0c5f98cc89b87 0x1de03b802c8607)) (q (w 0x2862664c227049d 0xc0a70ccd4d168a 0x8c42b943039a26 0x38de28889229c63) (w 0x38e66208b050c41 0x371a13fc27f1245 0x2a5c04e818b1852 0x1abc3418109182a))) (q (q (w 0x178c17586410da6 0x30a62c882bb19da 0x1e9c2318b451c71 0xfc47384f10876) (w 0x291467683e707d6 0x37ac48682bb0b22 0x24d408487cf1bda 0x28fc4958e591246)) (q (w 0xd2c172881904fe 0x23f251fc303115e 0x187c25985c108ee 0x4a4491852509ba) (w 0x28fc1a581090f9e 0x1d0c5a14ced8606 0xeb45a284151bd7 0x149426e8a2d096e)))) (q (q (q (w 0x1f3c09487a71246 0xd2c51f8ced0212 0xcbc70c4a3f8606 0xcbc6f6cb0b19db) (w 0x1f3c72c822f1c33 0x75c4914e398212 0xcbc676805d02ba 0x4243e78e390252)) (q (w 0x3dc07687549c83 0x38e426e89229c8b 0x28fc72081090f9e 0x1852181c34b0606) (w 0xd2430087c517be 0x28fe08482e50f6a 0x2f7e3fe8601101d 0x81c6868ad709a5))) (q (q (w 0x32147118e330576 0x362c2768e351bea 0x18445ef8e4309ea 0x2b5e51f8e15042a) (w 0x396c28786011c35 0x81c1f58a451462 0x37d46428e331b1a 0x362c2768e351cc2)) (q (w 0x2f7c56b861109ea 0x28fc5478a3f1c86 0x265a518c34b0606 0x2b5e4198a3f8b66) (w 0x187c28485c11471 0x4c38b4bdf8a4a 0x1f12642c0090022 0x25a6fac7b50c02)))))) (q (q (q (q (q (w 0xd1c3094e158392 0x38ce0848df51c47 0x38d61c282ad0779 0x38cc0848a8f17c1) (w 0x1d5a518c3031462 0x17047234e338022 0x248c71cc5250c3e 0x17fc498834b1c83)) (q (w 0xc0c43c86011232 0x2f846fa43039462 0x4243098be7068a 0xd161a286129463) (w 0x134a5f0c1090f8d 0x28c41814df5840e 0x7540e180969463 0xe740948d409c8f))) (q (q (w 0x1e9c1958d449a83 0xc0c1a581090f9e 0x390448c4e4b9462 0x28c41a588790c02) (w 0x390603882748697 0xd2a729c52b012d 0x8bc2e2434b9c96 0x24e46a088788b8b)) (q (w 0xd2c72c89310bfe 0x4241818a310f9e 0x26644c48dfc8607 0x243c264860f0ea6) (w 0x2fac53588e91c02 0xc0c2fc891b0bc6 0x28c61fe8a5c8697 0x22c431485470695)))) (q (q (q (w 0x2c5a52ec3030b36 0x32c34b8157007e 0x4a430786710ea6 0x1f442fc891b15b2) (w 0x19c6181859b0212 0x8540ab80cb16ad 0x320c1f1831f00b2 0x243c26488e90ede)) (q (w 0x81c33889250a22 0xaec2cd8a5d125a 0x22c431487ab0bc6 0x17e448d81291a02) (w 0xc0c56c81090fa2 0xcbc117831480b3 0x2fae26e892494bb 0x4a452e881b00b2))) (q (q (w 0x1f442fc891b15b2 0x206a02cc3030212 0x166c1a54d018bba 0x340418188b10c52) (w 0x246c56c81290a8e 0xc0c08487d10bf2 0x10cc01584048697 0x25c02f846302ae)) (q (w 0xc3c5de4e01853e 0x69c700857710ca 0x10446418b6d0be6 0x243c26488e90ede) (w 0x1eac15d86710a22 0x17e448d8ad90252 0x249431481090fa2 0xd2c6808303125a))))) (q (q (q (q (w 0x17e448d8ad90252 0xc0c45881090fa2 0x4243e88beb00b2 0x24dc18185f91236) (w 0xc0c2cd8e0480b3 0xd2c602883c8697 0xfc50d88970f56 0x17e448d812902ba)) (q (w 0x4243e88ad90656 0xd2e02c89370606 0x206c52e805d1699 0x4a43d5815d0696) (w 0x16419585f91236 0xc0c56c81090fa2 0x1f442fc891b17d6 0x12ca02cc3030212))) (q (q (w 0x2b6409484710a66 0x2a7a1a5c5f91236 0x243c07384c9154a 0x274c474859f0696) (w 0x22c42fc891b0bc6 0x1eac3a182330dea 0x24940e687f715b2 0xc0c08487d100b2)) (q (w 0x15dc14f831e8ce3 0x23a43b784110be6 0x29141a5890f07d6 0x19c44968595040e) (w 0x24943a186f50466 0x246c56c81290f56 0x16408487d10bf2 0x8cc4f2431f8606)))) (q (q (q (w 0xc7a1a5c32b1c8e 0x4a402c834b17d6 0x1f443d585f91236 0x34041818ad90212) (w 0x2b643e8891b0252 0x16618185f90212 0x2f8418fc5110f85 0x15b430f434b8212)) (q (w 0x17ec3da84b70636 0x1f1402c8be10a4a 0x15b608483030bf2 0x10e404b80550ead) (w 0x274c55a82330462 0x4bc09680390822 0xdc42da87b0825b 0x12421546718f72))) (q (q (w 0x19f420781b9014a 0x2b4c207c18b0dbe 0x2a7c7128a9718d6 0x1d444ad89990dd2) (w 0x1efc2648a410ea6 0x18a42cd856d025a 0x1d843dd85f70bc6 0x17ec3da85f90f8a)) (q (w 0x11fc5f081090606 0x1ee41a586710f9a 0x8ec30182e506a2 0x1f32096c1090606) (w 0x1edc1d383171a1e 0x1644cc8697149e 0x180c17283510f72 0xc0c2fd87b50476)))))))))) (q (q (q (q (q (q (q (q (q (w 0x704614434b8212 0x134c1f887cd0c52 0x156c3dc87610f82 0x8ec5be834b0e4e) (w 0x177c09687c90b2a 0x2f8418f81090606 0x38ac181412d8212 0x70453689048383)) (q (w 0xd2e71d8058863f 0x3dc02881c902ad 0x11dc4cb4051874a 0xd462088a511546) (w 0x312c121828b00d1 0x1a5c01f8a9718d6 0x32c0ab895b1332 0x183c54f81a90ea6))) (q (q (w 0x18a415d859b1c4a 0xc0c2fd85f70bc6 0x1e541a88b711242 0x4a402c83031182) (w 0xc7c0e0812d0696 0xdc42da881e80d3 0x17ec0348870863f 0x265a034c8a70606)) (q (w 0x11c4259852919e6 0x21c402c8129120a 0x70409683030bf6 0x1a5c6bc87f28697) (w 0x39343a98595042a 0x395c4a887ef0fc2 0x1d6a1a8c3730476 0x28ac5c48caf00a2)))) (q (q (q (w 0xd44419888d074e 0x164181837106ca 0x30a449040518252 0x29141f583f11446) (w 0x23c43ca891d040e 0xc0c11d805112b2 0x4b418185fb10e2 0x229c1a581c100d2)) (q (w 0x1a628a87ea80a3 0xe9c285434b8bf2 0xd46516836506e6 0x17041a88e5b0fb1) (w 0xdcc1a585250c3e 0xd4602c83030bf6 0x17e42d785071c35 0x232a1d2c0510606))) (q (q (w 0xe944898595040e 0xc0c2fc85df0bc6 0x386a1d2c05106a2 0x14ec1be852316de) (w 0x6a4369845f152e 0xbac60a86411822 0x18a402c85f90bc6 0x389c181859b0576)) (q (w 0xc0c2fc8555122e 0x2dec3148c2889a7 0x81c52283eb07e2 0x240c26989130b2a) (w 0x17e43c888ef074a 0xd4602883510606 0x12cc23b80090d39 0x14243a243a58a4a))))) (q (q (q (q (w 0x17041d2812909a7 0x17ec1a885250c3e 0x14409680590606 0x187c2e083a486a3) (w 0x218409483a58a4a 0x4b40288351114a 0xc0c02c85fb0bf2 0xc0c1b9834a80a3)) (q (w 0xc0c2cf8c7a825b 0x2a5c635840e8697 0x39c4ad89990dd2 0x290454f87530ea2) (w 0x4b448b86291c4a 0x13c448188dd0b3e 0x1e4445e81c109ce 0x4242f188a50f8a))) (q (q (w 0x12ec18185f90bee 0x38ec18f435180a2 0xc7e18185fb00b2 0x8fc10a8e4d1119) (w 0x1a5c1b280590576 0x1cb425d860f0ea6 0x4a4181805109c2 0x135c62d8be106a2)) (q (w 0x12ec307874913ba 0x2f84270831f0e5a 0x103e181835100a2 0x81c1738487120d) (w 0x254c26b85e1081e 0x1cb425d860f0e92 0x1445f084e1063e 0x219a207c30306a2)))) (q (q (q (w 0x103c439886d1bea 0x17ec307874913ba 0xc7c39684d70976 0x1445f084e10606) (w 0xc7e1818a2306a2 0x2624207c5b51065 0x178c30787531332 0x2f8427083f70606)) (q (w 0xd4402884bb0606 0x141e1818a23063e 0x1384482834b11bd 0x4243e3891d09ae) (w 0xc7c1a880510a0e 0xd946cc431f914e 0xe9c31487b71482 0x1efc51687cd06fa))) (q (q (w 0x137426c87b90f6a 0x14425d8351063e 0xc0c02c85fb0212 0x240098e3280a3) (w 0xcac5c28d44863f 0x3504028434b873a 0x7045f0887100b2 0x1f121a8c3030bf6)) (q (w 0x4241ce8a2d0696 0xd4418180590bf2 0x1704269405180a2 0x2d84269c5250c3e) (w 0xd4418185fb00a2 0x18c353405180b2 0x1774028881086a3 0x7065f081c10252)))))) (q (q (q (q (q (w 0x21c2283ce530c45 0x70618185fb0382 0x4a41d2c4dd0749 0x17e408487af101e) (w 0x70402880590606 0x142e28881c080a3 0x132454f80e700d1 0x4b42f1850b1206)) (q (w 0x7041a888dd0b32 0x229431481090f8a 0x1a618185f900a2 0x1a41ce8a7119d9) (w 0x17e408487c5122e 0x1a602880590606 0x17042a38c55063d 0x1a402c822f1346))) (q (q (w 0x183a096c10900a2 0x1f0c26483eb138e 0x2f0c3df85e10a22 0x70403480590a4a) (w 0xc0c0848051045e 0x1664314812d0f92 0x1642928bc30f7e 0x14411781c100d2)) (q (w 0x1f3418181090f72 0x1640288e2d0212 0x14411780691ac2 0x2d8426981c080a3) (w 0xc0c2fd805100b2 0xa7c6f58b4480a3 0x12dc01e861f145a 0x1054292812909ba)))) (q (q (q (w 0x16629284dd096e 0x1f2c43a8129123e 0x17ec0288e591566 0x42418186030bee) (w 0x3d40838c2a80a3 0x3d62a78e3080d3 0x1cd2083c37305e5 0x1cc2084c0ed01ee)) (q (w 0x2072096c0ed01ee 0x706510884106ce 0x183a07dc0fb0211 0x226c175410992d2) (w 0xd459c87908607 0x11445ee40318062 0xb740688a8086a3 0x142e0fb830289a7))) (q (q (w 0x15b60d681b50c71 0x292a2eec0f70e79 0x3f461545df821e 0xabc1e245e381de) (w 0x19f61b987d48ce3 0x210234ec3750fad 0x2d7c04b46f590fa 0x2b22396c00b02e2)) (q (w 0xdc46da4743806e 0x226e20487e28edf 0x61a4f2c09d0cf5 0x143c4cb4a1b837a) (w 0x290619282f69443 0x29165c28e3f0629 0x292c528cb3d0c15 0x29b60de8e1494bb))))) (q (q (q (q (w 0x29c602e81c902a9 0x25a54fc20b0c65 0x3dc5388155037a 0x1a1c11041bd80ae) (w 0x8ac12442218c62 0xdcc3f54ab38586 0xdf46f34ab590a2 0x20f2564ca45112e)) (q (w 0x25a5afc9371936 0x2dee12482c30596 0x2df623780bb0951 0x279a338c3750ce1) (w 0x4a40ad81590156 0x1bd61b486f48157 0x142e28582dd1aa1 0x11f250dc16f1435))) (q (q (w 0x2c742b445058a0a 0x17a42f288ca963b 0x57405989e68bd3 0x10dc1fd89f10242) (w 0x18c1978cc90872 0x232e07f87548167 0xf824f8c0cb15b9 0x1d3a4e6c9cd01fe)) (q (w 0x8341794bc38cb6 0x2f8615b8a3297bb 0x27d655583eb13e9 0x2fae32783f10099) (w 0x304641a83eb1051 0x34ca60ac3f10ab5 0x30a618383090232 0x151c64580071755)))) (q (q (q (w 0x316e2d9881e9757 0x16cc00880090d99 0x31ee052867a98d7 0x2a6a680cddb0819) (w 0x39c4ae4d0f92b6 0xabc1ba83bc9aa3 0x178e2f182f89ac3 0x2bca4b5c37312d5)) (q (w 0x14344cb4d798436 0x2bec241855a9b33 0x14fc35b81d113ba 0x132241c57f16ce) (w 0x343c3a946b79872 0x30561048c149a1f 0x2e826dacda1077d 0x101c67b4ddb8436))) (q (q (w 0x86c2c485691316 0x5c46b7801099ef 0x35be2098baa82e3 0x5da6f3c33f0c29) (w 0x35cc2124deb833e 0xd826b9c58f07d6 0x26226f5c35d1bd6 0xb0c6c04df586e2)) (q (w 0x31de06a8c769b03 0x285c658c0e91961 0x88a50bc0e907e2 0x354c181422383c6) (w 0x9326a9c6590c72 0x6b46a94e018452 0x28c1408dd29c0b 0x28e1de83bf0f1e))))))) (q (q (q (q (q (q (w 0x36b26bdc21b1af5 0x32d463b49ef93de 0x3f43884c7781aa 0x2ec0514cb581de) (w 0x1eea051c01f0f7a 0xf6c1eb88b9155e 0xf5e5b185188177 0xf6e5e58d8714f1)) (q (w 0x5ae235846d02d5 0xabc0ff8a0d0775 0x2abe28788a0941b 0xbe26c3c28b0ac9) (w 0x40c00a4dd38646 0x143c6c840f381e6 0x389e0db86589c2b 0x121a715c3eb1239))) (q (q (w 0x2ce2716c469097e 0x12f46ea4e31967a 0xf742b14e3388d2 0x132430343d987b2) (w 0x38fe26e8b869c77 0x392e20a8b8711b9 0x17725a1c4f11685 0xadc2e945dd81da)) (q (w 0x395602e815e9ca7 0x3223bdc77b0915 0x90a064c12b02da 0xd40178033163a) (w 0x5b602582428257 0x313a58ecd1d1979 0x6bc6264d1d8bda 0x16cc284884c989b)))) (q (q (q (w 0x2fcc6b74e5b903a 0x1f9c1ba882c9cbb 0x299a72fc5af0a12 0xdc47064a678b66) (w 0x1a7472d4e0d86e6 0xdd462d469d8a2a 0x14543ec85090e8a 0x316e5338ba88e8b)) (q (w 0xdd464285b31069 0x396e28a87ef0a12 0x31ae4148d9118d5 0x14543f1850906ea) (w 0x440048e2e9ccb 0x397e28a8e5e9c5f 0xd846f580bf05f9 0x399e2db80bf8b52))) (q (q (w 0x12f45634e6984de 0xafc1568e049cd7 0x256c4cc83bd077e 0x39b616b8bca9c0b) (w 0x154a713c1af1c4d 0x333456345538b4e 0x333626581b301b6 0x12f44ae8991158d)) (q (w 0x279601789e49323 0x182a563c4bf122d 0xcec67c4e6f899a 0x28ce0db8a3299f3) (w 0xf0a738c10f1671 0x51a739c1b7057e 0xc2273ac1b301b6 0x6cc4b54e77992e))))) (q (q (q (q (w 0xafc0da83c492d7 0xe409780969cf3 0x5860b0835e825f 0xbb273dc59b0485) (w 0x39fe06a8e7d85ba 0x922245c5eb0915 0xa5c0f64e8180ba 0xa5e2aa8bb683db)) (q (w 0x1772741c5111b31 0x1443c745dd81f2 0x1ef602887bc8f1f 0x1bd2742c33b1ae9) (w 0x17f457946f582f2 0xd4601a835095e7 0x2d0a719c5fd1c65 0x14466c4b4383ae))) (q (q (w 0x22ee02888ba99b3 0x1c8a616c58b1859 0x18046ec47238bee 0x2c0e2708b029bb3) (w 0x2dea029c05300ed 0x18046bc4077801a 0x35e62bf8dda96f7 0x31da0dec0030379)) (q (w 0x1445404c7785ba 0x2bae0288aea9503 0x195a45fc051117d 0x15f44ff465780a2) (w 0x116e6a6845a93ff 0x15026edc6291c49 0x14426943dd87ba 0x15062da8e5e89a7)))) (q (q (q (w 0x2c6263dc44f18f5 0x15fc69f4b1980a2 0x36ee2fc8dba9a7f 0x25aa506c3711419) (w 0x1804614496b80a2 0x1bd61da86f49853 0x35e26ebc6291bad 0x17f44ff4d798bfe)) (q (w 0x34fe2fb8d3e93ff 0x33da5c7c593171d 0xdcc7024cf78bfe 0x28e17380a29c0b) (w 0x20643e7894910b5 0x397e4a4883e9c4b 0x25723bdc3ef0ef5 0x1f5a743c0e706e6))) (q (q (w 0x4c615487d90fa 0x31c2824e898012 0x254c4ee89a6818f 0xfac643866b0a0b) (w 0x3a2e06d85910996 0x4ca58ec2031639 0xc8c57041338646 0x1a3634687369d1b)) (q (w 0x1cde01a80330acd 0x355255fcabf047d 0x2cc26aac06300ae 0x273c6d64b3181fe) (w 0x232a4e7c3711276 0xdcc6da48cb81e2 0x22fa6dac1b301b2 0x16144034e8f81b2)))))) (q (q (q (q (q (w 0x16744714e918b06 0x2cfa748ce91102a 0x1fc259fc2af1982 0x33063f587d91a5e) (w 0x399a749c207149d 0xd9c59f4e958b66 0x3a5e2d48360967f 0x35de2348d77183d)) (q (w 0x354a59fc04b167d 0xadc40b4e99857e 0xa6c5fa8b149d37 0x2c561938bf7012a) (w 0x20625fac2270ea9 0x273a74ec2bb1b72 0x87457e49cf841a 0x3a7e1838309043e))) (q (q (w 0x2b02678ccf10e8d 0x17bc5404ea1864a 0x1d244a984898912 0x164c26483eb0c12) (w 0x2c00187569d47 0x41e07381069d4b 0x164c5c782e7134d 0x181a753c3eb0992)) (q (w 0xbca754c5930986 0x42a755c0e90416 0x8d2756c0090022 0x17e452e423584be) (w 0x22f43c889aa84bf 0x2e5e5cb881094bb 0x3abe40d859b126d 0x1bba081c1031855)))) (q (q (q (w 0x17ec30546ef8b72 0x140e28189ac9d63 0x26b62fc8a5119f9 0x29462288cfd11dd) (w 0x34aa759c32715ed 0x380c4074d2b89b6 0x45c3554e0390a2 0x29764778a5c9d6b)) (q (w 0x17d26d2c18b1b49 0x16b42d58363018e 0xc45f88c009d6f 0x2942018c4c10942) (w 0x376c4084bf188a6 0x80c11f4c019246 0x1bfc28c4eb98b22 0x38540814ebb945a))) (q (q (w 0x40e41982fd1902 0x175275ec5a511f9 0x310475e4ebf8e76 0x16b414c85c69d83) (w 0x3b1628a89209d87 0x1bfc763c5a51471 0x3b2e1be8ec98c42 0x31f2766c5150fad)) (q (w 0x39d43358ecf92a6 0x3b4e39d8e529da3 0x1fe249ec5b51279 0x166c2c688130b6a) (w 0x248c1ba8df89dab 0xfa45844df98fea 0xb6414186471b4a 0x2a0434483c50ea6))))) (q (q (q (q (w 0xfa607080510c16 0x248a344cd7f1c35 0x3b5e2668919145a 0x83476cc09b15d5) (w 0x3b7628a89229db7 0x2c6a76fc953090d 0x16944cb4ee185b2 0x188451686230a52)) (q (w 0x3b966be8d689dc7 0x225c1be8ee78a12 0x3ba6765887b06fe 0xd7c1eb81731dc9) (w 0x3b2c774892487af 0x206c6ed89369dcb 0x25346c24ddb9b72 0x2f82774c5930c1a))) (q (q (w 0x13346ed4be18c52 0x225c1b481b31dca 0x14543fb837d1dce 0x246c75989391d96) (w 0x3b2c4928ee51d96 0x3ace7658c1c9bb7 0x3acc0d98aa507d1 0x3b9417f88ff0f52)) (q (w 0x24e42668ddb10ba 0x2cec22e43e99d96 0xdc41b2883d112e 0x117470b83e888bb) (w 0xdf448d8ddb10ba 0x36c0c043e99d96 0x145449241818366 0x1d244e1893688bb)))) (q (q (q (w 0x3b2c1f48c7d12a6 0x3acc06d8ecb1272 0x17d45e4847c9bb7 0xdfc2d3887b064e) (w 0xf5c28788971ad2 0x225a1ebc37d0a2a 0x2c6c6b482d91afa 0xf5c42e80e10a1e)) (q (w 0x11a4250837d08fe 0x1fdc6ed83e90982 0x25d443d43d79d96 0x2494773889706fe) (w 0x11f66ed8ecb06fa 0x19e444b81610301 0x2b2c58d870505b2 0xfa4260846906fa))) (q (q (w 0x11f442e83d701b6 0x15d42a941619d96 0x1c1c59c84070b6a 0x45c2e48e750cd2) (w 0x7b42fa826304ce 0x31c1ae887b1642 0xd7c4ba89731676 0xdd444b885d107a)) (q (w 0x376c759836906e6 0x1284765837d08fe 0x5860b083e90982 0x248a0c0cdc10da5) (w 0x381c5cf41ed899a 0x183c30585f710ea 0x6dc28e8e2687af 0xef41708281035e)))))))) (q (q (q (q (q (q (q (w 0x254c57a8305077e 0x1d4c3a4896d12b6 0x584758825f0e8e 0xef2170c1170982) (w 0x42615d859b0212 0xc5a0c0c1811535 0x397420a43e9874e 0x2c5411b447d9576)) (q (w 0x154e38f83ba8a3b 0x29322e4c099009d 0x10c74f46798b0a 0x1aa4588896d008e) (w 0x1c7e736804385ae 0x293642b8dd910e9 0x182c7588051107d 0x215c64f8850962b))) (q (q (w 0x1b3c3838e6d1092 0x147a590c6d103a2 0x38f228fcc230e26 0x1c4e57b84db0a4a) (w 0x187a57bc5931b09 0x14242928b3b9d8e 0x1fcc31482e10fd6 0x1f943b287df0fb2)) (q (w 0x36e43e942e18a2a 0xb843f986290212 0xb8628a8161099a 0x39743f18d2b1981) (w 0x1f4c09b8abb08fa 0x2c7455d87e288fb 0x25cc3e9847d0fde 0x145470587f308fe)))) (q (q (q (w 0xb843fa897508fb 0x16bc51c42e18a2a 0x2b5a5cfc91d0a1e 0x2c764908811163a) (w 0x69c2968ae911bd 0x16dc2d286210c3e 0x2c7456b855504de 0x143c4918b9f12e6)) (q (w 0x37ec68e8bfa963b 0xb8458e4bc98b22 0x308e5df8928963b 0x143c64fc5af132d) (w 0xef415b8ad69a3b 0x1634307875312b6 0x143c5cf89210c52 0xb8458e84cd02c2))) (q (q (w 0x3b34170c2e10fda 0x2e7e28d86bc963b 0xb861708b1d10a5 0x217a58ec2d71501) (w 0x25426c2c2d705b2 0x1f643fa8e6d1296 0x376e76287f29b83 0x2b3a70bc6291cdd)) (q (w 0x385c4914e27841a 0x38f60e887491c2f 0x1440f686b31c2d 0x37644884e1781c2) (w 0x3b162d7891c9d67 0x1ac4381848d07d6 0x21c44cb88df1cda 0x385c0708ae912ce))))) (q (q (q (q (w 0x21c270bc50f0a2a 0x58428a8e171d66 0x1fac5f987ec9c2f 0x385c3ec8dc11bb2) (w 0x370617081611bb6 0xc00684450891 0x5ac58d4ddb8016 0xd6412b865d0ce6)) (q (w 0x259c16c8aff06ae 0x5ae1dd81af036e 0x38426686b312a1 0x1ace1d38ec88ce7) (w 0x11a42608ee10fb5 0x1fd45f987eb0d66 0xb8407085150ce6 0x2c6e49086739b82))) (q (q (w 0x247446f8b8d1021 0x223471e8c1e9c2f 0xadc0b54e3d80a2 0x1c0c35486c101c2) (w 0x1b4c3ca88f10d62 0x5ae0b08c1f0c82 0x5ac759c50f15ad 0x1acc58d8e3d0d6a)) (q (w 0x1fb43398dc105c2 0x2c74491416b8ce6 0x32842b542e190e2 0x17fc2f785eb1506) (w 0x2a4464346738436 0x25a47374a918776 0x336a58dc161077e 0x23e258eca2d0a4a)))) (q (q (q (w 0x2c74650c5c10a12 0x38b258ec5250c3e 0x45c73a866b12a6 0x133458e8877122e) (w 0x2c760b580db126a 0x149430f85091d79 0x17ec4d283d699b7 0x18a41df8b1b0da6)) (q (w 0x58409b8cdb099a 0xf5e0b58b1d0366 0x130466dc1171da1 0x370606d88791232) (w 0x37043148b611635 0x5ac0d98b1d07ae 0x25364a68ad487af 0xeb42928bf90c3d))) (q (q (w 0x32846e0ca2d163b 0x2b72650c5250c3e 0x36c2918c23127e 0x187c1d68bf8927f) (w 0x245c0b5893f0c46 0x146c671493f9942 0x1704551861f080e 0x17e449f850911f2)) (q (w 0x24d42668ca1122e 0x24fe1eb816b01b6 0x1882650cdc107ad 0x3b3c3684dc19d82) (w 0x3b8442d8e9d0776 0x11a46e083a7112a 0x6cc0b08ca11232 0x5ac1eb893f01b6)))))) (q (q (q (q (q (w 0x3b5c58e89189943 0x2c761eb8ca10982 0x216c74e89550775 0x2dbc1d388951dc2) (w 0x2464234850911fa 0x36c0d981611c72 0x2c740b583d7127e 0x2994582861e87af)) (q (w 0x239c48c84110a4a 0xf5c25d84cb0982 0x178476f43d7963a 0x18a41df8b1b0da2) (w 0x58449f83d7099a 0xf5e0b580db0366 0xf5c49045e19246 0x8bc1918d1a927f))) (q (q (w 0x214c48f88711cea 0x17dc2fd866d1802 0x25ac1df8b1b0da6 0x7b42f0893f0c52) (w 0x5ac0d9816107ae 0x24540218d5083db 0x23bc45e885111ba 0x10e72180db10de)) (q (w 0x37644248ccd10a9 0x7b21ebc161022e 0x12c2a945e192e6 0x203c748821b0576) (w 0x21bc48b88dd122a 0x331c28d8d588aa7 0x11a406d81b3022e 0x255615d8a90927f)))) (q (q (q (w 0x24fc43387fd10ee 0x6cc0b085e10aa6 0x7b45f98e4302d6 0x244a2a9c1ed1576) (w 0x245c46e880f1d16 0x299606d8cda927f 0x1ff443b8e8b10e5 0x2fcc49f8a6510ce)) (q (w 0x154c4b98abb1cba 0x154e0f6816b08fe 0x21642da82b71039 0x2c846ec83d70776) (w 0x147a548c1b302c2 0x19b471983db1842 0x1b4c38381d112a6 0xadc1dd86cf0da2))) (q (q (w 0x2c1c43985b5103e 0x218c41f886710ee 0x10c0188a4d1522 0x390c06d81610366) (w 0x2aec0b584151a56 0xc609b81ed0aa6 0x198421283eb1225 0xa042e785cd1972)) (q (w 0x11c3c783bb042a 0x44c4b686e90da6 0x1aa435886411622 0x36d46a882d719b2) (w 0x21bc48b885111ba 0x158406d81b302c2 0x85418640438826 0xf5c73a8cb90cd2))))) (q (q (q (q (w 0x2922186c161022e 0xadc53783bb07ce 0xf5e0b085b5103e 0x26641dd82ad1d31) (w 0x39ac08a870512b6 0x21dc1eb8873199a 0x1dd4434883f10ce 0x6cc0b0830d10c6)) (q (w 0x2fcc209804301b6 0x5ac2a98abb0062 0x264c735403183da 0x23944948817190e) (w 0x5844aa404381b6 0x25d40f641158366 0x344c0f6430d8062 0x45448b43d78062))) (q (q (w 0x105438988dd101e 0xf5c55d81ed02d6 0x204a1edc1ed0062 0x215228fc7fb1aee) (w 0x7444a98c1f1cd6 0x36c28f8c870cd6 0x205c16c8e288a3f 0x3b843fd455390b2)) (q (w 0x6cc08a85528cd3 0x370c60f455381b6 0x239442482bb0cd7 0x1acc44a86690aa6) (w 0x36c0d981611576 0xc40f6860302d6 0xf5c1ed8469061a 0x203c5068df087af)))) (q (q (q (w 0x155430884db10a2 0x2fcc70143db82c2 0x36c0d9847f07b6 0xc4689830d02d6) (w 0x28e21edc1ed1576 0x184c2b9830f1882 0xba22a9c5af0a8e 0x212415d820705b2)) (q (w 0x10c28f880711c2 0x104c35988950aa6 0x344c55d83db0942 0x584018830d07ae) (w 0x180c0b580db0366 0xc60f6896703da 0x2304478871f10e1 0x454490404380a2))) (q (q (w 0xc40b588df1022 0x2ba40f642e98bc2 0x10c46f42e985d2 0x6cc0b08ae910a6) (w 0xc40f6816b01b6 0x7b448f896705d2 0x299448840438062 0x10c0cec19d10e2)) (q (w 0x38aa021c16b0062 0x198441984250b6a 0xa042e682b70b9e 0x1b4c023878f0776) (w 0x2c44089896d0dd2 0x336435486b10c82 0x24847368db505ae 0x584429887111be))))))) (q (q (q (q (q (q (w 0x2ba42b080db0366 0x5ac25082e912ce 0x10e021803103da 0xc4021819d02d5) (w 0x11e0f689750087 0x5844298d950cd5 0x11c68986b3112a 0x5ac0d980310086)) (q (w 0x1832018c1ed0c06 0x14246b440439342 0x2fcc49c40478b66 0x7fc6fe416b8062) (w 0x11fc4748da913c6 0x159a0f6c0311036 0xc457242e992fe 0x21ec27789b2861b))) (q (q (w 0x1fdc08a8a6511d2 0x24e4186881b0a2a 0x5ac48d84c1126e 0x1e0443d41158062) (w 0x246c08a885d1bb2 0x5ae018816102d6 0x21740b58abb03d9 0xc449b8939022a)) (q (w 0x259208ac031124a 0x382458d89250366 0x36e401881150c06 0x254c4ee8af682d7) (w 0x7b62c9860d0e92 0xc408a8aa502d5 0x584084893682d7 0x5ac40d8115099a)))) (q (q (q (w 0xc408a8aa50062 0x5844b5896482d7 0x5ac42e8925099a 0xc45528031022a) (w 0x14a42594031822a 0x107c59c411588ee 0xc36070850482d7 0xf5e0188edd1bf1)) (q (w 0x214a1edc51510a5 0xc44b985058d3a 0xdc4759451f87ae 0x1fb40188e0d0aa7) (w 0xc428f83731c1a 0x3a5c0c282fc8a3f 0xf6c0c2c50f1472 0x14b62968b3a87b7))) (q (q (w 0xf6c44a836715ad 0xf6e018850f0a2a 0x143c1ed837115ad 0x2da1edc0310a2a) (w 0x9dc22b82fd0046 0x7c4517826904f2 0x140462a83611bb6 0x77428c844709fa)) (q (w 0x8e1d484a117e6 0x1d142658a65127d 0xe9c2a08e6508fa 0xf5c1ed8ec90046) (w 0xed423f80310a3e 0x13dc30841dd826e 0xed409b802303ba 0x3b241ed851f08fe))))) (q (q (q (q (w 0x6743f6402387ae 0xe9c0118ae91576 0x14141ed83d71d92 0x382c3f640238062) (w 0x22541b38369033b 0x1fb20eec3db0062 0x77401183731c1a 0x189a011c03107b6)) (q (w 0x7761d4835d0532 0x11841838c970df1 0x269c61886f707e2 0x1d1c4b685fb1dd2) (w 0x176c3a489dd12a6 0x7c6758874f0d06 0x9a6306897715e9 0x4440f1801b0c69))) (q (q (w 0x1e3c4fb80bb0226 0x214c07086571612 0x58423f813711e2 0x7c205dc4cd186a) (w 0x143c51f41f18b1a 0x14542a9885284ef 0x1fca0c2c031030a 0x318213ccbc506ea)) (q (w 0x1dec243811308d6 0x20b406d8e750b42 0x16cc75642998faa 0x277414c43d785fa) (w 0x1d4c3a4864712a6 0x375c15b82ad057e 0x9e42c683d713aa 0x396c3a285090bf6)))) (q (q (q (w 0x58423f81370a82 0x61401184cd0062 0xa664c0895084f3 0xa621ebc2791241) (w 0x20cc3148375056e 0x8e214cc1610062 0x13e4208824d03de 0x11dc08a81dd0972)) (q (w 0x24444cb852918aa 0x5340878117007e 0x1d4c2d986471cea 0x1fb443888111d62) (w 0x13345ac862908fe 0xa6417e80cb02c2 0x180c0c2827907ae 0x53615181370046))) (q (q (w 0x2694758893d0c1d 0xa640a683c30da6 0x58413c83d70c52 0x5360c28023099a) (w 0x7761ba83710fad 0x7be0ee867d1039 0x7bc34e837314cd 0x9e60a681850062)) (q (w 0x53442c83730fe5 0x1f6214cc031030a 0x26643a3896d0176 0x39cc3a489530c8e) (w 0x1d4c4ad83c3055a 0x18a40b084cd162a 0x2ec1b988528177 0xc40a682790532)))))) (q (q (q (q (q (w 0x7c205dc1850046 0x1f7c26687f3129e 0x7c43f9414d8eca 0x1fbc0a687d701c2) (w 0x1f7c3b287d90a82 0x6dc1dc83b710d6 0x61405d81b3035e 0x8c266803102c2)) (q (w 0xd9442940238d66 0x40a05dc515111a 0x1454446879706ce 0xc405d80230062) (w 0x16cc44340bb8046 0x2ea462d83690a12 0x22341b487ec8207 0x8c05d81030062))) (q (q (w 0x2ee22e80238062 0x1fdc1ba80471079 0x249401180310176 0x8446a740238046) (w 0xefc4b787bc8063 0x2ee75a895c808f 0x36b20a6c1e30425 0x5e462c4161841a)) (q (w 0x333c48841858046 0x61628b818483e3 0x20ca13ccccf10e1 0x243214cc82f199e) (w 0x20421dbc0231c6e 0x17b42b543b9999e 0x1c2c35f865f0616 0x24421ebc5ff0e1e)))) (q (q (q (w 0x1fb21edc90509aa 0x2c0222ec7e9199e 0x1172235c8951752 0xedc0c2845d8046) (w 0x8c70e8c0c88fb 0x324455d88da89ef 0x213c06c80bb098a 0x21b4481837512e6)) (q (w 0x6cc0118137105e 0x36405d44f989ee 0x6cc25d84e510a6 0x9e427b81f10c22) (w 0x11f427c897303de 0x20320f8c185076e 0x14b213cc0231c3a 0x1444764850d0756))) (q (q (w 0x205c15b846b08fb 0x1fe40d98279101e 0x203440c87fd0fa6 0x6160c2802303e2) (w 0xedc0c28d131019 0x344c0c241f18046 0xedc0f883b9076e 0x7c606c895c830b)) (q (w 0x18ca13cc6ab12b9 0x1ac0c141e583ca 0x1e242848904876f 0x8c235c5b30773) (w 0x13e62d98e8289ef 0x26f227bc18509ee 0x4ec6d045058bee 0x22fa023c047077e))))) (q (q (q (q (w 0x11e023813d0286 0x130c2fb804315e5 0x52e0c5814a827b 0x159a28cc2070489) (w 0x147e2fc84090b0e 0x3a6a296c1d71249 0xdfc6344541855e 0x208c10188008aa7)) (q (w 0x35c40ad456b9152 0x1de11380768b9b 0x34022e7c2b31d71 0x11a452584a50232) (w 0x27b473545e1897e 0x26946fd86088c6b 0x16da32bc5910e42 0x16343044661888e))) (q (q (w 0x2dca335c0510cd3 0x8c3e8466d899e 0x3154744467d921e 0x14745fb469d8b5e) (w 0x15ec512451d864e 0x121c2f58dfe8d57 0xbaa37bc95313ba 0x1be616c820d06d6)) (q (w 0x3972389c1650c65 0x1c7e3088be709ca 0x7ca3a2c18b13c9 0x34bc48141f384d6) (w 0xd74761862084d7 0x1b6e36d86fa8f03 0x26aa443ccc3114d 0x156a49ec2bd0556)))) (q (q (q (w 0x14fc5ff8a7d083e 0x25843218597040e 0x34a220fcafb0d5e 0x37146bc830b051e) (w 0x25c45fe493f8436 0x2556028853f0afe 0x37420b6c58b02d9 0x18324b2c2df0716)) (q (w 0x260c57d49678b2a 0x18424b7c5fb0b2a 0x2282248c5470922 0x37cc53e49718b66) (w 0x25de29f83eb0b2e 0x310c4bfc1ff047d 0xaf412149819046 0x7c1738d189327))) (q (q (w 0x88e11e82229343 0x8f613a844d0ab9 0x176a226c6290cd5 0xadc314860f0e96) (w 0x278e2c68eda93ab 0x21424f2c37117b9 0x3a3a4f6c0510bf2 0x14c43114a0d822e)) (q (w 0x28966a386208a63 0xc2c183818f023d 0x18a41b28ca4823f 0x302251fc2d900a2) (w 0x7541c94a49977a 0x12d2526c3d5079a 0x88a091c4790246 0x192c04484090d16))))))))) (q (q (q (q (q (q (q (q (w 0xa2c4ec801b013a 0xbbc0a481471b4a 0x191c6c9830b1672 0x1c144b687071332) (w 0x38416b80510dfa 0x280c48f401b822e 0xa4202408996e2 0x27ec4e6815a8053)) (q (w 0x135c1978129014e 0x18c12744b580c6 0x273625f89ac89af 0x1ef2532c0cd1cf9) (w 0x144448f4a6786fa 0x2a465d78bb094fb 0x2bc404b807904d9 0x9b64a4885680f3))) (q (q (w 0xcbc0908a7119d9 0x2bde7408cec95cb 0x3412582c32f044e 0x29043e54b11864a) (w 0x29f448488ab0046 0x1660948058962b 0x3f458dc4050865 0x2c5661d8b14963b)) (q (w 0xf541e7839b13bd 0x2340568d6a9643 0x183437b874896b3 0x198a37bc4cd01b6) (w 0x2f225b9c5090b66 0x2b3a5d8c2b3153a 0x287429846358c6a 0x1e7c0ec8b430a76)))) (q (q (q (w 0xe5c51645318a4a 0x44c0d581469793 0x36940c6894497e7 0x1d1c383896d028e) (w 0x251608987530c8e 0x14245fbc5af0cc5 0x144437b89089803 0xcdc3e5892f0b36)) (q (w 0x24c458a88750bf6 0x300449382030672 0xcd440a8b73106e 0x14543f846f785ee) (w 0x1bde48f86f71813 0x247a606c9691bc9 0x9b440a4c1f9802 0x1d4c4ad83bd0576))) (q (q (w 0xdfc17286291bae 0x1bdc4558b1510ea 0x249c28a8103125e 0x242401187cb183e) (w 0x22ac448891f14fa 0x330c48f41038dee 0x24c448480230f96 0x29f437b88ab0206)) (q (w 0x9b607e82fc8207 0x30042848e950cc5 0x40e48f81030a2a 0x94a331c2270495) (w 0x287428346f780ae 0x20561a08a4c8a0f 0xbca58ac4e11681 0x8607484890042))))) (q (q (q (q (w 0x27aa244c1ff14f5 0x33b20a9ce4702a6 0xe441ae4b4180ba 0x25041068bd09863) (w 0x30d6056815497a3 0x18b2620c39716e9 0x391a316c987041a 0x2b2a1e5c3cb0cee)) (q (w 0x245462dc4690036 0x24cc5f388751a56 0x1e7420a88e30996 0x215c48f87cb11ea) (w 0x2aec48f48f58206 0x333c48448f591ea 0x23d648f88f518c3 0x23d4455802318c1))) (q (q (w 0x247a47ac7cb123e 0x30044a04c6196e6 0x1440e887490c1a 0x24c4266810310ae) (w 0x300648f87cb11ea 0x3846308bd1106d 0x215c60f8927099a 0x23d44988c010206)) (q (w 0x318441b47cb8f96 0x2f4653e890891eb 0x2b0c49847cb8f96 0x30063e5891f1587) (w 0x1be2630c44719b9 0x14449389411426 0x31845fb810310ae 0x247c49786291266)))) (q (q (q (w 0x2246600889111ea 0x215c54080e71811 0x28ba5fbc91f0206 0x245451685251686) (w 0x1e7c26484bf11c6 0x97a600c91f0f96 0x188c333851b023a 0xe9c0c58637122a)) (q (w 0x21d449d802100b2 0xb744ad899912a6 0x1d4c3a482d705b6 0x30045f0860b17ee) (w 0x23243ce892f0c52 0x4dc499889100a2 0x215c1b889090f96 0x247c561891f0206))) (q (q (w 0xc0a02cca7d0f96 0xdc4269856d153e 0x26644ee862c8607 0x20da31bc7530e92) (w 0x16648f805916e6 0x199e007850306bd 0x188c3338b2d06b9 0x1a342df46678c42)) (q (w 0xf3c16783928d1b 0x32921c9c341149a 0x360c498479d80a2 0x21d61068634906f) (w 0x238a448c4c91715 0x1444998531171e 0x215c10680591156 0x1f2c48f84dd0206)))))) (q (q (q (q (q (w 0x14c65e88c1f124e 0x29f4484894115b9 0x20dc2988915183e 0x247c3e580591156) (w 0x1fc428a891e80b3 0x16453e890901ce 0x16647a810310ae 0xe45978e4d0f55)) (q (w 0x24c048808b0076 0x149471f41038eee 0x1ddc1908d4c8a63 0x1fc65c6879a8f97) (w 0x2c388839d1711 0x1ddc41bc00d0006 0x22ae731873e90af 0x34001800b10ae))) (q (q (w 0x1e9c667879690af 0xe7418a485790ae 0x3a94011877f065a 0xec0068039156e) (w 0x7442cd89ca9193 0xdb407382ed0ed6 0xb64194832b118e 0x2e14516871b00a2)) (q (w 0x1f2c1ce85150ee6 0x23243d386290efe 0x215c39a81030eee 0x34001800b0e22) (w 0xc005875b0f46 0x332c4dd47cb801a 0x24404587971192 0x215e3d387770126)))) (q (q (q (w 0x2440118ccf1375 0x3a943ad808b0126 0x1ddc3d388570666 0xc00587110e7e) (w 0x16d43784857801a 0x3a4c54688c78f36 0x1e5a464c7531332 0x232430548e38a22)) (q (w 0x14400680030016 0x12fc29887929193 0xcbc3b9876b1192 0x1cd40118763193a) (w 0xec01c879711c6 0x1f2c0818777007a 0xc00587110e7e 0xe418d8857001a))) (q (q (w 0x1ddc41b87770076 0x2c001875a8207 0x14943d54531801a 0x12fc3c98797096e) (w 0xe400588e30e6a 0x12ec01e800d0006 0x1eae16b879c8eef 0xd423e5c58d0bb1)) (q (w 0x2bd4185828b0436 0x2e4a1a8c1170bf6 0x111459d48378096 0x34001800b0e22) (w 0x1e1404f8240888b 0x11a425c879290af 0x12e601e803908ce 0x1d244a9894f1c59))))) (q (q (q (q (w 0x40c2fd87770c16 0x1c4429284449193 0x1e4c00680030016 0x23264648531088b) (w 0x24446488e31375 0x29ca464c08b0126 0x1cfa471c0910016 0x55c0d481d91ada)) (q (w 0x1d8c54084e70196 0xe40058c2f06da 0x14c401b800d0006 0x1d4c4cc895b05ae) (w 0x1ddc46487730c16 0x1c6a39fc1030bf6 0x26dc39f88f58a26 0x14c4001800b001a))) (q (q (w 0x242628a85308e7f 0x354248ac189077d 0x242438d891f86da 0x2c4db873f0e6a) (w 0x1d4c4cc800d0006 0x1ddc46487730c16 0x276a39fc1030bf6 0x3644dd876309ce)) (q (w 0x22c01b803901ce 0x249e06580930122 0x1ddc16b8a8111ea 0x14c446487730206) (w 0x1dfc001800b001a 0x2d6c4c488c691eb 0x1d8c0aa83410ed6 0x74c47a87351cda)))) (q (q (q (w 0x2a0406589270e36 0x3400180390016 0x266416b8531006e 0x23243b9860b0ea6) (w 0x1dfc08185fb0eee 0x1dac164824c918f 0x1bc42da879b12de 0x242438d892706ee)) (q (w 0xc005877f118e 0x14c401d8037001a 0x40c3bb88c90ee6 0xdf4471835e8f37) (w 0x55c4ad81a9077e 0x1d8c27380370072 0x26646a889bb01b2 0x22c04980910ea6))) (q (q (w 0x2a0406585fb0c16 0x2c006871b06e6 0x1ddc16b879b0006 0x1cfc08188c90ee6) (w 0x284201bc9090a62 0xbd2045c1ff0b12 0x32c06d8763066e 0x34484871b15ba)) (q (w 0x1122048c0030016 0xc005875b0a12 0x2442224093801a 0x16043cb85110e6a) (w 0x2c3888e6100b2 0xf401d800d0006 0x2e6a048c7a30126 0x26dc25c84b706da))))))) (q (q (q (q (q (q (w 0x27a43c98bc90a4a 0x2443b982d7124e 0x1c4473080590b02 0xf401d80390f46) (w 0x24c484871b0206 0xc3cb85110e6a 0xdc455800d0016 0xde001800b001a)) (q (w 0xb5c4c3820d1b11 0xdc30887a68073 0x2461cb86208077 0x8ec6978bab0f3d) (w 0x106408182ff007a 0xce43b587730fe2 0x1dfc01b87a70686 0x2c00187350046))) (q (q (w 0x158420a403d801a 0x40e2b084168127 0x16220ac54700b1 0x15844a044178a9a) (w 0x11262b78058888b 0x16225cc57300b1 0x15d402c45318ae2 0x15362bb80588a8f)) (q (w 0x171a11cc5610471 0x158411b456f8ac2 0x8be1178058846f 0x1622a7c54f00b1) (w 0x104402c45718b82 0x8c611880588823 0x162114c22900b1 0x8cc02c422d845a)))) (q (q (q (w 0x15ce50180588467 0x1622bac9d300b1 0x2c9402c457794c6 0x171e59b80588b83) (w 0x16238dcaa300b1 0x320c02c473f98f2 0x1dae64580588ec7 0x33a2353c6a700b1)) (q (w 0x15846ac47738ac2 0x10b621680588eef 0x1623bfca6100b1 0x28d402c47939656) (w 0x1d663ac80588f2f 0x1623cdc5611b1d 0x2db402c406580ca 0x1e8e58180588f3f))) (q (q (w 0x16207ac0f500b1 0x32ec02c47f194de 0x231e73080589157 0x162302c60500b1) (w 0x158471048c996de 0xe961d2805891c7 0x16247acbdf00b1 0x2b8402c49099c0e)) (q (w 0x24be4d18058924f 0x162498c5611cb1 0x33cc02c45c58b8a 0x250660c80589267) (w 0x1624b7cbe900b1 0x359402c49a39756 0x26ee6b78058936f 0x392a4e9ce0100b1))))) (q (q (q (q (w 0x359c02c49db8ac2 0x28d674680589407 0x3302099c13300b1 0x15845fc4a618ac2) (w 0x1e062b0878094c7 0x16228ec5610a39 0x1c7c02c44918922 0x15862b08ec280b3)) (q (w 0x184a01bc0370f4d 0x1b3426d8731007a 0x13cc3ab84e509de 0x3400580030076) (w 0xc006875b006e 0x2e61580038016 0x26841c082a70779 0x7ec4ad8a81184a))) (q (q (w 0x182c3a9899905d6 0x3616c836b00a2 0x14400682b51465 0x2a440a4400d86d6) (w 0x1a5c3238c470096 0xee1bb8dca806f 0x183201ec40b186d 0x2d0c50e42b5899a)) (q (w 0x1c7e0018525145a 0x2aa23d3c203171d 0x1bfc47c49a18986 0x1bfe456839716ea) (w 0x287a04bc003012d 0xc4c24a1f8006 0x66e001819a930b 0x2862232c00308c9)))) (q (q (q (w 0xc50e4a198006 0x28be0018a2e943b 0x2d32519c0031689 0xc1ad4a6f8006) (w 0xf8e00183e286b7 0xf7a1f2c00307c9 0xc57843df8006 0x29f60018c0494e7)) (q (w 0x301a548c00318e5 0xc0df4a9f8006 0x2a8e0018ce6837f 0x277a0cac0030329) (w 0xc3ac49df8006 0x1a600180688eb3 0x391a55bc0031a89 0xc2e24ac38006))) (q (q (w 0x178e00185e28b8b 0x2932059c0030165 0xc34e4a4d8006 0x29b60018a6c8d3b) (w 0x141a03cc00300f1 0xc40a45078006 0x54e0018152902b 0xe4a1e5c0030795)) (q (w 0xc59043938006 0x2b8637f88928007 0x2482578c50111f1 0x28ac6f54af58a22) (w 0x245a581c00f04ca 0x2c8620384111b36 0xa146df80450c79 0x102c39486430dc6)))))) (q (q (q (q (q (w 0x45c08986a90d5e 0x22ec4fb8bff16ae 0x14fc16b805101c2 0x25845fe46e38436) (w 0xa0c04f8dc6964b 0x2d9c0c78a7f1b7e 0x86c16b80510616 0x27c6ce8690813f)) (q (w 0x2de447b87a10d76 0x205c3cd82e50aaa 0x2c9640b8b2501d2 0x63c1418b99023d) (w 0x1a5c5b38b7b14fe 0x1c74393896d0e52 0xfac4bb855b0092 0x14fc16b8051185a))) (q (q (w 0x1e8406a8b250436 0xb942aa8b7911ee 0x27a024c8170f36 0x25b43218961182a) (w 0x27dc20f86a90d5e 0x2de447b87a10092 0x1e6c29f82e50aaa 0x2e343714049902e)) (q (w 0x23dc3d0879b0092 0xb942aa8b79102e 0x1c1c39484348093 0x2ce43758ad4823f) (w 0x24da20fc4090bfa 0xd1c45687cd09ee 0x10d611d86030686 0x190c65e8ceb11bd)))) (q (q (q (w 0x3640ff803b0d5e 0x180c4538921030a 0x145c3f68aef0f8e 0x1b8e49284f91066) (w 0x13e437183970ccd 0x237a371c9250a2e 0x7fc159803b19a6 0x248469a881119d6)) (q (w 0x1f1c28b87ed01b2 0x248467088de8dd7 0x1a440e88df48f37 0xb6446f892117ae) (w 0x61467581ff055e 0x180c41986eb114e 0x2bbc37186b50f8e 0x16d448e4185924a))) (q (q (w 0x61627c81848dc7 0x21c2375c36b081d 0x324462d897797ce 0x24143ca88f11222) (w 0x2bbe0c287c7114e 0x1e6a4bbc977114d 0x27dc357864315d2 0x1e6e070881103fe)) (q (w 0x385a592cd35114d 0x1e6c41985b515d2 0x1f1c5778977164a 0x229c1a28185120a) (w 0xd1c636876a8f37 0x184c6c584f50666 0x35ea27ac4150c22 0x7fc1b88b470d2a))))) (q (q (q (q (w 0x293c35988948d2b 0x25de19986128ed7 0xccc43886951241 0x13d471188110c26) (w 0x2bbe48280230f8e 0x24845678acd11bd 0x1abc4b080230f8e 0x1dac4384b25841a)) (q (w 0x24943018b2502c2 0x2bbc48e820d06e2 0x1dae0c289050f36 0x237c1f585970ab9) (w 0x41c3578961159a 0x1b8c01187c7040e 0x3acc3f68e231022 0x8c3e3876b1066))) (q (q (w 0x6160c289050f36 0x361a051c9150145 0x1e741c785ed0b7a 0x39c6a881b5147e) (w 0x26643a387290b02 0xadc1e2893b0316 0x1444de875312b6 0x49404b476b86e2)) (q (w 0x8bc26b479b837a 0x18b2577c32f122b 0xcbc493462d86e2 0xfec114875a964b) (w 0x1cfc3d185750246 0x241425d84bf16ca 0xacc4bf4b2b91be 0x143c620899692ff)))) (q (q (q (w 0x21c44fb80e70fda 0xa8c53f434b8696 0x1fb2596c3d11192 0xbbc41980e704ee) (w 0xd2c44682d9151a 0xdac56b4b2f9332 0xb5c1a582eb111a 0x15321a5c44710e2)) (q (w 0x105c2b8873f042a 0x2cb41be8483060e 0x1aa4357896d0c86 0x12fc26480510696) (w 0x2884762887105ae 0x1d4c30683b5147a 0x166c48287c7165e 0x172c6bc434b80a2))) (q (q (w 0x18742a6448394fe 0x43c044879f0be6 0xdf418387bd042a 0xb5c5b884bb00a2) (w 0x2244cf86228113 0x182439784830e7e 0x342c354896d16ca 0x39c4fb86af0c86)) (q (w 0x183426484bf0fda 0x241459780510ea6 0x86c2ba40898b36 0x16d4419897f042a) (w 0x1abc3218089123a 0xd2c3f680e713ee 0x18345b88b6510e2 0x166c3e38b2f0ea6)))))))) (q (q (q (q (q (q (q (w 0x2d946a0890500a2 0x249459787530c1a 0x166c3e3890500a2 0x2472044c1851246) (w 0xd2e10381ff081e 0xfc404f40898112 0x2260448920881f 0x2232241c37717b9)) (q (w 0x5422e5c36d149a 0xd0456189eb0456 0x27ae1ce892482a3 0x5461a0815107a6) (w 0xc1c10a8e811439 0x28f61a0805106fa 0x237c0318a3b0c41 0xf4c561842d1556))) (q (q (w 0x25b43a48925147a 0x21c46a886a903a2 0x22342e582d902a2 0x24140e588150fda) (w 0x24920a8c9230682 0x70c1678341143e 0x224408815113be 0x652044c1850f8e)) (q (w 0x29dc0018cc50522 0x282a0a8c39106ba 0x24940caca57034a 0xf320d2c32913be) (w 0x24941ce81a50652 0x70e5dd86a8834b 0x18c4283864d0b91 0x7f408b81111222)))) (q (q (q (w 0x32c458481471d4e 0x191c4a989dd13ee 0xad43a987491332 0x20cc2da891d0b1a) (w 0x6a40df87ed06ee 0x1443ca88c107a2 0x6fe16b84cd01c2 0x160431188c9133d)) (q (w 0x70c3a48911056a 0x170c4cb41c383a2 0x14ac29489df037e 0x257411d86210c46) (w 0x38402882d70386 0x244400d8c7c837f 0x3843ca88f1037e 0x1844e941bf899a))) (q (q (w 0xfac74f88df00f2 0x25b44cc830d1962 0xad43a387530e92 0x20cc3f6891d0b1a) (w 0x23c41b5836d0dd6 0xb5c26680511182 0x1e6446809913be 0x163446f85751239)) (q (w 0xad410a85990b02 0x24444b68749060e 0x39b46ec86a903a2 0x28741cf839700f2) (w 0x24940df837d0742 0x24840d2887105ae 0x248c044890500a2 0xe446bf4079830a))))) (q (q (q (q (w 0x2a3401d888d0fda 0x16d42d78833132e 0x20420dfcd23123a 0x6fa0e1c0790696) (w 0x166c15a87531332 0x133407080511242 0x6144918089120a 0xad20dfc0791022)) (q (w 0x1442cd81c3141e 0x248c044890501c2 0x21c403c8811030a 0x2cd203cc921037e) (w 0x6fe49080898c52 0x265a0e1c8a700a2 0x211c6ad8d7f0b5a 0x21c444687ed074e))) (q (q (w 0x26644fb8b0f020e 0x61449181c30ea6 0x241403c88a7124a 0x30f462441c38696) (w 0x1d3c34b89dd0d06 0x6fc39187530e92 0x23044908a231b2a 0x2564103823b0f2a)) (q (w 0x1444538923123a 0x3543f68d1d0476 0x6140e180e901ce 0x19a206ac079120a) (w 0x1d240e1c9211446 0x3acc02886f903a2 0x288c1be89ce8523 0x28844388b751242)))) (q (q (q (w 0x223413b88330d66 0x248c68e891d0522 0x1e44538925030a 0x9de48280e70fda) (w 0x21c444683a71561 0x1fb2148c2d705b2 0x229c1b983711d66 0x1324595430d80f2)) (q (w 0x70c4de860b123a 0x8c3e389211446 0xbb40e88749120a 0x249401187c70522) (w 0x8ba148c90500a2 0xfa41d18d5b14c6 0xb8416c832f111a 0xa445b28a231502))) (q (q (w 0x3544088277061a 0x229c01187c7124a 0x614491890500f2 0xadc609893a80f3) (w 0x9de2868ad681ab 0x256c2c0892501aa 0x26f43a786830ea6 0x248c51180511242)) (q (w 0xe0c0d683be8523 0x78c0f3856485c3 0x232449241e78b72 0x16642bb88de861b) (w 0x24840e18609123a 0x15dc48e434b9446 0x3542cc858d11be 0x1d3c4ad8683124a)))))) (q (q (q (q (q (w 0x13e4419834b0ea6 0x248c511892100a2 0x35603c81850522 0x354c1c082850779) (w 0x1ca44ad899905c2 0x14430487470ea6 0x284c4f242858a7e 0xbaa148c0510af6)) (q (w 0x29a1a5c2d906da 0x1e2053c4b50126 0x261c762438389f2 0x18343a9899905ae) (w 0xe6450c44b580a2 0x2862295cac303aa 0x14ac0af805d14de 0x123e1a0848f092e))) (q (q (w 0x3c407f89af0eb5 0x123e2478e83093e 0x277c092807502a9 0x126c0a989eb07a6) (w 0x248203ac341091e 0x13ac25a88df0b32 0xe448e41538976 0x1d4438848f8b5e)) (q (w 0x3a0c28b87ed06ee 0x9a186ce83061a 0xb3c0ea87a308ae 0x24942b88a1d1aae) (w 0x1d443881530682 0x3a0c28b87ed06ee 0x21c42478833061a 0x145c3f6837700ea)))) (q (q (q (w 0x20cc45389231d06 0x20cc2478922804f 0xe6411582a080eb 0xc0cb8ac313be) (w 0x16bc2d285a91aaa 0x127424c84950682 0xddc7284153914e 0x54c43880750543)) (q (w 0x261a03ac0271066 0x157439389990542 0x3b1416b820d0b1a 0x92a0a9c92107ce) (w 0x21c42e2824b845e 0x20cc491807502a6 0x265c01388a70682 0x1d61508988804f))) (q (q (w 0x18aa0a9c69103a2 0x350c0c7863d0ebe 0x25b43a48a830616 0xa9403a86a903a2) (w 0x54c4bf823f0562 0x1e5447885890436 0x248c06a807900a2 0xe0c41981ff030a)) (q (w 0x1694298415385ae 0x85474182a1882e 0x1abc321859b12fe 0x248441989231022) (w 0xe0c013881102a6 0x1d40c2807901aa 0x9c408887105ae 0x20cc0c2807901aa))))) (q (q (q (q (w 0x35f474140758706 0x54e546888d0722 0x25fc10a88ed1249 0x166c0a986af0c86) (w 0x248c01388111066 0x1d449088a70656 0xe0c06a8079030a 0x11c45128e82804f)) (q (w 0x1d2430689251186 0x1442cd815303a2 0x248449188a713d6 0x54e203856280eb) (w 0x20420a8c32902a1 0x20cc4538075034a 0x123c39f871a80eb 0x1f1c26784c71d06))) (q (q (w 0x163464f891c834b 0x7443a481a50c1a 0x1fb41bb80d912ba 0x24943e380510a2e) (w 0x1d443889231242 0x3541c18833004e 0x1e4286818500f2 0x9c56d8852804f)) (q (w 0x24142d78d9880eb 0x1d445387c70046 0x21ac1ba8ae680f3 0x6164c680d58fda) (w 0x2414013898d10a5 0x1d445387c70046 0x16e4117877e834b 0x375c72985f710e2)))) (q (q (q (w 0x1b544d286830386 0x22cc46183c50da6 0x1fb443580d506ea 0x18a43e382b7034a) (w 0x24742c68075114e 0x241203cc92100f2 0x20cc06ac02309f2 0x1f1c03a88a700f2)) (q (w 0x20cc06a87c680eb 0x9c4a4885280f3 0x89c6f6407580ea 0x6964b48dd681ab) (w 0x18a46f286570da5 0x1d440889210387 0x8c0828904859f 0x4161da87c7069e))) (q (q (w 0xbfc08280f905f9 0x9c429860300ea 0xc3668585b6820b 0x214c186850d1ccd) (w 0x22342aa826f004e 0x19c2082c105059e 0x2412167c7ed10d6 0x373c4c687c70046)) (q (w 0x3a0a186c02710a6 0xd3e2388d431266 0x36ec3698911134a 0x1d440882af059e) (w 0x21c418687ed06ea 0x288c0118905020a 0x1a5c55f8a9a859f 0xabc304875312b6))))))) (q (q (q (q (q (q (w 0xb3c58887c68707 0x414438802710a6 0x1c1c2ef8c9c88af 0x18343c28747042a) (w 0x1f1a247c5f9097e 0x9c42982cf1b92 0x60224ac10510e2 0xdf44468b651446)) (q (w 0x327418b83e90252 0x6063e38325042a 0xeec3a181a91629 0x2b041be83ad075e) (w 0x1a4c5b28b710da6 0xabc0c0823f0f0a 0xc941ba82030b2a 0x24420c0c9050f8e))) (q (q (w 0x17dc2fc89410252 0x3f4077875b0302 0x1f1c1928457092a 0x249418687ed059e) (w 0x9c429810510e2 0x2a082c0751022 0x1832005c9411aea 0x29043e341819392)) (q (w 0x9c42989050046 0x9c17b8852859f 0x248460681be861b 0x11e434e44578bf6) (w 0x126620a84958bea 0x12640638a7506c1 0x105422b888d0bea 0x41448e80751022)))) (q (q (q (w 0xbf2063c2cf10e2 0x241448882cf93e2 0x1d440880c70b12 0xbf2063c02710a6) (w 0x152c136875b01de 0x9c42980c7092a 0x8c3e38105123a 0x152474140c7920a)) (q (w 0xd864a1826d88e2 0x4dc0c2826d1185 0x24842cd8105123a 0x2044063802710a6) (w 0x32543e3410580ea 0x9c42980c7020a 0x183c1a788c2818f 0x8c4828b971446))) (q (q (w 0x41603a88110f8e 0x4140138c9510a5 0x48c192800a830b 0x12ec20888710252) (w 0x183c6a185fb1222 0x288c0df859b1386 0x4140c289051242 0x9c42980751022)) (q (w 0x9c52088528017 0x6161b48de2820b 0x223413288051605 0x3bc3f6875b030a) (w 0x365451180f901fa 0x21c403a802710a6 0x241401187c7020a 0x48a0dfc0c71066))))) (q (q (q (q (w 0x6fc17e41238822 0x214c005875312b6 0x5fc1de400b804e 0x254c3a9895b0786) (w 0x31c13b417f8e92 0xbf4429400b8016 0x214c64a81bf004e 0xd8448e41bf804e)) (q (w 0x38ec6eb860f120a 0x288c0df86d3134a 0x41443885fb1242 0x204400588df0b3e) (w 0x2e063807900ea 0x169c4928a6b1aad 0x1e6741850d0b4a 0xbda063cc3b10e1))) (q (q (w 0x9c4298105866e 0x24920dfc00b114e 0x33bc1be80791d76 0x311c243891104db) (w 0x23c43f680db15ba 0x191c3a3896d16d6 0xad43a489530ea6 0x214c19088710bf6)) (q (w 0x241400588a7004e 0x6fc3e3859b00f2 0x2f1c00b80751022 0x42a13bc02710a6) (w 0x9dc3ad82fd1c2a 0x6fc03c802710a6 0x1e1213bc833061a 0x308460d8d33127a)))) (q (q (q (w 0x254c4ee8c4717e6 0xad43a987490c8e 0x18fc1f783f10bf6 0x168a1a7c59b01b6) (w 0x235c2dd86ad0512 0x37c3bd81f9189e 0x1e5446088f1069e 0x27743a3896d0e9e)) (q (w 0x1d4c3238bf3188e 0x17ac2f78aff1842 0xad43a48953090e 0x32c371859b0bf6) (w 0x320417e88710fda 0x20cc13b80b91876 0x9c429800b114e 0x1f1c03c890516d6))) (q (q (w 0x9de03a8811037e 0x25941bc826104e1 0x91410c8045176a 0x2a7462885fb0f0a) (w 0x9841018ec484c3 0x2a14319869b0d8a 0x1a5c4a98c51153a 0x1d4c3a4896d0d4a)) (q (w 0x23c42fd82b50e8e 0x9c00587951182 0x1e44828b6b0b36 0x9dc15981bf0f8e) (w 0x16840bc80751022 0x229c063850f132e 0x31e01388530016 0x311c54e826d090d)))))) (q (q (q (q (q (w 0x25b4323869712a6 0xad43a387530e92 0x21c456e85fb1222 0x31c3f68c3b01b6) (w 0x1f1c5b582770566 0x214c478859b037e 0x229c03a8811004e 0x248403c89050016)) (q (w 0x1d66688ace8017 0x214c0058adf1245 0x80c5674079804e 0x6fe19f82f6818f) (w 0x143448280230f8e 0x9c429826f15ae 0x2c4918079114e 0x9b666a80c684c3))) (q (q (w 0xc3213bc23b09ed 0x248c0138853067e 0x25d4438430d8016 0xf6c23e86b51602) (w 0x9dc6ca886b09aa 0x2494130883306ea 0x8c482898d0fda 0x2c491830d0f8e)) (q (w 0x1e4453802710a6 0x2e00589230c22 0x2872013c1251491 0x75472a407983aa) (w 0xfcc36d846083ab 0x11431c42618896 0x28a2186cc530486 0x28c184434f8242)))) (q (q (q (w 0x1d1c3a9896d12b6 0x1443048a7b0f3a 0xcbc1a740a385ae 0xde61d3878086c3) (w 0xf6e16582c3012d 0x81c2c583eb13dd 0x103c4f743f38a7e 0x81c29f83f30afe)) (q (w 0x1abc32186a912da 0xd6c13d43f392fa 0x103e2d9814486b7 0x158a225ccdf1215) (w 0x375222bc45108aa 0x133c55444958986 0x48463288fe8933 0xd0433186f708b2))) (q (q (w 0x49450588fe8937 0x126e1a0849b13be 0x28b446c89a111dd 0x7540af8a1d00c6) (w 0x22141b582ed0196 0x16d40ec882b0726 0x183400588ff0976 0xd0424d886905ae)) (q (w 0x1ca43a3872f1332 0x14447b858108ae 0x2c28888ea83ab 0x160402882b50937) (w 0x12740ea87c0893b 0x160422b87290e8e 0x17520eac8f700a2 0x20242da882b0566))))) (q (q (q (q (w 0x1ce422a844f03aa 0x23dc2c084570e52 0x18a44de41d580a2 0x1ca43a381d5113e) (w 0x14447b858108ae 0x1ca43a389bc83ab 0x754479857b08ae 0x2554404449f80a2)) (q (w 0x18a444f800b1412 0x127441587c1093e 0x277422a84511936 0x115c39487470e56) (w 0x1440ea88f30af6 0x127e1bb898683ab 0xf3a0eac1d511ed 0x76447f839d0656))) (q (q (w 0x20244ef83d4896b 0x11441e7837d1946 0x16040ea85ed08aa 0x149c1d0862289f3) (w 0x21a40ec88ff09f2 0x16d441544f9896a 0x1cbc34b897f0a2f 0xd04404821b0ad2)) (q (w 0x14425a886909f2 0x14fc479845508a2 0x23ca25ac58103aa 0x14543f244f98b6a) (w 0x144c3f2454986ee 0x25745e580d911d6 0x17b427c882b0a92 0x1d4c4cc81d50a7e)))) (q (q (q (w 0x13e625a87c1093a 0xbac532820b0441 0x21c3c385491312 0x15a427c8517116a) (w 0x1d1c3a987291332 0x14425a87c1093a 0x15142f6845508a2 0x16040ea853f11e6)) (q (w 0x1d3c34185d083ab 0x227c31489bd093b 0x113c028858103aa 0x2cf44d041d588aa) (w 0x8c47544b5892a 0x2c0ea88f689f3 0x145e667800a83ab 0x115a2a4c1d511f6))) (q (q (w 0x1c1c39484a50bd6 0x162c21586e50a97 0x114c228844f0096 0x328c1be8ee28aef) (w 0x1f0455e886905ae 0x114444f802311fe 0x162c0ea88fb08aa 0x2a7c415457f91b2)) (q (w 0xbbc10d81ff10d2 0x115c55c85ed0352 0x1ca44cc86470ad2 0x12c21586e50dda) (w 0x15fc6db87c101c2 0x113c02888d90b16 0x75447d845508a2 0x15fe0ea88fb15d2))))))))))) (q (q (q (q (q (q (q (q (q (q (w 0x168e0118acd0f81 0x227c5d28acb0f81 0x11a40ea88fb0b46 0x2944384895311de) (w 0x168e02884530afe 0x21a22d4ca070015 0x15a43e0821b12ee 0x168c46c858b0aee)) (q (w 0x23bc528870b0cbe 0x115422880510afe 0x15fe0ea88fb08a6 0x23ac2bf8e231011) (w 0x168e0ea88fb0a92 0x14fc2be83eb19f5 0x16b622a8451089e 0x1f040118d35113d))) (q (q (w 0x20240ea88fb0b46 0x15262a488eb0afe 0x12ec0ea861111f5 0x13dc47f41d58a92) (w 0x8ec3018343113e 0x152630983470f82 0x23bc47984691645 0x13b427188eb09ea)) (q (w 0x114c228844f0976 0x16743088acd11b2 0x14456688d911ee 0x138e2a4880903aa) (w 0x2a276c4ef0015 0x1b741fa44ef9576 0x33406e82170b2e 0xc2c213842b01c2)))) (q (q (q (w 0x191c35f865b0292 0x45c255870f0e16 0x11442278051098a 0x22d421e878708a6) (w 0x2364025886905ae 0x1f042a4880909de 0x387447740cd89c6 0x336309832d019a)) (q (w 0x2e3447980590015 0x13bc46c80cd11d6 0x202427187c103aa 0x145c47540598a92) (w 0x1f0402c889f0046 0x2f0c306405989c6 0x167c267804b0856 0x23ec264849a819b))) (q (q (w 0x144400540dd80b2 0x4a43de886887eb 0x28b41be83a5021e 0x2fc400581d511fe) (w 0x25b438383f511d6 0x1f0406e860d0e8e 0x113c028859f019a 0x33602c88fb08a2)) (q (w 0x318a06ec4f90f81 0x18a4304874f0d06 0x23ec47b859900a2 0xf9c3f843a580b2) (w 0x1ba421283eb11e6 0x166402882b50ea2 0x1324227845111ee 0xfd4475805911f6))))) (q (q (q (q (w 0x26644ae442783aa 0x2fc4501870f10d2 0x1f9407388f50826 0x132420c80510a2a) (w 0x7641c9888506d6 0x109c3e08a091056 0xfd447580cd1012 0x2c02c88fb11fe)) (q (w 0x10ae1d2889f03aa 0x23cc71383eb179d 0x1f04504882b0856 0xfd447584c9084e) (w 0x23dc2cc83a5113e 0x113c06688090016 0x33602c88fb08a2 0x57c47780cb19c5))) (q (q (w 0xd0427880630e3e 0x23ac47f845308a2 0x24221d2c9850a22 0x1d1c3838a510eb2) (w 0x16341d287c1056a 0x114c028842d11ee 0x23fc02c88fb03aa 0x33446c851111d6)) (q (w 0x2d3c38d8a38874b 0x13c447f81d50822 0x23ac44f80230f82 0x109e06688d90a22) (w 0x26b4215c62911ed 0xe9444f842711de 0x16447d845308a2 0xe9628888eb11e6)))) (q (q (q (w 0x1f04477871f084d 0x23ac1d284cd097e 0x16447d88ff0a22 0x12e21d2c0cd11b2) (w 0xe9400544278822 0x440048458874b 0x16bc28484598026 0xe961d284ab8016)) (q (w 0x1f2a271c5090015 0x104438d45118576 0x27a4477850908b2 0x166c47f85150fca) (w 0x126c1d2880911ee 0x23ec06688d90016 0x2a1d2c1d500b2 0x139400541d383a6))) (q (q (w 0x136e26d800a89cb 0x2a279c4f30015 0x14bc00544e789ce 0x145628a800a8a13) (w 0x2a0e6c1cd0015 0x149400545138a26 0x148e291800a8a4b 0x2a293c5270015)) (q (w 0x118c005452f8a66 0x14ce29a800a88c7 0x2a29ac5390015 0x136400544f189e2) (w 0x137626e800a89b3 0x2a268c4d10015 0x14dc00541d983b2 0x1486290800a8a6f)))))) (q (q (q (q (q (w 0x2a0e3c1c70015 0x76c00541c5838a 0x75e0eb800a83b7 0x3162005c53b0015) (w 0xdc40b0453987ea 0xe194800282c3 0x3452091c4e10245 0x15f409e44e18332)) (q (w 0x14ee2fe89a0827b 0xb822a4c5fd1ba9 0xcc11042e186d2 0x8862c588368067) (w 0x3a8a25ac5fd0969 0x18042f0457f80a2 0x168e2ff893e8b17 0x11622ddc5250c3d))) (q (q (w 0x2d641ea45c589c6 0x36c3e0833714b2 0x17ec47784bf19c6 0x21a428485250a5e) (w 0x1814599861f143a 0x171428a85a51192 0x20c229845111fe 0x10fc21e8087010a)) (q (w 0x212c1fa88eb0882 0x2b7c47d45c9874a 0xe961d2884b0b92 0x18443e084e909f1) (w 0x23ec02c884b13c2 0x273202cc3a5113e 0x1162274c45308a2 0x297420884770e36)))) (q (q (q (w 0x21c042808309d2 0x10ac220843f087a 0x11661d2889f00b2 0x12c41f285290011) (w 0x13a452e84110246 0x20c49985f50b82 0x10fc21e8087010a 0x1f0402c842b0882)) (q (w 0x11641d2889f0046 0x13c447f83f511d6 0xfd447580230f82 0x2e1a02cc3a5113e) (w 0x17ac68f41238a4a 0xfac2128d210dce 0x132425588f30b26 0x114422783f511d6))) (q (q (w 0x34821d2c05911b2 0x11442278d730bd6 0x379c3e043e587d6 0x33442584bb0996) (w 0x8c27a87c08857 0x31743098339113e 0x23dc2ce842b07ca 0x25cc40483f511d6)) (q (w 0x10f404380850106 0x3344258441087e 0x23ea02cc05911b2 0x23da02cc059074a) (w 0x1832066c0590b02 0x126a1d2c0590bfa 0x11442a543e5897e 0xe92215c5fd08a6))))) (q (q (q (q (w 0x3341f2842b0e8e 0x19ca066c05911de 0x11f4256888506fe 0x8c10d88eb07ae) (w 0x227c3e0811709ee 0x26cc30b8de710d2 0x114406688fb0a12 0x754425845308aa)) (q (w 0x23fc02c88ef0bfa 0xe963148b76819b 0x1294383874711ee 0xfd44758469097e) (w 0x1642fe845308a2 0x13cc27280dc87cb 0x19cc1eb84ac81bb 0x1f0408b84f70436))) (q (q (w 0x3744d98de710d2 0x23ec47f862306fa 0x114c22a845107ca 0x1642fe81d51096) (w 0x212c30b889e81bb 0x20221ebc05903aa 0x13b446c857712e6 0x75442583d70976)) (q (w 0x1f021ebc0590bfa 0x212c19c83d70b52 0x37444f805903aa 0x338a1ebc8ef019a) (w 0x25c25f81a316a2 0x2c1fa80b511d6 0xa4c2fe845308a2 0xcdc0ec83cf07aa)))) (q (q (q (w 0x75442580dd113e 0x12ac62e40dd80b2 0x236447585ad03ab 0x37425d84f109ce) (w 0x10f404380850106 0x1642fe8441087e 0x115c29f81d481bb 0x21c04280830b02)) (q (w 0x164220843f087a 0x33f4385865f11ee 0x1f0426383f511d6 0x3341eb88fb01ba) (w 0x23bc2fe845308a2 0x2e042e2405980b2 0x16602c88ff0a4a 0x1dda041c4db0c29))) (q (q (w 0x118c21c40858a4a 0xe842938624810f 0x118c0ed800a819b 0xf4c09389de81bb) (w 0x136403181d902ba 0xa4e0e3809683ab 0xb1c0cd8a630c49 0x66e19a83cd079e)) (q (w 0xf5e3d880231045 0x45c4a285a30291 0x191c3a3872912da 0x270a1f2c0590ea6) (w 0x18a425f846902fe 0x10ae231843282ff 0xacc0ff8cd30075 0x1fa45e587ac887b))))))) (q (q (q (q (q (q (w 0x220c2648180887f 0x11062f782d91112 0xbc60708cd305e1 0x1832227c22f125d) (w 0x27e415a44518992 0x164325445381c2 0xe3e02c838e88ab 0x18e222bc05915f9)) (q (w 0x16432c445980b2 0x126e02c865c88fb 0x110a252c0590c79 0x16436c444380b2) (w 0x12b602c8c268957 0x202a274c0590c5d 0x1644d544f980b2 0x15de02c86ca8a97))) (q (q (w 0x3462039c05900e5 0x164699459d80b2 0x16b602c867a8b47 0x30a22b6c0590ad9) (w 0x1641ee45c580b2 0x172602c8d5287bb 0x38122e5c0591899 0x16435645d180b2)) (q (w 0x178602c87448bbf 0x2ec200dc0590035 0x164006461780b2 0xde02c8036801b) (w 0x27a181c0590605 0x1643b5409f80b2 0xa1602c82848c5f 0x28a186c0590619)))) (q (q (q (w 0x1641f940a380b2 0xfce26d861080b3 0x12f42434639914a 0x2a3c4dd463d88d2) (w 0x2abc3ee463f959a 0x19662d780e70c97 0x192a32dc4ef1139 0x1c1c0b5464b8b5e)) (q (w 0x265408b86a913ae 0xcc44308e6d0036 0x22b43be843d1002 0x196c260837700a2) (w 0x22942da88230cb2 0x5ae421864b07e6 0x86c62181ff194d 0x18fc40088610b0a))) (q (q (w 0x5ac3dc89bf0666 0x22b4301847f0cb2 0x5ae42185b51046 0x228a31fc63308b1) (w 0xf120b5c16b0a2e 0x32fa32cc2bb0c52 0x5de0bb8deb012a 0x43c48d84af1a49)) (q (w 0x10f2257c3191582 0x238c306443d81b2 0x219232ec6030b12 0x4a40558bbd01de) (w 0x2ae56c8325150e 0x57402f8a6f1581 0x198e094832b03b2 0x2aa334c1d713cd))))) (q (q (q (q (w 0x17e442e891b09ba 0x23401340ab80a2 0xc9409489e6804f 0x2ac42e891b03ae) (w 0x240a055c0510bf2 0x136c2094671898e 0x137c3f4467389da 0x184126467b905e)) (q (w 0x1a7629187888d37 0xf42135c26b11b5 0x136c13546ad83a6 0xac422b426b89da) (w 0x5b45d78201054a 0x1ad610d804b0442 0x1b2e0e381db012d 0x12c236cc97510d9))) (q (q (w 0x28741e646db8a4a 0x1b760e381db14e6 0xebc371c5270c45 0x243c2dc85ba8dcb) (w 0x240c36a86831ca6 0x16340d98dbb078a 0x240a36ac3670c52 0x35842fc837d1d42)) (q (w 0x21b436983250706 0x203410181c30cae 0x20bc36a87c31292 0x18a4483858d08d6) (w 0x11ac451844b0a72 0x66c40641c39216 0x20bc1dc88c91932 0x108c130438388d6)))) (q (q (q (w 0x15742ed8b5d003a 0x108e10182b3048a 0xf3c36ac1c713bd 0x108a373c335079a) (w 0x1d2439d869713ba 0x21b2211c6570ea6 0xee41c185a513e6 0x108c30446eb921e)) (q (w 0x5a42ef44238b1a 0x192438e416582ca 0x179430d8bfb0a96 0x96412b8165148e) (w 0x9d4138807100de 0xb7c10186c30d42 0x46c2e2407186de 0x914184855d003a))) (q (q (w 0x1c434986b90e42 0x169430f85251206 0x17ec1dc85390b42 0x2874436809905be) (w 0x1e3445c890f073a 0x80c375837d0b1a 0x70c235882f0566 0xa038c9071216)) (q (w 0xf520b2ca6f03b6 0xe8450e89df03b6 0x203419a890f04b3 0x241c0e186eb00e2) (w 0x85458540719216 0x83c130841b17b2 0x1a0c5d185570bb6 0x1d243a7872913ba)))))) (q (q (q (q (q (w 0x17dc04c858d0e8e 0xde451a41c38a7e 0x1c4444890f074e 0x9866ad890e841f) (w 0x195c39d85d30b72 0x112c314820f101a 0x1634235882f1146 0x1c4444890b120e)) (q (w 0x13842328260841f 0xe441908cc5079e 0x83e0388889041e 0xe0a130c5fb0845) (w 0x98431488a3072e 0xe0e235882f121e 0x228c1cb8d7d0771 0xe5c37343918c52))) (q (q (w 0xef41ba8c588837 0x1a0c2e98c0f06fa 0x349c3a9874f12b6 0x20bc20d88a30896) (w 0xe0c406858d08d6 0x243c485839110da 0x241c0388889041e 0x9dc4a487c280e3)) (q (w 0x6fc486420f921e 0x277434986168707 0x1b3c36886d312da 0x28bc1dd886d0132) (w 0x6cc333837d074e 0xadc45c817906ea 0x242c29c8591105e 0x20341c187c308d6)))) (q (q (q (w 0xe0a107c90f041e 0xdfc36c438380e2 0x1c4486820f1112 0x6bc0394391920e) (w 0xe4459f81b70366 0x8f42ae825707da 0x1a7c4ee827104ea 0x13bc46d8cbd0d22)) (q (w 0x22241b382b70f1a 0x11ac4178203041e 0x2034483890b0b22 0x1c4487890d04ee) (w 0x24345d383830f86 0x25d4486407180e2 0x6be309890c80e7 0x25cc406826b0c21))) (q (q (w 0xcfc3e1807310da 0x268a0d7c90d035e 0x6ce308867309da 0x24340398973035e) (w 0x16bc1dc407380e2 0x253c0a4407180e2 0x7ec1c0863e835f 0x79c31041b79276)) (q (w 0xdf41c0847d0c62 0x213c028878d1172 0x7941aa41e780e2 0xefc156817b0ada) (w 0x79a0bdc01f077a 0x344170817b1cf2 0x293c487801f0a72 0x1b04394895b1332))))) (q (q (q (q (w 0x26f43ce87470ea6 0x22e448586290b02 0xd9416c80510f1a 0x5ee038884f1112) (w 0x79e1b2857b0509 0x33c2107c37f0145 0x8f62c3853b0812 0x131c48385751205)) (q (w 0x144305844d18ce 0xc448342858c52 0x24ec70882ad0b96 0x1e3445c83bd077e) (w 0x2994527895b0c52 0x213c1b287531332 0xafc36b42ad80e2 0x163401885cb08b2))) (q (q (w 0xf12170c62900a2 0xd9415b800d0286 0xb844838e110c52 0x2c3c53282ad0702) (w 0x256c4cc8c25149e 0x22e411782850ea6 0x1c442783650f1a 0x182a006c90b0c52)) (q (w 0x21b41bf8047055a 0x213c1b28051001a 0x36485862900e2 0x55c12680b105a5) (w 0x2c3c10a810f0196 0x25b40e8878f0f7a 0x20bc49d86cf0da2 0x1a9c2e3886d0b6a)))) (q (q (q (w 0x236c4838063082a 0x182c2cc858d0976 0x18a41da80510c12 0x16d448340479216) (w 0x1e3445c80a30b1a 0x2bda058c62906ca 0x2c4436822f065e 0x256c1de82a319be)) (q (w 0xd941da80470ea6 0x21b2023c90b0c52 0x11c1be837f164a 0x1c4427800d0f86) (w 0x37d47088906801b 0x1d4c4cc8e9305b2 0x242c314859b0c12 0x213c006880d00a2))) (q (q (w 0x22240bd890f00e2 0x3dc0768710801b 0x2c619d89d0808f 0x3b453880c9012d) (w 0x341448740c98242 0x164c1f58c8881ef 0x2b6c45841438992 0x55e4a487d10046)) (q (w 0x24b40bdc5af1c1d 0xa161fa890e849b 0xf6c6a5415782ae 0x113c1258d5d052a) (w 0xdf45b3424b845e 0xab62878d68852b 0x2c32022c0451325 0x8245ea42d380a2)))))))) (q (q (q (q (q (q (q (w 0x1c4403d835a8413 0xab4223826702e2 0x122c60a41719456 0x18c2133c0e507e2) (w 0x39dc1838111042e 0x1b8401e42ad992e 0x45c089845908ae 0xb862df85d4807b)) (q (w 0x52413c809d0aed 0x2574358866f17e6 0x9e6180828b01b2 0xf32180c4cd1d61) (w 0xc0b281c713be 0xcd43d741658652 0x5da1aac9b50f72 0x2b0a0bbc0110026))) (q (q (w 0x13c45c1435b858e 0xe0e56d87d28703 0x2f121c8c6330ad9 0x43c16943ed89c6) (w 0x106e213879f042a 0x1cb20f8c37303e1 0x28bc1d483ab0392 0x83a0e4c0ed195e)) (q (w 0x167c575420f86ca 0x138c5df43a983fe 0x109e11785308847 0x111e0eb84630015) (w 0x14942238a331dc5 0x113e27188f8889b 0x25a235c463012d 0x104448b44e183ae)))) (q (q (q (w 0x11142278e2d0e36 0x49c08a8ec6888b 0x111c30f829f012e 0x12fc48b85251dc6) (w 0x111602884450c1a 0x11144728e4f08a1 0x1ac40e887030e92 0x24a449b805113ca)) (q (w 0x14543f980e70846 0xfb61f680230f9a 0xfac3068469138d 0x13744728e4f122e) (w 0xfb43e684bb09e2 0x24a41fa890b0046 0x2e021f6c0510846 0x11d41f144458a4a))) (q (q (w 0x75c0e2809688eb 0x134423886da8aeb 0x15de1fa890a89a3 0x1f6a2dfc36b12c5) (w 0x232c48645cb8002 0x47c3a386068bbf 0x130c20485870bee 0xe29580028c2f)) (q (w 0x14ae03184f102b9 0xd6425281690e31 0x15a40c885e50b7a 0x1ca408f85490a3e) (w 0x10242fe86c10e0e 0x3c407f8730894b 0x14fc2be8be48a93 0x1926273815e8afb))))) (q (q (q (q (w 0x21722dfc2d90b7d 0x8ac04b466f96be 0x1b460eb81548d73 0x1b662c0858711c9) (w 0x3fc0cb84e102bd 0x138625d84bf11b6 0x138446e852513b5 0x138602b832f0976)) (q (w 0x28a43f18de11105 0xc44e832f037a 0x1bae197824e8db7 0x2384637862d1051) (w 0xb405486488ddb 0x266407f86ed07fa 0x181c3a489dd0ea6 0x17dc47286291092))) (q (q (w 0x3fc2708dd319da 0x1bac11582270d9a 0xc44e86d9065e 0x2a64748b4111d2) (w 0x25a270c5610c4d 0xcbc36d812518de 0x26f43a9899911d2 0x17dc001889d0c52)) (q (w 0x181e47280a911b6 0x1f8a324c0fd1ba5 0x18a43c1862f0a2a 0x2acc30346db91b6) (w 0x21244748b41065e 0x1b6c41446078c92 0x239432488490c0e 0x2a60548003113a)))) (q (q (q (w 0x2d040548cc90d99 0x1f8a054c32f11d2 0x181e06580e715ca 0x220c3038a3f11c9) (w 0x212419788e9069e 0x181e001889d0162 0x3c4366c4e702b5 0x484197860711b6)) (q (w 0x23a2054c0a90db2 0x2a6054805d19da 0x223a303c62907d9 0x32c0768b0f0b96) (w 0x55472b8a5e8b97 0xc641be834f15ca 0x84a36dc121065e 0xbb426482db0042))) (q (q (w 0x1de443f888905e6 0x172c5878e570aaa 0x1b6c06580f101da 0x1d244ad899912a6) (w 0xd3c30386090ea6 0x17405c832f0476 0xb6c10945cb84de 0x41c17680210afe)) (q (w 0x243c3fb802186e6 0x3b425d899912a6 0x1d4c3a480cb01e2 0x14b4304815502ba) (w 0x172c55287a911aa 0x2e4197823b04de 0x24da2bfc05d0242 0x3b448787f70c5e)))))) (q (q (q (q (q (w 0x1ea4296815501e2 0xc0a2e5caa5107a 0xefc1de841d054e 0x159c43f88210fb6) (w 0x1ca44ad89990e6e 0x17b416d82d90882 0x18243ce87470ea6 0x181c17281c10bee)) (q (w 0xdf406580f101da 0x373418c82150da2 0x1742bf85cb069e 0x2a436c85f7065e) (w 0xdf425742a78242 0x243c26483ed1276 0x1c1c054832f07ea 0x18243a9895b0e8e))) (q (q (w 0x17dc1538ced154a 0xe5404b43038db2 0x13240104395944e 0x3c4076890f0fee) (w 0x1ea455280b90196 0x1514109402191aa 0xeca076c51f15e6 0xc54019819f04fa)) (q (w 0x246c076821503c6 0x38c48780a71372 0xcbc17f823b01ce 0x1ea409080b90006) (w 0x8ac06440a791aa 0x3261978a8708f2 0x78c109894d01d5 0x32448d819f81da)))) (q (q (q (w 0x293c053801f0fee 0x841ca8897161e 0x1ca44cc89530606 0x18243a387530e92) (w 0x33b455287a911aa 0x8ec05c8121054e 0x1b642fb832f026e 0x7c0cf40218152)) (q (w 0x1ea45878a4f16fa 0x1d1c394870711aa 0x2a9430487531332 0x29e26184090bee) (w 0xf6c212845f104d 0x286c1f38a6d012e 0x15c03d802d1566 0x225c4698711008e))) (q (q (w 0x4dc11d883d014e 0x18243a886e9065e 0x10243fb85f7154a 0x139c48740a78986) (w 0x3260af810f1672 0xcbc02e852d14e2 0xcbc0648154833f 0x1c44113845a8193)) (q (w 0xcbc0cf80c900ae 0x1c1c2618897039a 0x32655286090e8e 0x8f428f828d0065) (w 0x17b416e820b033f 0x11c3ce82f303c2 0x1d1c39488d50196 0x17dc30487531332))))) (q (q (q (q (w 0x2ce40c8811c83c3 0x18c407586651c66 0x293c5be801f03f6 0xdc40f080c9161e) (w 0x8ec20484c3014e 0x23543d4813705fe 0x1d4c4cc87470e0e 0x1fdc2fb8aa50c12)) (q (w 0xe8c0d48ac8814f 0x6f45388155012a 0x27ec388804700ae 0x1fdc053891b0252) (w 0x18243a9895b065e 0x2ef2023c5f7154a 0x27ec38884dd0cd2 0x2912053c32f0252))) (q (q (w 0x326296832f038a 0xcc2f781e315d5 0x43c08f84a90067 0xefc1be82830192) (w 0xbfc11d81a91402 0x256c3a3870711aa 0x10242fb86090ea6 0xdcc55284c309a6)) (q (w 0x12a414680328193 0x1c1c2fb811f19ea 0x17b416d819e8067 0x43c0aa80cb0f3a) (w 0x5c02b80c90066 0x235419782ff0476 0x17dc30487470e52 0x2a9426184d30812)))) (q (q (q (w 0xcbc4fd40c986e6 0x17bc071879c81d7 0x3ac08784a90066 0x130c26980c90e22) (w 0xdcc053891b0812 0x18243a38707008e 0xbfc11d8aa511aa 0x181c3ce40338bee)) (q (w 0x29e3038608808f 0x1b5c04b8ab31a11 0xcbc0af81a903ae 0x2d0427383ed0006) (w 0x3ae2dc8d5a8193 0x15943948747014d 0x222c1f4821501d6 0x17dc19785ed05b2))) (q (q (w 0x65c30380c8814f 0x2d041b9832f09ce 0x11c06580e71206 0x29c1b986d90bee) (w 0x137409140478db2 0x11e0498047014f 0x11c064ce231231 0x214448d8003114a)) (q (w 0x2d402d40eb8c92 0x1fac075805b9a62 0x2a8408187310a2a 0xe9c1b08ced164a) (w 0x1faa08ec91b065e 0xff448c8053008e 0xc4528aed0a92 0x21442098a031236))))))) (q (q (q (q (q (q (w 0x62c49d40478c92 0x20c431481b717c2 0x22f43c882cb07da 0x256c129809900a2) (w 0x183463b8aeb0ea6 0x229419789190db2 0x14402b80170006 0x214408e888b05b2)) (q (w 0x104c50189030c92 0x57c1f38e230976 0x1fac536812d00a6 0xcbc047804701d6) (w 0x11e02b84131406 0x33b2029c32f0f35 0x322023c91b008e 0x1cc405888510042))) (q (q (w 0x280c00188a5008e 0x246c19780d50826 0x40c27880b2808f 0x11c064c0630d4e) (w 0x40c2788436808f 0x3ae197891500c6 0x246c676805d0d4d 0x3f41488850823b)) (q (w 0x253448141238196 0x57c25d84e716ee 0x2464314812303ae 0xcbc66441238c26) (w 0x4b648d8ced00ba 0x840aa80ef10a1 0x48c39881d70242 0x237400188a5065e)))) (q (q (q (w 0x244c418891700ba 0x2462091c91b19da 0xcbc09681230c26 0x94a08ec11d008e) (w 0x17408e81238596 0x246c19780eb19da 0x4762f1885081d7 0x6d436b4197841a)) (q (w 0xffa0cfc05103ce 0x67a0dbcacd12f2 0x246431481e7057e 0xcbc6dc8851036e) (w 0xc45288bd0f22 0x11c489857901d6 0x13820cfc22f1116 0xe9c1ae835f0a06))) (q (q (w 0x8bc0bc819f03c3 0x14a0cfc91b122e 0x2acc0cf87eb18de 0x20c448d8b41065e) (w 0xf6c519831c833f 0xf7c0cf8249172a 0x3ac48d832f1682 0x91c202419f9062)) (q (w 0x33b402e80050806 0x246c197819f0417 0x82a0cfc0eb008e 0x3ac023891b065e) (w 0x246431486aa8417 0xbe44288051036e 0xc452832f032e 0x67c1f380471226))))) (q (q (q (q (w 0x82c1ef802b045e 0xcbc6f6891701d6 0xcbc48d80d51236 0x214467c87ea808f) (w 0x2ad206ac36506d2 0x20c45208b7f0d12 0x11c06a888b074e 0x35648d8003114a)) (q (w 0x4b406a83710239 0xc19788a5008e 0x1f5c2ee8a70808f 0x3ae1b9885c81ab) (w 0x57208ecab1008d 0x65e02e812d83ae 0x14ac0d38093170d 0x8bc0cb89e7012e))) (q (q (w 0xcbc26e8a870456 0x11e08e80470252 0x4762f685e506b1 0x58e0b481630a95) (w 0x38ea0b4c3fd0059 0x280c2c384091c62 0x17e425084131092 0x16c35c824e833f)) (q (w 0x1a9c66481030e7a 0x1284197819f00c6 0x494090810f008e 0x1cf411380ae833f) (w 0xcbc2758a550872 0x386442e40af80ba 0x1ca469684a4836f 0x10242fc83a50e8e)))) (q (q (q (w 0x1b64427846910b2 0x12ec27386f51092 0x65c06a837d0a56 0xc64420809903ae) (w 0x1cf4090836119da 0x6dc10a8227045e 0xcbc42e85a910b6 0x217206ac771008e)) (q (w 0x82e04681b799da 0x1d24394895305d1 0x160c20483a50e8e 0x2124065885b109e) (w 0x55425d84f309ce 0x25c0eb819700b6 0x93c10a822b0416 0x17f42508103065e))) (q (q (w 0x11c06a80570d4e 0x12fc0cf420b90b2 0xcbc2d4885b0c52 0x67e1058859008e) (w 0x75c00485b100f9 0x57c0b484730a26 0x213c27380ff1462 0xcbc06a8057033e)) (q (w 0x57c0eb81b680fb 0x352206ac4e7065e 0x5620b4c85d065e 0x5a404b8125038a) (w 0x139c19780d500ba 0x5a602e81b681ab 0xcbc0cb89e702b9 0x21220cfc16909ce)))))) (q (q (q (q (q (w 0x1cec4d28ea909ae 0x17e42c686291ca6 0x14c442d88590b72 0x21540238d130a9e) (w 0x1dc40e822700fa 0x3c439e819f024a 0x5a419780d501fe 0x18a40e183a48417)) (q (w 0xa8c42488590986 0x11fc42a8251015e 0x49403b881d044e 0x3fc078873d033e) (w 0x6dc0b4832f01aa 0x11c250820b0206 0x25ec42d40af80fa 0x118c21d40af815e))) (q (q (w 0xf9c1f5884909e2 0x16e421340d580ba 0x155c729853d0a7e 0x1d243a789dd0d06) (w 0x163425f86290e9a 0x35419785a910b6 0x2154057884f036e 0x216440e804700fa)) (q (w 0x484637873c81ab 0x174197808d00ee 0x3fe314885881e3 0x357c4a987491d52) (w 0x17e407881550196 0x13cc278885b1092 0x11a442a832f0976 0x1f40578047109e)))) (q (q (q (w 0x6dc06a81d700ba 0x1f4078819680fb 0x1f619781b701aa 0x2a2057c32f0245) (w 0x11c1f686290c2e 0x121c07d87e881ab 0x32c67682ed01d6 0x17b42f5810f02aa)) (q (w 0x8541138567023e 0x2a420484e7065e 0x26643a38729008e 0x18343a489530ea6) (w 0x1f402884f10db2 0x33b448740eb8976 0x2ce45198ddc81e3 0x3ac01080f10066))) (q (q (w 0x183420487470e0e 0x11c19786d90152 0x12ec03e80af00a2 0x8635384f109ce) (w 0xb04019cab3012d 0x86057832f0042 0x3ae19781250065 0x5742798ced1271)) (q (w 0xcbc057802101d6 0x75c0e280328043 0x279a010c32f0042 0x13c40334033811a) (w 0x3bc019815502b2 0xc94092808d000a 0xfac200892c800b 0x124c432890f0302))))) (q (q (q (q (w 0x167c25d80cb01fa 0x17cc474802705f6 0x2344f38d5d08ce 0xc9469e881b024a) (w 0x90c15d89368067 0x162432e87530d2e 0x2e1c217800a815f 0x243c05784bf1236)) (q (w 0xf8c080803f0462 0x13c45de815902ba 0x8540d3881b0066 0x2346ae89e70632) (w 0x141928d3d024a 0xfc25f80ae800b 0x13c4259815d1236 0x2be4a98b528067))) (q (q (w 0x5543a4891b0196 0x19c2648aab09ba 0x1c01988e9004e 0x4940468095046e) (w 0x8540d381991036 0x250465a82fa804f 0x34f40028125004e 0xc640928c9d064a)) (q (w 0x34f407b8325024a 0xc942d44005864a 0xc9469e80051272 0x25c3a1812c800b) (w 0x39c2013c3130536 0x75c215815d080e 0x422019c0970e86 0x233c67640678c52)))) (q (q (q (w 0xcbc6374095844e 0x3ae3aa893919da 0x24e41978b410129 0x5540778020812b) (w 0x3ac0908ced00ba 0xc4578939065e 0x75c6764021812a 0x8640c80211272)) (q (w 0x13ac1fc8d111661 0x10ac015815e812b 0x40c2788ced03ae 0x11c250832f15de) (w 0x18f2015c0571272 0x43c59c870912a6 0x10242508931032e 0x1c4c22c40eb897a))) (q (q (w 0x6442a2811d0b7a 0x1ca408f85670ad2 0x121c67186fd0d82 0x22541be821508d2) (w 0x53c51483190636 0x1fd40f784bd01d6 0x32c07e8e450bbe 0x24e419787a511a2)) (q (w 0x5c0038003115e 0x102425089310132 0x23f2075c583008e 0x9fc49540f189c6) (w 0x3a1403e8c9b01ef 0x243459c870913ba 0x55425d84e7021e 0x22bc19780eb02be))))))))) (q (q (q (q (q (q (q (q (w 0x24c402b883b0006 0x239c02384090942 0x75c40c80210056 0xae40c80570d4e) (w 0x239c4958d3713fd 0x24e40158cec81d7 0x484366402b9032 0xcbc11387550bbe)) (q (w 0x243449c8ced00ba 0x153c46381f28213 0xcbc084824e823b 0x42649c8ced00ba) (w 0x1fd41f78ddf1511 0x3a4073861b09d2 0xb642df85f10196 0x1c7429f809911a2))) (q (q (w 0x1c9c35287250e06 0xfa208fc20d1936 0x24e4197834f17ea 0xcbc4e887548243) (w 0x49619782fa8247 0x2d4092814f1635 0x216c09189fb160a 0xcbc2aa80eb023e)) (q (w 0x24e4676805d056e 0xd9c084846908fe 0xc4578121112a 0x128408189311076) (w 0x1d52075c0f7008e 0x135c6e68413023a 0x352409080eb045e 0x11c250832f0056)))) (q (q (q (w 0x8601088191272 0x24d2015c45f1d7d 0x13dc49c40218042 0x3de1ce893881d7) (w 0xe6c53789df1651 0x42611789270652 0x22bc01080eb0f9d 0xca40ca89388043)) (q (w 0x3ae40c802113be 0x281208ec1db07a5 0x3de40c802101ee 0x47608e829307a5) (w 0x8ac1948939073a 0x2064075802101ee 0x1ec413b883c8043 0x184c69a83471046))) (q (q (w 0x13cc30840eb9076 0x47e3d8883b01ef 0x4dc41d83d70531 0x13944dd4121823e) (w 0x128420c8d2f0c22 0x6c6f441238476 0x4b62d7882c824b 0x56641a814f89c6)) (q (w 0x12ec08f8117083e 0x13b441484db1062 0x20ec5d684e5105e 0x20ec09083b5179a) (w 0x2e3456f881c82d3 0x47c2778829106a 0x20bc09080eb0ff2 0x47e41d8bad09ca))))) (q (q (q (q (w 0x47c309832d1345 0x13bc5d6867309ca 0x20ec090816901d6 0x47e2c6883881d7) (w 0x48640e8a4107ad 0x9a0b4c6291071 0x5a4075402789e2 0x65e1fa882e832b)) (q (w 0x53407641218242 0x47e08f80ea81db 0x2c3c73f80e901d9 0x1d1c3a987291332) (w 0x280c36c853b15d6 0x20943b688290826 0xb6417288230382 0x12fc25081211042))) (q (q (w 0x20bc3fc83d7008e 0x32441a80eb07ea 0xf5c02384a1106a 0x3261fa882f0ff2) (w 0x186422183ef0aad 0x14fc31d85f10c36 0x26644ee8aef1cfe 0x1d1c3a9874903fa)) (q (w 0x1db408f860d15d6 0x11a450b8051104a 0x11c25f812105b2 0x6e2074c0eb07ae) (w 0x18a4500825f031a 0x29c441c82a3021e 0x33b45a082490132 0x25343ea867f045e)))) (q (q (q (w 0x2bac06580e70062 0x164c0c08c770c1a 0x155407488291822 0x11c25f84690192) (w 0xf5c011883d065e 0x70416c83f5105e 0xb94412876d1042 0x208c075812100a2)) (q (w 0xfa441e40c98ff2 0xcbc076c22f01d3 0x4f410a80e8829b 0xcbc06480eb029a) (w 0x159209ec7f9008e 0x97c394851b0dde 0x26f44178747097e 0x1bc441c80950c52))) (q (q (w 0x28a45508215021e 0xd3c1d383e919da 0x324411812100a2 0x4f44148063065e) (w 0x40c29f80eb0af6 0x20f43fc80470942 0x1fe419780c901da 0x8bc585845a812b)) (q (w 0xcbc07440ed865e 0x352074c7f90192 0x28a4378810f00b6 0x208c075834f19da) (w 0x3b4081832f0242 0x12840648095106a 0x3a41138215008e 0x65a02dc83d0ff2)))))) (q (q (q (q (q (w 0x8ba02dc05b07ae 0x178204ac2151742 0x11640fb814101a2 0x166c1548a4f147e) (w 0x27454b818b1332 0x2243a9895b0cb2 0x208c090805b00a2 0x3263b6882501d6)) (q (w 0x1db40648715071d 0x196404e818b05fe 0x166c3a9895b152e 0x2243a786831886) (w 0x484411805100b6 0x2942ed40c981d6 0x19643a786830b36 0x144044875312b6))) (q (q (w 0x142c2d640a581d6 0x20943b680a508b2 0xa2c32c818b1332 0x3244ad8a970486) (w 0x1d4c34b8c430b36 0x3ac41180510112 0x1672052c12100b6 0xa2c10280a50572)) (q (w 0x32412182451896 0x1db432c8a970316 0x256c621859b104a 0x2243a986971332) (w 0x484411805100b6 0x14540f7405b81d6 0x48402d82e51046 0x3ac41181691072)))) (q (q (q (w 0x4b42d285b680b7 0x16c52b89f30a46 0x317c0af405b907a 0x13c4047805f0066) (w 0x1d0c58a403388d2 0xa6014843a80bf 0x2962fd85891335 0x10e2fd85890086)) (q (w 0x902064c2e31b79 0x83a00cc019003e 0x149441e40d58c52 0x14545d440e9896e) (w 0x16c40f83531bc6 0x972076c0eb02d2 0x3945aa835703c6 0x123414085e708da))) (q (q (w 0x254c4ee8307090a 0x1d1c3a4896d0d82 0x20d460885930c1a 0xb7c2fd88250eda) (w 0x20a4264805b103e 0x207c1bf85af01d6 0x2ea42d087d500b6 0x14aa090c82f06a6)) (q (w 0x207419d896d12ae 0x28c3fc87470352 0xaec6eb858d077e 0x17ec412876d0c52) (w 0x207c1bf82df01d6 0x20d441c80ed00b6 0x2ea41eb81210b5e 0xfd428a882d105e))))) (q (q (q (q (w 0x3b41a983b509c6 0x12fc286882e81db 0x182c25d81151062 0x3ac02d881f0bf6) (w 0x25b4184810f025a 0xdfc16f85fb0d9e 0x20e46eb88350c52 0x3ac07686d3134a)) (q (w 0x3b641e805b103e 0x39e471a83870b91 0x26644ad83730ba2 0x48635b8e7a822b) (w 0x1a6431880310469 0x1e3c0c7847d08b2 0x4f64b682d705a6 0x341a0a0c3870611))) (q (q (w 0x25b44a3821f070a 0x3154096414d8e52 0x270c41a8831082a 0x207c2fd8dd7137a) (w 0x20e4075819500b6 0x1454733412d832e 0x1f520b4c14f0cc2 0x5a440e8e870a2a)) (q (w 0x65c09687531332 0x16c40f80ed1042 0x4b62238a2e81db 0x7e418588570079) (w 0xab43188c97051e 0x2f6c6d9840b0dbe 0x16542fd821b1af2 0x3b4082882282d3)))) (q (q (q (w 0x20f20c5c7b10303 0x371428d837d0c4a 0x5a42dc81170ece 0x20943b680df1af2) (w 0x1c1c4b68749099a 0x1d4c34b87470e52 0x207c2fd8589056a 0x1fe20b4c0eb00b6)) (q (w 0x3b4411816915b6 0x3b456d882282d3 0x86411181ae831b 0xc2418286870136) (w 0x26e2ca85fb055a 0x138c41688c91079 0x20943b6809b06fa 0x1d1c4b6841902d2))) (q (q (w 0x133406f87530c8e 0x207c2fd82b50e92 0x6343fc859500b6 0x26e0a7883501d6) (w 0x20c426c841101d1 0x5a404d810f022e 0x16c40f882f0832 0x3ba204dc14f106a)) (q (w 0x19b43a48953129e 0x53c41a809b1052 0x133402d881f0bf6 0x62c04dc0eb105e) (w 0x3b8c06e8a1c81d3 0x4f206ec4d90a4a 0x34340648019057a 0x37441e40c992da))))))) (q (q (q (q (q (q (w 0xe4a09ec0ed1046 0x105c2db416986b6 0x11e453a8dea8317 0x168c185418f88ee) (w 0x17bc237809d0082 0x191c25481470292 0x1d4c4a2896d0e0e 0x131c08b860d0e8e)) (q (w 0x2b7441741958bf6 0x16540ca87b10202 0x53c41a818d0ff2 0x16c40f80eb104a) (w 0x406065813d1062 0x2740208c9706a1 0x10340a381490dbe 0xf944a2896d0c8e))) (q (q (w 0x165430687470ea6 0x56408b84c70bf6 0x1db43fc81810f62 0x16c40f80eb104a) (w 0x32c09e88310832 0x3b44118adb0202 0xfd404d410185ea 0x208c08083370f62)) (q (w 0x27a43ea409b81da 0x20bc04d881d0a2a 0x3ac09e883107ea 0x26c08f81588137) (w 0x53c0f688348137 0x132402d881f0bf6 0x39c04d882901d6 0x16e1fa882f0faa)))) (q (q (q (w 0xfd402d80e91039 0x133c0708ee880b7 0x26e336874912a6 0x157202dc51500b5) (w 0x139430a40e9841a 0x3a62c680e881d7 0x184a076c0511121 0x397c3da4101886a)) (q (w 0x4f6337892c823f 0xb2458f807907a9 0xe0c3eb86f900b6 0x296a03cc23b0682) (w 0x16cc6f741498136 0x45c06e87ea829f 0x191c0a487e3028e 0x3844a88753099a))) (q (q (w 0x85434d41498bf6 0xf441be8a1d060e 0x52404d81a90fc6 0x16c164814f0fd2) (w 0x25b416f85fb0df2 0x1d1c3fb80790f5a 0x1f644a887531332 0xe844ef407982ca)) (q (w 0x28720a4c3cf07aa 0x52436a83cd03b6 0x1e43eb814f866a 0x1fd203cc7ef0fee) (w 0xf3a03cc0791a6a 0xf320acc33703b2 0x524561839f058e 0x1b8422c41498682))))) (q (q (q (q (w 0x4b609686228303 0x63671a814d0d9d 0x1fea0cac52713bd 0x157402d8d350406) (w 0x213438085b312c2 0x11a41f584e3090a 0x136c2728851109e 0x65e2c786110976)) (q (w 0x666464830f118d 0x67e0118517109d 0x65c42180f70f66 0x67e0cf8842832f) (w 0x115a0d3cc691081 0x1ca44cd898b0a8a 0x6be10d85ff12da 0xbfc69a81230ff5))) (q (q (w 0x6dc0cb8854836f 0x13b4424819f10b2 0x20fa0cbc4db10a2 0x18440cf819717ce) (w 0x65c07b87b2832f 0x1ca46468e32832f 0x67e2fe84090e0e 0x6de26a84710ca5)) (q (w 0x16a032c22f00c9 0x28bc31341b994fa 0x70e3a38d268383 0x47608e81950c45) (w 0x1ee20cac5150fcd 0x13dc3d741c5910e 0x78e01187c883af 0x7be49584ef1b19)))) (q (q (q (w 0x7bc2c885971805 0x7be0f78591126a 0x4c004801107c1 0x7ce33986108027) (w 0x8540f784150972 0x15c407841f78436 0x86c10a84150a62 0x24e40fbc1f703de)) (q (w 0x24da102c51703fb 0x8ec0d9892d0b22 0x7f40fb821b05fe 0x29d42e041f7840a) (w 0x157c1fd80150d0a 0x14c42b888f908f6 0x7dc2cd8215126e 0x7dc1fb821b082a))) (q (q (w 0x8162718c8483fb 0x7de0fb81fd1721 0x6ee24d86810375 0x203a03ec07d107d) (w 0x214448c886f16b6 0xfcc3e241fd9226 0x11d44fe84128417 0xc4417b421388e2)) (q (w 0xc7a10fc61d0f2e 0x17cc10f86230a52 0x104446384b90a8e 0x1ecc3e885f90f8a) (w 0x3b4a10fc5f700a2 0x1d5a111c6290cae 0x1f14208876301ea 0x1f1426c85f70bf2)))))) (q (q (q (q (q (w 0x14943e240f58bf2 0x21a118c7d10bf2 0x13643cf812f00aa 0x1f1411882330822) (w 0x17dc07a821f0bf2 0x21e271831e80ab 0x22207ac6291275 0x21a097c6291a1e)) (q (w 0xdac6d7421f8b5e 0x87c43a87c88463 0x8ce23f87cd15a6 0x82c11985150f59) (w 0x25cc13687ae8417 0xfcc3e28469097a 0x1ecc3e687c907d6 0xc9c0d9420b8416))) (q (q (w 0x87c10542338c26 0x82c27787be8417 0x82c28b87c28417 0x8d62da805a8417) (w 0x16c11bc5b3010d 0x111457c420b8416 0x1eb43e183731632 0x1f44043851507ea)) (q (w 0x1f3c3e687b90c52 0x3743e8423d8416 0x93e2cc8450848f 0x38b43e282470f7e) (w 0x1ac40e887030e92 0xb643e7805105da 0x1edc04887d0848f 0x16c1bb85a5048e)))) (q (q (q (w 0x1eb43e185b315a6 0x1f3428a83f5010e 0x8f63d9823d0416 0x1d1c10b87070b15) (w 0x18343c280e5048f 0x1f1457c851b15ba 0x32643df80dd0c3e 0x1eec10182b30f4e)) (q (w 0x1ed42fd858d0ec2 0x964373425393e6 0xed412987af06aa 0x14940bf87c484a7) (w 0x2dd404342598c3e 0xdf412c425d8fa2 0x94c3dc82b704ba 0x21c3e187ad0b4a))) (q (q (w 0x87c1fa85150f92 0x8f410587cf0f9a 0x21e11b805b0fa2 0x87e15b858d0dad) (w 0x32ca11bc2b30ba5 0x90211ec16d1872 0x18c418581f9027e 0xd420586df192e)) (q (w 0x35a09fc2091b66 0x6a42678499152a 0x1ab41e8840b0fde 0xaf422c84570dc2) (w 0x1e6446282a30556 0x45c683837d0a8a 0x86c2f6830b0226 0x134449640d78bf6))))) (q (q (q (q (w 0x190c3a782b5120e 0x45c48980d7047a 0x16242fd8db30616 0x17b43cc88c50436) (w 0x244a06bc4070a8a 0x241c49684c709a2 0x25b43a382b50c1a 0x16242fd840701ae)) (q (w 0xc2c08b891281af 0x1cbc1be86bf1dc6 0x35c2b48ca3125a 0x86c2c485fb0bda) (w 0x17ec263860c81af 0x241a104c7290e8e 0x1d1c15a825387ea 0x22a406b80a50e52))) (q (q (w 0x319a06bc5890bf6 0xfd4481890f01ba 0xfd44514259899a 0x966266825904bb) (w 0x14fc6bc80430412 0x6ba06bc58901ae 0x1a5c1ec80451872 0x1d1c3a98729029a)) (q (w 0x94a0a6c2bb0436 0x35c011814d1bae 0x183206bc5890bf6 0x24a20a6c5890bf6) (w 0x21c3948d7901ae 0xb4c09d8bfe84bf 0x1c445c884f027e 0x35e439786bf07ea)))) (q (q (q (w 0x53426784c71252 0x97c3478747056a 0x86c2c485fb01ae 0x13342bb40d7810e) (w 0x16242fd86548277 0x22b406e8936827f 0x21c48589170046 0x262c35a8296829b)) (q (w 0xad43a3896d0e52 0x17ec48588e5119a 0x35c043821b0b12 0x21c09d814d027e) (w 0xaac0c0413b87ea 0xd411e840b0226 0x2942b4898b0a8a 0x25b43948db307b2))) (q (q (w 0x162410d80450bf6 0x100400b81ae829b 0x10640b6853d0556 0x1ca40a683d9014a) (w 0x17ec1fa860d0e8e 0x86c09f804501ae 0x11609d8589010e 0x243c06e80891145)) (q (w 0x17ec1fa8c671206 0x21c02284cd0276 0x1d4c34b814c814b 0x11426780a50e8e) (w 0x262a022c0870276 0x45c263820915c6 0x11410d85890bf6 0x1d1c3044045810e)))))))) (q (q (q (q (q (q (q (w 0x2962c485fb12da 0x70a06bc64f08b1 0x162467f813b8e52 0x6404f40a5814a) (w 0x536038884e8033 0x60628a89e90fdd 0x6be2048d390a75 0x240a0e1c8511092)) (q (w 0x108c494420993ea 0x2bd44858049047b 0x414022425f8476 0x16bc578426d90b2) (w 0x154c1be889306be 0x14fc4b689291506 0x183402187470bda 0x15dc2c485fb097e))) (q (q (w 0x245c12f826d115a 0x162409d8d7884bf 0x1a5c00c8afa8277 0x81c39789990d7e) (w 0x15a200cc21b1af2 0x25b439482d30946 0x108406b812084db 0xaec2ec82430142)) (q (w 0xf4206bc035070a 0x76415180a506fa 0x16d4454427d808a 0xacc02d827d04ff) (w 0x9f609d825f0576 0x17ec321874f0c11 0x162469342818b12 0x1d3c34185d2851b)))) (q (q (q (w 0x97c2c4827d051a 0x37c425f890684fb 0xd43a380190c1a 0xb5c5b38ca312da) (w 0x11409b85890bf6 0x12fc29f8042806b 0x2144146c84f10aa 0xcdc2da83f5006a)) (q (w 0x7641e883d506fa 0xacc02d82a3008a 0x138c4b8403584be 0xa4e00c827e8523) (w 0x9f431480350521 0xd612f82b300b6 0x37c41fa82070411 0x70a104c589035e))) (q (q (w 0xa440ec83d5066e 0x106402d85890412 0x17ec15182b3006a 0x9f431480450436) (w 0x9b409f403584be 0x16242fd897f0d1e 0x2744022426d8436 0x15a4251898a852f)) (q (w 0x1a3c09f896d0e52 0x4fe10d85890bf6 0x2f60ae80bd02bd 0x6402d85b511c1) (w 0x13c40e181af12fe 0x97c02281370436 0x16242fd80350256 0x824149415f827e))))) (q (q (q (q (w 0x764421898112fe 0x90c01f815f017a 0x4dc10d8297027e 0xd40958629008a) (w 0x9f412f85890bf6 0x33fc1be83ce8387 0x1624347896d0e52 0x9f431488a503b2)) (q (w 0x32da104c04504be 0x1d1c2f6854512da 0x13c446e8b8b0086 0x30e401f80bd0976) (w 0x22940ec82090486 0x86c05c81c3117a 0x9f43148045026e 0x17ec01a812b04be))) (q (q (w 0xdf40ac40b98b12 0x25fc68388510387 0x14fc3a38df112da 0x16242fd80430c1a) (w 0x18a445280450436 0x287a149c25f04fa 0x12ec1494297811a 0xfc14b813502ba)) (q (w 0x229448d82090486 0x11410d858905fe 0xd412f827d0c52 0x2b7403842098172) (w 0x554273815f0196 0xbfc14b813502ba 0x90c01f80b9008a 0x162410d8209027e)))) (q (q (q (w 0x34ec4744293806a 0x139c278815f00e2 0x11410d85890bf6 0x4d40d183ce82bf) (w 0xbfc149815f02ba 0x90c01f80b9008a 0x162410d8209027e 0x68c371415f806a)) (q (w 0x34ec44e41a3826a 0x57427384f11146 0xfc0af88b10346 0xbfc104813f0486) (w 0x11410d85890bf6 0x9f412f80350c52 0x27c42e6415f8172 0xbfc0d7889d09e2))) (q (q (w 0x90c01f80b90bf6 0x57c0ec88a5027e 0x97c13e8629008a 0x97401a85890436) (w 0x18a4022815f03b2 0x175205cc27d04be 0x18c432681210142 0x25b4341830b0232)) (q (w 0x18342f687470e9e 0x228c25f81af0086 0xa4402d8c5107ea 0x18a402281371132) (w 0x9f412f85fb0256 0xd409f8c390486 0x2132021c21b0b12 0x16bc02d84e304da)))))) (q (q (q (q (q (w 0x10c19b825f0b6a 0x241a090c0450172 0x48414680190302 0x4ac09b821b035e) (w 0xcdc2c485fb006a 0xfd402280b90086 0x25fc6868df08033 0x4862718e1a8087)) (q (w 0x1ca46bc89130b5e 0xcdc42880430d1e 0xd405c8019114a 0x162412f827d0c52) (w 0x35a200cc0450436 0x1494290892d0b5e 0x25b43948cf71af2 0x11400c84dd0d1e))) (q (q (w 0xe7c531861e806b 0x16d44968ee30a4a 0x25fc02d801904fe 0xd610d8589006a) (w 0xd46bc8d9d0e55 0x1a0c06b8568806b 0x1d1c3a783870e52 0x18a404480a50502)) (q (w 0x86c2c485fb006a 0x24dc01ac045026e 0x2394076890a8087 0x15a420384d101ba) (w 0x1aec4b6865f0e8e 0x30cc54140b98b12 0x86c2fd85250172 0x10c01a82d70032)))) (q (q (q (w 0xd41f68035115a 0xdf4771885c806b 0xd400c80ff014a 0xdf41cb81a68087) (w 0x210c00c885d1dc6 0x212205cc0350086 0x13440a684c901ba 0x15a4306840710ba)) (q (w 0x1aec4b6865f0e8e 0x17ec02188430172 0xd400c821b0b12 0x29201ac045020a) (w 0x10e01a8aad154e 0x16bc280851502ed 0x2941be85b506be 0x225c01a88b1154a))) (q (q (w 0x2a9409d40438086 0xd44588043125a 0x200200cc019010a 0x16a01ac861008e) (w 0x5a440a404384f6 0x216131805a808b 0x29642c83ed1159 0x1f3205cc50f1789)) (q (w 0xfd448580231292 0x40449a83ed10b2 0xad207fc8ad01af 0x4ee617812b9296) (w 0xca41ce8d490239 0x47643b80ff126e 0x2b7209dc0510275 0x52407f413f81b6))))) (q (q (q (q (w 0xe24654845482bf 0x28344ca81b10356 0x36c16f836d0176 0x37448b40bb88d2) (w 0x4ec2c388e50176 0x1f34266814f10b2 0x14543f9823b02be 0x24d448580ff1126)) (q (w 0x37649b811d0202 0x24da09dcadb01fd 0x53e07f87cd0292 0xc1c1438aff06ad) (w 0x141a0afc2df0712 0x1d7448b849b0132 0x24dc315842d1772 0xc040af83b50f42))) (q (q (w 0x1d240a784cd0716 0x25b436087070e06 0xbb435486b103a2 0x4ec42c836d01ce) (w 0x4742fd82df01ba 0x1fcc08089351216 0xfd407f88930a2a 0x35e06b89370dfe)) (q (w 0x1162067c0cf164d 0xac415286330296 0x5b45d782011b8a 0x86c02582210d6a) (w 0x1d9c0c9838c81bb 0x17b416f85670816 0xa3c36486df0046 0x115c158830c81ff)))) (q (q (q (w 0xa3c07f830b0226 0x86c6d982010c62 0x45c205410183ea 0x40468383050ace) (w 0x8040fa86310dbe 0x3fa080c21b1b66 0xf46e2830b192e 0x90442b8c710082)) (q (w 0x6426680dd0202 0x1a5c32387290e0e 0x1d1c4b68db30ea6 0x17ec10d8589056a) (w 0x8c61d88ac807b 0x2e2c01b87528083 0x2a4c47283f7176e 0x1fcc0608015002e))) (q (q (w 0x233406580f30bea 0x15542fd80d7102e 0x14545f64015882a 0x133409b82fd002a) (w 0x56485804110ee 0x121a00bc9dd0ab1 0x1d242668953129e 0x10443b85fb056a)) (q (w 0x205c48580151722 0x257c49b403781ae 0x23944ec8b21021e 0x245c1f58481178a) (w 0x11a42ac855717f6 0x25b401b85ef0bd6 0x1d4c32387470e0e 0x24a4266874913ba))))))) (q (q (q (q (q (q (w 0x17ec00a8b91056a 0x205c485804110ee 0x36c623401581ae 0x2a641c587f308b2) (w 0x18cc49b8ae10172 0xf400b8db303f2 0x37c02088770436 0x133446687a10a7e)) (q (w 0x1d1c4b687490046 0x162415a87530c8e 0x5e06b88170bee 0x23343d0803d0469) (w 0xde49480d7102e 0x5c01b8c3b10ed 0x242c01188ad002a 0x16ec5638d3e802b))) (q (q (w 0x113c27185a5178a 0x242c49b80d7102e 0x91c43b4017847a 0x2e3c306878501ca) (w 0x17e425f8add091e 0x150410189170a36 0x2f145c885bb0c3e 0x1fcc2d785a51846)) (q (w 0x1e8428a844f09c6 0x205c08288ad119a 0x1f34485893701ae 0x2fea00ac017002a) (w 0x254c4ee84870bd6 0xde166805a802f 0x16a01ec2cb00b5 0x99402d40418592)))) (q (q (q (w 0x1ee03d805a8173 0x16a060c26f0b6d 0xb0c02d40df8b66 0x3fe162805a81e7) (w 0x16a080c67700b5 0x29cc02d410596fe 0x4763c5805a8227 0x16a09dc26f1885)) (q (w 0x31bc02d414b9522 0x57e13782d0829f 0x16a0b4cb9500b5 0x28ac02d416d9b22) (w 0x64e26f805a82ef 0x16a0d1cdf700b5 0x9bc2b541a79b02 0x1de03b805a8357))) (q (q (w 0x16a0d7c26f0ccd 0x1e4c02d41f58796 0x8061ed805a83f3 0x16a104c26f0895) (w 0x103c02d42219606 0x7260e4805a847b 0x16a0b8c17100b5 0x9bc09e42418dba)) (q (w 0x90e559805a827b 0x19820c5c26f0315 0xa4402d424784de 0x97628b867c80b7) (w 0x19f212fc33f1766 0x3ae075861509e6 0x52a12fc25f05ed 0x52e12f83390482))))) (q (q (q (q (w 0x1c20f1c1e31151 0xfd4105805b0046 0x52e0a58613067e 0x9063f18a610f59) (w 0x22820f1c1e3120d 0x17ec134425f89c6 0xf9c29a843284c7 0x121427880630702)) (q (w 0x1d244a68953113a 0x27a430680cb138a 0x40c25f846915ba 0x35c40b42658942) (w 0x1314234812484d3 0x1844279820a824b 0xabc60582448417 0xa405b426d83fe))) (q (q (w 0x9be023886e8053 0x246a0a0c11b0281 0x21ec49688e9024a 0x9f6271819484f7) (w 0x21ec40d8d2f11d1 0x9dc71187ac84ff 0x34d430187dd0fee 0x37c64c87ee8503)) (q (w 0xd243b987e70b5e 0xa043e987f305ca 0x19d2146c7d90fee 0x135423881b7169e) (w 0x1fbc67582410126 0xa043e987f31932 0x8c3f4814b0fb2 0xa340cb83390fba)))) (q (q (q (w 0x12443f841b78f5a 0x6de0db82810366 0x2ba43818c7d0fd5 0x2e3457d87e30d62) (w 0x1f7419c819701c2 0x1fbc3ec87ad0046 0x296c14087d3036e 0xcb422e87dc836f)) (q (w 0x184c07b87ad036e 0x90616c82f0836f 0x37602580cf01b9 0x1f5c16c87e108a5) (w 0x2adc1bc83210fb6 0x1fd43f7857b0bee 0xa0611d87f7036e 0x2b0c1cc80ff0799))) (q (q (w 0x254207fc32b0372 0x3fc33c89dd0e92 0x1fd43f782810f5a 0x32640ce4281836e) (w 0xa063f782810fb2 0x2462dc80910fed 0x51c1bd81110d8d 0x1f5c0708e6d0422)) (q (w 0xe5c440819b0352 0x13341da87df0eca 0x25443a986471332 0x5443ec80450f5a) (w 0x1040db87f50fb6 0x244649821d0fee 0x25443a387290bee 0x5443ec81b70fea)))))) (q (q (q (q (q (w 0x1fd2048c7d30fb6 0x1f5a0cdc1b71746 0x66c0488adb041a 0x1e44a8874913ba) (w 0x6dc3fa82810fa6 0x29a2048c7f30fde 0x2a1a048c0910b5e 0x11c0028ea1004e)) (q (w 0x77c2434027864a 0x67c59c81910a8a 0x1f8c44d86d9096a 0x1c1c2fb87df0eca) (w 0x25443a489530e8e 0x6dc3fa84bf0fee 0x1eb43ec804708d2 0x66e04887dd0046))) (q (q (w 0xb04019c033012d 0x1fbc4f182430aea 0x13c403180b30fe6 0x128425f81030336) (w 0x1eb42fb832f008e 0x1d1c38387d90046 0x1f744a8874912a6 0x2ce0db87f50122)) (q (w 0x254c3a387070065 0x148c0ca40338e92 0x66e1d68c8f0c46 0x25c3a1807f0855) (w 0x40c25f84690336 0x1fd4278844d0fd6 0x1b9401187ad036e 0x1fe04887dd0fee)))) (q (q (q (w 0x17b42a281df05d9 0x12d40cf8b390322 0x29c3f584691136 0x1fc3f180930992) (w 0x1d9405987d30b12 0x8c3d685f70fbe 0x1d1c38387f70fb2 0x1d244a987531332)) (q (w 0x1fd404887dd12a2 0x32c24340b3836e 0x29c3f584691b92 0x1fc3f180930992) (w 0x1f5c4a8874912a6 0x6dc3fa87d90166 0x1f743fb80230f5a 0x2fc0ca407f8122))) (q (q (w 0x8d43f040a789c6 0x29c3eb8a110116 0x16e42dd87eb097e 0x16242a980190fb6) (w 0x25443a3896d0fa6 0x1fdc0db87f500fe 0x652045c0910fba 0x672059c4e30b5e)) (q (w 0xb5c05987ef130e 0x1fc4a887531332 0x1f5a03fc1b70fea 0x1eb4045807f1292) (w 0x1fe04887dd0046 0x16e41be86210fed 0x22e0db87f50032 0x22c5b380a70fad))))) (q (q (q (q (w 0x1d1c4b685530fb6 0x2443ee87d312a2 0x21f2045c1b70fea 0xde43fb40b39482) (w 0x8c3d6807f0166 0x22c3ec80910fba 0x2fe0d0835e8117 0x2fc04b808506b9)) (q (w 0x25240ee87f7145e 0x1fc01187ad0116 0x188a042c0910fba 0x21604287f7145e) (w 0xb9c71685bb0fd5 0x8d453187ef1746 0x27743fb8085011e 0x7744a8874912a6))) (q (q (w 0x6dc3fa89490fae 0x2443ee80230f5a 0x21f2042c08b00fe 0x1fc04580851292) (w 0x2443ee80230f5a 0xf0c0c48c7a80ff 0x1fcc31482bb0bb6 0x1a0c3a9895b0eca)) (q (w 0x6dc3fa89510e9e 0x8c3d689490fa6 0x25243e981f71532 0x1d1c4b683070612) (w 0x17ec1bf82df12a2 0x1fd443e80b30fb2 0x1eb41da87db036e 0x8bc1d840858046)))) (q (q (q (w 0x19c3e985310b8e 0x105c3f5837d097e 0x149429385a51192 0x6dc3fa84fd032a) (w 0x19e03f87f7076a 0x19c30f857114d1 0x1fc04287f70fe6 0xcc19b87d680cf)) (q (w 0x25443f18aeb0f5a 0x1e9c10184bf04c6 0x1f4c3f58b6105be 0x1f641be83a10b1a) (w 0x23243f780790b76 0x16bc2d2860501be 0x1fd427186cb032a 0x21603f842d036e))) (q (q (w 0x1f8c3d683370065 0x1e9c25f826312a2 0x1fac5b082df0fae 0xdf41d0858d0fa6) (w 0x1e42dd87d906d6 0x181406f88c90fde 0x1b2c0ca85af0b4a 0x10b40db87f509c6)) (q (w 0x1e63f9808500fe 0x1fda032c10900c9 0x1f6c03387dd00f2 0xf601e824880cf) (w 0x1fc3f883e70919 0x1fd44a8874912a6 0x2740274079836e 0xc408880cf028e)))))))))) (q (q (q (q (q (q (q (q (q (w 0x26c1bd86c50c9e 0x1e43f7820d1962 0x191c1a987df0eca 0x133423f843f0bf6) (w 0x26643d680e105de 0x6dc3fa89510ea6 0x1f741c187d705ae 0x19c3ee804500ce)) (q (w 0x37c13e40318fa6 0x26644a487d702c2 0x6dc3fa89510ea6 0xc401187ad0fa6) (w 0x148c2dc81c0809f 0xf1422c85d70132 0xadc3f38e35070e 0x1fcc2d7862901ea))) (q (q (w 0x3aac3fb81fb0c66 0x8d41b882eb1cfe 0x1f5c16b804f0fde 0xc401187ad1292) (w 0x19c3ef87650fa6 0x1a0c3a9899912b6 0x6dc3fa89510e9e 0x1f741cb81ae8063)) (q (w 0x1f9a027c2d71bea 0x10542fa85af09fe 0x19a03cc7ef00fe 0xa840ca4085814e) (w 0x43c29082d3042a 0x25b420885730962 0x6dc3fa89510e8e 0x1f8a045c4dd031e)))) (q (q (q (w 0x19c03f808b171e 0x3843d682070bf6 0x2664018807915f6 0x6dc3fa89510ea6) (w 0x322045c0850fae 0x85c3c781eb0512 0x81c16b896d0a86 0x13c428d812c811f)) (q (w 0x23c5c787e30b16 0x22c3f587f7009e 0xd4c03f87df0eca 0x1a5c3a3870700ce) (w 0x306c16b8cb10bf6 0x1d244ee8595040e 0x1e457d80e10f5a 0x25443a989990062))) (q (q (w 0x2143eb81b70fea 0x1acc3fb40318fe6 0xc601887d900ce 0x13e31481a51bc5) (w 0xf42018c03114b5 0x26d43fd40678226 0xd2a03cc3b50682 0x210203fc001040e)) (q (w 0x21600087ff066a 0x25b404381c3060d 0x173c3c2868f099a 0xfd448782a1042a) (w 0xb7c1b7804f1162 0x16440188e69112e 0x32642fd82b30406 0x16bc49681571036))))) (q (q (q (q (w 0x13e28a893701be 0x31d461e868d0449 0x1a5c4ee85cf18e2 0x22e10187530e92) (w 0x13340558055116d 0x174c045860f0c12 0x21ec32b87230e76 0x15615982030b2a)) (q (w 0x246c23889330289 0x174c04586090bf2 0x195c391890f0e76 0x80c2ca82b300aa) (w 0x22e56f88b080ab 0x246c209827f136d 0x4dc12e808a811f 0x6fc3e8408b9272))) (q (q (w 0x982045c9390116 0x18a411e80550c52 0x206c045847f126e 0x13c6b4405582ae) (w 0x13e43d808b09c6 0x243c01187d11482 0xc202ac92d00aa 0x74c018408b8a2a)) (q (w 0x15461d88b08123 0x37c707404f809e 0x13e0bd804e80ab 0x26e15981ff1c81) (w 0xaa444b8b631ad1 0x2a5c32c837d0ada 0x23543d4850b12b6 0x166c30487531332)))) (q (q (q (w 0x276027885d00a2 0x225c618825504e1 0x8d454582b303fe 0x18243a986a51332) (w 0x13c42e80510b36 0x225c4bf8104814f 0xdf42b682a90516 0x22c454b8659013a)) (q (w 0x142c34b895b014e 0x1d4c4cc88d50f52 0x2174028859b0c12 0x81c68b409d809e) (w 0x266443d809d125a 0x18243a489dd0ea6 0x13c42e80510b36 0x3642cd8c3e813b))) (q (q (w 0x24b2053c04f10ba 0x7d43e880a7046a 0xdb41bb88b1112e 0x26644ee809d06e6) (w 0x166c30487530e92 0x21ec027885d00a2 0x25ec3e8409d926e 0x217411e803b01b2)) (q (w 0x14f429840ab809e 0x8dc2ac82150b72 0x24dc2c8897f027a 0x13c42e892d040e) (w 0x190c4b08683047a 0x23a2055c0ab0d5e 0x36dc5d2891b0c6a 0x2e3456840b3926e)))))) (q (q (q (q (q (w 0x217410380b30fa2 0x2b146d540b3809e 0x24e405988b10cfa 0x2ac48780e7121e) (w 0x24e4027885d125a 0x10f447440ab82f6 0x24dc027885d09de 0x21ec04e80aa8167)) (q (w 0xccc12e409d8116 0x2a9449c80ab81d6 0x166c15a8284817f 0x24dc02880b31272) (w 0x36401d81d10e92 0x246a059c04f10ba 0x132425f88e90cc6 0x260c01d40c98976))) (q (q (w 0x217402880e70192 0x24e42cd8285009e 0x2cc3e8832b0b52 0x22c49b80bf1162) (w 0x185429b81b88077 0x2ac45840b3865a 0x29a055c03b0166 0x1d4c3a4899913ba)) (q (w 0x166c11a860d125a 0x7d401887d1126e 0x22c401d805102e2 0x21740558939154a) (w 0x165422940a7809e 0x1f44496890f040e 0x14407f823507ea 0xec16c804f10ba)))) (q (q (q (w 0x2ac49c8aa51162 0x96205fc04f10ba 0x7d405387d1098e 0x2a9445880bf112e) (w 0x27401d80ab1272 0xcc4075403b90f6 0x206c43d8aa50042 0x594458409d8076)) (q (w 0xec40d887b013a 0x2174106823c813b 0x8c487892d009e 0x206c43d81651162) (w 0x2cc45840a78076 0x206c43d833101d6 0x18b45b440ab8076 0x21ec0b288b106e6))) (q (q (w 0x1d244ee858d1036 0x217401d82690cd6 0x277468b809d009e 0x2742c6866b0e92) (w 0xec134804f10ba 0x22c40a888968167 0xcc405580eb0df2 0x206c43d804f10ba)) (q (w 0x39c60e40ab8076 0x2ca064c90f017f 0x24e4027885d041a 0x2fc42e40cf8156) (w 0xb0401940eb809e 0x39ac47484f100c6 0x182c3a4895301d6 0xcbc0238575097e))))) (q (q (q (q (w 0x27402880230fa2 0x2ac49c804f10ba 0xec40d81511162 0xce067887b0202) (w 0x2ac49c80a70165 0xcc14240a7925a 0x2c3c1fa80c88067 0xc4588033112e)) (q (w 0x206c43d80a70fa2 0x13c42e892d0076 0x29e2c682688067 0x9a43358d130041) (w 0x217401981d10e92 0xec40d887b009e 0x121a019c92d013a 0x14143a48953017e))) (q (q (w 0x11a4027885d013a 0xcbc2d48939097e 0x21ec01d881b008e 0xc12540ab850a) (w 0x2ac1344003865e 0xec40d80330006 0xa0c1c7400390f6 0x30bc4b58dbb1b4a)) (q (w 0x8c14240ab81b2 0xc461788968167 0x13c42e8aa302a2 0xec40d80030fa2) (w 0x2cc45840bf90f6 0x18243a98999017e 0x14468989390b02 0x206c43d804f10ba)))) (q (q (q (w 0xc3e88269013a 0x294c109409d8076 0x2ce50184151156 0x8c458832900c9) (w 0x1f4404e80b3121e 0x206c43d80330006 0xddc04540038076 0x72c48f80308067)) (q (w 0x11444b86f90082 0xee001804f10ba 0x246c0878a6703a9 0x183447484bf0a56) (w 0x7444b68749049e 0x7641a0803b0d52 0x13c42e80511162 0x5ec496858d0006))) (q (q (w 0x307201dc3f5121e 0x2a946eb8753022a 0x217446a87a90076 0x5ec4968003009e) (w 0x24da01dc23b04d2 0x16e44ce404192fe 0x85401f854d0866 0xacc4bf83e7162e)) (q (w 0x104420b893701d2 0x138c1338d69013e 0x4dc00187a9183a 0x1c0c354896d03fe) (w 0x1a0c4b086430d62 0x23a427885950d5e 0x206c0e8874901da 0x243c027885d0076))))))) (q (q (q (q (q (q (w 0x2d6c25f891b07ea 0x7fc00182d705d6 0x13c42e803b1036 0x10201fc3f5121e) (w 0x12fc48d896f0436 0x23a4357864315d6 0xbac0e8874901da 0x206c0ff800305ae)) (q (w 0x243c027885d0076 0xec757404187ea 0x10401f892c8077 0xddc60e403b8076) (w 0x154027885d0076 0x114c10680548077 0x24dc2c68051050a 0xc16b803b0fa2))) (q (q (w 0xee126804f10ba 0x22c401d8d351271 0x1f4413d808f0046 0x387c27984ed121e) (w 0x21743d4861107e6 0x24e400182ff009e 0x37c10240038076 0xfe0e680308077)) (q (w 0x1c9c4cc849f0115 0x2f45ac4041818e 0x13e0738482808b 0x10e202ac05112cd) (w 0xa032c431173a 0x180c19c880103ae 0x2760288c44811f 0x22b2021c2010085)))) (q (q (q (w 0x216a04fc2af0276 0x3445140b3832e 0x27a4426400d921a 0x2004011880c817b) (w 0x48405e88fc817f 0x2f627181950772 0x83426380331db1 0x1e242648e2e8193)) (q (w 0x291c12b8162819f 0x12fc57540e986ae 0x21b44378d85142a 0x13241d440eb907e) (w 0x21b443387fd1b0a 0x80c4fa40ed907e 0x254c4ee814281ff 0x4160958a788203))) (q (q (w 0x42606d80d9109d 0x213c436803312b9 0x44e26686708223 0xa095c5710b75) (w 0x54052412d8a4a 0x4ee0b58612814b 0xd7a09ec1c90061 0x50e517809702ea)) (q (w 0x39a20a2c4e30345 0x4d461a415189c6 0x29640ec8a1d07aa 0x32c42a8159066e) (w 0x4fc56e89e90f92 0xc2dd80cd1226 0xbfc01d80c10b4a 0x3361fa89071722))))) (q (q (q (q (w 0x5420abc3750115 0x2e4424488550a2a 0x5460ab89290c52 0x544447837f025d) (w 0xc2097c5fb1252 0x4bc4548515019a 0x3b8c14a812a819b 0x1aa4489896d125a)) (q (w 0x241c6428d510302 0x14541fa84e30062 0xa095c8551722 0x42417941498292) (w 0x320a8c2e506e6 0x39e40554157876a 0x1454018837303e2 0x1e3477189030226))) (q (q (w 0x2ae001814d0c52 0x2ac1be85d10a71 0x1d4c4ad89990c8e 0x294314814d0cd6) (w 0x241c45c878d076a 0x32f427788da8157 0xc40a886af0c86 0x242c0eb82070326)) (q (w 0x243413b814b032e 0x241c00181370156 0x54607b890c8157 0x4720acc0ab0f86) (w 0x29b4021818702e6 0x1cd403d81a71436 0xc40fc80fb0392 0x1e3406a81151112)))) (q (q (q (w 0x163431480031172 0xed40528dd70ea6 0x10c4a4884e8087 0x8bc01e8cec8087) (w 0x18c021886d065e 0x1dc39a40438006 0x3734046805d02d2 0x176197822f19da)) (q (w 0x35408a813d1111 0x18a400188b90f1a 0x222203bcdd70ea6 0x33e40a18031030a) (w 0x1d4c4ad8077109e 0x3cc05286291bae 0xf41da82510546 0x164c001805d10da))) (q (q (w 0xd7a01ec04311b6 0x222401883ab02de 0x35d442780d5022a 0x2943148dd70ea6) (w 0x1e341da82490402 0x10c46d85931172 0x236001805d10da 0x222406a82f7109d)) (q (w 0x3ce39a81f9014a 0x1e341da803d011a 0x10c46d85931172 0xf6001805d10da) (w 0xb4c018810f0379 0x1d1c3a9896d022a 0x213c05286291bae 0x22e43c683b51aea)))))) (q (q (q (q (q (w 0x854001805d10da 0x213a046c03d045a 0x236c2c9807713a2 0xc02e886d0086) (w 0x23439a811d814a 0xf61da803d0452 0x15c07983b50239 0x22e43c683b5007a)) (q (w 0x21b402188db0b26 0xb201ec00300ba 0x3ec03d805707fe 0x4540fc80310e6a) (w 0x375c06a87531112 0x164c45c878d0c52 0x174436804311b6 0xf419d884f0006))) (q (q (w 0x2ac3e1890702b2 0x2360ac83b5014a 0x213c04680770149 0x174436803d0676) (w 0xed402188db0b26 0x2ac3e189070006 0xd84006403d82b2 0x10e1da86030006)) (q (w 0x21b403b80b1109d 0x15ec1da80a50086 0x8e410080248087 0x1ec0d38a1b005a) (w 0x5dc39a80fb00ae 0x83c08a88890062 0x22e43c682f7109e 0xbfc31480430af6)))) (q (q (q (w 0xb2012cdd70ea6 0x3ec02b807b1a06 0x222401881770e6a 0xcec427820f022a) (w 0x1d4c3a489dd004a 0x15ec45c878d1bae 0x9631480430a7e 0x15c121814f00a5)) (q (w 0x802016c32f0e6a 0xcbc1138b051aba 0x79c0f0888880a7 0x1d4c4ad83731cf2) (w 0xc45c878d0c12 0xc4314857b0bee 0x21b4029802d029a 0xf40218003004a))) (q (q (w 0x241c05587c302b2 0x960ac83b5014a 0x17441c7828b1a19 0x1d4c0da81ad0d2e) (w 0xdcc0448a7b0dae 0x1c44278051040e 0x18a445c878d06a6 0x367c483800d0576)) (q (w 0xed40ac80a50c06 0x3633d8025101a 0x1441b886370c11 0x534012c58d0c52) (w 0xed4052800d120e 0x14e201ec151005b 0xf43e184f7087a 0xc0a684ef11b6))))) (q (q (q (q (w 0x34016890d1216 0x13d434a8234801b 0x21b44858e23101a 0xb60a6800d12ee) (w 0x1cc17f826b1781 0x393201ec7c30c06 0xd8c2b780c3053a 0x356c77185611d6e)) (q (w 0x1a743114043874e 0x22541368e1080a7 0x9dc01e886d0086 0x3427788db0096) (w 0x53427b890b0b0a 0xb43e18003076a 0x664029403d8c06 0x184c13b81b3061e))) (q (q (w 0xf40f984150972 0x1f0c3018003001a 0xf60ab802d805a 0x3420a84ff0be9) (w 0x12e2d7800c8087 0x10e02580430f11 0x3b8c3118eb70d39 0xe42025c3a71ab6)) (q (w 0x7ec29c805381a2 0x1eac36b8a7b003e 0x8243148581031a 0x8d4052886d06e2) (w 0x22e43c683b50096 0xf402185f7001a 0xb4486814d0006 0x7ec1c28052801b)))) (q (q (q (w 0xdcc045401f803e 0x24ac4d88818805b 0x37c51c403d90f2 0x8c1fa800c8087) (w 0x14e31489288097 0x48202bc5230005 0x2f202ec84d059e 0x2162039c3f501be)) (q (w 0x2fbc09a4077802a 0xadc62b8dd680f7 0x324452408d8c52 0x3445140ab9086) (w 0x2f60a581448163 0x23a061c0d71b4d 0x13c4223408f867a 0x3460168a7a8193))) (q (q (w 0x125206ac4bd083d 0x35c02440f38bf2 0x3ee08f87fc8093 0x29a08ac9730465) (w 0x128401340a78b2a 0x4762fc89c0804f 0x50204dc3770135 0xb64118411f8c02)) (q (w 0x6e260801a827b 0x98a0a0c6290a21 0x8c02c4143898e 0x48e17f812280b3) (w 0x2ea0a2c4c903d9 0xdbc07440bb8982 0x37626580dc81d3 0xa0a7c61d0005)))))))) (q (q (q (q (q (q (q (w 0xe5c0014151873a 0x5661d7800282af 0xa0b1c3ad0005 0xe840014169873e) (w 0x5be2e1800282d7 0xa0b8c5710005 0x189400141738a4e 0x5de310800282eb)) (q (w 0xa0bdc6230005 0x3e401840038c3e 0x1c0bc810a8063 0x10a2003c51d001e) (w 0x102458380d50272 0x1ba41f585830996 0x20a007cad50e4a 0x25d4430408f811e))) (q (q (w 0x71444c877d01ba 0x191c38e896d0b06 0x22a456a87270d2e 0x23c44e88ad0296) (w 0x22b4454800f114a 0x23e0e2889d110e 0x26cc25880c51955 0x4b426d84b702f6)) (q (w 0x48c63f886081ab 0x71444380d5114a 0x48c003886081bb 0x192c06a80dd114a) (w 0x22740e2888708fe 0x1e11d808f0126 0x13bc00389731001 0x27c03a865a800f)))) (q (q (q (w 0x22a44b988010356 0x1d60e2814b115a 0x1d4003847f0229 0x5ea03ac13b000f) (w 0x344c430408f8a36 0x1df409286388127 0x26fc3dc84ef113a 0x22a404986130c06)) (q (w 0x24e003884300ea 0x24c4008b8d0cb5 0x12da06ac0071086 0x10402d40dd82a6) (w 0x218416b84ef113a 0x1c42188ad12ee 0x3543dc80931002 0x15340968412800f))) (q (q (w 0x10620b81710006 0x1e00380751151 0x1e00385170161 0x1d61038a43039d) (w 0x1d22049c3f50161 0x5440bd40d5802e 0x5ac0b4809681f3 0x45616f81428217)) (q (w 0x5da091c12d0005 0x4bc454413982c6 0x1c8468b412f90e6 0x4044e5413b8c82) (w 0x2a0a1c5930992 0x4b40bd4153825a 0x6060b989de82f3 0x32120c3c15102ed))))) (q (q (q (q (w 0x32120c6c0df1c26 0x125c2fa85510a1a 0x2012034c2fd00d2 0x61444782210172) (w 0xaec304875312b6 0x21cc4098ed50bf6 0x1c5c17b83250676 0x1a40f180fd01de)) (q (w 0xed4494818d05fa 0x1a60a5892b00a6 0xc5a05cc4dd02a5 0x290409740ef82c6) (w 0x78c03489491026 0x24aa034c3b507ea 0x78a034c069037e 0x1a603483b507ea))) (q (q (w 0x3f60348adf1151 0x22a2097c1db19c9 0x22a20a5c06915b6 0x24aa034c0691876) (w 0x1a443980fd019a 0x1a40a5881280d3 0x48c48940698076 0x6e00d8c7c819b)) (q (w 0x1a442a80330075 0x3f61a2892a8067 0xf3a095c0690255 0x21cc0ec832b02a2) (w 0x204c07e80330256 0xbc427788e081fb 0x24a440987c9120e 0xfd4034885505ae)))) (q (q (q (w 0x1a442a8b490066 0x24ac49482b301fa 0x223a095c8130076 0x358c48388e10482) (w 0x32b404184e509da 0xcc0958873065a 0x1f2403488551692 0x24ac49482b301fa)) (q (w 0x412041c8130076 0x20c5c8825300a2 0x2d2407e87c91026 0x1a442a80330076) (w 0x20c69a892a8107 0x6e070801a81fb 0x321471685a50199 0x1364096841a819b))) (q (q (w 0x1ac438180cc81c3 0xfd44838da31cda 0x5240b288730f92 0x1a442a80fd0106) (w 0xce019803b048e 0x22a4025820b1255 0x7c06840838066 0x14436b80a30f56)) (q (w 0x48c5a5401f805a 0x81400681711632 0x14c42a802d07ea 0xcc45480690106) (w 0x23143cc801f0b02 0xec49482b710aa 0x22a4034808300a6 0x5da006c08b0066)))))) (q (q (q (q (q (w 0x1a0c07a837d17c6 0x18243a9874f12b6 0xec49482b700a2 0x1a442a808300a6) (w 0x204a00fc0331152 0x2e44724858115de 0x20c0068873003e 0x22a402587c91252)) (q (w 0x16e4091400d8066 0x1e00388ae803f 0x2062019c4ef1269 0x16e40a0403b81ee) (w 0x4b4005812308be 0x2c0ac846a8097 0x27d42ba8861113a 0x16e40b8816f0032))) (q (q (w 0x4b426e812302f6 0x97c05889e9114a 0x81c003859507ea 0x1d4c4cc8d2280a7) (w 0x210a02ac59500aa 0x133402a405380a6 0x14c04380d90126 0x28da029c0071086)) (q (w 0x254c0a38487021e 0x1563a987490c8e 0x13404080a105c1 0x3082034c64d0e66) (w 0x1a427c863101a6 0x31d42ae8c3d003a 0x254c4ee8683048a 0x1d4c3a4874f0d2e)))) (q (q (q (w 0x12fc3068b8f1a7e 0x7610185950bf2 0x2184192815900bd 0x15d407f8b13113a) (w 0x5ec12f829f02e2 0x74452812d0246 0x1c44c877d026e 0x22b402d809f0406)) (q (w 0x2062ca813e80bf 0x2294091817104bd 0x21c2668d3f0102 0x24c02d800700be) (w 0x14e006808b00a6 0x85427780410241 0xaec437823f00b2 0x246448b879112ee))) (q (q (w 0x31aa02cc207005a 0x13bc039405f89c6 0x39c02c8e6b00be 0x1abc32186b10e06) (w 0x7bc0598207020e 0x206029808b001a 0x1d45e98beb08b1 0x20e16b811f0432)) (q (w 0x25b4016802310ce 0x39c73586a30d52 0xbc11f86b10e06 0x1abc32182af0a32) (w 0x21e2049c207020e 0x8c04984ef0106 0x1a8c354896d005a 0x1ac438180e71cd6))))) (q (q (q (q (w 0xabc28c802f047e 0x81c08386af0c86 0x1a2c328804c805f 0x73c143822507e2) (w 0x326c3b78bd3187a 0xbc17f8977126a 0x2041578519047e 0x39ac351802d0046)) (q (w 0x1abc321896100b2 0x1ac438180e703de 0x2cc0068207020e 0x41a017c0530116) (w 0x224052404d840e 0x16602681d10e92 0x180c03940818162 0x214403b8d97003a))) (q (q (w 0x27b404088450ee2 0x34045802f0b2a 0xbe02980b10046 0x39c1f5848b0ab5) (w 0x258410386b10e06 0x38ba040c04d0d5e 0x17c64d84e30082 0x343410a89610102)) (q (w 0x13435786430576 0x5c422740418166 0x104472857d0246 0x1343578961040e) (w 0x184401e40418166 0xa7c04b81270f3e 0x1374091817b06fa 0x4b4064800d040e)))) (q (q (q (w 0x14fc00f8562807b 0x4a45c3879f080e 0xf200fc4dd025a 0x10400f80330576) (w 0x1340f786a90e52 0x22c00680b300a2 0x14402c401f80a6 0x1d2c28240338162)) (q (w 0x21342ba81710096 0x5ec31484e3053e 0x7c01980770246 0x22c017812d09ba) (w 0x7e00680b100a6 0xfac23484bd0909 0x15d422f800a805f 0x5ec2dc829f0baa))) (q (q (w 0x246409684dd0246 0x1c84381873b005e 0x2402017c0c70e4a 0x2f4c13a856d00de) (w 0xabc4ad86a50776 0x59c27d403386ea 0x17941f784ab0c62 0x306c6ff855d00d2)) (q (w 0x1c14393874104ce 0x91462882190066 0xabc10180230b9e 0x6b42e240339932) (w 0x99c6ff83bb0bda 0x254c4ee86d317a6 0x1a44349896d0d3e 0x146c1be80330d1e))))))) (q (q (q (q (q (q (w 0xabc101800302ee 0x3c2019c46906ea 0x3264019803d82e2 0x24d401787a511a2) (w 0xa2019c00d055e 0x15d43a1809708c6 0x192014c4f10272 0x19e408187210056)) (q (w 0x1401485b9007a 0x340df8935055e 0x21e2002c4f1017a 0x239c48c80050066) (w 0x2f41578935005e 0x5c2002c1bf001a 0x48c43c80f11932 0xbc4738005004e))) (q (q (w 0xabc49a815f03de 0x2c4029808b017a 0x1600f81bf001a 0xb9406f84e300b9) (w 0x5da013c00d0b2a 0x1b4c6b0802986fa 0x9c11186570b72 0x9e314800d0b2a)) (q (w 0x4b400184e31d8d 0x1400a80270057 0x7c05880530116 0x14c0588023010e) (w 0x37c386400587ea 0x1eba00ac00509c6 0x9d200fc0bf0076 0x1a9413986fb03ca)))) (q (q (q (w 0x5f41f781b508c2 0x27543a980d301ca 0x2b7416a821f0286 0x203c2fc84bf023a) (w 0x18a406085a50246 0x200c058801f014e 0x150404583750ed2 0x3400282691002)) (q (w 0xd2002c3f5002a 0x5600385f90bf6 0x1d2200fc22b01dd 0x382013c24f0202) (w 0x25b44b088a5182e 0xe435486af097e 0xddc106804f0de6 0x14cc58e402f800e))) (q (q (w 0x101c087852b02b6 0x13c428d8cfd094e 0xa019c46900c6 0x5412f826502e2) (w 0x1c06b858d0476 0xbc4a48842806b 0x16340458027113a 0x16c006800701ae)) (q (w 0x2c4002823b002a 0xcc01a402f90c2 0x1c1c4cc804f1086 0x183444e87470ea6) (w 0x22c06b858d004e 0xbc1978047097e 0x5402d800d000e 0xfd405880050476))))) (q (q (q (q (w 0x9e2c680c2802b 0x1c0a280db0115 0x6c44a384ac805f 0x1542d0817107ba) (w 0x1df412f8a851842 0x1d244a987470e52 0xad43a9864717e6 0x1c26685fb0b1a)) (q (w 0x1364091812d01b6 0x2b74452403590c2 0xfbc017889d006a 0x13344ee89a707e2) (w 0x17ec15a874912a6 0x36c003858d10c2 0x22c00680150f72 0xfd400280b101ae))) (q (q (w 0xf9c030842a805f 0x14fc0078cd7113a 0x25c08784070266 0x5cc2848a4b19fa) (w 0x17e42c684cd0a36 0xc8c00f8469000e 0xc6c06289a8801f 0x16e42d580950bea)) (q (w 0x1c1c394800f0006 0xc8c12f8e2d0dfa 0x1ee406b858d0156 0x36c00388a50bf2) (w 0xbc04580b10f72 0x34002805b002a 0x82003c3f50056 0xe02007c23b1c46)))) (q (q (q (w 0x68a00ac03f0062 0xf4001401f80ae 0x155a015ce23003e 0x14fc2bc86af12c2) (w 0xf9c21b402f9d0e 0x18c0158103005e 0x24644c888e709e2 0x21e4073802d01ae)) (q (w 0x22c05e80b31c46 0xae0118087001e 0x43c29f857901b9 0xdf407888bf02e2) (w 0x1374091817b0b72 0x1aa4394802b025a 0x22c07388791d0e 0x3c0598051005a))) (q (q (w 0x21c71180d7017a 0x2524428400f8046 0x163471180728057 0x1406b800f005f) (w 0x2c40118087001a 0x8c0438949000e 0xc600280070162 0x1d4c3ba88630ba1)) (q (w 0xb407386090f56 0xd62c6862900a2 0x16e406b858d0939 0xa7c2ba800b08be) (w 0x1374096812302f6 0xe46eb8e5e8073 0x5ec1be808b006a 0x8c0438031025a)))))) (q (q (q (q (q (w 0x34058800f0c52 0xc600280d7000e 0x35c2508a41005d 0x340078031008e) (w 0x1c0588023010e 0xf40bb400f800a 0x7a408c863e805f 0xdf41838309050e)) (q (w 0x22c037806d005e 0x1a8c08f827104ea 0xb5c35486af12da 0xb41068db102c2) (w 0x1e9446882b7001a 0x35c48c8e250c02 0x8ec0108879001e 0x2c401180871c46))) (q (q (w 0x3892016c005000e 0x48c07881711b62 0x340108879005a 0x21c71180d70476) (w 0x1400380b10046 0xa40bf4021801e 0x1a0c72985b9056e 0x16343148dd70e9e)) (q (w 0x8c043802b0116 0x2a2014c0d7004a 0x292c087813301e6 0x8ec07d80030a36) (w 0xdd41e0402b88d2 0x54278800b02ea 0x1f419d802b0066 0x176c729845f0b72)))) (q (q (q (w 0x1d3c383895b0d06 0x17e43a687470ea6 0x21c014826f097e 0x18a415b80b10046) (w 0x16340078007004a 0x1406b800d0042 0xdd40468e5e8017 0x11c0bd837d0116)) (q (w 0x9400584a1025a 0x21c06b800f0042 0x1400680b10046 0x112002c3f5000e) (w 0xfac03a4007815a 0x2e00688e71b1a 0xd5c04d825b01d1 0x4ec2f486c30d42))) (q (q (w 0x2441e8400f8406 0xf340e38464802b 0x44204021879e 0x8e2c680d68003) (w 0x3c00f80c90015 0x2cc0f782df06da 0x1e9449a8879121a 0xd1419b881911a2)) (q (w 0xfd4085809906fa 0x140458157112a 0x138c021400b801a 0xc2848610803f) (w 0xd34012c0c10b4a 0x2462014c00b003e 0x16940918003173e 0x1c443c80f105be))))) (q (q (q (q (w 0x2c04380290672 0xfd40ab837d112a 0x6240dd400b800a 0x118c05b806b0306) (w 0x191446e8a990e86 0x1ac408688bf12da 0x81c1b680e70d52 0x203c3c8885100fe)) (q (w 0x404e81370132 0x1fec541854c8053 0x33f448f8215080e 0x25b43838999060e) (w 0x12fc30687470ea6 0x416f809d0052 0x2dc07183b68053 0x6ec3a184630b46))) (q (q (w 0x2a6446d81190236 0x19142618309060e 0x1aa43588b5b12da 0x1e3445c807f06da) (w 0x264406814d1206 0x32015c2df026e 0x12e2013c603004e 0x247c10a87fb0032)) (q (w 0x1d4c4b68999060e 0x263a00cc2df0e8e 0x104c00c860d049e 0xdb42618aea805b) (w 0x53448188db040e 0x2b1c306402f901a 0xb7c0178019005a 0x1ffa00cc413013a)))) (q (q (q (w 0x1e2016c8931932 0x1da018cc99027a 0xce01680310092 0xb401980311215) (w 0xac0c58028805b 0x41b780eb005a 0x146c096814f0116 0x55c1be83b5001a)) (q (w 0xf240b4810b02d6 0x27401383f5078e 0x7c0058005066e 0x22c00c80008053) (w 0xb40c584490b72 0xfd40ab837d001a 0x2c00f8337004e 0x42c01480c90826))) (q (q (w 0xdac41f4019800a 0x64015c0eb10be 0x2c01383f502ae 0x6600f8005066e) (w 0x1c3442680cf0751 0xb416f81711c5e 0x22c000836f01da 0x32400c84e30246)) (q (w 0x3419b801f0052 0x141fa810b02ae 0xf8c09840198016 0x4840048011025a) (w 0x2606f816d0026 0x2d8440780d50569 0x2406085a50246 0x22c26680db15ba))))))))) (q (q (q (q (q (w 0x21c1a684e300e2 0x2c30180270032 0x14006816b07ea 0x2e2d280c08013) (w 0x460b9852f00cd 0x15c0048ec702ed 0x20640a188068027 0x24009817a8033)) (q (w 0x54400880f88013 0x140c3800b000a 0x6c48640098012 0x1e9448c80b310f2) (w 0x20fc08a88508023 0x44011811313c6 0x4e00581228023 0x22c042836f0022))) (q (q (w 0xd0c06b823b001a 0x7c1a080870652 0xdf4004833507ea 0x52008c00502ae) (w 0x22ea00ac17b0302 0x8341bb88bf04f2 0x21e448681170982 0x4243d289190166)) (q (w 0x214404787668037 0x26642418111107e 0x18343a387530e0e 0x6c013809d0226) (w 0x341a980150212 0x21c1948343076a 0xcd41fa801f0682 0x1400881790012)))) (q (q (q (w 0x243409280ba802b 0x1e9448c80b310f2 0x2144057814c8037 0x44c30689e30e92) (w 0xdbc00d8027013a 0x5404580850212 0x341fa801102f2 0xd0c19a80d70476)) (q (w 0x241a080870652 0x3a004c01f000a 0x24d405981ef1b0a 0xdbc40c88d10f4a) (w 0x2162007c00d0002 0x1fec4228771003a 0x13c437981fd005e 0xac16f80070976))) (q (q (w 0xdbc15181db0012 0x1401b800d0002 0x21c05c8087004e 0x4605a800503b6) (w 0x44c015811503f9 0x3c01380110026 0x2640a8837d07ea 0x34000836f004a)) (q (w 0x241ea808b006e 0x140ab810b03b6 0x3e01081768003 0x142435e815d010d) (w 0x48c001807b0a36 0x225443c891905be 0x5ac0a8815706fa 0x9405683f500e2))))) (q (q (q (w 0x2c09180c10b4e 0x42c0ed83d5006e 0x14004800f0002 0x6406580d48007) (w 0x12ec27881550c1a 0x2b44e88007026a 0x5c407400796c2 0x36c15a8add0e92)) (q (w 0x2d84003808715f2 0x2c0918003004e 0xf540458037004a 0x42c00081db00e2) (w 0xfd4007815102d6 0x60048005001a 0x4097810b001d 0x62d780050012))) (w 0x84e31471 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2353632 : (runProg 6 (evenMask 217) (s2353632,get4 s2353632 0) p2353632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h63 h82 h89 h94 h116 h120 h122 h123 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u118 := (R (R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126) u128 128)
  have u110 := (R (R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u102 := (R u118 (R u110 (R u101 Z1939 101) 110) 118)
  have u46 := (R u110 Z2329 110)
  have u54 := (R u118 Z2753 118)
  have good : Claims4 f s2353632 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z876,(R Z1760 u102 102),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z305 7),Z4052,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),Z2126,Z3472⟩,⟨⟨Z482,(R Z4131 u63 63),Z482,Z482⟩,Z1358,(R u110 (R u101 Z2311 101) 110),Z3712⟩,⟨(R Z675 u46 46),Z1555,Z2652,Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4001,(R u1 Z45 1),(R u1 Z45 1)⟩,Z938,Z1825,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4069,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1177,Z2170,Z3530⟩,⟨⟨Z522,(R (R Z4149 u48 48) u120 120),Z522,Z522⟩,Z1421,Z2409,Z3778⟩,⟨(R u71 Z746 71),Z1589,Z2700,(R Z3931 u120 120)⟩⟩,⟨⟨⟨Z155,Z4018,Z155,Z155⟩,(R Z994 u28 28),(R u37 Z1880 37),Z3333⟩,⟨⟨(R u65 Z422 65),(R Z4089 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1205,Z2227,Z3589⟩,⟨Z557,Z1437,(R u57 Z2493 57),Z3832⟩,⟨Z788,Z1630,Z2843,Z3949⟩⟩,⟨⟨⟨Z186,Z4035,Z186,Z186⟩,(R Z1049 u5 5),(R Z2033 u48 48),Z3390⟩,⟨⟨Z456,Z4108,Z456,Z456⟩,(R u57 Z1250 57),Z2258,Z3645⟩,⟨Z599,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2594,Z3895⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),(R u57 Z2921 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,Z1773,(R (R Z3074 u28 28) u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4056,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1143 7),(R Z2141 u58 58),Z3501⟩,⟨⟨Z487,Z4135,Z487,Z487⟩,(R Z1364 u28 28),(R u126 (R u110 Z2358 110) 126),Z3718⟩,⟨(R u7 Z710 7),Z1564,Z2656,Z3919⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4005,(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,Z1842,Z3282⟩,⟨⟨(R u71 Z362 71),Z4073,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1187,Z2194,Z3563⟩,⟨⟨Z529,(R Z4154 u120 120),Z529,Z529⟩,Z1425,Z2420,Z3784⟩,⟨Z758,Z1594,(R u118 (R u101 Z2736 101) 118),(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z160,Z4022,Z160,Z160⟩,(R Z1017 u82 82),(R (R u101 (R Z1904 u69 69) 101) u102 102),Z3341⟩,⟨⟨(R Z436 u89 89),Z4093,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1219,Z2237,Z3608⟩,⟨(R Z570 u28 28),Z1441,(R u121 Z2519 121),Z3859⟩,⟨Z795,Z1638,(R Z2856 u120 120),Z3954⟩⟩,⟨⟨⟨Z191,Z4039,Z191,Z191⟩,(R Z1072 u69 69),(R u57 Z2067 57),Z3432⟩,⟨⟨Z460,(R Z4113 u63 63),Z460,Z460⟩,(R Z1309 u28 28),Z2263,Z3656⟩,⟨Z609,Z1503,Z2619,Z3899⟩,⟨(R u1 Z823 1),Z1724,(R u57 Z2925 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3992 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,Z1799,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4060,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1158 71),Z2145,Z3509⟩,⟨⟨Z496,(R Z4140 u48 48),Z496,Z496⟩,Z1373,(R u126 (R u110 Z2367 110) 126),Z3741⟩,⟨(R u7 Z723 7),Z1580,Z2660,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4009,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z958,(R Z1865 u116 116),Z3319⟩,⟨⟨(R u71 Z368 71),(R Z4078 u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1194,(R Z2217 u123 123),Z3569⟩,⟨⟨Z540,Z4159,Z540,Z540⟩,Z1429,(R u110 Z2463 110),Z3806⟩,⟨Z769,Z1600,(R u118 Z2786 118),Z3941⟩⟩,⟨⟨⟨Z178,Z4026,Z178,Z178⟩,(R Z1021 u116 116),(R u37 (R u7 Z1971 7) 37),Z3357⟩,⟨⟨Z446,Z4097,Z446,Z446⟩,(R Z1230 u120 120),Z2250,Z3615⟩,⟨Z577,Z1446,(R u121 Z2532 121),Z3863⟩,⟨Z799,(R (R Z1656 u94 94) u128 128),(R Z2880 u54 54),(R Z3959 u63 63)⟩⟩,⟨⟨⟨Z267,(R Z4043 u48 48),Z267,Z267⟩,(R Z1098 u54 54),(R u121 Z2093 121),Z3439⟩,⟨⟨Z470,(R Z4118 u48 48),Z470,Z470⟩,(R Z1313 u58 58),Z2267,Z3663⟩,⟨Z631,Z1511,(R (R Z2642 u116 116) u123 123),Z3903⟩,⟨(R u65 Z856 65),Z1732,(R (R u57 Z2929 57) u58 58),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3996,(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,Z1818,(R u57 Z3123 57)⟩,⟨⟨Z334,Z4065,Z334,Z334⟩,(R u71 Z1171 71),(R u110 Z2154 110),Z3519⟩,⟨⟨Z509,Z4144,Z509,Z509⟩,(R (R Z1390 u89 89) u123 123),(R u110 (R Z2377 u102 102) 110),Z3757⟩,⟨(R u71 Z739 71),Z1584,Z2664,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4013 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,(R Z1869 u116 116),Z3325⟩,⟨⟨Z387,Z4085,Z387,Z387⟩,Z1199,(R Z2222 u123 123),Z3575⟩,⟨⟨Z548,(R Z4166 u63 63),Z548,Z548⟩,Z1433,(R u110 Z2476 110),Z3826⟩,⟨(R Z780 u48 48),Z1622,Z2806,Z3945⟩⟩,⟨⟨⟨Z182,(R Z4030 u120 120),Z182,Z182⟩,Z1028,(R u101 (R u71 Z1997 71) 101),Z3384⟩,⟨⟨Z452,Z4103,Z452,Z452⟩,(R u57 Z1242 57),Z2254,Z3620⟩,⟨Z595,Z1470,(R (R Z2563 u54 54) u58 58),Z3875⟩,⟨Z803,(R u37 (R u1 Z1672 1) 37),Z2884,Z3963⟩⟩,⟨⟨⟨Z287,Z4047,Z287,Z287⟩,(R u118 Z1112 118),(R u121 Z2106 121),Z3458⟩,⟨⟨Z478,(R Z4125 u120 120),Z478,Z478⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2275,Z3690⟩,⟨Z652,(R Z1523 u62 62),Z2648,Z3907⟩,⟨Z868,Z1753,(R u57 Z3002 57),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3985,(R u65 Z19 65),(R u65 Z19 65)⟩,Z877,(R Z1761 u102 102),Z3052⟩,⟨⟨(R u7 Z306 7),Z4053,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1137 7),Z2132,Z3477⟩,⟨⟨Z483,Z4132,Z483,Z483⟩,Z1361,(R u101 Z2317 101),Z3713⟩,⟨(R Z678 u46 46),Z1556,Z2653,Z3915⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,Z940,Z1831,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z342 7),Z4070,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,Z2179,Z3531⟩,⟨⟨Z523,(R Z4150 u48 48),Z523,Z523⟩,Z1422,Z2411,Z3780⟩,⟨(R u71 Z748 71),Z1590,(R Z2722 u54 54),(R Z3932 u120 120)⟩⟩,⟨⟨⟨Z156,Z4019,Z156,Z156⟩,(R Z995 u28 28),(R u37 (R Z1888 u5 5) 37),Z3335⟩,⟨⟨(R u65 Z424 65),(R Z4090 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1209,Z2231,Z3593⟩,⟨Z559,Z1438,(R u57 Z2497 57),Z3833⟩,⟨Z790,(R Z1631 u28 28),Z2847,Z3951⟩⟩,⟨⟨⟨Z187,Z4036,Z187,Z187⟩,Z1051,Z2055,Z3412⟩,⟨⟨Z457,Z4109,Z457,Z457⟩,(R u57 Z1251 57),Z2259,Z3651⟩,⟨Z602,(R (R Z1499 u89 89) u125 125),Z2615,Z3896⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1703 65) 101),(R u57 Z2922 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,Z1787,(R (R Z3075 u28 28) u58 58)⟩,⟨⟨(R u71 Z319 71),Z4057,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1146 7),(R (R Z2142 u46 46) u58 58),Z3505⟩,⟨⟨Z488,(R Z4136 u120 120),Z488,Z488⟩,(R Z1365 u28 28),(R u110 Z2359 110),Z3721⟩,⟨(R u7 Z713 7),Z1565,Z2657,Z3920⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,Z948,Z1843,(R (R (R Z3288 u48 48) u62 62) u63 63)⟩,⟨⟨(R u71 Z365 71),Z4074,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1189,Z2195,Z3564⟩,⟨⟨Z531,Z4155,Z531,Z531⟩,Z1426,Z2427,Z3786⟩,⟨Z759,Z1595,(R u101 Z2738 101),(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z161,Z4023,Z161,Z161⟩,(R (R Z1018 u82 82) u116 116),(R u37 Z1906 37),Z3351⟩,⟨⟨Z440,Z4094,Z440,Z440⟩,Z1220,Z2238,Z3610⟩,⟨(R Z571 u28 28),Z1443,(R u121 Z2523 121),Z3860⟩,⟨Z796,(R Z1653 u94 94),Z2868,Z3955⟩⟩,⟨⟨⟨Z247,Z4040,Z247,Z247⟩,(R Z1073 u69 69),(R u57 Z2070 57),Z3433⟩,⟨⟨Z462,Z4114,Z462,Z462⟩,(R (R Z1310 u28 28) u58 58),Z2264,Z3658⟩,⟨(R Z621 u5 5),Z1505,Z2620,Z3900⟩,⟨Z833,Z1726,(R u57 Z2926 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3993,(R u65 Z33 65),(R u65 Z33 65)⟩,Z887,Z1813,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z328 71),(R Z4061 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1163 71),Z2147,Z3510⟩,⟨⟨Z499,Z4141,Z499,Z499⟩,Z1384,(R u110 Z2368 110),Z3753⟩,⟨(R u7 Z725 7),Z1581,Z2661,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4010 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z961,Z1866,Z3321⟩,⟨⟨(R u71 Z369 71),Z4080,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1195,(R Z2219 u123 123),Z3570⟩,⟨⟨Z541,(R Z4161 u63 63),Z541,Z541⟩,Z1430,(R u110 Z2465 110),Z3820⟩,⟨Z770,Z1603,(R u126 (R u118 Z2788 118) 126),Z3942⟩⟩,⟨⟨⟨Z179,(R Z4027 u48 48),Z179,Z179⟩,(R (R Z1022 u82 82) u116 116),(R u37 (R u7 Z1973 7) 37),Z3372⟩,⟨⟨Z447,Z4098,Z447,Z447⟩,(R Z1232 u120 120),Z2251,Z3616⟩,⟨Z579,Z1447,Z2537,Z3864⟩,⟨Z800,(R Z1657 u128 128),(R Z2881 u54 54),Z3960⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4044,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1100 u54 54),(R u121 Z2096 121),Z3446⟩,⟨⟨Z472,Z4120,Z472,Z472⟩,(R (R Z1314 u28 28) u58 58),Z2268,Z3665⟩,⟨Z635,Z1512,(R (R Z2644 u116 116) u123 123),Z3904⟩,⟨(R (R Z859 u82 82) u89 89),Z1734,(R u121 Z2942 121),(R Z3976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3998 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,Z1819,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z337 7),Z4066,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1172 71),(R u110 Z2156 110),Z3521⟩,⟨⟨Z512,(R Z4146 u63 63),Z512,Z512⟩,(R (R Z1391 u89 89) u123 123),Z2382,Z3763⟩,⟨(R u71 Z740 71),Z1585,Z2665,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4014,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z970,(R Z1870 u116 116),Z3327⟩,⟨⟨(R u1 Z389 1),Z4086,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1200,Z2223,Z3577⟩,⟨Z550,Z1434,(R Z2486 u128 128),Z3828⟩,⟨(R Z783 u48 48),(R Z1627 u28 28),Z2810,Z3946⟩⟩,⟨⟨⟨Z183,Z4031,Z183,Z183⟩,Z1032,(R u101 (R u71 Z1999 71) 101),Z3385⟩,⟨⟨Z453,Z4105,Z453,Z453⟩,(R u57 Z1244 57),Z2255,Z3635⟩,⟨Z596,(R (R Z1494 u89 89) u94 94),(R Z2565 u58 58),Z3881⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),(R Z2885 u54 54),Z3964⟩⟩,⟨⟨⟨Z290,(R Z4049 u63 63),Z290,Z290⟩,(R (R Z1123 u82 82) u94 94),(R u121 Z2109 121),Z3469⟩,⟨⟨Z479,Z4126,Z479,Z479⟩,(R (R (R Z1338 u82 82) u89 89) u122 122),(R Z2299 u46 46),Z3691⟩,⟨Z653,(R Z1524 u62 62),Z2649,Z3908⟩,⟨Z869,Z1754,(R u57 Z3003 57),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,Z878,(R Z1763 u102 102),Z3058⟩,⟨⟨(R u7 Z315 7),Z4054,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1139 7),(R (R Z2138 u46 46) u58 58),Z3488⟩,⟨⟨Z485,(R Z4133 u48 48),Z485,Z485⟩,(R Z1362 u28 28),(R u101 Z2320 101),Z3715⟩,⟨(R u110 Z685 110),Z1558,Z2654,Z3916⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4003,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,Z1839,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4071,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1183,Z2191,Z3534⟩,⟨⟨Z525,(R (R Z4152 u48 48) u63 63),Z525,Z525⟩,Z1423,Z2414,Z3782⟩,⟨(R u71 Z749 71),Z1591,(R u118 (R u101 Z2729 101) 118),Z3933⟩⟩,⟨⟨⟨Z158,Z4020,Z158,Z158⟩,(R Z996 u28 28),(R u101 Z1898 101),Z3337⟩,⟨⟨(R u65 Z428 65),Z4091,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1210,Z2232,Z3601⟩,⟨Z564,Z1439,(R u57 Z2503 57),Z3854⟩,⟨Z791,(R Z1632 u28 28),Z2850,Z3952⟩⟩,⟨⟨⟨Z189,Z4037,Z189,Z189⟩,Z1054,(R (R Z2058 u102 102) u120 120),Z3424⟩,⟨⟨Z458,(R Z4110 u120 120),Z458,Z458⟩,Z1288,Z2261,Z3652⟩,⟨Z605,Z1501,Z2616,Z3897⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,Z1788,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨(R u71 Z320 71),(R Z4058 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),(R (R Z2143 u46 46) u58 58),Z3506⟩,⟨⟨Z491,Z4137,Z491,Z491⟩,(R Z1366 u28 28),(R u126 (R u110 Z2361 110) 126),Z3722⟩,⟨(R u7 Z714 7),(R Z1577 u63 63),Z2658,Z3921⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4007,(R Z87 u82 82),(R Z87 u82 82)⟩,Z950,Z1844,Z3317⟩,⟨⟨(R u71 Z366 71),(R Z4075 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1191,Z2196,Z3566⟩,⟨⟨Z535,(R Z4157 u63 63),Z535,Z535⟩,Z1427,Z2430,Z3789⟩,⟨Z761,Z1597,(R u101 Z2742 101),Z3939⟩⟩,⟨⟨⟨Z163,Z4024,Z163,Z163⟩,(R (R Z1019 u82 82) u116 116),(R u37 Z1912 37),Z3352⟩,⟨⟨Z443,(R Z4095 u120 120),Z443,Z443⟩,Z1222,Z2239,Z3613⟩,⟨(R Z572 u28 28),Z1444,(R u121 Z2525 121),Z3861⟩,⟨Z797,(R (R Z1654 u94 94) u128 128),Z2877,(R Z3956 u120 120)⟩⟩,⟨⟨⟨Z261,Z4041,Z261,Z261⟩,(R Z1075 u69 69),(R u57 Z2074 57),Z3434⟩,⟨⟨Z467,Z4115,Z467,Z467⟩,(R (R Z1311 u28 28) u58 58),Z2265,Z3660⟩,⟨Z626,Z1506,Z2639,Z3901⟩,⟨(R u65 Z849 65),Z1728,(R u57 Z2927 57),(R Z3973 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3994,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,Z1814,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z330 71),Z4062,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),(R u110 Z2148 110),Z3512⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,(R Z1388 u89 89),(R u126 (R u110 Z2371 110) 126),Z3754⟩,⟨(R u71 Z733 71),Z1582,Z2662,(R Z3925 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4011,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z964,(R Z1867 u116 116),Z3322⟩,⟨⟨(R u71 Z370 71),Z4081,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1196,(R Z2220 u123 123),Z3572⟩,⟨⟨Z545,(R Z4162 u120 120),Z545,Z545⟩,Z1431,Z2470,Z3823⟩,⟨Z772,Z1606,(R u126 (R u118 Z2797 118) 126),Z3943⟩⟩,⟨⟨⟨Z180,Z4028,Z180,Z180⟩,Z1023,(R u37 (R u7 Z1974 7) 37),Z3375⟩,⟨⟨Z450,(R Z4101 u63 63),Z450,Z450⟩,(R Z1234 u120 120),Z2252,Z3617⟩,⟨Z593,Z1468,Z2541,Z3866⟩,⟨Z801,(R (R Z1658 u94 94) u128 128),(R Z2882 u54 54),Z3961⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4045,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1102 u54 54),(R u121 Z2100 121),Z3452⟩,⟨⟨Z476,Z4122,Z476,Z476⟩,(R (R (R Z1335 u82 82) u89 89) u94 94),Z2269,Z3670⟩,⟨Z637,Z1514,(R (R Z2645 u116 116) u123 123),Z3905⟩,⟨Z865,Z1737,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3999,(R u1 Z39 1),(R u1 Z39 1)⟩,Z932,Z1820,Z3257⟩,⟨⟨(R u7 Z339 7),Z4067,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),(R u110 Z2161 110),Z3524⟩,⟨⟨Z514,(R Z4147 u48 48),Z514,Z514⟩,(R Z1392 u123 123),(R Z2404 u48 48),Z3775⟩,⟨(R u71 Z742 71),Z1586,Z2666,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4016 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z973,(R u37 Z1873 37),Z3328⟩,⟨⟨(R u65 Z415 65),Z4087,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1201,Z2225,Z3578⟩,⟨Z553,Z1435,Z2488,Z3829⟩,⟨Z785,(R Z1628 u28 28),Z2813,Z3947⟩⟩,⟨⟨⟨Z184,(R Z4033 u63 63),Z184,Z184⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),Z3386⟩,⟨⟨Z454,Z4106,Z454,Z454⟩,(R u57 Z1245 57),Z2256,Z3641⟩,⟨Z597,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2567 u54 54) u58 58),Z3890⟩,⟨Z807,(R u37 (R u1 Z1678 1) 37),(R u57 Z2919 57),Z3965⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z4050,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1129,Z2112,Z3470⟩,⟨⟨Z480,Z4127,Z480,Z480⟩,(R (R (R (R Z1339 u82 82) u89 89) u94 94) u122 122),(R u110 (R u101 Z2304 101) 110),Z3707⟩,⟨Z663,Z1553,Z2650,Z3909⟩,⟨Z873,Z1758,(R u57 Z3013 57),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,Z879,Z1765,(R Z3073 u58 58)⟩,⟨⟨(R u7 Z316 7),Z4055,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1141 7),(R (R Z2140 u46 46) u58 58),Z3500⟩,⟨⟨Z486,Z4134,Z486,Z486⟩,(R Z1363 u28 28),(R u110 Z2356 110),Z3716⟩,⟨(R Z699 u94 94),Z1559,Z2655,Z3917⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4004,(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,Z1840,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z344 7),(R Z4072 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1184,Z2193,Z3550⟩,⟨⟨Z526,Z4153,Z526,Z526⟩,Z1424,Z2418,Z3783⟩,⟨(R u71 Z751 71),Z1592,(R u118 (R u101 Z2732 101) 118),Z3934⟩⟩,⟨⟨⟨Z159,Z4021,Z159,Z159⟩,Z1002,(R u101 Z1901 101),Z3339⟩,⟨⟨(R u65 Z431 65),Z4092,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1213,Z2233,Z3603⟩,⟨(R Z569 u28 28),Z1440,(R u121 Z2516 121),Z3858⟩,⟨Z794,Z1637,(R Z2855 u120 120),(R Z3953 u48 48)⟩⟩,⟨⟨⟨Z190,Z4038,Z190,Z190⟩,Z1058,Z2064,Z3427⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,Z1305,Z2262,Z3653⟩,⟨Z606,Z1502,Z2618,Z3898⟩,⟨(R u1 Z821 1),Z1712,(R u57 Z2924 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,Z1791,(R (R Z3078 u28 28) u58 58)⟩,⟨⟨(R u71 Z321 71),Z4059,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),(R u110 Z2144 110),Z3508⟩,⟨⟨Z493,(R Z4139 u63 63),Z493,Z493⟩,Z1372,(R u126 (R u110 Z2365 110) 126),Z3724⟩,⟨(R u7 Z722 7),(R Z1579 u63 63),Z2659,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4008,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,Z1851,Z3318⟩,⟨⟨(R u71 Z367 71),Z4076,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1193,Z2201,Z3568⟩,⟨⟨Z538,(R Z4158 u120 120),Z538,Z538⟩,Z1428,(R u110 Z2462 110),Z3792⟩,⟨Z764,Z1598,(R u126 (R u118 Z2784 118) 126),Z3940⟩⟩,⟨⟨⟨Z164,Z4025,Z164,Z164⟩,(R (R Z1020 u82 82) u116 116),(R u37 (R u7 Z1962 7) 37),Z3353⟩,⟨⟨Z444,(R Z4096 u120 120),Z444,Z444⟩,Z1225,Z2243,Z3614⟩,⟨Z576,Z1445,(R u121 Z2529 121),Z3862⟩,⟨Z798,(R (R Z1655 u94 94) u128 128),Z2879,Z3957⟩⟩,⟨⟨⟨Z264,Z4042,Z264,Z264⟩,Z1076,(R u57 Z2080 57),Z3437⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,(R (R Z1312 u28 28) u58 58),Z2266,Z3661⟩,⟨Z628,Z1508,(R (R Z2641 u116 116) u123 123),Z3902⟩,⟨(R u65 Z853 65),Z1729,(R u57 Z2928 57),Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3995 u120 120),Z35,Z35⟩,Z919,Z1817,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4064 u63 63),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R u110 Z2150 110),Z3515⟩,⟨⟨Z503,(R Z4143 u120 120),Z503,Z503⟩,(R (R Z1389 u89 89) u123 123),(R u126 (R u110 Z2374 110) 126),Z3756⟩,⟨(R u71 Z736 71),Z1583,Z2663,(R Z3926 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4012,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z966,(R Z1868 u116 116),Z3323⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,Z1197,(R Z2221 u123 123),Z3574⟩,⟨⟨Z546,(R (R Z4164 u63 63) u120 120),Z546,Z546⟩,Z1432,(R u110 Z2474 110),Z3825⟩,⟨Z775,Z1620,(R (R u118 (R Z2802 u102 102) 118) u120 120),Z3944⟩⟩,⟨⟨⟨Z181,Z4029,Z181,Z181⟩,Z1025,(R u101 (R u71 Z1988 71) 101),Z3382⟩,⟨⟨Z451,(R Z4102 u63 63),Z451,Z451⟩,(R u57 Z1239 57),Z2253,Z3619⟩,⟨Z594,Z1469,(R (R Z2562 u54 54) u58 58),Z3868⟩,⟨Z802,(R u37 (R u1 Z1666 1) 37),(R Z2883 u54 54),Z3962⟩⟩,⟨⟨⟨Z284,(R Z4046 u120 120),Z284,Z284⟩,(R u118 Z1106 118),(R u121 Z2102 121),Z3456⟩,⟨⟨Z477,(R Z4124 u120 120),Z477,Z477⟩,(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122),Z2271,Z3689⟩,⟨(R Z647 u69 69),Z1517,(R Z2646 u123 123),Z3906⟩,⟨Z866,Z1752,(R u57 Z3001 57),(R Z3979 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4000,(R u1 Z43 1),(R u1 Z43 1)⟩,Z935,Z1822,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4068,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),(R Z2167 u122 122),Z3528⟩,⟨⟨Z515,(R Z4148 u48 48),Z515,Z515⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2406 u48 48) u63 63),Z3776⟩,⟨(R u71 Z745 71),Z1588,Z2667,Z3930⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,(R Z992 u28 28),(R u37 Z1879 37),Z3331⟩,⟨⟨(R u65 Z418 65),Z4088,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1202,Z2226,Z3579⟩,⟨Z555,Z1436,(R u57 Z2490 57),Z3830⟩,⟨Z787,(R Z1629 u28 28),(R Z2832 u63 63),Z3948⟩⟩,⟨⟨⟨Z185,Z4034,Z185,Z185⟩,(R Z1047 u5 5),Z2011,Z3388⟩,⟨⟨Z455,(R Z4107 u48 48),Z455,Z455⟩,(R u57 Z1248 57),Z2257,Z3644⟩,⟨Z598,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z2591 u82 82) u116 116) u122 122),Z3892⟩,⟨Z810,(R u101 (R u65 Z1692 65) 101),(R u57 Z2920 57),Z3966⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4051,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u7 Z1132 7),Z2117,Z3471⟩,⟨⟨Z481,(R Z4130 u63 63),Z481,Z481⟩,Z1341,(R u110 (R u101 Z2307 101) 110),Z3708⟩,⟨Z664,Z1554,Z2651,Z3910⟩,⟨Z875,(R Z1759 u102 102),(R u57 Z3014 57),Z3983⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2353632 ok2353632)
