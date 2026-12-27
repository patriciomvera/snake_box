import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2481618 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125357211287616) (lf 286725) (lf 286725)) (lf 8707709974640019669132) (lf 139103322218709) (lf 141303956250849)) (node (node (lf 2214731785) (lf 16644833376) (lf 2214731785) (lf 2214731785)) (lf 68723839311917) (lf 108203214782563847118798918) (lf 3391797)) (node (lf 88521223397525) (lf 1026932878649892996) (lf 139104127639725) (lf 3408241)) (node (lf 55528894275619) (lf 62128917192777) (lf 974947) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 17046683715) (lf 13221568645) (lf 13221568645)) (lf 62125695688745) (lf 69825498701915) (lf 3350935)) (node (node (lf 46732801122323) (lf 17047683198) (lf 46732801122323) (lf 46732801122323)) (lf 106115557138605) (lf 62129454227497) (lf 3178821)) (node (lf 4228112411) (lf 128106595131529) (lf 1957999) (lf 3539325)) (node (lf 125905692565637) (lf 6241820693) (lf 8389615723) (lf 13422362664))) (node (node (node (lf 110511187370117) (lf 15033172047) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607917) (lf 6510321697) (lf 3293455)) (node (lf 99516339626117) (lf 35738356162593) (lf 1117024664621465800) (lf 3342673)) (node (lf 35736342700049) (lf 1925339) (lf 140203773485287) (lf 14227767303)) (node (lf 1333122667527872520) (lf 6510256153) (lf 140754468700348) (lf 11543371820))) (node (node (node (lf 918820095555379332) (lf 125358553464916) (lf 918820095555379332) (lf 918820095555379332)) (lf 103915996881045) (lf 7181492323) (lf 3375401)) (node (lf 10805780617) (lf 55530505183301) (lf 68727060930661) (lf 3424613)) (node (lf 106113677861009) (lf 13758931085) (lf 13577312604388730732592) (lf 10201194520)) (node (lf 90673421238059478307651620) (lf 68725718605909) (lf 141304359002361) (lf 116560312827956)))) (node (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (lf 7449468971) (lf 139103322218653) (lf 9482770506747171569856)) (node (node (lf 10805715085) (lf 131956697071716) (lf 10805715085) (lf 10805715085)) (lf 68723570810909) (lf 131407277777095) (lf 3522869)) (node (lf 103914386186389) (lf 98530627489893313900199942) (lf 139104396091597) (lf 3539313)) (node (lf 29139809902597) (lf 101553901283135817486237712) (lf 811059) (lf 10469687324))) (node (node (node (lf 13221666949) (lf 13422477384) (lf 13221666949) (lf 13221666949)) (lf 62125695672361) (lf 69825364418591) (lf 3547567)) (node (lf 46730922074117) (lf 139101174472877) (lf 136904835916005) (lf 3227975)) (node (lf 14966595743) (lf 1044949476249747592) (lf 62129856897071) (lf 3441023)) (node (lf 1026915284114751620) (lf 14832803989) (lf 2072701) (lf 704552))) (node (node (node (lf 1155085) (lf 15435874383) (lf 1155085) (lf 1155085)) (lf 1080961229026328720) (lf 141302345474257) (lf 3408153)) (node (lf 810733705035423876) (lf 1441187619047604256) (lf 7315742763) (lf 3539285)) (node (lf 88521357631641) (lf 7315529805) (lf 9372026984762365821102) (lf 15435874311)) (node (lf 1342130966160039970) (lf 6376104027) (lf 69826975096895) (lf 123156845821996))) (node (node (node (lf 647215) (lf 138552693194836) (lf 647215) (lf 647215)) (lf 12148048020) (lf 13134550210374361710628) (lf 3522857)) (node (lf 50029859659795) (lf 55531042021381) (lf 68727060930605) (lf 3359079)) (node (lf 8264866511433774596240) (lf 1695823) (lf 141303419347177) (lf 123155503644696)) (node (lf 103915728511147) (lf 68725987057693) (lf 141304358969585) (lf 126455917625396)))) (node (node (node (node (lf 4630585349) (lf 14227767363) (lf 4630585349) (lf 4630585349)) (lf 1433771) (lf 139103053652125) (lf 3162371)) (node (node (lf 14026940553) (lf 131956831289446) (lf 14026940553) (lf 14026940553)) (lf 12953559197) (lf 1908841) (lf 3350935)) (node (lf 8117288054694580748428) (lf 15436726471) (lf 139104127590573) (lf 3187075)) (node (lf 55528894341157) (lf 123709085556881) (lf 7986798679) (lf 131951865233436))) (node (node (node (lf 581639) (lf 131954818023496) (lf 581639) (lf 581639)) (lf 62126769446953) (lf 140202699612319) (lf 3178765)) (node (lf 46732801122309) (lf 139100905971869) (lf 136904835915977) (lf 3244363)) (node (lf 1318945) (lf 745551) (lf 110620845065368920025317422) (lf 10200743943)) (node (lf 1892515) (lf 1540295950055694406) (lf 1711436586065559612) (lf 16107044904))) (node (node (node (lf 9887797112474236461060) (lf 2031695) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3557187603) (lf 1013431976714698912) (lf 3195163)) (node (lf 1302681) (lf 140750441906352) (lf 16040943787) (lf 3359067)) (node (lf 123705863954585) (lf 5167947789) (lf 62129856913489) (lf 17046683655)) (node (lf 15772000427) (lf 1810651) (lf 14093884496544902398014) (lf 16644407340))) (node (node (node (lf 1695889) (lf 15435874390) (lf 1695889) (lf 1695889)) (lf 12617859226) (lf 130307766132901) (lf 3309867)) (node (lf 119857371906203) (lf 125908377215173) (lf 59930162339885) (lf 3539303)) (node (lf 8265006124671490523280) (lf 909391) (lf 141303419314353) (lf 16644243480)) (node (lf 130303739125925) (lf 105180088500219139439820828) (lf 141304358904001) (lf 139650057355316)))) (node (node (node (node (lf 4630683653) (lf 15435874371) (lf 4630683653) (lf 4630683653)) (lf 26941189365801) (lf 9298167940976811278492) (lf 3252619)) (node (node (lf 1220629) (lf 16644964464) (lf 1220629) (lf 1220629)) (lf 16980091061) (lf 62129454243913) (lf 3473729)) (node (lf 8117414157133615890572) (lf 5436416069) (lf 9298240007368016167084) (lf 3416479)) (node (lf 125905692565667) (lf 132506252353681) (lf 2040040) (lf 11543085096))) (node (node (node (lf 40134926016521) (lf 14227767375) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783085) (lf 6510338141) (lf 3162383)) (node (lf 117108525703317) (lf 69823350956063) (lf 136905372803273) (lf 3178833)) (node (lf 35736342732825) (lf 1794253) (lf 132507192090799) (lf 12080021511)) (node (lf 1333091880732491784) (lf 6510272585) (lf 141304224522429) (lf 98967589650476))) (node (node (node (lf 95118293082253) (lf 17046683727) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136125460) (lf 1153045214430625952) (lf 3522845)) (node (lf 1677893641) (lf 565315) (lf 68727060930667) (lf 3490145)) (node (lf 123705863938201) (lf 14832771277) (lf 13577312605488510992432) (lf 98966247473176)) (node (lf 1053937981860438178) (lf 1794203) (lf 17181958382) (lf 12080144436))) (node (node (node (lf 1187857) (lf 17046683734) (lf 1187857) (lf 1187857)) (lf 35738221977645) (lf 129757741613220) (lf 3457325)) (node (lf 85837127537679366701088780) (lf 117111747289221) (lf 139104396091627) (lf 3211631)) (node (lf 1351717) (lf 1958095) (lf 9445818464107209818288) (lf 94568469331996)) (node (lf 6936768500368374268044) (lf 139103053766869) (lf 141304224751809) (lf 13893107776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456722931776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 123709890928797) (lf 141303956250817)) (node (node (lf 3288604689) (lf 138553498501216) (lf 3288604689) (lf 3288604689)) (lf 68723839311901) (lf 13208400242012188368994) (lf 3424565)) (node (lf 88521223397517) (lf 1026937276964839556) (lf 139104396091621) (lf 3441009)) (node (lf 29140078370853) (lf 62127843385361) (lf 974899) (lf 10469629980))) (node (node (node (lf 11074117765) (lf 13422420040) (lf 11074117765) (lf 11074117765)) (lf 62126769446959) (lf 69825498701911) (lf 3449251)) (node (node (lf 29139004497941) (lf 139654889193596) (lf 29139004497941) (lf 29139004497941)) (lf 106115557138589) (lf 57731139051561) (lf 3227973)) (node (lf 6375858207) (lf 1044949476249747652) (lf 62129856929895) (lf 3359103)) (node (lf 125906229436549) (lf 51132995510293) (lf 8389615707) (lf 647208))) (node (node (node (lf 110511187435657) (lf 15034081376) (lf 110511187435657) (lf 110511187435657)) (lf 132503030833297) (lf 53332555735073) (lf 3326223)) (node (lf 117108525670533) (lf 11806208975238779502624) (lf 1117024664621449416) (lf 3391829)) (node (lf 53330676293657) (lf 128657491869900) (lf 140203773452463) (lf 704519)) (node (lf 10920940892388331913224) (lf 5704851481) (lf 1153060608667254972) (lf 13892943916))) (node (node (node (lf 385041) (lf 126458065109076) (lf 385041) (lf 385041)) (lf 103366241058964) (lf 1876069) (lf 3408169)) (node (lf 88520954912905) (lf 55531042054213) (lf 62129722662989) (lf 3457381)) (node (lf 123705863905425) (lf 15906611405) (lf 132507192107217) (lf 13892780056)) (node (lf 90673421238057828838834188) (lf 68725718605853) (lf 141304359002353) (lf 12080300084)))) (node (node (node (node (lf 872488965) (lf 139650862661696) (lf 872488965) (lf 872488965)) (lf 7449600047) (lf 139103053717709) (lf 9482770506746634698944)) (node (node (lf 11879456909) (lf 16644866148) (lf 11879456909) (lf 11879456909)) (lf 68723570745373) (lf 16040927463) (lf 3244351)) (node (lf 121506572230797) (lf 98531217785703672605851654) (lf 139104396091565) (lf 3359091)) (node (lf 55528894308389) (lf 123709085556937) (lf 1666398940256026674) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (lf 35737416605713) (lf 105785658228184424664121374) (lf 3178761)) (node (lf 46732801155093) (lf 139101174472861) (lf 128108608659657) (lf 3342663)) (node (lf 1302683) (lf 1044949476249731208) (lf 69826572574767) (lf 3473791)) (node (lf 1026919682161262724) (lf 14295802005) (lf 68726792364093) (lf 15033172008))) (node (node (node (lf 24740152582149) (lf 15436734566) (lf 24740152582149) (lf 24740152582149)) (lf 1080969475564880016) (lf 141302345474209) (lf 3424537)) (node (lf 954848893111279748) (lf 1441187618913386528) (lf 109412288176133265261609002) (lf 3359063)) (node (lf 106113677910173) (lf 5436448781) (lf 9372026984762097385646) (lf 16107044871)) (node (lf 11745468587) (lf 6241869851) (lf 69826438225983) (lf 125355869110316))) (node (node (node (lf 9961593105864873607174) (lf 139652204838996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103366241058964) (lf 13134568224772871192612) (lf 3162411)) (node (lf 1270064574955216914) (lf 97926090784102505085681668) (lf 62129722466349) (lf 3408231)) (node (lf 8265006124671624773784) (lf 663631) (lf 141303419347153) (lf 125354526933016)) (node (lf 97318390292621) (lf 68725718556749) (lf 141304358969569) (lf 131953475846196)))) (node (node (node (node (lf 1409392645) (lf 704579) (lf 1409392645) (lf 1409392645)) (lf 16040452267) (lf 9298167940976811344076) (lf 3187075)) (node (node (lf 11879587985) (lf 16644882534) (lf 11879587985) (lf 11879587985)) (lf 16980123837) (lf 62129454243941) (lf 3375425)) (node (lf 8117414157133615939732) (lf 1646665) (lf 130307497500845) (lf 3219847)) (node (lf 55528894275589) (lf 132506252353737) (lf 17181909224) (lf 16644276252))) (node (node (node (lf 1122313) (lf 16644636744) (lf 1122313) (lf 1122313)) (lf 62125695639569) (lf 1008928926708908190) (lf 3195149)) (node (lf 83418980732527781374738436) (lf 139100905906333) (lf 136905372803301) (lf 3260747)) (node (lf 35736342749213) (lf 876623) (lf 110621361574202983892762670) (lf 10469212167)) (node (lf 1892527) (lf 6510272597) (lf 14020088513050138345532) (lf 2031656))) (node (node (node (lf 9887797121270329483268) (lf 2031823) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482805) (lf 1153045214564941984) (lf 3391773)) (node (lf 1294488) (lf 140750441906336) (lf 130857723322538) (lf 3277149)) (node (lf 123708011454623) (lf 7315628109) (lf 62129856716849) (lf 85772107743256)) (node (lf 11745452195) (lf 14832853147) (lf 14093884496544365527102) (lf 138550008840236))) (node (node (node (lf 1433759) (lf 16107044950) (lf 1433759) (lf 1433759)) (lf 12617859226) (lf 129757943210180) (lf 3326251)) (node (lf 1286173) (lf 117111478853765) (lf 68726792233005) (lf 3359083)) (node (lf 1351843) (lf 1712335) (lf 9445818464107210014928) (lf 138548666662936)) (node (lf 130304812884139) (lf 123709890978005) (lf 141304358772929) (lf 12885450816)))) (node (node (node (node (lf 4630814725) (lf 16107044931) (lf 4630814725) (lf 4630814725)) (lf 35737416622125) (lf 9298154428528259072156) (lf 3285391)) (node (node (lf 29138736029715) (lf 138554572243056) (lf 29138736029715) (lf 29138736029715)) (lf 12684992669) (lf 62129454243881) (lf 3506497)) (node (lf 1302559) (lf 44535120437257) (lf 8855504637150434525356) (lf 3441021)) (node (lf 125906229436579) (lf 1794261) (lf 17181909224) (lf 12080021544))) (node (node (node (lf 40134926082057) (lf 14228774996) (lf 40134926082057) (lf 40134926082057)) (lf 132503030849709) (lf 53332690051153) (lf 3211535)) (node (lf 99516071190661) (lf 1432179870104141854) (lf 1117024664621465828) (lf 3211601)) (node (lf 53328528777241) (lf 1925325) (lf 140203907735783) (lf 12885426183)) (node (lf 1333122667527872548) (lf 6510272537) (lf 139104127525053) (lf 105564659515436))) (node (node (node (lf 95118293049477) (lf 17047347326) (lf 95118293049477) (lf 95118293049477)) (lf 1387137825643986964) (lf 6913040483) (lf 3178785)) (node (lf 2214797321) (lf 581699) (lf 68726792478821) (lf 3514795)) (node (lf 106113677893777) (lf 15906513101) (lf 111225344864161882050265136) (lf 105563317338136)) (node (lf 1417261) (lf 1810525) (lf 17181958366) (lf 109963242962996))) (node (node (node (lf 1140957193) (lf 125359358771296) (lf 1140957193) (lf 1140957193)) (lf 35738221977629) (lf 1062977070777794724) (lf 3522861)) (node (lf 85837127663781805736280084) (lf 125907840311429) (lf 132507057873069) (lf 3285391)) (node (lf 29139809902627) (lf 1712209) (lf 9445818464106941382832) (lf 98966515908636)) (node (lf 8707709976289488486564) (lf 121510733455517) (lf 141304224686305) (lf 116561118134336))))) (node (node (node (node (node (lf 1335429) (lf 131954281152576) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 139103322218701) (lf 141303956119745)) (node (node (lf 5436088337) (lf 139653010145376) (lf 5436088337) (lf 5436088337)) (lf 33538661785629) (lf 13208400238713586335814) (lf 3473717)) (node (lf 121506840682651) (lf 1630279) (lf 132507057823949) (lf 3457393)) (node (lf 24741763391493) (lf 62128917192721) (lf 1007715) (lf 13892812828))) (node (node (node (lf 13221601413) (lf 13893173320) (lf 13221601413) (lf 13221601413)) (lf 35737416605737) (lf 69825498701855) (lf 3482023)) (node (lf 46731190542357) (lf 139101174472885) (lf 62129453998121) (lf 3342661)) (node (lf 10805829787) (lf 936859236700815496) (lf 69826572574827) (lf 3383707)) (node (lf 810742502000967812) (lf 1531274456545656852) (lf 8523833451) (lf 1695784))) (node (node (node (lf 83572548509828) (lf 15301640271) (lf 83572548509828) (lf 83572548509828)) (lf 132504104607889) (lf 12986944728738600452128) (lf 3457297)) (node (lf 117110136348821) (lf 1441187619047702576) (lf 1925227) (lf 3424597)) (node (lf 53330676293649) (lf 1679437) (lf 9372026984762366017742) (lf 15033171975)) (node (lf 1400875) (lf 6510157849) (lf 139104060407996) (lf 116559775957036))) (node (node (node (lf 647185) (lf 131955623329876) (lf 647185) (lf 647185)) (lf 12617949348) (lf 13134568226422340206660) (lf 3424553)) (node (lf 87971199090824) (lf 55530236715013) (lf 62129722662957) (lf 3506533)) (node (lf 123708011454617) (lf 14832738445) (lf 141303419363561) (lf 116558433779736)) (node (lf 90673421238059478307602444) (lf 68725987057749) (lf 141304359002337) (lf 123157382692916)))) (node (node (node (node (lf 1409359877) (lf 13422362691) (lf 1409359877) (lf 1409359877)) (lf 1450159) (lf 121510330736797) (lf 9482770504547611443392)) (node (node (lf 10805715081) (lf 138553766936676) (lf 10805715081) (lf 10805715081)) (lf 12953559221) (lf 16040911047) (lf 3277119)) (node (lf 121508719763613) (lf 13826064583) (lf 132507057627309) (lf 3252619)) (node (lf 55528088969221) (lf 132505178579145) (lf 8523800679) (lf 125354795368476))) (node (node (node (lf 7231862348606289805445) (lf 125357748158536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446957) (lf 140202833862875) (lf 3211529)) (node (lf 29139004465157) (lf 103915996946589) (lf 136905372803303) (lf 3162443)) (node (lf 14966579355) (lf 647245) (lf 69826438324327) (lf 3506559)) (node (lf 1026919682631049348) (lf 120960574849172) (lf 1711436586065690716) (lf 15301640232))) (node (node (node (lf 24740957921293) (lf 16107044943) (lf 24740957921293) (lf 24740957921293)) (lf 1080969475564863632) (lf 141302345375905) (lf 3490073)) (node (lf 954862087519273109) (lf 141300197728417) (lf 16040960235) (lf 3490135)) (node (lf 123705863954589) (lf 6241755205) (lf 1974385) (lf 2031623)) (node (lf 11611234467) (lf 12765696389844770185242) (lf 14093884496544902529118) (lf 126455380754476))) (node (node (node (lf 1302673) (lf 15033172054) (lf 1302673) (lf 1302673)) (lf 1540266) (lf 13134568226422339960868) (lf 3195179)) (node (lf 10671595675) (lf 117111747322053) (lf 68726792429645) (lf 3424615)) (node (lf 8265006124671624773776) (lf 647239) (lf 132507057660081) (lf 126454038577176)) (node (lf 130304007577771) (lf 68725718556701) (lf 141304358969537) (lf 16644472884)))) (node (node (node (node (lf 2483134469) (lf 15033172035) (lf 2483134469) (lf 2483134469)) (lf 1958063) (lf 8265136760400524181660) (lf 3195139)) (node (node (lf 14027071633) (lf 138553901154406) (lf 14027071633) (lf 14027071633)) (lf 12685058221) (lf 57731273498697) (lf 3408193)) (node (lf 8117414157133615939724) (lf 5436416071) (lf 139104127393965) (lf 3375485)) (node (lf 88255274378863047984037892) (lf 123709085524113) (lf 17181909224) (lf 138548935098396))) (node (node (node (lf 22541666164741) (lf 138551887888456) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446929) (lf 1144036915530023070) (lf 3244301)) (node (lf 86321931657349) (lf 9298023808193998979228) (lf 132506789388489) (lf 3293515)) (node (lf 35736342749209) (lf 12175328519692063703106) (lf 132507192090855) (lf 327687)) (node (lf 15436464290) (lf 5839167561) (lf 1711436585126035516) (lf 16912449576))) (node (node (node (lf 9887797121271134789636) (lf 16912449615) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 33538661720085) (lf 9445746397716005126304) (lf 3440925)) (node (lf 1253401) (lf 1153027620096835744) (lf 1941613) (lf 3277151)) (node (lf 88521223381137) (lf 6241755149) (lf 62129722499121) (lf 10200875032)) (node (lf 15772016811) (lf 1827035) (lf 14093884494345342271550) (lf 139649520484396))) (node (node (node (lf 1695919) (lf 2031702) (lf 1695919) (lf 1695919)) (lf 1392794) (lf 129757943210148) (lf 3391789)) (node (lf 18143888187405) (lf 125907571875973) (lf 110016382146554406048989228) (lf 3309933)) (node (lf 11476967587) (lf 1695943) (lf 9445818464107210014896) (lf 139648178307096)) (node (lf 130303739125901) (lf 139103322218715) (lf 141304224751857) (lf 109964048269376)))) (node (node (node (node (lf 10000343173) (lf 2031683) (lf 10000343173) (lf 10000343173)) (lf 62125695688749) (lf 9298167940976408625308) (lf 3293443)) (node (node (lf 46730922074131) (lf 139654083887216) (lf 46730922074131) (lf 46730922074131)) (lf 16980091053) (lf 57731273269289) (lf 3522881)) (node (lf 4228128799) (lf 4899512329) (lf 9298240007368015970476) (lf 3473789)) (node (lf 99517413499013) (lf 1786068) (lf 17181909224) (lf 12885426216))) (node (node (node (lf 79791760533807327459983364) (lf 704591) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132504104607919) (lf 6510338129) (lf 3244303)) (node (lf 117108257235077) (lf 1432213954964602910) (lf 1080992019110461640) (lf 3244369)) (node (lf 35736342732817) (lf 1794255) (lf 132507192058031) (lf 13422362631)) (node (lf 10920940892388331913224) (lf 5839069209) (lf 140754468831452) (lf 11543273516))) (node (node (node (lf 112710479093893) (lf 14227783764) (lf 112710479093893) (lf 112710479093893)) (lf 11363464594523139899412) (lf 7181475939) (lf 3277089)) (node (lf 1261025489527668744) (lf 811075) (lf 59930565189677) (lf 3375461)) (node (lf 123705863938193) (lf 14832738501) (lf 13577312605488510795824) (lf 10201096216)) (node (lf 26941055131685) (lf 53332555817045) (lf 140754603065566) (lf 12080242740))) (node (node (node (lf 2214731789) (lf 126458870415456) (lf 2214731789) (lf 2214731789)) (lf 68723839311925) (lf 1892455) (lf 3178801)) (node (lf 85837127663781805736280076) (lf 125908377182341) (lf 139104127639781) (lf 3342703)) (node (lf 55528088969251) (lf 62127843418185) (lf 9445818463007429755056) (lf 105563585773596)) (node (lf 8707655931444491223180) (lf 139103053766813) (lf 141304224686273) (lf 12885606464))))) (node (node (node (node (node (lf 1327236) (lf 16644571200) (lf 1327236) (lf 1327236)) (lf 4228243499) (lf 123709890863261) (lf 141303419248833)) (node (node (lf 82209907429036952849055752) (lf 126459138850916) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 68723570810925) (lf 13208400242012188368966) (lf 3506485)) (node (lf 86322065875085) (lf 56630687899719) (lf 132507057823917) (lf 3482023)) (node (lf 55528357437477) (lf 101553310987325458780586000) (lf 1007667) (lf 116558702215196))) (node (node (node (lf 11074183301) (lf 116561655005256) (lf 11074183301) (lf 11074183301)) (lf 26941055115281) (lf 69825364451415) (lf 3514795)) (node (lf 29138736029701) (lf 106115557073053) (lf 132506789404901) (lf 3211591)) (node (lf 1319071) (lf 1044945627757707400) (lf 69826572574823) (lf 3408255)) (node (lf 1026919682631049378) (lf 14832804037) (lf 8523833435) (lf 14227767336))) (node (node (node (lf 109960827576452) (lf 15302516836) (lf 109960827576452) (lf 109960827576452)) (lf 1080969475564880044) (lf 123710025212113) (lf 3178773)) (node (lf 117110136283269) (lf 1441187619047702560) (lf 7449976939) (lf 3490133)) (node (lf 87046200935750735069642768) (lf 5436448837) (lf 8855513644349823500462) (lf 15301640199)) (node (lf 1342097980676988962) (lf 1794139) (lf 2089087) (lf 11543429164))) (node (node (node (lf 647199) (lf 16644735060) (lf 647199) (lf 647199)) (lf 12617949332) (lf 13134568226422340206628) (lf 3457321)) (node (lf 1269787) (lf 55531042086981) (lf 68727060930637) (lf 3539301)) (node (lf 123708011454609) (lf 8707854109071898083468) (lf 132507192074449) (lf 10201251864)) (node (lf 97318390292645) (lf 68725987057741) (lf 141304359002305) (lf 125356405981236)))) (node (node (node (node (lf 2483101701) (lf 1695811) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 139103053717661) (lf 9482761497348356702400)) (node (node (lf 11879456905) (lf 139653278580836) (lf 11879456905) (lf 11879456905)) (lf 12953559213) (lf 130857454854342) (lf 3326271)) (node (lf 6936696433977169445004) (lf 126457663258823) (lf 139104127590605) (lf 3449251)) (node (lf 29140078338053) (lf 132506252353741) (lf 8523800663) (lf 126454307012636))) (node (node (node (lf 73735) (lf 126457259802696) (lf 73735) (lf 73735)) (lf 35737416572945) (lf 140202833862815) (lf 3227913)) (node (lf 46732801187861) (lf 139100905971885) (lf 132506789404873) (lf 3195211)) (node (lf 1826975) (lf 876621) (lf 69826438291503) (lf 3539327)) (node (lf 1433763) (lf 6376054855) (lf 1711436586065690684) (lf 15435874344))) (node (node (node (lf 24740957888517) (lf 16107823216) (lf 24740957888517) (lf 24740957888517)) (lf 3557187619) (lf 1153045214564942032) (lf 3522841)) (node (lf 954862087519248516) (lf 106115489988768) (lf 15906726059) (lf 3539287)) (node (lf 106113677910169) (lf 7315497029) (lf 62129856946281) (lf 16912449543)) (node (lf 129204227498147) (lf 14967087323) (lf 14093884496544902529086) (lf 131952938975276))) (node (node (node (lf 1433745) (lf 15301640278) (lf 1433745) (lf 1433745)) (lf 1540250) (lf 130307766132933) (lf 3244331)) (node (lf 14698127515) (lf 112713432342661) (lf 68726792429613) (lf 3457383)) (node (lf 8265006124671624741008) (lf 778319) (lf 141303419314385) (lf 131951596797976)) (node (lf 103915460059301) (lf 68725718491165) (lf 141304358904033) (lf 138550545711156)))) (node (node (node (node (lf 4630618117) (lf 15301640259) (lf 4630618117) (lf 4630618117)) (lf 1450033) (lf 9298167940976811344028) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058205) (lf 57731273498665) (lf 3440961)) (node (lf 8117414155484147122316) (lf 44535120453641) (lf 9298240007368016167116) (lf 3391869)) (node (lf 99517413499043) (lf 132505178546321) (lf 2097401) (lf 139648446742556))) (node (node (node (lf 22541666230281) (lf 139651399532616) (lf 22541666230281) (lf 22541666230281)) (lf 91880723694654925561987088) (lf 1843297) (lf 3326221)) (node (lf 99516339658901) (lf 69823350956079) (lf 136904835899593) (lf 3342667)) (node (lf 53330676293663) (lf 1695949) (lf 140203907735787) (lf 11543085063)) (node (lf 26940786647049) (lf 5839167513) (lf 141304224653501) (lf 17046683688))) (node (node (node (lf 95117487743109) (lf 16913129596) (lf 95117487743109) (lf 95117487743109)) (lf 1387141674136125476) (lf 1153045214564843680) (lf 3490077)) (node (lf 2214797333) (lf 140750441808032) (lf 62129722712165) (lf 3318163)) (node (lf 106113677893785) (lf 7315496973) (lf 13577312605488510992464) (lf 94568200896536)) (node (lf 15771984035) (lf 14967070875) (lf 140754603065566) (lf 105565196386356))) (node (node (node (lf 113261375897744) (lf 16912449622) (lf 113261375897744) (lf 113261375897744)) (lf 1548349) (lf 127558718357668) (lf 3440941)) (node (lf 85835946946058649289785356) (lf 125908377247941) (lf 132507057873125) (lf 3162479)) (node (lf 1400995) (lf 1827023) (lf 8892402629997261095088) (lf 10469310492)) (node (lf 130304812884133) (lf 123709890977949) (lf 141304224751841) (lf 12885549120)))) (node (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (lf 35737416622121) (lf 1826911) (lf 3326211)) (node (node (lf 29139004465171) (lf 16913465468) (lf 29139004465171) (lf 29139004465171)) (lf 16980091037) (lf 62129454227529) (lf 3547567)) (node (lf 6375612447) (lf 5436416009) (lf 9298240007367613317292) (lf 3506557)) (node (lf 125906229502117) (lf 1744981) (lf 8523849851) (lf 548904))) (node (node (node (lf 84122371432581) (lf 1695830) (lf 84122371432581) (lf 84122371432581)) (lf 106114751766673) (lf 6510321745) (lf 3260687)) (node (lf 117110136316053) (lf 1581121) (lf 1117020816129425608) (lf 3293521)) (node (lf 53330676293661) (lf 1925327) (lf 140203907735727) (lf 1695751)) (node (lf 1333122667058069512) (lf 6510256201) (lf 140754468831420) (lf 109962706092076))) (node (node (node (lf 112711552966797) (lf 123159530176596) (lf 112711552966797) (lf 112711552966797)) (lf 1387141674136010772) (lf 6778806307) (lf 3178789)) (node (lf 10268876937) (lf 1613893) (lf 68726792478765) (lf 3391845)) (node (lf 123708011454621) (lf 15906480325) (lf 13577312605488242360368) (lf 109961363914776)) (node (lf 90671650296583557193433100) (lf 68725987057755) (lf 17114710238) (lf 13893009460))) (node (node (node (lf 5435957261) (lf 131956428636256) (lf 5435957261) (lf 5435957261)) (lf 35738221912093) (lf 61029942616135) (lf 3375413)) (node (lf 85837127663781805736230924) (lf 954875284611965060) (lf 130307900350637) (lf 3375473)) (node (lf 29140078338083) (lf 62128917192781) (lf 1007735) (lf 10469531676)) (node (lf 8707709976289488486540) (lf 123709890928845) (lf 141304224555201) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a452c22d0589 0x53403b48a782ea 0x1c4433e414d82ba 0x1c64340467d8c72) (w 0x22a631186828d03 0x16f2455c2a50b7d 0x1c3435848ad8802 0x22be00183350c2e)) (q (w 0x1a72361c7190d85 0x1c1c371469d8c52 0x119c459c6851163 0xc30c8616916b) (w 0x1854389863a8c2f 0x1a5a30cc00300d6 0x1c9437448b78e1e 0x115245dc6dd1173))) (q (q (w 0x1c6438b44558732 0x1a5245fc695117b 0x22fc16348c18e32 0x231631386c69187) (w 0x95a463c8a90e35 0x59c03b48c98316 0x64412b48cb82a6 0x25a467c287119b)) (q (w 0x234e0aa88d180b2 0x190a46ac18304ad 0x80a310c06b0c42 0x314135464380b2) (w 0x162e385858a91af 0x16c2385c16300ed 0x18a434448d987da 0x236e39286928d13)))) (q (q (q (w 0xd0a46ec4d50b7d 0x103c2e248df8a1e 0x238e0d1800691c3 0x4e416548e58336) (w 0x23a6293855891cf 0x1ca2475c027000d 0x1c8a476c6ed0e1e 0xa6413348ef8e4a)) (q (w 0x120a479c0bf11e3 0x239413248f58a4e 0x23e6248859891ef 0x2fc47dc8e504d1) (w 0x23fe152826691fb 0x1bb2480c29904c9 0x236c39146ed8e1e 0x992481c5cf11b7))) (q (q (w 0x23bc37f4905833e 0x24262ac85cd120f 0x1b62485c8bd0e01 0x22fc16546d98db6) (w 0x243e2548594921b 0x164a488c40f0b81 0xd0420c49138966 0x18ec38986ae922b)) (q (w 0x1bfa48bc06b066a 0x5cc47549198e4a 0x99448ec2671237 0x248609680f0923f) (w 0xb1246fc4fd11bd 0x1c3c37049239206 0x24961c984588dc3 0x19b22cec5f90b39))))) (q (q (q (q (w 0x1a0434a466d8e26 0x24a625b8598924f 0x1b7a495c5110b7d 0x1c3c33b48c19182) (w 0x1c6433a492d8d06 0x194638986508ceb 0x24be14483ed0b65 0x992498c50b0b7d)) (q (w 0x1c6436f4933854a 0x11b449bc701126b 0xbc423b49398ac2 0x79433a87009277) (w 0x19e63838678927b 0x18a432c493f8e3a 0xdcc1ba83288cb3 0x250e31286849283))) (q (q (w 0x16ba4a2c7070e39 0x13a449fc1e5127e 0x2526226816c928f 0x252e2cf84ef0b5d) (w 0x9924a6c53b0bb1 0xd742de494f855e 0x249c12f495186be 0x194a4aac2cb12a7)) (q (w 0x65c4a746538e32 0x255e0cb826a929f 0x256613c827d0fa5 0x164a4adc27d0ee5) (w 0x2464374495d8bc2 0x103c15585c08dd3 0x257e25c85929233 0x77c0f284c90391)))) (q (q (q (w 0x258614f85c08993 0x17024b1c12504dd 0x189c32b49658bc2 0x259e35783348caf) (w 0x11ca4b4c5270aad 0x72c136496b85e2 0x25be076826e92db 0x16c24b8c96d00ee)) (q (w 0x49c4a449738b0e 0x189c36383a49293 0x1b12363c6870c4f 0xe9438d86c58e1e) (w 0x9742c385b112eb 0x222a4bbc3e50d8e 0x95a4bcc7ed0316 0x25f6234897b9166))) (q (q (w 0x17424bfc5850b0e 0x174a4c0c5830b0e 0x5c22e9c5d50afe 0x1c6a0b5c16b00da) (w 0x231c2d741718e1e 0x260e2cf85ae8bab 0x261613783d70bbd 0x261e11a83850ac1)) (q (w 0x174a4c4c45b08cd 0xcd22e9c5270846 0x1da309c6130d5a 0xd0a4c5c093041e) (w 0x263e27c898d8a12 0x2646122823d00ed 0x11ca4c9c2930b81 0x1c9433f499589ee)))))) (q (q (q (q (q (w 0x34403b47238e46 0x266627c8572932f 0x17624cdc5030b79 0x12ac49d499d8a6e) (w 0x268615285c0933f 0x6844d1c199000d 0x18443888646934b 0x1a32059c0030166)) (q (w 0x1ac15e863f0df6 0x191e14682648c7f 0x6b237dc28704ad 0x1b2a0d3c1a7000a) (w 0x2ac12f41ad8e4a 0x1ab438886308d97 0xdfc1c2833500a2 0x50c48685ae8d5b))) (q (q (w 0x12cc3018594934f 0xe6c09580f09353 0x160c49149ab84ea 0x16142d749238b0e) (w 0x1b7c38b89ad88ce 0x1c5e45f82c48dbf 0x802385c1510e15 0x119a4d7c29d03a2)) (q (w 0x1b8c4d8c5b30b0a 0x1a1431186250e36 0x22dc32546238d06 0x26d617a84769367) (w 0x80a326c6db0c99 0x186c35949b780be 0x1ace369861b866a 0x11e20c2c1850385)))) (q (q (q (w 0x17e42e146d385ee 0x12dc2c949b98552 0x26f611889549377 0x26fe22d84e508cd) (w 0x11b24e0c0330385 0x198a4e1c2e3093e 0x1ac419a49c5926a 0x22de45b86648d63)) (q (w 0x11d24e3c5f71109 0x1c3c33249c9894e 0x272e45b81c28ccb 0x1ac35c87110c71) (w 0x18963128666939b 0x164a4e7c05f0401 0x31413349d18962 0x275605f826693a7))) (q (q (w 0xc1c4ebc45b0901 0x18ee31d806a93b3 0x192a314c6290c9d 0x13842d7464b8e1e) (w 0x1c3e15082648c9f 0x1aa371c9450dc5 0x1da11bc2370cfa 0x121233ec23f0472)) (q (w 0x242c2b04945860e 0x199a4eec5af13b7 0x135423c46679286 0x277e37184669287) (w 0x27862c385890b66 0x1b7a4f1c4030759 0x76413a46df8e32 0x62c25081c28e33))))) (q (q (q (q (w 0x165c25c860a93cb 0x9aa4f4c59913cf 0x1adc19a49eb852a 0x27b613e880a8d6f) (w 0x1824f7c3e90b61 0x22e4330406186ca 0x74071804493e3 0x14242de40e3811a)) (q (w 0x27d629d848e93e7 0x1a8a317c70d0c5d 0x184400146a38e1a 0x55408c46118e22) (w 0x167c2e849f780b2 0x27ee26881d893f3 0x5c634181710b61 0xce420b468384b2))) (q (q (w 0x12d42394417883a 0x27f61c08560883b 0x27fe27784e91111 0x15ea500c29104dd) (w 0x1eb2501c37906e6 0x95a502c1910306 0xc8a503c9e10c46 0x2d40724a0985be)) (q (w 0xd741ac83229417 0xd8c2668342941b 0x5c2507c57b0afa 0xc1450441718b3e) (w 0xb7c04c83a49413 0x284e33381ba9423 0x3cc20d4a1584b6 0x12bc29d857a8837)))) (q (q (q (w 0x286614782d4942f 0x9ba468c39711a1 0xd8c20943d387a6 0x28760c587ca9437) (w 0x16c250fc1cb04e1 0x2bc3414a218b3e 0x1c4432d46838512 0x245a32dc06b0c72)) (q (w 0x1762511c429084e 0x7340034a25899a 0x28a60c58888944f 0x28ae3aa818b0ed5) (w 0xa6c516c1d104d9 0x9544e080e4945f 0x231c12f42558132 0x7fa519c5b11463))) (q (q (w 0x176a1b2c36306ca 0xa3c1694a35879e 0x1abc38986f8946f 0xd0a357c3350a62) (w 0x234251cc51309fe 0x16c51348d18086 0x9b20fdc20303f6 0x28ee0038a27839a)) (q (w 0x28fe14d8a3d816a 0x8ee121823b00ed 0x1a2c5c7250b15 0x162412d4a4180b6) (w 0x291621685da9487 0x16ca523c58908cd 0xa6c4b84a498e36 0x292e290848292e3))))))) (q (q (q (q (q (q (w 0x185a30ac6150005 0x2936128824f0312 0x120a341c3ed0d05 0x27ea527c52708b6) (w 0xddc21949fb8426 0x10d61bb84348867 0x15222a5c3790a95 0xde42a2454986f2)) (q (w 0x151e1bc85468a8b 0x257a4c5c3791315 0xdac1c34a518c02 0xc260188308870f) (w 0xf2185c0310615 0xb64175403d805e 0x10ae1b7842a85d7 0x14c2299c3710a65))) (q (q (w 0xdac1c4453186e2 0x252604a89488713 0x1aba4d7c501135d 0xdac35646af86e2) (w 0x280e5018a0e8d5b 0xa30fc61f0005 0x18f403540038c3a 0x18e631c806a8c3b)) (q (w 0x21a035c64100d5 0x1ad419a40878c8a 0xf3636883cc866b 0xf32265c6f30995) (w 0x1c9426543cd8e4a 0x18f638386ee8997 0x21a320c7070e09 0x1b6c36640878e0e)))) (q (q (q (w 0x19ee34f867a8c8b 0x19aa334c69f0cd1 0x1c4437b466b8e22 0x18e638886388d3f) (w 0x1852319c7130c65 0x1c4c4b346158e26 0x1aa638686a88d6b 0xa35fc6d70d7d)) (q (w 0x1b5c03540038dae 0xcd636b833480d7 0x19ca31bc6910c6d 0x1a4434746738d22) (w 0x187e348861e8d1f 0xc2a184c2db0611 0xdb4184430b85b6 0xc2e1b6830a8613))) (q (q (w 0xc32187c375061d 0xdd4188430d86ea 0x7fc27d83428623 0x1ac427681948d23) (w 0x65630886170cbe 0x197e3bb818b0f19 0xf8c1f785a10d61 0x9c2366c5b50b5e)) (q (w 0x1ec2368c07701da 0x1b4236bc7ad09c2 0x1b461478239047e 0x1b6e12782510c2d) (w 0x25a377c0ef1401 0x19f2379c043072e 0x1bde14782cf01a2 0x190a382c54109a5))))) (q (q (q (q (w 0x1e7c30c47078536 0x4fc07d46198f46 0x1504247470d87d2 0x1c4e03682488e23) (w 0x17d4392c4ad0b25 0x11d41af82fe92cf 0x119a500c4a908ee 0x8b42b04a0f89aa)) (q (w 0x26fe0c389be94a7 0x29562b086650e05 0x1ffa52bc2290ac1 0x245a52cc5f90bee) (w 0x65c1324a5b86fe 0x297e27289c294bb 0x2352530c0ab04b1 0x1a531c6950d02))) (q (q (w 0xaa42e04a658182 0x17e42f0880a94cf 0x1f0c4c687ce94d3 0x89c02681e4931b) (w 0x29b601a81be94d7 0x29be01d84a50385 0x29c62108425122d 0x29ce2c685270b9d)) (q (w 0x11a246dc2c511b6 0xe0449c4a7585c6 0x22ba49cc22909ca 0x8542a44a778162) (w 0x12a423a4549891e 0x21bc0c387c694f3 0x29f649b855894f7 0x1e2a53fc8b70375)))) (q (q (q (w 0x119a540c1430272 0x1f7c1a14a83830e 0x2a1e33481c0950b 0x2a2622d849708cd) (w 0x2a2e15b82b90c39 0x29ba546c18312a9 0x60c50e4a8f8306 0x2a463fc8342943b)) (q (w 0x1762549c6a30c69 0x249c12b4a958a42 0x2a6627e85c4952f 0x21d254dc9070ab1) (w 0x149c4844a9d8b1e 0x135c2ac49098936 0x11742334a9f8a4a 0x16342e644d789ae))) (q (q (w 0x12c42cc4aa18a4e 0x2a9615482d29547 0x1732553c7a50685 0x1742554c37106de) (w 0xf32555c11d023e 0x17121eec3dd0842 0xdc42af4aad8a22 0x178c43f4aaf86d6)) (q (w 0x17ec4424ab18bca 0x6fa558cab1113a 0x3c0e04ab38076 0x4fc1634ab58376) (w 0x2ae60bc81ba956f 0x119a55dc6171515 0x1b6c358417d82fa 0x8a411887ba957b)))))) (q (q (q (q (q (w 0x2b064278342957f 0x70a561c50b0a2a 0xb7c23c4227844e 0x2b1e41d8342958b) (w 0xd0a564c143058d 0x27341c34acb90ae 0x1be637c8532939b 0x70a566c05b0059)) (q (w 0x1872567c035031a 0xd40c24ad18282 0x2b4e1168798830b 0x211440b8747122d) (w 0x2b5e255847495ab 0x16b20bec45f02f9 0xfc256cc3eb09ce 0xab43e443f18d66))) (q (q (w 0x50416546b38f16 0x206c48b4adb845e 0x208448b4add8e96 0xcd437a4adf8ea2) (w 0x8bc48b44f589ea 0x2b860cf870e8deb 0xfac09a820b122d 0xb2c16285a10b46)) (q (w 0x2b8e56d85af0b6a 0xb12572c66d0c75 0xb1a573c21f056e 0x2b9c48b81350572) (w 0x1ac422f861695d3 0x2bae10281ba88bf 0x2ba2576c45d1505 0x2b8c2ac4ae995b6)))) (q (q (q (w 0x8fc3214ae38462 0x190e11289a6847f 0x674577c197000d 0x1fa2579c26515e3) (w 0x165257ac7db0962 0x8c44734af78bda 0x2be61568af291cf 0x1e3a57dc5eb1375)) (q (w 0x8a44ee4afd94ca 0x18044924aff89d2 0x2c0e15182669603 0x95a582c4ef1505) (w 0x2c262d78b07918e 0x1732585c4e10316 0x16ba586c58f0846 0x13bc587c8b10e3a))) (q (q (w 0x1c6c5714b11960a 0x1a0445486410d2a 0x13840c586cb0d0a 0x2c4e485855895c7) (w 0x241c2ab4b159306 0x24342da4b178b9a 0x2bb626e8aec921b 0xcaa4cbc1b3132d)) (q (w 0x180c2cb4b198726 0x2c761e188349637 0x2c7e18486a90d61 0x48402986330c75) (w 0x114a590c0fb01fe 0x4bc0694b238262 0x2c9e11881c0964b 0x1192594c0270195))))) (q (q (q (q (w 0x12e41874b2b94fa 0x2cb63008593095a 0x96a597c17703b1 0x8445974b318326) (w 0x2cce1c68366965f 0x1a6259ac8bf0b5d 0x9943f04b378c82 0x39259cc27704fa)) (q (w 0x4dc1634b3b8262 0x9b414880f0967b 0x272c1654b3f84ea 0x2d0645b81c09397) (w 0x165a5a1c23114dd 0x17dc2e04b458bc2 0x17842ec4b478802 0x2d2e3348a6e9693))) (q (q (w 0x29ba5a6c66714dd 0x1ba42404b4f8452 0x2d461fc85c08dd3 0x9625a9c4e50ab1) (w 0x2bc1658b55924e 0x12942af4b57827e 0xc1c2404b598702 0x2d7601582fe96b7)) (q (w 0x296a544c18b1511 0x169c2e64a5b870a 0x2d8605b826696bf 0x71a5b1c0b901c9) (w 0x88c16441c782fa 0xac41334b65856e 0x2da6318805096cf 0x2d7423946398c72)))) (q (q (q (w 0xc1c2434b5d94f2 0x2db65aa8ac896d7 0x9a25b7c2810589 0x1b8c2da4b71817e) (w 0x5e413b846716e7 0xb1a5bac26904ce 0x35c36d8b779516 0x2de612f8257014e)) (q (w 0x26c06b861716ed 0x2a2c55582c681af 0x9642c186db0c3a 0x2de40c4817b01ae) (w 0x1a743448adb15ce 0x35e38a872111de 0xb2c2b08141070d 0x163c29389d896f3))) (q (q (w 0x2dee0cf826893b3 0x275a527c493149d 0x275e249858d0a4e 0xadc53988ed090d) (w 0x127c4ee48ed8a4e 0x12644b44b7d89c2 0x1a2412b4b7f8702 0x2e0e47789f89703)) (q (w 0x2e1612f8a4d04b1 0x2e1e2958525122d 0x2e2626c85a10b5d 0x2e2e24d85290abd) (w 0x2e3615b82b9122d 0x5e45c7c09904bd 0x2e46178899f075a 0x6240bd82510c29)))))))) (q (q (q (q (q (q (q (w 0x62c0dd4b938c76 0x2e5e1188b958942 0x62c236897f161d 0x2b8e2508ae29733) (w 0x16b25cdc4db0d61 0x276c2da4b9d8b0a 0x13840c5898893b7 0x2e7e52382569313)) (q (w 0x198c3408ba1926a 0x2e8e270818b13ca 0x185436d809b04b1 0x1b6a5d2c63b0c3a) (w 0x97c12b8ba7814e 0x2eae15c8ba49753 0x165a5d6c22913b5 0xcc0724baf8bda))) (q (q (w 0x2ece30089129763 0x2ed611781450595 0x1ac25dbc4a90b31 0x16c42d7835307be) (w 0x2eee2d185b09773 0x17ac2cb4bbd87be 0x2f062f48594977f 0xeb25e1c8bd0cc5)) (q (w 0xf8448b4bc58172 0x2740548614978f 0x2a62708b2a813b 0x280a54dca9b0b9d) (w 0x23c5808457079e 0xca40108045011a 0x2c0630083930646 0xfc2595c27704c9)))) (q (q (q (w 0x173c1e48353098e 0x260a5e4c5b113f2 0x4c416b4bcb8dc6 0x2f3e0a182ca979b) (w 0x2f462d084df0b5d 0x262a4fac4a713e9 0x2f4e16982d1024e 0x2f560ad814b00ed)) (q (w 0x11ca5ebc18b08d9 0x60430b4bd9894e 0x2f762c4846897b7 0x27c12c4bdf84ae) (w 0x64c36d861517c3 0x178c4a64be38302 0x3fc1e580ea97cb 0xf2e09380e481d7))) (q (q (w 0xbaa5f3c5430bb1 0x16ba350c6110d42 0x13bc37d8be98b0e 0xfbc5cd4beb8322) (w 0x25cc30b85af07c6 0x27c0568587049e 0x2e6e144825f04ae 0x1ac45ddc3e31775)) (q (w 0x2fbe4ef894a97db 0x16ba22fc45d08bd 0x96a5f8c5a109b6 0x2fce0c582510136) (w 0x9925fac5f105a1 0x214c4c74bf78336 0x237e42988de931f 0x9f45fcc2310589))))) (q (q (q (q (w 0x23bc51185d097f7 0x2df438a837d0706 0x2a6c292852b0b5e 0x167c2c784e1093e) (w 0x2ffe015800697fb 0x27ba3c2c7850685 0x9ec4044c018b3e 0xecc3d44c038512)) (q (w 0x301e3d387ab180b 0x1732604c0210605 0x124c2938969087a 0x1c74320871511de) (w 0x10e421f8b16887b 0x2c5e09580d2887f 0x302e52d85530995 0x1da4606c3b30ecd))) (q (q (w 0xedc4364c0f8eca 0x2172609c3c11823 0x3056609885f0776 0x124c2414c0f981e) (w 0x22e460cc45b182f 0x307629387151837 0x98a60fc52710c5 0x163460e4c21855a)) (q (w 0x180c4324c238b5a 0x180c43f4c258ff6 0x180c44e4c278ffe 0x16345274c298bda) (w 0x13842cf8c22949f 0x116c24984669847 0x1762616c4e11857 0x29644414c2f8a7e)))) (q (q (q (w 0x1fec2fc886894b3 0x1ff430188729863 0x180430288049867 0x202c2f48804986b) (w 0x17d44044c379852 0x17e444d4c39900a 0xb3a61ccc390c06 0x30b261dc29117aa)) (q (w 0x1f1261ec4e11796 0x1f5261fc7fb045a 0x2192620c7d30bc2 0x2272621c8690bea) (w 0x252a622c89b0bc2 0x17d443f4c478502 0xa641374c499106 0x313614b82669897))) (q (q (w 0x2c52627c5210ab9 0x14bc2e74c5189c2 0x1bfa297c58d056e 0x138424985591836) (w 0x260a629c58d0a4e 0x2c3c6164c5589d2 0x5e41344c5789c2 0x316e58b827498b3)) (q (w 0x1f1a374c6e90aad 0x1e3262ec789054e 0x167c2e64c5f94ca 0xb8417288ae98c3) (w 0x31965f88bb898c7 0x251624a845b1289 0x30aa633c277059d 0x1f8a634c19109ca)))))) (q (q (q (q (q (w 0x2c5c1374c6b8772 0x2d72637c29318db 0x123c2a4833b099a 0x31a449b896896bb) (w 0x13a44464c7189ca 0x31d627e85be98e7 0xd9a63bc3b90f51 0x30c0034095812a)) (q (w 0x108c2108b1e98f3 0x214041855c963f 0x31ee1dc88748107 0x31f613a812b167d) (w 0x25c1b3810501e1 0x7bc0f381f104de 0x15e02b802b003e 0x7be22d849508cd))) (q (q (w 0xb2263fc4e11731 0x240034c818d2e 0x15562aa8c0a9907 0xd0a605cc6b0fb5) (w 0x64c2344c8590b6 0xa642e04c8785ca 0x322e37185b29913 0x16fa646c3db01f5)) (q (w 0x29a42e04c8f8a02 0x324e00680b29923 0x6ea64ac1d104e5 0x32663788c978cd2) (w 0x95a59dc0331675 0xf3c21a4c9b8cce 0x24c62fa8930993b 0x126c64fc2310375)))) (q (q (q (w 0x328e0bb81b49943 0xd0a652ca410231 0x1f0c1a14ca790a6 0x2b0e2808ac29953) (w 0x309a5ecc50317b1 0x2b0c4c64c27986a 0x8fe153823e931b 0x1c321eec5a707b9)) (q (w 0x12e4580470d8506 0x276624989d89603 0x18625c5c2211715 0x213456e46198e6a) (w 0x2b7e42c8ade95bb 0x1a82655c29b1475 0x126c4c446a185b2 0x2c7e1b78b1e9313))) (q (q (w 0x288a538c36f14e1 0x1634484436f86de 0x288e1b58a5a9213 0x318a52dc371170d) (w 0x9f463f4b8785b2 0x24e6252893898c7 0x23b25abc27b16ad 0xdac2aa48ed8b1a)) (q (w 0x91c037824c8aab 0x146419d851e848f 0x146616d8b1e849b 0x2e8a28fc1871271) (w 0x9f45cc49398942 0x10f62c6843c963f 0x134a5ccc4cf04e9 0x2e8e0e884fb0a6a))))) (q (q (q (q (w 0x9ba63fc0ef022d 0x27144e14cad8536 0x32c60ce8006995f 0x51a659c173000d) (w 0x5ec30b465b8cb6 0x18142cb4cb58312 0x32e625c8598996f 0x1a626c0b71899)) (q (w 0x32f605d8cbb8362 0x97c12b8ba718c9 0x32fe13e8681117a 0x16c427683df122d) (w 0x33062cf8bf11306 0x13b4661c3e70b69 0x2ea613e8ba8998b 0x331e01a80a701b9))) (q (q (w 0x332613e80d70b61 0x205c3a3888d0f5a 0x1a4a665c76b108a 0x16fa5c1cac91706) (w 0x133c1364ccd89f2 0x3346077826e999f 0x70a669c4f708e9 0x82c2e64cd58cd2)) (q (w 0x61c49f45d18ba2 0x1b6c5dc4cd789de 0x336e171851e99b3 0x29f266ec4090b81) (w 0x19a40df4cdf8a4e 0x8cc1108a7099c3 0x8ce05686da8443 0x97c12b822f1516)))) (q (q (q (w 0x338e13d82cb058e 0x96248ac33b1229 0x339634088bd12e6 0x339e44785e91111) (w 0x228444085ef1131 0x202c2f587fe99d3 0x33b62bf85ae99d7 0x33be2df83630b81)) (q (w 0x4e44aa4cf18bc2 0x1b40694cf38146 0x33de270846c99eb 0x33e644484a31061) (w 0x33e425084a51059 0x1ec424987ae99f3 0x12844484cfb8f5a 0x126c4444cfd892e))) (q (q (w 0x33ee67d8cfd110e 0x1e8267ec27d1879 0x33fe3d58c7798ee 0x1a460ff850d0d21) (w 0x340628a85010685 0x1ff2681c3b90fe9 0x21bc438887919fa 0x341643b88730fc6)) (q (w 0x341e3d5823110fd 0x1b4a684c38116f9 0x289a369c1990a26 0x8c43cd4d0b8536) (w 0x12c41884d0d8fd6 0x1142687c32b064a 0x33f43ce4d118806 0x1ed43d887b70f5e))))))) (q (q (q (q (q (q (w 0x227a67ec79b0f5a 0x344e445889909c2 0x1faa68ac40d06cd 0x3142514c7b11452) (w 0x1b7c34a4d178a4e 0x346613e84a117f2 0x11268dc0ab0ee1 0x337c5444d1d811e)) (q (w 0x1b842334d1f8942 0x1f8a690c71b0b12 0x240c5fd4d238b1e 0x12c419549038b3e) (w 0x22c438d89ac9a4b 0x33da693c6851152 0x34a6250818d05d2 0x34ae443818b0fd1))) (q (q (w 0x30aa4d9c9b301b9 0x149c4504cdf99be 0x22fc4a54d2d9126 0x2432697c28116de) (w 0x29f2698c28107ca 0x29f62728c690926 0x17dc66e4d33845a 0xde41ba848e99bb)) (q (w 0x34de06380069a6b 0x78269cc8bf1305 0x216a69dc2250306 0xde42cf8d3d8bbe) (w 0x9f44c14d3f86ee 0x350e183883e9a83 0x99a6a2c15705a5 0x2c0a594c2651652)))) (q (q (q (w 0x321c0594d47818a 0xddc1bc85de990f 0x352e1128bce9a93 0x6ea6a6ca5d000d) (w 0x2ada6a7c183044a 0xa7c2e14ab784f6 0x60c12f4d518812 0x293652686ca9aa7)) (q (w 0x16626aac29910ad 0xa045884d578966 0x356e14a8af29ab3 0x20fa6aec4ad0b31) (w 0x213c30088430772 0x32e44124d5f90a6 0x165c429884f1abe 0x12a469a484f90a6))) (q (q (w 0x1a5c3328b949a6b 0x34ea6b0c2c51abf 0xb12275c27909d6 0x248e13c892314c6) (w 0xc8c4a082f50089 0x358e578870e9283 0x32ca6b2c2b116c1 0x2c0c6b3c2650182)) (q (w 0x35ae0bc89ca9ad3 0x6d26b6c1730351 0x35b46b7cd3517ee 0x1d41328267004e) (w 0x23a624888e89ae3 0x358e6b1828d1ae1 0x99413380271ad9 0x2bce03a8d6f15e6))))) (q (q (q (q (w 0x12c40de831b1049 0x19a4370848f08da 0x16bc57f87210e36 0x8c41ba83791a7e) (w 0x2bcc13b8d630ff2 0x61c42784e50942 0x2bcc6aa8d35108e 0x35bc14a87c29adf)) (q (w 0x352442d4d6f95e6 0x358c3fc82311a2e 0x212c24d8af304ee 0x216a68bc84f1ade) (w 0xfa429388430bd6 0x22f432085b50ab2 0x352642786950d32 0x19042ac85271a79))) (q (q (w 0x20ec1f685b50e3a 0x3524473876311fa 0xa543c287c309d2 0xde468b8847052e) (w 0xcf419f8377066e 0x358c3fc82310b2e 0x212c24d8af304ee 0x2bcc6aa884f1ade)) (q (w 0x16942d38a228f87 0x174c58682b70572 0x126c293855f107e 0x178442d880f0e7e) (w 0x1a64320869311de 0x4fc42782310596 0x1f7c13d85f71086 0xcf419f87850f86)))) (q (q (q (w 0x165c2fc87f9066e 0x34d45ca88469077 0x1a5c332883b1096 0x4fc118827b0596) (w 0x17dc2fc88430ff2 0x1f0c3ef8597109e 0xcdc19e833f0f0a 0x2e6c69082569077)) (q (w 0x12840c584e11a4e 0x213c407873f06d2 0x1e1441d88570512 0x1f7c19b833d067e) (w 0x19946504a238f86 0x288c4238d351096 0xf6c5104af3909e 0x210c2f5845110b6))) (q (q (w 0x1c6c1658131027e 0xddc5798d178d2e 0x215c144859706e6 0xcf419f87851076) (w 0x1f7c4278231066e 0xddc68b4af38f86 0x215c144859706e6 0xcf419f87851076)) (q (w 0x1f7c4278231066e 0x350c4124d178f86 0x212c2cc84b7090e 0x149c2c68d219a6a) (w 0x211c69a884b0936 0x345c376884f1446 0x350e65a86b09a2f 0x22f46728bbb013e)))))) (q (q (q (q (q (w 0x243434a84d909ce 0x210c1f4813f0596 0x2bcc68b885b0bd6 0x203c39f83690462) (w 0x215c1448597109e 0xcf419f87851076 0x2bce3e187df066e 0x212c2938b0d107d)) (q (w 0x213c51188471a6a 0x288438a88ef0b3e 0xa24302884307d2 0xcdc19e833f0f0a) (w 0x2bcc3fc85ed10b6 0x1f7c41d88570b2e 0x278412e43378f86 0xcfe1dc8824867b))) (q (q (w 0x30f4425883b8962 0x12dc19f4a23909e 0x211c0c58a2295e7 0x1814421859915e6) (w 0x288e3e187df0b2e 0x212c24885271a41 0x2e544238d350b32 0x1c5439088b90cd2)) (q (w 0x56422883db1442 0x288c3fc860b0462 0x213c2a6837306ee 0x163c2e383370b2e) (w 0x288e3e187df0b52 0xcfa68bcaf30b31 0x1c05a80e50082 0x211c629884b0362)))) (q (q (q (w 0x210c16782171a2e 0x9f43fc860502ae 0x165c4278a2304ee 0xcfe19b87c30fbe) (w 0xa7c136883b1945 0x215c2fb85991086 0xcdc2cb8075067e 0x1d61bb83791a7a)) (q (w 0x332219fc2b30b89 0x215c42d87f91a7e 0xda42fb85eb0c0a 0x1d8c2cb880f0e7e) (w 0xde63e187df00ea 0xee457989411049 0x1c41b983791086 0x210a038c07506ea))) (q (q (w 0x138442b85f70776 0x165c4278071108e 0x1c82038c0750ec6 0x1d8a1bac5ad192e) (w 0x35a1bcc0750776 0x1fe469f85ad04fa 0x17ac302885710b6 0x1c41bc88430bee)) (q (w 0x165c407873f06d2 0x1f0c3ef80750ec6 0x109c1db83f080e3 0x211c69a884b1542) (w 0x2e244c1835309c2 0x1a4c34a88ef117a 0xddc22881310596 0x3cc407836906e6))))) (q (q (q (q (w 0x17ac42d83db066e 0x1fe413e884f0462 0x210c2fb88570c0a 0x34fc3e187df0b2e) (w 0x165c42185f710ae 0xeec03880750ec6 0x1c641f80750ec6 0x3c203ac23304bd)) (q (w 0x2040e040d781e6 0xcde06a8b168467 0x214a1b4c0d518d9 0x55c167407180e2) (w 0xdde0c181ba86e7 0xa0c47343798452 0x1d8e27485ae8e7f 0x1f0e27383ef0b69))) (q (q (w 0x9c57888e51ad9 0x139c2da47df84ca 0x203e2738cc28ff3 0x2c52038c0710f49) (w 0x187a3d2c22d09d2 0xb2a30fc09b014e 0x20ee0a28825846a 0x171241fc2791149)) (q (w 0x17dc2cb4843853a 0x212e14985be908f 0x24443c9484f8bf2 0x9dc13e827b113e) (w 0x226428585c490a7 0x1e1242bc89f0fa2 0x216e20783f90816 0x1e5420683fb1595)))) (q (q (q (w 0x1a7c35c48a590d2 0x1e4c207889e8d3f 0xbc41d6494190ce 0x160c13e8b0a9447) (w 0x2a5c1654af38afe 0x103c3c44a978b06 0x1f141cd8ca89987 0xd7c43b851109fa)) (q (w 0x5e42548a7908ee 0x21c2654c86f0306 0x33262c7858d176e 0x332c390818b1701) (w 0x16a42bf85830b62 0x62c4374b8184fa 0x2ba2665c58304ae 0x2fc44098743107a))) (q (q (w 0x22a434b871b10de 0x2e041f383df1996 0x9f42c780d51992 0x1f1a5c0c58f10ea) (w 0x9dc13c85c51a02 0x32a2680c07110ee 0x8c46808a970316 0x21c443b896710e6)) (q (w 0x2e0443a81430736 0x32a62c6858f0782 0x1aec3198cc700a5 0x3fc222834b0712) (w 0x8bc32686570db2 0x2a5c34382250462 0x17241e2814304b6 0x160c051827b16da))))))))) (q (q (q (q (q (q (q (q (w 0xb2c0db80dc8697 0x1a1c454864d0d2e 0x28c13d834b04b2 0x21da1a5c1430b06) (w 0x32a41ed834b1986 0xf0442e8b810b1e 0x2d54473434b8b1e 0xe262c180a304f6)) (q (w 0x17262c18c9b0385 0x20c235dc3c310c9 0x1f425aac9670962 0x2db613b8279155a) (w 0x24425c0c9c51685 0xf0c2e4885d04ee 0x1e240c588290076 0xe2443784910962))) (q (q (w 0x17dc118890f0b26 0xd2c2c7886d10e6 0x163454e887112ce 0x326e2c788770b1e) (w 0x20a2574c3e115d1 0x21b42c7887314a2 0x326c1a5858f15e6 0x2e2456c8ae89953)) (q (w 0x22a434b871b1442 0x9f42bf858314c2 0x1c6c6a04ae99936 0x2e444b588a909aa) (w 0x2ba43c4885d0806 0x12c452888730712 0x1d0c41e882910de 0x163c654886d1026)))) (q (q (q (w 0x21c464d827d0696 0x21c21a5c58f0b1a 0x2172574c58f0b1a 0x2bcc4394b918786) (w 0x32a459388889953 0x163c66586850c4a 0x33e401d8c9b04fa 0x12a4256834b0626)) (q (w 0x163c2c688710b32 0x1121a5c58f10ea 0x1c433e4b27811a 0x326e25084668cfb) (w 0x20c2654c72510e5 0x2e4441446bb8d76 0x330e2c787fc9723 0x33843734cc78696))) (q (q (w 0x62c2c084e108ce 0x33266648a9c9997 0x21da670caa31051 0x354663858f18de) (w 0x332c01d8ce0998f 0x1634438886f0942 0x331e2c78cc9198e 0x21c20b8c17104ad)) (q (w 0x16346638c331952 0x163c43a834b0b1e 0x32a625887a08697 0xd2e1a5858f0f51) (w 0x331e1e083c31055 0x33261fc840b194d 0x1f42665c29f1221 0x1e45454d01853a))))) (q (q (q (q (w 0x11ac16f83ac9a2f 0x1e5c0778c849a43 0x178462085010a2a 0x34d62d485c10b8a) (w 0x34f667884110f2d 0x34fe0388a2d0685 0x31044fd85d90fa9 0x34d41e98d3d1a7e)) (q (w 0x9e413d826f04da 0x9dc51385a904ee 0x1e1428087789a6b 0x33bc2df8cdd07ea) (w 0xf4c1a14cdd8b82 0x27b44514d3d80e2 0x1e5413e877c93db 0xbe41d64d3f9806))) (q (q (w 0x1eea6aac0c31a93 0x358e4ac8809050e 0x7e41b280270231 0x1384233436580be) (w 0xa1c4514d6d8316 0x14046424d6f8faa 0x225413e88029ae3 0x22d645a82569ae7)) (q (w 0x5326bac50712d5 0x1c403b414d80e2 0x25c6038897080ef 0x1c2a465c0711195) (w 0x1c44c8470b80e2 0x8ee038823a9323 0xd0a37bc0710ded 0x1c4368434380e2)))) (q (q (q (w 0x265e03889968da3 0x30ea5eac07117a9 0x1c43484c3b80e2 0x1c60388a388d23) (w 0x2ee24f7c57f13dd 0x2f3c26c8695117a 0x20c465a8231134e 0x15fc411873d101a)) (q (w 0x35de1d384789473 0x1e626bcc3db0889 0x2252502ca05143a 0x16443e64d7b8b22) (w 0x35ec43b4d7d8f8e 0x21bc2c888869af7 0x21f42c8886c9aff 0x1ebc2c887a89b03))) (q (q (w 0x22442c888729b07 0x128c24b882e9b0b 0x1e8424a87ae9b0f 0xf1451c44959b0e) (w 0x1a5434082590136 0x160c0a18bcf152e 0x157a51cc2310a9a 0x2a563428641152a)) (q (w 0x362641783bd10e1 0x362e6c18af31afd 0x363641785911051 0x363e3c485910f1d) (w 0x200a6c8c3db0759 0x2f3a6c9c7fd0b22 0x160c5854d95845a 0x17844344d978afe)))))) (q (q (q (q (q (w 0x164443c4d9990d6 0x36761a58d9b912e 0x12c46ce85e11af5 0x16443fe4d9f8b32) (w 0x36862d48d7304fa 0x360c6bf8b0b1b09 0x17b46d0857f0b06 0x12dc25884b91b3a)) (q (w 0x31b26bfcd9f0b32 0x33d44b84c6d84ee 0x17842f5888299eb 0x36744e388a29b3b) (w 0x36761e28836938f 0x367e1a589c71afe 0x17846d0c3c51069 0x35fc1a589c71b3e))) (q (q (w 0x368e1a58d9c9b3f 0x36962068d55000d 0x369e4478bb71b35 0x368a6d4c89d1616) (w 0xf144184da39afe 0xf143d04a399472 0x2edc6c94a399472 0x30dc3ce8b0b1002)) (q (w 0x15fc2c18c6d1472 0x17a46cf8d7f0696 0x28e606a8da30bda 0x181430089ed1b51) (w 0x15fc2c187b7110a 0x28e46cf85a90696 0x7045e18cec9b47 0x21ec6c08a7909aa)))) (q (q (q (w 0x5e42bf85831616 0x21fc252827d0b92 0x1eac683882b0076 0x17b42f485eb19d6) (w 0x35fc6cf8a391b46 0x17b44424a398696 0x33ae6758d7f8c0a 0x2b1a6cfc48b0bb1)) (q (w 0x368e2e0850107fa 0x36a644284090f2d 0x32a44188d971059 0x36ae25884ad106a) (w 0x31b25e9cbd30bb1 0x28e42cb4c6d81aa 0x35ec6c58d849473 0xd2c51c88a09b17))) (q (q (w 0x36be1cd88de9b5b 0x329a6d8c4ab12d6 0x2f9444c4db38736 0x2afc5b68a9697cb) (w 0x237c288889907f2 0x267c4b58bd902f2 0x36d640384ab05e2 0x14046dbccd1194d)) (q (w 0x9e42e287d10a2a 0x2a5c3c9894104ee 0x16a451c82310712 0x36d44bc8be50286) (w 0x21d40a185911126 0x28e412988071102 0x28e43d98dad073e 0x9ec4a08b6c8713))))) (q (q (q (q (w 0x178c4cd4db58b52 0x36ee1e288329b73 0xe261c48a391102 0x25ac0bc84d51611) (w 0x15fc2c184ab133e 0x36f62c888749613 0x2c265848dbf9126 0x1c17980c30759)) (q (w 0xf6c3c98d0b1b83 0x1c6c3e885b113de 0x95c54b88a9044a 0x15fc2c18b0912f2) (w 0x9f40a18a3904a6 0x201c440889f1b76 0xeb21c4c3891472 0xe243d94dbb85e6))) (q (q (w 0x28b465343899472 0x1e4c3e8841107fa 0x9ec13c8b6d1b87 0xf044334dc584ee) (w 0xe2451c88811b8f 0x22b452288de8713 0xedc43a4dc98bca 0x37246e6c8671b97)) (q (w 0x373e1c48dad1472 0x22646e8c39b131d 0x1a1445884670942 0x214c456825709aa) (w 0x17026e9c5810b06 0x18945cb4dd584ee 0x2ac12d8685172f 0x160c4458dd310ce)))) (q (q (q (w 0x17941298dcf12f2 0x1ecc40383891b5a 0x10b44c74dd79472 0x224c29d85d70ae6) (w 0x37662f28491092e 0x376e29d84af0ae5 0x377623384d51b7e 0x375c44c83931bb2)) (q (w 0x22c41e188330b02 0x219c055825b0d0a 0x36b42f2888b1ba6 0x373c4bc8389100e) (w 0x160c1298a390f66 0x10141fa8ca69b9f 0x144c27f8db29baf 0x378617e8cba9bbf))) (q (q (w 0xcaa6f1c30d13e9 0xb7c49283ad01c6 0x13542d9846b07b6 0x124424b88931bb6) (w 0xe4c3d985810afe 0x219c2c083931bba 0x37761de887481c7 0x222c5848de59066)) (q (w 0x28e4433827d1b2e 0x285c00f8d1c9bcf 0xcac1918311133e 0x37941788393096a) (w 0x379268ec86701aa 0x22a4458871b01c6 0x222c4bc82570d0a 0x379c44c8ce91a3a))))))) (q (q (q (q (q (q (w 0x36b4129834b0b06 0x9f43d98389086e 0x28e44038dcf113e 0x95a071ca391b96) (w 0xfe4653434b9a4e 0x9b21c4c5c119de 0x25ac3e881f183e2 0x267c2558277050e)) (q (w 0x10346aa4b099612 0x35561dd88749a3b 0x379e51c8dcf9102 0x35b211fc23f12e1) (w 0x143c2de4d6d8b02 0xd0a6f5c40b1bd3 0x10146f44ded85ee 0x11641c880769bd3))) (q (q (w 0x329c465886707fe 0x2f9c2ed8541085e 0x29142c888930bb2 0x28e443a85f31472) (w 0x379c6d68a391b96 0xfe464240e381c6 0x9ba465c40b0723 0x143c1a14a39853e)) (q (w 0x22926d6c39b09fa 0xd0a42dc39f10b6 0xfec6534de781de 0xff42088ca69bdf) (w 0x1fec13e88689be3 0x37d62f38bd29be7 0x329a6fbc501194d 0x2a4c1754df98a82)))) (q (q (q (w 0x145420885c49527 0x28b407783431bf7 0x1dcc3ab8dfd9472 0x9ec13e82790ea6) (w 0x32d26ffc75b04ee 0x96412b8a8b0142 0x1a643428bf91076 0x163c3b34e018b06)) (q (w 0x38c702c7751c07 0x1dd42c6876c9c0f 0x2ba65748d9a9c13 0x38c6ff4d9b976e) (w 0x382e4fb89709bff 0x1f1c706c0b9081e 0x1ff413d82790f12 0x38343ea4e0f84ee))) (q (q (w 0x202c13d82790f2e 0x163c7074e0d84ee 0x95412d4e0d9c1a 0x11a437386890cd2) (w 0x1664258882905c6 0x1ff411885810b06 0x55443984a10316 0x9e43c487c712e2)) (q (w 0x1ea43fe886f04f6 0x34d43ea425590ba 0x9542c7880b04f2 0x366c2fa8dff1c1a) (w 0xcc5b1878884ab 0x2a5c2e48131027e 0x21cc43782310316 0x34d63d4886d0ffa))))) (q (q (q (q (w 0x4fc0198b630f2d 0x62c54b85c90262 0x221444e888f0462 0x34d42c7880b0f6e) (w 0x38025b1c5990922 0x204c439886f172e 0x21b43fe8743107a 0x2e5e2c7885d0f52)) (q (w 0x37fe34286251729 0x8c40c58e0184ae 0x202c3db889d111e 0x381c2c18b63172e) (w 0x2ba42fa8d9b04aa 0x256e4ad875a84ab 0x62c17184a312f9 0x160c434888d106a))) (q (q (w 0x35743054b638b02 0x9562cb8ae904aa 0x9525cbccc31015 0x18043924cc3908e) (w 0x366e2c788769abb 0x21ba703c9ed04fa 0x21dc3d48bb71b2e 0x18042c78ae910e6)) (q (w 0x383612a8cc31c0e 0x271c44e8d971b4d 0x10dc7038e0d0f6e 0x2e5c12a86011986) (w 0x2d40d542558b2e 0x7446f88b6d13ee 0x90c02c870703fe 0x1f44685850b12e2)))) (q (q (q (w 0x9dc13d82790f26 0x128c53a41ab84a6 0x9e449587d094eb 0x160453a492b84ee) (w 0x2db654e88a094eb 0x4fc54b425584aa 0x365c3b54a9784f6 0x1d543b9895b0ede)) (q (w 0xee43af495b81c6 0x8c45ac4cc38ece 0x381e25281ba9b4f 0x1ed2706cb130b5d) (w 0x5540724b6396c6 0x384e02180769c23 0x39270ac0d100ed 0x386605a8e17807e))) (q (q (w 0x386e42e83b9104d 0x38761d983bf1051 0x2c2c43f4e1f9c36 0x301c70f887b1c43) (w 0x2d8e2bf858316c6 0x25f2603c5e91225 0x367a4bec5810b06 0x367e2cc82550bc2)) (q (w 0x2d4711c03f1c21 0x34fc6b18cab132e 0x21ec71088829c4b 0x15fc2c18dab0772) (w 0x1e826d5c4ad0952 0x34d46d587ab0772 0x12c42488e2516c6 0x12a42568d9f12b6)))))) (q (q (q (q (q (w 0x340c3fe495b8b32 0x2a5269ac7ff16c7 0x2a561188381094a 0x367e3b385910ed9) (w 0xe6c2ef80d10865 0x1a143208da70a42 0x36ae6c080e31b3e 0xeb46c782fd1955)) (q (w 0x7026c7c3db07d2 0x1a7433482cb1676 0x8c46c785b10e42 0x15fc1c08aff1afa) (w 0x160c6d582590132 0x12dc6c6849104fa 0x367c2cc84b31b0a 0x12dc70f8d8101c6))) (q (q (w 0x165a59dcd810b32 0x2cec6c58d7d8bd2 0x360c6c98b451af6 0x9545df825512b6) (w 0x1f4417a89a292b7 0x1354274847315ae 0x9f4454871b0b5e 0xbd465d49a38afe)) (q (w 0x268c12b817908ee 0x329a4d1c58304fa 0x382c3e84b3b885a 0x1a6bdc27704f2) (w 0x37c44fb8d81816a 0x1f446858a2d12e2 0x38046c1c27704f2 0x222c07187710b06)))) (q (q (q (w 0x25e41188a970f26 0x220444c8a9784a6 0x382a6c2c5e50bc6 0x219c05c8d8b8536) (w 0x13bc1ed83e50fa2 0x27bc2d785b10f26 0x95c67488a90e36 0x361444f827d15e6)) (q (w 0x15fc2c1888b12f2 0x38c3b885c704a6 0x160c509825693df 0x361613e8af38462) (w 0x2bca6c6cddf08f1 0x36c444c8833094a 0x363e6df8dc50bc6 0x227c3078b091bc5))) (q (q (w 0x364e4ad8dbf04aa 0x363c0bc8de108ed 0x95440389ef1b26 0x363e21b895b1b7e) (w 0x363c6c9c3b310cd 0x363e4ad87b310ea 0x12ac6cfc3b91065 0x1ecc4f788751b1e)) (q (w 0x256c6df8255100e 0x36ae6c687d09b1f 0x36146f081790306 0x36fc5848833094a) (w 0x37161da88329b0b 0x361443388751346 0x12ac6e249a39b7e 0x361443389a39346))))) (q (q (q (q (w 0x220467485e5113e 0x9542e389ef1b1e 0x36fc43a88070f66 0x144423c49ef92b6) (w 0x23540bc87d11b1f 0x226454a84a515e6 0x20cc18689f51bc2 0x214c6df85831b62)) (q (w 0x27740bc8942952b 0x8c4252838115e6 0xc344fa8de11132 0x2a5444f8b091066) (w 0x364c6df857f10a6 0x1040d2494390ea 0xbc449d8d751632 0x129c4fa81b1061a))) (q (q (w 0x372444f8d851132 0x36fc071877104a6 0x2a563d989431102 0x29165228df90bb1) (w 0x250c4408dbf1bd2 0x141427b8b3a95e7 0xe4c3858ddb08ae 0x22644fa830d0366)) (q (w 0x219c579889f1346 0x1dc44a18881152a 0x21d46df87b301c6 0x36fc54b8be49287) (w 0x1e4a4d1c7b31286 0x291254ac27b1b06 0x12242ec4a458716 0x20cc52283250656)))) (q (q (q (w 0x172416f82e30066 0x219c11884a112fa 0x38c3b88a951ba6 0x37645078dda8913) (w 0x29d444c88330726 0x95c34288b10912 0x22046e98867152a 0x1dc42c085831346)) (q (w 0x25e44458dbf01c6 0x122612987b31286 0x9f46cb894d1131 0x250c4458489113e) (w 0x1ecc12a8dbf13de 0x234212ac95b100e 0x2f12244c24302aa 0xa742df45c9881e))) (q (q (w 0x17a42f5887e91a3 0x256e0aa80769287 0x25f628984ff194d 0x329a4d1c0b51599) (w 0x329a4f7c50509ee 0x283e3e8850d09f6 0x1f1a522cd9b1145 0x58437b8d6f0b1e)) (q (w 0x38c7028287132e 0x29d62f685f9148a 0x21bc6b684e11795 0x2c3a54ac8790f52) (w 0x223c3db8d6d09c2 0x16642488a950b1e 0x17e45228bb70afe 0x30ca522c5ed14ea)))))))) (q (q (q (q (q (q (q (w 0xafc5228c290b1e 0x163444a4a4584aa 0x29145744a759146 0x21ca522c2550bda) (w 0x165a54ac89d0b1e 0x53c03b4a45948a 0x29145b64a9782c2 0x2bce0d08478959b)) (q (w 0x5844cb4b0985fa 0x2f2e01f89969677 0x2f9665d80bd01ca 0x1dc2614c9df0b5d) (w 0x291443380e317ca 0x38c3b882551676 0xecc43a4b3b948a 0x29144408a4517cb))) (q (q (w 0x95456685f31676 0x2f4a59dca451b7e 0x9545668b3b0526 0x2a765228a9c959b) (w 0x1e4c45483ed1491 0x2f405a825d10ce 0x3940c184e90132 0x2f2c3e887b31132)) (q (w 0x34465d867d1322 0x38c3b8857f0b06 0x9dc16b8acd113e 0x2cec12a8a4505a6) (w 0x160c5f38a968b07 0x1dc412a8a9d1142 0x36fc59d80e3148a 0x12244b840e3948a)))) (q (q (q (w 0xcfe207833e84ab 0x12263e982a70f29 0x160e0718d230fe1 0x29163cb858f0f11) (w 0x2926435858f10b9 0x16642cb84ad0c15 0x2b3657887d4953b 0xb259dc27b04bd)) (q (w 0x89454642fb85f6 0x13bc2c4834a951b 0x128c5e5c27d1ab2 0x37442e24bd38306) (w 0x2f9e20789110c1a 0x8c45168cc910ad 0x348e3e8889f0596 0x35045e884e90a61))) (q (q (w 0x22a4477871b18c2 0x1bf436d86fb0cfe 0xae40a286210c3a 0x8945738b6f0596) (w 0x2f4466c45318306 0x2d762548b5c8dfb 0x173266cc93517bd 0x2baa6b6c5d10d5e)) (q (w 0x1abe3578ae7116e 0x2bae3d483b30f4d 0x1a6bac6e308d9 0xa541324d838176) (w 0x365e13b82669b0b 0xac4e44d9b816e 0x2f665ec850305fe 0x1ed26d8c05d0231))))) (q (q (q (q (w 0x1ee26dfc79b04fa 0x25664ac87ef0502 0x342c6e2cd811949 0x1d603a82569b93) (w 0x2cf26e8c29d0f71 0xf40dc4b3d8572 0x93c1288a769ba7 0x23545e8825f14ef)) (q (w 0xa745564dd98306 0x377e65a80749bb7 0x3786099813d0c39 0x99a6f1c22f1515) (w 0x37c614c8de99b06 0xb126fcc2250595 0x44a700c279044a 0x9e469d4e0587fa))) (q (q (w 0x38862088c849a77 0x37f2712c0810cb5 0x28bc1a14dfd8566 0x38a60a4810e9c4f) (w 0x196a715c29b1b91 0xb141638e2d845e 0x38c603c89709c5f 0x347a719c1d109a5)) (q (w 0x8c4495888b11ba 0x9dc0d588990c1a 0x84465148dd9126 0x2352651c26d1257) (w 0x1a5447786811302 0x38d614f8ca29a3f 0x8941628d1f0d25 0x38de14e8ca29a3f)))) (q (q (q (w 0x8ec34881d1194d 0x46407680ef081a 0xa6c003805b021e 0x38dc3e446919a16) (w 0xa0c6cd87929c73 0x38ee14a87d29b37 0x169e2d285a71719 0x9a24adc14912b5)) (q (w 0x360c1344e3d8176 0x1f8c13d87889c7f 0x390e1b78aa09c83 0x391644e8c690fa9) (w 0x1a6fcc2791bf1 0x12d449d4e47807e 0x9440178c929c93 0x23540e1825f049e))) (q (q (w 0x1eca649c2250306 0xa7c5f348dd91ba 0x37e46808d2297cf 0x161c5504d018b52) (w 0x5e425a82571132 0xe6c46f8d7708e6 0x1a82691c2f1075a 0x2b4127834f869e)) (q (w 0x97c12b8469013e 0x222c4bc845b1512 0x1d3463d88331a46 0x21d421188670fda) (w 0x20cc691888a9c97 0x1fb4725849d092e 0x348e43a842310ce 0x37e2725c4b512d5)))))) (q (q (q (q (q (w 0xf7c27a8917028a 0x167c51085af07ce 0xec20a2cb3d15ce 0x19a423fcc9308fe) (w 0x1c5439081ad0d12 0x393462381449c9b 0x14b444c86910fa2 0x20744288c611542)) (q (w 0x108c43387b30e9a 0x5163c987ed0b3e 0xbc441983070761 0x116c24b84689c9b) (w 0xb7c726888b12f2 0x191451083db075a 0x1c9c3968935117a 0x11fc3e846458846))) (q (q (w 0x1a440d686810cca 0x51434986950d2e 0x219c3d9881d0f26 0x2a8444c8c610fda) (w 0x289a0a2c4230b3e 0x26454687d1053a 0x8bc5c9447f8fda 0x391a348c25f04b2)) (q (w 0x32aa396c9711a16 0x3925c9c9711c46 0x2f944334e239c8e 0x393e13c8d529c9b) (w 0x23bc34089351a45 0x4fc68086930d2a 0x2f9c3f6879311ba 0x39341cf847d11e2)))) (q (q (q (w 0x19140a248dd8f66 0x9f43d9839f01aa 0x392c44541458fda 0x260c623889909aa) (w 0x1a5447788bd1542 0x25c43e88df90d26 0x4c40aa8c7b1066 0x21d421180f3028a)) (q (w 0x1fb413e87b30b3e 0x5e47248978828b 0x1a245508ce31132 0x1c5439088ef0d3a) (w 0x4fc1dc8c011066 0x1fb413e81450f26 0x1ecc3a6881d10a2 0x5162cf88750846))) (q (q (w 0x191617884b50645 0x338e22d84971609 0x22641bd86451116 0x1b8436c8aa1088a) (w 0x1c5438d871f11de 0x392c44c4d238b3e 0x16d444584d509d2 0x31ec4198d23188e)) (q (w 0x1e4c3e8813f07d2 0x99c6268277052a 0x108c46e889f028a 0x11f418887b310ea) (w 0x2cf434841459c9a 0x1a5434482cb15ce 0xfa46008ce50e42 0x4fc13d847f113e))))) (q (q (q (q (w 0x1ecc3f68793000e 0x2f4428881d0e9a 0x51404c80bf0172 0x9dc65141459c9a) (w 0x5160a2880688ff 0xb2a348c3e919c9 0x2b9c6f082c71bc6 0x377c1288be091bb)) (q (w 0x348e13d88dd17c3 0x22026efc29504cd 0x3b47144145828a 0x38a61fd83429bc7) (w 0x1d2440c88491a45 0x348a728c6890d3a 0x1a7441c87411022 0x204c6914e538d12))) (q (q (w 0x1dda72ac83d0e86 0x254c7004e57852e 0x1bea72cc2790306 0x1a5434088bd0dfa) (w 0x14c60c1859f0a62 0x214429880091975 0x14c6449874d103a 0x25c45168def13ed)) (q (w 0x342c0038d1d0536 0x108c29887d10172 0x182444f885310ea 0x1322298c7ed17ce) (w 0xadc545824f009a 0x8940c18d1f11aa 0x19bc340867504f6 0x18342a68856809b)))) (q (q (q (w 0xa7451683891992 0x21445f0804d0fa2 0x1a042d4874d103a 0x9ec09f8d010d2a) (w 0x13643a84230fda 0x182634e86891a45 0x9ec600860d8e42 0x1bf4026889e8dfb)) (q (w 0x1fb472685310f26 0x1ecc3a6881d10a2 0xf641ce404d828a 0x9940ba82730a63) (w 0x26aa139cdf10532 0xac1d6891503b2 0xa540d981b1000e 0x99c14c8269189a))) (q (q (w 0x224c0268e4d017e 0xd0a026c807028a 0x13444041458736 0x214e1dc87be809b) (w 0x39543c448578f8e 0x1f8a48ac6890d3a 0x1f1a5f3c7e10766 0x2bc5468def9c6e)) (q (w 0x1e2442e8e41027e 0xe141a485a69be3 0x15642af85d3161a 0x8c472987090e5e) (w 0x20e462187870a4e 0x37c41d987411022 0x38d45f384910b52 0x21c21a4c5970b32))))))) (q (q (q (q (q (q (w 0xd242d3c8630766 0x16642588e1e8693 0xd26575804d0692 0x314a5f3c60b0b2d) (w 0x279c70f4c438462 0x1342cc804d0692 0x279e1188d088693 0x4fc651829f0f11)) (q (w 0x369c384869d0596 0x383c41482310a4e 0x165c2fa887110e6 0x172423785c49a13) (w 0xee43c04df1881e 0x9dc13d8df11c83 0x37c614f8df09ca7 0x2f842af83851515))) (q (q (w 0x23bc34086410ba6 0xb2c34986950d32 0x8c429385d3827e 0x208c4188781101a) (w 0x37c41dc882f0e7a 0x12f468484911ca6 0x34262cb85f50b32 0x8c42938a7d1bdd)) (q (w 0x17d4438886f10e6 0x174c3c64def8b2e 0x8c44228747102e 0x27c460c45d38a4e) (w 0x149c2e9818b1942 0x5b468b89808ba7 0x3941e58be104ae 0x1a5404c80330d02)))) (q (q (q (w 0xb2c4aa89cb0e5e 0x34ac3c7813f1ca2 0x174c3a488191092 0x95a1e5c4230462) (w 0x1a5447786811302 0x37e22e9c2c70d26 0xa743e7822514fe 0x28a43c8813f1946)) (q (w 0x37bc71a847f0796 0x12dc2cb85f50922 0x306a1e5c5991a12 0x3744651447f8a4e) (w 0x11fc37f855909ca 0x1fac2938d0d0922 0x1fa460584b70fce 0xf2c2cc85970bea))) (q (q (w 0x2e4c28f87c68797 0x147e05c85c905be 0x29c403a8a8b0ba5 0xe429584e30d02) (w 0x135c2af85610d2a 0x1b9c38482cb1396 0x147c3c48915027e 0x20a40c582310702)) (q (w 0x204c43788731c1e 0x1664248883d0e86 0xd0a28fc5970bea 0x17141cd835f199e) (w 0x3c248ac40f0b92 0x3c613780d10736 0x24524c0c277122a 0xee44164915853e))))) (q (q (q (q (w 0x4fc6af82ca9837 0x8c44c08c1b1c82 0x2edc2cc84b10a3e 0x3c24c0c04d122a) (w 0xee45aa40f1853a 0x12c45db851f1302 0x1341a485990796 0x16646358af48a3f)) (q (w 0xd241e5851f08fa 0x38dc3cc43cb809a 0x1ec423f86dd18d2 0x17d467f84b70f5a) (w 0x1ebc02685990b2e 0x32a228fc3cb0f36 0x1343d485990772 0x1da1e5c3cb0a3e))) (q (q (w 0x80c0e5801f1c22 0x1c02d80d103fe 0x1f1c05c8d0b0536 0x167c37e8bd30f12) (w 0x1d0c409886f1052 0x25a28fc877107a 0x80c4b8801f02aa 0x2564685800700b6)) (q (w 0x391c4b8498184ee 0x1d3c643883496ab 0x16241278251103e 0x22f446a825f17d6) (w 0x6ec3318681126a 0x62c06a8853044a 0x25c45aa88d290a7 0x306c4c088531a16)))) (q (q (q (w 0x1664248839f01e6 0x208c40686fc90a7 0x39041dc88350e7a 0x31dc605851f10a6) (w 0x32e42b8856f0ad2 0x16641e5860b0966 0xd2602683490b2e 0x1fd21e5c3b30ff9)) (q (w 0x38dc3dd451f877e 0x200c23f86dd18d2 0x1f5c69a84b71002 0x16642cb85a91872) (w 0x2a4223fc349009a 0x1eec1fc840b145a 0x15be1cd8a908ad3 0x15c62cc84b11a05))) (q (q (w 0xd24026847f0ffa 0x214e05c8b9288ff 0x2d8a469c3b90ff9 0x11fc2cb860b1972) (w 0x9ca1a4c04d0692 0x26061a4847f91e6 0x1f1c5aac45b1621 0x21dc3d4887110de)) (q (w 0x20d25c9c8770b3e 0x2d543df4c0b8772 0x306c1dc87a1105e 0x9dc5c98c0b0b3e) (w 0x166424880bf04ce 0x387c05f8267052a 0x2a7430584b30972 0xd242cc85971302)))))) (q (q (q (q (q (w 0x38cc1a14349809a 0x25b41fc840b0a96 0x260614e8511155a 0x32845aac9f1090d) (w 0x217c4c087c90306 0x12f42938307076a 0x166424885f510fa 0x1eac2d485971892)) (q (w 0xed442f49819056 0x22d25c9c86d1056 0x34ea45ac5870b0a 0x26ac33181c50cea) (w 0x302e11884e5172a 0x245460580f10f91 0x26045db887b1726 0x16a42cb8c4910da))) (q (q (w 0x1eac3ff87e5009a 0x29f471c40f18692 0x12dc43e887b0a4e 0x16643f280f10962) (w 0x16a42cb8c490462 0xd243d587ff009a 0x214c42f40f188fe 0x1824378894490a7)) (q (w 0xed43e488530f16 0x12cc43d818b1796 0x1342cb85990c16 0x167c3a288151082) (w 0x3c444187e50ffe 0x21b41a487ab093a 0x27a41a4887d1056 0x196a429c0f1009a)))) (q (q (q (w 0xadc34e82cb00fa 0x24fc69787210572 0x167c1128c4709de 0x13454e8852922b) (w 0x2fc6ef485381e2 0x1f241da885f1303 0x21ec436845b1ab2 0x2f9c43e882b0966)) (q (w 0x166454e89e90922 0x3c4441859f10a6 0x1341a487ab0ffe 0x3c605e8006809b) (w 0x2a821a4c5271a65 0x22e447784830b0a 0xbd40d089a290a7 0x2e4e0c8825e9347))) (q (q (w 0x1f546fc88c118d1 0x2f9e098815512e2 0x221443583b310f1 0x1344504c0b809a) (w 0x1341dc88849837 0x22745f3888e9893 0x312441b8cb9096e 0x202c2cc87f101ca)) (q (w 0x2f9e60580b9009a 0x21e444283b9106d 0xc842e44c49809a 0x21e45f38c4913d2) (w 0x306c60585990f6e 0x21e22e4c04d112e 0x1a825f3c8370772 0x30ac234824f09c6))))) (q (q (q (q (w 0x27c340893504ae 0x272c4aa8695001a 0x8c422d818b0596 0x32e425b889d111e) (w 0x4fc13d8c490626 0x1d4444b85c90f2e 0x221440587b7073e 0x306c60585990922)) (q (w 0x2f9a006c04d0fe2 0x306c2cc800d0962 0x1f52006c04d110a 0xa5c3cb45c9852a) (w 0x116c2778b7507d2 0x2a7414a88970faa 0x23cc248888f1146 0x99c450859911fa))) (q (q (w 0x134442800d017e 0xba4234400d9816 0x2dd628888d0809b 0x368a605c2791a3d) (w 0x16fa60dc8d10a2a 0x21432d4c4988e2 0x33fe0778e04990f 0x2dba684c35308d9)) (q (w 0x12744194d17844a 0x3802699c8931a3f 0xc02531c27914c6 0x230c5104301804a) (w 0x9fc16248c38506 0x4f41644da3844a 0x1044d14dd1845e 0x70455a803c9347)))) (q (q (q (w 0x1360c6804c9bdf 0x19bc35881c909d5 0x1b6c29585250cea 0x248c34a80b1049e) (w 0x8c47008e5914c6 0x6844d783429247 0x2ab41fe841100b6 0x259c3f549af853e)) (q (w 0x26bc0034df18fd2 0x13e456349af9a16 0x170467785bf07fa 0x221c2cf8b0a9c0b) (w 0x2822707c8951ae6 0x2ec5774a0986f6 0x244a708c26704ca 0x149c4294e358bea))) (q (q (w 0x4fc14182c690a7 0x38e625b896a9c6f 0x9b468e81d10685 0x342c14d839b000e) (w 0x16b43718bd69a3b 0x2352723c4e10942 0x13e41a14e5184f2 0x39562938a7c9ca7)) (q (w 0x294a67fc29f19fd 0x294e24f84e50702 0x18ec30e8be300e9 0x396e0e881fe97c7) (w 0x252a720ce410f11 0x394a72ec8cf118e 0xfb43c54e538a12 0x3986472899e9cbf)))))))))) (q (q (q (w 0x1c05d81a304c5 0x5e42364e6397ee 0x365c05b87969ccb 0x2dc6104e678506) (w 0xd361a68d089843 0x1eca684c6db04ad 0x7d41384e6992f2 0x14041a180ef022e)) (q (w 0x1712735c5c50a2a 0x161c12e4e6d8a2a 0x77c27586389cdf 0x1b6c72886850cf2) (w 0x8b415b82b91516 0x3460744eb8306 0x39c635182ea981f 0x2f1a702c29f1c09))) (q (q (w 0x1c6c5108ad91712 0x1b2c4aa88a90282 0x2f1e13e859f0156 0x339412c83e11579) (w 0x1c6c5104e738d02 0x2e9448b88a907c2 0x1364739869515b6 0x39d613e80ab09ce)) (w 0x1a743448adb1749 0x62473a8d410e42 0x73bcbc702f6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(6,1144037463540572278),(30,9740205143287027277828),(38,107598235323386772274356229),(43,4422080338616238469520364118614149),(48,995381289220677764),(53,14942214005766452543494),(56,130307497607341),(58,983017480915942727563134345222),(59,11678236816),(65,13577312605488510410769),(67,128451320029296518781566984),(74,71334740848001240066564236),(78,118780098020886115820675078),(84,309519166034501308108228821040),(89,1703885825068828578298268649308164),(107,119857371897885),(113,974901),(117,47193313638435220486882517442623586316),(120,117108861247637),(162,15705219276),(166,123706736386205),(181,1008911880453062808),(184,38388006873147058308923428),(190,13134568226422339739683),(194,89464347790447414392070149),(202,11419197076555677939049360733958707010131013451780),(211,125356406571173),(213,76473708761137482436157493),(214,3383639),(227,7221275663808243264820234724663337),(247,13134568225872584187940),(248,130304745775269),(253,8707709976289488437405),(272,21103786607843360405955800021114101766),(275,89464347776934416151093256),(281,10920940892388331888657),(283,1582186420220897410657437207363590),(285,132503030833310),(287,1062955626542694557),(291,131954281685164),(294,1135039063399366828),(298,1085478022726000793),(313,139102449475737),(373,11953868503918762827780),(381,69218567076679453313663109),(384,1026932878649893005),(388,179226167279687),(389,179227241021511),(390,1638599),(391,15436677319),(392,1884359),(410,14942340130748496445506),(411,1269785),(414,51177813406346201849208352007910621204),(415,1139540462392418461),(417,15705260236),(420,38387564200851425974460461),(421,309517654655852327595355291684),(422,13134550210374026240036),(423,269896318663066720822047588356),(434,507612242114560930430376452229),(436,1540121),(439,2576128491667288936085706539925510),(441,869298093987963033),(442,309521886043808459777875714084),(443,10920940895137580818473),(444,10920981455572109205545),(451,12396644407632368042000),(452,9445872512800162226364),(456,76776124651994072762384510),(485,105559626522688),(486,15237560095721850101786),(489,14832853180),(494,15237582615369187237914),(504,2150173130585465956269840052797468),(523,1135030266232471708),(525,9298154428528259072029),(526,1085497267937943748),(533,12913288357932669026334),(537,123160269373598),(538,139652943790238),(542,943348697831747054072993980513),(543,2576168112700828914875934930903133),(554,77380144799411771899379857),(559,2048768509300306193827614299308036),(575,16980025497),(580,9298028311789867204636),(586,126457259827301),(612,6085460711494573602668853288255500),(613,124826092376219787239112746),(619,13134590746069945851940),(629,778592298524157451828863405975291114949754793037448396804),(634,2271899778577775274351287710793772),(652,38387305919409498479984711),(655,900825485100621888),(663,14093884496543895527471),(664,1736859),(665,13503584176538450182190),(674,1144046262788374758),(675,1080995317913796782),(676,9372026982013452738758),(677,1144046262788341934),(682,37726371512884956802973384372658518878577282498566),(692,76472712510878161285152812),(695,1053959424484835392),(696,9187518985780905828416),(705,17047126135),(709,1860053724232958002),(718,139104932921537),(723,126458065109089),(740,1144018221348667436),(744,14093884496544902397999),(745,314465182133603519358027726880),(746,1391681012522385468),(772,8782597818727640525625098340900870),(774,7727912519337753663579841274028038),(776,14351864145614343290884),(777,14352044320389790793794),(778,14499438098204019703812),(779,14647012050793696116740),(780,13904122818233013486354436),(781,14794766178158820032578),(782,14610172612439680614406),(783,123615100264523036400721926),(784,15089787958356128956422),(785,765084727195193116863389728804),(786,3481897),(787,1932094823381630996),(788,3547417),(791,3252489),(793,3219725),(795,3350797),(796,1582216129874555527191914881269764),(797,14462598659850004201478),(798,3481959),(799,38084041293688384998473734),(800,3481969),(801,2535603290470620526492733315293209),(802,8892362084954620371142),(803,12953493668),(805,3449113),(806,3514649),(807,14020088513050473963580),(808,3219739),(809,3416349),(811,3514653),(812,3547421),(813,1947304454500553425822304321011718),(815,1026906480504512540),(818,3449129),(819,2531625),(820,3547433),(821,3186987),(822,3219755),(825,3350827),(826,3416365),(828,3481901),(829,3547437),(830,106114751766686),(832,3416373),(833,4612235504314728464413),(836,3547445),(839,3350847),(840,126035128817725671611801620),(846,3547457),(847,3006801),(848,207996898847158477818741964804),(849,3252549),(852,3252551),(854,2292174757820739162940198795452420),(855,11601918239148144921601668024386151288284498960420),(856,14610298737421724516418),(857,8264992624863697272860),(858,14499618272979467206722),(859,15053020595190753755202),(861,1080980472224153625),(863,3318097),(865,3416405),(866,3449173),(867,1391662868097171476),(869,11363577188362316185625),(870,980563363679057017564230549533),(872,869292046472790173),(873,1031441426414936227),(875,1080989263283986472),(876,3514721),(877,14647012061241271173124),(879,126035128867289459990167588),(880,3449189),(881,3121509),(884,2393604140929220610521119094079558),(886,3449191),(887,14698422429),(889,72845197015620544632070284),(890,144294678971646624732516993322805027389446),(891,106114483224729),(892,14462814868371346866222),(893,11363757328498919055396),(894,21104029974469940051260169932947824646),(898,1148547663124029610),(899,8707655931444088512657),(901,123706736386201),(902,85838345315541998721253396),(903,106115020202148),(904,1148547113166889158),(905,1080961229026328735),(907,1715907196317302832),(908,1053937981860364442),(913,3137845),(914,140754200436967),(918,95118293147785),(927,96718677764131256136867865),(945,14020088513050473627693),(962,1053962173263609884),(978,314474553079809160782423752749),(993,14020088508100255383581),(1007,12617949333),(1020,14020088508101262155836),(1031,14020088508101597700156),(1042,11806425149670160597009),(1053,11806425167262682415121),(1055,11806425149670294986797),(1057,139104060407981),(1059,16980582625),(1061,140754468831425),(1063,139104932954305),(1065,124826276879692069931376734),(1067,109962706296876),(1069,1053963823134769180),(1106,9298212976966775767068),(1107,11476967556),(1108,3449141),(1109,1153060608667033781),(1110,1153060608667295957),(1111,2150158270771006118228631549427716),(1112,3481957),(1113,2924853),(1114,37178453918299658996064292),(1115,2629929),(1116,3383655),(1117,2941285),(1118,3416445),(1119,3121473),(1120,2924865),(1121,38388006873149807691825181),(1122,3514709),(1123,3121461),(1124,11363649245956354228265),(1125,9372085528807870210174),(1126,11363649245956354228269),(1127,11363757354887399489581),(1128,140754468831405),(1129,105559626424384),(1130,11363464594523139973161),(1131,959370086870974621),(1132,14020088513048594579485),(1133,314473646385412903172473061424),(1134,8032626523057476888865985815355398),(1135,1139547061073256666),(1136,1139540462392541341),(1137,125906229436578),(1138,15369412773),(1139,96718234826097956214775833),(1140,111229772159303515055644720),(1141,11074289813),(1142,314473646385417427663358271535),(1143,3383679),(1144,16980025492),(1145,139102516584601),(1146,108203546859990918779166818),(1147,15369470133),(1148,2039913),(1149,15369412756),(1150,125908377051289),(1151,139101174407316),(1152,16980025508),(1153,2576175540341064627133942006718505),(1154,125906699329709),(1155,3137905),(1156,314473646385435442063478226985),(1157,3121521),(1158,37782916774043986845630496),(1159,140754200355045),(1160,1153060607123488925),(1161,140754200436965),(1162,11602063180378978631385551997240802435342587330566),(1163,2150158270771006118235229424582662),(1164,1153060607123529885),(1165,1351829),(1166,12617949349),(1167,1540277),(1168,122610177507483),(1169,1416251142692081984208213320688541224237604870),(1170,9445818456959310438560),(1171,2629941),(1172,16711983305),(1173,1884331),(1174,2531629),(1175,114852565098906732856778781),(1176,1139547611097170093),(1177,139101174407332),(1178,3416421),(1179,3023205),(1180,309519165702261730006217859080),(1181,1044961021927170212),(1182,111527391626411831571283980),(1183,309521886043610277204814233612),(1184,1117014211944939548),(1185,1157565308677783648),(1186,13208400238163696214089),(1187,309521886228077717941909749772),(1188,1157540016085541020),(1189,14020097521898190503981),(1190,140754603090151),(1191,139100369035427),(1192,140754468577477),(1193,1445688469291827220),(1194,19647258416743740181053460),(1195,846776247359135892),(1196,1135006073687121981),(1197,95668317429913),(1198,140204713124072),(1199,140754200436937),(1200,140754468700317),(1201,12617785503),(1202,1148557009912299708),(1203,139104932995303),(1204,111225861386506744800010320),(1205,1062977070777934025),(1206,12617900205),(1207,12617769117),(1208,11611119760),(1209,1711436584052031539),(1210,1715922041267847188),(1211,309514329408723493776458547220),(1212,1117018063993380901),(1213,1607818055877279780),(1214,1117023015085490349),(1215,37178306330818128495681572),(1216,117110136479897),(1217,1711437685778645052),(1218,140203706245308),(1219,111225344855152483302383633),(1220,107599010140683813456879657),(1221,131403519107230),(1222,9335119983066211024940),(1223,1139547061341757658),(1224,132504104607902),(1225,140754468700353),(1226,1085496718383685828),(1227,15503401104),(1228,77380587593335932066791632),(1229,1153060609002873052),(1230,140754603090155),(1231,1040457422299799716),(1232,1153060607593291957),(1233,8449514104402369257605),(1234,15369347237),(1235,309521886043776919737882509337),(1236,136905372770497),(1237,14295580828),(1238,940942028867007175288410308644),(1239,139103590260893),(1240,7708197100478522779962659396091940),(1241,1445673074249859080),(1242,1044961021121560709),(1243,71334187369106840803901597),(1244,9335174027361385980077),(1245,140754200338633),(1246,279794096136912682019092430868),(1247,107598567378293647781240873),(1248,10921089541962830520356),(1249,107598567396306945705582628),(1250,2924841),(1251,1157562001888608352),(1252,1085497268072390820),(1253,257511175429753319072771342344),(1254,1947311891813782304172406491709446),(1255,71334187369105191335133341),(1256,140754200355017),(1257,117110606307485),(1258,117110606307481),(1259,13208440776058035019846),(1260,108203546837467422882717769),(1261,309519165960714326864380264496),(1262,309521886228293921512698118192),(1263,14056905430107817787428),(1264,309517654655852345188011106340),(1265,1013427027301343380),(1266,89464680070535919931039752),(1267,2535603291981925519085945703858217),(1268,9372081033454781276352),(1269,99517413490836),(1270,9372081002112122069045),(1271,1117025214645706970),(1272,2941225),(1273,1153060609002799309),(1274,1148550411634647238),(1275,66497856833785376866992273),(1276,14093884498194169839678),(1277,131403183644834),(1278,111225344855152483302449200),(1279,1080989263283986477),(1280,75264155698213596261810308),(1281,77380144830936419401334960),(1282,125355868725285),(1283,309517654655852345188011122724),(1284,1044945619904946245),(1285,720662262310830213),(1286,1044956623343788230),(1287,1117025214645616684),(1288,1531332185201279061),(1289,1391669462683688996),(1290,31434026890058544154181652),(1291,77380661380308376802107568),(1292,1153027619291504800),(1293,9298226489421435977940),(1294,1026915276597567525),(1295,103365838479514),(1296,1711437685778513980),(1297,1031445275242733716),(1298,140754603057387),(1299,12617883811),(1300,1080989266974998565),(1301,1026904281481256984),(1302,15772123309),(1303,15772000413),(1304,1715904446934056980),(1305,37783433282875301464145940),(1306,140754602926299),(1307,140750441783456),(1308,16979828890),(1309,12617883780),(1310,846771848238801045),(1311,95118293147797),(1312,95118628724877),(1313,1387163114612752404),(1314,139648446685212),(1315,13134568226422339821604),(1316,139652204781652),(1317,13208945181965146710114),(1318,65969186483454131075728296899736969222),(1319,1612358493171146853),(1320,136905372737737),(1321,111225344823623436009480237),(1322,10957874945921974403120),(1323,111225344855152482161369129),(1324,9482747973347549380672),(1325,2576145827663652890332513010057222),(1326,103366241132707),(1327,107598567364772951415431204),(1328,11363577188362316300313),(1329,2398355981899552628777),(1330,99516675235989),(1331,1153060607593291949),(1332,1157564209166270528),(1333,742796666782169733297973993489),(1334,10920940888539705581573),(1335,89464679944432381115793433),(1336,2576128492272046993798200480104454),(1337,14093884496544566927422),(1338,1144052859253260407),(1339,17614096571487847502513096722827354118),(1340,1121526065091354788),(1341,1026915278812160037),(1342,34156213151735780800331821),(1343,1445712658212134948),(1344,1008892082800304153),(1345,107598382910851810972770345),(1346,1053962173263806516),(1347,1950115816477630472),(1348,13134568225872584024105),(1349,119688341966159519812812806),(1350,19647258416742091249156116),(1351,732894658104812587947611463705),(1352,1053962173263904832),(1353,9924726655810712150020),(1354,139654083829872),(1355,106114550341785),(1356,1139539913710731452),(1357,2576168112700828914875934930616368),(1358,9372081033455251226816),(1359,111225861386506195044180016),(1360,14093884496544566927454),(1361,16711999689),(1362,1153060605781188768),(1363,128657491853352),(1364,1720444884832141391),(1365,14093884496544901898271),(1366,1139536614571606189),(1367,1657386792259280944),(1368,1157564200911765600),(1369,10920940906132227260441),(1370,1333122667527872517),(1371,11806353092076257058845),(1372,1333156206390673449),(1373,21103076624462356867322824549736693764),(1374,2150158270771006118239079124484100),(1375,864785694038827049),(1376,1080992568060772464),(1377,1139541012483776624),(1378,129757741350981),(1379,1053962173800874068),(1380,11806353092076257116185),(1381,1135035763589218428),(1382,1144013822228414508),(1383,89464348029139843910148101),(1384,980472087565787576298069237766),(1385,774681262677172264),(1386,564532698138107373520033136656),(1387,1062976521022021796),(1388,14020088513050473832525),(1389,11806208974137992618001),(1390,594245072691046850945888796688),(1391,628911625031406149845175746576),(1392,125907034874029),(1393,1393950399321239855270936927649620371093790726),(1394,11031504262140027600902),(1395,11806488200064943906857),(1396,17047535735),(1397,14227873832),(1398,13134563722822712401961),(1399,99517413499012),(1400,12148121765),(1401,1062975419295572101),(1402,9187527986383426224180),(1403,140204444549313),(1404,12148121757),(1405,1148554809546907849),(1406,8486317514509389709340),(1407,309521886228275893918706802729),(1408,9187564039926101622936),(1409,106115020071060),(1410,107599010100150317097525289),(1411,1715904446934171684),(1412,1062975420436422789),(1413,309521886228262372124238692393),(1414,14093884496544365551703),(1415,1607853794636169276),(1416,309521885896220999688657412137),(1417,14056927951404959334448),(1418,314474553079809162984064254000),(1419,1269912),(1420,8892375602350102446216),(1421,16712081601),(1422,1135017065582338073),(1423,309517654655852331994207133737),(1424,212522434585259103273066868442397856799337966311882756),(1425,1153045214564941857),(1426,1826968),(1427,88520887705732),(1428,954866487243538584),(1429,12148047933),(1430,136905372737735),(1431,15704883371),(1432,11363649242107861958661),(1433,72846488485888830138253452),(1434,1445724208050831420),(1435,3023169),(1436,7822158146316853059645),(1437,11363487112520337170452),(1438,11806488217657465602079),(1439,119859720831134),(1440,1445712658212134920),(1441,89464679944441726964629529),(1442,17114833145),(1443,1139547610023633084),(1444,140204713124078),(1445,130870389266233430349479961),(1446,93393688858179925933588505),(1447,89464679944430731848351769),(1448,1153060607526346940),(1449,111225344864159682825420845),(1450,10957897465019623071814),(1451,29319587364910404303454237),(1452,111225344864155832655675433),(1453,886400735498763035597200875593),(1454,628948804444721803117698023622),(1455,14093884494345342271579),(1456,103366241001625),(1457,109964048474176),(1458,11806488226453558517792),(1459,139100368904340),(1460,14315015690164528848900),(1461,108203214782563847118708809),(1462,17047683191),(1463,11806479192865823391789),(1464,117110136406169),(1465,1607853793696514108),(1466,140754468774061),(1467,8032626523057476888865985211269126),(1468,33618284619384327458371982062544243192906750754841),(1469,125906229502100),(1470,309521886228262383120697229360),(1471,111225861386506744732852297),(1472,107900798693564821878898713),(1473,2576175540340474259265989263196185),(1474,983017480915942727563469815814),(1475,2150185509078721673959301611405318),(1476,1711436585461702716),(1477,13577312601638340780073),(1478,21103644591356310488466182758950109190),(1479,1387190602873348132),(1480,116561655021593),(1481,11363649245956354187284),(1482,10920981453922841788457),(1483,139650862604352),(1484,15906726042),(1485,63144577091456966753701091441725644806),(1486,1711436585126092892),(1487,881506399244266231986502672420),(1488,1032535084037082625524195827748),(1489,132506923622573),(1490,3434420939639543337634424304236807586849013764),(1491,119988322805688494725439494),(1492,8052879221495280078494403244793862),(1493,230484563739599288719778361528930197283037322449829892),(1494,2535581007550171765673003126726697),(1495,17114800321),(1496,87971199090697),(1497,136905372770529),(1498,11806353092076122742801),(1499,16711999717),(1500,8032775075259351722838073734086716),(1501,1711436583984922653),(1502,1711436584387829820),(1503,17114800353),(1504,140204444623080),(1505,3121449),(1506,990909029164490905),(1507,95044101707454091715369954309640729166403027895263238),(1508,285881048315881406861532400509152149636045493932359708),(1509,2535603289261842280826845526302756),(1510,140750441807905),(1511,11806353092076122800153),(1512,1711436585058664493),(1513,309521885785414416314422108201),(1514,106114550341789),(1515,107598382910851808959569961),(1516,76473450461726245536760008),(1517,982954919004746136508650536964),(1518,13134550210372348305444),(1519,881506399096678750456002289700),(1520,983017480915942727563469889542),(1521,419244659132234346855631746457575073382406),(1522,16643792981),(1523,139651399532641),(1524,1711436585125773363),(1525,114859316620744659466362925),(1526,8032775075258761300915379784613917),(1527,2576175537318417996189787459264548),(1528,1711436585059000380),(1529,11363649242107258019859),(1530,1148550409084174512),(1531,125906699329699),(1532,11806425149670295044137),(1533,96718677764131257546350633),(1534,1416267480067549217976298903756539765817999366),(1535,13221798050),(1536,14020097521897922068509),(1537,1135012663307706397),(1538,6510256168),(1539,140204444623077),(1540,1026937276964839561),(1541,38386863053418397889306665),(1542,83569393967128),(1543,1144037464883069046),(1544,123151745458201),(1545,15033081881),(1546,15034122265),(1547,108203214796077944535818338),(1548,13208400243661858463845),(1549,77380587462704050920988756),(1550,14056991006198124568677),(1551,8486457106853968863316),(1552,815246651317002393),(1553,4686036006804967432284),(1554,9482747966749674209344),(1555,1157562000948854848),(1556,309521886043808464729033637924),(1557,13134590746619634556964),(1558,13134644792563942072356),(1559,140754603090095),(1560,9482747966750479515712),(1561,1157562000948772928),(1562,1157562008532287552),(1563,1157562001888510016),(1564,1157562001754292288),(1565,106114684666013),(1566,38388006967746293205008420),(1567,7822284272946888998961),(1568,9482747944760381505580),(1569,38388006967746293205049385),(1570,9482747982143776850032),(1571,14020097521898190544941),(1572,9445872504553489268901),(1573,16980025498),(1574,12147990681),(1575,13577880060690826919984),(1576,314474553079809160784839671856),(1577,4686036006804967432240),(1578,14020097521898995810349),(1579,37783433377474536360345636),(1580,12147916837),(1581,1392792),(1582,869298637703053340),(1583,8412530538214551486492),(1584,14093884498194169970782),(1585,309519165813126850280675516457),(1586,8032775075259351700320075597234236),(1587,106114684551229),(1588,13134590743870720876589),(1589,98962556657716),(1590,499737),(1591,16980123800),(1592,314470925970277396722475245613),(1593,9298185895994377142317),(1594,1153060608600219836),(1595,13422567464),(1596,117108861280405),(1597,16643792969),(1598,14631313578),(1599,8117553784115227164812),(1600,1891547581784653856),(1601,1327109),(1602,1144042962843959422),(1603,1947311891812675323878802223988742),(1604,140754468700341),(1605,13171538285659498971196),(1606,85841886923752822800597012),(1607,1153060608599883949),(1608,9335174018563144925248),(1609,3434717672177818185975586781675088616169373720),(1610,129205234147482),(1611,1950115816477630500),(1612,1616849444052213796),(1613,107598567396306946577735716),(1614,139652943814814),(1615,10920981455572914479140),(1616,10920981455023158665252),(1617,1884348),(1618,66497856833788126115897492),(1619,136355147104460),(1620,1121524415822626856),(1621,11611119748),(1622,11611119770),(1623,89766911556991165378666532),(1624,99517413499042),(1625,1351812),(1626,119988322805682997972582406),(1627,16711950529),(1628,16712081609),(1629,1892484),(1630,127005740966037),(1631,4649875535349871093515808937756015044008812550),(1632,4237314471934450431324449309025285611068719110),(1633,109961364119576),(1634,14020088501504527933500),(1635,123158724780057),(1636,1139547060871864533),(1637,140754468642973),(1638,1153060609002922172),(1639,15906726076),(1640,14698381469),(1641,1085496718383685796),(1642,15975348768584749056008),(1643,309521885785355860172880551948),(1644,1032535083889495143993695445028),(1645,34155881083312061513310249),(1646,77380587629357579104518172),(1647,314470926117855854012699901988),(1648,136904700510280),(1649,13134644787066249257001),(1650,15385147558008749203476),(1651,9482747975546706985060),(1652,1157561452132696160),(1653,1157562001888378944),(1654,1711436585864364092),(1655,140754468577468),(1656,1148557009912176828),(1657,19647258416743740181028889),(1658,11611119768),(1659,107599010140684363212816420),(1660,1080989268317118505),(1661,131956832239721),(1662,5152356033651359825419088098033700),(1663,1139531112986681492),(1664,6490997545789672359931593154175008),(1665,900825485100638272),(1666,5152356033651359825419088098410532),(1667,1080987062314213425),(1668,983017480915942727563134156804),(1669,11611168925),(1670,1080962870977921073),(1671,1121510669915029640),(1672,8302034749398522790045),(1673,1135043461647204461),(1674,71334482607099957166186636),(1675,11806479192865823367209),(1676,2535581007550060963601474855968804),(1677,1116976276176281621),(1678,14295605405),(1679,1117002665797935145),(1680,881479806750249127858311807012),(1681,53175367128014906097874914103143931910),(1682,9187518994583979065480),(1683,93394131737694472273100836),(1684,107599010140682712871411717),(1685,8486529193584326156325),(1686,1144050660229914735),(1687,38388006913682204338290733),(1688,309517654397525855717827125280),(1689,1117019164847710249),(1690,123158725656640),(1691,117110136389781),(1692,1445725307763785788),(1693,90673421260580225223573545),(1694,128657693180092),(1695,1135012669683114037),(1696,14020097521898660306997),(1697,17614096554156082120614530692296097798),(1698,1153027620096680089),(1699,117110941851805),(1700,990909029768396933),(1701,96717644530287597777657881),(1702,103366241132676),(1703,10920940901734986129449),(1704,1153060608667295901),(1705,11363464594522804396052),(1706,16643792921),(1707,16712081637),(1708,309521885896220999688992956457),(1709,1482925),(1710,136905372786913),(1711,11843318657608319369257),(1712,279804976653797197261908082729),(1713,1135012670756855861),(1714,139100368904345),(1715,103366241001621),(1716,106115490029725),(1717,408551647433832443026168086536),(1718,519972560624373217060128007931353023217730),(1719,9372080991117005791285),(1720,76776124665503221772820606),(1721,9298194946623871098933),(1722,14056905430107817541668),(1723,1062975420973621412),(1724,12987503176741796053024),(1725,614084756198594192210584379445),(1726,17114800369),(1727,1157562006384918624),(1728,89070979195029),(1729,99516675203221),(1730,12148121764),(1731,1035937872505249833),(1732,126457259802649),(1733,990887036314656916),(1734,9150616501985748557988),(1735,1139536612960870564),(1736,117111142907997),(1737,136353669718103),(1738,96718234970215894344900633),(1739,12147916861),(1740,9482747966750614061140),(1741,9150400296213520326717),(1742,1144024264971395097),(1743,136352864411735),(1744,1135017065582436377),(1745,11806208975237772812317),(1746,117111747002525),(1747,111225344864155832655814697),(1748,9372085521654668328988),(1749,9150616501985748484140),(1750,139104127590613),(1751,1139547061073256661),(1752,66498484090639526938181765),(1753,136355147063500),(1754,76473708707056353756553269),(1755,1117021364140081309),(1756,1148557009375502556),(1757,990909029499961477),(1758,16643973223),(1759,1135006066506440744),(1760,990909029500076189),(1761,9335169515513272696860),(1762,66497856833788126115897497),(1763,136353669718041),(1764,8117414164280642871449),(1765,16643694617),(1766,16644735001),(1767,16644833305),(1768,11806208975237504278545),(1769,6004246896784072951435311922151428),(1770,140754468700221),(1771,1139547060871897309),(1772,34714098371525657022921081241429499609014902005766),(1773,139103590645933),(1774,16643596313),(1775,12148121748),(1776,119686534126683053747314694),(1777,6936691930377474965644),(1778,16644636697),(1779,128656551944347),(1780,103366241042585),(1781,1153060608197435597),(1782,1053968221517553861),(1783,732940296198286741161600286736),(1784,9335173996567811899444),(1785,9298113881829370470453),(1786,140204712665276),(1787,9335169524311380295853),(1788,11806208970289970487328),(1789,1139523418284466333),(1790,16979959965),(1791,11400596799839290130473),(1792,11806208975238309716009),(1793,83571407511576),(1794,9445872508950394675284),(1795,10920981438529343397924),(1796,1144040759390822424),(1797,8117414164280441512084),(1798,309521886228302930912586727472),(1799,41875347385992380920124295379782352937),(1800,103366241132697),(1801,905319193217540233),(1802,11678195856),(1803,720660062952104069),(1804,720662262310903941),(1805,116561655111764),(1806,13422567509),(1807,14228717665),(1808,76776124651994073097543806),(1809,729671110833111185),(1810,1947304454500553425822304320954374),(1811,119860459053213),(1812,1053963823135424669),(1813,990887036516016281),(1814,130681390189077229165064913413710123565062),(1815,3568249913155088812065552434829159434683613190),(1816,11611119633),(1817,130857723322541),(1818,139104932995301),(1819,11806479210458210877469),(1820,1121526064957006025),(1821,1135011022093910060),(1822,99516809420933),(1823,99516809494681),(1824,109961632555036),(1825,4259615216634763967252362663348849758540267526),(1826,881490083615948128473408380981),(1827,309521886228262389717431394345),(1828,1085493418573504676),(1829,1085497267938042057),(1830,16644735073),(1831,11363487112520941248532),(1832,11363487112521276825641),(1833,139104396091610),(1834,38387564200851425169113133),(1835,103915995856924),(1836,2398355981899217051668),(1837,8707921652069246017676),(1838,38388006913679454955257901),(1839,8264843975289668870229),(1840,1040457422299799733),(1841,125906699329689),(1842,13134824933800324931652),(1843,76773467956003656060903485),(1844,136354744139813),(1845,9335043396580758757524),(1846,1139531665762648237),(1847,11363748325148156264468),(1848,14647093138680357363716),(1849,4649875532691090536349992809444842007462723588),(1850,6378301695489896757695227242695485919118186025490785127940100),(1851,778601281187463919332310665721909525112275464991814131718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4c26383e10d69 0x350451081350c76 0x173c1638ae715b6 0x22a447786970e36) (w 0x39e613e859f0cfe 0x90e4b882430e0d 0x21a383ccd10685 0x131c02a85cd0876)) (q (w 0x28845dc83e717a2 0x1a644d388ef117a 0x8bc01b86930d2a 0x18d454580a715b6) (w 0x167c0a18ba904be 0x21e01588a680ab 0x2e5273dc50f0b89 0x14545484e7d8452))) (q (q (w 0x3a062738a5a9cff 0x1f7e14c87df11e1 0x5cc13248f18eb2 0x3a16597826c9d07) (w 0xb7416c846b102d 0x3a260e2826c9d0f 0x32a31cc00b0c71 0x342c5324e8b81e6)) (q (w 0x3a3e3bb87991d1b 0x1d5a208c4111cf5 0x1d4c1408d971d1a 0x359c1334e7b8506) (w 0x32ac3e54e91852e 0x23ac1334e938f1a 0xa0c7478d9691d7 0xa544824e8f8502)))) (q (q (q (w 0x3a561e08772920b 0x3a363e88e8d0f25 0xbfa74bca650f25 0x11ec4db8203004a) (w 0x1e52012c5070966 0xe7c60742ff94ca 0x11d274cc5c7057e 0x50431d4e9b8336)) (q (w 0x3a7e57887d09d3b 0x1d5a750caf10f31 0xe5403b4ea3852a 0x1efc16f81af1a1e) (w 0x37c1da83a5000e 0x1c6c36280990176 0x1f1c06883ed0b62 0x3a963ef877281bf))) (q (q (w 0x32a71dc2991c75 0x99413380271d22 0x7240178ae48197 0x2bb40be81bd03c2) (w 0xc741d24ae5830e 0xbc545862f007a 0x12f40158d0e9d4f 0x6cc4718ea98352)) (q (w 0xcc072844d0e16 0x5e43908669037a 0x12442cb860102e6 0x125c5414eab8b32) (w 0x139466f4ead88b6 0x24a44468eaf830e 0x22543da83b5106a 0x21dc003889b0362))))) (q (q (q (q (w 0x166405d86010922 0x99413482990b2e 0x3ace14c87b49d63 0x3aa2453c8a704d9) (w 0x394226870b0366 0x1c05d81a3003e 0x165c2cc81730c02 0x360c0ba826c9d53)) (q (w 0x3ade1da87da9d6b 0x149c58a4eb98082 0x328a75ec4e91d77 0x314275fc0070362) (w 0x1d5a760c5270926 0x165a761c90509d2 0x211c74c4ec58c02 0x3b261f085b09d8f))) (q (q (w 0x3b2e16d82dd0901 0x315246cc28311b1 0x12743d94c558502 0xabc4a78de89d9b) (w 0x32f665e8268929f 0xb8c46c86e319ed 0x37a6437878910e6 0x37a2767c0b7076a)) (q (w 0x2c3c67b4ed1852e 0x3b42587c2e309c2 0x167c7678267076a 0x12f465e81790922) (w 0xc4c2cc85970c02 0x61c6ba4ecf9d32 0x22526bacc4709de 0x21c2768c847176e)))) (q (q (q (w 0x338443a4ed3876a 0x1ecc654859899c3 0x224c494882e9dab 0x3b664728cbc9daf) (w 0x16642cb86010979 0x3b7652887ea9db7 0x382e6858d811c15 0x39276fc22d16a5)) (q (w 0x1c2c0d48ee1803e 0x1e62771c1b30362 0x1ec436b84e9120a 0x2c3e24f8b0e9dcb) (w 0x1daa181c9510605 0x1dcc3b7876d1886 0x149c7618b149887 0x3b0e73d82310936))) (q (q (w 0x3b9e3b9876f0eda 0x70455a813d1d4d 0x1b145548d170596 0x1c6c477869d0cd2) (w 0x23641f687150e42 0x8942cf85990922 0x345c75e87909a2f 0x345e2cc8491044a)) (q (w 0x3a642cf890501bd 0x37c482877881bf 0x3b4c05b80991a2e 0x8c47588e3a9a2f) (w 0x9dc1308d171136 0x1a68bce991dce 0x3b9c05d8d1717ee 0x2c5411680de9a2f)))))) (q (q (q (q (q (w 0x149c77284990eee 0x1ec43d780b71d1e 0x3b6c68b87550f6a 0x1f2a06fce990626) (w 0x3b0458a84e9052a 0x1f3a68bc2310a4e 0x222422d8b11052a 0x992753c59f1a2e)) (q (w 0x2caa753cea71966 0x18bc6f74eb19966 0x1c840428de10cd2 0x23644ee890d0a56) (w 0x8c42708c5107da 0x212444888870f1e 0x167c7588ea70e92 0x5cc6c287d29d4f))) (q (q (w 0x223400382311d5e 0x3616753889b112a 0x361246dc23111b5 0x37c62180b70176) (w 0xfb46114d8599f6 0x1ebc3d680b70eee 0x36143aa87b50f62 0x241427487be9b0b)) (q (w 0x149c3c08283162a 0x1e8405b82310936 0x3b5c3af88351062 0x37e06f8d851252) (w 0x116c5888af10f9d 0x167c13b8d171112 0x16bc14a8eaa95e3 0x2244443823109c2)))) (q (q (q (w 0x9a474c859f15e2 0x2bc667d826704ee 0x22341188eaf1c75 0x310c578889b112a) (w 0x2bc667d80df04ce 0x1ec43d78c3d0f59 0x9a40bc8af10f6a 0x239406f826704ee)) (q (w 0x236206fc0df04d2 0x2bc62cf86090e42 0x564505c0411415 0x2bc43c68d0b000e) (w 0x1f2c43783b5105a 0x211413e8b1509d2 0x314c3f38747102e 0x3a6411885271886))) (q (q (w 0x1e4451f876e9a2f 0x20c40208caa947f 0x28fc0728d05076a 0x2f2c3c887cf02b2) (w 0x1fac4448a2915e2 0x1dbc3a5884d1036 0x3a642e382bf1a2e 0x28fe2cf8cfb01be)) (q (w 0x278469383a304bd 0x35cc6318e0f09c2 0x1fa444888871a56 0x33ec06f82bf147e) (w 0x30644f88b948747 0x22341188527147f 0x1fbc44d88951a2f 0x35021d1c0df0746))))) (q (q (q (q (w 0x1ebc3d686d7183a 0xe8c3cd87b50f62 0xed43e343a381be 0xa6c6514d858f7e) (w 0x1d0c57887889c1f 0x3a9e3f1883d1026 0x203439e8af10f01 0x3a9c75b83b51046)) (q (w 0x2c542748d851c1e 0x3616293849b0462 0x361413e8eb70fc5 0xe8c06f8599096e) (w 0x60c509825e9b0b 0xed44394ea7844a 0x36142cc84b71062 0x342c3e64d858746))) (q (q (w 0x26405a80071d4e 0x60c66a87209d4f 0x46266ac23118aa 0x1cb43e64eab880e) (w 0x3a9c072803319aa 0x16643c7849102b2 0x1fa44488af11ae6 0x1db43a488491032)) (q (w 0x37c15f8e991b0a 0x1cb61da887681bf 0x2fe416582b90cb5 0x20d26c2c23115ce) (w 0x1cb62cc84b70e5a 0x1ea206fc3a301be 0x12dc753c7a1076a 0x37e1d180df0b32)))) (q (q (q (w 0xa0c47388bf11b1 0x1e9614087a48747 0xa5c6858c5f04cd 0x23da62fc78d0f96) (w 0x24143bc8eb1852e 0x383c3e54ed398be 0xe8c1188c530f1a 0x126c29387a50b3e)) (q (w 0x6240bd8e749dcf 0xadc15c817b978e 0x1dfc13e8903162a 0x8c43bd87330f06) (w 0x1ee23c1c59f0746 0x126c29387a51c1e 0x203439e817a978f 0xadc15c83c31046))) (q (q (w 0x2f1c13e8903162a 0x3b4c77387831252 0x167c62983a30f4a 0x5ee293849b0462) (w 0x1f4c71d8af91651 0x2f1e24d8eae8f07 0x1e0c5e3872d1119 0x2c72396c0d5073e)) (q (w 0x1cb43f78d171252 0x5ee06f823102f6 0x1cb657c82951651 0x22243c1c45b1ab1) (w 0x3ac43c84b2999f6 0x2a1c39088d91a2f 0x24a4418849d0076 0x1cb43e782251652))))))) (q (q (q (q (q (q (w 0x1cb62cf80d5073e 0x2b6c2d883e115b9 0x136c27682b70572 0x349c73c86970e36) (w 0x2224514825f1152 0x206c426874b19f6 0x1fac13e80ab0b3e 0x35661e18830950f)) (q (w 0x226c3968a871252 0x2bf20bdc0df02f6 0x1cb6132826702e6 0x39ca543c78f052e) (w 0x20ba707c8bd1712 0x2b8c44389290786 0xe8c54387e91ae6 0x206444a88910b3e))) (q (q (w 0xafc0bd87491092 0x12643d2417b81be 0x24a448287a10f32 0x1c5445c8c190f5a) (w 0x167c7728e8f0b5e 0x29ca571c7b10a4e 0x1c8447786891756 0x60411a82230e2a)) (q (w 0x33f458a8d410326 0xafc67d86d70f5a 0x1e8c3cf87350b8e 0x1ec429387b50b3e) (w 0x2eae6df879b0f5e 0x2eac49483c30f41 0x5ec3da87af15c6 0x5e459540df81be)))) (q (q (q (w 0x5ee2708ec119be 0x38ba571c2951c21 0x2cae57382c7023e 0x27aa5d5cea104c9) (w 0x2bf66858afd1962 0xc40178b550381 0x2aa44838aae96ab 0xdc01d89cc920f)) (q (w 0x92e0e5824a939b 0x8c415b82b91ced 0x1a540c48e72955f 0x62613e82cb12aa) (w 0x50456d80371365 0x29365268a608283 0x1d9a658ccd11595 0x33f6551875f076a))) (q (q (w 0x984717c2951dc5 0x39ce65e8bb7123e 0x343c75b4cfd99fa 0x2774072837b0052) (w 0x1c27084a11d72 0x2edc38587e70fc6 0x6cc0d88cfd0eb2 0x8c42cf80df1d32)) (q (w 0x2e241f08b8c8053 0x361434a88bd0b62 0xb2a67ecaf10b3e 0x8ce34a86630466) (w 0x1d5c1ed805b0221 0x383c62a85b10132 0x243ae859f117a 0x1dac494875e9c1f))))) (q (q (q (q (w 0x8cc5ca8e75894a 0x3b40038e0f0cc6 0x10dc67e807900ee 0x2bc43a9814d0462) (w 0x24e473a4e0f8eba 0x22f432d80810466 0xfac2738ad9121a 0x10dc3ae8af11c1e)) (q (w 0xae415b82310b3e 0x205c2508c628103 0x139c486423385b2 0x2bc467e865b07d6) (w 0x34403b80790466 0x6cc0d88081176e 0xae415b8231086e 0xa606f8e990052))) (q (q (w 0x22f412b8b891579 0x32c3ac40818d02 0x1f9c626878c8197 0x158418f803c957b) (w 0x19a43208ab50382 0x13842d687210e3a 0x132c49a81c6863f 0x2a7c22e86ff0e02)) (q (w 0x19b41188b8d14b6 0x71e15b82b90c76 0x132e3ec8c4d0efd 0xc7c1f583e1038d) (w 0x2af427084cb0942 0x1dc03c8a8b0c5e 0x32c5db80d10366 0xa0c118859f073e)))) (q (q (q (w 0xa413b827d0502 0x2364399402981be 0x39433180b5117a 0x1c2c250803f0382) (w 0x6c43a3800700ee 0x1cc45db80d10366 0x37c74c8029005e 0x29e2014c2310b3e)) (q (w 0x153c3b580cb9572 0x173c4c184d509c2 0x1a5c47788bd0cca 0x167c16286930d2a) (w 0x2be43a944cb8462 0xa0414187590eae 0x21ba265c4cb04fa 0x38c440b874706de))) (q (q (w 0x153c065878d0f96 0x2e2429584d509c2 0x315446c8ad91306 0x22f433285cf13f2) (w 0x1a4c34a869711de 0x296e118859f058a 0x21432d802f0381 0x190416485611556)) (q (w 0x1c74477869d0cd2 0x2a6c29587150e42 0x2a7e2cf85ad0462 0x2ad62708bb71579) (w 0x2ae63bd8e110ef1 0x1f6a631cd0b1949 0x12842528abd1346 0x318c1ed8a9f000e)))))) (q (q (q (q (q (w 0x31343dc8d0b1b02 0xa0c55a8ab902b2 0x296c13b827d0502 0x3a6421b80290996) (w 0x1b6c341402981be 0x2ec05a879b0eee 0x1e401f8a8b01ca 0x1c03b870b0012)) (q (w 0x167c06881b30362 0x3b3a265c79f0e6a 0x268e3cd8ed5176e 0xe94111801b0c31) (w 0x1a2436282c504be 0x1c6c09e81330d2a 0x339412782510e42 0xfb434188d91186))) (q (q (w 0x4ce13e859f015e 0x14ac08f82350cb5 0x173c4fc82c5058e 0x1c5439088ef0d3a) (w 0x2edc36b46198b3e 0x9f409986191306 0x1cd43aa84cb1346 0x37c74c84370052)) (q (w 0x12845db88448053 0xa43d18231120e 0x702014c59f01be 0xb2c33484a101b6) (w 0x167c2d787210d3a 0x6c453240db8462 0x1f9c3c6829704ce 0x36e27080da8267)))) (q (q (q (w 0xe8c099cbb70265 0x32ea265c0db0b3e 0x9dc6cb8265004e 0xb9c04e83a48c33) (w 0xdc4e6863b07d6 0x19040e0817d0ac2 0x1c7433486c50dc2 0x27625087210e36)) (q (w 0x16b41f08e31038d 0x25643bd809d15b2 0x128430c87d90e72 0xe8c1188e99086e) (w 0xa0415c82b70b3e 0x71e2cf83a30266 0xe8c0e384e10265 0xa406f84cb0b3e))) (q (q (w 0x71e62f87e68267 0x153c26a84e10196 0x19942e78c551306 0x1a5434b88ef117a) (w 0xe8c11882c50d26 0x32bc5a144cb8b3e 0x1e0465587be8c33 0x5e40138e930c32)) (q (w 0x186613282671546 0x1a7416481350139 0xb2204ec2310e42 0xe1c09a8561166e) (w 0x1ce41188e31122e 0xf0c3ec86130d72 0x27456c85ad07c2 0x128454d85250a56))))) (q (q (q (q (w 0x1ce44ac877b0fce 0x3a6421b86190fb2 0x9dc2cf83a30462 0x71a04ec4cb0502) (w 0x167c1d1809d09c2 0x4cc5db84cb0502 0x119204ec0df0052 0x2aba099c2d905ba)) (q (w 0x2edc13e82330e8e 0x350a06dc27d01b6 0x135453c82330e8e 0xf8412881790316) (w 0x29843658ad91306 0x1a5434088bd19ca 0x36c4818bfb0a4a 0x37c04e827d0156))) (q (q (w 0x1b2a04ec0290b3e 0x5e40cf87dd04fa 0x15743e084d508ea 0x22f4320884518aa) (w 0x1cac24884a10d12 0x2aa4483872f0e4e 0x8c404e836b06e2 0x1ea204ec0290b3e)) (q (w 0xa6014809d076e 0x35d404ecae30f9d 0x2224248883105c6 0x36e5db85991546) (w 0x34403b8e19000d 0x27e20e3c1b30362 0x1c84477869d1656 0xa6c63142c98e2a)))) (q (q (q (w 0x1e440ac81c68997 0x1dbc06d87eb15e2 0x21343a587b11d32 0x2a8c6ac40db9036) (w 0x15761db8872838f 0xa606f802901b6 0x1fba06dcd5b1d51 0x3a6401480df1ce6)) (q (w 0x348c05a87948c33 0xfc340869701ca 0x1c03b86630cca 0x22340688b950e16) (w 0x1d3c5db81b30362 0x1f061188855103e 0x37c3b986191d32 0x1866014889b0f6a))) (q (q (w 0x702461caa31639 0x61c0dd49a38cca 0x1a5c3328231139b 0x230c06f4a5b8942) (w 0x2b42014c6190052 0x14ac64080df826a 0x93c2e7804d0c2e 0x2fcc12d85870b12)) (q (w 0x19944778681126a 0x2ac11886610cc6 0x3a62026c18b0942 0x1f32014c0291d8a) (w 0x27aa30cc78f15fa 0x198c0df48c3833a 0x29965968b0094c3 0x29da54dcc99090d)))))))) (q (q (q (q (q (q (q (w 0x9f472c8a6317a2 0x1c6c370846894ef 0x167c0b885b10b12 0x2b9c214861c953f) (w 0x23bc34e89f915b6 0x20a2214c7150e42 0xa255ac3c3076e 0x10244b040299d8e)) (q (w 0x240414c8c489573 0x361401c89e49203 0x8c434e86690c12 0x9ec13c8cdc957b) (w 0x170a568c5f704ee 0x170a57ec4090566 0x146a58ec4050a2a 0xfd45534b2b999e))) (q (q (w 0x234458e85010b82 0x8b46794c49853a 0x31243bb8799140a 0x39ec3274c499572) (w 0x30744c14c818ee6 0x37c4124c1d89c2 0x3a72412c6db174a 0x1c423a4ba5826a)) (q (w 0x222c118817a9933 0x33ec44c87ed0f66 0x1de20bdc02908fa 0x2d8413280bb15de) (w 0xa0413b8e7b04ce 0x5ec44f4aef8506 0xa444f417b8052 0x1fb448287d0994b)))) (q (q (q (w 0x149c014849b0f4a 0xa444c80290f66 0x5ee014889f02f6 0x1fb43e88e8d16f5) (w 0xfb4317831e995f 0xae40428c871516 0x1c8434e82c50596 0x31444c189dd0a56)) (q (w 0x21443a682310b3e 0x344c3b88d9b0942 0x3a6421b87ed1116 0xa0c65740858052) (w 0x3b64449431f8502 0x321e01487ed0ee2 0x704657c02f1c49 0x321c0424aab9556))) (q (q (w 0x21601487b302f6 0x21604280291b95 0x329404280291131 0x1ac465a8080810b) (w 0x6241f080b10142 0x22f45c48a2115b2 0x9f42cf82cb0d2a 0x360408c40818462)) (q (w 0x60c4a3417b80be 0x1f403c89710fa2 0x2bc43c980810cb6 0x10dc40e874d10a2) (w 0x9f42cf80291d32 0x62611882b9056e 0x20743a68851155d 0x626014818904fa))))) (q (q (q (q (w 0x6260c480290f65 0x1ac40408a4d1555 0x153c1f0881d0e9a 0x350446c8a2115b2) (w 0x23bc34088bd0cca 0x1a5c1b885250a56 0x240c11886930d2a 0xa474c843717f2)) (q (w 0x6243d9827d0b3e 0xa404288990052 0x1c5c62a4081994a 0x3aaa042c281045a) (w 0x1c0a68ca700b6 0x334413681cb03a2 0x162424141899a16 0x5ec653454f84b2))) (q (q (w 0x56414d8a2f19a2 0x2364510879307b6 0x93c412417b8b3e 0x209626a85588e2f) (w 0x240e1338eb504c9 0x37ba4a3cddb0fa1 0x14443e84a4d8462 0x2aae0bc818315ae)) (q (w 0x251a557c62f1ba5 0x2c1d284c907b6 0x2abc00081b90022 0x1284449888b1556) (w 0x1b240578a4d0936 0x189446e862f0c12 0x207469186850cf2 0xb2c09e863b0cda)))) (q (q (q (w 0x1dc423f87ed04f6 0xae415b88510462 0xa41da88330e9a 0x3232000c02910ea) (w 0xa741378aad01ce 0x37840c189790fa2 0x194c3408be104be 0x9ec05780010d2a)) (q (w 0x21443a6881d056e 0xa43b8847f0fda 0x1c6d88ca68003 0x74e0e981d51b02) (w 0x9e46bd8a3d0fa1 0x27dc27587d083ab 0x1a045c280990162 0x2a2c0ea8d850d2a))) (q (q (w 0x7140e9807700f2 0xa7c07680ef04da 0x1e4c2048a3902b2 0x207474c84370002) (w 0x11fc3f688510e9a 0x1b6a000c0290ee2 0x1d412c80f7002a 0xb2a03ac6890cb2)) (q (w 0x13ae11a81d3827a 0x20401480010f65 0x1b2612882588003 0xa43b840a18142) (w 0x1fb40578e58947b 0x1f44526c0290f66 0x2aae0148299053a 0xe92526c47f1499)))))) (q (q (q (q (q (w 0x2ab428883db158a 0x2bc12f817912f2 0x1a04361894f0fda 0x1f4411882c50d2a) (w 0x2aac0148a4d0f66 0x253c3f64a4d8102 0x293413d827f0fa2 0x451e80810052)) (q (w 0x1a5c3328376929f 0x1f4413c8231058a 0x359414f87ed1c16 0x28f43d987930812) (w 0x20400080291d32 0xd841804a4d929e 0xd862c889448603 0x3812555c2b31bf5))) (q (q (w 0x126c4764ac59996 0x2b662498c7091db 0x2a32638c27b19e5 0xb7422f4a8d84f2) (w 0x1ee03d863885bb 0x2f2a22fc58d10a5 0x124c66f46398322 0x28fe0718a3e90a7)) (q (w 0x15a0c4c29b0311 0x2f3c5bc405780da 0x2f2e0cc8d8e96f3 0x2faa03dc02f00f5) (w 0x62c68c4beb850e 0x2f1e1148bc6990f 0x376202bc33900ad 0x15344a74c8d850e)))) (q (q (q (w 0x329c1e38922929f 0x2a6470584110fa2 0x102414f888b0fda 0x21443c984a11aca) (w 0x29343d9874d103a 0x404080291d32 0x64a78a3d0a9a 0xf1e14f829d0ef1)) (q (w 0x2491c59910e9 0x5e46f4494f9c06 0xe7c1868b5d197a 0x338443b83130afe) (w 0x28f6626854d15d2 0x248e51e84911245 0x9ca51ece130649 0x171c4914a4d873e))) (q (q (w 0x160c4a780010b1e 0x171c5b680010b8e 0x160c4a78a4d0002 0x2a1a000c5c70002) (w 0x15fc2e38a750746 0x42a680810b1a 0xa5c47582649247 0x21dc0d883a3148a)) (q (w 0x2042c785c70afe 0x1ea449180010a9a 0x160c2a680810b1e 0x2062a685c70102) (w 0x33442088a99194d 0xcdc00043a38812 0x2cba19bc0811896 0x163e667857f83b6))))) (q (q (q (q (w 0x4e44738ad30595 0x1ecc54687d091d7 0x160c01449238fda 0x171c14e8923129f) (w 0xcdc05281390102 0xda400049238002 0x1e455d49239246 0x1dc12782510012)) (q (w 0x24ac1088a151976 0x1ecc11889790942 0x214440e874d0fda 0x25bc13683a31116) (w 0x1fb43c980ab053e 0xcdc0008e990052 0x171c2c189230102 0x1345ca43a3866e))) (q (q (w 0x8c43a6881d10a2 0x39643e88aad1116 0x1fb405583a30f66 0x102414f8001066e) (w 0x20474c89230f26 0xcdc2e385830052 0x1dbc6ae87708003 0x2db46ae8a94809b)) (q (w 0x2a745b6408195d2 0x99219bcae9057e 0xe8e3e882951d3e 0xb7c1d2809911f5) (w 0x20cc1c984b50646 0x1ecc671888b076a 0x226474c88930622 0xfb41d188750002)))) (q (q (q (w 0x236438d86e10d8a 0x1dc423f889f0b3e 0xed401e49238052 0x18bc535804f0372) (w 0x8942778cd7030e 0x3b643d9888b11ba 0x1a7433d86691246 0x1d3414188d90e42)) (q (w 0x11fc44f859f10a2 0xa43b883a310ea 0xe8c62687928747 0xe8e01487ed0ee2) (w 0x23c4704804d066d 0xcda026c0010b8e 0xe7c026808104e6 0x171c2c180010b8e))) (q (q (w 0xfdc653404d8746 0x1212040cdc5080e 0x32bc0e140318062 0xae465781b884e7) (w 0x2ec0d18268866f 0x11fe29387a48747 0x16a46218ec30edd 0x3a8c52e462f88fa)) (q (w 0x355c3b587830eae 0x23662cf80c7000e 0x12cc3b587831d45 0x127446c82670b32) (w 0x167c3178cb90ebe 0x236624d847e8c5f 0x1d4c46ec29713a5 0x1d94317877091e3))))))) (q (q (q (q (q (q (w 0x1f12317c253009a 0x314c46c8861120a 0x248e05f88650462 0x11f42cf88d91651) (w 0x31446ef87ca942b 0x33ec04e85270462 0x377c3e7409d88fa 0xa0c50a809c948b)) (q (w 0x94c026862f1246 0x94c026892311f6 0x314c62f409d8c5e 0x27450a8a450462) (w 0x94c026862f1246 0x94c026892311f6 0x125c3c1409d8c5e 0x1e0c472888a8f07))) (q (q (w 0x2fc13489810fa2 0x11a437185b09247 0x219a50ac49708b6 0x3404e8ec51246) (w 0x171c15f858d0c5e 0x2762cf8253009a 0x33da317c0c71975 0x18bc13481790632)) (q (w 0x2df4640871b0dc2 0x1d7c5db84a50ed6 0x39ec2cf85a91546 0x2a72491c76f0462) (w 0x1dc43b689231aba 0x1342e382bf0eca 0x248e04e85a904a6 0x1b8467b831b0379)))) (q (q (q (w 0x1c8438d81790cd2 0x27742d78827197a 0x218c11884e11546 0x12442cf886510c2) (w 0x9342694a458b32 0x1c0ba8343032e 0xeb4020839b07fe 0x1b8423682df1a1e)) (q (w 0x16bc290837b0e36 0x8c42708c5113ba 0x167c2d488911db6 0x9a40bc85990922) (w 0x9a41338e2f017e 0x38bc4434a4d817e 0x2fc1338269149a 0x9a2522caef148a))) (q (q (w 0x224c4c080bf1dc6 0x94c0268a4510ce 0x218a522c923013a 0x219a526cbb711fa) (w 0x1345228a4d11fa 0x2916491809d04a6 0x34305859716d9 0x16a42e382bf148a)) (q (w 0x2a745744a459246 0x29362e38ec5001a 0x26044728ee31125 0x324c0c0bf04d2) (w 0x2934433898116da 0x16a404e8923148a 0x94c02685c7057e 0x1cac31e8a4e813b))))) (q (q (q (q (w 0x248e04e8ea48c7b 0x21a405f80db04d1 0xafc2c6800d108e 0x38bc30540db8b8e) (w 0x165c47e826704d2 0x21a45268895017e 0x248c06d85c7057e 0x36e129804d013a)) (q (w 0x211c00688f31491 0x1342e382bf01b6 0x227a06dc92304a6 0x248c06d886711e6) (w 0x276129804d013a 0x1d5206dc58d1839 0x38bc3d74923813a 0x29343d8860b01b6))) (q (q (w 0x99c13488fd0f5a 0x3a3c3d380bf0b2e 0x2742e382bf0b52 0x2606129804d1246) (w 0x26043d388f30f69 0x248c04e8253009a 0x39204ec09d0f66 0xc6c2b049238042)) (q (w 0x1994320846d0386 0x1a5434b8699126a 0x16d218dc4e5030e 0x263c456498189d2) (w 0x279a522c39b0bf6 0x34a4f3c27d0b3e 0x2540b74a49824e 0x46400380ed05f2)))) (q (q (q (w 0x1434206805f022e 0x2566858c790536 0x25414d8a2f0e0d 0x279c5e9876f0eae) (w 0x1d4c2cf82bf0ed6 0x1cc43ae87610dfa 0x2f0c6a040958ed2 0x143611884e1172a)) (q (w 0xa6c37886090ea5 0x1d9c1838ca3090e 0x1d7c293847f0eae 0x1dac5db84b70eda) (w 0x1d843ae87310a1a 0x3b143b785990922 0x2524f3c75901c6 0x27a4305875f0966))) (q (q (w 0xafc2cb859913ce 0x38c01487650b8e 0x350204ac7590b52 0x2c2c270858913be) (w 0x277e2cf827d0942 0x157c5dd83831719 0x139c30487090e42 0x9f41188b1509b2)) (q (w 0x27a626a8e3893cf 0x35ac53c4a4d8ebe 0x3a0426a813d0072 0x279c3908bbb1a82) (w 0xae4118827d0c12 0xdf403d4a75894a 0x60c57f8cd5127e 0x8c42cf827d09d2)))))) (q (q (q (q (q (w 0x3d41614a95894a 0x89453581e51516 0x97c3a9875717c2 0x1a2433d8ccb053a) (w 0x135454486e70d3a 0x1d843ae87310b7a 0x3d63b58a2b0b82 0x296c6a786671a45)) (q (w 0x332c14e87530eae 0x3d43b689670ede 0x1d843ae87310ed6 0x17dc20085c115a2) (w 0x2a7607180290eca 0x16f255dc4fd0289 0x124454e8ad19b5a 0x1d942fb84010b26))) (q (q (w 0x210a54ec0e30052 0x214c569c75709aa 0x28ac3b782310692 0x375407a4aef8ed6) (w 0xa43b28aef0bea 0xee43b340f581c6 0x17d44af8cc295df 0x18243788a4f0ede)) (q (w 0x1db407a840f0ea6 0x1d943b0875d0e62 0x2a743b480e30052 0x2b4c2b040f58ed6) (w 0x182416587090636 0x1d843ae8731027e 0x1dbc1c084a10462 0x1a245d0431b8ed2)))) (q (q (q (w 0x13542b087090e02 0xc6c3a9829f0b8a 0x128411887690702 0xb7c5ee431b8ede) (w 0x26434083ad04ae 0xb2c4aa86e70d2a 0x3702527c13f0c12 0x1d7c52787530362)) (q (w 0x1d843ae87310636 0x1da407180290eca 0x1dbc2508231153a 0x1dac51580f512ce) (w 0x342c63c8e6a8637 0x9e413d87570ea6 0xa43b2831b04ee 0xa74516431b81c6))) (q (q (w 0x9ec1658a5b0eae 0x103c1a18753027e 0x8c418d840b07f2 0x1dac07a89670ede) (w 0x1da407180290eca 0x29342ac40f5953a 0x1044383431b96b2 0x4fc3a9829f1532)) (q (w 0xc6c384869d0596 0x1d94118849b0a4e 0x1d4a18dc0e30052 0x9e413d8757135e) (w 0xc6c5db876c8ec3 0x38d43b78a9d0ed2 0x1db218dc0f50ec2 0x369c25285270196))))) (q (q (q (q (w 0x19943208e390ebe 0x4fc16586970d32 0x103c1a1875309fa 0x1d8418d840b07f2) (w 0x3d471a876f0462 0xa43b28a9d0ed2 0x1d6404a877301c6 0x1f8204ac09d0eaa)) (q (w 0x2192026c09d009a 0x1e9c0c589df1d8a 0xafc006884710d2 0x3d607180290b8e) (w 0x1c1068365158d 0xa6c49581b519a2 0x1e1c51781591a16 0x236c3d289e70f8a))) (q (q (w 0x124441388650a4e 0x24a45d987a710c6 0x3d44308bb70b32 0x211c4348df30b3e) (w 0x1d042e382bf001a 0x38c01488111072 0xec2026c095009a 0x172c38a81ad062a)) (q (w 0x31442d789dd17fa 0x167c3ee87d90e72 0x100c6c540f589c2 0x2564141877b0172) (w 0x2bd42c187e301ea 0x34343f5849118a6 0x16a42e38ec50b32 0x6b62e3858281eb)))) (q (q (q (w 0x3d418ac8470fdd 0x171c15f81ad001a 0x34744d540f58fce 0x11f42e5c92b0637) (w 0xdbc34b8dd08ec3 0x27e429784ed1152 0x1cbc5448bf11736 0x38c30486e70e42)) (q (w 0x1e424d7c59f04fa 0xf6c20185b10c1a 0x1e0c3b087ce93bb 0x9f40718c1d0f62) (w 0x3476280f50b3e 0x3d407185c7057e 0x1d8604e8095009a 0x1dc515c0bd1c2d))) (q (q (w 0x6c40d980070e16 0x2fc43574a4d81a2 0x35045dd85cf09da 0x38c30487210e5e) (w 0x62c4ef859f04fa 0x277c52688908d5f 0x171c15f800d0316 0x32527c0f501c6)) (q (w 0x38c2e382bf149a 0x3d452787af149b 0xafc00687611d8a 0x13407a80e30b8e) (w 0x1f2a3b0c09d012a 0x33ec29387a50b96 0x11f42cb86011112 0x172c52688868b97))))))))) (q (q (q (q (q (q (q (q (w 0x171c15f800d0ec2 0x25402680f501c6 0x149c51f45cb813a 0x18043da889b0462) (w 0xafc00685970bee 0x13407a80e30b8e 0x1d862e5809d012a 0x1ed444a87c11135)) (q (w 0x342cb85f70c02 0x1d8407185c7057e 0x25402680f50b96 0x211c4464761813a) (w 0x171c15f800d0b96 0x25402680f501c6 0xdba07ac761013a 0x2a8426c84e70706))) (q (q (w 0x1bfc39485590abe 0x149c2cf88b90dda 0xc1c476848706df 0x126c49487db0fc6) (w 0x1f6439c85270462 0x1faa2e5c59f035a 0x343cd85cb1d8a 0xc542e382bf035a)) (q (w 0x171c15f81ad001a 0x6b45db87e8835b 0x1efc1b78b6a835b 0xc6c29387c70f7a) (w 0x2d543d282b71256 0x38c293823111b6 0x11f4248859f04fa 0x12142c48256862b)))) (q (q (q (w 0x198433188b90d02 0x38c11281830376 0xc6c3e7436f84fa 0x124423e892b06de) (w 0x1c36983428b97 0xe6c6f683ad017a 0x198427f8e328cc3 0x167c13e89dc8ddb)) (q (w 0x1ca63a5881b109a 0x1bb42a284d10635 0x21cc18385ca8637 0x2ecc2cc83151062) (w 0x171c15f800d1252 0x13407a81ad01c6 0x35da18ac09d012a 0x2a9c2a2c4ff134a))) (q (q (w 0x1e6418d83f307fe 0x1ec424885270f4a 0xafc0068bb30b32 0xc5423e80e30b8e) (w 0x25402680f5035a 0x60c54d4315813a 0x151456545cb81c6 0x1f4c18d83f307fe)) (q (w 0x8c443b83070b96 0x20d444d84910a4e 0x344948bb30b32 0x11f407185c7057e) (w 0x3d40d683150f6a 0xc5604e8095009a 0xc522a2c689171d 0x171c15f800d108e))))) (q (q (q (q (w 0x25407a81ad01c6 0x3cc54a4315813a 0xc6c65187cd056a 0x171c15f82b9056e) (w 0x172e42487af1122 0x172c042831b0f99 0x1e3a18dc8910b8e 0xf6c2018a210c1a)) (q (w 0x1d2442488190636 0x2edc417827d0f5e 0x24a45d985f71da2 0x171c15f800d0b2e) (w 0x25418a81ad01c6 0x13607a804d013a 0x37141fb84071c4d 0x1f440ac8d0b0536))) (q (q (w 0x167c5788b110f26 0x21443a6881d04fa 0x171c15f8771001a 0x1343f680e310ce) (w 0x33fc4c74095813a 0x2bc3c981591aa2 0x3d62fd825f0132 0xfd40308e5b194d)) (q (w 0x354414e85c3163a 0x70c10b82250fa2 0xc9401980410086 0x22641c985fb0622) (w 0x1dc400688670002 0x1fb407185c7057e 0xb8c419809d009a 0x2a2423484d505be)))) (q (q (q (w 0x3d434286251162 0x226404a889f0356 0x125c22d847d0002 0x3443387b30316) (w 0x1fb407185c7057e 0x1860268771013a 0x1f443c9850b15f9 0x2562fd827904f6)) (q (w 0x18602680611115 0x2e8c14d8d0b0101 0x1e4c48a81590fa2 0x1d3440e827d15e2) (w 0x1dc4006843710a2 0x226407185c7057e 0x18444988670002 0x1343f6888b0316))) (q (q (w 0xed443a4081813a 0x1340d6c8670357 0x15f428587d0862b 0x116218dc217044a) (w 0x14d429e870b1bae 0x2abc54545cb8bf6 0xb0c3c98a6b009e 0x24940f2813102b2)) (q (w 0x263c28583f50fa2 0xc6c2e5857309aa 0xc544198393095e 0x22a431286790d2e) (w 0x17ec04a80f50d0a 0x1d340c58081113e 0xafc3b8800d10a2 0x2743f680e30b8e)))))) (q (q (q (q (q (w 0x222c43380011132 0x1ecc02680611126 0xed44334061809a 0x1344198875009a) (w 0xb0e68587d08103 0x2b9c11283371bf1 0x1a5c342862514c6 0x9f42c482571152)) (q (w 0x1f442838242862b 0x207457881830f26 0x444c88510e9a 0x1343f6806110ce) (w 0x1343d98179013a 0x132465587d08487 0x2a2c11782cb00fa 0x2c400186db0ce2))) (q (q (w 0x1a74344867b04be 0x5c4390824f04a2 0x2bc43c9827d1442 0x219c40e88510e9a) (w 0xadc04e804d0fda 0x1b6c02584c88007 0x1a142c58679049e 0x19cc1178c8d0cfe)) (q (w 0x1ac435b8b8d09ea 0x167c13e800101c6 0x1f42025cd41056e 0xbd458c425584aa) (w 0x97a18dc4b50082 0xcde39086890742 0x1f440bdcd0b02f5 0x118c19b804b17a2)))) (q (q (q (w 0xc1f583e104fa 0x2bc43c980610636 0x20440e88510e9a 0x3443380011132) (w 0x38c2e382bf0ee2 0x1ecc04e804d0fda 0x1c6c0bd4003809a 0x95c18a88a90fa2)) (q (w 0xc57885890f26 0x219c13e881d0f66 0xafc3b8800d086e 0x1d3442880e30b8e) (w 0xe026809d0fda 0xf841f58a7704a9 0x2bc416487930b62 0x9f40008899103a))) (q (q (w 0x10dc43380810b3e 0x171c15f8771001a 0x1fb43a6885101c6 0x1ecc001804d013a) (w 0xe92001c243009a 0xf6c2048793015e 0xb7c107870b124a 0xe4c239857d0ae6)) (q (w 0x1a1c4628081096a 0x17ec281809501ea 0x171c15f8771001a 0x226404e87ed01c6) (w 0x227c03088670002 0x1f42025c04d0006 0x12c3d9818316ea 0x184001889f0bf6))))) (q (q (q (q (w 0x3443380011132 0x38c2e382bf0ee2 0xe04e804d0fda 0x19a430482730595) (w 0x12e15b82b90d3a 0x245c01c813d1395 0x2e40c440399776 0x1f4401c80618f26)) (q (w 0x35045c48c5509ce 0x8c4252804b0e42 0x10dc428874d103a 0x171c15f800d0006) (w 0x1fb413e877101c6 0xae404e87b3113e 0x97a040c04d056e 0x94434486090166))) (q (q (w 0x5c439082e5049e 0x128c13e8a21153e 0x2fc437a803881eb 0x18241f183ef0e42) (w 0x128c15b82b904fa 0x1f4407a8061027b 0x1d3440e888b17a6 0x34001839f10a2)) (q (w 0x1dc407185c7057e 0x20cc44f859f0fda 0x186026809d0f66 0x1f4464981b11a65) (w 0x2cc0048189000e 0x182412f87930132 0x93c12886890cd2 0x207451081710e42)))) (q (q (q (w 0x341cf88510e9a 0x1dc407185c7057e 0x1ecc3f6889f04fa 0x26001804d013a) (w 0xe627a82250071 0x34cc18384810a5a 0xae413e80e31126 0x118c4198081056e)) (q (w 0x241f783e300c2 0x18243908d410de2 0x1ecc3a68851103a 0x27402687ed113e) (w 0x11cc0d88bfe8167 0xe20bdc4a71392 0x224c69980b308c2 0xae413e887502f6))) (q (q (w 0x20cc0408899056e 0xfbc1f1806108c6 0x1c846a084d50012 0x1d34428881d0c12) (w 0x1343f6889f0f66 0xe646884039813a 0x3b429c843500ee 0x13dc0eb827509a6)) (q (w 0xbf4003839b194e 0x56405c83ad05ee 0x241ed80390f26 0xc040889900c2) (w 0x38c2e382bf001a 0x20cc3b8809d0fda 0x26bc43a4009809a 0x2743f6881d0d5e))))))) (q (q (q (q (q (q (w 0x20cc25188510e9a 0x5647154039809a 0x1f441ed80390f26 0x1d3440e8bd301ea) (w 0xafc3b8800d10a2 0xc1cf80e30b8e 0x20cc44f859f0fda 0x2404e804d0f66)) (q (w 0x2fec6d184f48073 0x1ac45f088a90d2e 0x2eec2e78353098e 0x1c843978d410b62) (w 0x167c13e80e30c12 0xfc42138c0a80c3 0x329c68e84c50fa2 0xd4c17b839b10ea))) (q (q (w 0x100c6a085b1075a 0x1843c982c90172 0x1ecc00480391116 0x10dc428874d103a) (w 0xafc0068003073e 0x9f43b880e30b8e 0x227c2cf809d0fda 0x12642404009809a)) (q (w 0x2f41d640398a4e 0x2ce11781d28103 0x245c4fc811f058d 0x1a5c57380b3171a) (w 0x38c5f88b9b1152 0x32cc23c40f584fa 0x222c17883ad017a 0x13541a983db01ea)))) (q (q (q (w 0x1cbc6a085b11776 0x1d3440e86090e42 0x9f43b8800310a2 0x2444f859f0fda) (w 0x3d604e804d0f66 0x222c00389150585 0x2e44f182f105e6 0x1d343d980f50f26)) (q (w 0x1dc4006843710a2 0xc07185c7057e 0x1343f6889f04fa 0x3402004c009013a) (w 0x1a74304804b1c5a 0x10dc428874d103a 0x171c15f8771001a 0x2400187ed01c6))) (q (q (w 0xae404e804d0f66 0x17ec45640f5856e 0x2764544889909aa 0x248a08fc6f10dce) (w 0x2f40d983ad0e16 0x21d408f88931976 0x1e4a08fc8330802 0x18240c4c27703aa)) (q (w 0x291444c811f157a 0x10dc428874d103a 0xafc3b8800d0802 0x1ecc00180e30b8e) (w 0x1343f6888b1066 0x382c3c9411f813a 0x9dc13c827b0fa2 0x47e08f800883a7))))) (q (q (q (q (w 0xe0c2c284611c85 0xc1c2af803906fa 0x20742e388931a5a 0x20201cc4a50e9a) (w 0x17ec4cd408185fa 0x1c24397803883ab 0x36d441980f50de2 0x34cc43a82b7073e)) (q (w 0x8c404080070362 0x100408f81d51132 0x1dc400680090006 0x1fb407185c7057e) (w 0xe602687b3013a 0x8c42528a7f17f1 0x20cc3d981d51132 0x100408f839f1b6a))) (q (q (w 0x171c15f800d0012 0xc04e87ed01c6 0xe601c804d0ee2 0x275c2af8a0908d1) (w 0x224c69684bb08b6 0x222c250854d0b8e 0x1c2437886e70f66 0x47e05e8dba81eb)) (q (w 0x47c00381b101e9 0x18240c4804a81eb 0x207411884a101ea 0x100421b88510e9a) (w 0x171c15f8771001a 0xe43d9800301c6 0x27402687ed1116 0x291444c404b8012)))) (q (q (q (w 0x34004804b01eb 0x38c2e382bf0ee2 0xc04e804d0fda 0x2746b087ec8097) (w 0x1343d9888b0462 0x34004840103a6 0x38c2e382bf0ee2 0x27402687ed0006)) (q (w 0x107c2e941898096 0x254492844f0262 0x62444c83930bf6 0x1dc400680090802) (w 0xc07185c7057e 0x27402687ed0072 0x5cc23c404b8096 0x12c178839b11be))) (q (q (w 0x100401c811f000e 0x171c15f800d0012 0xc04e87ed01c6 0x39a2004c04d0ee2) (w 0xe6004804d013a 0x1e4c449852713cd 0x2040038d0b0362 0x1dc4428874d103a)) (q (w 0x20cc25280030072 0x1fb400481830fa2 0x1e4a025c04d013a 0xf6c2018a210c1a) (w 0x34428874d103a 0x38c2e382bf0ee2 0x1fb444f827d0006 0x18204ac09d009a)))))) (q (q (q (q (q (w 0x207468587930096 0x227c23188510e9a 0x1c00481830fa2 0x1fb43d980950102) (w 0x1dc40018039013a 0x204003404b809a 0x240c189468313 0x3401c804b0802)) (q (w 0x1fb407185c7057e 0x1343b88003013a 0x36aa025c04d0f66 0xc4bc818305e2) (w 0x5e4026809d0fda 0x1343d9804b0012 0x11841f784f48097 0x12146a085b11776))) (q (q (w 0x1e4c30486f10e42 0x167c13e874d1a16 0x272444981890316 0x5e40c187d10a0e) (w 0x214440e804b1132 0x227c04a800912f2 0xc04e87ed01c6 0x21d4183804d0ee2)) (q (w 0x141c4e488931a66 0x1ecc4bc81830fa2 0x12c44c800902f2 0x134419809d0fda) (w 0x2547248038812b 0x226400481790006 0x2264522804d0096 0x38c00680030096)))) (q (q (q (w 0x27402687ed0ee2 0x1e1a001c5c7057e 0x311c14187c515f2 0x2d0c33188bd1306) (w 0x21843d3886509c2 0xa43f0882710d2 0x13845c08c9a8013 0x209c43488610f4e)) (q (w 0x71c44840398002 0x163401c88650097 0x239a004c0090b02 0x2be459c8787166a) (w 0x167c0c384e10f8a 0x21a443087a710ca 0x356201cc1790fc2 0x2401c80958002))) (q (q (w 0x1e0c6ad87c48013 0x1e9c2cf8d5d10c6 0x1f8443488610052 0xe600180090052) (w 0x171c01c8d5d15d1 0x2fba004c0030012 0xf14413403989de 0x190a0c4c003013b)) (q (w 0x217a0e3c28109de 0x331c00141898312 0x2600481898312 0x128c17084ed163d) (w 0x35043718a8883a7 0x2b6c5d28b7683ab 0x185c477869d0a5e 0xb9438a87210c2a))))) (q (q (q (q (w 0x2a7c510824f04a2 0x128c0c5859f02e2 0x209c1de8b90841f 0x2400180e30052) (w 0x90e23e8eda8013 0xf1412ac3bd10d9 0x1e2c35989d284e7 0xeec41442c38fca)) (q (w 0xbce139882b0593 0x239a17bc0030486 0x9ca18ac4e11a72 0xc54439831b9d8a) (w 0x1e2219bc003077a 0x260a1ccc7e311ba 0x2ffc1d643a19786 0x1206062840304d2))) (q (q (w 0xe62242c3bd0005 0x2419b8003077a 0xc542408780866f 0x20aa240cd5d1062) (w 0x20a40d884810776 0x20bc3ed80090006 0xa17bc2f7066e 0x34dc6ef427384e6)) (q (w 0x12061de87a8866f 0x131e3bb8e5713a5 0xbdc264c4810005 0x115217bc2f70f42) (w 0x25b44b88435029a 0x18bc30c445592de 0x13d614182811b2e 0x25b4061814d0995)))) (q (q (q (w 0x342c201814d800e 0x13d4285c9590ef6 0x90e14182770486 0x13d613280c71965) (w 0xe6412183bb0585 0xc14182810012 0x2d04473424385ee 0xbde1de886e8587)) (q (w 0x90e121882d0006 0x21da1ccc2251395 0x99a242c835090a 0x90c24244f589ea) (w 0x1d0c09e820e8487 0x36241de883d1026 0x1e2209ec18b04fa 0x4f41de87c71a3a))) (q (q (w 0x21ca09ec59f17a6 0x4f46ae852d877a 0x4f6001818b13be 0x4e40518953058d) (w 0x10d459185d28a5f 0xfc414d896f0792 0x18040ea84db0736 0x3414438820f0806)) (q (w 0x204c3a187c70f12 0xe7c2e382bf107a 0x2f4c0e9843704a6 0x9f40c5852f0b3e) (w 0x74e00183bd0006 0x53614d8d0b0299 0x357439487cf0f22 0x2f4c09e852f03a6)))))))) (q (q (q (q (q (w 0x277c2cf827d0006 0x4f600482430316 0x8bc3908bbb1719 0x74e13e8c710c12) (w 0xc0e98d1d0f01 0x1cf440688230316 0x167c6c386390f7e 0x20bc0ea84db09da)) (q (w 0xe6c14d845483ab 0x75429787810806 0x18046c386390f7e 0x171c09e88311aba) (w 0x167c13e80030012 0x26121818b13be 0x2cf402a88c71981 0x1a545c18adb15ce))) (q (q (w 0x20ac65f84230dfa 0x208c406873d1052 0x38c0c5800904e6 0x90c2cf827d0006) (w 0x198c3408ba88013 0x9f44e581c301be 0x2417b882c80ab 0x100c0a640098006)) (q (w 0x65209ec7cf0f22 0x35045f88bbb04a2 0x1a5434088bd04b2 0x9f409c80a3058e) (w 0x6560c081930322 0x2600484c90f41 0x1c8430e86891751 0x4620eacc470456)))) (q (q (q (w 0x24242420f8186 0x8ae4a787e08013 0x239c41388b714dd 0x2ecc35d80010462) (w 0x9ce68b87ea8487 0x2edc76988d90e59 0x43f08787052e 0xbde2318bb304e6)) (q (w 0x9a447380991365 0x209c3f088650076 0x90c0bc8bb3012a 0x25617b82830272) (w 0x25604a8ea70f4d 0x1d0453a8c1f13cd 0x38c01488111072 0x29e44954243894a))) (q (q (w 0x33445638513139e 0x90c3c38a2f0536 0x15466a81790f8a 0x1d044328231094a) (w 0x1e9c01d88111072 0x15615b80e30052 0x2ea465a809b1709 0x1a2456d8a8b0487)) (q (w 0x15217bc27d0d3a 0x38c01488271766 0x350426a80ca80ab 0x1a5c43188bd0cca) (w 0x2fec25288db0d2a 0xa413e859f0462 0x5e401240cb81c6 0x37c10b829b1752))))) (q (w 0x2b9c16382c50f8a 0x9f434e86891c02 0x219440888390e82 0x38c01488270196) (w 0x4b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69826572361793),(1,8523358232),(4,9298280534814577647681),(6,1144037463540572278),(18,39554664814778653984806947076068890981779743514649),(20,1121466134123159617),(24,13208400238713586335751),(28,314474552747727231760134938660),(30,9740205143287027277828),(37,9187559474197422579737),(38,136897721016344),(42,338959291168701160675642843815703170424857),(43,62871706564247692854304901),(48,172884213611704977710878363901544854953990),(53,14942214005766452543494),(56,130307497607341),(58,71952517551897442362540282866691112966),(59,11678236816),(61,23576857594766550171230217),(64,1031445275242340485),(65,13577312605488510410769),(66,4686036006802416975917),(67,13221847205),(74,41376866597741840902788433082971488281),(78,954873078675570713),(80,1387155418501259283),(84,309519166034501308108228821040),(89,11806208974137992650769),(107,119857371897885),(109,4686036006804967432252),(111,119686534126683053747281926),(113,974901),(117,47193313638435220486882517442623586316),(120,117108861247637),(122,1139547060267819120),(143,990909029500002437),(153,1603340847951945795),(158,8855450582402248048668),(160,2398346968101550194705),(162,15705219276),(166,1013430876733022365),(181,1008911880453062808),(184,38388006873147058308923428),(189,132506990731493),(190,13134568226422339739683),(194,89464347790447414392070149),(196,1008922878186348609),(202,11602063180375987625006121297464776991534076862470),(211,125356406571173),(213,16643694665),(214,16644735049),(227,309521885785522502704942096409),(233,95044101629391955281931988094082271491133219872645126),(234,95044101573640090624050123384702041555149110458392582),(247,13134568225872584187940),(248,130304745775269),(253,8707709976289488437405),(263,66498779238544706290942085),(272,21103786607843360405955800021114101766),(275,89464347776934416151093256),(277,76775976978939745522950196),(281,68913383912995886241062953),(283,1582186420220897410657437207363590),(285,132503030833310),(287,1062955626542694557),(289,65969186582489334403057685925665644550),(291,131954281685164),(293,8855301943827430203536),(294,1135039063399366828),(298,123151745359897),(313,1080989812166918172),(353,2292169796388068511225111696842760),(356,109957672927257),(366,250093812170447533423001124868),(373,11953868503918762827780),(377,15034023961),(379,589390163536992843310308874452075125350406),(381,69218567076679453313663109),(383,9297974253752610160668),(384,125357748953229),(385,9445872501803569422468),(388,179226167279687),(389,179227241021511),(390,1638599),(391,15436677319),(392,1884359),(394,2576175538829464428093153088872473),(397,136905371492377),(399,9150616453598444757044),(410,14942340130748496445506),(411,117110136479906),(414,51177813406346201849208352007910621204),(415,1139540462392418461),(417,15705260236),(420,38387564200851425974460461),(421,309517654655852327595355291684),(422,13134550210374026240036),(423,269896318663066720822047588356),(432,1612345298226176073),(434,507612242114560930430376452229),(436,1540121),(439,309516445692999615979092025385),(441,869298093987963033),(442,309521886043808459777875714084),(443,10920940895137580818473),(444,10920981455572109205545),(451,12396644407632368042000),(452,9445872512800162226364),(456,76776124651994072762384510),(460,257511175429739808273889230856),(464,1337638916706893884),(465,125906229338245),(483,139100904849436),(485,105559626522688),(486,15237560095721850101786),(489,14832853180),(494,15237582615369187237914),(504,2150173130585465956269840052797468),(520,1139536613564973213),(523,1135030266232471708),(525,9298154428528259072029),(526,1085497267937943748),(532,36176413988784381286060299288151971474630596829190),(533,12913288357932669026334),(537,123160269373598),(538,139652943790238),(542,943348697831747054072993980513),(543,2576168112700828914875934930903133),(559,15237582624166152822878),(575,38388006967746843095081005),(576,4899274777),(578,1135017065783984193),(580,9298028311789867204636),(586,126457259827301),(611,117110135390236),(613,990887036516016276),(619,13134590746069945851940),(629,11806425149670160572433),(634,14295728309),(645,5111724357520136048892801423147036),(646,38388006967745191277404201),(652,38387305919409498479984711),(655,900825485100621888),(662,131948912123929),(663,19647332235247981189898265),(664,1736859),(665,13503584176538450182190),(674,1950140556294660132),(675,1080995317913796782),(676,9372026982013452738758),(677,1144046262788341934),(679,7261865244838868236781220698431508),(682,37726371512884956802973384372658518878577282498566),(686,131948912222233),(692,76472712510878161285152812),(695,1053959424484835392),(696,9187518985780905828416),(703,15704875053),(705,17047126135),(709,1860053724232958002),(711,130304745758765),(718,139104932921537),(723,126458065109089),(740,1144018221348667436),(744,14093884496544902397999),(746,1391681012522385468),(776,14351864145614343290884),(777,14352044320389790793794),(778,14499438098204019703812),(779,14647012050793696116740),(781,14794766178158820032578),(782,14610172612439680614406),(783,123615100264523036400721926),(784,15089787958356128956422),(785,765084727195193116863389728804),(786,3481897),(787,1932094823381630996),(788,3547417),(793,3219725),(795,3350797),(797,14462598659850004201478),(798,1724948483855409253),(799,38084041293688384998473734),(800,3481969),(802,8892362084954620371142),(803,12953493668),(805,3449113),(806,3514649),(807,14020088513050473963580),(808,3219739),(809,3416349),(811,3514653),(812,3547421),(813,1947304454500553425822304321011718),(815,1026906480504512540),(816,8634107671771312660633),(818,3449129),(819,2531625),(820,3547433),(821,3186987),(822,3219755),(825,3350827),(826,3416365),(828,3481901),(829,3547437),(830,106114751766686),(832,3416373),(833,4612235504314728464413),(836,3547445),(839,3350847),(840,126035128817725671611801620),(846,3547457),(847,3006801),(848,207996898847158477818741964804),(849,3252549),(852,3252551),(854,2292174757820739162940198795452420),(856,14610298737421724516418),(858,14499618272979467206722),(859,15053020595190753755202),(861,1080980472224153625),(863,3318097),(865,3416405),(866,3449173),(867,1391662868097171476),(868,1387141674135879699),(869,11363577188362316185625),(870,980563363679057017564230549533),(872,869292046472790173),(873,1031441426414936227),(875,1080989263283986472),(876,3514721),(877,14647012061241271173124),(879,126035128867289459990167588),(880,3449189),(884,2393604140929220610521119094079558),(887,14698422429),(889,72845197015620544632070284),(891,106114483224729),(892,14462814868371346866222),(893,11363757328498919055396),(898,1148547663124029610),(899,128656552198301),(902,85838345315541998721253396),(903,106115020202148),(904,1148547113166889158),(905,1080961229026328735),(907,239480563426912036782576154641252426835276740004200452),(908,1053937981860364442),(913,3137845),(914,140754200436967),(927,96718677764131256136867865),(945,14020088513050473627693),(962,1053962173263609884),(978,38388006967750141697073197),(993,14020088508100255383581),(1007,2072757),(1020,14020088508101262155836),(1031,14020088508101597700156),(1042,13577871053491706593328),(1053,11806425167262682415121),(1055,11806425149670294986797),(1057,139104060407981),(1059,16980582625),(1061,140754468831425),(1063,139104932954305),(1065,38387564223370526038818852),(1067,109962706296876),(1069,1053963823134769180),(1106,9298212976966775767068),(1107,12617818244),(1108,3449141),(1109,1153060608667033781),(1110,1153060608667295957),(1111,2150158270771006118228631549427716),(1112,3481957),(1113,2924853),(1114,37178453918299658996064292),(1116,3383655),(1117,2941285),(1118,3416445),(1119,3121473),(1120,2924865),(1121,99517413359749),(1123,3121461),(1124,11363649245956354228265),(1125,9372085528807870210174),(1126,11363649245956354228269),(1127,11363757354887399489581),(1128,140754468831405),(1129,105559626424384),(1130,11363464594523139973161),(1131,959370086870974621),(1132,38388006967746290788966441),(1133,314473646385412903172473061417),(1134,14295670941),(1135,1139547061073256666),(1136,1139540462392541341),(1137,125906229436578),(1138,15369412773),(1139,96718234826097956214775833),(1140,111229772159303515055644720),(1141,96720411758074186109788185),(1143,3383679),(1144,959366236633006104),(1145,139102516584601),(1146,108203546859990918779166818),(1147,15369470133),(1148,2039913),(1149,15369412756),(1150,125908377051289),(1151,139101174407316),(1152,1153060608466002101),(1153,12617949337),(1154,15369412781),(1155,38387896309805346844172336),(1156,314473646385435442063478226985),(1157,3121521),(1158,37782916774043986845630496),(1159,140754200355045),(1160,1153060607123488925),(1161,140754200436965),(1163,2150158270771006118235229424582662),(1164,1153060607123529885),(1165,1351829),(1166,12617949349),(1167,1540277),(1168,122610177507483),(1171,2629941),(1172,16711983305),(1173,1884331),(1174,2531629),(1175,114852565098906732856778781),(1176,1139547611097170093),(1177,139101174407332),(1178,3416421),(1179,3023205),(1180,309519165702261730006217859080),(1181,1044961021927170212),(1182,111527391626411831571283980),(1183,309521886043610277204814233612),(1184,1117014211944939548),(1185,1157565308677783648),(1186,13208400238163696214089),(1188,1157540016085541020),(1189,14020097521898190503981),(1190,140754603090151),(1192,140754468577477),(1194,19647258416743740181053460),(1195,846776247359135892),(1196,1135006073687121981),(1197,95668317429913),(1198,140204713124072),(1199,140754200436937),(1200,140754468700317),(1201,12617785503),(1202,1148557009912299708),(1203,139104932995303),(1204,111225861386506744800010320),(1205,1062977070777934025),(1206,12617900205),(1207,12617769117),(1208,11611119760),(1209,1711436584052031539),(1210,1715922041267847188),(1211,309514329408723493776458547220),(1212,1117018063993380901),(1213,1607818055877279780),(1214,1117023015085490349),(1215,37178306330818128495681572),(1216,14020088508101262016557),(1217,1711437685778645052),(1218,140203706245308),(1219,111225344855152483302383633),(1220,107599010140683813456879657),(1221,131403519107230),(1222,9335119983066211024940),(1224,132504104607902),(1225,140754468700353),(1226,1085496718383685828),(1227,15503401104),(1228,77380587593335932066791632),(1230,140754603090155),(1231,1040457422299799716),(1232,1153060607593291957),(1233,1896072620949184520),(1234,15369347237),(1235,309521886043776919737882509337),(1236,136905372770497),(1237,14295580828),(1238,940942028867007175288410308644),(1240,7708197100478522779962659396091940),(1242,1044961021121560709),(1243,71334187369106840803901597),(1244,9335174027361385980077),(1245,140754200338633),(1246,279794096136912682019092430868),(1247,107598567378293647781240873),(1248,10921089541962830520356),(1249,107598567396306945705582628),(1250,2924841),(1251,1157562001888608352),(1252,1085497268072390820),(1253,257511175429753319072771342344),(1254,10920940921525859885097),(1255,71334187369105191335133341),(1256,140754200355017),(1257,117110606307485),(1258,117110606307481),(1259,13208440776058035019846),(1261,309519165960714326864380264496),(1264,309517654655852345188011106340),(1265,1013427027301343380),(1266,89464680070535919931039752),(1268,1121522215592468589),(1269,99517413490836),(1270,9372081002112122069045),(1271,1117025214645706970),(1272,2941225),(1273,1153060609002799309),(1274,1148550411634647238),(1275,66497856833785376866992273),(1276,14093884498194169839678),(1277,131403183644834),(1278,111225344855152483302449200),(1279,1080989263283986477),(1280,75264155698213596261810308),(1281,77380144830936419401334960),(1282,125355868725285),(1283,309517654655852345188011122724),(1285,905311496569036933),(1286,1044956623343788230),(1287,1117025214645616684),(1288,1531332185201279061),(1289,1391669462683688996),(1290,2535603288959610947528625515470884),(1291,77380661380308376802107568),(1292,1153027619291504800),(1293,9298226489421435977940),(1294,1026915276597567525),(1295,103365838479514),(1296,1711437685778513980),(1297,1031445275242733716),(1298,140754603057387),(1299,12617883811),(1300,1080989266974998565),(1301,959354691828981893),(1302,15772123309),(1303,15772000413),(1304,1715904446934056980),(1305,37783433282875301464145940),(1306,140754602926299),(1307,140750441783456),(1308,16979828890),(1309,12617883780),(1310,62871559102898838361587865),(1312,95118628724877),(1313,1387163114612752404),(1315,13134568226422339821604),(1316,1319064),(1317,13208945181965146710114),(1320,136905372737737),(1321,111225344823623436009480237),(1322,10957874945921974403120),(1323,111225344855152482161369129),(1324,9482747973347549380672),(1325,11843318657609124651049),(1326,103366241132707),(1327,107598567364772951415431204),(1328,1873554622342529032),(1329,2398355981899552628777),(1330,1121528813467541656),(1331,1153060607593291949),(1332,1157564209166270528),(1333,742796666782169733297973993489),(1334,10920940888539705581573),(1335,89464679944432381115793433),(1336,2576128492272046993798200480104454),(1337,14093884496544566927422),(1340,1121526065091354788),(1341,1026915278812160037),(1342,34156213151735780800331821),(1344,1008892082800304153),(1345,107598382910851810972770345),(1346,1053962173263806516),(1347,126455984734236),(1348,13134568225872584024105),(1349,119688341966159519812812806),(1350,2398315445104255696916),(1351,732894658104812587947611463705),(1352,1053962173263904832),(1353,9924726655810712150020),(1354,1416267480067082687889164068472549448991621148),(1355,106114550341785),(1356,1139539913710731452),(1360,14093884496544566927454),(1361,16711999689),(1362,1153060605781188768),(1363,128657491853352),(1364,1720444884832141391),(1365,139101979648157),(1366,1139536614571606189),(1368,1157564200911765600),(1369,10920940906132227260441),(1370,13422469145),(1371,11806353092076257058845),(1372,140754468741277),(1373,1139541013222301900),(1375,864785694038827049),(1376,1080992568060772464),(1377,1139541012483776624),(1378,1153060609002283092),(1379,1053962173800874068),(1380,11806353092076257116185),(1381,1135035763589218428),(1382,1144013822228414508),(1383,89464348029139843910148101),(1384,1153060608197492949),(1386,564532698138107373520033136656),(1387,1062976521022021796),(1388,38387564200851426981093421),(1389,11806208974137992618001),(1390,594245072691046850945888796688),(1391,628911625031406149845175746576),(1392,125907034874029),(1393,12148121753),(1394,266418232895935599783593092993635204418186890608623632),(1395,11806488200064943906857),(1396,17047535735),(1397,14227873832),(1398,13134563722822712401961),(1399,83569393868824),(1401,1062975419295572101),(1402,9187527986383426224180),(1403,140204444549313),(1405,1148554809546907849),(1407,309521886228275893918706802729),(1408,9187564039926101622936),(1409,106115020071060),(1410,107599010100150317097525289),(1411,1715904446934171684),(1412,1062975420436422789),(1414,14093884496544365551703),(1415,309521886228262385869476298788),(1417,14056927951404959334448),(1418,314474553079809162984064254000),(1419,1269912),(1421,16712081601),(1424,212522434585259103273066868442397856799337966311882756),(1426,1826968),(1427,88520887705732),(1428,39881505392294757418818095964523700265),(1429,8855504633850288898220),(1430,136905372737735),(1431,15704883371),(1432,11363649242107861958661),(1433,72846488485888830138253452),(1434,1445724208050831420),(1435,3023169),(1437,11363487112520337170452),(1439,119859720831134),(1440,1445712658212134920),(1441,89464679944441726964629529),(1442,17114833145),(1443,1139547610023633084),(1444,140204713124078),(1445,130870389266233430349479961),(1446,93393688858179925933588505),(1447,89464679944430731848351769),(1448,1153060607526346940),(1449,111225344864159682825420845),(1450,35667370430758766072111111),(1451,29319587364910404303454237),(1452,111225344864155832655675433),(1453,886400735498763035597200875593),(1454,628948804444721803117698023622),(1455,14093884494345342271579),(1456,103366241001625),(1457,109964048474176),(1458,11806488226453558517792),(1459,139100368904340),(1460,14315015690164528848900),(1461,108203214782563847118708809),(1462,17047683191),(1463,11806479192865823391789),(1464,117110136406169),(1465,1607853793696514108),(1466,140754468774061),(1468,4103794509202188410445797853731389116116238361),(1469,125906229502100),(1471,111225861386506744732852297),(1474,983017480915942727563469815814),(1475,2150185509078721673959301611405318),(1476,1711436585461702716),(1477,13577312601638340780073),(1478,21103644591356310488466182758950109190),(1480,116561655021593),(1481,11363649245956354187284),(1482,10920981453922841788457),(1483,139650862604352),(1484,15906726042),(1485,63144577091456966753701091441725644806),(1486,1711436585126092892),(1487,881506399244266231986502672420),(1489,132506923622573),(1491,119988322805688494725439494),(1492,8052879221495280078494403244793862),(1493,103366240075816),(1494,2535581007550171765673003126726697),(1495,17114800321),(1496,87971199090697),(1497,136905372770529),(1498,11806353092076122742801),(1499,16711999717),(1500,8032775075259351722838073734086716),(1501,1711436583984922653),(1502,1711436584387829820),(1503,17114800353),(1504,140204444623080),(1506,990909029164490905),(1507,4685981958111746170921),(1508,285881048315881406861532400509152149636045493932359708),(1509,1139536612960870563),(1510,140750441807905),(1511,11806353092076122800153),(1512,1711436585058664493),(1514,106114550341789),(1515,107598382910851808959569961),(1516,76473450461726245536760008),(1517,982954919004746136508650536964),(1519,881506399096678750456002289700),(1520,983017480915942727563469889542),(1521,419244659132234346855631746457575073382406),(1522,16643792981),(1523,139651399532641),(1524,1711436585125773363),(1525,14020912673430744506413),(1526,8032775075258761300915379784613917),(1528,1711436585059000380),(1529,11363649242107258019859),(1530,1148550409084174512),(1531,125906699329699),(1532,11806425149670295044137),(1535,13221798050),(1536,14020097521897922068509),(1537,1135012663307706397),(1538,6510256168),(1539,140204444623077),(1540,1026937276964839561),(1542,83569393967128),(1543,1144037464883069046),(1544,123151745458201),(1545,15033081881),(1546,15034122265),(1547,108203214796077944535818338),(1548,13208400243661858463845),(1549,77380587462704050920988756),(1552,815246651317002393),(1553,4686036006804967432284),(1554,9482747966749674209344),(1555,1157562000948854848),(1556,309521886043808464729033637924),(1557,13134590746619634556964),(1558,13134644792563942072356),(1559,140754603090095),(1560,9482747966750479515712),(1561,1157562000948772928),(1562,1157562008532287552),(1563,1157562001888510016),(1564,1157562001754292288),(1565,106114684666013),(1566,38388006967746293205008420),(1567,7822284272946888998961),(1568,9482747944760381505580),(1570,9482747982143776850032),(1571,14020097521898190544941),(1572,42540427879315695966282740451667935257),(1574,12147990681),(1575,13577880060690826919984),(1576,314474553079809160784839671856),(1578,14020097521898995851309),(1579,37783433377474536360345636),(1580,12147916837),(1581,1392792),(1582,869298637703053340),(1584,14093884498194169970782),(1585,8117414164280642871444),(1586,8032775075259351700320075597234236),(1587,106114684551229),(1588,13134590743870720876589),(1589,98962556657716),(1590,499737),(1591,16980123800),(1592,2398315446753187569689),(1593,9298185895994377142317),(1594,1153060608600219836),(1595,13422567464),(1596,117108861280405),(1597,16643792969),(1598,14631313578),(1599,8117553784115227164812),(1601,1327109),(1602,1144042962843959422),(1603,309519165960700801220883161129),(1604,140754468700341),(1605,13171538285659498971196),(1607,1153060608599883949),(1608,9335174018563144925248),(1610,129205234147482),(1611,1950115816477630500),(1612,1044961022262485156),(1613,107598567396306946577735716),(1614,139652943814814),(1615,10920981455572914479140),(1616,10920981455023158665252),(1617,1884348),(1619,136355147104460),(1620,1121524415822626856),(1621,11611119748),(1622,11611119770),(1624,9298212967625222496380),(1625,1351812),(1626,119988322805682997972582406),(1627,16711950529),(1628,16712081609),(1629,1892484),(1633,109961364119576),(1634,14020088501504527933500),(1635,123158724780057),(1636,1139547060871864533),(1637,140754468642973),(1638,1153060609002922172),(1639,15906726076),(1640,14698381469),(1641,1085496718383685796),(1643,309521885785355860172880551948),(1644,1032535083889495143993695445028),(1645,34155881083312061513310249),(1649,13134644787066249257001),(1650,15385147558008749203476),(1651,9482747975546706985060),(1652,1157561452132696160),(1653,1157562001888378944),(1654,1711436585864364092),(1655,140754468577468),(1656,1148557009912176828),(1658,11611119768),(1659,107599010140684363212816420),(1660,1080989268317118505),(1661,131956832239721),(1665,900825485100638272),(1667,1080987062314213425),(1668,983017480915942727563134156804),(1669,11611168925),(1670,1080962870977921073),(1671,1121510669915029640),(1673,1135043461647204461),(1674,71334482607099957166186636),(1677,1116976276176281621),(1678,14295605405),(1679,1117002665797935145),(1680,881479806750249127858311807012),(1682,9187518994583979065480),(1683,93394131737694472273100836),(1684,107599010140682712871411717),(1685,8486529193584326156325),(1687,38388006913682204338290733),(1688,309517654397525855717827125280),(1690,123158725656640),(1691,117110136389781),(1693,90673421260580225223573545),(1694,128657693180092),(1695,1135012669683114037),(1696,14020097521898660306997),(1698,1153027620096680089),(1699,117110941851805),(1700,990909029768396933),(1701,96717644530287597777657881),(1702,103366241132676),(1705,11363464594522804396052),(1706,16643792921),(1707,16712081637),(1711,11843318657608319369257),(1713,1135012670756855861),(1714,139100368904345),(1715,103366241001621),(1716,106115490029725),(1718,519972560624373217060128007931353023217730),(1719,9372080991117005791285),(1720,76776124665503221772820606),(1721,9298194946623871098933),(1723,1062975420973621412),(1724,12987503176741796053024),(1726,17114800369),(1727,1157562006384918624),(1728,89070979195029),(1729,99516675203221),(1733,990887036314656916),(1734,9150616501985748557988),(1736,117111142907997),(1737,136353669718103),(1738,96718234970215894344900633),(1739,12147916861),(1740,9482747966750614061140),(1742,1144024264971395097),(1743,136352864411735),(1744,1135017065582436377),(1746,117111747002525),(1747,111225344864155832655814697),(1748,9372085521654668328988),(1750,139104127590613),(1751,1139547061073256661),(1753,136355147063500),(1755,1117021364140081309),(1756,1148557009375502556),(1757,990909029499961477),(1758,16643973223),(1759,1135006066506440744),(1761,9335169515513272696860),(1763,136353669718041),(1764,8117414164280642871449),(1765,16643694617),(1766,16644735001),(1767,16644833305),(1774,16643596313),(1775,12148121748),(1777,6936691930377474965644),(1778,16644636697),(1779,128656551944347),(1781,1153060608197435597),(1782,1053968221517553861),(1784,9335173996567811899444),(1785,9298113881829370470453),(1786,140204712665276),(1787,9335169524311380295853),(1788,11806208970289970487328),(1790,16979959965),(1791,11400596799839290130473),(1792,11806208975238309716009),(1795,10920981438529343397924),(1798,309521886228302930912586727472),(1800,103366241132697),(1801,905319193217540233),(1802,11678195856),(1803,720660062952104069),(1805,116561655111764),(1806,13422567509),(1807,14228717665),(1808,76776124651994073097543806),(1809,729671110833111185),(1812,1053963823135424669),(1813,990887036516016281),(1819,11806479210458210877469),(1820,1121526064957006025),(1821,103915996545068),(1822,99516809420933),(1823,99516809494681),(1824,109961632555036),(1826,881490083615948128473408380981),(1827,309521886228262389717431394345),(1829,1085497267938042057),(1830,16644735073),(1831,11363487112520941248532),(1832,11363487112521276825641),(1833,139104396091610),(1834,38387564200851425169113133),(1835,103915995856924),(1838,38388006913679454955257901),(1839,8264843975289668870229),(1840,1040457422299799733),(1841,125906699329689),(1842,13134824933800324931652),(1843,76773467956003656060903485),(1846,1139531665762648237),(1847,11363748325148156264468),(1848,14647093138680357363716),(1854,10920981453922841763881),(1855,76473302901278406086074432),(1857,12617949347),(1858,15705014444),(1859,1603406818917769252),(1860,1540139),(1861,954846693886558237),(1864,1482909),(1866,1134990677303369813),(1867,1116992224263053340),(1869,1062977070777671843),(1878,13134568225872583958569),(1881,103915996545064),(1885,314474553079800153585719148592),(1886,314474553079782138634568073261),(1887,1540228),(1888,38388006967746293205008432),(1890,16712081633),(1892,14020088513048997437500),(1893,13208400242012188368963),(1894,136346489118793),(1897,99512513560604),(1899,126459205959752),(1902,9187491969136514170932),(1903,111225344864159682825560109),(1904,743181909715222661),(1905,69823878811446931627384980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c843978bc91a81 0x118c0308787004a 0x20e43a0827d0b3e 0x15407180291022) (w 0x38c01484370f4e 0x16340254025812a 0xa025c0010052 0x960c48009004a)) (q (w 0x1e6202ac0e3181d 0x2a1a04ac7af08fe 0x1a5c4738ed311b2 0x32e11881c10cca) (w 0x4e41128b410595 0x118c06582730f9e 0x23643df40cb920a 0x32c01d8ed71062))) (q (q (w 0x1ec2065c9050006 0x241424880cb012a 0x2565d98599176e 0x2543ed83bd0fc5) (w 0x23dc28540958006 0x2404a82770506 0xf245504095804a 0x2e34390872f1442)) (q (w 0x1dfc27384d905ee 0x2b6c5aa8907162a 0x38c2cf823111ce 0x1e82065c52704fa) (w 0x32e06581898902 0xf241f880a30a9d 0x35045108b8909ce 0x22f47658aa91542)))) (q (q (q (w 0x1a5445c88ef0d02 0x167c29380cb0d26 0x32e13e80e3073e 0x1a54545868117c1) (w 0x1e3c05188e70282 0x1ebc42488190e92 0x1f1a065c27d0196 0x149c3d287bf077a)) (q (w 0x126424d87a08283 0x1ebc252882e84e7 0x2a543e643c984e6 0x5043d7882f1092) (w 0xadc06580f31a3a 0xf2421b80030572 0x4e434e82c68197 0x236c53987770e5e))) (q (q (w 0x1e3a0a0c27d0b3e 0x212440c874900c2 0x622030c1410f5e 0x50613e859f11b6) (w 0x100c0a0814d0f99 0x118c065808500c2 0x14b441840618006 0x2edc5d9800300c2)) (q (w 0x2604a80250012 0x37b2012c27d0485 0xbcc00140618736 0x141423940098012) (w 0x32e68e8d3e812b 0x50641a83bd10ed 0xa004c0090909 0x240a6c8331bba))))) (q (q (q (q (w 0x90e0c383988013 0x37a1ccc6810049 0x1a2416583c99752 0x64439081d50d3a) (w 0xadc15c827d188e 0xe60c8803888ab 0x65613e81950a5d 0x11fe14d8a2f1b6d)) (q (w 0x75434e8135058d 0x64469787210436 0x36920eac27d188e 0xa10dc47f1a16) (w 0x235a23fc875076e 0x1ada240c29711ca 0xc7a242c4f309be 0xf7c242431f84fa))) (q (q (w 0x332c2fb886c890b 0x31c412187890286 0x29ec251803b044a 0x217443787a90fc6) (w 0x2c5c51c44c983b6 0xa41de84c88a0b 0x13263ef85c70b06 0x28742828c710f01)) (q (w 0x13243d087db044a 0x13260ed87df01aa 0x160c01483bd10b9 0xa745a3450b8b8e) (w 0xf141de87c710da 0x8c4638450b8a16 0xa7449887811062 0x20b43df818b0a0a)))) (q (q (q (w 0x132428587a10fb6 0x132663680d50fbe 0x1416116819118e1 0x4e4285c0a31519) (w 0x2ae45ba87870f8a 0x1e9c3f08c0f0bee 0x14b601485c7057e 0xbcc2fb8dad1159)) (q (w 0x1f7c2e385830a5a 0x2600180090992 0x14ba179c68904bd 0xfe454244c984f6) (w 0x33bc2df85c109f2 0x38c2c68df08a5b 0x53229cc0010052 0xc5443240098012))) (q (q (w 0x12c43487a710c2 0x2413b800314a2 0x29440258786829b 0x8ac0048003052e) (w 0x22025c5c7029a 0x1de2025c04b1252 0x1ee20a6c297052a 0x8ae0a6877b0536)) (q (w 0x12c14c85390fc1 0x236455188868097 0x14e6004894b0f5a 0x149c16f8d251129) (w 0x3b7c236803306f6 0x12840c382430ac2 0x14e444687b509ca 0x190434a88bd126a)))))) (q (q (q (q (q (w 0x2411682cb0d32 0x1ec459488908a73 0x14e444d859f1546 0x1e6229cc00914a2) (w 0x38ec3e587cf062a 0x2452881390a72 0xc5614a82770006 0x8b47608aa30f1d)) (q (w 0x5343c687950f22 0x245288297062a 0x12dc49d414d84ee 0x24494814c862b) (w 0x347457287b8829b 0x2b9c162877b0572 0x343447384a115b6 0x15343ee80030f36))) (q (q (w 0x19a433d869d09c2 0x193c38d86e10e42 0x3b743f7859f0fce 0x5cc49d45398012) (w 0x12dc4f180c3000e 0x5e4650454f85e2 0x126c2ac84d508f6 0x190434b86650a4e)) (q (w 0x7dc239457d8d32 0x1fa20fbc2f1133e 0xad447381f70afa 0x9dc00182bf0ef6) (w 0x34343cd800905e2 0x14e425b854f0a9a 0x2413b804b029a 0xe4c59686448a9f)))) (q (q (q (w 0x53429c854f0fd6 0x211c025800904ee 0x1a7417b8bf88097 0x1a541cc86b0829b) (w 0xe665c488e71776 0x1f141cc829b0f0d 0x1c846a08c5509ce 0x1d0413b8003029a)) (q (w 0xa43d388111072 0x74a29cc04b01c6 0x294443241d389da 0xa400488690a72) (w 0x1e3229cc04b01c6 0x139c3e583990536 0x5343908d4118aa 0x8cc2868747108a))) (q (q (w 0x8d45f1414d84ee 0x6541658b650572 0x1c84344869d0272 0x212119c59f0c9e) (w 0x1ddc14d879908aa 0x1cd43cf87ad0466 0xc13b814d0f46 0x6141278614829b)) (q (w 0x1a243348bf304ae 0xd1c5bc41858316 0x1b9c3848bd70ac2 0x18ec31086c1030a) (w 0x2fe456d8ae70572 0xa6c3e984e514b6 0x12841188c710f2a 0x1d3c44687b50316))))) (q (q (q (q (w 0xc4c0a68855103e 0x24001804b04ee 0x35045f881d2829b 0x1154390813d030b) (w 0x206c3a5884d05ee 0x14bc0ea813c83a7 0x206c3a5884d03a6 0x226c3d888891452)) (q (w 0x12c1298277029a 0xc06a853914ca 0x15144f1413d8012 0x31540c182b50e42) (w 0x94c13b82bf03b6 0x74e4f48d40829b 0x8ce3bf8d1d0f79 0xbdc39b8d1d0e65))) (q (q (w 0x5345fc88e70466 0x53634e800304ee 0x37c5d481791275 0x12dc13b822d0596) (w 0x1d432880ea8467 0x1c5c545863b002a 0x97c12c823504a2 0x1ddc09c80a30596)) (q (w 0xadc11987990536 0x1964344869d0572 0x2aa40a6879f0e6a 0x38c2cf871511de) (w 0xbc413b81d30e42 0x12c29c8003027a 0x7dc3d740158012 0x167c0428a730f32)))) (q (q (q (w 0x23bc554814d002a 0x167c0e987150e42 0xbc425b804b01c6 0x5629c8009027a) (w 0x9d400381751275 0x12dc4f180c30212 0x209423d407585e2 0x5e4293849b0c82)) (q (w 0x239c63888950d32 0xafc15a879503ee 0xbc412982770006 0x1ed403a82310012) (w 0x12dc29c804b002a 0x10a200ac009027a 0x1a2417b8873004a 0x21343d881d30e42))) (q (q (w 0x5444d881b0e96 0x2406a8a65027a 0xc02580e304ee 0xd243c740158a72) (w 0x8c463883c70f1a 0xa7c6248a0500eb 0xc0258277053a 0x2400a85f713a2)) (q (w 0x2400a85f71376 0x1b9c05182f281d7 0x135414f8a890f22 0x21944448891115a) (w 0x3545328a290f62 0xa4001825304ee 0x17dc4e8804b01c6 0x26ec0758009002a))))))) (q (q (q (q (q (q (w 0x5600480150bee 0x182a014c59f0c9d 0x242e382bf1972 0x37e2025c597002a) (w 0x28c51840eb924e 0x305400141099802 0x8b43d8413d802a 0x74e14c804a829b)) (q (w 0x21f46388e55078d 0x12e4258887f1a0e 0x62c02580090006 0x1e2a0fbc0150f56) (w 0x17d46838c71053e 0x1f940c581f70b26 0x5400187ab10f6 0xeec3f140158096))) (q (q (w 0x7de0e980150006 0x8ce3e3850b0f11 0x1d43e7850b0f21 0x50c14e829f140a) (w 0xa743cc40758006 0x1eb43d787b10692 0x12c25c84b100ea 0x7dc00481d3002a)) (q (w 0xa7c1dd823280eb 0x8ce0018143053a 0xa7c3cc85050eed 0x8cc3d687b1053a) (w 0x7dc03a85930bea 0x12c00181d3002a 0x164c2db8e38802b 0x2409e8015096e)))) (q (q (q (w 0xda400140158096 0x32c6b14015802a 0x1d64b780d28097 0x244022801f1275) (w 0x11617883270646 0x112065c18b04bd 0x5423f413d896e 0x4620e9c01510ce)) (q (w 0x1e4c0628403052e 0xb2c02481310272 0x1ecc140822519ae 0x1a740e9859f0006) (w 0x227c140894b0e42 0x289c19b41f7802a 0x1f4415ac2950467 0x7de0e9801503ee))) (q (q (w 0xae62e38b6d0b9d 0x7de00a81f71115 0x6120eac45503a9 0xc4bc82f70e42) (w 0x222c428874d103a 0x61600a87ed04fa 0x1e4c0c280150f65 0x7543e881d30436)) (q (w 0x222c44f81f70fda 0xc40e874d10a2 0x86c3c94185802a 0x74c4bc852f0437) (w 0x1fb40ea87d104fa 0x2144445889f03ee 0x54001881d0e9a 0x65410d42f3830a))))) (q (q (q (q (w 0x1f440e9818505e6 0x227c0fb87ed03aa 0x20743a688511116 0x10720c2c0150006) (w 0x31544c1889909aa 0xbc400a889f063e 0x6560e98009030a 0x267c49d88e91125)) (q (w 0xc420eac4e911ca 0x22641c986451cc2 0xb2c34c864103aa 0x1e4c09c87b3044a) (w 0xc15a84810fa2 0x61418f800903a6 0x1eca0eac015113e 0xc0ca872105ee))) (q (q (w 0x227c428874d103a 0x107444c41f7802a 0x288426a83530732 0xc17b87211a82) (w 0xc7c428874d103a 0x34743c982f1113e 0x240c281f70fa2 0x543d9801503a6)) (q (w 0x5e410283c883ef 0x11dc15c82c7058a 0x12d4477869d0d12 0x65444c87150e42) (w 0x21443a6881d010a 0xbc444f831f0b3e 0xc00481d3030a 0x3632042c1f7002a)))) (q (q (q (w 0xbc404287d1134a 0x2400a81d3030a 0x2140ea87ec810b 0x540018dcf002a) (w 0x71433a81e0810b 0x239c0c2c26d0d2a 0x9fc11684e5030e 0xad414c87d10f66)) (q (w 0x74c04280150006 0x75614c85c4832b 0x65600a81951115 0x210c28085151b65) (w 0x6543f685050fa2 0x74c20080031116 0x74c07a8015010a 0xa07ac015010a))) (q (q (w 0x3d400a88811aaa 0x65614f808481eb 0x1d20fbc58908d5 0x1e4c0ca800301aa) (w 0x11e203ac01501ea 0xeb41cd88df1236 0x1d46e782f10802 0xc004808503a6)) (q (w 0x2bc59d4003802a 0x1b6c0bf86fa8013 0x63c12f40158c2e 0x3d600a80b100eb) (w 0x1fe20bfc5a31d91 0x13cc2da419587d6 0x8160bb800683a7 0x176210dc4d1165d)))))) (q (q (q (q (q (w 0xfac0e942b993f6 0x204c3a1891683a7 0xbde1eb892085e7 0x1f42193c53104dd) (w 0x325c373433792fa 0xbce41e82f28693 0xe7c06a8b011721 0x17bc2ec853b0622)) (q (w 0xe66672869486a7 0x13441e4c53104e9 0x4b41eb843287d7 0x10a66688c84883b) (w 0x101c44144558536 0x12844e6447f8f2a 0x178459285da8a0b 0x14be381855a8a1b))) (q (q (w 0x134626882130a8d 0xd0a29ccaab0685 0x28d467785bf099a 0x11ca2a2c5d90b82) (w 0x16fa2a7c9510a1e 0x2a343db455b853e 0x1606373846c8afb 0x26fa2c1c4b91781)) (q (w 0x12b45e045b78936 0xedc1a98dca8b97 0x151c1098c5a86a7 0xe7c06a85d907d6) (w 0x84e6e583530bd6 0x17ac10989d11569 0xf1c2e042139b96 0xfae14f854486a7)))) (q (q (q (w 0x1da109c2131825 0xedc43c4545985e 0x1f52109c2130006 0x161464d4547853a) (w 0x174e5ce84668b9f 0x2b0c4c684f90f9d 0x183603884788c13 0x15620c9c19317b5)) (q (w 0x18561168edf18e6 0x186612c809b0029 0x16d42c383e70d62 0x9640538bd10b5e) (w 0x161c2d18681117a 0x8b46ca89a70d2a 0x1862317c28109d2 0x168c5dc46198db6))) (q (q (w 0x81c06f46398d62 0x19ec1658b6f03c2 0x2fac5d487210d3a 0x37e0c884ef0502) (w 0x37a31dc40d1c51 0x12043cd40df9a4e 0x1ec45df87ab0c5e 0x1cd43cf87a3180e)) (q (w 0x1e9a317c2130f4e 0x622321c21311ba 0x37a0c4c5eb12be 0x12440c487b1045a) (w 0x1e7c3d185eb0b26 0x1eb427782810e6a 0x37e321879b0c5e 0x37c3d583bb0f51))))) (q (q (q (q (w 0x18bc321879b140a 0x37e3cc87b30f6a 0x1ecc06f85e107d5 0x365445f85b481bf) (w 0xd8c28e418989d2 0xe26666838887d7 0x62204acded0129 0x84c3d3418987d2)) (q (w 0x62613f81888a3b 0x257c317c3bd0f41 0x19462cb87b28c87 0x1ed43d581890f61) (w 0x17ac2f487770f32 0x37c3d986510bc2 0x3dc1f7805281bf 0x1844090863101f6))) (q (q (w 0x93c128800f0c7e 0x96406e8223046a 0x18a432c82cb04be 0x28c13e869d0d12) (w 0x3dc0058052801f 0x88c11a863f0242 0x62628a8df681ef 0x31fa11ac4e110c1)) (q (w 0xeec3d5462987f6 0x1a7400782c68ca3 0x2bec317400f8272 0x18be3d487b30ca2) (w 0x19460ed82951755 0x372321c5e90c85 0x1a5c16382cb01ee 0x22a431b864d0cae)))) (q (q (q (w 0xfbc12c86b70d0e 0x2e242da8bbb0b0e 0x28c00787210c9e 0x1b5c67a87770272) (w 0x36fc3cd86430f62 0x1ea431787ad0ca2 0x37c0ed85c701aa 0x1cd43cf87a30f66)) (q (w 0xacc60d400f8f6a 0x14041fc8aa681ef 0x178467885bf0b82 0x1ecc00787a7053a) (w 0x9d2007c21301be 0x63c5d440df8572 0x62c0e1418f8c32 0x8c153810e8573))) (q (q (w 0x10ca0d3c1a7004e 0x32163c5df0bd6 0x5321fcc163152e 0x2a640a2414d844a) (w 0x190e15884110c5f 0x161434a893508d5 0x61c27781c71a96 0x19464e2846c8c9b)) (q (w 0x1e72088cb170221 0x1a4e40087bb030e 0x1eea357c4ef1359 0x1ace00187d10bf2) (w 0x2ee2360c4a31609 0xeec3fe46e397a2 0x3407187d68ddb 0x141611485048de3)))))))) (q (q (q (q (q (q (q (w 0x1bd619c83410a35 0x1b8437ec5891935 0x349c737470b84ba 0x1784006471798ae) (w 0x1cb601380c88e53 0xc43582130ee9 0x257448084bc8e6f 0x244a39cc3130bc2)) (q (w 0x2ba23b0c8051872 0x1dfe186800d16ba 0x1dfc2f0890f0e71 0x1d842a6839f0fea) (w 0x1ce649488470b52 0x1d863dd8abf151d 0x1dc23bfc50f0289 0x7dc12b4783801e))) (q (q (w 0x1c8438d86890dc2 0xb2a0fbc4ef1296 0x2f523cfc13f04fe 0x7fa3d1c29b143e) (w 0x29023d2c1d10da2 0x162469047bd9a16 0x1f0612f82570132 0x17623eecd0b0ead)) (q (w 0x328a3efc26d09a2 0x1a8c35e47f988fa 0x13a414585b48d7b 0x20e6626877c904b) (w 0x20e2422c7bb0516 0x211241cc5b507d2 0x20e641c884595c6 0x20e44058bbf0ffd)))) (q (q (q (w 0x288241cc8451306 0x202442283ed12ea 0xb8c5df880b108e 0x2dc3be80991002) (w 0x220e57187ba90c7 0x1ffa456cb970019 0x218e43188b7877e 0x2c3a45bc8b70fe9)) (q (w 0x167c2cb8c3518b2 0x22dc5df880b108a 0x218e40087f510c6 0x22dc43188471011) (w 0x1634423800c90c7 0x2a8c4018b451016 0x36c40248b790c6 0x200c5df8a511016))) (q (q (w 0x32462c8451546 0x220a46bc80b0b1a 0x20e438d86e1160a 0x235c2c1880509c2) (w 0x116c45b8809118a 0x2a8c3ce8803092e 0x24a4431c80110c6 0x1ff228fc7ff0a3e)) (q (w 0x288438a88b916d6 0x1664248858d108a 0x200c5d988050a4e 0x24a43fa8bbf1016) (w 0x220e431851f176e 0x383245bc19f1841 0x22dc3dd8abf09d2 0x149c44183ed0efa))))) (q (q (q (q (w 0x20142cf84910f3a 0x2ecc40585991006 0x211428f8bbf176e 0x1ce4404451f90c6) (w 0x22b228fc8630a3e 0x2bfa39ccb45108e 0x15c440148478702 0x9a43fe8179185a)) (q (w 0x138441c871b0dc2 0x165c47e8c371002 0x2fc3ff88ad0b8e 0x1ce4404851f0ff6) (w 0x200c6ef8ee28ae3 0x23f40bc8801187a 0x2fc7628269100a 0x2024422851f0ff6))) (q (q (w 0x15c45df880b0e72 0x15c614b877c8a3f 0x1d6a378c51f0de1 0x309c37887398dda) (w 0x1bc661a88050bd2 0x9d241cc0ef021d 0x39fa0f4c26f03d2 0x27c40df48458a02)) (q (w 0x152431c49d06c2 0x165a02ac5f70bc2 0x2afc1bb46f18de2 0x13fc54848838f76) (w 0x12dc69a48ad8a26 0x13f42b748b78b32 0x10042fb85bd0a1e 0xe0467548b7916e)))) (q (q (q (w 0x23162ac85610a4e 0xb1a46bc529090d 0x236629085df07ae 0x344495848304ea) (w 0x22d42c48c2891b7 0xa7c3be434b8696 0x23a613b825f0146 0x13c40f2835108d9)) (q (w 0x23b6512834289e3 0xbac0e486730d49 0x1a9642287ba8ce7 0x321a422c2f704e9) (w 0xbb41a1490189c2 0xd8445d81ee85db 0x241e2fc859683df 0x165a489cc270b2d))) (q (q (w 0x13bc64549159872 0x213e26a884e9243 0x2092490c92119c5 0x24b40f2492387d2) (w 0x24960c1822904ba 0x2f440e9817f0d61 0x249e378880683a7 0x1b22496ce2b1ac5)) (q (w 0x22f44d846c98136 0x19a42824931926a 0x12842c48a830dce 0x1294441494789ca) (w 0x251c40089290fea 0x1a240c181db0df6 0xa1c2d787210cd2 0x1bc4274880b0b3e)))))) (q (q (q (q (q (w 0x64c5d448839012 0x251e09080fc8327 0x22f449a81870d5d 0x16c424285ae8d5f) (w 0x2a642088342890b 0x10461cd840f053e 0x17e42fb89650019 0xa6c3d18114929f)) (q (w 0x83e02d820e92a7 0xb2a4b7cd0b000e 0x1f324bec13f04f6 0x13842748887120a) (w 0x24161f4813f121a 0x26362de84d508d9 0x23743c782311209 0x24146be8890920b))) (q (q (w 0x225413b8003112e 0xa3440149058f5e 0xc4014905920a 0x2d1444b498f912e) (w 0x241415288030006 0x2efc4c749058b4e 0x247c482887d196e 0xe6c1d5860c920b)) (q (w 0x241648288929337 0xd0a11ec23d05a1 0x13a452b49af89fa 0x168c1ef85ac9363) (w 0x10ce21b84329367 0x224c0018d7d112d 0x225c4d48802912f 0x29c03a49a99126)))) (q (q (q (w 0x221a03ac6e30c32 0x40c0ff46199352 0x1b8e5ea87a30396 0x97a1b9c29106e5) (w 0xb4440149a9974e 0xa2408449bf912e 0x264409382d28213 0x26fe4df88971006)) (q (w 0x23524e2c95f1125 0x12544e6c9e10c46 0x1fa43d7818b138a 0x186427783e9120a) (w 0xa4c14788950f9a 0x200c3c789bf04ee 0xa446a24495912e 0xa445ea82d28c33))) (q (q (w 0x26fe44b8803092a 0x26fa4e2c2871cb9 0x200c24a8291047a 0x8f45ea4495912e) (w 0x224a11ec29105a6 0x225c40184950c06 0x225e1dd8870892b 0x253c2e049bf8eda)) (q (w 0x24ac4d549d9853a 0x17e42e049dd8172 0x26fa4f1c29313bf 0x8c45e749bf93ba) (w 0x1ca62fc872893bb 0x2eb24dfc9bf0b4d 0x27a614389e789d2 0x25f2080c1010f45))))) (q (q (q (q (w 0x140447049f18462 0xd2a504c2b30a72 0x1fa43d78cfb1a56 0x21c250ec463120a) (w 0x4ac33e48718772 0x1f340ab82cf0226 0x9dc14482870f1e 0x44e48287e9143a)) (q (w 0x125408989071129 0x2872089c893137e 0x345a288951ae6 0x24143f480e30226) (w 0x44e4498495086e 0x221c095ca230b4d 0x21c441789bf0226 0x20bc4df812a8227))) (q (q (w 0x1ca42de412b90e2 0x4ac44384e1112a 0x1fa4071811309aa 0x12544488437120a) (w 0x44e44b876d1126 0x2872095c28f1945 0x2f522d3c89109c2 0xaa4647487192da)) (q (w 0x10dc3948596937f 0x224c48287e901c6 0x1da394c8970eda 0x1bdc3e64a1d812e) (w 0xa243c78157050e 0x1fa43948d73112a 0x1db644b876d120a 0x23340c884e5148d)))) (q (q (q (w 0x22f45f08bec912f 0x139c4f886950d02 0xa6c3c74a1f89b2 0x8c44ed8ca3143e) (w 0x27a43e6812b1006 0x166425b882f0702 0x22542d3888711f2 0x1db43d788930e52)) (q (w 0x1fa442488190e92 0xf6c24a8891120a 0x26bc2de41138226 0x18142f5898e892b) (w 0x224c2cb811310fa 0x169e5f086b08227 0x1ef433e80ed12a5 0x1d2605e8d488e53))) (q (q (w 0x169a3b6c8bf1049 0x2eec5c487c30d02 0x1e3e27789cc8b4f 0x26420fbc19103ed) (w 0xa1c03a47af825e 0x1f360538b3080eb 0x13023f4c90f0225 0x12b408944c188fa)) (q (w 0x129e2538112895b 0x12ea187c47d061d 0x11f418844bb88fa 0x152e23e854a8623) (w 0x44a29dc53b0225 0x11f40da448f891e 0x12be2578112836b 0x44a255c4ab0225))))))) (q (q (q (q (q (q (w 0x11f425f44b18962 0x12a62548112897f 0x44a25ec47d0979 0x150408945358a6a) (w 0x150e2a181128a83 0x44a245c48b0225 0x6c4089453d8a7a 0x123624681128363)) (q (w 0x44a0d9c1b30225 0x285c0894803933e 0x20be4b381129033 0x44a388c7110225) (w 0x29e408947058e0a 0x21f656b81129093 0x44a443c9970225 0x2edc089489193ea))) (q (q (w 0x22564a681129127 0x44a45fc9d10225 0x152408949059392 0x243e50081128a93) (w 0x33ea4a6cba30225 0x11f4495495388fa 0x259e65481129257 0x44a4c7ccbb0225)) (q (w 0x2d74089499797b2 0x26be7308112933f 0x44a0bdc17b0225 0x172c08947258e4a) (w 0x236e23e88da8b97 0x44a3efc47d0fbd 0x11f426841139546 0x4ae23e812a89a3)))) (q (q (q (w 0x1da23ec2f91a29 0xd9410181cb00ae 0x16c07681050cfa 0x41614d835906c6) (w 0x354a11ac23510c9 0x12a423b49c9850a 0xd8c1e98ac0939b 0x1d261b1874893a3)) (q (w 0x2cbc52481ed059d 0x2f61d680bd099e 0x27a617e835f0a2d 0x133c4f489d10179) (w 0x145459740bd900a 0xe6c56049d1899e 0x9b426780bd13a2 0x9360ed824c817b))) (q (q (w 0x19f205ec0bd1d7d 0x274616982d1029e 0x834093809300ed 0x1a4f4c2d105a6) (w 0xa2460049f59456 0x285e4e385969403 0x165a50fc4fd1c71 0x289650b800314b2)) (q (w 0x225a514c3b51055 0x60c64b4a3f84f2 0x144319862c9483 0x2894440462d807a) (w 0x28961428b928c67 0x27ca522c29f11c1 0x140c4824a478bfa 0xb440a789908a07))))) (q (q (q (q (w 0x29360c38a5e829f 0x2a0434b82830595 0xec46e89a30f16 0x126c188813d1056) (w 0x301c683863310fe 0x2ebc3ff80d50f56 0x8a475e49a39126 0x12cc3d5887f149f)) (q (w 0xa2c44286330922 0x351c570878b0f92 0x1ffc44986330b32 0x268e4d188850006) (w 0x29465a186af0cc5 0x296635786630379 0x1ffa52dc03b0379 0x6743e48a51051a))) (q (q (w 0x9a40bc863310fe 0x272a528c26704ee 0xab43ff8a811a0e 0x9dc52881a90542) (w 0x34dc134826702f2 0x1eac01d89a310f6 0x297e001888494a3 0x20ac256849114a1)) (q (w 0x1e2a528c5990962 0x18cc13b828b13a6 0xec319849114b2 0x21ec0c384b11056) (w 0x12b443f82291346 0x29724e9c7ab0b32 0x274c3e48a51052a 0x1b345678e7093a7)))) (q (q (q (w 0x24d445e866508ca 0x243434a869707de 0xa0c11884e111ce 0x1e2c54083130d9b) (w 0x15342cc88dd097a 0xe7c31988151082 0x1ffc3d5849708b6 0x268c43d89d3175e)) (q (w 0x12f44a18596897b 0x239e0018912897b 0x8ca489c4bd110a 0x1eac5e387c90542) (w 0x221400187ff1226 0x274c4d1887b097a 0x12f614684f48467 0x8ce1198c1110bd))) (q (q (w 0x17640ba81e713f5 0xa34132826d05a2 0x250c52f41759afe 0x5e40f744f5984e) (w 0x21fc392895f1056 0x1f220f7c4f510da 0x7bc2778913852a 0x7be471887b0c66)) (q (w 0x1c6c2cb8ced11b5 0x221436e86e11172 0x116c2498c3d185a 0x5e413b82330ed2) (w 0x21ec31981ef09c2 0xd0438c48db91c6 0x177c2ec82c7083a 0x1abc38086150a42)))))) (q (q (q (q (q (w 0x9dc31985a90ffe 0x1f24036806f10f6 0x127c0ce81750f56 0x21ec0f781131056) (w 0x1da4442888711c6 0x3920bac8db0466 0xc3ff888702c2 0x984003801f02ea)) (q (w 0x5d6119876911b6 0x38fa0f7c2971cbd 0x5d6119876902ea 0x16d2130c4f50b2d) (w 0x7be319827703de 0x1c6c3708ce31225 0x98431984e103de 0x12dc415441d90f6))) (q (q (w 0x1b141d285990632 0x13a441289db0e36 0x1ffc68382950f92 0x2dc3c583ed051a) (w 0x10740cd82690132 0x9dc11987690c66 0x5d4130849b0a9a 0x2fc0b982688633)) (q (w 0x1da418c841d90be 0xc663d581750466 0x185643f84f50e49 0x26405b8e5f0749) (w 0x1b844e1817904d2 0xb8c0f7871b0d8a 0x1da4089882b09c2 0x18cc18c86150466)))) (q (q (q (w 0x21ec0cd890e83df 0x5d4002839f03de 0x5d420e83190226 0x99a0bac2330ed2) (w 0x8cc3b481750176 0x11b431386e483df 0x44a18cc2e30946 0x13bc18c882b0ff2)) (q (w 0x26443d87c907da 0x99c5fb8a5d0f16 0x5e40f7800716c2 0x275442f87ab0c66) (w 0x994119876902ea 0x188c12e417582ea 0xa241f685b483df 0x3aec11487aa8467))) (q (q (w 0xa1c47c834a8633 0x1f240c8863309d2 0x1eac183836e883b 0x16643ff84910952) (w 0x21b431987c9175e 0x185620e887b110a 0x166444984910631 0x185431984e9050e)) (q (w 0x107443d89291056 0x28a443643198f92 0x98618c8260883b 0x220218cc30710d9) (w 0x584443426184c2 0x189e0ba88808c2b 0xe1a130c2610fca 0xd1e1a382eb0d7a))))) (q (q (q (q (w 0x8060e884ff0401 0x10720f7c9e103dd 0x22042a684f512be 0x9045fa441d90be) (w 0x43c3d28de68d7b 0x1ef413046e584c2 0x1c96130828f0406 0x286c394896d1875)) (q (w 0xa3c31985a919a2 0x21fc00087ff04c2 0x23d23dec85f083a 0xb7c43d89cd0936) (w 0x97c1d281790316 0x1c6c37586890d8a 0x16243e4cce50e42 0x1a0c14480af125e))) (q (q (w 0x13543de878b07da 0x21fc319859f0f56 0x1f94071885f083a 0x28823dec88102ea) (w 0xa2405785890f92 0x167c3d583ed0d06 0x217c20e887f0c66 0x22040ba87e501c6)) (q (w 0x1ffc49586d08d07 0x217c20e887f0002 0x1f26341878b04c2 0x1384250818b06e9) (w 0xf6c3e4884910f6 0x1eac39282170e52 0x5d43f286330b3e 0x9843c587bd1102)))) (q (q (q (w 0x21fc00087ff0d06 0x1b421bac85f083a 0x1b8c16741e783ce 0x1e2c1ba872583ce) (w 0x1ffc14787bd0d06 0x21fc42f82610002 0x4143724001883a 0xa3c3718119034e)) (q (w 0x9c0f3819d00b6 0x1c0f882610342 0x69e130828f144e 0x79e14786d103f1) (w 0x79c0e581ed1875 0x289c003805b034e 0x69c11f8261051e 0x28dc13041a784c2))) (q (q (w 0x7b62f6888083cf 0x258c000888503ce 0x79e130828f0cfa 0xd7c28b82f5198d) (w 0x10742d4802d0406 0x79c13081d1051e 0x188a0f8c85f0c66 0x1b2c43d84e10942)) (q (w 0x2240f881790342 0x3344b18169011a 0x1eac50c8a970ed2 0xfb4147841d10fe) (w 0x79c13081cb10be 0x69c3c587e50512 0x444281ed0c66 0x984147826d0c4e))))))))) (q (q (q (q (q (q (q (q (w 0x9841478a27000e 0x21ec4948a28819b 0x21fc3d58669172a 0x5d43f2841d1a0e) (w 0x217c06687ff10da 0x2e2c18541699102 0x18c1d883b5070e 0x69e08e82bd0856)) (q (w 0x2844158cb51c0d 0x21ec34086651252 0x2fe448086950d2e 0x1ac468387ab0e8a) (w 0x1c840bf81951712 0x9f420e887f02d2 0x18cc44081750fca 0x210442f80cd0ffe))) (q (q (w 0x2c468441e7902a 0x1a040508b85196a 0x79c0d382cb0d2a 0x1aa434786d50d72) (w 0x1ac435b861b0c26 0x1c840bf81951712 0x21b40b486cf0e12 0x1eac42088150e8a)) (q (w 0x1074683887f0002 0x1f9413e80e310be 0x1ffc319888102ea 0x22f42d34001819a) (w 0x468e82608163 0x5a6183882a819b 0x21ec4498929090e 0x16644368b950922)))) (q (q (q (w 0x2cc08e863f0416 0x1bac3318bf90596 0x3343c580b10d2a 0xc3f280e304fa) (w 0x20543a2888102ea 0x341c3d586331082 0x95441540b18a9a 0x33600084d51c72)) (q (w 0x413080811475 0x21b418a816882eb 0x121c2c4817102f2 0x288438a88b90906) (w 0xa3c071817507b6 0x18cc3d5849b04c2 0x45d788850a4e 0x30f20b4c0b10ffe))) (q (q (w 0x5a443d81718316 0x1eac3198baf110a 0x20aa0b4c0b10ffe 0x4182813d0632) (w 0x22f406685ae82eb 0x21ec0ba84870dd6 0x38c2cf852702e2 0x1da43d5849b0c66)) (q (w 0x33ac3ef40cd82d2 0xa3c2a680cd110a 0x220405887ff04c2 0x3344498880819b) (w 0x12840c5834a819b 0x33443d416989c2 0x3363d5863302d2 0x9dc0008a2d0c75))))) (q (q (q (q (w 0x18cc06682890f16 0x21c4107417184c2 0x342c0b8800702eb 0x33413b82890f16) (w 0x1ffc00082610c66 0xa846a640cd8162 0x1ffc06687e504c2 0x31c46140b18162)) (q (w 0x69e49a85ce82e3 0x3343f281710161 0x2202000c2610002 0x14dc2ef40b18b2e) (w 0x427a8880819b 0xa3c4e840018162 0x38c00687388163 0x27b40b441718002))) (q (q (w 0x1e5c66581e79146 0x223c0c5823118e2 0x257c44e89bb0f6e 0x1dd46ce80031142) (w 0x4071800d0e6e 0xe420f6c1710006 0x7c667785c10a02 0x1e5a0fcc0030f6d)) (q (w 0x9dc13d89ed1222 0x95611887b6847f 0x9861f480a31465 0x1dd2182c7030aad) (w 0x34001830b878a 0xc66000817101c6 0xdd650f877f1c71 0xdfc00d81810d41)))) (q (q (q (w 0x116c2b084651856 0x32c3db41818926 0x135419f87970146 0x31a43648c410302) (w 0x1a6434089350c82 0xe7c3a882cb0d2a 0x223c12a85a90286 0x1dd42a6860b06ea)) (q (w 0xc6441b81ed0002 0x2284071800d0e6e 0xd2a065c1710006 0x22720c0c18b092e) (w 0xc6441b80cb1972 0x32e0b880031142 0x291455585010851 0x27b412acc410f2e))) (q (q (w 0x9dc13e827904f6 0xc45081ed0196 0x38c00681710e6e 0x27b412a823e8197) (w 0x9dc13e827904f6 0x5c439b80031142 0x1f520f6c0e3001a 0x2641cd8a090afa)) (q (w 0x8fe00188a30286 0x24d40c884e50f81 0x9566ca86950d02 0xc6619f8aab1ae1) (w 0x123c2a484cd08e5 0xdd425482fd061a 0x18a418c433f8bea 0x95462082b300b6)))))) (q (q (q (q (q (w 0x8fc4c7833f111e 0x1cdc3ba8001081e 0x7b406580e3001a 0x228c45085f5113a) (w 0x26f211fc1710006 0x1e5c05187b70316 0x6c419f800684ab 0x223c00188a10e6e)) (q (w 0x22743ba814304aa 0x8fc00188a10bea 0x32c071800d0002 0x5c400188a303da) (w 0xec0c589ca847f 0x12443db888f0462 0x20bc2c987e9113a 0x8fc45f88370286))) (q (q (w 0x3400087751146 0x5c400188a101c6 0x21e2065c1ed0196 0x38c00687750776) (w 0x360b880030002 0x1d20b8c169111d 0x1d640d874b109a 0x23320f6cc3f10c9)) (q (w 0xa1c2ea423f850a 0x165c42842558df6 0xc661dc883c8567 0x121a19fc45b0dd1) (w 0x17dc06543758936 0x32e4ae859d0b2a 0x25aa1c8c4ad0b31 0x17ec00643b189fa)))) (q (q (q (w 0x14d44cc400d8bc6 0x10ae2ff8000883b 0x227ac5eb0001 0x57c00045178bee) (w 0x15262f9800082bf 0x22bec6050001 0x17ec00045938bca 0x100620080008b4f)) (q (w 0x22e7c6010001 0x102400045d58c0e 0x5760ae80008813 0x20acc1590001) (w 0x17bc00044038806 0xe2e1c580008bcb 0x2202c4050001 0xffc0004407880e))) (q (q (w 0xe3e1c7800087ff 0x2216c42d0001 0x111c000442f885e 0xe4e1c98000888f) (w 0x21cac3950001 0x1124000444d889a 0x5960b280008893 0x21f9c3f30001)) (q (w 0xfd4000444b8896 0xfde1fb800087eb 0x20a9c1530001 0x59c000415182a2) (w 0x58e0b1800082cf 0x222cc4590001 0x114c000444f889e 0x1146228800088a7))))) (q (q (q (q (w 0x105a000c4570001 0x10dc0b54417886e 0x115e21b860e82d7 0x1052209c4370825) (w 0x10dc20c4415886e 0x5be21b816e8833 0x182a0b6c43702d9 0x17f40064437886e)) (q (w 0xfe603783f8801b 0x352a065c5a90195 0x126c46b45eb8502 0x17ce2f087e88bdf) (w 0x25201cc2870071 0xa0432640958672 0x17de20786428673 0x7da2fdc4991189))) (q (q (w 0x60c3c741f7850e 0x18060b284588bff 0x1dc4c8853d0af5 0x116409481670a7b) (w 0x12bc1c98605889e 0x182e20085c08c0f 0x182a307c3f50685 0x31c4c746238532)) (q (w 0xc48387f68c4f 0x2d1442c463390a2 0xcfa319c8510c66 0xdc41b6836b09c2) (w 0x25aa19fc63310aa 0x21442c436b8956 0x59416b40858fee 0x15f427a808486db)))) (q (q (q (w 0x216159863310a2 0x44a159c30d1121 0x19c03282f30b22 0xccc198832d00d2) (w 0xcfc42642f390a2 0x21442cc8cb90922 0xbce428811305e6 0x194179892915a9)) (q (w 0xcc4196806900ce 0x208a032c8510666 0x19604280650632 0x2a82033c14f05a5) (w 0x2d344e440698846 0x97a042c2290306 0x3220a7c229169a 0x1cc38940c981e6))) (q (q (w 0x1562fc805485e7 0x6d218cc38f08b1 0x346c433432d82e6 0xcce032863e8663) (w 0x1ac219fc0650c39 0x194035437180ca 0x1876032862080d7 0x1ad2310c0650d6d)) (q (w 0x19430d463380ca 0x184e03286128c37 0xfc219ac0650669 0x19448b43f180ca) (w 0x18fe0328b208c77 0x2e6a321c0651771 0x1945c3464d80ca 0x1a3e0328c648d07))))))) (q (q (q (q (q (q (w 0x196a11bc065046d 0x19416e465b80ca 0x1ee032807a85bb 0x74a354c065115d) (w 0x19424241d380ca 0x1ac603286cc890b 0x1252032c0650c71 0x111224acdeb0802)) (q (w 0xfc01646398db2 0xbac35183708d6b 0x1ae61df85ce8d6f 0x1c6c3db86e11499) (w 0xefc4e383ed104a 0x1e5a35cc6b9113a 0x1b3e35c86cd989a 0x392368cd65086d))) (q (q (w 0x2ffc01983ad0896 0x1abc3318173037a 0x2fc13481790f6e 0x271c73386cf10d6) (w 0x223c44e849f045a 0x399413441bd906e 0x2fc2dc83ad05be 0x24d435c886b13aa)) (q (w 0x294c36887010f2e 0x127c27281bd086e 0x223c41b82bf113a 0x1edc3708ce2837b) (w 0x16d42cc871b095a 0x13bc626879707d2 0x173c2fa88a31cce 0x21aa0dec88f037a)))) (q (q (q (w 0xed443c444b877e 0x12b641b88fd10d6 0x3212042c0a30109 0xa3466746b987a2) (w 0x59c0a9853c8d9f 0x6cc03b453d8baa 0x1b8e02188868dab 0xa344ea46e581ca)) (q (w 0xbc42018bc48dd3 0x13dc04384d28e27 0x21e29a8cd3132a 0x1ce61fa84050685) (w 0x9ec3e280f70f0d 0x17843fd8df304f2 0x1fec001886b1be6 0x1da606889908e8b))) (q (q (w 0x33323bfc28d1cc5 0x59c03b478b8526 0xf442e0416782a6 0xb44093867c8f1f) (w 0x123a3d5c29505a6 0x82c19947bd861a 0x4b609684328f83 0x219a3e4c6af0d29)) (q (w 0x2f1c3d347df8b2e 0x10142de47e58962 0xfd42028ac68fef 0x205615280668fff) (w 0x6ea411c28d00cd 0x894357882b8cc6 0x2642417c281030e 0xa3416982d1024e))))) (q (q (q (q (w 0x20f651a8ac6824f 0x1582420c28d05a5 0x1904458846d068e 0x21366f98168868f) (w 0x16f2428ca4b0bb1 0x28407a48558802 0x6c00c825e8143 0x3d627785b48037)) (q (w 0x170242cc2931015 0xff4710485f9196 0x13e42de486d92c2 0x21b427c855a90f7) (w 0x13e42fa88a089f3 0x156e0c8834a89f3 0x217a0c6c18d14d9 0x217e4058a69137e))) (q (q (w 0x32120f8c1f10b7d 0x1a436c40d07f6 0x1c9243fcd0b020a 0x21fc6424725851e) (w 0x1c044fe487f81de 0x11541e084069103 0x7ac0878d810eea 0xa3c39281fb04e2)) (q (w 0x1e8c436886b1a16 0xd8c35c41fb90fe 0xf0443541fb83f6 0x57c3ba800702ea) (w 0x342c14784cb02ae 0xd6c50e417583f6 0xd9400e82030396 0x4540768007004e)))) (q (q (q (w 0x4042148d0b00be 0xa3c0fd872902ea 0x392080c28f145a 0x4043cb4175952e) (w 0x4062d482891ade 0x1a5418e868119b1 0x4fc13d89f11396 0x1dd44a7840f0f2e)) (q (w 0x2274118849f078a 0x29a40c580e30bea 0x28fc1e341fb8896 0x1a74344893513e2) (w 0x151a101c7090e02 0x29a40fd820314a6 0x7ee2fa889d093e 0x1f541e281bd0ee9))) (q (q (w 0x29a41898463055e 0x1dd2101c1fb0fe2 0x1c244ea86691686 0x336c529818710d6) (w 0x1fc44ea830a855f 0xc2c70887368617 0x80c3f882af0faa 0x17d444e8a6903f6)) (q (w 0x13bc2ad41fb8f6e 0x228c0fd89c68407 0xabe2588af683f7 0x1faa185c5d506d9) (w 0x15c21b2c89b0562 0x23c43b2436d851a 0x1d4c3ee8c788853 0x11561c985728897)))))) (q (q (q (q (q (w 0x176a265c39308b1 0x2441254547885a 0x144c23e89cf136e 0xb431482010686) (w 0x80614d82fd00b6 0x74a125c39508b1 0x1da050c8bd0142 0x6c20a8c16302a2)) (q (w 0xd1435041638982 0xd16078886683a7 0x16d223ec3cf0865 0x1e1c43484e107d2) (w 0x22622adc86510c2 0xecc1a245718baa 0x18a60b280e4868b 0x165a392ce450fe1))) (q (q (w 0x24dc76f472989ea 0x12b23d1c4e51856 0x6f456644ad9252 0x343c08689488fbb) (w 0x3840038bff023e 0x1f744ea82bf02e6 0x12b42cb80bf04d2 0x3940208cb281c3)) (q (w 0x165c13487dd01c2 0x1b32070c4ad017e 0x43673385b507da 0x1c6c08683b3138d) (w 0x4362db84e50dc2 0x1b3643c81970faa 0x1b34132810d0b91 0x165c256888f0226)))) (q (q (q (w 0x21e42cc84b9113a 0x11343688948821b 0x38f401580e51a1e 0x4340038d830082) (w 0x165c2cc84b9057e 0xae3db80e110d6 0x12b40de8ae30fa9 0x14ba015c02b0b2e)) (q (w 0x367c43a40e186f6 0x6f60068388821b 0x11363ea80030f75 0x1f42256c5e90c06) (w 0x15f422644b98b2e 0x27544ac444d89ea 0xe644f8452f84ee 0xc3ea84f507d2))) (q (q (w 0x1f1a1ccc2890fa2 0x17263ea8527161a 0x1f2c50284e10679 0x166424885c91126) (w 0x1c5439088ef0d12 0x1f541f4859f1802 0xe643dd85ed0afa 0xa2404c87d10f32)) (q (w 0x2e43bc80bf0f72 0xe6625687d0867b 0x1f443e986b31881 0x16642588856895b) (w 0x171c47785c88bd3 0x1ace25b88568b93 0x26243e585990afa 0x1e642f485c90dba))))) (q (q (q (q (w 0x1ee22e4c57d0b3e 0xc3dd85c90dd2 0xe643e784ad0fa2 0x17a61f4822a8b93) (w 0xe043dc89db13aa 0x1f2c3df816909c2 0x2afc27a88930962 0x14bc3cc83990f9e)) (q (w 0x17243ea8baf0f76 0x1f4424884ad0b52 0x1c6c2f485b48d9b 0x9a40bc8c2b0dc2) (w 0x5a427087b913aa 0xe643e7833d0f32 0x2ebc3dd852f09ea 0x12b42d485c90faa))) (q (q (w 0x1f2a19ec6cd0fa2 0x1f5427a833d0d66 0x16643e887570b92 0xcf63e885970fa2) (w 0x1f1a1ccc2a51be9 0x113419e87c50766 0x383219ec7d10972 0x1f52226c5a10a46)) (q (w 0x1f443dd80030e52 0x12e62be8596895b 0x11ca256c7d1095a 0x26cc341452f8952) (w 0x2fcc0be8bd709ae 0x12943408935117a 0x17a653085c989c2 0x12b419e83bb0f8d)))) (q (q (q (w 0x12b63fc8892867b 0x5f435085890f99 0x24d42e48c9b08da 0x22522e4cbf30942) (w 0x6bc00346838bca 0xd3a359c0411c26 0x2e7c12782510036 0x1c621a7c25717be)) (q (w 0x1ce0698b1700e6 0x2b12069c5e51031 0x2e241b846cd801a 0x1b461448bbb17c2) (w 0x10ca2e4c4e10b91 0x1f0c3684719825e 0x1d5e215860a8da3 0x1de6200842b1325))) (q (q (w 0x1fe2261c4c30f79 0x2394323479984ee 0x1da63b4830a8f73 0xdc23ddc28d13d1) (w 0x37aa3dfc5a10b46 0x15042ef47c38b26 0x1f1e05f83ac8f8b 0x5d21ebc3d70259)) (q (w 0x155a0bac0bf0086 0xd7c1d647cb8876 0x244428b880686bf 0x64423647cd8eae) (w 0x1f4646987cc8f9f 0x1dc23e9c3c50eb5 0x278c3e680b9078a 0x2caa3e6c7d1081e)))))))) (q (q (q (q (q (q (q (w 0xd7a3eac9190bfa 0x103c317435f881e 0x23841af87d50c5f 0x29ba1afc7d10f9a) (w 0x1f4627287cd94aa 0x219a1afc29f06bd 0x1f563fd87df0bf2 0x2cac470435f86be)) (q (w 0x215e19d8e848fbb 0x1f72436c8dd0fa9 0x215c3ea862f0bfa 0x1f5442b87dc90ff) (w 0x21fc3eb800d0c5e 0x332c42b87d510da 0x1a006c29f0faa 0x11e417882fd02c6))) (q (q (w 0x120a0b1c8e508ea 0x10a43ac462f8416 0x10862108b5e8853 0x2892392c725111d) (w 0xaa419e47d58146 0x1f76301895e8553 0x149c3f1863d1619 0x17b42be87f10b3e)) (q (w 0x1f9c2cb89070fde 0x1f6c2cc8af5096e 0x18f63ed87dd0fd6 0x1f761f4813f1219) (w 0x13943f1c8d10679 0x18dc310485789aa 0x344359486d80a6 0x8aa359c7db1a1e)))) (q (q (q (w 0x276c38083e90d5e 0x8ae13b84e10ac2 0x1acc16f88d90151 0x34413a822b06f6) (w 0x126c68687f91256 0x1f6c3cd85830fd6 0x165c2f087ef09ea 0x1f5c00187f108b6)) (q (w 0x1f242f540a98c7a 0x1dec68e833d12b2 0x84c0a187e10d62 0x1f6422d80a90eb2) (w 0x1e6c2c187eb0936 0x17843f784f50fb6 0x1f5c00187f10b2e 0x24a43f340a98c7a))) (q (q (w 0x1f6c08987db0152 0x1f5c00187f08153 0x165c635857d09ea 0xa3c19e40a98152) (w 0xa3e533833c8457 0x123a120c2410679 0x13844fe45838952 0x1ac61f285ac8c7b)) (q (w 0xcf2359c4cd091d 0x2bcc19e477b954a 0x1f6605487ec8f93 0x1e123edc1510001) (w 0x11fa3c2cacb0812 0x1d6a23fc785080a 0x22b46bb47858a3e 0x3c3aa47eb8736))))) (q (q (q (q (w 0x8a41c087d08fdb 0x21da3e8c1870946 0xd5c316487f8772 0x18b60ef81e10016) (w 0xbc16280030665 0x2ed411282cb026e 0x168c242488584fa 0x172c41044858c26)) (q (w 0x12122e5c81d1036 0x18dc2e586db160e 0x137c02886350c62 0x2d6424e800b06ae) (w 0x6ec0ef81e10c5a 0x60c31286790c82 0x11044b9400b805e 0x2c38e868504ae))) (q (q (w 0x60c10382b70416 0x2f3c5da82c50f3e 0x2214112827d0596 0x19a40c181b90017) (w 0x1daa0dcc2250d3a 0xad419e41df8426 0x1d7c252876e856b 0xe6c1b18342856f)) (q (w 0x66419e42c59446 0x219425288268333 0x956274825486af 0x11061fa8405194d) (w 0x12162cf84ef0b65 0x20022e5c3930c01 0x18b644786018006 0x221644e80030de1)))) (q (q (q (w 0x99a448cb1b10c9 0x9142bb48af86da 0x172c1e780009187 0x11fe1fb847e918b) (w 0x16fa131cd8304c5 0x14642f748cd899a 0xdfc241846114e2 0x126c2938381070a)) (q (w 0x126c45c845f08c3 0x14661c987da88bf 0x1f6e1cb80430655 0x1d7a468c28b0d5d) (w 0x16d426a8aef1c72 0xb2c34a88bd07d2 0x1d6c141813f0462 0x12dc508847a91af))) (q (q (w 0x2a43af819f16f6 0x25cc3618b57077e 0xcf41f485b509aa 0xb2c34a88bd1246) (w 0x1d920cfc283027e 0x1d6c118819f11ae 0xc5e08774833f 0x1d6c0cf876f0966)) (q (w 0x141c19e419f8eaa 0xa7614e833c8967 0x26d2283caad0679 0x291a361c1a30956) (w 0x267246bc343080a 0xd0a39cc7390b4e 0x169c39c842d13e6 0x1ce443d85a70bb6)))))) (q (q (q (q (q (w 0x12bc29e47398b4e 0x145c2cb453d8726 0xc286877490f7 0x14363b889070eb6) (w 0x23663ba80030eb5 0x295a46dc2930ff1 0x8a45a948dd89ca 0x8540bb81b491c3)) (q (w 0x2362471c5d918b6 0x35e246cc5e10bf2 0x13542eb85bd083e 0x1b646d389fd0a42) (w 0x27c434c869b0c82 0xe042528231027e 0x261409685de883f 0x4b6137826d09a2))) (q (q (w 0x1a6e4d08cef0829 0xc0a368c8bd0da1 0x183419e430385de 0x23c668e833c8c1b) (w 0x4062d4810113d9 0x21ca0e5c1cb0679 0x15743b748f58766 0x240625c88988abb)) (q (w 0xcf2487c80511ea 0x246c47f470f8e1e 0xdc11349119266 0xcf41508e10844f) (w 0x22142be87ba9227 0x245e44c87291132 0x245a14ac2950679 0x2466432891791ea)))) (q (q (q (w 0x2476146891d0c8d 0xcf2150c2a10679 0xa6c19e42ad855a 0xa9e153833c8537) (w 0xcf20d0c1a10679 0x65c19e419d833a 0x1446288833c832f 0xcf227dc4fb0679)) (q (w 0x144c19e45158a2a 0x17e02f833c8a27 0xcf20ffc1ff0679 0x76c0ec41fd83fa) (w 0x9260ed824883b3 0x6a20d2c1db0349 0x73419e41a983b6 0x16e02d833c839b))) (q (q (w 0xcf228dc1db0a35 0x140419e44ff89fe 0x7ce0f9833c8a03 0xcf20e7c1cf0679) (w 0x8e419e41d183a2 0x7ae0f5833c8473 0xcf20fac1f50679 0x25c419e405980b2)) (q (w 0x24de4b6833c925f 0xcf24a1c9b90679 0x27dc19e494993d6 0x2576517833c92b3) (w 0xcf24afca2d0679 0x1bdc19e423b8476 0x19f633e833c8def 0xcf24b1c1db157d))))) (q (q (q (q (w 0x269419e496b9956 0x91e0ed824692db 0xcf2369c6d30679 0x289c19e405780ae) (w 0x1c6038833c92e3 0xcf24c2cd0b0679 0x76c6b149999b16 0x268e5e5833c9343)) (q (w 0xcf24d2cdfd0679 0x326419e48439086 0x26de5ba833c936b 0x23aa330c6610679) (w 0x76c10d48eb83b6 0x26e664a833c8437 0xcf24deccf50679 0x14e419e40f781ee))) (q (q (w 0x6260c4833c8a73 0x1a4a06fc1db01bd 0x255c19e469383b6 0x1d860ed876092af) (w 0xcf2456c8ad0679 0x32b419e47a58f4a 0x416082833c9387 0xcf21f5c1db07d5)) (q (w 0x4ac19e420f841e 0x25364a6833c8257 0xcf24e7c9d90679 0x297419e49bf937e) (w 0x266e4cd833c93a3 0x7b235ec6bd0679 0x7a419e41ed83b6 0x2c6058833c83d3)))) (q (q (q (w 0xcf2179c1db05e5 0x80419e47ab8f56 0x7c60f8833c8403 0xcf24e9cb090679) (w 0x318c19e49d99c22 0x27ce736833c93d7 0xcf242fc85f0679 0x76c39249f79b92)) (q (w 0xd7e0ed835e8e4b 0x1bd2006c1db0019 0x76c03946f583b6 0x76e3f5833c80e7) (w 0xcf23f5c96f0679 0xf4434d433d90e2 0x171c44282a50b82 0x21c6079839f1132))) (q (q (w 0x21c43c882a51ad1 0x171c00188851872 0x10522e3c8991136 0xa644b28cf1146a) (w 0x2d8220ac39f1132 0x227420a825306ca 0x22642e38c451136 0x84c1cc880486cb)) (q (w 0x171c44e83650ede 0xa544b843659136 0xa5448f43999a6e 0x6760ce8006882b) (w 0x36ea0efc1df1001 0x1a2e3c0071a6e 0x6741354197832e 0x25c4003487192ae))))))) (q (q (q (q (q (q (w 0xab40628870910b 0x269c0d38694855b 0x1d4a0d3c23113ba 0x2182438c773033e) (w 0x17e441a41df83be 0xc01549578fea 0x27440ce870e8057 0x14343b9419d8542)) (q (w 0x73e0e784d292cb 0x7f6495832d03f9 0x1bac49a831d08d1 0x62c22d836110c6) (w 0x1d7c1098826863b 0xd8624e8b5a865b 0x24c19483111031 0x84c4344819811a))) (q (q (w 0x28c34848638ee6 0x25be30b80648d23 0x70a459c8b308d1 0x189434b800b8016) (w 0x89437d86851152 0x19a400549a78306 0x269c4b987210d3a 0x162a4e8c2250306)) (q (w 0x162e12b867f01c6 0x32e441b894510f1 0x18fc55b49459afa 0x251645c89448c7f) (w 0x62c07182570cfe 0x35f42fa860313da 0x16c44a2871484af 0x228c30189ed01c6)))) (q (q (q (w 0x25162c38d7d0bea 0xfa44358bc50f2d 0x95c4a283db07ca 0x35f42fa88a305be) (w 0x1aa44c28c8284af 0xf7c12782510f2e 0x25fc50a858b07d2 0x80c26d84ed04ae)) (q (w 0x17d44f688a30302 0x35f441087510c06 0x165c0c5849708b6 0x165a0c0cd7d111e) (w 0x604054802b186e 0x1bc20c0cd7d0a9a 0x60400182519636 0x7e437841818a9a))) (q (q (w 0x6046be854d1636 0x173c2cb41818722 0x264418541818302 0x6066ab818083f3) (w 0x1efa0c7c281031d 0x20da12bc68f198a 0xc3ba8cb90636 0x153412881811afa)) (q (w 0x946164875e8303 0x95a164c3b90f11 0x26c34088bd0326 0x50c5e789550d2a) (w 0x257414d87068327 0x1954454825e84af 0x48406e870d036e 0xc2e0c088a0836f))))) (q (q (q (q (w 0x65a18dc935069d 0xa84133870f018e 0x49e2ea8126832f 0x1a150c1990c19) (w 0xa2c498420f841e 0x17221c8c18709de 0x2f1c095458b8316 0x1bdc09586148b93)) (q (w 0x27d22fac2870b9f 0x180e44381b102c2 0xb340b98e170351 0x10541338269110e) (w 0x23c1b942cd8b2e 0x6c40b08e22811f 0x185437b4161910e 0x183624f87a086e7))) (q (q (w 0x1e9230ac4671936 0x3bc082834309f6 0x3604003805b021e 0x4160ab898513ee) (w 0x12643208c4f0b05 0x13a42da89db0e3a 0x1aba24cc281045a 0x61c0d344fb8502)) (q (w 0x5a20d3c28109c2 0x6043c887951a7e 0x1a0418d45838eee 0x27744e586950076) (w 0x12840a182130462 0x24d451f431b8316 0x66400346558d02 0x1e0416487288d1f)))) (q (q (q (w 0x390425c42c99252 0x1e5c001877d1252 0x1e6462b42c98592 0x167c164878d0cbe) (w 0x1aa60c087910f2e 0x44c3c0803b0bd1 0x197c39989e90afa 0x1aa42d485830942)) (q (w 0xb243c6816904ee 0x1d4c0c087910eee 0x17a42fa81688bd3 0x1e342d485830eee) (w 0x17a60c087910592 0x116c36e88b910a1 0x17b425080e31312 0x17642458af68cbf))) (q (q (w 0x160c2f485ed0cbe 0x6043c882c90f1a 0x1df2164c5a90eee 0x1c0c140863d0afa) (w 0x29bc33186650d5e 0x6043c884a10452 0xb240548415030e 0x1e022c1c5970eee)) (q (w 0x27522c1c5830226 0x15f41df878706da 0x44c3c08597057e 0xb2405485830ea6) (w 0x1abc44084f48b07 0x1df400182810f2e 0x165c08987810b06 0x2a420a84e90452)))))) (w 0x6043c884a10592 0x5838eee 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1153043564357484640),(1,1040449),(4,11363577191111095255069),(5,435610613630203996423896541565990390276132),(6,1139497023025184813),(7,140192094945305),(10,8052879221495280024446808461721604),(13,1387146622408237061),(18,8052879221495280078494403580338182),(20,14020097521898996146236),(21,1144051206697721921),(24,13208400238713586335751),(28,38388006927212796845662253),(30,9740205143287027277828),(34,8560320691627378655384),(37,1135024216971124789),(38,136897721016344),(42,1157564209166975029),(43,62871706555237193722404908),(44,86321394720812),(45,86321126219820),(47,112710479093804),(48,128658230124741),(50,980563363679048020811007410236),(51,1153054008711544985),(52,115457101795693092269727831),(53,1823983139865886726),(56,130307497607212),(57,128653733330989),(58,63144577376190430967776910703268831257),(59,11678236816),(61,2804112281281264459785),(64,1031445275242340485),(65,13577312605488510410769),(66,34154847867463557793947673),(67,1085496718383685734),(71,869281050014130313),(74,8892384613399527071949),(78,954873078675570713),(80,8458527413569014467755598292557830),(84,16711581748),(88,140750441619500),(89,11806208974137992650769),(94,8855504625602877325376),(100,810731505810702365),(101,139104932921397),(102,140203907703006),(105,77077913267935373115048032),(107,119857371897885),(109,4686036006804967432252),(111,1153061703212285997),(112,126944922307526112217727024),(113,974901),(117,11400380600668360351776),(120,117108861247637),(122,14020088501504192249901),(123,9445872493003784486956),(128,1143983582973763637),(130,8892199941620716740652),(132,38388006895661207014055961),(134,16644636769),(136,8117288054694446530700),(137,16711753830),(143,990909029500002437),(147,132504104640608),(149,12952854572),(150,1148549858992119905),(153,1603340847951945795),(158,9187509990133503410328),(160,138551887888409),(162,15705219276),(166,131945757810733),(167,2292093042594217275201951136686100),(168,95668317397088),(169,106113677910112),(172,88521223381088),(174,88521223315552),(175,106113677893728),(176,106113140949094),(177,9150666054228248273077),(178,106113677860960),(179,106114550341728),(180,4612194980714644938793),(181,864779649611399265),(182,7084274890716363227233),(183,7084274890716094791777),(184,628942453377833732166375612457),(186,64382716354890880355868817),(189,132506990714982),(190,13134568226422339739683),(191,1711436583985127484),(192,2040049),(194,97023233486267454388019236),(196,1139547061073166380),(198,10920940921525389959173),(199,8052879221495280078494403848773638),(201,170157966931473175581238832342930385215494),(202,14020088508100792393788),(203,117110941851692),(204,125905155678252),(206,12953493548),(207,616563357651526654593830461464),(208,125905155432492),(210,810738653508698157),(211,309519165702428369789299007513),(212,1026911435622481965),(213,16643694665),(214,16644735049),(216,1335398),(217,1433702),(218,11678269543),(219,209532293790974516045750932889831360940995402226933780),(220,130870832096186937089826857),(222,9335169526510067875893),(227,309521885785522502704942096409),(229,11745452076),(230,11476951084),(231,1071986469458173996),(232,15771983916),(233,507580806205859733602679439364),(234,139104060407989),(236,1053937981793255469),(237,69219157593190384626303020),(239,1026937276159164516),(243,628949709367726141273463496745),(244,11879530540),(245,97318255829036),(246,8855392024060341133357),(247,2535568626940742411780187117355028),(248,77380624540853527964008492),(249,130304812867628),(250,130303604662316),(251,4686036000205548462125),(252,1085473623672823904),(253,77682855977694953697222729),(254,8707655931992233271340),(255,8707709976289286914092),(256,4868345345796777788793212613206060),(257,4612154448317998604333),(258,1400964),(263,66498779238545806004035628),(265,5704785945),(269,16040419373),(272,21103786607843360405955800021114101766),(275,89464347776934416151158801),(277,12953559084),(281,14020088505352013127709),(282,8855464092652247294036),(283,158471136067117589551607054342),(284,106114751782956),(285,132503030710316),(286,140753663172765),(287,11363649242107862163485),(288,132504104607788),(289,257522055946651336867326459912),(291,131954281685037),(292,1080961229026099245),(293,9445723868168969134176),(294,1135039063399366701),(296,109961364119624),(298,37783433377447045146976292),(299,13691494444),(304,309521885637781910331379130393),(305,846776246755147929),(313,109958746939495),(327,1153060607593291820),(330,12685058092),(333,12684861484),(334,16980090924),(336,1031444174589943852),(339,106115556941868),(340,139101174472748),(342,117110136348716),(343,1148554807667597414),(345,1148550411500191846),(346,14295670828),(347,8855337958875989352472),(348,89464348029142593159110664),(353,2292169796388068511225111696842760),(354,8744810659159509377172),(355,9482775008696860360862),(356,1121482077511262236),(358,75264044855602521834684518),(366,30529029805961730265759748),(373,11953868503918762827780),(374,1053962173867958469),(377,131953274904621),(379,14966554779),(381,69218567076679453313663109),(383,9297974253752610160668),(384,125357748953229),(385,77380587534774841246294213),(386,15495773989154304360528),(388,179226167279687),(389,17047625854),(390,1638599),(391,13423403111),(392,1630311),(394,1121522215592468644),(396,9445818454209524400224),(397,2292162378419423877351026198781958),(398,31435871794170938729603113),(399,1117018610058403901),(403,1736892),(406,954873082366459969),(408,1117009266021408789),(409,4648863258642112184326),(410,1824016129241743426),(411,1117023015085490220),(412,309515538777264968922904731673),(414,869298092981329964),(415,1783450743219552262),(417,15705260236),(418,9150314727822211162199),(419,4739062180264293245549874890880678384057319428),(420,1607842244797472804),(421,37782916828106973583417380),(422,13134550210374026240036),(423,59156893052108737706391653046831841286),(425,1153060607592071196),(427,8855392028459797217321),(431,9334759612622918123565),(432,886400735498758529248056123433),(434,8855252375090376745045),(436,1540121),(437,1062975420436652134),(438,103915996053532),(439,309516445692999615979092025385),(440,1783483732595408962),(441,106113140572204),(442,108203214796077944535564329),(443,10920940895137580818473),(444,10920981455572109205545),(451,12396644407632368042000),(452,9445872512800631988412),(453,114912724066400),(455,132505178579040),(456,1032479775533247787902085439517),(457,132505178546272),(458,114912455172192),(460,117110136283180),(464,1337638916706893884),(465,125906229338245),(472,9335110974768183681225),(483,139100904849436),(484,1736874),(485,105559626522688),(486,15237560095721850101786),(489,14832853180),(491,14966546529),(494,15237582615369187237914),(501,9298240007368016109613),(504,262472305979671137239836409884),(505,121510733455456),(506,139103053766752),(507,121510732996704),(508,1144002826306986102),(511,121510330736736),(512,139103053717600),(513,121510330343520),(514,139103053652064),(515,121509793472608),(516,139103053258848),(520,139103590588573),(521,9298154428528259072097),(522,1482796),(523,1135028616360591457),(524,9298154428527721807969),(525,9298154428528259072029),(526,77380587593334282597826662),(527,42540468505998054720683613661327335453),(528,14093884494345342296155),(532,684593326338572312),(533,141304224292960),(534,140202699612256),(535,140202699120736),(537,122610177523809),(538,139652943790238),(539,9482770506746634436705),(542,943348697831747054072993980513),(543,2576168112700828914875934930903133),(544,1139547060871864416),(547,122610379268192),(548,141302076940384),(549,7858997604460198592536),(550,309519165960727844261875646512),(551,1153043565163184224),(552,999920077515260000),(553,1153043565162791008),(554,77380144857966264442232928),(555,9482761497348356440161),(556,1153042464845856864),(559,68623971440603950927022911820937895942),(560,487305453318821104032229343060777035440134),(574,122610378850401),(575,8634071608333704101916),(576,125908377051293),(578,114852638899389978756218925),(580,9298028311789867204636),(581,16040927334),(582,16040648806),(583,130857454583910),(586,9445872502353728020576),(588,41376866530866781434910160502974324781),(595,132506789388390),(596,136904835899494),(597,128108474212454),(598,16711983292),(599,132506789159014),(600,136904835670118),(601,132507057823788),(604,16711688288),(605,1117024664621449319),(606,14295769269),(607,1117020815994978407),(608,1117024664621219943),(609,9150666055327692685414),(611,117110135390236),(612,2398355981898612973593),(613,9445818454209255964768),(616,131957435752551),(619,13134590746069945851940),(629,11806425149670160572433),(632,7221280614359363798183568682098724),(634,141304358969440),(636,1144053409747542142),(637,126035128849273409797201961),(639,130307900350508),(640,139104127639596),(641,1139543212245155942),(642,1333127618887000105),(643,1139536614571606060),(645,19647000126294062669209625),(646,16979787800),(648,139104127590444),(649,130307497500716),(650,139104127393836),(651,141304224751712),(652,77380144785889425058111584),(653,8855504637150434525229),(654,116552594948121),(655,1121501872479477824),(662,77380587593322185016901684),(663,1121526064956866662),(664,1736859),(665,13503584176538450182190),(666,132507192090726),(668,1139539363216203820),(669,140203907735654),(670,8892235973166782791776),(672,140203773485158),(673,140203772993638),(674,1153061708513919120),(675,140754602909792),(676,141304358510688),(677,1144046262787883111),(679,1153060608398893261),(682,37726371512884956802973384372658518878577282498566),(685,7707939643711396439782756104962108),(686,131951596798037),(692,76472712510878161285152812),(695,1053959424484835392),(696,1157561456628990048),(702,141303955857504),(703,15704875053),(704,15938473325626191806500),(705,9187181178975549169692),(709,4650124622541161117714914776411208050513485830),(711,130304745758765),(713,141304359002208),(718,139104932921537),(723,141304224686176),(731,13134590743870720811049),(739,990909029500231842),(740,7121015231733882986537),(741,77380144776882227078439008),(743,12953264172),(744,14093884496544902397999),(745,940942028867007175288410570788),(746,141303418986592),(754,141304358903904),(757,96718677692073662367473689),(759,108203214796074094030086185),(761,1148557009912373350),(762,869278849111138357),(763,1139536614101786781),(765,7464563110583809123090600611545136),(767,309516445619311716127276900393),(768,125357211508836),(769,117110941622374),(770,633898146455026638637543243872),(771,77380144776882227078021216),(772,1139541012483276844),(773,1153060607123488864),(774,900782054928326696),(775,1139539363417915488),(776,14351864145614343290884),(777,1751958535203815490),(778,107601777152297618669060132),(779,14647012050793696116740),(780,140750441652377),(781,1806001730732261442),(782,1841997538375368710),(783,123615100264523036400721926),(784,1837526928123854914),(785,1153060607123431520),(786,3481897),(787,117110136283238),(788,869278850655256672),(790,139653279121508),(791,108203214755541699262930991),(793,1769972933713297474),(795,3350797),(796,15827743316089871400992),(797,262470491963644309505084358662),(798,911161652015335430038917554224),(799,16071121430116748203496132156930116874767555403600452170858500),(800,3481969),(801,980563363679120083354256949308),(802,8892362084954620371142),(803,12953493668),(805,3449113),(806,7708078258234492957876059268947974),(807,14020088513050473963580),(808,10957852425724612870180),(809,3416349),(810,126034686127415640768028717),(811,3514653),(812,3547421),(813,237698391407338813264566026246),(816,8634107671771312496684),(818,3449129),(819,2531625),(820,3547433),(821,3186987),(822,3219755),(825,2150143414885924223422826126000132),(826,3416365),(828,3481901),(829,3547437),(830,106114751643692),(832,3416373),(833,140203906613344),(836,3547445),(839,125905155424300),(840,126035128817725671611801625),(841,1026926272452075557),(845,5192923322088985488732232480948321),(846,3547457),(847,3006801),(848,207996898847158477818741964804),(849,3252549),(850,9335119974268372779052),(854,2292174757820739162940198795452420),(855,126035128849273409461657641),(856,14020088513050138386517),(857,1067482319873949798),(858,59243416382305122873606277),(859,262470492258837264976979705860),(860,1144042963045286014),(861,1080980472224153625),(862,1148550409084174380),(863,3318097),(864,107599010086637867270250537),(865,1031434827734229094),(866,3449173),(867,1391662868097171476),(868,1387141674135920659),(869,11363577188362316185625),(870,1139543207412662325),(871,130307900055733),(872,69292256571965829000591163616588439558),(873,1031441426414854188),(874,10604380262),(875,1080989263283986472),(876,3514721),(877,14647012061241271173124),(879,126035128867289459990167588),(880,3449189),(881,110511187370086),(882,905311496300560486),(884,117110941851801),(886,105559626350617),(887,14698422429),(888,136902083477568),(889,72845197015620544632070284),(890,1080994217999425581),(891,106113610752044),(892,14462814868371346866222),(893,11363757328498919055396),(894,107598567396306943423619108),(898,1148547663123529830),(901,69956870540146216128191507422349918228),(902,85838345315541998721253396),(904,1148547113166618726),(905,8449568162991060492384),(907,20771479613851007510316186828466847764),(908,14967062625),(913,3137845),(914,881490083616200359740898598957),(916,17114800224),(918,810738653106208917),(923,139652205051969),(924,140204713058400),(927,96718677764131256136867865),(930,9187433417387113160757),(932,1067470223433736325),(939,1139527816666644576),(944,6004068645810827948521499654430745),(945,14020088513050473627693),(948,132504104411232),(950,11843372707403534802973),(956,139102516682848),(957,1153060605781082156),(959,125907034874009),(961,1148554254622400552),(962,1121501872478748696),(965,1153060609002922177),(967,140754468692156),(975,11806353092075317469213),(977,279807698175922038052412039204),(978,71335294196275857509679148),(981,140750441848876),(983,132506118004913),(988,15369511093),(989,17181450421),(990,130857454600294),(991,1783494180170465346),(992,4649079440770074804230),(993,9408979014205973307488),(994,140203504943206),(995,990909029164687513),(996,1062975419295244332),(997,911158025127214137756913229917),(998,2292179711696147517866733505642521),(999,107598382910851808959569965),(1000,34155881083305462564462617),(1001,864774697849004096),(1002,11363649242107526488089),(1004,1474612),(1005,8892375589155627016337),(1006,37782916796561984982482973),(1007,17181605972),(1009,140754468831276),(1010,5050896935448057525483227922989101),(1012,140754200338534),(1013,8117526762517664342060),(1014,140197933621288),(1019,1153060608667132000),(1020,1540199),(1023,9335106465120100548692),(1025,1031441426146426982),(1031,14020088508101597700156),(1034,9445872508949119803545),(1036,633902378027490726362492444817),(1041,1153054008711487641),(1042,14020088508101261893661),(1045,1873554622812332068),(1047,4612154448318334083113),(1052,8080520668986196787340),(1053,11806425167262682415121),(1054,77380661348777682120835156),(1055,11806425149670294986797),(1056,140750441848992),(1057,139104060407852),(1058,14966669468),(1059,2535603291982036199550387625500713),(1060,1121526064956604518),(1061,140754468831425),(1062,5111692164729929484554181194194985),(1063,139104932601965),(1065,38387564223370526038818852),(1066,1153060608667197536),(1067,1153060600411955301),(1068,1144053406257627200),(1069,1053963823134769180),(1071,628950013702501723734591143980),(1073,1135023664531472449),(1078,262470491963644308404633182212),(1080,623997043881576231874822152216),(1085,16980582496),(1086,1062975419631042662),(1087,138546787393609),(1089,628949711470952176310502662185),(1090,12617547820),(1091,10268835942),(1096,1121512868400726100),(1097,16711983206),(1098,140754603090022),(1099,881506399428733672723598188589),(1106,9298212976966775767068),(1107,12617818244),(1108,3449141),(1109,1153060608667033781),(1110,8744788135112648163372),(1111,99515734949916),(1112,3481957),(1113,11400556267445663858724),(1114,37178453918299658996064292),(1115,9335174023512625512512),(1116,3383655),(1117,2941285),(1118,3416445),(1119,140754200109158),(1120,2924865),(1121,72846562344937562891100305),(1122,5192893611830126556588246907953248),(1123,3121461),(1124,11363649245956354228265),(1125,9372085528807870210174),(1126,1153060608868704444),(1127,11363757354887399489581),(1128,126035128849273408454991901),(1129,105559626424384),(1130,11363464594523139973161),(1131,9335137997464721170528),(1132,1157564209166483480),(1133,16980123751),(1134,111225344837136434384445481),(1135,1139547061073256666),(1136,111225344864159682825396265),(1137,140754602360935),(1138,15369412773),(1139,136897721401440),(1140,762647535842285814455130685465),(1141,96718234826097956483211289),(1142,1153061708245975244),(1143,3383679),(1144,14295474220),(1145,139102516584601),(1146,131948912320597),(1147,15369470133),(1148,2039913),(1149,15369412756),(1150,125908377051289),(1151,139101174407316),(1152,131954348261472),(1153,12617949337),(1154,1085497267937640550),(1155,16980582593),(1156,314473646385435442063478226985),(1157,3121521),(1158,37782916774043986845630496),(1159,131948912222272),(1160,16980123829),(1161,106115020038188),(1162,136897520074816),(1163,131953542955093),(1164,131955623895152),(1165,1351829),(1166,1581237),(1167,1540277),(1168,309521885859327508242703425577),(1169,14020088508101597437981),(1170,2292179698396967274341391570993164),(1171,12885819456),(1172,16711983305),(1173,1400935),(1174,623988277804180849720545484853),(1175,10537271340),(1177,139101174407332),(1178,3416421),(1179,12617900076),(1180,309519165702261730006217859080),(1181,1044961021927170212),(1182,111527391626411831571283980),(1183,309521886043610277204814233612),(1184,1117014211944939548),(1185,9335174027361385979948),(1187,703177749932507119473033191436),(1188,99516809379884),(1189,14020097521898190503981),(1190,132506922565676),(1191,77682819084258487620018294),(1192,140754468577477),(1193,131956697014375),(1194,19647258416743740181053460),(1195,9482747960153409650752),(1196,66497856761725583470239788),(1197,95668317429913),(1198,15771869228),(1199,15772123180),(1200,140754468700317),(1201,864753254150807593),(1202,10201563160),(1203,1121524407165583400),(1204,111225861386506744800010320),(1205,10537173036),(1206,15369281580),(1207,517249969057436205101567767123698156355588),(1208,12617801772),(1209,1711436584052031539),(1210,1715922041267847188),(1211,309514329408723493776458547220),(1212,1117018063993380901),(1213,1607818055877279780),(1214,11806353092075653038109),(1215,37178306330818128495681572),(1216,14020088508101262016557),(1217,1711437685778645052),(1218,10940031020),(1219,111225344855152483302383633),(1220,107599010140683813456879657),(1221,131403519107230),(1222,881490688558689442391795466276),(1223,1081446),(1224,132504104607902),(1225,140754468700353),(1226,1085496718383685828),(1227,76473450452709699896279142),(1228,990878239953158188),(1229,1031441423663276076),(1230,140754603090155),(1231,628948804444712786571789123686),(1232,1135012663307706413),(1233,1139536612960788524),(1234,16979828780),(1235,309516445471616162499169460265),(1236,8052879203663402824205443363184646),(1237,14295580828),(1238,940942028867007175288410308644),(1239,1031441426146566246),(1240,111225787599528249327460393),(1241,1711436585126076507),(1242,1044961022262411308),(1243,140754468773932),(1244,129205233991724),(1245,140754200338633),(1246,10537336876),(1247,1153060608599924780),(1248,10921089541962830520356),(1249,10537353260),(1250,4686036000204541804589),(1251,1157562001888608352),(1252,11363433064927097757716),(1253,257511175429753319072771342344),(1254,1121522214451314790),(1255,9335174018560796049452),(1256,2535558721304475781421870157766697),(1257,1062975420436095020),(1258,117110606307481),(1259,13208440776058035019846),(1260,103366240968748),(1261,309519165960714326864380264496),(1262,96718234970215894344867865),(1263,1139547609687924924),(1264,309517654655852345188011106340),(1265,139104932823233),(1266,89464680070535919931039752),(1267,309519165813086324480763338793),(1268,17181450428),(1269,8117414157133615890476),(1271,1117025214645706970),(1272,96718234970215893875105821),(1273,1139531665762648108),(1274,959355791810437265),(1275,8117414157133615931436),(1276,14093884498194169839678),(1278,111225344855152483302449200),(1279,1080989263283986477),(1280,14020097521897922011165),(1281,77380144830936419401334960),(1283,309517654655852345188011122724),(1285,905311496569036933),(1286,1044956623343788230),(1287,1117025214645616684),(1289,1391669462683688996),(1291,136897654390880),(1295,9335174026812234309833),(1296,1711437685778513980),(1297,1031445275242733716),(1301,959354691828981893),(1304,1715904446934056980),(1308,16979828890),(1310,62871559102898838361587865),(1312,15975348771333997961257),(1313,1387163114612752404),(1316,1319064),(1317,13208945181965146710114),(1318,107598567364772951415431209),(1319,314474553079782138634568048681),(1321,111225344823623436009480237),(1322,10957874945921974403120),(1324,2535558722512220932846341113282568),(1325,89464347903039054343864345),(1329,2398355981899552628777),(1332,1157564209166270528),(1333,742796666782169733297973993489),(1337,14093884496544566927422),(1342,34156213151735780800331821),(1345,107598382910851810972770345),(1348,13134568225872584024105),(1350,2398315445104255696916),(1352,1053962173263904832),(1353,9924726655810712150020),(1355,106114550341785),(1356,1139539913710731452),(1360,14093884496544566927454),(1363,128657491853352),(1368,1157564200911765600),(1369,10920940906132227260441),(1373,1139541013222301900),(1376,1080992568060772464),(1379,1053962173800874068),(1380,11806353092076257116185),(1381,1135035763589218428),(1384,1153060608197492949),(1388,38387564200851426981093421),(1389,11806208974137992618001),(1390,594245072691046850945888796688),(1391,628911625031406149845175746576),(1397,14227873832),(1398,13134563722822712401961),(1407,309521886228275893918706802729),(1409,106115020071060),(1410,107599010100150317097525289),(1414,14093884496544365551703),(1417,14056927951404959334448),(1419,1269912),(1427,88520887705732),(1433,72846488485888830138253452),(1434,1445724208050831420),(1435,3023169),(1439,119859720831134),(1442,17114833145),(1444,140204713124078),(1445,130870389266233430349479961),(1447,89464679944430731848351769),(1448,1153060607526346940),(1457,109964048474176),(1459,139100368904340),(1460,14315015690164528848900),(1463,11806479192865823391789),(1464,117110136406169),(1465,1607853793696514108),(1471,111225861386506744732852297),(1476,1711436585461702716),(1482,10920981453922841788457),(1484,15906726042),(1486,1711436585126092892),(1487,881506399244266231986502672420),(1495,17114800321),(1496,87971199090697),(1498,11806353092076122742801),(1501,1711436583984922653),(1502,1711436584387829820),(1507,4685981958111746170921),(1510,140750441807905),(1511,11806353092076122800153),(1515,107598382910851808959569961),(1519,881506399096678750456002289700),(1520,983017480915942727563469889542),(1522,16643792981),(1523,139651399532641),(1524,1711436585125773363),(1525,14020912673430744506413),(1528,1711436585059000380),(1529,11363649242107258019859),(1531,125906699329699),(1532,11806425149670295044137),(1535,13221798050),(1537,1135012663307706397),(1538,6510256168),(1540,1026937276964839561),(1542,83569393967128),(1547,108203214796077944535818338),(1548,13208400243661858463845),(1553,4686036006804967432284),(1554,9482747966749674209344),(1557,13134590746619634556964),(1558,13134644792563942072356),(1559,140754603090095),(1560,9482747966750479515712),(1561,1157562000948772928),(1564,1157562001754292288),(1566,38388006967746293205008420),(1574,12147990681),(1576,314474553079809160784839671856),(1579,37783433377474536360345636),(1581,1392792),(1582,869298637703053340),(1584,14093884498194169970782),(1587,106114684551229),(1588,13134590743870720876589),(1591,16980123800),(1594,1153060608600219836),(1595,13422567464),(1596,117108861280405),(1597,16643792969),(1598,14631313578),(1604,140754468700341),(1608,9335174018563144925248),(1611,1950115816477630500),(1613,107598567396306946577735716),(1614,139652943814814),(1615,10920981455572914479140),(1619,136355147104460),(1624,9298212967625222496380),(1633,109961364119576),(1634,14020088501504527933500),(1636,1139547060871864533),(1637,140754468642973),(1639,15906726076),(1640,14698381469),(1643,309521885785355860172880551948),(1645,34155881083312061513310249),(1649,13134644787066249257001),(1650,15385147558008749203476),(1651,9482747975546706985060),(1652,1157561452132696160),(1653,1157562001888378944),(1655,140754468577468),(1656,1148557009912176828),(1659,107599010140684363212816420),(1660,1080989268317118505),(1665,900825485100638272),(1673,1135043461647204461),(1679,1117002665797935145),(1684,107599010140682712871411717),(1688,309517654397525855717827125280),(1691,117110136389781),(1693,90673421260580225223573545),(1694,128657693180092),(1695,1135012669683114037),(1699,117110941851805),(1706,16643792921),(1711,11843318657608319369257),(1715,103366241001621),(1718,519972560624373217060128007931353023217730),(1723,1062975420973621412),(1728,89070979195029),(1729,99516675203221),(1736,117111142907997),(1737,136353669718103),(1739,12147916861),(1740,9482747966750614061140),(1743,136352864411735),(1744,1135017065582436377),(1748,9372085521654668328988),(1751,1139547061073256661),(1756,1148557009375502556),(1758,16643973223),(1759,1135006066506440744),(1761,9335169515513272696860),(1763,136353669718041),(1765,16643694617),(1766,16644735001),(1774,16643596313),(1777,6936691930377474965644),(1778,16644636697),(1782,1053968221517553861),(1788,11806208970289970487328),(1791,11400596799839290130473),(1792,11806208975238309716009),(1798,309521886228302930912586727472),(1801,905319193217540233),(1802,11678195856),(1805,116561655111764),(1806,13422567509),(1807,14228717665),(1819,11806479210458210877469),(1820,1121526064957006025),(1822,99516809420933),(1827,309521886228262389717431394345),(1829,1085497267938042057),(1830,16644735073),(1831,11363487112520941248532),(1832,11363487112521276825641),(1833,139104396091610),(1834,38387564200851425169113133),(1835,103915995856924),(1854,10920981453922841763881),(1857,12617949347),(1859,1603406818917769252),(1860,1540139),(1861,954846693886558237),(1864,1482909),(1866,1134990677303369813),(1867,1116992224263053340),(1869,1062977070777671843),(1878,13134568225872583958569),(1881,103915996545064),(1885,314474553079800153585719148592),(1893,13208400242012188368963),(1894,136346489118793),(1903,111225344864159682825560109),(1904,743181909715222661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7842ef81c51089 0x1df43d182810a42 0x2f1c3cb85970bda 0x160c61686e70cf6) (w 0x1ddc11484a1030e 0xb24054841509d2 0x12622c1c1810f22 0x1e0418783e50702)) (q (w 0x23f4494877d0f0e 0x10540c087910bda 0x160c3c682c90152 0x24242118788861f) (w 0xc3c3cb84998b3e 0x105427487770452 0x6043c882c90152 0x1ddc1148498861f))) (q (q (w 0xb24054841509d2 0x1e0224cc1810f22 0x1a6432089fd1252 0x1e5c2f6877d0bd6) (w 0x8a418787530932 0xb24054841509d2 0x1ddc24d85830f1a 0x1df2164c1810f22)) (q (w 0x15f4187c7970006 0x224c2cb82c909ea 0xc3a164c5830f1a 0xb243ca85f90bc2) (w 0x8e416842c98b2e 0xc3e154877b152e 0x1e4a1b6c2bf06d9 0x17542e542c98592)))) (q (q (q (w 0x160e0b286f68933 0x24d458284ef1739 0x2ec4c745e9917a 0x197e4e980068177) (w 0xcfa354c59310a9 0x25220c7c65b031e 0x3d21ccc1790732 0x1bc0ba40f58502)) (q (w 0x1a62cf806882eb 0x197e32f822b12e1 0x9b2383c42b10a9 0x44c41b470f8526) (w 0x8a42508ce30c7a 0x10543db8181113a 0x1d4e25289fc8e67 0x1ccc4478929106e))) (q (q (w 0x1c6c38e86e10c82 0x227411484e91246 0x1cce20a87b70302 0x1bd45fb847104c5) (w 0x16744ea85bf0d36 0x1ccc45182a514d2 0x3cc20a8181057e 0x98c62682c884c7)) (q (w 0x2c0c16442638972 0xa8e16482a31ace 0x20dc3708ce30225 0x228c49183c50e36) (w 0x10540c0889d0bf2 0xa8c45085970f6e 0x11c649488368547 0xa8c447869b878a))))) (q (q (q (q (w 0x199428242a39142 0x1cce114879f0d2e 0x1054399869b0c59 0x1edc4508181113a) (w 0x27f234dc2a31016 0x228c27485eb166e 0x24a441b84a50bee 0x1edc0c0889d0452)) (q (w 0x2d9c45145f7882a 0x3142fb888f034e 0x202c39b869b0592 0x227420a87b70546) (w 0xa8e06a88a10302 0x21ec45184fb1055 0x10540c382a30452 0x60444e87b70942))) (q (q (w 0x33ac2cb45f79142 0xa8c45085f70d37 0x202c67587ba8bef 0x129401d82c28eef) (w 0x60444e8229106e 0xb2420a827f0f6e 0x1cdc49487770902 0xa8c2fb888f0eee)) (q (w 0x147a151c8a101aa 0xa8c3ba82630056 0xab4164402b9142 0xa8e20289f284c7) (w 0x6a20afc15f0591 0x31d435c42ad82e6 0x7841498e888587 0x21e2538086880b)))) (q (q (q (w 0x271c1a788c113e1 0x217c0f8827b03f6 0x227425085a90ea2 0xac3f8818b0302) (w 0x7ec01e4481873e 0x18ac2cb8a6b13ca 0x1b9c308867b0cd2 0x27c05680a3049e)) (q (w 0x272446a84e5112e 0x1d442408229050a 0x227425085a91042 0xac3f8818b0302) (w 0x60473e889c807b 0x120601587f1111e 0x217c0f889f1138d 0x22a431286970902))) (q (q (w 0xac3f8803d0d0a 0x223c2d48181113a 0x7c62cb88a0807b 0xac3f8803d00aa) (w 0xefc41b403d9142 0x15445044819252 0x2a322fbc02b0fe2 0xb0c2e04611827e)) (q (w 0xb0e01e85f719de 0x17de2e08c751195 0x18ae4658a1f17cd 0x253c283850b0ee9) (w 0x29a44e3813f0c56 0x16a401e82c30bee 0x228401587f101c6 0xa2434086d0807b)))))) (q (q (q (q (q (w 0x12b625688a08587 0xa241f680af03dd 0xa2425681708a0f 0xac3f8803d1146) (w 0xf64508181113a 0x1fc40c081691139 0xee467541718056 0x142e08e8332895b)) (q (w 0x8c40598bf90596 0x21e418385ef095a 0x165c4948893106e 0xac3f880e30ea2) (w 0x5c44478181113a 0x22e4450803d04ee 0x16d4390869d0e2a 0x202a256c03d04ee))) (q (q (w 0x2274274803d0456 0x121a2f7c8a10302 0x20dc0e0855f062e 0xccc494820b1126) (w 0x2cc5fc82cb023a 0x1a5437586630e02 0x17bc11880b38586 0x38c4108751095a)) (q (w 0x60444e802b0fe2 0xf413b8171111e 0x70645088f91142 0x1a6c11888f90165) (w 0x5c444781c107d2 0x1fc407188210ea2 0x22840c0889d0056 0xd3a059c03d04ee)))) (q (q (q (w 0x25543408935015e 0x271c4f8813f0d2a 0x12840c5859703f6 0x8c401587f10ea2) (w 0x271a0b8c181113a 0x223c2cb892917ce 0x228401e827702e2 0xf405988a310b2)) (q (w 0x2ce53481f0807b 0x5c611484e90ea5 0xb2444982910ff1 0x22740b4888f007a) (w 0xac3f881010302 0x2ce40580b31146 0x11c21a809108a1 0xeb401087130736))) (q (q (w 0x2cc45040918806 0x4061128a408167 0x22820e0c4811141 0x7046d485c1138e) (w 0x706164829f0b52 0x7c625284711141 0x12c408086e70e49 0x165c0fd80cb106e)) (q (w 0x70444784a11142 0x16a401587f10166 0xf416484f9113a 0x165c14f894e8383) (w 0xac3f880e31142 0xb240e0886b081e 0x47407541c1807a 0x168c56f8a631ca2))))) (q (q (q (q (w 0xe0c1be85290b0e 0x1c842b085590b5e 0x20dc2268a410e12 0x223c49481f11126) (w 0x9e40b484e91142 0xac3f888a3044a 0x7ee185889c83e3 0x70605981c103e2)) (q (w 0xafc0fd89a503cd 0xb2401587f10166 0x21aa0f8c1c1007a 0x39443c8091076a) (w 0x3444b58159016a 0xb240fd854d086e 0x24a441b82bf0b2e 0x7c444789a51142))) (q (q (w 0x2cc01e82c90382 0x2e2440780648123 0x1a5434088bd004a 0x21aa012c231179e) (w 0x196164821311e2 0x103c450851712c1 0xb243a881e70636 0x2274109886b057e)) (q (w 0x1dd403282790616 0x1fc4059803d0122 0x104443541c18056 0xfc20f3c7750426) (w 0x1c6c0f285b506aa 0x22a42d185a10cf2 0x13a437d82550d0a 0x4d4103818e83e3)))) (q (q (q (w 0x20fc6fc8adb1a76 0x1c8434e86890cf6 0x940f885870b5e 0x223c0f388a309d2) (w 0x1940c182790382 0xc2c109889d0462 0xb2405980910eea 0x1fc44108751007a)) (q (w 0x28c164402b8056 0x124c2708716807b 0x24620182c880cb 0xb22015c02b0f6d) (w 0x3613c8285001a 0xb22059c2a70591 0xfa41d681358172 0xb7c611818f87b6))) (q (q (w 0x17343e585ac8383 0x1b84477871b0e06 0x124c0e084650dba 0x16342cf84e108b6) (w 0x11842af41c18a4e 0x1c5438e88b90c82 0x79e24d85270b1a 0x7ee13b833d0ded)) (q (w 0x55c51083db13d5 0xb2405c81fb18ba 0x88405481e71402 0x13a427384d9082a) (w 0x155a0f3c7431026 0x1c7445c864108c2 0x79c21c85ad0e2a 0x16343a188130b3e))))))) (q (q (q (q (q (q (w 0x79e449849b0a4e 0x2dfc0c782f11051 0x11a12ac59f0b5a 0xf6c0408e3912b2) (w 0x55c07281fb1442 0x28041648c5d0172 0x135427484150152 0x1cac45e864104aa)) (q (w 0x224c0f38aa10e4e 0xc61987a910de 0xa9c3f541e78b3e 0xf6c1f482c902ae) (w 0x16c3d2834283f7 0x1fac20683fb12d6 0x95627484d502ae 0x224c185c1131059))) (q (q (w 0x1c5447780690772 0x9dc12a43178056 0xc5c50085b10592 0x13a420a80a903f6) (w 0x16b20fdc02b0b3e 0x956015859f062e 0x1664190808f008d 0x2e40ab80e50042)) (q (w 0x11e1f482c88043 0x952010c18f0042 0x20c2047c02103f6 0x22240c083b91252) (w 0x10dc01581e7011e 0xb32047c5a90302 0x17d40f741e7817e 0x31dc0c581610132)))) (q (q (q (w 0x166424881e70152 0xac27081c10226 0x16a40c084370042 0x19f2010c08f08c6) (w 0x1bda0b0cc67050e 0x21ca0e0c2c902ae 0x79e0c088310772 0x1ba405480390255)) (q (w 0x6043d884970056 0x840f3811308b6 0x16a40c08437011e 0x209a01cce1b0043) (w 0x8a425086410c7a 0x30f43d3871d0226 0x5e41f488250516 0x313432388610592))) (q (q (w 0x23e05484150efe 0x4c40ab80470889 0x8ac10b8221059e 0x2f5c0b8863d05c2) (w 0x1b8432086d909ae 0x62c38d871d0e3e 0x27da023c3810942 0xa1c16483db02ae)) (q (w 0x193c50085ad04ee 0x44c41341e78b3e 0x8d40f3804703df 0x1d040c0889310c2) (w 0x11e3d3808f1022 0x1c54477806910b9 0x218411a81e680d3 0x11c01c80691252))))) (q (q (q (q (w 0x840018c25011e 0xac2d48181086e 0x327400040218b2e 0x8425c403988b2) (w 0x22b42a581ce808f 0x1c1cd8661035e 0xac00181810102 0x274c3478d7680d3)) (q (w 0x224c03483f3115a 0x147c3eb85a91106 0xc3ce802b0006 0xc3ce40698056) (w 0x174409082ba811f 0x109c1e6868b13f2 0xeb416e861707b6 0xb841728099013e))) (q (q (w 0xb7c3fa825d0ffa 0x33dc0be81130b12 0x62c25089891936 0x23bc34486e1011e) (w 0xa438a87210e36 0x34fc034880109c2 0x1fcc2cf85a90592 0x147c3eb80e30e76)) (q (w 0x2f5a034c02b0006 0x1c6c370808f0942 0x147c3eb84e10052 0x8542a540298006) (w 0x22b44b681cf1092 0x37b4003879d1106 0xb7c014862d0102 0x56449683ad0736)))) (q (q (q (w 0x1f5c03484030172 0x239c023851f0ff6 0xac00181810042 0x1ba43c240218b52) (w 0xa600180d50152 0x1e7448380210f69 0x165a023c02b0006 0x8401580031862)) (q (w 0x11c2e4802a80d3 0x273c14e85688173 0x38c05c8809178e 0xc010804700d2) (w 0xac00189150056 0x44c4ab40478042 0xac00180470b2e 0x22dc31640478042))) (q (q (w 0x2e601580031012 0x241c41a89291119 0x1a401080470172 0x2e643f84b8808f) (w 0x165c28b800311a5 0x79e023802b120e 0x840f380b91011 0xa4023802b0006)) (q (w 0x3874010c02b00d2 0xc25c87f48053 0x12e43fe40478056 0xac0018047076a) (w 0x21ba014c0290042 0xa449480478766 0x183c2e040698042 0x2e615489bf0546)))))) (q (q (q (q (q (w 0x18b2034c0690971 0xa601480691252 0x1a641a8cdb0f69 0x1a40898bc70f69) (w 0x79e1d9887680d3 0x15640ee84250aa9 0xc4765862f0842 0x30ac4b48aa114e6)) (q (w 0x254c2c6845b0a4e 0x1b843208e1d0226 0x1c6c38e88b911de 0x79c2cf86b10e2a) (w 0x105427284630302 0xc06a87850972 0xc25c880883bb 0xa444f441fb8056))) (q (q (w 0x166c24885070592 0x88627281910afa 0x1e7211ac1590591 0x2a400182211106) (w 0xac0fd802103ba 0x391c3ce41fb8052 0x282c1ed87f505c6 0x34fc0ac896b125a)) (q (w 0x8860b4879c82b3 0x774054800302b2 0x8401481fb0b3e 0x15f405841598056) (w 0x5660fd815904ab 0x7ec0ac82551011 0x20220acc02b0006 0x20241b980030256)))) (q (q (q (w 0xa4034802b0006 0x1a601581590042 0x7ee164829104d9 0x12c470f4255838a) (w 0x564010839f0b32 0x18bc1c2823684bb 0x29cc4b48559084a 0x31a44c480311542)) (q (w 0x97422d84930a4e 0x22e447786e10c82 0x1ac438a871b0e3a 0x564034859f09c2) (w 0xc0ee80a901c6 0xa601480210056 0x1542fc851f0151 0xac00180290b2e))) (q (q (w 0x82014c021073e 0x1560c08029122e 0x243a034c6190591 0x8401480030302) (w 0x145c45f40218056 0x56644a802a8053 0xaa069c39301a5 0x2ebc02a41dd8d06)) (q (w 0x75c1b38aa680ab 0x3fc13a83d50092 0x177c04c800705ee 0x4fc20b82691c7a) (w 0x16d4390865901e6 0x9dc3da87b109d2 0xc0158181082a 0xb7c72b87b30f3a))))) (q (q (q (q (w 0x116c616846502f2 0x1eb4126837b0a42 0x124425b85610ab2 0x5343aa85990226) (w 0x1e84146879d0426 0x1c743708641077e 0x9dc1f285b50e36 0xa643da84e9073e)) (q (w 0x1ecc20a81810f62 0x75e394802a81ff 0x1e7211bc7b30006 0x3fe07f8237051a) (w 0xc8c19483031811 0xbc41cd82a0846f 0x5d60ba888684bb 0x37c1a0812f058d))) (q (q (w 0x5dc2bf821b0bbe 0xac20a8c5b162e 0x1ecc146879d0006 0x1b84616896681bf) (w 0x5e44ed871b0702 0x395c5b883e91246 0x1ec4274814d04ee 0xac39484150302)) (q (w 0x23f43d685990922 0xc07f87a701be 0x3acc3d9828d0f3a 0x9c0038e8301bf) (w 0x3fe06f826704ca 0x1ec2062c0c50591 0xb363d982a38302 0x235216ec003100d)))) (q (q (q (w 0x17417d40eb81d6 0xb860b8880480bb 0xb9611289631009 0xb863fa82e11011) (w 0x1c8217dc0f308fd 0xf942da81b98372 0x1f449e430389d2 0x1f608e865b0106)) (q (w 0x3ac16585871669 0x28634080a08107 0x1a340a380630579 0x8cc30d83e50cba) (w 0x2e242da819502fe 0xb2c08e84e90006 0x1d74050869516de 0x1f2031c22d0e62))) (q (q (w 0x34ec2ec82070a42 0x2dbc344867b0012 0x18c27a86950e42 0xc0c04187710142) (w 0x8b427487550306 0x1cc44d080030056 0x1dc2031c7730eba 0x18c03ec76f0302)) (q (w 0x62c1718bde80c7 0x5fe28e879c828f 0x119a0cac4010ffd 0x235a119c45d09ba) (w 0x60416e85a70f16 0xb7215ec7390056 0xc5e39c802b0302 0x44214fc29f0591)))))))) (q (q (q (q (q (q (q (w 0x169c4c941119492 0xaf615e83f5062e 0x29605280a30fc1 0x6aa190c6ef0591) (w 0xca60c088330302 0x15342ea82dd19d1 0x151c015433d8302 0x60419e82dd06cf)) (q (w 0xb742a2802a86fb 0xb7c45943838302 0xc44051832504be 0x34c24882c908b6) (w 0x24c40c815d011a 0x132c22781290706 0xb74015833d0726 0x62c15e889f04fa))) (q (q (w 0x2360c088070ee2 0x1dc2069cc2f0055 0x1e0c04688331bba 0x60440382dd0056) (w 0xffc4ce8ca6811b 0x1dc41098867011a 0x201c16e802b067a 0x1762046c37d0302)) (q (w 0xac29b815d867a 0xaa1c1c18105ba 0x5760c082dd02ba 0xc64217835d1479) (w 0x57429f81510a32 0x23416e802b067a 0x6041c18ca7071e 0x20ca0aec31106fa)))) (q (q (q (w 0x21d424b815d063a 0xcf444a81810f66 0x5760c082dd0056 0x1b2412f80a70029) (w 0x218c4044015850e 0xc7617a87c88633 0xb221beca2b110d 0xbec164438387f6)) (q (w 0xe3e001802a85f7 0x20521dac3fd0591 0x4bc01c43f18bfa 0xe5c46143fd8002) (w 0x41615381048823 0x8f2153ccd10591 0x181a11ec2c90baa 0xa2467244178baa))) (q (q (w 0x263a213c0af07da 0x9cc418437d86fa 0x128c4454273893a 0x10d667c81811066) (w 0x10d40c0839b13dd 0x11cc29a8060886f 0x60468f84370f7a 0x226221bc4350922)) (q (w 0x274a21cc833094a 0x224c21c444f89fe 0x10de21a843704e6 0x10646538291199d) (w 0xe22228c5a906c6 0x23e440385fd0526 0x36bc1b54461871e 0x118444c84a11116))))) (q (q (q (q (w 0x3b82230c8f9086e 0x111400383450262 0x1b6458685510362 0x260c38a871f11de) (w 0x23f40c787d9050e 0xe6c19b83bb0ee2 0x200c230889f0b3e 0x21d4211836b09aa)) (q (w 0x2264250888b05e2 0x63e01588f9086e 0x1f644bc81090641 0xd166a382c88643) (w 0x118e47c8d550ee1 0xe3c47c8105100d 0x10462088886820b 0x1c544778b0d0a42))) (q (q (w 0x124408282c91402 0xac43a84630b3e 0xe6c507838f100e 0x118444f818f086e) (w 0x244c3ec410591f2 0x118c1c78807020a 0x27bc1b5410591f2 0x114408f800688cb)) (q (w 0x23bc58685210822 0x222c0d8894b0e2a 0x63c2cf849108ca 0x21d40ba87d9050e) (w 0xe3c40384630736 0x227c082802b086e 0x222a082c8f908c2 0xbc408fc8990942)))) (q (q (q (w 0x10c01c832b067a 0x1244443806d072a 0x23e44038165086e 0x263a01cc105071e) (w 0xbc4401832b003e 0x124444c84a11116 0x1f620c7c43711f2 0x14f41fe44118faa)) (q (w 0xe3c403818f0baa 0x63e47c8437020a 0x1a24148803d04bd 0x167c2d78721199e) (w 0x13543ec889f050e 0x26bc19b83b102f2 0x1284445880306d6 0xe4c1c58899194e))) (q (q (w 0xe43b8839b031e 0x10dc0158491020a 0xe61c788f9100e 0x392a01ec19b1275) (w 0x2264082c39b13de 0xe424b849b1116 0x272201cc43711f2 0x135425985b3118e)) (q (w 0xec66e58770831f 0x10de01c83fd90ce 0x41e787af1405 0x17541c981650b96) (w 0x249c248843717ca 0x126c44c8867071e 0x157444844378072 0x249c21b81810042)))))) (q (q (q (q (q (w 0x10de01c838f0936 0xf04228c57d117d 0x118e21b889288c3 0x11d423981b117fd) (w 0xa1c518898288cb 0x11c4387889e88e3 0x11dc0bc84d50662 0x21d41d986288663)) (q (w 0xcc4267857e88eb 0x68400f802708ea 0xbd436184770fb2 0x201c01581b1000e) (w 0x10dc01c8867071e 0x124423284630922 0x13a42384331886e 0x118e115826c886f))) (q (q (w 0x221c1fc8245059d 0x20cc1e1877101c6 0x23dc3ec43f990ce 0xe3c4038d1f07f2) (w 0xfe601c83310872 0x5e416f86c704bd 0x2bc1f6890508e6 0x167c1f680af031e)) (q (w 0xa44164418f8056 0x219c13b818f0523 0x10e41fc828d0fb2 0xcc468f838f100e) (w 0x265a0c7c4910072 0x63c44f85fd0a9e 0x201c68f80390922 0x63e1988439071e)))) (q (q (q (w 0x604139830d133d 0x63e01c8331031e 0xe3c40284a11001 0x12843b74331831e) (w 0xecc43043f98ed6 0x21bc0c780390942 0x10d4228818f0942 0x63c0c0833112a6)) (q (w 0xe4230889088cb 0x254c19883f908ca 0x63c21a80210302 0xcc401c8dcc8663) (w 0x3441d981f888c3 0x219c1c7880710ea 0x222c25088990072 0xcc42308771031e))) (q (q (w 0x1af43dc811e8073 0x9dc141828b100e 0x25d42da411f8072 0x135416f809907da) (w 0x3a6c23b826910ce 0x1244003819b007a 0x128444586c3023e 0x2ffc3ed411f9132)) (q (w 0x6c46c18269110e 0x10ca08fc491023e 0x464164418f81a2 0x125c08f84348337) (w 0x11e0238860823f 0xb220fcc0a31391 0xcc605180ab06be 0xd0a017c02f037d))))) (q (q (q (q (w 0xbc425a8995012a 0x1794015435f8736 0x11864ae8342871f 0x94c13d80a504bd) (w 0x271c07b82c91bfe 0x62c0b4831b10d2 0x21943f687450462 0x219c0c084150152)) (q (w 0xac3a082bf01aa 0x20f2052c8610006 0xa744e788cd19e2 0x178420a80a901c6) (w 0x219c001802b1692 0x1c7c160863881ef 0x1e9a160c5b513b6 0x3dc232c869109a))) (q (q (w 0x2194052876510c2 0xafc20a80a90302 0x36642cb40a590ce 0x21b2238c00301ef) (w 0x11d65dd8bf1198a 0x7ba14ac29513b1 0x128427d87010c7a 0x219443082bf03da)) (q (w 0x1f7c27a80a50302 0x1e9c43380030056 0x127c36f870083df 0x11fe14084e514a6) (w 0x11c20f7c1ef10d1 0x7be43381ef0b52 0x21840c0846510c9 0x219c43d8867057e)))) (q (q (q (w 0x4e00986ac88cb 0x11c40328bbd1246 0x119453e85610a46 0x19ec38d870303ca) (w 0x64463486e70dc2 0xafc0f688110e8a 0x7bc24980a509ca 0x2184433818110ca)) (q (w 0x1c6c748855a88cb 0x21942728ead0dc2 0x1f840f788610302 0xa0401584f50bc2) (w 0xc23287df1b32 0x2963d380a510ce 0x1c040b88929104d 0x1e9c0c08865014a))) (q (q (w 0x119649480a483df 0x31343f081830015 0x248c16482bf03da 0x19a41ab81ef117a) (w 0x1c2434e85eb0eca 0x2194232882702e2 0xc07b87a70302 0x3de14d812c8017)) (q (w 0xb0c4348d99083d 0x20443a089f10d2a 0x60443280030056 0x2c20a87e10f4e) (w 0x60407b802a825b 0x2c413812d0592 0xb0c34a40f78006 0x3da0f6c9f1025b))))))) (q (q (q (q (q (q (w 0x26da07bc0a51252 0x1d0401288691b32 0x1d1400180a51022 0xafc00584150fc2) (w 0x7be0c088650f4e 0x16c4ad88391369 0x1c6c089370342 0x7b416489850536)) (q (w 0x3dc25485f310d2 0x1f843d381ef0eca 0x20443a0800b082a 0x2194001802b014a) (w 0x2e00181d70302 0x2962ec84d118b5 0x270a07bc5d90055 0xa5c16441ef8a62))) (q (q (w 0xd5e14d82c8852f 0x219a20fc29b0ff1 0x176c015400b8016 0x25619d809488cb) (w 0x226421c849b135d 0xace68f82b288e3 0x41601c8471020a 0xace1af82b30071)) (q (w 0x11c63e283d71731 0x1ca0ecc1d904e9 0x226401c849b08e2 0x133c63e845680e7) (w 0x1cc3a482c511da 0xcdc0d2802711be 0x226424d836b1006 0xe408282b30872)))) (q (q (q (w 0x112422385d680e7 0xb141958a230a82 0x9c039836b05e2 0x41424881a5003e) (w 0xdac19b88030072 0xacc21c88990936 0x226424d880302e6 0xe61cd82b30872)) (q (w 0xcf41c981651189 0xb8c32881ba80e7 0x4164458833086a 0x31e4003805b0221) (w 0xb2413c898510c6 0x802088c27d04f6 0x24dc03b42018342 0x4444af88a48567))) (q (q (w 0x9ec4318277073e 0x2572088c27d04f2 0x10e613d82c904f2 0xd6402b835d0059) (w 0x2664136803f1962 0x3604003805b125e 0x10e4016c2c9130a 0x9f413c82770222)) (q (w 0xb2451c811184f6 0x3bc29c427d84f6 0xb24088827904fa 0xb2413c895d04f6) (w 0x164c015411184f6 0x9ee20589f284f3 0x9ec13ec95f0685 0x60440d4439853a))))) (q (q (q (q (w 0xe6c21c4447903a 0x11c6109800b0873 0x21da216c42d0055 0x227c4dd89c70776) (w 0x285a0a0c1410006 0x226c0a0888d0636 0x44444f874f0302 0x506001802b001e)) (q (w 0x120616480c312d5 0x2f3c54686950d22 0x4442cb84f50286 0xac00782310132) (w 0x121e109800b0006 0xac007812d0e7d 0x393c4de412d8006 0x354001802b001e))) (q (q (w 0x18941bb8984893b 0xb2463c849d0d0a 0x1d344458039025a 0x5a41188487103a) (w 0x3c109800b0222 0xdde04c80030056 0x234445835f1bc9 0x84c00580d5057e)) (q (w 0x1a5c5e744879132 0x89472788a9090e 0xac0078111130a 0x31e41bb80990006) (w 0x18ea243c2130016 0x1c6c3868cc50242 0x87c2d085a30cae 0x1a1c45484c9045e)))) (q (q (q (w 0x23412f819304c2 0x94c15f888b12f2 0xac00780d50222 0x11ea046c74d0006) (w 0xf1441984b50e5a 0x35412986110966 0x234001802b001e 0x111c44c84870592)) (q (w 0x1a0a046c09906ee 0x64e2f280d511c6 0xc0158899011a 0xc0eb808d86ee) (w 0xac0db800e84c3 0x2f3c32481430006 0x44434886951592 0x2b6c10f8333036f))) (q (q (w 0x1a4434a8bcf1592 0xc015800f0222 0x84c005848108f7 0xc015800f151a) (w 0x6043a580990286 0x2361bb808d04c2 0x277434a8d9119c9 0x234109800b0222)) (q (w 0x986001802b001e 0x11ec1bbc9bd0591 0x3c54680d50e96 0x9840a180030056) (w 0x11ec20f82c884c3 0x6043a68143151a 0x107e001802b001e 0x20cc0bc880312f1)))))) (q (q (q (q (q (w 0x94c45483c504be 0x3c109800b0222 0xdda243c0030056 0x1dc03c8333036e) (w 0x2a342ef812f0366 0x2b2406a874d0286 0x121c34b8bcf043e 0xc015800f0222)) (q (w 0x9840c0841f0a76 0x2262097c0030056 0x100c1d641b78326 0x4b41bbc2c904c3) (w 0x75c40e874d036e 0xac109800b025e 0x2a096c08d0006 0xb24046821304c2))) (q (q (w 0xeb2097c12d0146 0x236109800b011a 0x6de34a88bd12e5 0x2c1fd840d08c1) (w 0x6dc07542618426 0x2341ed82610bd6 0x28c164812f0286 0xac0078111025a)) (q (w 0x6043a5408d8006 0x64c015412d8e9a 0x814382412f8006 0x64e17e871108de) (w 0x2c44582f11bc9 0x44444c81690426 0x234001802b001e 0xc0158729025e)))) (q (q (q (w 0xe6c219412f8282 0x4bc109800b0bb6 0x1a0dbc0030056 0x8164c2825705f2) (w 0x20c44584e919cd 0x3c08882250672 0x23416f80030056 0x81409781430282)) (q (w 0x234109800b036e 0xafc06a816b0282 0x9444441b7825e 0x222c3a388170302) (w 0x203439e802484af 0xac0078111078a 0x960a0812f0006 0x84c0058061036d))) (q (q (w 0x7f2030c141011a 0x1d2038c34100e2 0x161c34088bd019a 0x1c42f580eb0d2a) (w 0x44418684330326 0xd040978143001e 0xbc401280030056 0x50404682130016)) (q (w 0x5bc044809300de 0x18409782bf01aa 0x3c088825680c3 0x50409780030056) (w 0x1c419c820480e3 0x3c109800b00c2 0x23416f80030056 0xafc06a816b0282))))) (q (q (q (q (w 0xce44974061825e 0xb7c001802b001e 0x3540b58141011a 0x184036812f057e) (w 0x1d614d89b880db 0x161c36d88bd0c85 0x2a340758695014e 0x50c00781110bd6)) (q (w 0x4bc1cd8ded098a 0x4b422380030056 0x1b403882f1004a 0x50404682130016) (w 0x1b40388ded00ea 0x5ac03081250736 0x84c00580d5057e 0x960a0812f011a))) (q (q (w 0x83a030c1811061 0x2c14d898504c2 0x25ba012c0250426 0x13a445e8447025a) (w 0x26c12784f309be 0x3ac0418695014e 0x44411285eb151a 0x504001802b001e)) (q (w 0x11ea036c12f0286 0x1a4434a89dd025a 0x1b401282c90146 0x3c0888141025e) (w 0x20ca012c0030056 0x28c308406180c2 0x3c01284710592 0x2b42036c0030056)))) (q (q (q (w 0x84c005806d081e 0xe41bc4071804a 0x36e403885e11132 0x84c005806d081e) (w 0x3c6fc86970cca 0xc015802508e2 0xc6c44540718286 0xac00781110e9a)) (q (w 0x2582038c0710006 0x103c03880758bc2 0x94109800b00da 0x1d2038c0030056) (w 0x84c005806d081e 0x1d6001802b004a 0x1c403a86cd1131 0x1b6012821300da))) (q (q (w 0xc5c038c5971131 0x940368593057e 0x165a03ac0030056 0x1b4001802b0b26) (w 0x284c0fc4089804a 0x9423882250306 0x3c044888b0942 0x3e03a80030056)) (q (w 0x3c03acccb0591 0x84c005806d0b26 0x3e001802b004a 0x1aa400787c31575) (w 0xc015802500da 0xaa007c2130016 0x3c0268025968a 0xbd40d0847680db))))))))) (q (q (q (q (q (q (q (q (w 0xefc1968007096e 0x18c1cf8871130a 0x18e007806d057e 0x26142258201000d) (w 0xafc0cf88710302 0x2c007806d0ee6 0x161c57f406380c6 0x20c4e889a70886)) (q (w 0x6043b7822d09d2 0xada041c111001e 0x1fb4041849b0226 0x1b43b981810ede) (w 0x3c026802b00c6 0x20e27a87e880c7 0x13401584f50149 0x18c041800f0302))) (q (q (w 0x18e007804d0056 0x20e007804d03ad 0x26aa044c1ef0591 0xecc00588f11256) (w 0x20c0c0889310e6 0x9cc439830706de 0x1b444d89291062 0x23644981810f62)) (q (w 0x3bc01f805d0825 0x378c087811900ee 0x256c0d0805b016a 0xa6c4c28937000e) (w 0x13a441a403f91e2 0x1762af85590702 0x161472887630f69 0x1a2445e84830b12)))) (q (q (q (w 0x1bfc38487011172 0x3bc163852100ba 0x224c47c892b04ea 0x24a408880e30b2e) (w 0x20c01f822d01a2 0x134015806d00c6 0x224a01fc08d001e 0x16002806f036a)) (q (w 0x85413a82f70bbd 0x34444380771256 0x26ac1e44005800a 0xac002800702ee) (w 0xfc031800f009a 0xfe00587fa800b 0xfa026cbaf0041 0x2c618405d9122))) (q (q (w 0x1b6154848880c7 0x82041cb450041 0x1ca4010408d855e 0x24e0c089ee8043) (w 0xe22052c181141d 0x4440b440cd8302 0x4660c081bc81d7 0x2fe2092c28f007d)) (q (w 0xa1c101412f8222 0x5ae0cc89b48283 0x23720b7c4a111c1 0xb6435b41778942) (w 0x67e2c883608327 0x1d820d0c11112a9 0xa1c2ff41b5801e 0x6f624d8a4e836f))))) (q (q (q (q (w 0x23aa05cc42b0171 0x3c47441ef84fe 0x80626c844c83fb 0x1e8a101c2830fb9) (w 0xa1c05042058926 0x83e2c6845e8143 0x7c210ac3c10b15 0x17b401541f1850e)) (q (w 0x9862f0802a84af 0xaa139c5e70055 0x17c4015428f8bc6 0xabe29d802a8537) (w 0xaa15bc5370055 0x150c01542c78a7e 0xbde218802a85b3 0xaa18bc5410055))) (q (q (w 0x1524015431b89ea 0xd06217802a865b 0xaa1b0c5dd0055 0x40c164402b8bbe) (w 0x3b607682c88207 0xb22085c10b0591 0x3bc1644107820e 0xe2620682c881df)) (q (w 0xb2202fc05f0591 0xaac16440b7816e 0xac615882c88557 0xb221e4c40f0591) (w 0x554164415782ae 0x56e0ad82c882ab 0xb22060c0c10591 0x2d416440c38186)))) (q (q (q (w 0x16e02d82c8816b 0xb2202cc0590591 0x524164414b8296 0xfde1fb82c88293) (w 0xb221fdc4070591 0x45c16444038812 0x45608a82c8822f 0x33a087c10f0591)) (q (w 0x3cc20c40cf81e6 0x3ce079816c8593 0x1ff20b6c0b5000d 0x843ad4407876e) (w 0x2d40724407880e 0x2d64c780418082 0xc9a1e5c3cb080d 0x148407b440784ee))) (q (q (w 0x6d433381fc8813 0x11244dd41fd8306 0xbc449d891b075a 0x10361e5803f096e) (w 0xbc420683110645 0x103625b83cb007e 0xeb41e883630591 0x103471c893b1236)) (q (w 0xfc45b82f1096e 0x305c37843d18796 0x103e37580e308b6 0x14842938a6901ed) (w 0x3242207c6f1081e 0xf2c01f83c9178e 0x1a9220cc6f1053e 0x171420c841f8736)))))) (q (q (q (q (q (w 0xf2c01f83c9053e 0x39c00b80f88833 0xf1412789b90d42 0x28c5f9813b04b6) (w 0x2a441ed80830eb6 0x145c13d85c50736 0x215c14e84d509c6 0x24d464d8c6908d2)) (q (w 0x106420786530d02 0x116c37884930e76 0x1e741e5803f0316 0x72433686f881f3) (w 0x103e5348596853b 0x1e7220cc3bd0f09 0x105420786f1178e 0x10643fa81131002))) (q (q (w 0xf2c01f88b70ffa 0x1f5c25480ca881f 0x20c3e94419881e 0x2152217c4b10fea) (w 0xf2c01f842f0a2e 0x7f428b860a885f 0x107c21741fd8fa2 0x1fd4041875b03fa)) (q (w 0xfc37884b10f3a 0x200420787d70796 0x103c3eb80cb0832 0x22dc07c88008197) (w 0xfc20787d70196 0xf5c01540cb8796 0x248c06288ae81f3 0xec13b8a5883fb)))) (q (q (q (w 0x1fd44008693123e 0x20243c281131126 0x10540c082e50196 0x10663318504881f) (w 0x33aa207c8f9081d 0xa2c1e285971d76 0x32c40484e90f0a 0x126c20a818105ca)) (q (w 0x107e20787f50de2 0xfc20f80c511f5 0x33aa20fc9290796 0x1b8438d859703fa) (w 0x107c4008ce3178e 0xf2c01f86f1081e 0x1e7420a80cb1012 0x103e1ab897083fb))) (q (q (w 0x1e743fc827702d1 0x32c40481fd0fae 0x25b40ed441f8de2 0xdde09a837683b7) (w 0x10be290852701ed 0x1ff2218c0d704e9 0x113c4424443877a 0x37b41c483ac8893)) (q (w 0xfc1cd84491522 0x9dc20f88010796 0x7f43eb89a11806 0x300c4d084810196) (w 0x1f5c06583cb007e 0xf44400444983fa 0x242c49143d1883e 0x1d6c2cb80210bf6))))) (q (q (q (q (w 0x22b43ce82e5010a 0x1f5c0c0847909aa 0x2004065880903fa 0x1bc41e887f5083e) (w 0xf2c01f891b0756 0x110e22187f487a3 0x1d6c20f8801081a 0xf2c01f83d1026a)) (q (w 0x1fd45a58708881b 0x12dc170818305ca 0x60423b82a10f3a 0x7f43eb80cb0de2) (w 0x1c20683ab0eb6 0x20041e881350186 0xf2c01f891b083e 0xb96061800685c3))) (q (q (w 0xf2c01f839b05c1 0x844948b6285c3 0x110a1e8c41f1002 0x20041e5803f062a) (w 0xc561e8875b083e 0xc440da813d0fe9 0xf2c01f86f112da 0x1d6c3ce841f1002)) (q (w 0x19a41e881fd0fae 0x76a09ec3150e42 0x1bc41d683db1302 0x32c40483cb007e) (w 0xb84224841f1002 0x6d41788442836b 0xfc1e8875b027a 0x4f620f88010796)))) (q (q (q (w 0x32c13b89a112bd 0x44a0dac1fd0fae 0x5a437841db827a 0x7f43eb80cb1012) (w 0x6d640081b50f3a 0xbf4170c13d131d 0x6d61e5803f036a 0xbf60c5897b17ad)) (q (w 0xfc17082f90add 0xfa0dac1b50796 0x1f5c06583cb0096 0x1acc297404b83fa) (w 0x340a170c8010952 0x3da17cc7fd03b6 0x8843eb4315862e 0x32c404804b03fa))) (q (q (w 0xffc54882e10de2 0xe6c1d6813d05f2 0xf2c01f81b5061a 0x88440041db83b6) (w 0x12c0ed891b139a 0x7f43eb813d036a 0x12e37880cb1012 0x201a09ec4cd01ed)) (q (w 0x16c00341b58096 0x9c20fec40f03b7 0x456076811503d6 0x32a0f5c4af08a9) (w 0xaac2e140cb93c6 0xb861df82bc8443 0x184170818110cd 0xa4c08c42e18a9a))))))) (q (q (q (q (q (q (w 0x22ac296411985c2 0x17f417081190526 0xb841498b511ca6 0x123419141198bfa) (w 0xd0c28482ef0ae6 0xb8625785fd083a 0xb841c6878b0685 0x6c408c80070bfa)) (q (w 0x4642fe878e8233 0x23fc0138e8a8233 0xa4c08c426584ca 0x21d41db807c8233) (w 0x1f4109880685c3 0x219a177c1810a9a 0xbe60c083f30652 0x22a41a0871b0909))) (q (q (w 0x219c04884110002 0x21d43b4807d076e 0x15ec24b89910a7a 0x133450384910f66) (w 0x2946538191050e 0xd8c26a83db0a9a 0x49c3ec83930baa 0x60444582bd113e)) (q (w 0x1cc17088668647 0x153419183f300e7 0xd7c03942e18302 0x6042a682e10126) (w 0xf3c19e846480e7 0xb7403982f885c3 0x1eca170c18105c2 0xa1c0c88a070946)))) (q (q (q (w 0x1cc41981270fb2 0x29426a83db05ba 0x227c17080931116 0x133407b82bd0302) (w 0x60419e82e1194e 0x644503407386c6 0xbe61e7846485c3 0x2e7a191c2130015)) (q (w 0x1c6c34483298dc2 0x22a419443638e42 0xc06180819a8653 0x99a1dbc29704cd) (w 0xf4615883cb818a 0xdda206c29f0b81 0x7f40cd43018602 0x1b402d888483fb))) (q (q (w 0x1b619682d680b7 0x1076157829b01ed 0x916122829b05ad 0x20ca20fc00f0fb1) (w 0x110e44c888b093e 0x932224c2b701ed 0x1754000444d80e6 0x3b4137400182ca)) (q (w 0x2dc133445586ae 0x76e0ed819a88bf 0x118605b80c503bd 0xad415f829503bd) (w 0xa5613085be83bf 0xeda020c0410559 0x2752156c2bf08c2 0x163c13643b7852e))))) (q (q (q (q (w 0x2dc41d9800a88c3 0x2e445802102e6 0x7841cd81c50861 0xecc39088610cf6) (w 0x9444689ff1246 0x2c0038e3d02f2 0xab413f802101a2 0x604444822d0006)) (q (w 0x75a005c88b03be 0xc005876b0776 0xd0a005c86f1116 0x1b3c1a141df827a) (w 0x16fc156ccef0dea 0x17e41528181082a 0x1f32218c00b1002 0x17e445544698702))) (q (q (w 0x11c612b859688df 0x44c24d85590a4e 0x1c743208171105a 0x27fc00588011246) (w 0x222420a87ad0452 0x10c6218888d0302 0x10c41b683cb008d 0x200425c800b1002)) (q (w 0x8e40b3400b8016 0x1da023c2d105a6 0x2c445423982b6 0xe2402f819a8017) (w 0x10c60ab82d28713 0x208a23dc29b06da 0xdb422f44818536 0x6a401388fe88bf)))) (q (q (q (w 0x121e15289e8890b 0x1226152827313d1 0xd0a110c4030441 0x212c4df85150f1e) (w 0x834168448d8552 0x31bc14982d3152e 0x12765a88342841b 0x222a0fac1f504e1)) (q (w 0x222a106c20d0bf2 0x8344008003004a 0x100c13c840c804b 0x20040af82d2841b) (w 0x134424544a586ae 0xc07b859b04da 0x222c0c08357094a 0xc6c2be8600894b))) (q (q (w 0x19f2252c88b094a 0x57c05982d508aa 0x24409a830085ab 0x76e1ab81da8603) (w 0x76a08ac1150cf9 0x12ce4b884ad85ca 0x129225bc25705a5 0x7043b588610782)) (q (w 0x52c15944c59002 0xe0c13e42b382b6 0x13141c48971095a 0x25c417288010166) (w 0xacc26288010166 0x9ba256c8010166 0x15c35a44c586ae 0xd6449b826d00ee)))))) (q (q (q (q (q (w 0x42c209800706ba 0x76c26280ef01da 0x1f9c007876b004a 0xd5c25284ad0016) (w 0x1dac207816d081e 0x2c3f384ad001e 0xd5c1c4827c80af 0x1dac02b81350736)) (q (w 0x2c3f384ad001e 0x1dc1ab893680af 0x15c076c1550292 0x1f9c256800f0ed6) (w 0xa4416940578016 0x5260af832d0217 0x223414389ff1305 0x55600587e7004a))) (q (q (w 0x12da0b6c1d71115 0xc0c0da81570522 0x1dac44581811112 0x9444682870782) (w 0x2c3f387ad02da 0x10cc01541db80ae 0x161c70680d10a42 0x27fc1cd8491134e)) (q (w 0xa1c0c085991112 0x8940b68025111a 0x3c3b587ad00ae 0x76c430800b0fce) (w 0x11c440041db9116 0xa4403341db83b6 0x76c44540678536 0x42a13ec60103b7)))) (q (q (q (w 0x9f4445815f0afa 0x19040b8830a8217 0x22240aa81bd0e3a 0x22340ed82870302) (w 0x2c3f387ad004a 0x15e445810b00ae 0x12bc0f580730c09 0x8ac023410b8726)) (q (w 0x5c6196859682ab 0xc40084b91115 0x604445416d82da 0x20043a381ed1112) (w 0x223402b816d0f5a 0x205c00587e7004a 0xeec437400b809a 0x222c0b6800b0ed6))) (q (q (w 0x10d430687b08017 0x3ac44c40258016 0x57401088070f66 0x1abc20c40578016) (w 0x5b614088990942 0x8940c384ef0209 0x105401088070f66 0x41600580570fb2)) (q (w 0x7ac67184970691 0xfec0398ca7056e 0x8d41c9845907ee 0x5b419e8225030e) (w 0x1f7c14b830080e7 0x5b419e8073020a 0x105401088070f66 0x8d400580570fb2))))) (q (q (q (q (w 0x24dc22a807680af 0x416201835280e7 0x284a0b6c89b1562 0x21ec41a41db8462) (w 0x1b9c0ed81471066 0x12840c58111192e 0x257c17d41478462 0x115403b80590336)) (q (w 0x44412f8099126e 0x12840ed83570316 0x5b40da82350316 0x2c20a87d902ba) (w 0x9e4082416d80ae 0x41602b816d0f6a 0x18420182e31319 0x51c373889b1562))) (q (q (w 0x51e1128187192e 0x100c0b6c2b10b81 0x1f64010889f04f2 0x70c04c8bb083b7) (w 0x444344866904be 0x134a0e1c225030e 0x70c3738c69062e 0xca433b8d3b038a)) (q (w 0xbec226889b09ca 0x76c08882350806 0x134a0f5c00b030e 0x2b2c03b83170422) (w 0xe541a0842d18d2 0x116422986e70716 0x226c126831b0386 0x76c11a800b113e)))) (q (q (q (w 0x76c0a3820d03d6 0xa444c41478016 0x254c21a84a11136 0x13942c040298016) (w 0x70e0c3889b0386 0xb7c0e1827900e9 0xa40a3803f06ee 0x2c0ae8105046a)) (q (w 0x1d60da805703b6 0x1d43da887b0f65 0x3ac3ec405780ae 0x84c18c807d082a) (w 0x1f203ac1b5073e 0xfa082c00f01d6 0x1d6005807504c6 0x1f6400781050ee5))) (q (q (w 0x1d60da800b00ea 0x100c286816d083d 0x98c3ec414784f2 0x6d40a3807482db) (w 0x98c3f7407580ae 0x84c1fc882e8387 0x8c45341db8016 0xb2a011c19b04d6)) (q (w 0xa5c0118131030a 0x2c2778225030e 0xfc06280910502 0x4143ec807503b6) (w 0x8e0058057036a 0x15c17783cb007d 0x4143ec8023052e 0x8e0da80570016)))))))) (q (q (q (q (q (q (w 0x51c01181d7113d 0x5fa011c057036a 0x1d54007879b098e 0x8e011879d00ae) (w 0xe72020c04104d1 0x1d62328057885a 0x51e07b821b04e9 0x57407580211131)) (q (w 0x327c44c417f8fb2 0xa434286250042 0x2c0c5800902ba 0x6160da80230fb2) (w 0x612004c18b0011 0x6d401f800b02fe 0x12842f4882a82ff 0x616112818707da))) (q (q (w 0x61c1f683911055 0x2a0edc00b082a 0x105411281db023e 0xfc0da80230042) (w 0x15c1b0411f82fe 0x1dc220824a80af 0x76e16c831702a2 0xc4437080e1046d)) (q (w 0x14840ed85b70976 0x139411280d100ae 0x2c01082bd1132 0x840d58833082a) (w 0x6d444f82bd0052 0x47c0bf8021007e 0x10540c2889e8053 0x9e41c789190042)))) (q (q (q (w 0xfc0da80230052 0x14ca014c17f0016 0x16dc10483870d3e 0x7842788aed149a) (w 0x1c6c33d86e114d6 0x1c0476f80f50e42 0x61c1f6839113ce 0x1394250827f044a)) (q (w 0x15c20a875880af 0x1f4109896501d6 0x2c01f82130052 0x1062014c1b50046) (w 0x1f6420a805789f6 0x2262070c4a101d6 0x3843ec815d03ae 0x34406b8146823f))) (q (q (w 0x8420a8ce90736 0x8c00580e1023e 0x1562070c029036a 0xca4381811f8812) (w 0x227c13c885509aa 0x8c40c5811103ae 0x5fe4a881de82bb 0xa4070815d0fb1)) (q (w 0x5760da800b0942 0x100442a817f0f8d 0x8444f839b04f2 0x57601480e102ba) (w 0x8444f82bd1131 0x1f62070c0e102ba 0x107c4b2415d820a 0x190408f417f82ba))))) (q (q (q (q (w 0x8c43b8873f0d32 0x47e27084a10b2e 0x22f427d83991359 0x1dc439f8695126a) (w 0x1284270811f0636 0x33a208fc28302fe 0x10540bf41858636 0x6ae07081b50016)) (q (w 0x1c20edcdbd0905 0x38408f818502b2 0xa401181b50016 0x3dc29081da82b3) (w 0x116c67186dd1172 0x1c40c08159092e 0x38408f81850356 0x8c0da80290016))) (q (q (w 0xd41a3869880e3 0x90c16580370076 0x13942508225030e 0x227a08fc31b19d2) (w 0x9fc08f85970c46 0x2c0bf839f082a 0x1c44b281390052 0x8e01181b501c2)) (q (w 0x2a400780210ea9 0x86011879d01fe 0x1eca014c0df13a9 0x1ca010c0230042) (w 0x2da4492402386ae 0xba43d08613044e 0x189405583c307c2 0xb841a682330f9e)))) (q (q (q (w 0x1a1445884ef050e 0x209a038c191119e 0x1aec03887a7169e 0x22c47438625004a) (w 0x13bc0c888cf0d0a 0xabc08540258016 0x1ce12a81e080e3 0x1852055c1490041)) (q (w 0x64435d80250b12 0x338c45f800b09de 0xa1c36586851162 0x960c0800b0322) (w 0x82070c41d1131 0xbac17e410b82e2 0x14431a86a30db6 0xec01a81e506aa))) (q (q (w 0xca449c8677006e 0x644250822905c2 0x141a01dc4ef050e 0x47e0c584a109c2) (w 0x2343aa4149921e 0x2264120806c82b3 0x5c6010877102ca 0x141c21a849700e1)) (q (w 0x84196800b09de 0x1c46e5817080e3 0x1f644bc811f1132 0x219c3dd87b30016) (w 0x84196810b113e 0x34433e40718156 0x1dc40b2806d023f 0x64a036c10b0042)))))) (q (q (q (w 0x2f5c26b8ab3031a 0xfbc34286251162 0x28c503825f07c6 0x12843ec89790512) (w 0x2a2407087b30016 0x1a14458800b02e3 0x1f6414480a304be 0x8419687ab12f2)) (q (w 0x67c43a417f8f66 0x20cc25f85750a42 0x116c3d98021065a 0xfcc65341858016) (w 0xadc0b3845907fe 0x6141c98579058e 0x13546898241083a 0x97c33f88b902fe))) (q (q (w 0x1f644bc82890146 0x84196806d0f56 0x1ecc038839f0156 0x35a036c10b113e) (w 0x1da4179814706ce 0x59e196816505ae 0x42c05580210ee2 0xa34136417f80da)) (q (w 0x1a144588170830b 0x1ecc1cf87d90822 0x1b40bf800b09de 0x42c0558071113e) (w 0x8419687bb0042 0xdb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8892330557007442681952),(1,1040449),(2,136904566120501),(4,93091014735471041793302557),(5,1867876),(6,1139456889307177005),(7,4362510361),(9,2292174757820739162940198795517965),(10,8052879221495280024446809669836806),(13,1387146622408237061),(16,125357211500640),(17,9664036892),(18,348490520573324106084345635066626743435289),(20,117110136315944),(21,15973728382),(22,76170960558708984983683100),(23,1333122667058069511),(24,13208400238713586335751),(28,1117018615964311593),(29,170159960854641057513042307893185692770310),(30,8560320691627378516131),(31,14228652116),(32,564561413115011055215838601244),(34,8560320691627378655384),(35,1153027620096180268),(37,16711680064),(38,16711688345),(42,136902151151769),(43,37783101295547711014412329),(44,79724055724060),(45,869272251974123548),(46,136903425654868),(47,112709404557340),(48,13422690376),(49,1157562007659970644),(50,309519165776233357734404456468),(51,1085473623337058332),(52,140750441619484),(53,1823983139865886726),(54,138553766953056),(57,742822358226791533087358746652),(58,140751716466784),(59,11678236816),(61,2804112281281264459785),(62,10201464856),(64,1031445275242340485),(65,16980582553),(66,34154847867463557793947673),(67,132506923606118),(68,14227439644),(70,1121506821087109222),(71,12885942312),(72,121510329843740),(73,132507057823962),(74,1085495068914786509),(78,954873078675570713),(80,126035128763685774618370054),(82,132507057733676),(84,16711581748),(88,140750441619500),(89,106115556016156),(90,905311496300183580),(91,99516071190556),(92,139101173710892),(93,99516071190630),(94,8855504625602877325376),(96,99515802624028),(97,117107988668444),(98,117110136283164),(100,810731505810702365),(101,139104932823104),(102,1153060609002741948),(103,954862087049347101),(105,140753663025278),(107,119857371897885),(109,4686036006804967432252),(111,12685058088),(112,1116998818916597862),(113,974901),(117,4612194980714980483113),(118,88520954052636),(119,14698111004),(120,117108861247637),(121,7084274890715557535773),(122,14020088501504192290861),(123,17181819006),(124,130852286611553),(127,1482792),(128,15975348777931403272233),(129,88521089064988),(130,5608373203890824716329),(131,85222151528476),(132,38388006895661207014055961),(134,16644636769),(135,6936696432327499284508),(136,4362575925),(137,16711753830),(138,66498041368791103958253596),(139,8117414153834476961820),(140,139104395731046),(143,106114751602732),(146,9445872497405521985580),(147,132504104640608),(149,12952854572),(150,917511),(151,11806425149670294986793),(153,1603340847951945795),(154,117108257234972),(158,140753395081342),(160,563007134804385837),(162,15705219276),(163,140747824152621),(164,594249001515470633158874308637),(165,106113677910044),(166,131945757810733),(167,2292093042594217275201951136686100),(168,95668317397088),(169,106113677910112),(170,140750441152556),(171,106113677860892),(172,9187383878342175686680),(173,106113677795356),(174,6641512482405054160937),(175,106113677393948),(176,7121163875262073905205),(177,9150666054228248273077),(178,106113677860960),(179,7121132332470549979165),(180,4612194980714644938793),(181,1044961022262403116),(182,117101478379548),(183,13577312605488040747049),(186,7859218305040390496358),(187,13577312600538829135913),(189,132506990714982),(190,13134568226422339739683),(192,2040049),(194,12953493674),(196,1139547061073166380),(199,122610177482849),(202,1139539363417030740),(203,117110941851692),(204,125905155678252),(205,8117414157133011845148),(206,12953493548),(208,2398315446753187594260),(210,810738653508698157),(211,309519165702428369789299007513),(212,1026911435622481965),(214,16644735049),(216,1335398),(217,1433702),(218,1572928),(219,37782769240638636752740393),(220,115154796441196757818646569),(222,38388006967746290453422121),(224,106113140097052),(225,9298118348043454873628),(227,309521885785522502704942096409),(229,11745452076),(230,11476951084),(231,1071986469458173996),(232,15771983916),(233,507580806205859733602679439364),(234,139104060407989),(235,16711139424),(236,1053937981189210157),(238,132499607699552),(243,138546787393621),(244,11879530540),(246,2535581004224223687571136349184006),(247,11806425149669153939481),(248,170159960753229009494783978295297004830748),(249,130304812867628),(250,1067456476115738668),(251,4686036000205548462125),(252,11363433064927097757721),(253,12953403420),(254,8117414157133011058716),(255,8707709976289286914092),(256,37783101309060161714225200),(257,4612172460517820334109),(258,34156213151735781605613604),(263,8376949637234073241966196017143814),(265,5704785945),(266,567642165837544081752308896625941587107846),(269,16040419373),(272,9445872506200340037660),(277,12953559084),(281,13134563722822712401956),(284,869290396399943708),(285,132503030710316),(286,132504103944220),(287,11363649242107862163485),(288,132504104607788),(290,1085473623806976126),(291,131954281685037),(292,1080961229026099245),(296,109961364119624),(299,141303955857534),(302,1031441426146418732),(304,141304224751742),(306,76472380379410642473517085),(313,141304224292990),(316,141304223744096),(317,1139527817471950892),(327,141304224686206),(328,12953559068),(330,1139547610761625726),(331,12685058076),(333,141303418986622),(334,38085258972482821205352482),(335,16980090908),(336,1031444174589943852),(337,16711024680),(339,14698381340),(340,139101174472748),(341,139101174472732),(342,5192923328738999991445114626416685),(343,132507191197798),(345,869298092980404252),(346,14295670828),(348,89464348029142593159110664),(350,16980516960),(352,170159960996667451710863362789858150441020),(353,1032479775865131533801154125830),(354,8744810659159509377172),(356,9298154428527721324573),(358,917544),(362,1153027613921738780),(366,16644571263),(368,309517654655852345188011122733),(370,117108861214748),(373,11953868503918762827780),(374,1053962173867958469),(377,131953274904621),(379,122610244640894),(380,140752321208446),(383,9297974253752610160668),(386,15495773989154304360528),(388,179226167279687),(390,1638599),(391,1153060605781024812),(392,1630311),(394,140753259970662),(395,131407411134566),(396,1135023667216056444),(397,141303955308640),(398,1062975419630788652),(399,1117018610058403901),(400,41210692800998099160067537519581143065),(401,14227611673),(403,1736892),(404,127243427479589532511674404),(406,141300197212256),(408,76467251603519573124653077),(409,4648863258642112184326),(410,1824016129241743426),(411,1117023015085490220),(412,309515538777264968922904731673),(415,1783450743219552262),(416,122606217838688),(417,15705260236),(418,117110941851676),(421,37782916828106973583417380),(423,59156893052108737706391653046831841286),(427,12683935772),(431,132506520821961),(432,140753462083710),(433,115154169283443240764612644),(434,8855252375090376745045),(435,140752186228832),(436,1540121),(437,1062975420436652134),(438,106115557138460),(439,309516445692999615979092025385),(440,1783483732595408962),(441,106113140572204),(442,108203214796077944535564329),(443,959374483037880348),(444,10920981455572109205545),(446,117108727029862),(449,121510733455388),(451,12396644407632368042000),(452,64382863906313925277614108),(453,114912724066400),(457,132505178546272),(458,114912455172192),(464,1337638916706893884),(465,125906229338245),(472,16644243541),(474,139103053766684),(475,117110136315932),(483,139100904849436),(484,139103053717532),(485,117110606307356),(486,15237560095721850101786),(488,139102516584476),(489,14832853180),(491,14966546529),(494,15237582615369187237914),(501,9298240007368016109613),(504,1139543209829376153),(506,139103053766752),(510,16644735128),(511,121510330736736),(514,742840495250248424434988064804),(515,1736765),(518,140754468700188),(519,10939105308),(520,11364005052866367823897),(522,1482796),(523,8892321545959896825952),(525,9298154428528259072029),(526,132504104190054),(528,14093884494345342296155),(531,1878069769794920477),(532,684593326338572312),(533,141304224292960),(534,122610244370528),(535,140745072566375),(536,1153027620096647196),(537,122610177523809),(538,125357748199465),(539,38388006967718801656021012),(540,16980287532),(542,943348697831747054072993980513),(543,2576168112700828914875934930903133),(545,1117024664285675625),(547,917571),(548,140753663516798),(549,7858997604460198592536),(551,1058471820808724524),(552,1121506821086691424),(554,10670669852),(555,9482761497348356440161),(556,1153042464845856864),(559,106115020038172),(560,15906340909),(561,12953403436),(562,17181687934),(564,2292179711696774707165239630397465),(567,1139547610761666741),(568,16711688318),(570,517249968956024154060773432978161497382916),(573,8892199937772157386780),(574,122610378850401),(575,309519165702428374188687728676),(576,1085473625216327806),(578,76472970675217151814811693),(579,140754468479157),(580,139101174407294),(581,16040927334),(582,140754468479020),(583,130857454583910),(586,9445872502353728020576),(588,8892321545959897243744),(590,9445872505102171472060),(595,132506789388390),(596,136904835899494),(597,128108474212454),(600,136904835670118),(601,8117526762517663416348),(604,16711688288),(606,14295769269),(608,1117024664621219943),(609,9150666055327692685414),(616,131957435752551),(619,13134590746069945851940),(629,11806425149670160572433),(632,7221280614359363798183568682098724),(639,130307900350508),(640,139104127639596),(641,1139543212245155942),(645,4648863258642313510918),(646,16979787800),(648,139104127590444),(649,130307497500716),(650,139104127393836),(653,8855504637150434525229),(664,1736859),(696,1157561456628990048),(702,141303955857504),(703,15704875053),(705,106113140523052),(718,139104932921537),(731,13134590743870720811049),(739,990909029500231842),(743,12953264172),(744,14093884496544902397999),(745,940942028867007175288410570788),(756,126035128849273411609141289),(757,96718677692073662367473689),(769,117110941622374),(772,1139541012483276844),(776,29318849441099861742297108),(779,14647012050793696116740),(781,1806001730732261442),(782,1841997538375368710),(783,123615100264523036400721926),(784,1837526928123854914),(785,1153060607123431520),(786,3481897),(787,117110136283238),(788,869278850655256672),(793,1769972933713297474),(795,3350797),(797,262470491963644309505084358662),(799,16071121430116748203496132156930116874767555403600452170858500),(800,3481969),(802,8892362084954620371142),(803,12953493668),(805,3449113),(806,7708078258234492957876059268947974),(807,14020088513050473963580),(810,126034686127415640768028717),(811,3514653),(812,3547421),(815,1062975420436586540),(818,3449129),(820,3547433),(821,3186987),(825,2150143414885924223422826126000132),(826,3416365),(828,3481901),(829,3547437),(830,106114751643692),(836,3547445),(846,3547457),(848,207996898847158477818741964804),(849,3252549),(863,3318097),(864,107599010086637867270250537),(866,3449173),(867,1391662868097171476),(873,1031441426414854188),(874,10604380262),(875,1080989263283986472),(876,3514721),(880,3449189),(881,110511187370086),(882,905311496300560486),(886,105559626350617),(889,72845197015620544632070284),(890,1080994217999425581),(891,106113610752044),(894,107598567396306943423619108),(899,1139540462392582240),(901,69956870540146216128191507422349918228),(902,85838345315541998721253396),(903,16980123818),(908,14967062625),(913,3137845),(921,34155881083301064517951517),(939,1139527816666644576),(948,132504104411232),(950,11843372707403534802973),(956,139102516682848),(975,11806353092075317469213),(991,1783494180170465346),(992,4649079440770074804230),(1000,34155881083305462564462617),(1004,1474612),(1007,17181605972),(1009,140754468831276),(1010,5050896935448057525483227922989101),(1019,1153060608667132000),(1020,1540199),(1025,1031441426146426982),(1042,14020088508101261893661),(1053,11806425167262682415121),(1056,140750441848992),(1057,139104060407852),(1059,2535603291982036199550387625500713),(1063,139104932601965),(1065,38387564223370526038818852),(1066,1153060608667197536),(1069,1053963823134769180),(1086,1062975419631042662),(1091,10268835942),(1108,3449141),(1109,1153060608667033781),(1111,99515734949916),(1112,3481957),(1114,37178453918299658996064292),(1116,3383655),(1117,2941285),(1118,3416445),(1119,140754200109158),(1124,11363649245956354228265),(1128,126035128849273408454991901),(1132,1157564209166483480),(1133,16980123751),(1135,1139547061073256666),(1138,15369412773),(1143,3383679),(1145,139102516584601),(1146,131948912320597),(1148,2039913),(1149,15369412756),(1150,125908377051289),(1151,139101174407316),(1152,131954348261472),(1153,12617949337),(1155,16980582593),(1158,37782916774043986845630496),(1159,131948912222272),(1160,16980123829),(1162,136897520074816),(1164,131955623895152),(1166,1581237),(1168,309521885859327508242703425577),(1169,14020088508101597437981),(1171,12885819456),(1172,16711983305),(1173,1400935),(1177,139101174407332),(1178,3416421),(1183,309521886043610277204814233612),(1184,1117014211944939548),(1185,9335174027361385979948),(1187,703177749932507119473033191436),(1189,14020097521898190503981),(1190,132506922565676),(1193,131956697014375),(1195,9482747960153409650752),(1199,15772123180),(1202,10201563160),(1203,1121524407165583400),(1204,111225861386506744800010320),(1206,15369281580),(1209,1711436584052031539),(1211,309514329408723493776458547220),(1214,11806353092075653038109),(1215,37178306330818128495681572),(1217,1711437685778645052),(1219,111225344855152483302383633),(1220,107599010140683813456879657),(1221,131403519107230),(1223,1081446),(1226,1085496718383685828),(1229,1031441423663276076),(1232,1135012663307706413),(1233,1139536612960788524),(1235,309516445471616162499169460265),(1236,8052879203663402824205443363184646),(1240,111225787599528249327460393),(1241,1711436585126076507),(1247,1153060608599924780),(1248,10921089541962830520356),(1250,4686036000204541804589),(1252,11363433064927097757716),(1253,257511175429753319072771342344),(1257,1062975420436095020),(1259,13208440776058035019846),(1262,96718234970215894344867865),(1263,1139547609687924924),(1264,309517654655852345188011106340),(1267,309519165813086324480763338793),(1272,96718234970215893875105821),(1274,959355791810437265),(1276,14093884498194169839678),(1280,14020097521897922011165),(1286,1044956623343788230),(1296,1711437685778513980),(1297,1031445275242733716),(1313,1387163114612752404),(1317,13208945181965146710114),(1322,10957874945921974403120),(1325,89464347903039054343864345),(1333,742796666782169733297973993489),(1345,107598382910851810972770345),(1353,9924726655810712150020),(1355,106114550341785),(1356,1139539913710731452),(1360,14093884496544566927454),(1363,128657491853352),(1369,10920940906132227260441),(1376,1080992568060772464),(1379,1053962173800874068),(1388,38387564200851426981093421),(1390,594245072691046850945888796688),(1397,14227873832),(1398,13134563722822712401961),(1407,309521886228275893918706802729),(1414,14093884496544365551703),(1417,14056927951404959334448),(1419,1269912),(1427,88520887705732),(1433,72846488485888830138253452),(1439,119859720831134),(1447,89464679944430731848351769),(1448,1153060607526346940),(1463,11806479192865823391789),(1465,1607853793696514108),(1482,10920981453922841788457),(1484,15906726042),(1498,11806353092076122742801),(1502,1711436584387829820),(1507,4685981958111746170921),(1510,140750441807905),(1515,107598382910851808959569961),(1520,983017480915942727563469889542),(1522,16643792981),(1524,1711436585125773363),(1525,14020912673430744506413),(1529,11363649242107258019859),(1535,13221798050),(1538,6510256168),(1542,83569393967128),(1548,13208400243661858463845),(1557,13134590746619634556964),(1558,13134644792563942072356),(1564,1157562001754292288),(1576,314474553079809160784839671856),(1579,37783433377474536360345636),(1584,14093884498194169970782),(1587,106114684551229),(1588,13134590743870720876589),(1591,16980123800),(1597,16643792969),(1598,14631313578),(1604,140754468700341),(1619,136355147104460),(1633,109961364119576),(1636,1139547060871864533),(1643,309521885785355860172880551948),(1645,34155881083312061513310249),(1649,13134644787066249257001),(1655,140754468577468),(1684,107599010140682712871411717),(1688,309517654397525855717827125280),(1691,117110136389781),(1693,90673421260580225223573545),(1694,128657693180092),(1706,16643792921),(1711,11843318657608319369257),(1718,519972560624373217060128007931353023217730),(1737,136353669718103),(1739,12147916861),(1743,136352864411735),(1744,1135017065582436377),(1759,1135006066506440744),(1761,9335169515513272696860),(1763,136353669718041),(1766,16644735001),(1778,16644636697),(1782,1053968221517553861),(1788,11806208970289970487328),(1792,11806208975238309716009),(1798,309521886228302930912586727472),(1801,905319193217540233),(1802,11678195856),(1819,11806479210458210877469),(1827,309521886228262389717431394345),(1829,1085497267938042057),(1830,16644735073),(1832,11363487112521276825641),(1833,139104396091610),(1834,38387564200851425169113133),(1866,1134990677303369813),(1867,1116992224263053340),(1878,13134568225872583958569),(1893,13208400242012188368963),(1894,136346489118793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481618 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c16881531315 0x33bc266851a80e3 0x21441940ab8b7e 0x2163d988990fb2) (w 0x84196807101ed 0x116c4a9846680e3 0xa4c038410b8016 0x15a010c06d0042)) (q (w 0x23d202bc4150942 0x164379406d8302 0x16622a80230476 0x87c11786570c7d) (w 0x1a1c34a82e705d2 0x2421389770342 0x16409f8071815e 0xf94082806d1132))) (q (q (w 0x4441df80610316 0x3d202cc0eb025a 0x79c1f280590372 0x6d401f80210016) (w 0x24640c08be480b3 0x2dc020405780ae 0x16dc373869d0f3e 0x246466d88350226)) (q (w 0x15c18c889f0302 0x1643ec8415044a 0x6d401f80210016 0x16660280208083) (w 0x2462020c03f0082 0x1b629082af02de 0x25a082c2090539 0x34c204bc0771c26)))) (q (q (q (w 0x3b20a9c22509de 0x62c075812d00e2 0xf943ec815d0222 0xfc02b813102a6) (w 0x15c0f3802080af 0x10401f80210016 0x10601f8059036a 0x103c07689f50045)) (q (w 0x14c4a38adc8047 0x2ed471b821f0022 0x189434b81bb037e 0x22a44bf86370cae) (w 0x16c431086870d0a 0x5040758bbd0c9a 0x62c1a584ed09b6 0x4609f83e90222))) (q (q (w 0x1a2437083b9069d 0x8c00887210e36 0x166443984910282 0x62c088839f0302) (w 0x3bc653401181d6 0x257c011c26f0712 0x14e09a835701da 0x19e4454871d17d5)) (q (w 0x9d40e28d3b0cee 0x125c157802b07ae 0x84005814109de 0x3f400c847480af) (w 0x87c31d81210e1a 0x1a5c5da8e3712fa 0x1a1c454897f0cae 0xfa45de864d0b62))))) (q (q (q (q (w 0xd2c27684db027e 0xf3200cc1110316 0xcfc1b881210246 0x23245f0821f0b0e) (w 0x1a245da8e3712fa 0x6438a87210d3a 0x4441a584db09da 0x1da00cc3e90316)) (q (w 0xe34653839705ee 0x9d40f981cb0aee 0xac1eb826f03d2 0x10d424b894d055e) (w 0x15c02980190922 0x111c01080111132 0x1f6400580eb025a 0x6d4020800b02ba))) (q (q (w 0x6638d89228023 0x71413a83d901ad 0x3d4390867b03c2 0x13bc112829707d2) (w 0x21d40c0887280af 0x2c02b841480b3 0x365c13380d10042 0x2fc1348179036a)) (q (w 0x10a202bc0110082 0x44c75686e10032 0x61c277847f0ebe 0xe7c20a877100fa) (w 0x2c008805704a6 0x460da80410042 0x661ab895f0059 0xb61188d5f12f9)))) (q (q (q (w 0x5bc02bc1370f81 0x1c0c5da812f0596 0x6427283290d2e 0x226c2508231005a) (w 0x1dcc3a7889f0302 0x843f7818b0222 0x1bc0ec40198016 0xb2407980d70676)) (q (w 0x7c1d680e50736 0xedc0b981a917fe 0x8420a80d104d2 0x1040da8019017e) (w 0x2a9a008c0110ee6 0x4d44af80ed0712 0x443aa839b06ae 0x1c6401540198082))) (q (q (w 0x1e8408982050a42 0xe6c00c819108fe 0x1e6c0da80210016 0x1ed43d980410546) (w 0x30644b340198022 0x48c16083810aa6 0x80c71b82230666 0x1a7438a88b901c6)) (q (w 0x12444c387350e42 0xfa42da871d0c82 0x60436b85990546 0x843da8dbf0f36) (w 0x6d43d980190016 0x443aa80290022 0x1bb401040118082 0x3c0b640198022)))))) (q (q (q (q (q (w 0xbaa00fc213007e 0x79436086a3002e 0xf9c33a89350f7e 0x161448684470d2a) (w 0xa040d385eb0672 0x71c112818709de 0x50c109800b003e 0x5e00880190042)) (q (w 0xfc00782b50fb1 0x13bc101401f8426 0x6400b801f044a 0x5e00880210016) (w 0x35418c800f0385 0x2a4c02840199012 0x24d40f2846d09e2 0x1a5401b80350cea))) (q (q (w 0x99c13b89dd1396 0x226c25084e508d2 0x3140a182130302 0x61c112800f0fde) (w 0xc640058019113e 0x44404802101aa 0xad43f74019802e 0x202406a8319001e)) (q (w 0x227a00fc0170022 0x1ccc014c89b0302 0x5c4048019003e 0x1e6a00bc0210016) (w 0x663ce800f01fe 0x1822008c011002e 0xf1c2df85c1076a 0x9841478898802f)))) (q (q (q (w 0xed42cb8188803f 0xd61e385bf0b82 0x4bc16580570ab1 0xca434b87031076) (w 0x1f640c5811109aa 0xde3a682310942 0x98401b8dc30b89 0x2c01083c7006a)) (q (w 0xd400f8016806b 0x21d200bc1b50022 0xecc4f8801f0b2e 0x5c00488a90d2e) (w 0x44010800b0fb2 0xfa004c415036a 0x2600880090872 0x1ec15c86550cc5))) (q (q (w 0x79409b837f0416 0x3804165817702de 0xca434b87030cee 0x61c11284a109ca) (w 0x2ac07b40178222 0x7c72985bb006b 0xdc14f85be806f 0x2400b801f076a)) (q (w 0x440058021036a 0x2400b801f081a 0x440058021036a 0x2bc30840178fb2) (w 0x1061cd8e52806f 0x1042de84491991 0x1f400f80831132 0x1f6401b803f005a))))) (q (q (q (q (w 0x4400b80210016 0x119200bc1b50012 0x1434068802d88fa 0x1192020c0210022) (w 0x16f437a8057831e 0x44286854d0082 0x240a020c0210012 0x1bd40ea406f8b72)) (q (w 0x104037854d073a 0x44004850d002e 0x4400b850d11e6 0x322401680208083) (w 0x7c03e801701a2 0x33200bc0110082 0x622016c8990532 0xf443ec40418736))) (q (q (w 0x6d4109803f001e 0x4400580090e66 0x2600b81b50042 0x7c016801f0b2d) (w 0x84c3ec803f0012 0x5c00881b5001e 0x4404187548013 0x2400c80090f66)) (q (w 0x4623888988013 0xaac169401780ce 0x50444d401984e6 0x5e00b8008803f) (w 0x792016c04d0f65 0x8044d981770026 0x227c114828700ca 0x11c43d98019103a)))) (q (q (q (w 0x1b8433d871b0e06 0x1f640c88c690dce 0x5c24984e502ae 0x4e00480210016) (w 0x34c54b82451c29 0x11c444c80178536 0x3dc2908c188033 0x248c238889f04e6)) (q (w 0x1b7437088b90e36 0x1f64071801918d2 0x24010800b0026 0x15423d88988027) (w 0x12043d840198012 0x338a01fc0130012 0x13bc14583e916e6 0xfc24484811136))) (q (q (w 0x24010800b0032 0xa9415640198026 0x642a682731156 0x22ba01fc0090026) (w 0x1b8438d8923016e 0x61c01f889f185a 0x15415f80210f66 0x2c00c80090026)) (q (w 0x6601680088027 0x394a016c1810069 0xd62df85c1076a 0xb4c16881291315) (w 0xfe14880f708ca 0x60407b82930155 0x1563d9800904ae 0x1ed449182910ff1))))))) (q (q (q (q (q (q (w 0x31a4370871b00aa 0x1f640048021059a 0xd444c40658016 0x7ea033c2ab04e6) (w 0x19c2a680f709a2 0x9cc155802d04e6 0x292c07b402d8012 0x1dc40fc867f1172)) (q (w 0x9cc24b80e308b6 0x22c44278a8280cf 0x116c3b781f90d0a 0x1be0c087d9092e) (w 0x1b9c34481f90a19 0xb4033806f18d2 0x1f6400980090016 0x50444f402d80ca))) (q (q (w 0x60400f4067892e 0x1be12b803e803f 0xfa40db406780ce 0x248c3b94071913e) (w 0x1b84344871b03f2 0x1c400f8c690dce 0x19424b802d00ce 0x24010800b0fb2)) (q (w 0x24ac0c240138026 0x1702009c0130012 0x122c07b402d9282 0x13400440658b2a) (w 0x2403787b280cf 0x3ec073814680e3 0x1c8409d80a30cb2 0x19c1f489230eaa)))) (q (q (q (w 0x1ecc16687b504ae 0x8402a8071050a 0xb202ac7d90012 0x9cc01f402d8b52) (w 0x86c01540718012 0xa9c136802b8866 0xa4420e82cf05e6 0x240ab80130042)) (q (w 0x22641e0803a80f7 0x1d3444f8771083a 0x22fc21a403b903a 0xea041c00b003e) (w 0x84038807b00de 0x2c3ec80130012 0x1c3c004403b80aa 0xca433b81e1038a))) (q (q (w 0x1be27282290942 0x4c00481191132 0xa1402a800b0322 0x382038c7d90076) (w 0x4c00482e10942 0xfa400584ef050a 0x1f64038889f0042 0x172038c03b00aa)) (q (w 0x1c203dc181121e 0x22fc03040ab80ce 0x84037807d078a 0x15400581910026) (w 0x95c3ec803b050a 0x1be05580710012 0x1dcc1e288bf1069 0xa140c883631246))))) (q (q (q (q (w 0x19c04184a109ca 0xec038825700de 0x8400587d900aa 0x2201dc0130012) (w 0xea02ac013083a 0x13444c406781fe 0x2402a801080df 0x95c139889e8023)) (q (w 0xec243800880ab 0x1c4032889e80e3 0x196009800900aa 0x17a4380806d01ed) (w 0xec00987df07ca 0x19400580670942 0x99a036c0110042 0x1b412b81b11d2e))) (q (q (w 0xec004836d0026 0xec004836d0796 0x135c0be81048077 0x19ec370816f03c2) (w 0x2344390871b0e02 0x19401d828b1246 0x13940c380130042 0x44114800b0942)) (q (w 0x9cc187801180ce 0xed456340138012 0x2cc4df8cef0b82 0x2400881c08077) (w 0x841e0850c80cb 0x49417c8ac680cf 0x219c14a85150a02 0x24154827300ce)))) (q (q (q (w 0x2c2009c0130022 0x3a54010406780aa 0x24009806710d2 0x9ec24e40138022) (w 0x2413982a9137e 0x165c44f40678022 0x4c033800900aa 0x1562e787728027)) (q (w 0x2200cc0190ea9 0x240268899002e 0x441b98008802f 0x16d438d86e11312) (w 0x138401083e90512 0x19400b800b0026 0x11c43b840178fb2 0x5e00c8009002e))) (q (q (w 0x6645e89350ba5 0x9c2032c3831581 0x2cc1b440678206 0x1b600b80110012) (w 0x3ec073822b04dd 0x16d4390865900e3 0x4ec1f482cd09c2 0x1c2041c0a30512)) (q (w 0x62c12f86870cae 0x2c00480110106 0xa2401083e90276 0x5c03680a30026) (w 0x2600884150fb2 0x462fe82ab0069 0x2262009c05d10cd 0xc49380290022)))))) (q (q (q (q (q (w 0x10c463740118012 0x249c01482ab1872 0x4600880090006 0x226443385fd0199) (w 0x22645f2823c802f 0x860048003124e 0x1f4490808d00c1 0x2c1e083e5077e)) (q (w 0x242cf8003124e 0x1a403e4035850e 0xd42be839f004a 0x843ec82cd0022) (w 0x860048003124e 0x219c09a81570dc9 0x249c0ab837c804b 0x1b8467188670006))) (q (q (w 0xa1c004894b0e36 0x8640e440358016 0xcbc1a881e503c6 0x93c00d84a30d42) (w 0x27140fb81410cde 0xd403e8bf3002a 0x252c39086890cf6 0x64409684470012)) (q (w 0xb34143800b09de 0x5601087d90022 0x2c2d488f9003d 0x463ec8011002a) (w 0x1ec44c8be50579 0xa40048003073e 0x249c1498016802b 0x5401480090006)))) (q (q (q (w 0x560048003122a 0x1a240fc87690ee1 0x338c49086e707d2 0x2c1428003124e) (w 0x5e44c80090b3e 0x28043908689047d 0xcaa00dc0090016 0x10d4021839705be)) (q (w 0x2784443846b0922 0x7e43b8801b0b12 0x1c8438d86890dc2 0x6440048a0107d2) (w 0x226400584ef050a 0xb343b4801b802e 0x22643ec8011002a 0x7e0048003124e))) (q (q (w 0x105c03084351565 0x189438d85b307b6 0x1f420886851152 0xb3400b801b003e) (w 0x64400189271132 0x13bc3ec8011050a 0x2400a859f0016 0x6e0268926802f)) (q (w 0x6c03e81090971 0x6440088015002e 0x2c00189270fb2 0x117c49340118012) (w 0x5600880090006 0xc49383f10021 0x31ec03040178012 0x24845f2886702ea))))) (q (q (q (q (w 0x167c14583e90f66 0x60400a80170052 0xc49380110016 0xc493806f0012) (w 0x6046aa40158012 0x246200bc01500fa 0xc493836d0796 0x6e00880170012)) (q (w 0xa9423780bd0fbd 0x226401483651872 0x2400189270022 0xf14030401f802e) (w 0xa2c1f489210226 0x1ec400d801f0b3e 0x5403e80171132 0x2200ac0090016))) (q (q (w 0x54093818105ba 0x24040da40118022 0x4400a80090006 0x16942128aa08023) (w 0x1a9c35586330c3a 0xa4403182d0802b 0x5418487b30766 0x275c0188ecb0842)) (q (w 0x85c10e88b911de 0x39541c2837f0dba 0x2b64293845b1856 0x4400181b509ca) (w 0x1f640c880e30012 0x5643d940178016 0x7e25084930037 0x440058bc7002d)))) (q (q (q (w 0x23472640178012 0xc4c005801f002e 0x440048003036a 0x7e1e0801792ca) (w 0x7c03187e50b29 0x4400580171b8e 0x23643b940178012 0x23fc0d88e96803f)) (q (w 0x5c44f80ff178e 0x440048003036a 0x6c417f40218016 0x2f1c258859d04ce) (w 0x8407f800b06da 0xc0da8011002e 0xe7c01240178012 0x96061898e8043))) (q (q (w 0x1240128b17022d 0x84194867703ca 0x1ecc11484a1178e 0x227c4a082ab001a) (w 0x4400181b509ca 0x64400b839f0012 0xb42010c00b0fb2 0xc241dd8291003e)) (q (w 0x275c7658421002a 0x1b7445c88ef0062 0xe141bf8217043a 0x116c2498e5518d2) (w 0x2c0898ad90a4e 0x1f6407180110626 0xc0da8021009a 0x6d400b83450012)))))))) (q (q (q (q (q (q (q (w 0x88200bc0090006 0x6d4155842b08c2 0x5c44f80090006 0xc0da80170972) (w 0xa1c0b440178012 0x7c1e587d8803f 0x3934010c7b30522 0x5c0058003036a)) (q (w 0x6a01ac0110012 0xa1c62b87a70782 0xc0da87d90322 0x44004859f0016) (w 0x2a00dc01701fe 0x6a200fc011003e 0x191c06080438362 0x2f1c00f87d9115e))) (q (q (w 0xc0da800b0036 0x6e0088009002e 0x6441438c570225 0x7c1a287d8803f) (w 0xc0da80350036 0x2400b859f0016 0x19ac318401b8022 0x14ac03f80510392)) (q (w 0x5bc49f81e109e2 0x34a40be8aed1362 0x19043d982290942 0x1c6c38e867b0dc2) (w 0x644143864f0e42 0x167c00584e50fb2 0x7e0048011002e 0x9240458b17021d)))) (q (q (q (w 0x6c40d982cf1d2e 0xdb43d98bc708be 0x15340058867003e 0x6d400d815f0022) (w 0x2c01080090006 0xc0da8011002e 0x315c45f401f8012 0x3fc3ec8191050e)) (q (w 0x845e384508043 0x167c00d801f0afa 0x6d4008800b002e 0x1c2a00bc0090006) (w 0x19dc202401b9152 0x139443380af0036 0x227c0048003036a 0x1ecc114800b030e))) (q (q (w 0x5c3ec82850022 0x5dc1bf86a0803f 0x5f45eb80ad013e 0x19d4370801b0e02) (w 0x9b40e281e10cee 0xc0da84e50526 0x8a40c3889f0012 0xa1400580110942)) (q (w 0x1ecc3ec801f073e 0x1de418980170e9a 0x2400181b5003e 0x2ec132401b913e) (w 0x5c272885311fe 0x1ecc114800b030e 0x227c00d82a50022 0x7e0048003036a))))) (q (q (q (q (w 0x1ecc010cbc70015 0x23fa01ac0090022 0x6c00f80350c4e 0x2400181b5113e) (w 0x3a41ee83868037 0x185c35f806b066a 0x14ac0e4866f0ce2 0x5bc0f084f10466)) (q (w 0x2bfc5358d2902fa 0x1ecc0c382290942 0x207418984e510ce 0x1c8433d87150e9a) (w 0x1c74320871b0dc2 0x2c00b828b0c9e 0x6c004859f0022 0x14ac0278672803f))) (q (q (w 0x784576846d09e2 0x12840be816f19ae 0xe7c3d981870452 0x19ec3708641003e) (w 0x193c390871b0e3a 0x2400d859f0516 0xc4c005801109ca 0x22d4586401b802e)) (q (w 0x3b2c21080150612 0x22e4477803113ae 0x1b741c2837f043a 0xa146348ad91caa) (w 0xc4c27287d90322 0x124c22d8527002e 0x24008858d0016 0x12e400d811301fe)))) (q (q (q (w 0x6c0048003036a 0x240108010802b 0x5c089801a802f 0x6b44194015802a) (w 0xaac0164017802a 0x1de400a810c8037 0xc0da8017113e 0x1484261401f8012)) (q (w 0x1534221828718a2 0x1ecc1148bc7002a 0x7c00880090016 0x7c25e87d8803f) (w 0x2400181b5002e 0xc0da8907002f 0x50200fc7b50012 0x4400a87a1093e))) (q (q (w 0x3fc005801f0fb2 0x255c2cb8016803f 0x2400b80150006 0xb600683288043) (w 0x336c0bb88690e06 0x61c27280210702 0x7c00587d90942 0x139401640318022)) (q (w 0x4400584a1030e 0xb43e88772805b 0x841c081770e06 0x1f64018839f009a) (w 0x5c00181b50016 0x860048011003e 0x214c49981b10909 0x61c00a84e5106a)))))) (q (q (q (q (q (w 0x4400f82290016 0x2400181b50042 0x61c52d850c802b 0x6d402684a10452) (w 0x1c2433480170006 0x44004838102ee 0x1dca010c00b003e 0x1c24334802114b6)) (q (w 0x13400a838102ee 0x5c0048003036a 0x7c2508229030e 0x5c25c80110016) (w 0x560048003036a 0x7c25081410fb1 0x5600880150016 0xa3413380270085))) (q (q (w 0x440058bc70c8e 0x2400181b5003e 0x12e43d94011802a 0x5e1c48144802b) (w 0x23a00fc0030369 0x1d5a00ac009002a 0x12e4010c89f0552 0x540b4802d8022)) (q (w 0x15f42b840158016 0xb414480148063 0x540188154802b 0x5600881970fb2) (w 0x4405980910965 0x2400f801502be 0xb64df8342802b 0x11a018c06703fd)))) (q (q (q (w 0x4411583b10afa 0xd60048003036a 0x10e65381d108c5 0x96a023c0b30229) (w 0x1c6c34486e10dfa 0x2c27085ad0e42 0x6d2027c0090b3e 0xd400480030b06)) (q (w 0xa2416a40358022 0x6d42be800b02d2 0x4420a80a90006 0xd4433805d0012) (w 0xd400a87a7002a 0x4944df819480a3 0x219c2be805110d2 0x5400181b5006a))) (q (q (w 0x2f9400ac0110012 0xe7c5758014806b 0x17600881c080a3 0x2400180350096) (w 0x240018149181a 0x10540548181002a 0x2c0288011006a 0x6d2028c0150782)) (q (w 0x144004800300aa 0xc3c28640518022 0x6d400880510bf2 0xf0401a80090006) (w 0x18c01d4035802a 0x16a401a801110ce 0x1461b987648077 0x1560a5815b0da9))))) (q (q (q (q (w 0x2cc4af82b3002d 0x1d94008844b0022 0x7f200bc03500ba 0xe24032405d8022) (w 0x1760c0801100ba 0x19f403b81cb0061 0xc6059814b02b6 0x11c17281cd03fd)) (q (w 0x2cc02d80310336 0xf144b3859880b7 0x1ecc032c015002e 0x124c293843e80cf) (w 0x38c004859f00ce 0x4400a84150152 0x2c3d982a309c2 0x16b421e806480cf))) (q (q (w 0x1ecc15184e100ce 0x54004859f0016 0x24211805880cb 0x26a44644059802a) (w 0x17c59940678316 0xc840528ca705da 0x5400880091132 0x2c2508013086a)) (q (w 0x1c8c033405f806a 0x136c2d583711ada 0xf7c004859f0016 0x19e071801507ce) (w 0x166444c894d00bd 0x12442508013032e 0x5c01a80110016 0x19a02fc3db00ca)))) (q (q (q (w 0x290a033c12d00b2 0x24d40be84670c3e 0x35b439787270d12 0x38c004862100b2) (w 0x166096800b0316 0x329c17280310711 0x226419081b1014a 0x257c0cb80150012)) (q (w 0x1a608980110166 0x19a40348ab300c1 0x16422e84670dce 0xf7c004859f00ce) (w 0x5c02f801507ce 0x440cb87d90316 0x2e5202cc00b00ca 0x154167406194aa))) (q (q (w 0x10ec0308067842e 0x138402f80110166 0x18600a800b00ca 0xaec08d805502c1) (w 0x1a3403089f90ba2 0xf7c2cf82bf0c36 0x1640b480e307ce 0x1f6403280150012)) (q (w 0x1560058011032e 0x3184370843b0609 0x2402a852509ae 0x62c071805f002a) (w 0x19400881970fb2 0x156005805909c2 0x1a24334802f0429 0x16402a872f0e4e))))))) (q (q (q (q (q (q (w 0x2c0cb87d90316 0xf9c03280170022 0x582017c05f002a 0x11c63340558472) (w 0xd2c0d980550296 0x105405484e10316 0x4400588670026 0x17c0178047806a)) (q (w 0x7fa017c06507b6 0xb940e68271020e 0x2cc44c80230482 0x9402e40238062) (w 0x2cc4af80310046 0xc8405240238022 0x2401180bd0302 0x65c05982bf002a))) (q (q (w 0x3640df40238022 0x128402780190cc6 0x1f640c5802309c2 0x2c00b8011032e) (w 0x2b1a00cc02f00ca 0xf4c4af817d03a6 0x1c6c04d80a70dc2 0x62c2d68047009e)) (q (w 0x2a427084a11c8e 0x219c00983c5082a 0xd401780190e82 0x2c00b80110166) (w 0x19400a80090b3e 0x4405987f88033 0x19c23440198032 0x1c0c10789688047)))) (q (q (q (w 0x9608586dd0dc2 0x2cc02d895f10b5 0x4401a886909aa 0x20d4011802f8032) (w 0x128400a80b30226 0x5c01487b50316 0x21a40cb889f0152 0x2c00880350032)) (q (w 0x5c0178024802f 0x2a43da84a10316 0x227c01481970302 0x2c00c88690e9e) (w 0xd400a80110012 0x3bc0fa8116802f 0x210c207818905ca 0xf2405982bf0196))) (q (q (w 0x5e00880170076 0x6605983c913bd 0x5408983c51019 0x4ca011c04d0eba) (w 0x8c24989d71176 0x111c00c881f09c2 0x5c16d8811103a 0xd400880090016)) (q (w 0x250a00bc009003e 0x7c00885150816 0xf1400a40198012 0x13408987550f42) (w 0x8e004801f0f66 0xaa400c8b510059 0x7c00880198bf2 0xa2406d40258012))))) (q (q (q (q (w 0xa8c01180250f6a 0x1f6400b800b0f66 0x44004801f032e 0x257c13d8d3c8047) (w 0x2400f82a91086 0x42444f80410022 0x8c0c58017002a 0x2400f81970fb2)) (q (w 0x1dc2012c00b0022 0x2400f802506e6 0x4246d040258022 0x8c0c58017002a) (w 0x2400f81970fb2 0x54661800b0022 0x7c0128113009a 0x7c01280190012))) (q (q (w 0x2200cc0110012 0x62c00b80150212 0x4409540238016 0x66004801f0032) (w 0x2400f802300a1 0x1054054801515d6 0x4401a801910ce 0x12c404e87648047)) (q (w 0x21a4031859d061e 0x7c00880150046 0xd400c88670012 0x167c1448c568047) (w 0x62c0048013002e 0x1054054801515d6 0x4401a801910ce 0x1232005c0230016)))) (q (q (q (w 0x219c005886900c6 0x7c01a80110032 0x2e32f80098012 0xb12008c32d06cd) (w 0x129c178836b132a 0x239400440138012 0x5e1788008802b 0x2200cc4790011)) (q (w 0x143c004402388e6 0xa62898008804b 0x22016c2f50011 0x68c004402f896a) (w 0xd623b80088063 0x2201dc4fd0011 0x13dc004404189fe 0x13e54c8008808f))) (q (q (w 0x22028c8df0011 0x37b400440558da6 0x16e4d1800880b3 0x2202ece4b0011) (w 0x204004405f8c8a 0x18e18f800880c3 0x22022c0450011 0x12a4004406582f6)) (q (w 0x1a6150800880cf 0x22035c4a70011 0x200c004406d9446 0x1c6255800880df) (w 0x2203dc87d0011 0x23f4004407d9336 0x206281800880ff 0x22041c3a30011)))))) (q (q (q (q (q (w 0xd7c0044087810e 0x2360b180088117 0x22047c36b0011 0xb14004409b9252) (w 0x27e0cc8008813b 0x22052c16b0011 0xcdc00440a793a6 0x2b628880088157)) (q (w 0x22058c96d0011 0x97400440938126 0x2de47d80088167 0x2201ec03d0011) (w 0xe40044005800a 0x2ee18e80088073 0x2205fc44f0011 0x25400440c1892a))) (q (q (w 0x6c469b80b68013 0x19c2cc40958fb2 0x30e0c18b4e80cf 0x32e3b8800f100d) (w 0x12c002c0050151 0x2a6139848c8097 0x336047839b00a1 0x263a069c09f000d)) (q (w 0x1040a240d5814e 0xd0a014c0d50052 0x1ac004839b010e 0x2e00582dc8013) (w 0x2c020c39b0155 0x19442388988017 0x1ecc01c808f1066 0xde405e4087850e)))) (q (q (q (w 0x19a41cd82910126 0x21c26a89830e42 0x167c16e80030212 0x1ecc0c182870072) (w 0x13a41d080c2810f 0x23c41980651132 0x24a05ec2870f66 0x66a06bc8990736)) (q (w 0x2440af80490522 0x8a404c80a3127e 0x2f426a80d7086e 0x2c1438183010e) (w 0x1ecc16e87710b3e 0x62005c095113e 0x202043c3a70162 0x512040c08d002a))) (q (q (w 0x8201dc0250076 0x53a010c5a9078a 0x84198800d0306 0x46441987d91132) (w 0xc16e80cd1222 0xe7c005850d0f66 0x3240af84588007 0xfac036835b004e)) (q (w 0x2e037808b0686 0x11a2006c04101a9 0x19444c84e90452 0x60c01c808f1066) (w 0x3e45cc40218f66 0x7e4039408d862e 0x2c60c186890cf6 0x1c84491857f03f5))))) (q (q (q (q (w 0x2264114808d0162 0xa1c01084d5083a 0x19d403940218f66 0x13a411480738cc6) (w 0x20cc04288990186 0xa1c129808f00ca 0x30a032c7b30306 0x8a4419808500e6)) (q (w 0x135406b80930016 0x44196831500ca 0x3414381830042 0x227c3d987710196) (w 0x2e001809504a6 0x3613c803b10a9 0x1f641cd80510101 0x941a140218016))) (q (q (w 0x334042801a8077 0x6d408c82730152 0x14340108253001e 0x19c1cf80030016) (w 0xa005c3730007 0x692007c2dd0c06 0xac63e401b804e 0x2c001839b01a2)) (q (w 0x47c001400b801e 0xb5c02c837702ce 0x441968165062a 0x2e00780030016) (w 0xe6c004845700ad 0xe005800f0006 0xc34037801b0025 0xabc03581b1091e)))) (q (q (q (w 0x7c43908be88013 0x460c184e90202 0x44161866306f1 0x227c3d988990072) (w 0x534001874d103a 0x94c4d081b50012 0x3c0058029012a 0x13c01d4003873e)) (q (w 0x3346cf40098b8a 0x9e2005c00310ea 0x2c060870705ba 0x19c001839b00a2) (w 0x2e06f89028007 0x263a007c0250fed 0x27c5ff40138106 0x1c4056802300f6))) (q (q (w 0xc14f83268037 0xc14983268043 0x9605d80d28047 0xa63b880031b99) (w 0x3932015c0030111 0x1c6c4b9403b8006 0x1b1c1d282590d8a 0xb7c01580af07da)) (q (w 0x384c03b83950656 0x1f640d9840701a2 0xa401d8071113e 0x2d2015c00310ce) (w 0x9c01a404f82ca 0xc02780cf005a 0xec371862900e2 0x22a472840278052))))))))) (q (q (q (q (q (q (w 0x78449f86770b0e 0xccc04b82070092 0x60c03b8079072a 0x3440a88225050e) (w 0x1a545b78df9023a 0x226412380a109d2 0x201c0ee81b3044a 0xac01d802705ba)) (q (w 0x219c40e874d0052 0x227c00187d90f66 0x20cc00181ac804f 0x6e00d8027804e) (w 0x219c00d83bf1065 0x9e43f1401b8006 0x2b400d80b905ba 0x8c013401b804e))) (q (q (w 0xdc01080268047 0xc4338023100e 0x6e00d87d90f66 0x16fc2e083f500a1) (w 0x11942168ca68043 0xb7413c800f062a 0x3e013801b0046 0x3c3238031131d)) (q (w 0x84c00987708037 0xc433801b100e 0x1fe4001c067001e 0x19a44e0400f8522) (w 0x4e1bd8721064a 0x6e04880c500d9 0x24c2b183d506c1 0x8e14d805d00be)))) (q (q (q (w 0x15ac2b68bcd0889 0x226402e805f06f6 0x1c7c47786d91542 0x167c51084230e2a) (w 0xc3ec828907d2 0x5c0128018804f 0x4c4f340258082 0x940c189230452)) (q (w 0xe401380231132 0x1ecc14483e9002e 0x21d448e8d930fb2 0x227c0018311001e) (w 0x272402140138136 0xa242d887210d12 0x9604588988047 0x9e41282291625))) (q (q (w 0x2fc14581bd1131 0x74192838b0686 0xe6c00b806d0192 0x1dc200ec0030116) (w 0xffc3ec80230146 0x3c2cf801d07b6 0xc4400987b30736 0x134459f401d8006)) (q (w 0xe6c23280f70682 0x74001832d0116 0x8e07f801d8026 0x94014c28b0379) (w 0x7400785c70166 0x9a012c0030046 0x2264293819d09d2 0x22c007802507b6))))) (q (q (q (q (w 0xc4400e80450922 0x1162011c0030046 0xd0a012c325164e 0x6409e80250716) (w 0x5c0368015018e 0x2da00ac32d0736 0x7401180150752 0xff400180130622)) (q (w 0x41e7841a802b 0x12641c9802f141a 0x1a000c013001e 0x6f405980ab0176) (w 0xe6c04587b31132 0xc4400040198006 0x7600188990003 0x21d41d783750f65))) (q (q (w 0x1c5445c88ef1542 0xfb400e85271442 0x1f64144801910ce 0x54007858d0b3e) (w 0x59c37b40198006 0x64009801d82ca 0x246200cc00f002a 0x6001807f0002)) (q (w 0x400580290339 0x5400c8003001e 0x419688408003 0x4c00a81650032) (w 0x600984b9113e 0x2005c2930041 0x1a000c00311b6 0xe6c02880a700b6)))) (q (q (q (w 0x4086400f802e 0x5600e803e8027 0x663b880011bc9 0x7600182870379) (w 0x6400987691131 0x7600e889e8043 0x160c00e842b0015 0x4c00c87b30042)) (q (w 0x5400c400b8fb2 0x2e009800b065a 0x1d9a000c00104a1 0x600083b9078a) (w 0x600084b90015 0x2474000804d0015 0x6d2005c01f0003 0x32c3ec40138002))) (q (q (w 0x160008013000a 0x26c4144015882a 0x661e283bb1aaa 0x643b8809b1985) (w 0x640eb87708033 0xf6c3b6401d8016 0x6c036889903de 0x21d41de88330116)) (q (w 0x640098005002a 0x6e00c800b03ae 0x8644c808b1bc9 0xdec192803301b9) (w 0x3fc24883111362 0x34dc04c8017007a 0x1a6432086970c96 0xa0411681390596)))))) (q (q (q (q (q (w 0x31401080150026 0x379400180050036 0x7400c800b03ae 0x227c13c8622802b) (w 0x6400a80050016 0x1600c800b03ae 0xc8c3b8831b00e9 0x4c0058019000a)) (q (w 0x174023809c800b 0x1f2005c899021a 0xb343088013813e 0x4d43ec880701e2) (w 0x2e002800b0132 0x14c00240158002 0x161c2178e0c802f 0x153422b89a709d2))) (q (q (w 0x8c424d80630b52 0x660008003100e 0x1ecc00c81ed002d 0x1d3440387d9002a) (w 0x1403f8001103a 0x1403f804a802b 0x400580178002 0x6600b87b28017)) (q (w 0x5444f800f0219 0xa9c004400f802e 0x227c1cf8941053e 0xde2004c017002a) (w 0xe44f886970cca 0x201c005800f0032 0x400b87d90012 0x1a004c00500fe)))) (q (q (q (w 0x1b403084c1014a 0x14001839b002e 0x15942b384588017 0x6bc05281cf02a2) (w 0xe9c00280470012 0x1c02a80690686 0x5c44c8093014e 0x1ecc766836f0736)) (q (w 0x22c4198875060e 0x1f6400b88071132 0x2a003c0010006 0x5c1cd80ab010e) (w 0x1564105850a8017 0x1c0409782cb09d6 0x13a400882c30d2a 0x1ecc01c82310016))) (q (q (w 0x241cf80070a9a 0x44440e874d003e 0x1f6400b889f100e 0x4c07840078002) (w 0xdba005c005000e 0xc1c00587b31d9a 0x2264045883310ea 0x5c44f87d9100e)) (q (w 0x1a2005c0010006 0xe6c33183ab06f2 0x2c3d980390586 0x227c003813501e2) (w 0x5c3ec881d0e9a 0x240064007800a 0x1a000c001003e 0x6002800100fe))))) (w 0x14c2001c92b0005 0x182750002 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h84 h89 h91 h92 h93 h95 h105 h107 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4073,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1127,Z2367,Z3307⟩,⟨⟨(R u7 Z339 7),(R Z4150 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1515,Z2615,Z3564⟩,⟨Z679,(R Z1761 u97 97),Z2788,Z3827⟩,⟨Z873,Z2028,(R u57 Z2920 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4101,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1189,Z2385,Z3328⟩,⟨⟨Z450,(R Z4166 u60 60),Z450,Z450⟩,Z1537,Z2660,Z3632⟩,⟨(R u7 Z719 7),Z1860,Z2806,Z3879⟩,⟨Z909,(R u44 Z2130 44),(R u57 Z3110 57),(R Z3987 u84 84)⟩⟩,⟨⟨⟨Z182,Z4118,Z182,Z182⟩,Z1223,(R u44 Z2448 44),Z3388⟩,⟨Z483,Z1614,(R Z2698 u84 84),Z3696⟩,⟨Z775,(R u101 Z1901 101),Z2843,Z3921⟩,⟨(R (R Z995 u19 19) u28 28),(R u44 Z2236 44),(R (R Z3207 u122 122) u125 125),Z4006⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4134,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1331,(R u57 Z2499 57),Z3508⟩,⟨(R u75 Z577 75),Z1724,Z2764,Z3778⟩,⟨Z801,(R u101 Z1938 101),(R Z2885 u64 64),Z3949⟩,⟨Z1098,Z2335,Z3291,Z4025⟩⟩⟩,⟨⟨⟨⟨Z35,Z4077,Z35,Z35⟩,(R u7 Z1145 7),Z2371,Z3313⟩,⟨⟨(R u71 Z362 71),Z4154,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1519,Z2626,Z3570⟩,⟨Z684,Z1787,Z2793,Z3832⟩,⟨Z878,Z2034,(R u57 Z2927 57),(R Z3972 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4106 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1195,Z2401,Z3339⟩,⟨Z455,Z1541,Z2675,Z3645⟩,⟨(R u71 Z740 71),(R Z1869 u108 108),Z2813,Z3883⟩,⟨(R Z913 u84 84),(R u105 Z2150 105),Z3158,(R (R Z3991 u84 84) u107 107)⟩⟩,⟨⟨⟨Z247,Z4122,Z247,Z247⟩,(R Z1231 u84 84),Z2475,Z3433⟩,⟨(R Z487 u73 73),(R (R Z1631 u28 28) u64 64),(R u37 Z2710 37),Z3715⟩,⟨Z785,(R u37 Z1908 37),Z2856,Z3929⟩,⟨(R (R Z1049 u5 5) u29 29),(R u37 Z2278 37),Z3230,Z4010⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4138,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2565 u58 58),Z3515⟩,⟨Z612,Z1732,Z2768,Z3784⟩,⟨Z806,Z1958,Z2896,Z3953⟩,⟨Z1104,Z2345,Z3295,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4085,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u83 (R u71 Z1167 71) 83),Z2375,Z3317⟩,⟨⟨(R u71 Z367 71),Z4158,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u93 Z1529 93),Z2647,Z3613⟩,⟨Z700,(R (R (R Z1817 u67 67) u97 97) u107 107),Z2797,Z3866⟩,⟨Z882,Z2052,(R u57 Z3013 57),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4110,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1200,Z2424,Z3372⟩,⟨Z460,Z1545,Z2681,Z3665⟩,⟨Z758,(R u37 Z1879 37),Z2829,Z3895⟩,⟨(R u91 (R u83 Z958 83) 91),(R (R Z2196 u11 11) u41 41),(R (R Z3181 u58 58) u64 64),(R Z3995 u84 84)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4126 u60 60),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1245 57),(R Z2483 u108 108),Z3443⟩,⟨(R u91 (R u75 Z525 75) 91),(R (R Z1654 u92 92) u95 95),(R u101 Z2742 101),Z3733⟩,⟨Z791,(R u37 Z1912 37),Z2865,Z3937⟩,⟨(R u93 Z1058 93),(R u105 (R u101 Z2307 101) 105),(R Z3234 u64 64),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4142 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2580,Z3524⟩,⟨(R (R Z647 u69 69) u73 73),Z1752,Z2772,Z3792⟩,⟨Z810,(R u37 (R u7 Z1974 7) 37),Z2903,(R Z3957 u60 60)⟩,⟨Z1109,Z2351,Z3299,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4093,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1183,Z2379,Z3322⟩,⟨⟨Z440,(R Z4162 u60 60),Z440,Z440⟩,(R u93 Z1533 93),Z2653,Z3617⟩,⟨Z704,(R u44 Z1829 44),Z2801,Z3875⟩,⟨Z897,Z2057,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),(R Z3980 u84 84)⟩⟩,⟨⟨⟨Z160,Z4114,Z160,Z160⟩,Z1210,(R u44 Z2436 44),Z3382⟩,⟨Z479,Z1563,Z2690,Z3689⟩,⟨Z770,(R u101 Z1891 101),Z2836,Z3903⟩,⟨(R (R Z991 u19 19) u28 28),(R u44 Z2228 44),Z3200,Z3999⟩⟩,⟨⟨⟨Z287,Z4130,Z287,Z287⟩,(R (R Z1311 u28 28) u58 58),(R Z2487 u108 108),Z3458⟩,⟨(R u44 Z561 44),(R u37 (R u1 Z1666 1) 37),Z2755,Z3762⟩,⟨Z797,(R u101 Z1933 101),(R Z2881 u64 64),Z3942⟩,⟨(R Z1072 u69 69),(R u105 (R u101 Z2320 101) 105),(R (R (R Z3259 u95 95) u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨Z334,(R Z4146 u107 107),Z334,Z334⟩,Z1511,(R (R Z2592 u113 113) u122 122),Z3531⟩,⟨Z674,Z1756,Z2781,Z3820⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),Z2909,Z3961⟩,⟨Z1123,Z2361,Z3303,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4074,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,Z2368,Z3308⟩,⟨⟨(R u7 Z342 7),Z4151,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1516,(R Z2616 u19 19),Z3566⟩,⟨Z680,(R Z1763 u97 97),Z2790,Z3828⟩,⟨Z875,Z2030,(R u57 Z2922 57),Z3969⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4103,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1191,Z2388,Z3333⟩,⟨⟨Z452,Z4167,Z452,Z452⟩,Z1538,Z2663,Z3635⟩,⟨(R u7 Z725 7),(R Z1865 u108 108),Z2807,Z3880⟩,⟨Z910,Z2135,(R u57 Z3111 57),(R Z3988 u84 84)⟩⟩,⟨⟨⟨Z185,Z4119,Z185,Z185⟩,Z1224,Z2450,Z3390⟩,⟨Z484,(R Z1627 u28 28),(R Z2699 u84 84),Z3708⟩,⟨Z777,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2850,(R Z3923 u107 107)⟩,⟨(R Z996 u28 28),(R u44 Z2238 44),(R Z3208 u125 125),Z4007⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4135,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1335 u89 89) u92 92),Z2541,Z3509⟩,⟨Z583,Z1726,Z2765,Z3780⟩,⟨Z802,(R u101 Z1939 101),Z2888,Z3950⟩,⟨Z1101,Z2339,Z3292,(R Z4026 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4078,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1149 7),Z2372,Z3314⟩,⟨⟨(R u71 Z363 71),(R Z4155 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1520,(R u83 Z2627 83),Z3609⟩,⟨Z687,Z1788,Z2794,Z3833⟩,⟨Z879,Z2048,(R (R u57 (R Z2929 u41 41) 57) u58 58),Z3973⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4107,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1196,Z2406,Z3351⟩,⟨Z456,Z1542,Z2676,Z3651⟩,⟨(R u75 (R u71 Z742 71) 75),(R Z1870 u108 108),Z2815,Z3884⟩,⟨(R Z914 u84 84),(R u105 Z2152 105),Z3178,(R Z3992 u84 84)⟩⟩,⟨⟨⟨Z259,Z4123,Z259,Z259⟩,(R Z1233 u84 84),Z2477,Z3434⟩,⟨(R Z488 u73 73),(R (R Z1632 u28 28) u64 64),Z2722,Z3716⟩,⟨Z787,(R u37 Z1909 37),Z2857,Z3931⟩,⟨(R u93 Z1051 93),(R u37 Z2285 37),Z3231,Z4011⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4139,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1339 u89 89) u122 122),(R Z2566 u58 58),Z3517⟩,⟨(R (R Z625 u5 5) u29 29),Z1734,Z2769,Z3786⟩,⟨Z807,(R u37 (R u7 Z1962 7) 37),Z2899,Z3954⟩,⟨Z1105,Z2346,Z3296,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4087 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1171 71),Z2376,Z3318⟩,⟨⟨(R u71 Z368 71),(R Z4159 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u93 Z1530 93),Z2648,Z3614⟩,⟨Z701,Z1818,Z2798,Z3868⟩,⟨Z884,Z2054,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z141,(R Z4111 u60 60),Z141,Z141⟩,Z1201,(R Z2430 u107 107),Z3373⟩,⟨Z462,Z1546,Z2684,Z3666⟩,⟨Z761,(R u37 Z1880 37),Z2832,Z3897⟩,⟨(R u91 (R u83 Z961 83) 91),(R u44 Z2224 44),(R Z3183 u58 58),(R (R Z3996 u60 60) u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4127 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1288,(R Z2484 u108 108),Z3452⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R (R Z1655 u92 92) u95 95),(R (R Z2748 u113 113) u125 125),Z3746⟩,⟨Z794,(R u37 Z1913 37),Z2869,Z3939⟩,⟨(R u93 Z1060 93),(R u101 Z2311 101),(R Z3235 u64 64),Z4015⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4143 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z2588 u113 113) u122 122),Z3525⟩,⟨Z652,Z1753,Z2773,Z3801⟩,⟨(R u83 (R u65 Z840 65) 83),(R u101 (R u71 Z1988 71) 101),Z2906,Z3958⟩,⟨Z1111,Z2356,Z3300,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4095,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1184,Z2380,Z3324⟩,⟨⟨Z443,Z4163,Z443,Z443⟩,(R u93 Z1534 93),Z2654,Z3618⟩,⟨Z705,Z1831,Z2802,Z3876⟩,⟨Z899,(R u121 (R u105 Z2096 105) 121),(R (R (R Z3103 u92 92) u108 108) u123 123),(R Z3981 u84 84)⟩⟩,⟨⟨⟨Z161,Z4115,Z161,Z161⟩,Z1212,Z2437,Z3384⟩,⟨Z480,(R (R Z1574 u27 27) u29 29),(R Z2695 u84 84),Z3690⟩,⟨Z771,(R u101 Z1892 101),Z2837,Z3909⟩,⟨(R (R Z992 u19 19) u28 28),(R u44 Z2230 44),Z3204,Z4002⟩⟩,⟨⟨⟨Z290,Z4131,Z290,Z290⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2490 57),Z3469⟩,⟨(R u44 Z564 44),(R u37 (R u1 Z1672 1) 37),Z2758,Z3763⟩,⟨Z798,(R u101 Z1934 101),Z2882,Z3945⟩,⟨Z1076,Z2329,(R (R (R Z3260 u95 95) u123 123) u125 125),Z4022⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4147,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1512,(R Z2593 u122 122),Z3534⟩,⟨Z675,Z1757,Z2783,Z3823⟩,⟨Z866,Z2011,Z2910,Z3962⟩,⟨Z1124,Z2362,Z3304,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4075,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1139 7),Z2369,Z3309⟩,⟨⟨(R u7 Z343 7),Z4152,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1517,(R Z2618 u19 19),Z3568⟩,⟨Z682,Z1765,Z2791,Z3829⟩,⟨Z876,Z2031,(R u57 Z2923 57),Z3970⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1193,Z2392,Z3335⟩,⟨Z453,Z1539,Z2666,Z3641⟩,⟨(R u71 Z733 71),(R Z1866 u108 108),Z2808,Z3881⟩,⟨(R Z911 u84 84),(R (R Z2142 u41 41) u58 58),(R u57 Z3116 57),(R Z3989 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4120,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,Z1228,(R Z2459 u64 64),Z3395⟩,⟨Z485,(R (R Z1628 u28 28) u64 64),Z2700,Z3710⟩,⟨Z778,Z1905,Z2853,Z3925⟩,⟨Z1023,(R u44 Z2241 44),(R (R Z3209 u122 122) u125 125),Z4008⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4136,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2562 u58 58),Z3510⟩,⟨(R (R Z598 u92 92) u108 108),Z1728,Z2766,Z3782⟩,⟨Z803,(R u101 Z1940 101),Z2890,Z3951⟩,⟨Z1102,Z2341,Z3293,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4079,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u83 (R u71 Z1161 71) 83),Z2373,Z3315⟩,⟨⟨(R u71 Z365 71),Z4156,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u93 Z1527 93),(R u83 Z2639 83),Z3610⟩,⟨Z694,(R (R (R Z1813 u67 67) u97 97) u107 107),Z2795,Z3854⟩,⟨Z880,Z2049,(R u57 Z3010 57),Z3974⟩⟩,⟨⟨⟨Z87,Z4108,Z87,Z87⟩,Z1197,Z2411,Z3352⟩,⟨Z457,Z1543,Z2678,Z3661⟩,⟨(R u71 Z746 71),(R u37 Z1873 37),Z2817,Z3885⟩,⟨(R Z916 u84 84),(R (R Z2169 u108 108) u122 122),(R (R Z3179 u58 58) u64 64),(R Z3993 u84 84)⟩⟩,⟨⟨⟨Z261,Z4124,Z261,Z261⟩,(R Z1234 u84 84),Z2481,Z3437⟩,⟨(R Z489 u73 73),Z1648,(R u101 Z2729 101),Z3722⟩,⟨Z788,(R u37 Z1910 37),Z2859,(R Z3933 u60 60)⟩,⟨(R u93 Z1054 93),(R Z2299 u41 41),(R Z3232 u64 64),Z4012⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4140 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R Z2567 u58 58),Z3519⟩,⟨(R u93 Z628 93),Z1749,Z2770,Z3787⟩,⟨Z808,(R u37 (R u7 Z1971 7) 37),Z2901,Z3955⟩,⟨Z1106,Z2348,Z3297,(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4089,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u83 (R u71 Z1174 71) 83),Z2377,Z3319⟩,⟨⟨(R u71 Z369 71),Z4160,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u93 Z1531 93),Z2650,Z3615⟩,⟨Z702,(R u44 Z1823 44),Z2799,Z3873⟩,⟨Z887,Z2055,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3978⟩⟩,⟨⟨⟨Z155,Z4112,Z155,Z155⟩,Z1202,(R Z2434 u107 107),Z3375⟩,⟨Z477,Z1552,Z2685,Z3668⟩,⟨Z764,(R u37 (R Z1888 u5 5) 37),Z2833,(R Z3899 u84 84)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R u44 Z2225 44),(R (R Z3184 u58 58) u64 64),(R Z3997 u84 84)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4128,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1305,Z2485,Z3454⟩,⟨Z546,(R Z1656 u95 95),Z2753,Z3754⟩,⟨Z795,(R u37 Z1914 37),Z2875,(R Z3940 u84 84)⟩,⟨(R u93 Z1064 93),(R u105 (R u101 Z2313 101) 105),(R Z3236 u64 64),Z4016⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4144 u60 60) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R (R Z2589 u113 113) u122 122),Z3528⟩,⟨Z663,Z1754,Z2776,Z3816⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1997 71) 101),Z2907,Z3959⟩,⟨Z1112,Z2358,Z3301,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4097 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1186,Z2381,Z3325⟩,⟨⟨Z444,Z4164,Z444,Z444⟩,(R u93 Z1535 93),Z2657,Z3619⟩,⟨(R u7 Z713 7),(R u44 Z1833 44),Z2803,Z3877⟩,⟨Z907,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z3984 u84 84)⟩⟩,⟨⟨⟨Z163,(R Z4116 u107 107),Z163,Z163⟩,Z1217,(R u44 Z2440 44),Z3385⟩,⟨Z481,(R (R Z1579 u27 27) u29 29),(R Z2696 u84 84),Z3691⟩,⟨Z772,(R u101 Z1895 101),Z2839,Z3915⟩,⟨(R Z993 u19 19),(R u44 Z2232 44),(R (R Z3205 u122 122) u125 125),Z4003⟩⟩,⟨⟨⟨Z291,(R Z4132 u107 107),Z291,Z291⟩,(R Z1313 u58 58),(R u57 Z2493 57),Z3472⟩,⟨(R (R Z567 u11 11) u28 28),(R u37 (R u1 Z1678 1) 37),Z2760,Z3775⟩,⟨Z799,(R u101 Z1936 101),(R Z2883 u64 64),Z3946⟩,⟨Z1077,Z2330,(R (R Z3262 u95 95) u123 123),Z4023⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4148,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1513,Z2594,Z3545⟩,⟨Z676,Z1758,Z2784,Z3825⟩,⟨Z868,Z2023,Z2911,Z3965⟩,⟨Z1125,Z2365,Z3305,(R Z4071 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R Z4076 u60 60),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,(R u7 Z1143 7),Z2370,Z3310⟩,⟨⟨Z360,Z4153,Z360,Z360⟩,Z1518,(R Z2619 u19 19),Z3569⟩,⟨Z683,Z1773,Z2792,Z3830⟩,⟨Z877,Z2033,(R u57 Z2925 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4105,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1194,Z2394,Z3337⟩,⟨Z454,Z1540,Z2674,Z3644⟩,⟨(R u75 (R u71 Z736 71) 75),(R Z1868 u108 108),Z2811,Z3882⟩,⟨(R Z912 u84 84),(R u105 Z2148 105),(R u57 Z3117 57),(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4121,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R Z1230 u84 84),Z2463,Z3412⟩,⟨Z486,(R (R Z1629 u28 28) u64 64),(R u37 Z2703 37),Z3713⟩,⟨Z780,(R u37 Z1906 37),Z2855,Z3927⟩,⟨(R (R Z1044 u5 5) u29 29),Z2276,Z3211,(R Z4009 u107 107)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4137 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2563 u58 58),Z3512⟩,⟨Z599,Z1729,Z2767,Z3783⟩,⟨Z804,Z1957,Z2891,(R Z3952 u107 107)⟩,⟨Z1103,Z2343,Z3294,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1165 71),Z2374,Z3316⟩,⟨⟨(R u71 Z366 71),Z4157,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u93 Z1528 93),(R (R Z2641 u113 113) u123 123),Z3612⟩,⟨Z699,(R (R Z1814 u67 67) u97 97),Z2796,Z3861⟩,⟨Z881,Z2051,(R u57 Z3011 57),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4109,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1199,Z2418,Z3353⟩,⟨Z459,Z1544,Z2679,Z3663⟩,⟨(R u75 (R u71 Z749 71) 75),(R u37 Z1876 37),Z2824,Z3886⟩,⟨(R u91 (R u83 Z954 83) 91),(R u44 Z2175 44),(R (R Z3180 u58 58) u64 64),(R Z3994 u84 84)⟩⟩,⟨⟨⟨Z264,Z4125,Z264,Z264⟩,(R u57 Z1244 57),(R Z2482 u108 108),Z3439⟩,⟨(R Z491 u73 73),(R (R Z1653 u92 92) u95 95),(R u101 Z2736 101),Z3724⟩,⟨Z790,(R u37 Z1911 37),Z2860,Z3935⟩,⟨Z1056,(R u101 Z2304 101),(R Z3233 u64 64),Z4013⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4141 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z2579,Z3521⟩,⟨(R u93 Z635 93),Z1751,Z2771,Z3789⟩,⟨Z809,(R u37 (R u7 Z1973 7) 37),Z2902,Z3956⟩,⟨Z1107,Z2349,Z3298,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4091,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1182,Z2378,Z3321⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,(R u93 Z1532 93),Z2651,Z3616⟩,⟨Z703,Z1825,Z2800,Z3874⟩,⟨Z895,Z2056,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z3979⟩⟩,⟨⟨⟨Z158,Z4113,Z158,Z158⟩,Z1203,Z2435,Z3380⟩,⟨Z478,Z1562,Z2687,Z3670⟩,⟨Z768,(R u101 Z1889 101),Z2834,Z3901⟩,⟨Z982,(R u44 Z2227 44),Z3199,(R Z3998 u84 84)⟩⟩,⟨⟨⟨Z285,Z4129,Z285,Z285⟩,(R (R Z1310 u28 28) u58 58),(R Z2486 u108 108),Z3456⟩,⟨(R u44 Z559 44),(R (R Z1657 u92 92) u95 95),Z2754,Z3756⟩,⟨Z796,(R u37 Z1915 37),(R Z2880 u64 64),Z3941⟩,⟨(R u93 Z1067 93),(R u101 Z2317 101),(R (R Z3258 u123 123) u125 125),Z4019⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4145 u107 107),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1500,(R (R Z2591 u113 113) u122 122),Z3530⟩,⟨Z673,Z1755,Z2780,Z3818⟩,⟨(R u83 (R u65 Z849 65) 83),(R u101 (R u71 Z1999 71) 101),Z2908,(R Z3960 u84 84)⟩,⟨Z1120,Z2359,Z3302,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1187,Z2382,Z3327⟩,⟨⟨Z446,(R Z4165 u60 60),Z446,Z446⟩,(R u93 Z1536 93),Z2659,Z3620⟩,⟨(R u7 Z714 7),(R u44 Z1836 44),Z2805,Z3878⟩,⟨Z908,Z2117,(R u57 Z3106 57),(R Z3985 u84 84)⟩⟩,⟨⟨⟨Z178,(R Z4117 u107 107),Z178,Z178⟩,Z1222,(R u44 Z2446 44),Z3386⟩,⟨Z482,Z1606,(R Z2697 u84 84),Z3694⟩,⟨Z774,(R u101 Z1896 101),Z2841,Z3918⟩,⟨(R (R Z994 u19 19) u28 28),(R u44 Z2234 44),(R (R Z3206 u122 122) u125 125),Z4005⟩⟩,⟨⟨⟨Z293,Z4133,Z293,Z293⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2497 57),Z3488⟩,⟨(R u75 Z574 75),Z1712,Z2762,Z3776⟩,⟨Z800,(R u101 Z1937 101),(R Z2884 u64 64),Z3948⟩,⟨Z1097,Z2332,(R (R (R Z3263 u95 95) u123 123) u125 125),Z4024⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4149,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1514,Z2600,Z3563⟩,⟨Z678,(R Z1760 u97 97),Z2786,Z3826⟩,⟨Z869,Z2025,(R u57 Z2919 57),Z3966⟩,⟨Z1126,Z2366,Z3306,Z4072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
