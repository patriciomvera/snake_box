import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424585) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 119860189937736) (lf 22542605918217) (lf 22542605918217)) (lf 8486430125394151096454) (lf 1603340847750348836)) (node (node (lf 1433745) (lf 3424633) (lf 1433745) (lf 1433745)) (lf 26941189365801) (lf 7449747535) (lf 909359)) (node (node (lf 18143619768341) (lf 1105960) (lf 18143619768341) (lf 18143619768341)) (lf 12819325099) (lf 123709622509769) (lf 1153060608667254972)) (node (node (lf 14966595743) (lf 14362001432) (lf 14966595743) (lf 14966595743)) (lf 141300197695665) (lf 53332690034775) (lf 3490073))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 95669055742114) (lf 126458199326806) (lf 95669055742114) (lf 95669055742114)) (lf 128107668906183) (lf 1612349146650951718)) (node (node (lf 1450129) (lf 3441023) (lf 1450129) (lf 1450129)) (lf 1482805) (lf 8781650092566125297862) (lf 15906709713)) (node (node (lf 102815008792731) (lf 14630838362) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021045) (lf 12765570287955624935450) (lf 141304224751809)) (node (node (lf 864779649745649808) (lf 15301640232) (lf 864779649745649808) (lf 864779649745649808)) (lf 1613893) (lf 123710025195679) (lf 3211559))) (node (node (node (lf 1630343) (lf 3277149) (lf 1630343) (lf 1630343)) (node (lf 12684992683) (lf 138553901154406) (lf 12684992683) (lf 12684992683)) (lf 120410416455883) (lf 16712016101)) (node (node (lf 46732801122323) (lf 12080021509) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 51132995510293) (lf 25233981561)) (node (node (lf 4093911069) (lf 12080783412) (lf 4093911069) (lf 4093911069)) (lf 4228341807) (lf 68725718605853) (lf 3326211)) (node (node (lf 55528088969251) (lf 102266795671606) (lf 55528088969251) (lf 55528088969251)) (lf 125907840311491) (lf 70925010214945) (lf 3244337))) (node (node (node (lf 1417361) (lf 3539301) (lf 1417361) (lf 1417361)) (lf 4228243495) (lf 7315497029) (lf 8389500973)) (node (node (lf 47830433718291) (lf 15033171973) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297269) (lf 188022797295686) (lf 1794235)) (node (node (lf 8117414157133615939732) (lf 15033573472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 860289795624386718) (lf 139103053766869) (lf 3211535)) (node (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (lf 56630687899719) (lf 123709890961569) (lf 3162431)))) (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (node (lf 1333088032240467976) (lf 136352864600136) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 40136939708425) (lf 130307497435301)) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (lf 12953460909) (lf 6375989319) (lf 16040911023)) (node (node (lf 10330320810210796666888) (lf 12214919222) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570860085) (lf 136904298930389) (lf 7449862207)) (node (node (lf 12819095703) (lf 15435874328) (lf 12819095703) (lf 12819095703)) (lf 9445602264933595480224) (lf 6510338127) (lf 3244315))) (node (node (node (lf 565253) (lf 3359063) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (lf 128107668971721) (lf 131407143297191)) (node (node (lf 1812111379) (lf 57349) (lf 1812111379) (lf 1812111379)) (lf 33538661720085) (lf 12396576851988690042896) (lf 15906513073)) (node (node (lf 102815008776339) (lf 15301927012) (lf 102815008776339) (lf 102815008776339)) (lf 106115557138589) (lf 14832853147) (lf 17249018081)) (node (node (lf 1335331) (lf 100067638165556) (lf 1335331) (lf 1335331)) (lf 55531042021443) (lf 122610245099679) (lf 3408169))) (node (node (node (lf 79174032212100) (lf 3318163) (lf 79174032212100) (lf 79174032212100)) (lf 15906250925) (lf 119860593524939) (lf 1117020816129425608)) (node (node (lf 46732801187861) (lf 12482723845) (lf 46732801187861) (lf 46732801187861)) (lf 34638307581975) (lf 1531274456545656852) (lf 141303956185305)) (node (node (lf 6241624093) (lf 12483436602) (lf 6241624093) (lf 6241624093)) (lf 11732412989545260630046) (lf 68725987057741) (lf 3482023)) (node (node (lf 55528894308389) (lf 117659958689846) (lf 55528894308389) (lf 55528894308389)) (lf 125908377215173) (lf 12987084341976450596896) (lf 3309875))) (node (node (node (lf 1679517) (lf 3457383) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 14832738507) (lf 15906676941)) (node (node (lf 47832446984211) (lf 15435874309) (lf 47832446984211) (lf 47832446984211)) (lf 136351858475188) (lf 122610110881991) (lf 68726792364093)) (node (node (lf 4228128799) (lf 15436226662) (lf 4228128799) (lf 4228128799)) (lf 141300197744829) (lf 123709890928797) (lf 3326223)) (node (node (lf 56628540153895) (lf 138550948364346) (lf 56628540153895) (lf 56628540153895)) (lf 98531217821735768159698950) (lf 9445746397716005191888) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 3959791659) (lf 123159530176596) (lf 3959791659) (lf 3959791659)) (lf 12101424440460528091144) (lf 129757741613220)) (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (lf 434211) (lf 14027448519) (lf 16040960209)) (node (node (lf 1261025489527668744) (lf 1572999) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570810909) (lf 1117015867454570708) (lf 210014103650366)) (node (node (lf 1318945) (lf 12214255656) (lf 1318945) (lf 1318945)) (lf 4765294659) (lf 52232909938719) (lf 3178785))) (node (node (node (lf 1613957) (lf 3490135) (lf 1613957) (lf 1613957)) (node (lf 3288703013) (lf 125359358771296) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 221203) (lf 139269) (lf 221203) (lf 221203)) (lf 101716973625493) (lf 14027448521) (lf 1153052362330144976)) (node (node (lf 981886983952629915) (lf 16644104312) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905971885) (lf 53332555817045) (lf 1157563659344150720)) (node (node (lf 319523) (lf 116560312827956) (lf 319523) (lf 319523)) (lf 55531042086981) (lf 1008928926440472734) (lf 3522857))) (node (node (node (lf 237573) (lf 3440993) (lf 237573) (lf 237573)) (lf 8707709976289488486564) (lf 5436448843) (lf 199018987487274)) (node (node (lf 117108525670547) (lf 13422362629) (lf 117108525670547) (lf 117108525670547)) (lf 101717107859607) (lf 119311307415701) (lf 140754200363224)) (node (node (lf 12684861595) (lf 13422960712) (lf 12684861595) (lf 12684861595)) (lf 106115691372719) (lf 105180088500219139439820828) (lf 3211529)) (node (node (lf 99517413499043) (lf 126456051843126) (lf 99517413499043) (lf 99517413499043)) (lf 8412670170696942895236) (lf 141302345490653) (lf 3359031))) (node (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (lf 11745452199) (lf 14832738501) (lf 139104127590605)) (node (node (lf 100615985488019) (lf 16912449541) (lf 100615985488019) (lf 100615985488019)) (lf 4228358203) (lf 122060287959238) (lf 14020102025498287898684)) (node (node (lf 6375596059) (lf 16912621692) (lf 6375596059) (lf 6375596059)) (lf 106115691323553) (lf 139103053717661) (lf 3326229)) (node (node (lf 100617059360931) (lf 14631305306) (lf 100617059360931) (lf 100617059360931)) (lf 118211393167559) (lf 9445746397715736690848) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3260753) (lf 1335443) (lf 1335443)) (node (lf 96218878664867) (lf 138552693194836) (lf 96218878664867) (lf 96218878664867)) (lf 114912455614661) (lf 196819964190790)) (node (node (lf 401425) (lf 3539325) (lf 401425) (lf 401425)) (lf 450579) (lf 16040714443) (lf 16040927409)) (node (node (lf 50031738707987) (lf 14228185172) (lf 50031738707987) (lf 50031738707987)) (lf 106115557187741) (lf 1794139) (lf 8658034785)) (node (node (lf 10625756950164884652048) (lf 14227767336) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 13356277955) (lf 6376054815) (lf 3178789))) (node (node (node (lf 581639) (lf 3440987) (lf 581639) (lf 581639)) (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (lf 6107553867) (lf 128108608659657)) (node (node (lf 84672462880915) (lf 196613) (lf 84672462880915) (lf 84672462880915)) (lf 103366442524820) (lf 15101206733) (lf 1153052362061512880)) (node (node (lf 1946378261) (lf 1187864) (lf 1946378261) (lf 1946378261)) (lf 9298010295745849426076) (lf 51133398294605) (lf 3219847)) (node (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (lf 112713432342723) (lf 53332690051105) (lf 3309867))) (node (node (node (lf 630813) (lf 3391845) (lf 630813) (lf 630813)) (lf 4228259887) (lf 5436448837) (lf 8389501029)) (node (node (lf 954848892909928580) (lf 14362001413) (lf 954848892909928580) (lf 954848892909928580)) (lf 101167352037526) (lf 118761551593620) (lf 1153058409375531192)) (node (node (lf 14832378013) (lf 14362484822) (lf 14832378013) (lf 14832378013)) (lf 864796144299327662) (lf 123709890977997) (lf 3260685)) (node (node (lf 810742502000967812) (lf 109963645616186) (lf 810742502000967812) (lf 810742502000967812)) (lf 47833655337027) (lf 123710025179297) (lf 3506487))) (node (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (lf 16040452263) (lf 1695823) (lf 909415)) (node (node (lf 819742003734659206) (lf 1187975) (lf 819742003734659206) (lf 819742003734659206)) (lf 4228341787) (lf 122060220711062) (lf 16980484285)) (node (node (lf 86441664369572614550798358) (lf 12482723864) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 141300197728441) (lf 9298167940976811278492) (lf 3375385)) (node (node (lf 819750800901554310) (lf 16644571256) (lf 819750800901554310) (lf 819750800901554310)) (lf 127007486173379) (lf 195720318328900) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3457353) (lf 548869) (lf 548869)) (node (lf 10920688686960707141640) (lf 123158724870216) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8486466157489704943750) (lf 130307766132933)) (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (lf 1369121227842879504) (lf 5302214727) (lf 7449927759)) (node (node (lf 13745439023113) (lf 12080021511) (lf 13745439023113) (lf 13745439023113)) (lf 12819325083) (lf 136904298930391) (lf 8657952863)) (node (node (lf 10671579287) (lf 14630469656) (lf 10671579287) (lf 10671579287)) (lf 7121298999747529801888) (lf 6510338139) (lf 3522841))) (node (node (node (lf 73733) (lf 3473749) (lf 73733) (lf 73733)) (node (lf 102266259734699) (lf 136353804124246) (lf 102266259734699) (lf 102266259734699)) (lf 119311039013061) (lf 131407277777095)) (node (node (lf 1712273) (lf 3473791) (lf 1712273) (lf 1712273)) (lf 4094074917) (lf 1712209) (lf 15906709681)) (node (node (lf 120407194837147) (lf 15033171975) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021037) (lf 1558296054712582170) (lf 17249050849)) (node (node (lf 1008894837821505680) (lf 15435874344) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 46734143692867) (lf 123710025162959) (lf 3227943))) (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (node (lf 15906218155) (lf 138555109113976) (lf 15906218155) (lf 15906218155)) (lf 120410282221763) (lf 15638241481)) (node (node (lf 29139004497941) (lf 12080685108) (lf 29139004497941) (lf 29139004497941)) (lf 4228309031) (lf 186923151433796) (lf 25233981561)) (node (node (lf 6241394717) (lf 12214255633) (lf 6241394717) (lf 6241394717)) (lf 4228341791) (lf 53332555767885) (lf 3350935)) (node (node (lf 55528894275619) (lf 12886392886) (lf 55528894275619) (lf 55528894275619)) (lf 125908377182403) (lf 12987084341976450695248) (lf 3260721))) (node (node (node (lf 1679505) (lf 3359079) (lf 1679505) (lf 1679505)) (lf 7449468967) (lf 7315628109) (lf 68726792429645)) (node (node (lf 30238650343447) (lf 15033475168) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184567) (lf 188022797295638) (lf 16913219770)) (node (node (lf 1302559) (lf 15301640209) (lf 1302559) (lf 1302559)) (lf 106115691421881) (lf 121510733455517) (lf 3244303)) (node (node (lf 56627600613411) (lf 125356808634426) (lf 56627600613411) (lf 56627600613411)) (lf 56630687883331) (lf 141302345474257) (lf 3277119)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1333091880732508168) (lf 138551887888456) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 44535120453641) (lf 129757943210180)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 864788446912544912) (lf 7449731143) (lf 131407076245678)) (node (node (lf 1261025489527685140) (lf 12482723847) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 68723570860077) (lf 136903762026697) (lf 210015311741022)) (node (node (lf 14966579351) (lf 16643981336) (lf 14966579351) (lf 14966579351)) (lf 9445602264933327044768) (lf 6510338079) (lf 3277083))) (node (node (node (lf 1122437) (lf 3408215) (lf 1122437) (lf 1122437)) (node (lf 3288703019) (lf 126458467762266) (lf 3288703019) (lf 3288703019)) (lf 7969930299079227113608) (lf 130857454854342)) (node (node (lf 172051) (lf 1105925) (lf 172051) (lf 172051)) (lf 1387141674136010772) (lf 12396644407632502292496) (lf 17248886993)) (node (node (lf 120407194820755) (lf 15435874311) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472885) (lf 14967070875) (lf 17249018049)) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (lf 46734412161093) (lf 1008928926708973774) (lf 3424553))) (node (node (node (lf 237585) (lf 3342687) (lf 237585) (lf 237585)) (lf 12684992677) (lf 119860459299010) (lf 7449976907)) (node (node (lf 83417800140907063963435012) (lf 12483338298) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1396149973036613654) (lf 1531274456545656852) (lf 141303956185273)) (node (node (lf 85837127663781805736280084) (lf 1572881) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691405495) (lf 68725987057693) (lf 3514795)) (node (node (lf 55528894341157) (lf 119858981978166) (lf 55528894341157) (lf 55528894341157)) (lf 125908377247941) (lf 12987084341976316379168) (lf 3391797))) (node (node (node (lf 1679533) (lf 3506535) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 15906480331) (lf 15906676909)) (node (node (lf 47832447049751) (lf 15436128358) (lf 47832447049751) (lf 47832447049751)) (lf 136352328261814) (lf 122610110881943) (lf 1711438235534458972)) (node (node (lf 6375612447) (lf 16643981329) (lf 6375612447) (lf 6375612447)) (lf 106115691389105) (lf 139103322218701) (lf 3195157)) (node (node (lf 56628540137507) (lf 13423345736) (lf 56628540137507) (lf 56628540137507)) (lf 113812943986883) (lf 8302034753247350751392) (lf 3391811)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 125358553464916) (lf 3959808043) (lf 3959808043)) (lf 1477220814650114056) (lf 1062977070777794724)) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (lf 434195) (lf 14966989007) (lf 16040960177)) (node (node (lf 1269787) (lf 13422362631) (lf 1269787) (lf 1269787)) (lf 11658617006051033448476) (lf 1117012018962530504) (lf 2105473)) (node (node (lf 53328528793625) (lf 12482723880) (lf 53328528793625) (lf 53328528793625)) (lf 5033730115) (lf 6376087631) (lf 3211553))) (node (node (node (lf 73735) (lf 3539287) (lf 73735) (lf 73735)) (node (lf 4094042157) (lf 126458870415456) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443753096) (lf 130857387475110)) (node (node (lf 10134659219) (lf 1187845) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 15101206735) (lf 1153052362330144944)) (node (node (lf 981886983818403986) (lf 16912449543) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905971869) (lf 53332555817037) (lf 3162371)) (node (node (lf 352291) (lf 117659824472116) (lf 352291) (lf 352291)) (lf 97926090784102505085681668) (lf 1004422578034032798) (lf 3162411))) (node (node (node (lf 368645) (lf 3490145) (lf 368645) (lf 368645)) (lf 1433647) (lf 5167996997) (lf 199018852991018)) (node (node (lf 117110136283283) (lf 13422862408) (lf 117110136283283) (lf 117110136283283)) (lf 105015642742935) (lf 121510330671253) (lf 140754200363192)) (node (node (lf 14832345243) (lf 14227767313) (lf 14832345243) (lf 14832345243)) (lf 106115691372703) (lf 105181121531399715726917660) (lf 3178765)) (node (node (lf 125905692565667) (lf 136351656640566) (lf 125905692565667) (lf 125905692565667)) (lf 8412670172895966150788) (lf 123710025212065) (lf 3408183))) (node (node (node (lf 647185) (lf 3441003) (lf 647185) (lf 647185)) (lf 12819226795) (lf 15906480325) (lf 139104127590573)) (node (node (lf 118208171532435) (lf 16912523388) (lf 118208171532435) (lf 118208171532435)) (lf 34638710399019) (lf 122060287959190) (lf 1711436585126035516)) (node (node (lf 4228112407) (lf 327704) (lf 4228112407) (lf 4228112407)) (lf 141300197744817) (lf 9298167940976811344076) (lf 3162391)) (node (node (lf 127005338427555) (lf 15033958496) (lf 127005338427555) (lf 127005338427555)) (lf 127007486189767) (lf 9445746396616225063072) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 119861129461846) (lf 102816082665643) (lf 102816082665643)) (lf 119310502125765) (lf 196819964190758)) (node (node (lf 663569) (lf 3359103) (lf 663569) (lf 663569)) (lf 483363) (lf 14966972615) (lf 17248936145)) (node (node (lf 10404224882845128286226) (lf 14362001415) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139101174472891) (lf 52233044189259) (lf 70926889590881)) (node (node (lf 106113677910173) (lf 14362001448) (lf 106113677910173) (lf 106113677910173)) (lf 13624713411) (lf 105784551419033653416149022) (lf 3195173))) (node (node (node (lf 1122439) (lf 3490139) (lf 1122439) (lf 1122439)) (node (lf 7315365933) (lf 136354743648356) (lf 7315365933) (lf 7315365933)) (lf 6107521091) (lf 16712016103)) (node (node (lf 1220629) (lf 1089560) (lf 1220629) (lf 1220629)) (lf 101167217803412) (lf 15101206729) (lf 1153051262549885104)) (node (node (lf 4093878299) (lf 327697) (lf 4093878299) (lf 4093878299)) (lf 9298023808193998979228) (lf 68725718605909) (lf 3227907)) (node (node (lf 93469629776035) (lf 126455917625396) (lf 93469629776035) (lf 93469629776035)) (lf 117111478853827) (lf 70925010329681) (lf 3457327))) (node (node (node (lf 630829) (lf 3424613) (lf 630829) (lf 630829)) (lf 7449485359) (lf 6241787981) (lf 7315693645)) (node (node (lf 954862087049461892) (lf 14362386518) (lf 954862087049461892) (lf 954862087049461892)) (lf 855785096552431766) (lf 120960574849172) (lf 1153058409375531192)) (node (node (lf 12684861589) (lf 14630469649) (lf 12684861589) (lf 12684861589)) (lf 864796144299327646) (lf 139103322218715) (lf 3293453)) (node (node (lf 1026915284114751620) (lf 116560715481146) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 56629748359235) (lf 123710025113761) (lf 3522871))) (node (node (node (lf 647215) (lf 3252619) (lf 647215) (lf 647215)) (lf 16040583343) (lf 5436465227) (lf 7449927759)) (node (node (lf 963857191810515078) (lf 196615) (lf 963857191810515078) (lf 963857191810515078)) (lf 3959775259) (lf 123709622509781) (lf 16980353213)) (node (node (lf 10805829787) (lf 1572888) (lf 10805829787) (lf 10805829787)) (lf 106115557105825) (lf 9298154428528259072156) (lf 3408153)) (node (node (lf 1035923583015338118) (lf 16913006716) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 127008023044291) (lf 195720318328868) (lf 3342663))))) (node (node (node (node (node (lf 286727) (lf 3490121) (lf 286727) (lf 286727)) (node (lf 1333091880732508196) (lf 125357748158536) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1646665) (lf 130307766132901)) (node (node (lf 1302663) (lf 3473785) (lf 1302663) (lf 1302663)) (lf 106114751783085) (lf 6375989323) (lf 7449927727)) (node (node (lf 18143619768329) (lf 12080701492) (lf 18143619768329) (lf 18143619768329)) (lf 855787295844155546) (lf 136903762043081) (lf 8657952831)) (node (node (lf 12819095707) (lf 15033171992) (lf 12819095707) (lf 12819095707)) (lf 9445602264933595545776) (lf 6510338135) (lf 3162395))) (node (node (node (lf 172037) (lf 3490133) (lf 172037) (lf 172037)) (node (lf 102266125508770) (lf 138552827412566) (lf 102266125508770) (lf 102266125508770)) (lf 128107132035269) (lf 131407277777063)) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 4094074901) (lf 53331750412361) (lf 17248919761)) (node (node (lf 102814874558611) (lf 15033491552) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021021) (lf 1558297154224209946) (lf 17249050817)) (node (node (lf 1008911880453079184) (lf 16643981352) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 55530236715075) (lf 123710025162911) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3244383) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 120410416439491) (lf 136904835899593)) (node (node (lf 46731190542357) (lf 12214255621) (lf 46731190542357) (lf 46731190542357)) (lf 4228309015) (lf 186923151433748) (lf 3080313)) (node (node (lf 4093878293) (lf 12215001142) (lf 4093878293) (lf 4093878293)) (lf 4228309039) (lf 68725987057749) (lf 3416479)) (node (node (lf 29140078370853) (lf 109963377180726) (lf 29140078370853) (lf 29140078370853)) (lf 117111747322053) (lf 12987084341976450695200) (lf 3309873))) (node (node (node (lf 1286277) (lf 3408231) (lf 1286277) (lf 1286277)) (lf 7449600047) (lf 14027432139) (lf 68726792429613)) (node (node (lf 47830836387863) (lf 15301640197) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184565) (lf 188022327394326) (lf 2072701)) (node (node (lf 2214846491) (lf 15302008932) (lf 2214846491) (lf 2214846491)) (lf 106115691421873) (lf 123709890928845) (lf 3260687)) (node (node (lf 30239724216359) (lf 126456320278586) (lf 30239724216359) (lf 30239724216359)) (lf 56630687948871) (lf 123709890896033) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 1333091880732491784) (lf 117661971955796) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1477224663142154308) (lf 129757943210148)) (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (lf 450613) (lf 7449862223) (lf 16040960233)) (node (node (lf 1261021641035644936) (lf 12483354682) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570860061) (lf 136904298930377) (lf 210015311740990)) (node (node (lf 14966841503) (lf 16912449560) (lf 14966841503) (lf 14966841503)) (lf 9445602263833815416992) (lf 52232909938767) (lf 3522845))) (node (node (node (lf 1220741) (lf 3424599) (lf 1220741) (lf 1220741)) (node (lf 4094009387) (lf 136354072559706) (lf 4094009387) (lf 4094009387)) (lf 8560226109437932765320) (lf 130857454854310)) (node (node (lf 1812127763) (lf 1089543) (lf 1812127763) (lf 1812127763)) (lf 103916265447589) (lf 114912858317001) (lf 17248886961)) (node (node (lf 837756402579759250) (lf 15436144742) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472877) (lf 999920078253801626) (lf 141303956119745)) (node (node (lf 303139) (lf 12886376500) (lf 303139) (lf 303139)) (lf 55530505183301) (lf 1008928926708973726) (lf 3457321))) (node (node (node (lf 368657) (lf 3375457) (lf 368657) (lf 368657)) (lf 15906218149) (lf 119860593516738) (lf 7449976875)) (node (node (lf 83418980840616371454885892) (lf 1572869) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 105015777091751) (lf 121510599237829) (lf 141303956054201)) (node (node (lf 10805813403) (lf 1573009) (lf 10805813403) (lf 10805813403)) (lf 106115691405487) (lf 68725718556749) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 123157516910646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7822338331541218279556) (lf 123710025212121) (lf 3424565))) (node (node (node (lf 918828892453732484) (lf 3539303) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819243183) (lf 14027432133) (lf 16980484301)) (node (node (lf 84022336846697872777953286) (lf 16643981317) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136352328261812) (lf 119311441649815) (lf 1711438235534458940)) (node (node (lf 2080595991) (lf 16644186232) (lf 2080595991) (lf 2080595991)) (lf 106115691389089) (lf 139103322218653) (lf 3227925)) (node (node (lf 56628540203047) (lf 14228652116) (lf 56628540203047) (lf 56628540203047)) (lf 118210990497987) (lf 9445746397716005191840) (lf 3490115)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 3959775267) (lf 126458065109076) (lf 3959775267) (lf 3959775267)) (lf 1477224663142154248) (lf 1892455)) (node (node (lf 139273) (lf 3473789) (lf 139273) (lf 139273)) (lf 483383) (lf 16040730831) (lf 17248936169)) (node (node (lf 50031738724379) (lf 13422878792) (lf 50031738724379) (lf 50031738724379)) (lf 106115557187765) (lf 1117015867454570696) (lf 8658067577)) (node (node (lf 53328528777241) (lf 1572904) (lf 53328528777241) (lf 53328528777241)) (lf 5033746499) (lf 6376087583) (lf 3244321))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (node (lf 7315267629) (lf 136354475212896) (lf 7315267629) (lf 7315267629)) (lf 1663051) (lf 15638257893)) (node (node (lf 10403094675) (lf 1089553) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 123709085556937) (lf 1071986469257216176)) (node (node (lf 1286173) (lf 16912539772) (lf 1286173) (lf 1286173)) (lf 7084401006900703232156) (lf 68725987057755) (lf 3187075)) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (lf 97926681079912863791333380) (lf 1843297) (lf 3195179))) (node (node (node (lf 630789) (lf 3514795) (lf 630789) (lf 630789)) (lf 3288719403) (lf 6241755211) (lf 199018987208746)) (node (node (lf 117110136348821) (lf 14227767301) (lf 117110136348821) (lf 117110136348821)) (lf 104465954168998) (lf 120960776315076) (lf 140754200232120)) (node (node (lf 10805813397) (lf 14228267092) (lf 10805813397) (lf 10805813397)) (lf 105015911309487) (lf 105181121531399715324264476) (lf 3195149)) (node (node (lf 125906229436579) (lf 138550679928886) (lf 125906229436579) (lf 125906229436579)) (lf 8412670172896167501956) (lf 123710025179345) (lf 3424567))) (node (node (node (lf 253959) (lf 3457387) (lf 253959) (lf 253959)) (lf 16040452267) (lf 15906611405) (lf 1135037413527748780)) (node (node (lf 118209782145171) (lf 1187847) (lf 118209782145171) (lf 118209782145171)) (lf 4094124075) (lf 118761685827734) (lf 17249050861)) (node (node (lf 6375596055) (lf 12080021528) (lf 6375596055) (lf 6375596055)) (lf 106115557171377) (lf 8265136760400524181660) (lf 3227927)) (node (node (lf 127005875298467) (lf 15302393956) (lf 127005875298467) (lf 127005875298467)) (lf 127008023060679) (lf 1876069) (lf 3342661)))) (node (node (node (node (lf 1597603) (lf 3375445) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 123159664394326) (lf 102815948431523) (lf 102815948431523)) (lf 128106595147973) (lf 196819494158374)) (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (lf 483347) (lf 16040714439) (lf 16040730801)) (node (node (lf 10404368998033204142098) (lf 14362402902) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399665325) (lf 1558297154291458122) (lf 17249050873)) (node (node (lf 123708011454623) (lf 14630469672) (lf 123708011454623) (lf 123708011454623)) (lf 13624729795) (lf 123710025195735) (lf 3227941))) (node (node (node (lf 1237127) (lf 3195229) (lf 1237127) (lf 1237127)) (node (lf 11879686315) (lf 138553766936676) (lf 11879686315) (lf 11879686315)) (lf 12175256455500821782594) (lf 15638257865)) (node (node (lf 29138736029715) (lf 327685) (lf 29138736029715) (lf 29138736029715)) (lf 103366241058964) (lf 8265082710607389065360) (lf 2039929)) (node (node (lf 6241361947) (lf 1187880) (lf 6241361947) (lf 6241361947)) (lf 1564735) (lf 51133398294557) (lf 3260675)) (node (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (lf 125907571876035) (lf 53332689952801) (lf 3178801))) (node (node (node (lf 9887797121271134814212) (lf 3457381) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3154468903) (lf 7315529805) (lf 7315693613)) (node (node (lf 1237015) (lf 14630469637) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 990910679573102740) (lf 2072795)) (node (node (lf 14832345237) (lf 14630920282) (lf 14832345237) (lf 14832345237)) (lf 864796144299262110) (lf 123709890977949) (lf 3326221)) (node (node (lf 1026919682161262724) (lf 117660227125306) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 47834058006599) (lf 123709890961617) (lf 3391803))) (node (node (node (lf 9961593105864873607174) (lf 3375481) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 5436465223) (lf 7449927727)) (node (node (lf 963870385950048390) (lf 1105944) (lf 963870385950048390) (lf 963870385950048390)) (lf 11584834534455803985946) (lf 119311441764553) (lf 141304224653533)) (node (node (lf 10805829783) (lf 13422362648) (lf 10805829783) (lf 10805829783)) (lf 141300197728433) (lf 9298167940976408625308) (lf 3424537)) (node (node (lf 1035927981531652230) (lf 116561655005256) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 127008023109831) (lf 195719848296484) (lf 3375433))))) (node (node (node (node (node (lf 548883) (lf 3539273) (lf 548883) (lf 548883)) (node (lf 10920688686960707141640) (lf 126457259802696) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 44535120453701) (lf 128108474179749)) (node (node (lf 1433735) (lf 3506553) (lf 1433735) (lf 1433735)) (lf 12953460911) (lf 7449731147) (lf 16040911055)) (node (node (lf 10330320810210796666888) (lf 12214255623) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1548349) (lf 123709622493385) (lf 8657821759)) (node (node (lf 14966579355) (lf 15301640216) (lf 14966579355) (lf 14966579355)) (lf 9445602264933595545760) (lf 53332690001951) (lf 3195163))) (node (node (node (lf 303109) (lf 3539285) (lf 303109) (lf 303109)) (node (lf 102266259726498) (lf 123159932829786) (lf 102266259726498) (lf 102266259726498)) (lf 128107668906181) (lf 128108608413863)) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (lf 3557072917) (lf 53331750395977) (lf 17248919729)) (node (node (lf 120407060603027) (lf 15301640199) (lf 120407060603027) (lf 120407060603027)) (lf 106115557138605) (lf 14967087323) (lf 141304224555201)) (node (node (lf 1008911880453062800) (lf 16912449576) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 46734412128323) (lf 122610245099727) (lf 3375401))) (node (node (node (lf 79791760605864921497911300) (lf 3277151) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 113263389532354) (lf 16712016073)) (node (node (lf 46732801155093) (lf 12214902838) (lf 46732801155093) (lf 46732801155093)) (lf 3691307031) (lf 186922681532436) (lf 25233981561)) (node (node (lf 6241361941) (lf 12482723857) (lf 6241361941) (lf 6241361941)) (lf 4228309023) (lf 53332555767837) (lf 3449251)) (node (node (lf 55528357437477) (lf 116560447045686) (lf 55528357437477) (lf 55528357437477)) (lf 125907840344261) (lf 106390194929471084095471648) (lf 3195187))) (node (node (node (lf 1417373) (lf 3424615) (lf 1417373) (lf 1417373)) (lf 91277957943850287122169894) (lf 13758980293) (lf 16980484325)) (node (node (lf 47832447000599) (lf 15301910628) (lf 47832447000599) (lf 47832447000599)) (lf 105565532897460) (lf 1540282755446259734) (lf 70926889492573)) (node (node (lf 2214846487) (lf 15435874321) (lf 2214846487) (lf 2214846487)) (lf 106115691421857) (lf 139103322218709) (lf 3293455)) (node (node (lf 56628003282983) (lf 136351925076026) (lf 56628003282983) (lf 56628003282983)) (lf 98531217785703672605851654) (lf 123709622460577) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 12101424440460528091144) (lf 127558718357668)) (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (lf 483381) (lf 14027448523) (lf 17248936173)) (node (node (lf 1261025489527685128) (lf 1572871) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723570810925) (lf 1008925627905638600) (lf 210015311609918)) (node (node (lf 8191210140627843104918) (lf 12080021544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1597507) (lf 6376087639) (lf 3522847))) (node (node (node (lf 1351813) (lf 3473751) (lf 1351813) (lf 1351813)) (node (lf 7315234859) (lf 138553095848026) (lf 7315234859) (lf 7315234859)) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 188435) (lf 1106053) (lf 188435) (lf 188435)) (lf 103916265447573) (lf 14027448525) (lf 15638077617)) (node (node (lf 981871590655615122) (lf 16643981319) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472861) (lf 1810525) (lf 17248821441)) (node (node (lf 2886000675) (lf 109963242962996) (lf 2886000675) (lf 2886000675)) (lf 55531042054213) (lf 1008928926708908190) (lf 3506473))) (node (node (node (lf 630801) (lf 3408225) (lf 630801) (lf 630801)) (lf 15906349229) (lf 1679437) (lf 199018987487306)) (node (node (lf 99516339626131) (lf 1572997) (lf 99516339626131) (lf 99516339626131)) (lf 105015777091735) (lf 121510599237781) (lf 136904835801273)) (node (node (lf 10537361557) (lf 13422362641) (lf 10537361557) (lf 10537361557)) (lf 106115691405471) (lf 68725718556701) (lf 3383707)) (node (node (lf 88255274414894044026257412) (lf 125356540198966) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8412634141899923931268) (lf 123710025212113) (lf 3522869))) (node (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (lf 16040468655) (lf 15906513101) (lf 16980484269)) (node (node (lf 84023517546408279781031942) (lf 16644087928) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1531963) (lf 122609976533143) (lf 1711438235534327868)) (node (node (lf 4228112411) (lf 16912449553) (lf 4228112411) (lf 4228112411)) (lf 141300197744825) (lf 139103053717709) (lf 3277077)) (node (node (lf 88859811120685952352403462) (lf 14362869846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 127007083520195) (lf 9445746397716005126304) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 10994520702001000833058) (lf 136353669906516) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477224663142137864) (lf 61029808136231)) (node (node (lf 270353) (lf 3506557) (lf 270353) (lf 270353)) (lf 450595) (lf 13893198023) (lf 16040927441)) (node (node (lf 50031738740763) (lf 14227767303) (lf 50031738740763) (lf 50031738740763)) (lf 106115557187757) (lf 1117015867454554312) (lf 8658067553)) (node (node (lf 10625473221738958618640) (lf 13422362664) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1450199766641705027) (lf 6376054863) (lf 3277089))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (node (lf 4094009381) (lf 138553498501216) (lf 4094009381) (lf 4094009381)) (lf 6107537483) (lf 136904835916005)) (node (node (lf 10403111059) (lf 1187973) (lf 10403111059) (lf 10403111059)) (lf 103366442524836) (lf 14027432137) (lf 1153052362329948336)) (node (node (lf 2214830107) (lf 196625) (lf 2214830107) (lf 2214830107)) (lf 9298023808194401632412) (lf 53332555816989) (lf 3195139)) (node (node (lf 11476967587) (lf 123157382692916) (lf 11476967587) (lf 11476967587)) (lf 97926681115943859833552900) (lf 53332690051153) (lf 3244331))) (node (node (node (lf 368669) (lf 3375461) (lf 368669) (lf 368669)) (lf 3288719399) (lf 7315497035) (lf 1941613)) (node (node (lf 810733704834072708) (lf 14228168788) (lf 810733704834072708) (lf 810733704834072708)) (lf 104465954168982) (lf 120960776315028) (lf 136904768684216)) (node (node (lf 12684894365) (lf 14362001425) (lf 12684894365) (lf 12684894365)) (lf 105015911309471) (lf 123709890978005) (lf 3244301)) (node (node (lf 125906229502117) (lf 12886425658) (lf 125906229502117) (lf 125906229502117)) (lf 1630279) (lf 141302345490649) (lf 3473719))) (node (node (node (lf 385031) (lf 3285391) (lf 385031) (lf 385031)) (lf 12819226791) (lf 8707854109071898132676) (lf 1957999)) (node (node (lf 118209782210711) (lf 1105937) (lf 118209782210711) (lf 118209782210711)) (lf 4228341803) (lf 999917878962077846) (lf 16980484317)) (node (node (lf 6375858207) (lf 12214255640) (lf 6375858207) (lf 6375858207)) (lf 106115557171361) (lf 9298167940976811344028) (lf 3277079)) (node (node (lf 127005875364007) (lf 15436611686) (lf 127005875364007) (lf 127005875364007)) (lf 118211393151171) (lf 59930162274341) (lf 3162439)))) (node (node (node (node (lf 873787397950718084) (lf 3391829) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082649251) (lf 125358687682646) (lf 102816082649251) (lf 102816082649251)) (lf 119311039013063) (lf 1612349146650951718)) (node (node (lf 1319057) (lf 3408255) (lf 1319057) (lf 1319057)) (lf 11289668611578936967186) (lf 16040845519) (lf 17248919785)) (node (node (lf 87421711769747) (lf 14630469639) (lf 87421711769747) (lf 87421711769747)) (lf 103916399665309) (lf 1558297154291458074) (lf 141304224751841)) (node (node (lf 123708011454621) (lf 15033172008) (lf 123708011454621) (lf 123708011454621)) (lf 111063963566275) (lf 123710025195727) (lf 3309861))) (node (node (node (lf 1368199) (lf 3244381) (lf 1368199) (lf 1368199)) (node (lf 11611234469) (lf 136354877866086) (lf 11611234469) (lf 11611234469)) (lf 113813212455107) (lf 136904835915977)) (node (node (lf 46730922074131) (lf 1089576) (lf 46730922074131) (lf 46730922074131)) (lf 846777897163456660) (lf 1744981) (lf 25233981561)) (node (node (lf 2214830101) (lf 12080021521) (lf 2214830101) (lf 2214830101)) (lf 4228341815) (lf 68725718605901) (lf 3285391)) (node (node (lf 29139809902627) (lf 138550545711156) (lf 29139809902627) (lf 29139809902627)) (lf 117111747289283) (lf 53332555735073) (lf 3211569))) (node (node (node (lf 1286289) (lf 3506533) (lf 1286289) (lf 1286289)) (lf 4228243499) (lf 6241755205) (lf 8389501005)) (node (node (lf 30238247673875) (lf 14630821978) (lf 30238247673875) (lf 30238247673875)) (lf 106115288719541) (lf 1761367) (lf 2072763)) (node (node (lf 14832607389) (lf 15033171985) (lf 14832607389) (lf 14832607389)) (lf 864796144030826654) (lf 121510733455565) (lf 3162383)) (node (node (lf 1026919682631049348) (lf 119859250413626) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 56630151028807) (lf 141302345474265) (lf 3277117))) (node (node (node (lf 1302673) (lf 3408249) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 6376005711) (lf 909391)) (node (node (lf 963870386419851398) (lf 327687) (lf 963870386419851398) (lf 963870386419851398)) (lf 12819341499) (lf 136903762043093) (lf 139104127525053)) (node (node (lf 12819112095) (lf 14227767320) (lf 12819112095) (lf 12819112095)) (lf 106115288670369) (lf 1826911) (lf 3473689)) (node (node (lf 8486322024707295297670) (lf 117661166649416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7896134315035445444742) (lf 1603340847750348836) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79414187f88007008c01285c111da236406e80e3119a2d5c088819100aa01444588029000622a4361887d10fe22143a787450e92226c40f87ad10062e5c386870f091a212c47081990f221e5c39a873f0ebe1fdc40c8aeb07d212ac584840f11aa234427d8b88972f009c011833d05920cfc4648315071209fc5944b578ef61e043a2874b103e221c36187150e3223c4470832b16ae2dbe58488d496af22cc01084fb0ace135c38080d514a92c6e58d88d8969f0c5415b4b2783d22bd258dc8cd169e008c01285c111da1c4c36188870e961e0408888850e92200c3d6887f0e8a207c43e874f11360374013884b0e1e0b24593484b80520094011857f0b7a16e426588d509e613e427e83d716dd1da6425874380fa1d0c3b44afb970e1c2a402c863113a1ff22e0c0dd0b82039c46288cd100a23041718b7715670a3c46448058b82039c46280dd15f62c6c46682e30da6008c0138af7153e0d440f088bd04121ebc3a5880515652d1e4138b438f9e0aaa58dc8c5158223322e0c8d901ba2bec5cb850309fe238446a85c1067a23345a3881f0e8a2d0c58d4b47805200945cc4b4396862d5c3694b438f52009c0118b47164d170628188e109fe235428288d1005200940118b9d17362d0c2e084cb103e1d143ff8416973b140c47084ff11aa14144688029004a008c5cd8b430996207440f874f0e8a226c3ff870f0afe16f420783d709f12e6e0148025004604443bd8745103e2e662658b438a8a14c45a188f0972f2bec4668b6115822e564608b93851a23125c8c39908012e3e341870a971b0b8436b4b8b8cd201b25c4c8b31156008455684f3093616940488b890e2a23c425d82870ace17cc26a819f078a1074036866f0d752e2627987b18afe2cd23a6c74d0f611eae44187aa970f2b7442b4a7994f218725c2cae715252e0e01480270bf92e061e4860a96ff19b435d4b7d8cd21aea5bdc2df004e008c16c8b7983c2082252ac66d14a92aee55d886a967f29144104ab3967e22ac0148023004218540fd8019036a0adc15d832901b2142c5594b7786960b5a5bac5850e1d2dce5ac87a896e3127435c4b6f881e23425b6c3f50c552dae38986c296d31c2c56e884c96cf09dc04847478e8e21425b2c2e10da92d8e38c85890b921206240870a96c30b9436a4b5f91221f2a5aec59d09e52d6e3ff8b59912221625abc2e516ab0a344604b53910e2d4642a8780969f1cbc4704b4d8c8e1b42310c6790c412d2e1e284d496931d1c440478591121e125a3c63b11d207a445e4b458e1e12343864b438dba23725a0c88b0f0d2cfe31d88e8967b10fc1cf4b3b851e1b7c4644b398e321b0a59bc715166b1b0c56f870e95071c9c45988ab06a20d4c048802106560b7c1c682b705b209140da81db03f6199c259863515061ac2599c4e109161c2a598c74f11361c3a597c32b05be0e1a596c745165721fc3624b29840622f2593c20911792c9632086d096470f2c0364b2185c20b5a58fc7490f592c76339806c9637231458cc2e305ad2c5e0db8220962b21fc589c891111d2c462818b0f8e5a1b42586c4ff0dad2c2e27f86d4960f0b845834b09805200942634b078e521b52582c4ff0da12c0e31d86d0960318dc36b4aff85ca1b4a57ec5050da12bee39588cc95f31c642c1870e95ef0b7c16b4af5804e008c579caab04112b3656687ac95e316a427c4aeb916222a4361887d0e9e226c387870d091a2baa577c74515db21fc3614aeb8d0a01f23e7c74d0f9d2ba6196806c904b1d2c4124ae7898e2b9642e887910452b8e448881e95c3140c54e4adf90fa2b7644e889a95b7186456cca9510f92b5e01480270bfa2b5653b86c495a722143634ad187be1862567c803159b21e44424acb8e1a2b2644d874f158f21f436147a390f61e8a562c72115870b8c3694ac185c61b5255fc3f515592aae55587ac957b18dc3684abb88262ae63a58804956f0f94270848d0c312ad62708711156320b444188a08ff3078407387f895370b9454cc72b0da51fe646c88e9116200a40138023000622a410687ad0f5e1d243a58885100a2a644688a9b082601f41f4876310f61fe254cca9915612ace46883e108252ac636288ec955f0b7c5504aad89fa13d2555c749155322143624aa78cce1c02552c74f10fa1b12551c07d0ebe1cd43de8282953700a40118a9a95430cac1c64a9f85c20b6254ec7290da12a6e209847d082d2a661fa863f0c612a5e38a86c0952b22744314a93875e17f2548c3cb09a20af41948a8f864e01b2546c4ff09e52a2e12a821695130e4c229843d076a202444487ee950f183c30684730cd601b2542c60f0c1a11cc1e64a7b893a29ea541c27b0d0e0242540c81f10b2131c2fe80bb037a0af253fc7150e1929f632c864e90df22744374a7b84f6024253cc863113a1e9a53bc859112221fa0f5c0eb01d207aa53ac985018e26da539c87910d107ae0f581ed1497292c0054a7181761312537c3a90bf129b644285f914d71d2442e4a698392267a533c3af09852996414874f1039295e00581cb14ad298e445879294c31d8452fc05d14bb1ce43aa4a5b8e66002a52cc00b14af017439988890ea51f4644e87d094ab19bc0364a53901222244094a51867e1c32527c3f509e129361d78a02949701f439b888b0ec129263b0807c948f1bac522c7471125) (q (ReplayFast.packedGroup 6 0x37c4b686c901460284041808117c12166522885a8e970b8415b40df965a037a39ac6790c351cce16f838c81bf2164447893d03922504399873501be0c1c157894d065625c432c85f918161bca06fc939127a07244a081bd057a2fbc4b680df127a1cd436288870e961e0443e874f10521ccc0e4894101762f940738bfe98070eb42fc4bfd874a0f642094bfb887614925f2c10d008a25442838961150316142714735927a07244a081bd056e0c1c49e81c912822fbc4b6888f17ca1cd239cc6dd0b651cd64b88715180d1cce40f893d038e07040e4894117de037c42c896d12aa2fc45fd81bd11ea22cc049805f116e1ce44b88939180a2ff415e8a8101b20ea4052800b0e661cd43a9805d0a7a300a602cbf1098613141d48bf497fb207c42c893d038e07040e4894117de25b406f8bfb0e722f944b847398d8a221c3a5878110fa1d3c414895517e223d445980930cb217e41d4893917ea13142a7805d0ea61d5439a87390e661e4c00580e109c6042c0b5819897f7137c2da851081bf25645fd8bef12da24f40e081c70392223c42c81bd01be25545fe89710cb22f544a8850112c2151438d86ea97fb06f442c888f127a07240e381c117de25645fd80df12aa250440f805f116e2ff405d82af01b2029460289610a0225445ea83af0cae130c2978c0f8e461c02602cbf111ea22cc0498c050752002c39987350ea60174604c54709893016261853118071b744ae4bfd927a07244a081bd1805037e49c8959127a25b44a084fb12c23014175871909f6258427e8951008a302415e84d1099e2ff44b880df0bf2195c606c7250e01037e1d683a501bd2ff632c86eb0bf2117c1d28bfc981714bc1d084da98130c1c1958971180f19643764c0592820b7c4a64c0397ca0af2600c1e90c39037e47a88b30126136c05d87190d8e221c3a587810222037c0ca8a5881bf043406f8bff929a0b7c4a24bfd91ea22cc049871b0d8e1bac443852f0a961d2c26d805d0f0202ec3a9810d0e6a1ccc4a6800b05be037c4a24bfb927a2fbc4b681c91282223c42c81bd17f625c432c8bfd09f6258438d86ed060e0ada5fec955056e2f5418389510de614042a2896097f724f40e48941037a2f9415b4bf18cb60ec42fc4bef90b22fc45f74bf98c761c743694bef8bf2195c32c8bee97ef02ec15d4bc9814602845e44bf1927a07244a081c1038e207c0de88f51166024c02f88b717e22544285850d12aa258449c83b107522fd4262854700ba1d4c39a87330016029406c82bb05c20a644a24bf591ea22cc04980bf018a29625f8c5f7127a07244a0888f037a0ebc4aa8bf117e70b944a64bf18bea018c0308bf10cea1be415b4bef97de25c25f8c50912c20adc1838bef12e21c5c3764bef8146028404180810e3a1aec5f6c6b70c761a2a5f5c6770c551cde445873694c3298403e4be981ce13925f3c6550ca2115c21e4be5865625325f1c0c7098d2f8634586b697bf1d4c02e4bdd8afe17ba5edc57f0e212f665e286ee948f291c4404bd7818e13125eac3af0bf12f4e397894c97a32b9c2fc4bcf87ae0e842164a5b8e6a296a5e6c33d060e0e225e5c3e109c12f1e5e388869793195c35d4bc7904a13125e2cb2911252f0e1d78bc18bf22efe57284c2977b084410a851f0a3a045408c843b086e2962404c88910112eee1cd846707a52ee60da82d105752ede377888d0e9e226c5284b7d89722df2574c32f15d12ed6237846d0c152ece34481f30c592bbe1fe8aee9763048c2964baf88e20f325d6c3fb175618ac27c86890d0e03dc0484bab803a0fec31586310d1207e25d4ca310a06287a5d3cba71406140c4ff4ba78a0a143450e4ba588e20f4a5d1c6890d712e8604f80a312b2258428185f0973f01140884b9d8dba160c5164b9b89e6107c27c4b9982fa06241c44b9786560ae25c4c3f30c552b4e2d185e88f5b08243d6874915a52bae57586c496f729dc35f4b57897610c259dc6bb04de1ac2594cb490d7d200e43c880295df1a1c31547cb95de1f2a593c6570c152c6e19f8b7495eb19644724aeb96122aee571887e95071d2c4434a6387921362458cabb0c31212e0f082d8905b1d3c41484e090331bac3fccadd11191f0e3a788630c391dce00088b88e7f2ac427045c1910620b2246ca6509c1120644e8828881f1cac36a43e9952a215a028cb8311c9000e03e83490eca21dc3f140018002039c46285c111da039406e88cd00061c6438a88e111e201444608b3b11e1038e531883c80a300940118af715060644088877f0e9222f43d68b7a8007233401280230d86221c3a587810222014400188c080a31b0c44287490f5a21f43a7889b119a01444588027004622a457b82df067a0b64387870d16ea07842cb81990f221cd43af807d04b62ca202ac3e10c31000606e85c111da000414688c5119a000e14788c906960b7445e81e115e900062e088ed0006231446680dd1182236457b80250046000438987150e322d5c47888e10222064454140018b8223b400188c5119a037446088d915ee0cf402888b1004a008c00088a90d8621f443f8885110e1d3c3a287490e96226c40f88030f021c3c0888175109603bc0cc877311121e42029c47f0901000e2e088ed1182038c58d88cd11b2014c02888b1004a008c5ab811100061c640cc87970e7e1f0c45e8b2715ea) (ReplayFast.packedGroup 6 0x2f8600d83fb01f213e23a2c89118e91bfe2e680a3013e017c03187450dfe15d4625857a8dff2f844b68c770ace258437f895c99030f8463fc4e10c322a96539882e813b028c04e88f9010610c421983bb0805218e552886298fb2b7c3854be198fa31dc3a286f701460284040808316062f8237ec08101061a2c37e4c7d8e3a31da63dcc430e1531de2e6874500be018c63b4c79867a0b5263bc0a3013e15e45e985f098eb223c3754c738d7e2aec2614c718c862e02625c7230be130be33380a301421c74610c6410d752cb62c1871918ad21a61eb84f08e8b173402f80630a5e21a42da85df0e8a25645d084fb0a0225b44aa857b12a2226c4b28c211659309e1d084c29843028c050808101061bdc60fc68b0c6a1aea596c6670146028435b489b875e20a62618b2d103d1d16434895d00be018c297874512da142428689550af624e44a88c2712ca0ebc261881d113a20a444d858f186e25a46258677184225040638c1e984f1d144b6806300be21a4284857b127225544ae85df0a5e163c613894115422532613c0c7098a30bc40e889d10522fb44a28c270da52a86050809f05ca2a823a2c95d0b1e1d12618c6430d751d8e3b1807c948f291c35f478795b61afa3a2c86912ba177c47a80930a5e30c4361887f110221f44488883113a207c41b88a11052147c385870f09c2138c132848b02e602b403e876111161e1c63889550ace1d144b84c71898a04e417c811a9863177c2978715129a25c42b38955127230c43624c6f8c6a182a434c95d00be018c2ba88690af1318e33b8c5795921c2a434c9610146028462b896d0a1613fc4a889590b021c74434863b0dee1aea434c96907c21384417887910d2318c60a86fc98c70204041868a98bf16045f64c5792c21bfe2c1871916521c6405180a1013e2284385870f0cee0cf44a687250dfd314e03e876510ee1e5c0cb46ff8dfe1ada429c85510a5188e1e1860b0c460e7a619c74f0b892fce18386ee94f30c24377474f890221322e6cc330b9a315c4b88c5f128a1d3c38987170e2a25844b6894d0a121b4431d864716c2190449e896912a225044b281e9039224e4629804509ea08241eb8a788e9f1734631874f17e62c2c4b64bf398c6315c4b8857f0a5e1d123a7cc6318be315c4b8857f0a5e2fcc4b6874581460284360887d10fe1d3c3a2889b111e1c2c37586770cae1ada635c0a3014231aa5f9c945051a2fca636ca951119318e041807f18c531963fc86ee98bf319462b897118be2a5c4b64c6b8d761ae432b867718d31bac633c7f90e15319662b897118be25b438a857f0a5e028c050808300fe21f443f874f0e8a226c447870b0dd619dc32b86b718c71744630c5270b5d317e2e68c5d89fe309c60d86d498b70d2c4a44c599626213a62bc5cd010601fc2b085670b5d31563a386be98a701fc47c8063116e03e400d80b3079e1362628c1130a3d313e06982bc989b07242fd45cd80c6017c2e685270ae91bf605180a10d721bf435a4c4b8146028438e863b0d71312633b870a988f195c2fc4c458146027461dc3f50c7e1414218485d8a0a1b5a3a4c1e90c3517364aa852f0b9a174461d896d0da231144a08641127a25940e4864712a20ebc549885d0e92208c26480c712711f5644187d4988b2d844a64c439142219e44188669877255461d89410a5e30fc49c4c41867a1c4261fc0c7187b2f1c3624c3b8ba230ec37d86df129a2abe050809f010201fc557836107112abe050809f155d30ee619806300be15f42ce857a9873199c3064c3787c20ebc61ac4e114ca130a619c08300fe149c2d94c318142027c43e887f0e9e1d14414881f111e2fb42628945018e250416f838d060e0cac4b887150ddd1bfe37f83888e8f1d1c4404c2f8c8a18dc4a8896907c2123624684c4985b07241554c2b839217f2614c3d708552fce5f98940984f0b8c4a64c25890221f2611c38912992fb607384e2950720c454186c4979f2074073874f1052138a5e4cbed179e037c5e489610a1a142449c895112aa031c1d78a931282215c42e874f0e9220a444d8823098614bc6114c2189c61c4406e80e7067a3082611c0a30142027c39486b90bde19dc2bf871109c60cf416280dd18432c844a24bc997da037c2fa8585184217ec42b874f11362f2405180a100c60184389871d0e1619d433b86b497932fb45e486d297db037c3238bed12a217ec42b874f10c63052602c52f0bdd2f3e6118647184614344b0858501be028c04e8c21180a2074411874f0e9220a442e84e1179e17fa602c50b12aa14344b084c50a8a14c46024c2392a2307e06f8c1f12aa14244b0893901be2f242c28bed0bf6215c3a7882910c6226c2718c1501ba039c4a282d70da60cf4389870e97db028c05080830102195c61086c917d92f2606f80a301421b343678bc90d7217ec33b88570e9e20a444d85850e22138c162894d05c62512610c65912e21c745e44c1f875e2e1260ec6bb18371cac4a64c19832617223a9c05d087a20243a94c1796f617ea60ac63b17fe25a2609c1f50c6530460fa863098172f541d78ae6980b257436e897097ff0f845f7c6790c312f962c2870a81bf037c4a64a45967e1bca06fc0df12da2914172893d03922502522c0df12da2a6406f896d127a07244a085f50142027c03180610d920e3419586750c76))) (q (ReplayFast.packedGroup 6 0x22441cb47c7912220da3ddc8910fb91e3e44e883482f31fa40bc414b8fd2052a3c1c7e90f051d9642a87648f1b215441d476790aa20c2133c87904cd0e5e3f583968ecb1fb41cb429f8f8e0a7a3aec7c9053d099e3dd826682f31e3c0bc414b8f1a052a03ec76700f91d663b2807c80bb1d7402e47578eae01723a0c75900b9002e3a0800a8e7b1cf4005473b8e76002a548c03115212eb600b8bac9757005c5d541eb806a07aa684c6c3146932ae0208caa97c3005c5f04aaf86562aba04ec50b0139341e31c8cb2850702641414197812e065a0ccc0970331033601280cc839f009c0e741cd804e0732077c03501dd07be01b81ee87cf00e41f343b580520ed2544c02915110ece01483b28957026c25544a9813612a2023c023008d032e01280ca9a0b191442e4d0385ca2d3a550c721154111be051846e972301045c84baf80622eba5d2c0311749100e020840287ff01041ff4401808210021e8c03107a112f605184bc81af00b406b40db805a036a06cc02d01b10a2e050828a8343027c0d041a5813e0692024c03b0091069e04f81a6951708ac54541a3813e068a53dc04114f503e601e80f881f700f407d40ff807a03fa07ec03d01f907f601f81fc83f300fc0fc43cd80620f320efc02f03bd07fe01f81fe83f700fc0fd43d380620f4a1e7c031079d0f5601883d483b700bc0ed41dd805e07720ecc02f03b1331604f8cc4983b119c60e4bbb80622eea680c06b067533fe28985e899fb168c2f84cfb833e0e3267cc6b3092a1aea67bcbed12fd33d638b8a1090eb21e443a488f911e1b0a679cbc5180d220e5648be48f9b220c3e64ce58b1e283a438c89110e11d860a683868eab33a433f807d0ec2222c3aa8ce50cc2197c02e4cf1877a0e7a447c88f10fd33be25c85ee99db051c377475f8ebe01f2675c40b09cd0ede20a841707220eda674c54b19cf0c443774ce58dda1bac188830f0a920172671c34719c3162c387475b80ba21243ad4cdf8b1e138266ec535141d336e589882a99b3067c1c447378e6e002a52ec05d14ba1efa3f9c87b0fe51fc644587f099af19dc38484e707ae18ba66ac4a307ae10c2669c67719a30f5c3154ccf8a6a1baa666c0e712fd332e00c80b704420c12447c891111e1bb2664c583198f19e43854cc582f605340d14cc395b21afa660c3070dd932fe1fb84f0997b1cbc25d86b899770f1c3054cb983c2037416d4b8b8cd62e2a3fbc8890fed32de52889c2996b07d416e4cb387e618c21adc189031a2a321acc35b01160d62658c3e1195f1b0c61284e6990f224c428854b190e1bba656c3470b321c3a655c3ff0922127435a4ca9860a09d41104ca78ae215bc0364ca58ad615b40364ca380d201ac19a4ca1831a0d7264fc6c1193b2b6430e4c9b85760adc0ad80d8950b2a1464cc0310c1d11be23784bc916301144584b5b96b6104a5b3c03f16cd325e1d789ea992b00b401884d89927276c53389d8992314145a64c8f875e06ca646c911012131de1478c6b851a270262ec4ff09ad312e0c484f898472dcc104475f91121d7a60ec39b088d2fd630c83e90bf12ede016803109b51dde63a897100c225b438a89650a5e1afc37ec87f1122223c40f40ed80fa03b43b288770eed06ce2618ae50bf9018637f80610ac2255461789650f02156c4b08bb712d214bc37e85850c8e30dc4a840618dfe25c40d9855712c21c5c37f81b30aae25843c0852f00c22fd43208c15979225925fac9711836161463540618a5e1bfc3c08bb70366155c4b080610c8225a44b880a30142307432b867910322f92030c4df013a25444b880a301420204030808300c6259433a868b0cb21ad46118c14813b191c04e481f8cb21baa0d9c9710f022edc2e680a3013e017c031852f12aa15f439485f10a1a24e44a8896907c2312c4b280a30142190435d86b90cae19dc0d9889110ca18620d9c81f111e21c426184c50de619441d583a3036608b45fa4c4b875e130c40f88910ffe323c2094821910620825dbc63b18362eda42dc88310b52ede369894d05c60b944a2828d12811e0637f86dd0f011df6441877c9743312c45147818f0225b42e6897118ba2edc3898717174131763c0896d12b2017c03184ff0a0615f25dbcc5d128a25c43c0896d0dfe14bc63b89410dc225241848bb70cf225a44a68c838e562c0a63bc78112da2534636c72b16c131763c0896d0b9a31742da8729174131764ac878112da017c0318c5d0af9103e171840e984731b43754801910620023c0c95918ea1e02440c4fd149d1e064b887150d8625c4297871510fe224444786ef060e220444188a11846320c35e86ff00be018c5e9857d0e621e044b48c77128229e46444c778142027c16f8383067a31da3c0c52f0e2a21fc448888f0dde0c1c44388550f021734646894914f2250416f82b90176133c2798a4f127203744a8810d191f011449e4c8d8dc21bfa611c9710e2a028c050809f0a5e1b0c43f88811122220c44788a10dd61bbc32b83070d6e19dc53f833d1845320e4a2897119061c5436186ff0a5e21fc44088911106223c45086eb1912195c05180a114a219dc645c6b50c6a19644b24c83928a1bfc641833f19131b844a44c8782821712642c6790e91320e4b489710e2a1b044408883114231de33c8a7e98eb1b7437f47db8fd21f6a625ca730c31) (q (ReplayFast.packedGroup 6 0x1dc46958d7b051e26f46becac9124a1c2c4d486770cf226b46be89ba9aff20b443e4d7d8cce1acc316860d051207d40ec4d7b851e26dc4de8d6313691dc66a285f51a56190414789b1136e26d42988d791142227c45288210b821f1c42984c509861384271851d0a3e170c2e280a7072210dc08a840702020ed406587710fe935e649289a9158626b26bbc1f9003a06d45424d7595621c2a6b8c0c70a6213126b2c16d1ae235926b9c29513a935c6695828f136626b43208ac31352249445085c117da25d26b7c89f0e1535b624e83fe9ad718dc3154d698c8218326b2c16d1aca359e14789be9acb0a3c4db89bd136a26b446189411ac6199c306860b07962ba43808b2d194e19dc12286b29ac72cb433c863513753586333860a9abf0f0c1cf4d5d8c6a18aa133c491097905b6177816d04ce3514695828f136e2304481893f137a26d435f8b2d10fe21f43e3848115ba0a6c14e84e109c61c3c245817306820be43b18525072a1cea58cc34306822982133cd2b1a8a099c6a14a5d94ba0a0a140c6d505c625ea133c76b16320cf4147898f16ea228444f88a3114a17043e3885309c2138c14d8295053a26a4140851d0b86147c228811504cd0a0629b853304cf26b406e893f1206230417186d505b225d428581e101ca26bc1ec83dd0e761d8c3ab82810d02084c1334d598cae17ea58cc28f1ab22dd445085c109c60a5458c4d5b85c626b26acc33f135226b417186d31aa622842e08d5789c6355606e82d69aa71c2c33c863b1375046608c8a589aa30b8c6a7c63b0da5353631f86d09a97026c04b85c88ed70a3c4db416d8ed60cf40b6495d92ba005c0098015101534ee1da800b0fe905b669d816c9a931b0c51d4c938d8628b20b6cd2b13c2276c464890b13c626ac4ef89dd0a621c3c64988a115c61f1c2e084c3098a147c1d480c9018205b269dcd3b1a8f0a3c4d84d3b9a5634ec6a2c28f136534ee69d8d43851e26d269dcd3b1a7f0a3c4dc4d3b851e263c4db88c1120624fc38785311142227c45288210b82214c26184c509c617141d883a9027e029c69f476b9a761daa5dec78f10de2ef43284d3b9a5634ec4f089db1192242c4a389e31356277c4ee853119262b8c3e384c3098a147c28e83a9019203040b6876709022294426870f0e1617140b4848704ca34b6696811a82db138c0b6811b05221cec3c44c9393b627844ef8531128e242c415884f113e138427185c30b8a1c3c385847d02ce09943a1875910361e2c6a1851f1072208464984c3080a0ec42544d4382ce02b409b811a9a7734ac14789b1131e26dc4dc88c1120624fc4da85311a762b8c3e384c30a3e0ec41d48115023234fa6a0c2f90e1d34fe5ac829b0e761d5c69ec65d113934ee4d9882b113e138c4928b1981ba26a458c89ac9a73065c3a087968ff700e424183e700161fea69bc5431a6b0ec4261476b8ed634ce4de8d2f851e279a3b5cd2b0ed627844ed890b128e26ac4ef89dd0a621afc596887f10fa221c57187c709022b7442984c50a3e1474271870f0b8603240608d2e8ed734ac361887f10fa221c57187c709022b74429870f0e160d0c1a0828f0ed534c63c881969a5f05b408d847b04ca34b65a08a488ed726c44db8903127e26d44d9853109c213142e2851f09c6122c09f80a9020229243b580ca9a57349c5138d298b1e2872693c5830b0a286a5cecb9d1469349606a83290571348e07384e69a4319644e74d1f830e04ba68ec0450419346e0c081a29a332e2c03683cb0c21345e13a8279037534560f986329a27190c3054d118c7a18aa687c041007a13d2686c49b0805342e49a89d699330cfc4e14935924a270a498c6590bf124b62fc8834925300bc64c4925867e1c3a490c08b0b6116b6017802d057516ae2d6808d0b55247604480850b6124660c580fa922b0f142154911851e26a2482c98301ce272a455c8ab120a1baa486c4d902ba1352484c0f505ad24163768309136e14d44da48f9803223e2480c069025923f6020803f0c6522be0db88ae91f3034c47bc2bb0572092c0ed48f3879e1352455c8ab0dd5237e285863f0dad22de28586450dad22be11f81d89157278429a89de913b071c2fd48918e2e2f9200fc8db003d222e46b888a9113233c444487b918e21ea43cc8f310f121de471887690ab23bc42a484991a6212241ec8c3107920ee45d883a906f23ac41b483591ce20d2418c8bf1061203e465880e9017237c4054091916e02423f6c8b70fd91fae45a87ea807700ac01d47e780421f9a024c02b0091011e04a8033008d02464578090802f005c0484015802a0242009c0130121007e48e801e9117246400f48899222007a43dc909003d21e649a801e90ef249400f48559262007a424c915003d20f6482801e907723f400f4837925a007a41ac929003d20c6480801e901f243400f480b9242007a3f6c8f9003d1fae47b801e810f021c00f4085810a007a020c041003d00fe01f801e807700ec00f47e79156007a044c089003d00f601e801e80bb1f9c02e400b8fce002a3b8c7e70ee101f6424807c8fd32124407475990ee1d623a0c8770e811cf643b873c8e7721ec39d479d90f61e723bac87b0ee91db643d876c853f222c14f47e1911620f23eec88b10151ed644587b48f37222c3cd476b91161daa3e4c8890fc11ece44487b2872f) (ReplayFast.packedGroup 6 0x37de49f8903118219946fb4bfb8a5e15fc2c285b90b6e26cc27f8a8d160a317427884d501ba02ec1eb83a1083a25d44d7810b17f610326a9c14b136226dc6a98df98b0a36644d94df794be292431d8b8f13750476147811d1b9b22845a48dbb8d7e26f208ec28f137a00240a589b1127e240c46089b712ea1b0c43f888716922c4c429811d0e1e321c1a18341045e15247008dba845f1c3c1a083430dde1bac2e18db706161174530411d931e1b0c4428b1f10fe1eec5898519127e240c460857f0b1616242c289b31b9a15242a58df50e1a37dc5248b4114be0c2c376822f05fa0a7408e4df5927e240c46083411b7736ec5244dcd8b0a26cc2c4858b0afe263c3618885163e21fc589893f1206230437786eb06160c346e6870d1bea37de12d868504c626ec1058881008a26ba6e6c5890b1624fc48188c11bed36ee52f8d0586161984376419798aa065a44cc88d0f1e129e17c851e874f0c2c377414b936e37e44de8dbb1b9a224c446889910b620843be880115ba2dd4386870f168a25d44d68d97136e26cc2c58545127e240c4c782c11c061d8c3ba8d7b137238140a589b70b1615144c78dfb127e240c46082e31c0629241d38a5f1372341425389ae9c070b8c3428d4f137537364db8df9137a36ec2a286ef0dd60c1c185830d1b9a1c3c45088a51042214c6cb88c1127e15142e1845d14be20542e28191135a0b8c1c3835106a637f423c8d7b1c0e26e26fec9410026005c00a883c9b9b26dc6fc89bd1b7637346cb4dfb936e16242c5893f120623046fd4dcd936e16144d985890b1615144d686eb0dde0c34185893f120623041718dff14be2924340870d114220846bd89b914ce26bc28286d89b77151449f8903131e0d0c19f8341135226b47018893111a225c44c885b10421df456e885312ea36dc3af88131b76170c6e68dfd00b6381e53384a89b9b15142e28195120624fc6db8a491182297c6c789af0c8e35e26ddc90306820d0c49f87630eea26b419f89a90a8a16147038dbb02970c340628195029637340854e079bfa38160e386650bf536ee481893f149215144608a5f1bfe37f41d3ca4914be1d7c6dd83b1074e07042ff4e03935a0cfc4d482e306820d0c19e8545127e240c46086ef0dd60c1c185830d070e06446ff8a5f149216242e2884d15ba380633f870a9bff198c6fecd7b137137e64db8545127e240c46086c310fe21f44438b1315ba214c37786eb1b6e0c2c1868df90e1a1c3c2c58dfb8d0237d20cbcdb70ebe377c3c8845d032d37e649f890311820d0c6fbc3411beb292432f8a5e99bb151466e4d318ebe04fc6984df3808a043a6f8c259041537be25283dd082937b60b98169021d21062a88741108137ae00a88309bd3005442a4d8f8a92363a6f3c0a709c5377e52f8ddf1491379614486ba9bc719e451f4de18cfe1d7a6efc5891b6e014c2a48d390b91008e0128023000204326eec1e105b9376e20b894e9bb30f2426a41bf837e2962056c0ad09c5375e1e184d49bab05a42e24b338b2e2cca39fc5970e7e2e3a36cc6470db137462a28bc514f136de2c48db6801300241478dd09ba718f45b64dd18dba26fa6cec75f149236745e383a7818a02fc5ef83a70e6d373e33c8a329b9b02b40774dcb8cf229026e4cd6b07f62a126e3cdc503ea13e42d38dac9b8b07d41fe8dac9b870ebc2634dc1812a02641064dbf84b6098c1024dbd8d0229226ddc75f14922f7c6ce83b1099536e60608bc6874f0e9c2614db780a6170a6dac5051a9936ce1d784ca9b63078439a4daf83020e226d6c017002600fa6d5c045041536a632884570ca9361e307860b036a361a6d3c045082d369631a860c9b47196c328416d83921802004c16d00120a3c4df8da3137a1afc4d889b7136a14c42c1887f10fa1f1c56e8d419a82147a6d1c9b1136e26d42988da3137236944db89b50b06354a6d2c8a11042130c1d086411ac1354e6a98d789b4714c42c1890311820a544d48da30e1e0be44d6851f05c620e436a88210a0a130c1d789ae9b470a7414d85311142227c45288210f8e214c261851d0b860ea41d883af08f6296c6d0c81309512f1e5e386c29a6b14e469a4d9f8cce18426cec5470a86297a253c0450756129c20b4d9b8d021c325fdc8030efd24a62988a6680131dac494816d051e26e44da8583131e36644de86bf127e240c46084bf10fe221443e8b59163e2b74387870b06860d0433f876300fa1fcc3e28bfb001207042fd85fd0cb619741d982831a3a25d25fdc7c7053a0be45fd873a9b3313fc36a89ad05c6365e14a89a89b2b1b0456f89249b270d0c3874d8192ce24ac53049298ed624a42c18d429afb21a430c4197832e172a6b1c1e703c6292a494cd8102da358c51b8a351252364451949298c6a2b244b0870b0cee27cc5b689289ac736040b68d63134e290c6be8a411b231b0443e8add198d35f631a8ac90e1619dc5b6862b0c5a282c1fe81e11b0a1afc4428b1f131a0114105827f0d71358e14789bd136a358c6be45338a66363e25385c29b1b220455f8b6d093e062c2d749299252199c577860b1b0a0f2c35d8ae90512329c3804d8b8d8628fa6c4c60f0c16361e12681d89b0b2ed425e4d83841a082c0d581ee9b0305b4592c4ff164935964f582e313891dc64048bde82db05b46b287711acd35ee3208ac28ee3)))) (q (q (ReplayFast.packedGroup 6 0x165c1ee84e09dcf0ea439d4ee58e1e2d143b44ee38e6e39ba5e7cbd70b1e2f3a770c50309e53b1e018802f0c82183a36cc72b0db1231e763802d005e231c461831505793b7e1108edd8d1209c4316492d91ce0044007800d0cb224b2463c28d118d3b6e4758ed98c6a183a76bca971dab2214769ca73190905b6331816d1da3117c3754ecf8dc2202a766c6c3184a1392015c031005612ec28084329d970044007800d0dbe21e2755c031005a3aaa764c4ff19293a4674888789d8f232c14a88c69d8b0aec1b182bc9d870e4c21e4ec1850e0e2245dc0c7117537562c38dd49d7f03ac2714dd191c60044007800d1ba229e44458ebd8a5e2eda75dc7410fbe0c4a75ccbf305793ade38d86c29d6b00b40178eb386560af2758c5ad118533861a18ce088b7116422d84c29d5f05240a284c49d5b0c244474eab8ac2136a56acad50bf53aa6343862c9d4f072460b4ea58a063a8e3968b609d4318ac74fc6310d1207e274ec011001e003461588309c7b38f40864e9b8bde1b242f54e998a1a2d3274bc26514c13a561d883a914b13a4e5f68a6594ca2f5a748c6dd10153a3e27d84d69d1b072c2fd4e8b80d2019c33a4e8989ca3a1e552861c9d0b0f84022861d1d07201420a4e818c8e10ca73fc3e307ca292a73ec331066601b2201c3990805097612e81af042d39ee42d85fa9cf306040d04a5788a60eca43bc961002a004c43b41c38386295a63cc70d03c231e273bc30f0cca1bb273ac2e105a939ce01c8a5f1cdd39c60c180f89cdf1224736c177149135ee3958d7a9647135c26c815f16452a3e6928a8e9cd7181430384769cd30f146fd4e67802a005c01e4e6582be0ce2731c593171d39861e6861295a712cc5694e5f983a14b272ec4f509362e4272dc50915813966320860a9caf0e8426a4e55874231ba729c3cb18dd376e04d80951bb539461418d829c9f163c50f4e4d897217ca725c0b301ad392663186b69c8f0a2435b4e458ace155c5174e4389c630943614e41818e043271fc10f1c7b1e0c4194e3b8e5a2b0271cc52f14f138de2a7854d163138d6446878f0a3938ce20e8399079d38c62ab84d69c5f050c0cc4dc3818e370a3b4c7690b3538b643380549c5716942d18dac9c5300cc01b892703920822713c0c7173d2c763388b1c8b9b389c04f80a30b9a17ca713c09f014617c2712c5071c47159c26b4e21807200d42724e1f841a082412b82829c3b017440d4e1b8f2e066270cc0530912105270bc9f7110227ba70ac27f0705293e2808a4e8013002414783a70e5626b26fac63b0dad36ee2a58d9d861a1bba682c851190e363c5ef4c598b82208427181010989297662c86ea874f384414789b7131e26f41d38a5d0afe16144d98d05135e1afc43e8add0e1a365c35f8885163e21fc58985890b1619e4160893f120625d40228d9d04c7096c131820a9b3b1d7c3b187bd0f4636746c14d059b7621f456e870d1b2e34146efc679137537365648a7e94bb0e9c6e6870e874f26f449f8903118226dc4c78343067e0d044d48a5d0afe16242c287090ebe1d8c4d987bd0f4636ec43f888515c62c4c58f8a7312ea0e9c4d780451b3a360c105861907b60a746b14d9d850608d46bec30b0dd90e9e4c7893f1206230468289bb1c1e35f44d88545074e36726bec4fd1af934164a0863d07ea2eb460884f901ea20f252ec341068626f449f8903118226dc4c78a5d0d7e21fc43e888716922c4c56e8853190e363c6fa8d051bbd37d635f888710a62d24643887d15ba21fc5898d8f0e1622144018343113237d252ec98f1b7621f456e870b135e26f44db8a5d12e9384e105820904620a0a52ec6c1110e214c43f8b13169224fc48188c1190e08bc2a48545136229743418b1906161bb432b866518e226e252ec8c1127e1b04443885312062d24643887f162608bc2a4887d0902221458f8677068226ec31e8e1516c6122c7098b6d0c5a26cc0f084e7020a08241188a5c9c2b341458c4e138cee2d8c2458b6d0c5a26cc0f084e7020a082a708c28f001226b439289be9c1f078c30d4e0d8736119c1e74e0b8c722e02704c3e109cd381e6cc840c9c070f642704dff879237ee27e84d497431a0c1ef8ba1171d37e666389f69bef2e4426c4d9989021ff26bcc505149d356e24b84469aa71cdc7004c398c6a30e25fdc51f08aa1492455c0450825229e0c380b8913301146fd474783ee18ca0bcc0dd0219052e0f882d4823b053c05a80d6815b18e45b6400980120a3c4c789b7029626c405689b50a6a04740bc88a1113e229443388531b3105e64db89b50b0614d417789250e1e35e44d48343068226b46bd89b9113222ac3778dff061a37da08ec9bd159226f45e289b7136a160c4de8535127e240c46086ef061a2a5c3a3822e815b0a3c004814b136226dc4c7811d1aa6228444f88a5114e1df440085c110ce2c4c4298d990a92152c5fd8d97136224fc48188c112ea356c36986d509fe142c4d989af008a37bc6fc8a5f0eae1db47008e03149203940c98179021202b40664e038c7626ec1f086850c3138061a18341149137e618586ed0cca19044dc4d99962624fc46086ef0dd60c2c18689ad1bf225d46cc89b30b8a170c0c9845d14be365c49f890315860b8c36a850b135e1294524863b13760f840f3861c9aa70a3c0048d53023937ee029848b0829) (q (ReplayFast.packedGroup 6 0x3c864a280150026005c43d4f1f91022afc0c580f89e3b155c7474f1b8e2a27ea78cc4bb0e5e17ca78bc029004e180278ac62d0c560fbc0fa80409e270a6414b873a9e23062407c4f0f81a60354097483b9272005400b801310753c1e0c480fa9dfb0a544ee4ee3884e2eba547c39109c110261d084db017604446fd840912a100360068a8e9cfb003473e4e2b801a38aa733c00d1ccd2c760068b1c964700345914dc5801a37126d6c00d1b59371e0068dc69a33003468c4087801a021a48ec00d123902160068084807b003401e4089801a022201fc00d007d343e0068d0e8083003402048fd801a23f2653c00d194d2e2e0068b8a994b00346524c9b801a326a52ac00d14a92ba60068ae8950f0034543406d801a01b2767c473079d3b2e2c7870a9d9305440964ec7844e0942755c32b06da3aaa75ac155071139b60ac81a28fdb1fb416f887b0dbe0a5440747ed801a1fb4392832b010a00fc01e80871cda0a2475a8701194e0ae475ec15d01b13ad63338eb183b60ada736c72506561b7c73683849d57055415c4e6d85b20d8223fc47f1cd93a760ed82bc9d2316142e141c387620ea40e141b181561c2c38686190c360e440d882611dc5396e25d863d08592f76272848909c5234e2fd889d11a52aee072859909c523be0f388e78d0a186a471c4e317ba042a46bc1c711a7070452c402181ce042a008c70309c1003e3238ac2801b0084008800f001a234c44448cf851e231e36f880e907b14346a64831818e1b142d6cabb098d008601088ce8063031c5734021801a003c008887900421c4c01888e7118e1c5438b88ef11c6396c17188d70b5a20c441d883d018e2b9c4248e118a1a1b62461c0f705ad01963968e5a80430084463806511860b7c4674dd1902a32560228da71de6104a615c18301f50196008800f001a0084463888905c6215401888e710621b1c43f8b5903920a3c2fd880f00ca3b2a573c3af15ce22fa5dbc50d0da129961f0892d8b021382475c0dd05b9236e1f083af1155232e25d842a916b011477e42b58b2a1c3a032c0310cb2239a017c0f705b900b618880c3055500ae2cb8b8e80430044007800d106223ac03288cf0062239c463802b0c8e18f442a86c710fe221443e8b1315ba16b441e828f1d4e203c32b834b05aa07840fd802104f209ac471872f09761ada015c02b110a00b449688ca805b23ac03288cf118e0044007800d16ee1afc06e88ef11b620ea015cb1f11d60194467803111ce231c008800f001a20ec496880f06962ddc16a80dd03c2236c42a86bf10fe21f45898add005a20f40e48021040a238c13f802b0e5e03ec0ce838a805b00b401783150569008601888e7163e29ac45a8021039205b473b8ce9040a1d6c3e2828304b6096453f48db8022003c00685ad0db220f4285850d0a0a235c47188db0a8a2994540492d851e3ac2475c8cf0022003c006887911a73ad441e86df1e1d22ee19e870e901709ac1c5406580ca23ac01888e711a6235c1d78011001e003442a86c710fe2b8c467880b10f23ad441e88bb098d202e363887f16b200c449640918a7631ca032c0910022003c00688eb10aa1b1c43e8add10fe2c4c46788c70b5a20f45db8c9509f6238c032833d0696232c387858310163aac6e8887880cb325427d8011001a003c2d688c700ca0b5c07b81a3185621e436f8e11119530ae61583071d7a1bba615c3870d5a0e0a5dbc011001e0034475885511b61b1c43e848110fe2c4c61580dd176e3c047674bb7801e003400885ad107a232c008800f001a3c044058eab176e38e443c4c2b8022003c00685ad107a233c76388c691d7024446988cf118e0044007800d0b5a20f461588eb11163b247488e9d1d8f2ddc7874e9d801e003407d808b0c7607ea748c8c7001a0b5416c835301f523ae471803111ce003c00680110b5a20f41d788eb10be209426185310a8a3a42615c03111ce003c00680110b5a20f446988c70e5a20ec72d88d7075e031c5738011001a003c2d6883d118e1cb472d88d711d700c447383af1d3922fe0e48a928123233c0488a9911dd024645f802d005e3b1c01888e70d8e21f456e8885163e21fc5ac88cf039230ac2fd803111ce072446988c70022003c00686570cb221e43928f0711d63c4416b82d503c207dc102827f19f20e2c0be80909e23231c1a58f0f851e232a783c8c71e0e3c360f082d51e170cf4784c6790e193c1e64f8409041130ae0188c2b11cd3c16251827f0d693c0e1d285fc909703744254f018b1e138a77fc4b30d613bf61ed84129df7037419e82d69df3163c3874ef78b02138a77ac28f10793b6e2a284c29d8f0aec4614d9f82d205ac3874455818e3bb2018c011001e0034763885508aa00c438a8878806300c40178d9e915b09dc0fd445588aa3b1c4774455806200bc76d88cf0022003c00688311dea20f4360888514e619e4707887f10e22c4c018802f0c22183c32b86670c8621e446986eb111e1864327830f06220f6c22a88ac9deb231c016802f05be0aea456c8b5115a00843ab82930e75231e46388ce9de711f425547d9874629623ebc1e105951f4e02287d30fae1f64571880316a21d9c2618da7021e138c29784a317bb06445ee4ef18752130a777c53b0ddd2c0e38e8b029ddb14ec2624eeb8e522c0a0e2c4890c3106fe0e281be9dd3) (ReplayFast.packedGroup 6 0x27c04988b3128a25241d386bf10fe21f45898add0dda1bac6dd8ce1060e0c2c2a4894d14be0b7c1c1833d0e1a2d146de49458362258438d808100fe020c370895d0a6a291a204c6350c59018e698896d0362258438d86c110fe2c4c37586ed00fe020404181b112c214d44ae854b0a9225b449e89450e361b0443e8add19c612044428b1f00be259447a8093116618d464486770d0219fc524893914be102411b823312a208146e9806303c2256466b8b74991325145288c88881306c44b0854b0a921c6c360887d15ba338c4438b51110a200c58f88f5012622cc02284090d0219fc5248a5f0b6f08dc1198d1c881314bc0d8896111221c2c4ac85b70b72105420484169a63017c4b2808100fe020c320894d0e5635ec369894505ca0a346fe4c75836e076a60dc0bb057d2f265ac85fa955f00640da8c9a8dfb00741e9406381ba039c55f895880bf020c040807f00c637f449e805f12da06c44b087190dfa25c4550c6591d4d1bf6041808100fe018c6fe828f1e9d037e18d8c0c813b1a1453f82610c35018e02f896d0362258438c8aed00c625c432c809d12aa06c44b086fd0a5e2d6402f896d0e32305c2fc80df1cad23ce1d085f88dfb2c4c02f896d00c625c40d889610e32207a37ac6e112b902760d8806312e225842a2805f12da06c44b087190dfa017c4b681b116722582031c94d00c30cac03086df0dea2aba030cc75181a253202fc09d154225544a685f5183634c44ac8bc9013a17d44a68aa112aa306c030805f00c623cc26b8f7396c2035a479c01b11e534c6030805f00c6317427f8f3916c20f3c62dc01b01ad311656080f8813b2a844aa894d188a1cac648809c988b2a844aa850b129a1cac6a64aa18362258447a809318b625a455089710e2e19642a286eb1126223444b882115ba214c5338951188a25642c28b75112213142e28db71baa099462c8d309543316c4b4894d010201fc0418721154237f431d8f750da5316e041808100fe25347b98971154237f439080a1013e3dd462d838a9eeb0b8c7ba4f738cf225340d88961010201fc04185450e563dcc17282e31bfa3dd614689449ee706c44b087170142027c1c5838d067a3dc61838c650e193dbe2a286ea9ed703ec7a247458b0a15143a284e09ed30ec46394c8b8cb2301c2fd8307037a0ada5e9c535103d1dde0da81da8e7315fc62b46ff8146028432b8c8a8b9b163c5e541b197a61ddc37f81b112aa1ce44b880a30142027c2e685ef0a1215fc4b6894d0d7e21fc43e8b1315ba1c2c3878677067a1adc1c48cc18cae33023bbc1b112aa1ce44b887130b9a14243bb46ff836225542ab86fe982b1c3c0b984e28e8b1d1441547818a9e1bba3aec54d0756130a0d8c73912e206c43ae87778e2a25b23aec1b10e2617343c089390146027c030850d0bde25442bf894d1ed6020403f8083182a35ec3698945127a0b940738bed008a37f441980c70f0604320d8cbd30b9a1e0449c84df0e7225c425f88f50146028404f8093116606c42f7857f1ed21c3c385867704ca1adc35c86571ed625b428987770c8621fc43e893d12ca2d6458984811666305c7028c4d0dd62aec5f684e3038238dc03e80e10eb93dae3c089390a1a190431d895112ca24f44b488db07c220b43fe4f698f02028c04f8bd3036217bc2bf85cd127222842e08b4917da25143bb8c151af625320d8c06112da2b2425f8bd30b9a1e0426f80610a261ce44b881b10eef1afc4b641b18a5e23d405180a1012622cc43f888515c62c4c53984c509861bac3bb865712d21adc33b81b08eef14bc3bb86eb098618e45934b3389022b745994f5583aa0af23c0c9590f0225b43948f549d2f228444f882116263d342614b2787422c9a617cb3f1dd91e0649c8bd30f02256439c897111ea028c04f8093010201fc45980830b9a17bc280857f0b3a25444ae87150a761b0c5e3887f10fa03145718b130f8e2b742618eef0dd6147c28e870b0e1e0eac11d816f090e3a5a39cc723185e25b47b586570b9a3dbc4b2873912b213ec280895512a20ebc362887f16b23dc239cc0a3013e3da42f7808300fe137c39c4f7181be18027b7c6671ed530be2e6850312b230bc60a4f6d8c6a1a2a7b5c083010201fc7b48701129a0cac6fe831b051e25227b4c55b0dfd3d9e15d80b319353d960c985c49ec71afc7b0ca770bf93d7e32c85fa99db2d7c589831119da0aaa7aec51d0c961c2a70ece1d09513d6e2bf848117953d662a28f57875e17e453588950dd53d5628185cc9ea720ac5f64c5b851a0a3c62d89449ea30ffc3154f4f8dbe25227a6c3a1164e1baa5f5cbeb18f93d2e32b86b4880710c42018432962f0d2c16f80671e92053c0aa8305070609a458b82b69e930b7c15c4f47990a27027a2c2d9115a0b5a7a1c15d175e3d0600d80d89e770aec15b815b1e753cfe18e831f00d93cf615d82b70c1a183c0ad84731e77093c0364f3989fe135279bc47502be01b279ac52d0dc205ec0a6812c9e671a1c2d184a09a5b09ac35a478b8f8e147428f870f090e05bc054813904ca1d643b1878b0e760a6c08d413d8a4a14740b7813d1a593cc63808f2f89b6182415e4f2d84261952795c4bb0a0e17a2794c3d707c22724793c4fb09e1300e3318c029e4b1cac14483848f930c2418783490f922f7a791cd8f0b861714252814114c1))) (q (q (ReplayFast.packedGroup 6 0x11b423885f2a0570d441c55029860e3f5c37790278e2a27e2232c3b9085a11941cf50258a0e407a811c0f309f1046608a8118a043224c7d6501f8c723e5280ec413008a26327c8c01303ee3e4280dc4d9121a035a80cc28f13ad405e1fd8040a02b322431850138c661a1c3448014a02303dc1a982dca00f0ff41a98351200d403e3c1817905b9403613686b6a01703d427c500986a6028416f83511b020b62803c0151ff1400e16990030c6540160de87aca0071a1c3448d80a0031ae4358824905153ffe3ce87569ffb2e2c35a4ffb8f4a360a7fcc3fb07fa004c0204ff782ae06827fac0170026005400f4ff383ee371427c4ef388263bcc20b4ff180da0f2c26a4fef9936036403381da9fdb2c4c6674feb808a1b1c5a9cb5302191eb602287ac9fd318b40fb86fe9fcf12441ff4fe5851632aa7f1c1d505753f8615d82b911ee39ac7eb4fdf83ae3cec3084fdd96d2171a6f0c6811bc13f6e33c8c809fb31ab434f82509faf0ca4193806c9fab14c45e34fd398ba3ce40ad847300d93f463958c909f9f13fc2784e798be639e42f44fcd8482088a63dc67918f61cd26b6c62d1ada18c27e5c70d14a20cf44e482d505be35127e4c04908553f1e35585ec9f8b0c6418b806c864b18e437f4323864a0c8c0364fc385d60ada7e0c34b05a93cde2c78c8080bf017c79b4f3b80be3cea79ec05f1e79003602f800c9cfb017c73e4e2b80be38aa733c05f1ccd2c7602f8b1c9647017c5914dc580be37126e3c05f1b8d346602f8d18802b017c00a401380be004a00bc05f002d329e02f8ca69717017c5c54ca580be32925d6c05f1759295602f8a5495d3017c5744a9180be2a42543c05f150d29ee02f8a7a80db017c0364fbf84763aea659c63d19653ef602f85630abe01b26f4c05f002e37a27ddc49b093e304a7abc6591ead3ee64e681e914653ede5648ef89e7f017c79f4fb584963ece0af83369f63093c12682be9f5f1c6435f888710a621f456e887f162616142a2889119d2171461f8db70e1e367c1328b669f5b151440f4fab8e2e3dba6f5c05f002e37aa7d4c05f1cfa199c65d4c8d80be0b643188c8d0c593e9e2798fa5816603e27d1c33f13f6340c4f44c23984617f27d0c3df094a1052703ce0709c93e7e26b84db0a0e0f3a7cec05f0aca15a40364f9b80322a7c17080b311ed3e6602f80150026005c4074f979e36290a22dc8a110a2161444887170a8a338c01586850b86321c37786eb1492116c11d8a5e9f2b017c1e48dd90c16183c4868475049a01b27c9caa509cd3e4607a82dc9f1f006c07d4dad830636b2352c5ed0d4a17aa799c3fd09663cca7c6c15503413e2e29d86ea9f1318e43164f8787e213c27c2c28907193e0e02f86b30d620a2425c8ca515d21c027c0c0f3010938762a28585186e228444f88a51042170458988530986131427086eb0dde3a441d8814507ca199470e4a5d8d721acc251865714ba170a024c05f00913dfe0ce85ec9efb062c0c682d69ef702c408d4f798a0613c27bbc3af17e93dd60fb862c9e9f1c5c633cc67103d3a361f0867917e939fe1d78bcb0dce20aa738c3af07c21b9c415886517961c0c30c46e796b22b8c2fc86e7098539be02f8647097614342f480491d0210c41cc8ba49ca70f845fa4d979b2e26aa711c9e30392264a6e4c0670af936b605b812c9b03017c0098e6699bb3374508853b144d358e02f8015002e004c43c4c8d831229ea644c2790125314e07b84f28127017c0494a578c6e295a615c65d1d1915de02f814f00d915ce2b980690aed1f2618887c891af009c46b41c3804e070a610c0391cfd2e2601b8d6296cf025c6294a57815a37224b8c8e91b0125b63348e528ff70e543fd447f813611fa4b2c0391cdd258627d8e22929b0e4c52b4949816e39c24a0c42f092210ca47ac05f002a004c00b88369167017c64646ff9712028a37ac3f31a2106c605b8c2a8147017c0098017002a23f2050c05f16cd024e00a8dac810715145ec408183b2184203fc783104d018e18380bb0571018600c81d51935017e4a68c8900c21cac030805f12ca028c0508c2080c31bd44a0806112da06c44b0871911ea024c040807f1166020c4b880630d7e21fc43e8b1315ba197c33086ff14fe1c2c2c4858312ba1b844a489699b762c6237fc0630cee19e437f8968983f160c29a85c28deb1bd4644897100be259405180a10102020c3928c1f0d6d1bd60d8896112da020403f8083051e25247a7896d051e2524031865700be259405180a10d6a18d44b4867903622584040807f01061bd27a7c6770deb2cb437a4e57836a18c26dec58509ce2ac45ba4d318032035a644c05f12ca195c3338c8899af326c7b380191e893226031897092733a5c4484063929a24e402f896500c625b44aac6411535018e0d889610e362f14031895503623dbc4b049399272018c4aa81b112c21514410889312b31c5c375493992b22524041808100fe37f403189551272031c77686f492b3020c040807f12a30a3c6fe49458e361514523493d8b122e3a1d3c3090dd9027e11b82330409018e698896d00c625a449e81b112c21c6c35f81b112c2024c040807f1166020c43f888510fa2c4c5398add0dda1bac2a4854b0a6a257437089490e6a0c2c33c81e70c321c2c739870c80c734c403181b112c225b438d88f50142) (ReplayFast.packedGroup 6 0x3d41fb8040a0073fe480184f8a183107485d50559cbe0d7484d857f067a0e8482a863b13f627d4498885715ba1c4485fc67913ed415672f835d04f609b484d833d011e42fc2ce857f04ee41522ebc5d50bae1ada82acf97011e0e8482a90bd8c7a42f285fc57f0742429c35b871313f627d4841d0831261397e0468e5ea137023c60e909b0a5942f631990bb87320ffa85ccc5d0d9e0b6485bc0b701f542d644290b38d7e27e284dc52b011641cc26b842704da09dc13d808f213642c4284908708da0f3c1cc86330c91412638a9048a163429c35b904b0e261b241b482b9215f00244f189e913ce264c55089aaa13714ac045907309ae109c136827704f6023c19e83a1215a142427d8f97215e0e6484d50af9f2e023c1ff909b8c66426a856d0a70d6e1b2439850a7884a11b425e41dd83ba0942852c717214e2842850c71510a914ae370852aa0a7420c38788a11fc32d2482947b18c8e4292295c6dd0f62422482d8bbb1f5e42840c28901084e191c295818520e60d741b0833d0c7a22b485584a10d2a17a484082df1fc142ae6c0868b20960b62850c7b1177614b485086470f622eec296818d06ba0d847d790a10afe42241d083d107aa005c03585a70b3e127c171833d0e5618ec35b81db06ca0adc83190ab19ea2862855d0a72153359c4f450a78e2e280c5198a311cfe2872831c00920c627a2850c18d06ba0d84844833d214a005c0508d8120120f4416c84272142420631e9080a14b15fc2cf90270e1e228444f8b4916261afc50b8a3b14863eb451a50a38e4a1ada850c36f214141ce05a9072a1430db42f947b18f621b7413d826d21123ebc32386b707aa1c4c39587290d9601ac84781db056e427e00489d68f63416c13b827b0c6609b4844833d0d6e1ec484f90872101427e1d086dd213b1c4c84dd04f0d8221fc43e8b5915ba1c3484cd04d212f24c44fd490187a20f5400d8900a113109423683d48f631ec41ac905b04ee09ec31986dd04da192484a8425211142561d0833d209e424413d8649084a412c15b908d212706f47b1509184da09ec7eb836908da1ada3d8d05b04ee09ec31986dd04da022c5dd8faf067a0e841a8909100d201ac84790930f6214b2849c12d016a3a72848d05b0c661b745dd83a107a60f5400d8427084a1adc39887b11e6a17aa3d8c6dd1f2e1ec4827508f80d201ac19b505b883a0e641e84faf8dc23ebc72f801504e6028482d86070375422e3878adf2115421627483fe9cbf06340c28e5ea0b7416c323827704e6416c0dd8425211e0e84136827b211206f419e8d48a0b7423c7d78c1d04da09ec045801d00320e841e7806908da04b4296905b21121924136827b067a15fc0de86b70e5642144fa508f84f6423c20e8d14a11f3ebc60e808b003a00641e7806908da416c096852d0afe18ec36e81bd04da09ec19e86b70e261c3c59a88a11476290c42d8f5ea11b268451c89cf1e12310c642508b80121b0c4f350898e261ada843c72f0d6d42162fe90839662215a82dd05b20fb06340c2852ca0b70054050827303753ebe3708faf20b6109c20e83c5011a023c1b0835d067a023400c84d720e641f483f90830b3e191c840508389ae41fc32390810e5e3caa840c6dd20f141fe83680d503a201b283ecc131f7612642965073829e04b282dc08d0dc2023c1b0835d1f5e0cf482d8607079641b436e907320fa167c3209078a0fb0234047836120e60064047808d06ba0cf4320907909661cbc2f78f3506e241ee24c86b6a0f3409c83c800913cd41e635f800910fa279456e8f08a0e7023c046801903ea06ec7dd822300ce04b429684970932304a82dc08d0dc2023c1b0835d1f5e007400c83cf00d2119c236812d0a5a1b742bf85a70b3e127c7dd8649067a0e84825872b0d6e1b541b280fb09a20b6415c81e120e629a45058a3d134e26fc4c681c920bd29a683a907710ae2a5438b905b14d2415a83bc9310e2e28c283ac717136d41ce831907198f62902831c0091356388c82d4faf803a418c7d7844120c916b62d686be9f733ee44cf4fafa0c619047d7506f98f62852836cfd720d70b7c15b5069803a0064296812d00d20f34833c427083a13c27d7c6e120c6181c00e86430c6a0f34236808d003201a4096806b011e0d7436e852d044615fc2d3859f093e06ec82581e120ce0adc8138c7b1f5d419e0309030a0cb190c1e65063803a0f443239062a07340e450950638dc2023400c801d07a601a409683d117760cf41d0863d0dba14b42bf859f20c3409c82a505f808a308a82dd05b20bb216c43385fd20ad416e450870f0e221c5c6e7505990b6219c4989057943e28e45ff8a04a0ab2cd482750538d7e28ec4988a42a0970dbc1b586b6a04f409c8258a42a04f1c5438c8a369f2f409c7cb50519e122902827ca3b147e290c7848b87126135266a4904d1ec6378a826c6791471352638688a110b62d242fe8d489f5f3ebc520504b8e2e28d2824c9311475411e14590458e621ada7d7c92b146628fc50a89bb1f5e2882821c1e918f541065128585146d40ee81d8a1ea07f28cc2c28a20a07b288c2c28a34a077161451850398a8a28c281bc6eb13da15144f95035884640ce23683cc9c63155c795850709761cbc7188f8d0bd540c6034806b0671330e661861aa05f064c2e28175021d39363978e4ca05b)) (q (ReplayFast.packedGroup 6 0x409c85743698a5611c47198695099a13c42b08fbd0aae0e84047808b04f609dc139826d214e0da400d801d0c6635247b5872b1c8d3dae1ac86b70d963daa6a4c33d204e41146a48e47037a438a1b4c52b0d2a155c04790a708e23ef42b083a1079e191c139827b212a0d64813833d0c7a391c827908d06d2424c7ec509584da09ec1a89044a123023c1b0508b8c8e0f3a832d0b514d624c282dc6bf10fe2c4c37789fa8d2b1b7434a50558512428a77aca1318e628ea3d8c85f14d6209444286bf0986285a34ac52b08e20f545d29089067a0e8434a818d1dea1ec400b4ef58c8e09b413d808f031a3bd42d885d10d6d3bd62bf833d0b3a430a34ac3a10a5611c45dd905b21122e941ea84271dea191c00e822709e214bc34a8a3d1432290c63981b30e263e5c81381bd0aba17c4036837106ce094234ac01d00360cf431e90550cee1a2c34a808d06ba0d8483290270be20db47b550659596413a82ac4a1002e05fc82a87130be2409a82ac33d209e3ebc19e8a9710fa2b7453f865920993bd6295847107aa191c77a4faf8dd6224c446885b15ba17e4826870c9deb14ac238827b20b609dc319826d07aa0e84844833d0d6e1c4c84e83510e5e42548404c4f9e7e0af241bc6bf1ec621f44f189cf15ba2492295c6e10a55007e00f88491fb620da295c6dd0a5619046274e5f98ba13fc05984f4989f14ac84883cb07920f0c8328e5f0c0e3ebc19e86351dea0d84047827b04da021c20090550afe313c845859d210e128c87690cb1669313e7eb8c4ea0ab397c1b0808f183a09b413d833d0742175c29684d1016e3b1427c90d120f2421c45884a30e2a27545128a41134e282c82a898c9deb14ac31a90910792419472f8faf067a0d44870857f21421c3c4508b491dea0cf435f90da801b0b7c00682b6a1c70da412850e18a5618d484883c920ca397c303833d0742438c87090f321eb22c438a8a251482282c33c83e115b61b12458ca09147e2694511898b0cf20f8445850f3a1b61afc43e8add0e1a377c874cf0921730a3c4f250918a56190484850ab93aa290464289a6a12342ac832852b067a43a4848857f0c8618d4845859d2172435e8788d32a117409c84550918a56419485590e90c6a15fc72f90ab06c2023c13d90650a56181c19e864321220adc82584a3214e167486b90ed21e31c54877ca2514823f6c50550ed941228fc4d289d3144641544c550e99cbe0d840478c1d0c0e0cf429690731d8a18d460e852d0c862e4487490d121d734cc38a90a8a1a3436c361887d15ba43443864f4793ca3d1c4c950e9929213e2850d0270b3e005c00990a11ac542ae29586410a56181c83290e91f5e43ac1a886430c6a07ec72f8351067a41e42cf8017206642aa875d00905be0adc24f849306ca0da435b4ef586a2169c00b80131f32402477a50e9a0ca0d4472f852b0c0e0cf487090e90c6a190c83c872f19fe11b42598017079943a6295863521c5439e233839b0799438e29586071cbe41947d790e106a20cf432190e320f212cc39785ef06e2067c1b690871e8a1264872cdad0a59438e6c08b9109f1438683682df08ce0aec839852ca1bf3bf44e450c19fae0af2832c6dd0a56190483250b9966a34ca832d0651cbe0d74136827b011e14ac85c8e5f06ba09ec13b808f218218cc7cb833d0c86435a86ec0cf0171435e2bf8b3521b542e62ce90a72089426e7b382d8a0cb397c1ae808f183a09b413b827b06b214ac19e852d0dba41cc83284d7079242e47cb90d7218218cc84d90db9412288c51f8f0907c243666218bee9173008c45c50d79e3a42b286ac9dd17da25e2832c52b1f5e0cf41ae808f04f609dc60e852d20e6435400d80b721ae430431986410c0e434c15e908f20c9435e27c841d0c6a100286ac35d011e3074296907304ee09ec3038087025a0e640a882bd0c660cf432090d39f2e426c69950cf851e26f284dc6bf10fa2b74831cf0913ed14ae370852aa0ab07a4742452b8dba14aa801ce231355175e831852c8a57415472f833d0742400c397852b06c2023c13d827704da426c35b85d70afe167421290bd219e3a8c858905911421c44868cc771bbd433e72f852b06c2023c13d82772136400c136859d20aa1cbc35b8425217a1922866ca3b148628245118a3f1d1b196474650cb8e2a43166b989e8a1632754841c28d137d418e83984d68a57400c82a852b1cbe3ebc19e83a106a20194831857f0b3e005c0098d63106a37a438a9082a0c714ac82a900300ca0d443978e5f1e563834324872f20c617bc79a837100261a1c84350638d2e12cc051506185be23da801d0550a56397c7d7900306c2023c13d826d2136429c35b87130e56418426890b0a0c3397c1b0808f0b6209dc13d906109ae192420e83bb155a02cc043506189ae18cc1cc804101a642ba801d0550a56397c7d7833d0742400c2bf9061084e134486285b1093e124c82590c30c761cac35b83650572418c5348a251482282c33c90c98e22431e71688a0a18b0d442d384ff002e004c7cc8d63201237f481388351bd20c2467950618afe43142079060a18b15fc31d90c3a04e414a801ce5f2006191c31d872b1c1a22b4560852d09a242e2801ce5f067a400c86184d7084e1452861d0730a5a30741cd8e0d0112034c840500386a2400c1fb84270c910fde27984f11b02) (ReplayFast.packedGroup 6 0x2f944f94d97a0e60af263bcc771b2d419e0f489d29dc7161463d4e498e6a27da57dd027209d07c616b82d5007a07c46c0445b8dba116a41bc33f138d116e0ee83a108b615fc41b90ff0b3a419c21384250c7a2bec100c2011476269452189d3147e3b8c4984201a1861c4c2f9819104012bee2ce90ff0afe0e8457d87130be6064410089e71476290c51f90490cb219e442b8add10de1c446f3c2f70ca1080638a89e9147a23c44b78a41134e28944c686790d8a21fc442887d110e2d645398add090220b45a885fd0c361c441f183e504020d0c5c48de702212bee1d0857f1c9228ec5218a3f126219e457d4e49874243fc2d0859f0afe42643978f191c920dfc14390a19b020b5a833c45b106e07741d083cf08da419c85050c9941629045128f91219144166218710a143167c2d0857f0c92404c7cb90bd002a428285ec689050e421a833c59d0b3e16843248e67a0ce004c733809305b9419e34481f7217941962d385a909ea24246c0814b1a1d20de813845b0afe07741d08837084e18f482785270afe0e8483283c509ae409c7b59067215327e484cc6bf10fe21f45ac8add21321c2a832d0270afe0e847b590651476290c51a8a17204342a481050658d7e21f456e870b209a3d8c0de8cd705be41946e5504fa09e430e35f887f10fa2d6456e911b123a1c3a41bc3a1204e15fc324883721863e4448e8a6b110a1afc4f39053867e274a825d0272027404c4f389d3067e414a809c6bf10fe414c5ac891d1f2327a419f89d4923b444419f911c906f0f4441b85150b4e16a42758f9105ba32d401f48378a4e135c41b8f6b01a6246465a891c906f169c2d48f911a1e07d465a84ef2025116e88683a108b611c42ef8ba509a643fc71983cf204e13c431e8f6b1fae430415c81bd05be413c7b1903b106d3f867b58fe103a2430222dd10d03ba0e8422d872f16b64414825911fa18a1c54806504ba18a447c535888520952d6e21384250bd1116e1d0902708b62d6c31e904f0d7e21fc4428b5914e63d1c855829522212d6e22d8e0d079e14b40348dad16b5446e4f48a4113aa407633c8a5096b7409c1d0911b0a2a13e41eb901d147628244d28a43131619640228b5b0bf1407635f887f110a2d6440184f907ae447c505901d134d447e8888295223b24c44f15111a222273a88dd027074213cc88cd11913ce288c51a89d30b0a0cfc86151198d7e21fc5ac91171262431288bc9e3222b0a544e751119a4217e222dc45b220a109c1e284d71ed6419e57b907f01a600f222dd02707420f4c1e88bbb00d218f4833852d1b5a3dac57b904f0d7e21fc4428b4916b22b8c5898a732156116c0138f6311c9116e4988963124e273c51c8a13143e116c51850b385d60ae4888887f216544465ac91112227278c80185fca2230a54488510f8a5a17ac0bd85d6a21b0e847cb910b93f243de360887f16b2425e84b89f49c63135c0698f3521ee38c2884c9e5220f0a3c4dd51059c1a0f3c296806908da36b416e8649196a189c31281f7007e12840958012a2073c2481f504f93ce274c19f904ea20307244df50ff8aae2e9287ec01903b543de0468c1ca153216c4985065a0ca427651d8a13207231ca84dca6b2169422e40f89f4a053191c1ea4ec79f9e3b1c27a4f118c82422a771c3e919093b1e2d38d8094f30a344ea41dd8dc20772456c9c1051a26aa2efc4cd1dc50da62ab90e083bb0da40ee452b8aba01b21b1c0d9057907761b1852b00361b740ee83c3077a0e6430384710a5e0cf41d086350c8243dc2ae85df06b222b453c8f1109f129e687d90db178a427484090c514f222844d48ddf14a122b606c8ec48bbf0cf487b855d00da0074456801b0a5e40a484d85e10bba177c8548ec721f734cc87cc71510522862854c361067a13e40c482cf06ba0a24723838d0cee0c1c87590f90dde42a287cc88d15ba1c3284dc01d09e23b1c3898f9705120d441a98227002e094425983670be13b1e19e90db178a427482886ef060e424c14483511d8d40a619e902909f20b3c84d5029a0da3e5c86d80d9205141466398a18a05341b47cb82bd0d8221fc43e8b1315ba40a482850f78afa41e4871c15d02be0af2848c08d21210d8e29590e30ac2134c0ee85570c0e0cf431a864120f20d8c762835886c70cf42ab856120f211c400685570ac2409c1e484cd09a60cf41b184f121b641e42b0905b8a5e0af4183905a86c71004046849106c543b64ee80e712f1438e0ee852b21c3190c5d750af8012427663989daa12b061405c8084a1270c244d650819692412e360900d93ce0a544e9469589e2109c23883d5099a13c20eec1dd06d3149c295436386ba1cc41b0c27b201907761b0864706c20da429584710d2a13342b08fbd0aae14bc1d083cf003a089c31d88ad20960a2439586d516c20d8c0ee504b867a0d741ac8189153e3524822c9fb1f5f1c5c4f94d498012278c4f486591f5d0d8634a8d49084a14ac23883a10ac2155c1b48fbd09a618f48228f6b1fae42041b0808d0d16412c15c508188e20cf48408fd71e91352629584711c661a541d085610aae0da47de84d31c1a0f3c00e8d49214e02341ae83611fc341847b54d49844e4114813833d05123f846a484a1014618cc1a981f8a08b0cf439890271fc21adc1228247057a3daa7f0c6770e1a228442d8fe09ed7))))) (q (q (q (ReplayFast.packedGroup 6 0x8f2134c2290d7e21fc442887d110e2c4c4018add10a6376c13490c10012232448589d913d227844f289dd0dde22445ba85850d0a375479142698d7e21fc58989fb1d7208f2120cc7313d908f6377909313ad007e36e845b0c0e0e8411e86430c6a090400f826922b2409c8058fcaa0a742ac621911aa0170e841349159204e414c8059069908e2792829c00922a9402e1d0826922b2409c33c83cb0d7e315c442887d0afe29cc56e8f4717de32dc54890c107ae3e9427b426984d2409c8298f298d7e221443e8a7315ba3d1c82386790e6a2944385914b1f7109a645890cb0d7e22145398f4704d2211e14a89d084d31afc43e8add110a29cc5f78f090cf20cfc62b89c50afe3ca200fc24108b618d432190e7079a01a400f8269204e211c7e5c9e7134a28fc4e986791b2332146218a50908f439c1e6806904d2409c1bc857f22ad0de66c89081225509a62ce852d1b5a13e41eb900d0d8a22145398f47052a2fbc4e8401f88b6190c12086350742403400f902721e6362c35f903f110a21f45398add1e8e1cd40f08fca803f116c31a82410c8640341e6846d047a007c13483790e5e33fc2bf859f22c90de680686c3110a29cc7a38c9921a5007e22d86430c6a0f34236801f04d31c4c878857f19fd007e22d86430c6a09041e6846d047a09a43978cff0afe167c00f4269879a439c303908f2299090622d86350c8608f430381dd05820de44239159204e090400490791216251c4f3899313c2279433c86c318ae22140bb858914e623bc001424188b608f41bc81dd0c0e190c31a8847079641b44fc845b0c8618d41bc81dd0c0e08f44239159204e1afc1e5860720da18d4442887d14e62b744fb83cb0c0e41b433c8bef0e6a1c2c1eb81e10afe13c427c900b09a200f412081bb044609d404782692159211e1e688470afe16742d39027080241a400489e721eb36444f2506980d2335c16f8517211e13d407a8362908f0f3403490e720d214b46d684f905ba100404781fa86f3116c31a86430c0e0de41e58847204e43cc836800913ce27644f289dd21af435c35f4adb8cf22b6a879c9f9204e1afc43e8add1bbb42fc5f248478c6a190c1d090f50a320e8430386430c6a0f2c6ee8d330742190c31a85190c0e0f2c6ee82c10b6a1afc442887d100629cc56e8ddb21e61f8e88487598cf22fbc39a870b0072098424481770eb2211c3f1859b0692015414789ae9bbb16d48368f971bba27e286bc67915b201526eec6bf110a21f44018a7315ba376c4fb8bef0e6a19e4784803904c227ac1ef870b02ee1d641f088470b350de622d86350c8607741d090e7079a01a41bc90271b1615fc81e903f0a5a1afc6d6888514e637726c5d0d71b161afc8b1ca091fb6288a86bc87f10fa2b8c56e870b0cf2290450a8edb14650de622d8643079a11b48738635047a181c0ee837922c61cbc67f857f0b3e435c8b2cd33003f007c1438c6398c6421a00fc0150026007a8b1c3cd00d2439c7cb89f90d82221453991630afe457a8b1c52d1b5a27dc6eec6791bba186a1bcc37920e614b42cf91651f2e458a8b2c2df21420a1c8438c891a2e44cc16d51638afe45864fc915fa17e315a1bcc51306f14576279915b89361002567cacf1b4d45662ce84fb0bae307424b84f0a2af439c2968dad0a2e13ca8a6c6c110fa2b74685857f1b2e14b2853c0bb05793f3635f8adf1a15392639a89e4816f02dc01e423d88b6181c0ee808d011630748a386430c6a1004578914d079639240fe8fcd047a409c82986bf110a21f45398add1e8e3f2e7e59047a07e44aa7e5c7350cf23ee462b85851f9508f62d0872f033a453c11e86af1fae0ba41c54fcd8116116c31a808d183a451c321840115e20774303914d1c921a2c7e6852d0b42429c82387310d6e091c7e190c311593f367cb808b03fa04ac04281bb1f9a3f0c868905319324556360915395b23d1a724c08d183a0f2c31a8643228e181c0ee83a105ba0784724800d22a6409c86189e113ca3b8c4ee5153a29e128c45886c5110a200c5398735140e268c6d389889c93023460e914703ba0b740f083a10c6a190c7cb88b10d8e22145398e48a29b023460e914708022bc404583a1079a01ac2368223229a07f40dd8085025614b42bf85a1204e414c35f887d15ba1c2c33c912aa29b451c8a6914f204e2bdc4588009215f42bc8a8c9e913c215144ed514f8e5e45128a6c08b00d6088c046868b1f2e411c2d0852d025602140dd90b583c227dc39a8a732169451e0c59146a29716144e4514991222782829c9e720a6436a8a3c1830a5945162d091450a5908f62968bb1025605ec0368085071208f40dd514582f617ba8a1c9e10b0a27728a0ca3300aa280a89fca2117da26223b0c1510ec144f64428a73180144ee4e28bcb13a144e650a8a0d179627f275ac15b1d6944de6a5895ea26b28742a28a0c9fff3ffc0e64d158b5a051c63948fd8146345447e50d5a1aa2702899c0b3007944c617588f6a25f1514519512d93c629444e7512b93ca24944e85129943226fc5f1898ca24f04ac042512590b20e9a891c59d09e1448624c8c1c848307440dd824105790de615d82bd211e0de41bb85f2a1034204450511d9cda0e22886c19d1e313d867b090c3a04e00227b0c9e713c6400c7b089e8a13313d40598d0e9ec33d8454b4be593de) (q (ReplayFast.packedGroup 6 0x135c63185f30d5e109c4fd89f513de27dc74689ea8fc71ca42d086470c82007400d87e30bb2318c1ea8069034235167518ac118ed318e00d84d702aa3dcc0d047e38b3a1ca432386410afe1f8c84483d50be601ac36781db1232326c16b8c768fc71ca41d0850909ae17cc35784270c7637e445086470c761904433905710b617f43f18b65126242aa3f1c86720ae416487944279d6a3dca212d0ef05fb27d44f689ef13ee39fc4f54201a1ae0e6c10086dd0dc2006c79a81dd05fa1c4c8138f970bde318c2368fd721d50bf686b820103ba0bf41cd86dd003a1b84296801b07320e842138425228e2bc47b5910b0f772bdc88c4425825a019c0ed84251ed5109e1cd86dd003a1b8429683990036181c1e1863506f21094045914703f62bc416e8f29201910967648d9686f30e8400490af13cd0bf686b801b0736080479a864d084e080486b801b07363cd432686dd05fa14b400e86e1073207741bc808b0246451c1138af10f76144c1d083bf00da109418390f71486419451d4425884a06f43f18a431476426c7af47e39ec627d23ddc3a1229e318c251846d1fae34cc35f887f110a2d64401910f134228146d389868c9b3f1c2f543798a5a1b8479a83a11d9241cc096890118c63c74033891103b642cc15e82ed05ad0bf686b839b04021b84296801b1e6a0e640ee86070c6a0bf427c91471d9241cc07c8c63057a0bb485a82d485fb0e840ee90d7003600741cd839904021b8430383bd07860f0431a83790dba14b40898f350a3235140458123228e089c0fd806d05ba414c80687e3084a0c1c35f887f110a21f458987bb14e62b743768f4719320bf43268cb6884b09447ec84248fc716d46318fd721a21b0c384888510fa200c5398add1bb63d1c52887e29a8b3b248398c63057a27e4363888514e627ac85f89f700aa35144ee43798a5a3cd41bc84f9228e3b2483980f9057a318c17682d503c23ae2631c72f0712109635785ee86f314b428c84250116451c0fd82dd201a457c80685b506f23f5c8b744259d9241cc15e8d3322be0de6872872f0d5e0e22100c6dd0dc215fc86b801b03ba0e841bc90271f2e167c2ce85a1002e0a1c6318e67084e109431e90871912246416e82009ccf15fc813859d18c63e5c2d0859f002e077432490bd1cce11b42ed916b1fae31da7b0c7151a65318e1de863515f743c48b18a3e86f31b842bf90d707420de463190130c7a42a41d083790c7a3d841dd83b90afe2bec82e81bd20d9404e63190d70dc20de40ee90130742442a809c57f0732006c1d086492026169c2d480170d1218cc0fb904aa02715fc7b5904b12322bda631d0d70dc20de42bf801b03ba0e842cf85a1002e318c212863d215216842ce859f0afe1cbc14386b7191203ec16e904e98c7435c37083790b420e641d090130c910de62bf81dd0742181c1de83c3078218d4631916106f2279c51f89a5001231ec836906686f30de4836800921e9318e2bf8c6322c1362e56e8df898c7362c2d080170b3a15fc00d828722e2176c84380fb19120b74631900ca2e316842da857f0a3245ac7eb8d3322df1afc62b888510fa200c5398add1bb61c3c3f18679067e2792809c57f0b3e005c3448747202545b616f90cea2d71cbc2cf8389050e005a8b4c9f90e3227ca8b3c9b1039226628b2cb591261455e5f6897aa2ab19647ac514d8926127c35b5077a25e0fa483b512f8e2e446e7dc87351465362e2bf85a70b3e362a887cf630bf219648795101843a06ea87fc7150e7143ce88089a695d72bac46a50e58e5e33fa86bc6e107a1427e32c89f4a13b1b3c64d50799486290451290d7141541964988859180d417682e85fd1ec61ec450b8a430a8a28d282ed09d1479383651d85ad14250f4636e801f0c760f42662c045082124468a380fa87a3244400f83d108b607741d086471e223834034847120ba40c483286c909fe1b3c7718cc5070d3b8e82290d300120b544f089e513ba0784771506589ae417c3958ac11ee602d483c852d115a15fc0048a69a16222b438b8a69067e273282fd045213d24860478920a0bb191c788806b0742419439582e50daa134427f82b905760c1c0de87771cea431482e87171462280c4cf89851f72417a82ed05d1142224c60390e1a09a44b2832c47100d601a470683a1211e419426886cf0571419626b80d321c2177c2d485a7080213d407c82e120c943868708b6521a7411486950e18e261b2c15b87771cea434e8698be51a1619e481f4cc59a36331429650d3a0a6228442d88671e8e24c48464911803e18ec48850ad83ee0b52488c01f07a2142422d90ff0742191c78887291c1a01a423685e90be642b42bf86d51cf20b94032837f210e19dc864905911421c4448e8857152a3d1c19f8910a11b273c19f908ca1971ddc84782b6a0f3047483c852ca15b1674887448f8a5a17a42478c1ca103263c3a489a8a0f316a42d38fa5080213d275ccc7b13ed177e87284f287a3007c22d864707a1116e320801e84d309a450a4369a26a2892134d12f1481007e22d801f04d21584870426988b618d400f845b04d20da48134269803e177c238845b0c0e0e843218baf09a6155c13489e7218643044fc42698a5e3ef42ab82691d72430400489e50d862214539852720b713c4805c3d717dd3ae6297905b00121afc4f4887f1626) (ReplayFast.packedGroup 6 0x19fc0cb8a330e5e14ac7e58cff0e1e3ac437786ed0a9e15343308b1899ff28cc503857f1ed633fa7e5c72f05be12e435784b31fae40241c24f6b9256259c28c84df0ed23dac4c44fc78d7e19e47a341978a8a3dbc6dd8ce10dde195c03e830b0c221f140cb81bd050634727c9d00905ad3dae022816a9ec301ac7ef4f478dc2392416f887d15ba1c2c386857f067a2bdc16a8f471a4a2e2c6d6861103ae07547de806d03f63c742968443010d3d1e43e8add0e1a2214539833d05aa07846d889a3140e335c80289889b6336c416a42418dba1b841204f298c8642fc7944f2d8cf22792794cf29132a27dc487894b119a27ac35f888510fa29cc56e88ef1c1e2fbc3868df907b6259414e87369e531b844eb4f1d81a6136a65bccb713ad22260428889010e0b7c8504c4581aa3112771c74310363b8a0b5c17502d53bd605e8b889be3079c6f8416b82d6043a771c413082a11642554ec79416290433c8a2500aa29cc44286c514853b062cc8710916316d428c8a09147e19e4511805510d62ae4432887107c226944b5892f131622c4022841508b212ac40988090ebe3b0c7964da986160c341798da916313ac64fb830d061623a44958967067a0d0c3848b191b1e28cc397830706160c3415b838712e2075c0cf844f00d932e619e8cb89cff3f2c724c6bf110a21f45398add1e8e39244238c8517de1cd478488c5128627141ef83db06860a745c446038c06007a724c9a3203a26421bccf61148626fc3628a410cf2282c4428a7317de01541eb8a250b3a13e427880dd09f60de2120c5191cce0b04724893f135626ec86185b50d7e2214120887c9c931afc147887d15ba221453988c9128e27644f289931c9219e48748bef18ae12241ed817705262e22733c6c3110a29cc7a3828f137626a4642898e9bd32b247844dc990e2193a6cbc9fd0a8a280a6a4ca0b07c22892699c35706aa0052598cadd22062cc240cc8190e1931167de84da96a714ac214c5ef085217b2480c0131bd114ae2ac852a8f770d3476047b18aae13523acc51509a91a5633c857da18e2242293c6850ebd116e0eb8c4e884b110c42a43d58cf231fa1e8c06b1b910de638a8a19134e282c4c680450d8a031c5a9424194e62b743ac8f08844f2fbc51f41dd803e18ec0ee420185ca23da0eec20103ba158400f8471044e09020eec01f084a080423881dd07421b841e8801b073218d434a824109a63ef42ab902722163dac3dd8fe101f9090631e83d4844f18d400fc6dd003e08042388901040211c400f822707a61b8400e801b0a5e0e841208379204e157406c845b20c2447a1bcc3a1044e007c100852f06f1116e1bc90f9142e269451d89bd039206ca1bcc5270f6224c477a4227844e0804238801f1201089e36e801f0dc2116c00e8607040211c429781dd074209041bc90270aba01b41138fd721f50de61d0852f0482007423883790aba01b411383071fae15f4622422785121cbc1c482510bca089c13a8e468afb2f14699437988e20de4871857c98c7266c510874913913116377852684833e5c12089f894d317941c448ad933207a44e3401f803e08042ab856109a6133421284710a5e0e8432086471e2238cc00e8fcf0dc222b453488f705c2434a534d04518c631143848d48915b1cac5608c6d115a002483b904114d1318e8228c63047a1fe45f2401f840213342128471003e365c71984f0803f08042ab8561204e14bc1d08d970dc2007c1dd90cd20f21afc43f8885162629cc375865920ad365e1e190d69a8b0a247e282509203190481446cf80aa0f847c94527a0a2290a212c52704010e6e89e86be8403077486b82010dba10941cd43bf825a41cc76480671d390e6e1cd801d0dc214b400d839907421904323863b077e24041ea90890116048c8a3806b03f62bc40ed82dd0bae1904323863b218a351463b8363060e1b3a6a2d0a5225e40ec3b0d16510c91b3e8298e6720ca42322ebc72922890efe31d864107360074370852d00363cd41cc83a11f9e0efc6a287610bae022c8a381fb05ba434a2ebc63b0c8214b409690731d92175c0338e9d0d9e3b8a3b0c6410e56365c08e84d70d9e1d841c3838b048e01b26a2c5090c992e1e4e68545138d1f8e42d88670bf2415a213c21b00d9109636e86e1084a080431d86470c82435c1cc801d003607741d08b87084e0f5403581db208a1f8c1728c9a8fc701a482287132062351456087e29a8b1c4c3678d448fc74114389857f14d216a43f14427a08a0e6400e801b077e19046cb8713084e2b0417184ff12320b5a6cbcfd705ca3c9475844278c76191c320857f0742109c27f8a68884f1c4c31d86470c8215fc1d084d7084e0a1c53485a91d8d31166fc80091142216c8894b878402077486b801b003a10943708c450c7619042bf83a1170d318e00489e8970f37e45c39096988b18ec32386410e5631141ea8c630d9e01ac0ed8c9b1b2d399e83289e29b2f01a48188d459a360e1a631cac116c2414c00489d913c2278c8aa89da988b15fc62284ff0d9e134448c88f705ae00244564c458daa2b04172800913ca264c82189c08fc7311427a44258dba435c2d081dd040218ec2ce86470c8215fc00e801b0dc21f8c63183d500d6076c6a286cf0bb2326c818916b0849351621287291a89318e31d86410e52191c00d83a10a12))) (q (ReplayFast.packedGroup 6 0x221443e8a7309020a6c14e88ef17de2aec6104877802e21da768cfc5069a0e22614c01901b1181625d8a4100921b1443f888516b229cc3028c2917dd3b1e15385ac9d631dac4f04e7f93fe161450145cb8136025c2e543b591a2253c33c870b076a4362733cb591626300c4b44e31813602544ab83e1082936a61f08d229afb0a9c2634969929a25a260dc54f1b39149e2c4858b1b7625a45ef85270e1925363328d7c883b06f460d429f82ba0afa02dc6dd129a1a7c02d8197147628fc324851914861b844f38e670afe38c4404903d00120a7c20e8da8929b1b740ee805b032e28ec51f86490a32290c733857f1c6227e437089e7053e2534861429f8afe0a7c81e8dfb0a5e207c5898eb09ccf28fc33c896b11da0ed43858c43044d38c650b81971476290c32c89a513f21b844f38e31137a38e68928c4c9c6323b4497896b147e0bd44e982df05e2219444f8f0d0e690bd632c8c8510ca2d64589829912620bd440f83a90a9e234a60cc05d14be206c60c4e0d8d060f9430c4c19949212a460c4deb85be0b526dfc4a90b85368e0f082d499170d341a7890098eb004c6f54c479b7e29fc12c82610409259616f83f107da402448481f08fe3118c2fc47ef96262d643318ed10bf11f9601c80370c391f7e23086ea8f030c443c047b18a92198c37547718a0e1ec2302c3a1188e007a1a4c23f18e90a7e2838557053e1932189c54f1d5e1bba17ac3b10cc617e202dc2f5032e192402d89a314720d24576860511d224ac4b382a116b22c4c7af8931103e301c0e3845f02922b243a087df0e161c3c33f8b1906250d2651c85190d7e21fc1a486058dba29021a4c57f11d224ac4b38b59162621c47af8931103e301c11b852f08be052402e8bdf1022020c53e8de10b32162c5108a3313ee140425d872f0bd1020e2428ec280b70bd433c808300b60d2462b43b58e16227c4388b131142216c6338f5f1262301c53e845f046e052424187711d850d2636e893b117a269c35f887f110a21f45ac8b1314e62b747af8931103e301c5f7809d1e1208dc22f81491ce50bc65ac8b131915016e36e86c110fa2b74784888514e62fbc43f8b5917062c4c33c8cc303c607a40f38c570542016c3f78177091221c40f481e7006e01f43f286050691016e28c894b091221c458989650f6a0bc41da805b042e368a3f7c94312de0b7c6454605853a0bdc5c483950ca90bc61788c0713f50ed63ee87b50c09020e36e8197134219e417a86490a3228f40418a9718ae22142bf8a730fde40ec25d85070aae17ac14fce3109a9020e1508405142628f4493896311ca19e454b8c5710fe221443e8ae314e62b745f788ef190a383c784848912ca05dc3f883b5053e308417880830ed10ed65098a3d000e02ac2628e0d0a9a0ed20a6c17b029a0682550c4bb0a0217a217ac6dd05e9181614f8007087a193c32a865d04b90bd617a8425926625bc52089a71b9626fc3608c571986221443e81e703d229cc56e8aa117dd0bd630281970c92109417a47f58fea0eca4a6c72f1013155c79547ef98ae39fc30c4425884a399c16084bf080a146433c8e3915da2d64589887112623d7c5c1881f180e29f422f8237029225343f787f5101201740398ec29d6319e4432889f17de1c2c73fc3d70afe36a271cc67912c6249c4d089b9152e315c442887d14e62b745f788ef15433c242448177051e000a17ac2f5084b268c4dd8aa114710bd673382c10cf21b845768b59162621c421282f51cfd109633c8b59162621c421282f58cb23d7c603865105ea400a212c9b9084a278c39784bb0a02167471c85e89cff19e44728963134226e450f86bf18ae221443e829316661664539873517de0f8c5c444258cf223944d08a3120721afc442887d18ae29cc56e858b11de10947844e678dc2399a724c1c91ebd181630289fa9b5313f427846058c0a2bee14789ac8c0b065c363887f16b21b844fa90031ebd180e26082aa884b1bac377881f0cbe258c3e489b886f3037457b4241910e1b120cbc6dd0dc2180c0cb90271f2e190c1bc8605201a3f2c16f8f610a5609046928f1d171601b468c847703aa1092120c52b0e26090457d857f21c9181632186030e2a431416f8fcb1ec214ac3028d251e3a2e2c0368d1908ee07546d446058a560b7c38986031d8e16742f78cd700c2067c3028f4500da11dc07a8da9888621e21bcc379204d33fe06e82d89163224c446886715ba215663c861a832f1b840cb89e70c06190c73f90cf13f20b7c7b088b11a4a3ef478e806d1a3207547a288551b5a110c6af852d09de2442458c6dd032e1b844f386431cfe433c4d289f905be282451f8679148625ac49788ed142e22c451a854519fe228444f88671626383c11386ef1ede36ec1ed830b0cbe1d5c14e873a99ff19e4385870d0b120cf46d88865162621c46d486ee9163065c30186e113ce190c73f90cf13f20b7c7b08a09147e1cbc7e5824121b6288c1a183e10e7e22c2120c52b05be167403085ef1e8a067c07a806d10aa110c79a41978c863ca436e86e10c06090472482df1ec21afc7a38dcb032e34947de806d1a32135426d8f1d03aa3d146d69133088614b42758910832f1b843018f290c86090472482df1ec21afc7a38f2d110e214c5a8887d15ba221458f887f16263f1c4b3892b11d2268c5038a150d02) (q (ReplayFast.packedGroup 6 0xf6c54a886f1572225439a8a7d0ca23eac0d7899f11c227845ae89848fc728444ed8a13133219e438b800905ca0bc4432889f190a1cd463c89c686d31a841b48a03140a365c33c8e7f1e9d0da61b48a1f209a40ec6404369875e0da23b0c585186d0da632c86790fc6394c449836912b22872350ca11141a276c46a8953122e27f450986790b0a224438b8ba1113e399c7b54201803e08042ab85090bd2135435081dc840308044fb801f0c82080432385190ec23de41eb89ed13f621cc46cc9f511b227aa439c857152a42fc30c47618b6a27b43b08a2511e225bc5058a3d07c2372c1d78bf50c32196c32e886515c63cd4261476193d627d43b089ec900b224c376476193de0ebc746448f923a21ca100c01f0402123c4f28a211d4a441a247c201003e123c2da8641100a2ee41718ac105aa140c5d38ba903c228945068679075e1d8430d4bb98402007c320848f0c8e21cc7528c7691b30ebc498487393fe28945068a1f0cf20ebc3b08c62900b080400f8641091e16d432388051582140c5d38ba913ba266c51288d91236283433c8fc713020ebc32c847912622fd43f1885710be0f6c4398a95157229f47078b5d9b4e065c228c451102612aa402c01f091e190432390911f8e140c7bc8b5d08020624214c01b01f1080600f8641091e191c26f820108523f1c4f28a39142a281c520906909660ebc32c82e312622f4442f828f017620944dd82b909860d9c2978e9a891f155c28484d71d46135408e848e8853137c00f86410c8e080448e8fc7085228645058a3d134e26346e58055100a236a214c01f08f20cf432086470cf22ee44cb88d11226253c4fe89d9140a25f432c842910e6228414e829b14fa194438882130b321d8c610873b07262fd25dccac105c619041f08bb900aa21ac3b384e501ba3d1416c8019036a42747388d3f9a7e278a738ce711ed52ee633c8fb107d20152100cf2513ca28e450a8a07148241a41d7865905c62f4414780bb05ae0b544dd8bb904013c9648e82e31f7a276414782d705aa26bc7b38777064e3c927dec2e307c219e402a886b0ece35542724fb185c6284c7af81bd19ae459a6d1cd551b463a2248ecfb10cf23ef47c8805510ca2d6448e8837075e445a41bc83713b53cd679a84c69f8f3f1c51089ff144a283450f86790cb20ebc2fc8857152a318c1a883531fe93f1e19e8fc71f6241a27e3c35106a640244a88f989f6319e47de8fb121893ef64ec829513893ec602a8a7311461c346458e71222d3dbe14a89e29ed7015453988a30e193d8653e89f49e8f091412583889e6b051c21041eb83d6187278ec1d70c213c36125815100d938de4e389a917ae25da3f8c45f0fe136be12182229917276c622c295138d259e4b38e31129d2eee00a801710692d0e5a18a0496a7136c47b82bb03a23ef2163c2c70c392d0e51c8bcb143d2ade845903913da3eb44f94809833e17ba3b8d0930dd91d4e51e8a9314311a360338c4488ff1cdc23f41c38bf6070c2fc41ff84e206e40ff460596260a8c376442180ba210c2a9422782aa055c15c4197853a296a00fc6dd003d016e0c68dae803f065c3028a3b00b6409c7cb8a43003e089c32485a10b3e24042ce857f060e28fc25d89a50cb210844f3868d219e3f5c1e287708d1b262c33c8659144625ac49788ed142e10a463f8873112622841f286510de61c441088e36884319e414383171f8a0c54645852b137a313442b8a9510de1cd4327865103c210d4107827d0d1a077423b4227803e0c1c3028a4300b63e5c8138197147628fc4b588ed0e2614641138a090cb219e4210819d0dc2279c3a98a170aae3c7451190cd00aa0e8443284db10e241cc40444218c0a28fc33c81971476290c32c805b0e26409c7cb801f044e2824183896b11da146421089e70ea6285c2ab8f1d0bde288c86684b900aa0e847eb886509b621c408e88098c9e10d429647538cf219641d78f7720920f7c1ed885714d621bc44a864f0ca21bcc108854f0a9a1d4a210c3171f8a14ac6774227860e290c51f896b11da20244d28a170cb219e411389e71e6a288c8068421033a0ddc1b3898b085221cc4498a7d0de610d4297852d216e0b5a214c85b0b82219c2fc8ab715761cd414e83a9171110865a98327219d089e1838315137a0724626898b10c2031c5a1401f80b63e5c81386050e26089c02d9027003e065c38988090c91007e302805b1f2e409c389801f044f167c2d08901050e1b844f3900d06a245b41c2401f832e192430286e113ce433c302805b1f2e409c25d8713032e1b844f3900d003e10a40cf819d0bd210845dd82df044e0e125ddc699050e0a24480806d08821282113c05b204e12ec38981970c0a3e5c37089e7201a007c2f48421085206740cf837106a22404113806d1e1a11047b0422785be01ac15c906d01b202cc0e88f44803f14bc29582891e8e17840ce8049219e0a2425d8a1705be0e141a88901044e10ac00f8bbb1ec31a34250422785120f5c24e8227210e21947d88ae314e13d1e39990ce9e6b279c25d85010be206748678501201a25942784f298fb60b2a78ec55709f613cc326817d0aae13ec8ac84d4865b19bc19687008c0b1b743024f0d8972077423b908706c21104345460580b61c5437089e9032e28f4520896f11e2409c32489a70c0a14044c68a250d8a) (ReplayFast.packedGroup 6 0xebc183906484033e6436e872b06d2255410086a10c8e2b0c4e0473f8846182a350c9dd13b627844f487170e7e251c464890b13c638744488cad12f21a143b1899301ce07a474483e31e250da639586dd05ea15fc3508d7b1586191c1b48a0b1b961f8a350c6dd1ae625543508a9b0c8e399c2a282950ec11a8639586dd143233dc6bd8ac30c8e1a8267bca1919ea0bd42bf8837138e1c3c45085c119ed3e664d586dd137e41d40044f6793ae34bc7b34bf395c62c4c5f98a709ecf0bd44908ca1135a24745908e7505c23d9c6d1c1b503f534be6978873a1724074439859f0b420a3c4eb8f9913ba0a8481889d907c231dc17183511b4540c632384038a1a12ec024840296771ca432384bb167511be35c846f0d6521ce80e887320312cfe59f86ea90e71b742bf828f13ba27a44ed89e122a21c5c4bc8bd71d2620744e08add09020b8c4395029851a2732424c013002e0054424501d85ea34ba809c6dd204d2dfe25b8b7e981303246044fa981921312117c717045d1d56340875497cb41145f24d678032359a3f7c7150fdd37163218fa89a97017c6e24b17863e2c5a117cd4b045d1e2e012878a9833352c60c4f239a963c8a4b4c71712d1234e78b88d28eab1c5c3aa4e1d8e2e387252ec71714b91d1638b87448e7f0f9439f41f185be07c2551c099154535160358d44911302244444c1f8e2e307a7c1c72f1f05371e0fb8dc6a00b19bc82a4fd389f6448a6e2c24f1fa5114e0fb8dc4865b1c94196408388a6020a7f0c2df172d3f7e24d90849d87114c7614f4389a63d0a02fc24f00bd07b633e81ed0c353f662c28cc69f97031c5e34f4fa27e274217ac6dd05e9333635d8cf90979149e6668a0c85eb359417a8ae10a4e3d3c7d8852705c23f1e4eb89f7208a3f2a293cd650da61cac4fd89f313ae27dc6b286d30e263f1c4f68fcb0a8a19e4466894b121e149a7e5cc990cf23c2445089c3132a219c3a44fc79aca1b4c3958fb09f7b1cb457f4cf799ee28325dbc1d51e790bd66b282f515362eda73fc4710c152ede17a8e7f1af631da17ac2f51f6235943948bb713ae31e67418c9913ee27bc4e1897b13d631e44ca4fb195f6275a7b9c66b0c152ede3948bb685eb27ec17a89f69ed7075454242f59aca39fc4f689f30a8a411474b82f49cdf1cb47374e8385c21b4a73fce831cfe3d3e17182e518ed3cd601889d89cff39fc7418f350e52359479482e11e9e278c4d5899312f200c45db89d89e9f3a0c79482e115f53cd64f682e319153a0e73f8d650e521b4a73fce831cfe417c1708f29923a275a741ce7f13e639fc4fb8e7f1aca3a0c36b850513f641144fa89ed0a8a3d5c4f54f0d9ce20ae415d908f1e193c96125806c9d0739fc4fd8e7f1d0639fc822908b111a2b7417ad04505e93a0e2a289ec9cff39fc7418e8d85c631da741cd65153139fe6b28a9a9ce302d40a780d894e329c415c42018402278a3b0c9c513921d844e74bb993ca2ee45204e67825a278271cc9b11c5b26e45e189ae9acf03d47a24d658dba00326abc5570a12135263cc3e103d22e12621ce830c31310689988f697ef091412382bc9777004c5dd4bd1837a2fda5dcca3317531c5c0044b8597d2039c7948832923b0a544e148d190ae2a4a36ac3af05720adc05d81bd170916ee0da803e840327744ed89d913c245443b041f1a01207c2006c01f001a1cac4fb801f001a1cac4fd800d0d3e077400f87290e561b2438986410b76135429782012116223456e82f58cf22f92100cfcf07ae422c449886717dd003600f864104020bd400689e5134628e45198a410e2e196436a903f0012211c32c871713ee0b9436a8a2105e220ac44f887396ea0cf46ab46d58e2e13fc36a88731c7226ea439c2e513ed003617a8201003e191c00689e91416372c4399041144a432402a86cf14e603744518711067a2c846b3487389fe1b5414a89d505c62d94822800890ab0bc4432400d8a32007c32382010c820bd442a887311a219e4006904517ca228471689ee91a3280c73f87170769003633c801f0c8e190410082f510aa196443988d1123a1c5c4cf8a1d2282394c43283a116b221c47af8c4d14fa06f483a843505ca23e4346800d025b0a544e6400d801a157c2968911025a0614590491d8cf2002417282f11162219402a8c6291a3277402a8a7311464522458c2f110ca227c39a8f0903c20cf473a4873951a3f3c1eb84ff0cb219e45f78bf510ca0e845898f39121a136429780b312b23dcc4f9485593c628c438b908d00122d9427f903b20ae310c66342f58402007c320864705ea28e45198a15140e290438b915485eb080417a89fb0b77007c320864713da27d443989ea85eb080400f86410c8e0bd44f48dcb0b751f8e6408a248b7735cc51b89a7147a282c50c82e3131a1f8c6b383af19ae06f4549885710be2b7454a8ab90e6a369c0f085bb188239d23f1c2e30012335c0de8a9310ae2b7454a885485eb007c32082010fc60bd4472892712c6278c5189039209a1c5c846800905c6149e4588fab0dde0c1c15c80bb0cbe3eac33085271142208426245278e2e149c66342f5803e190410086470fc624744cb88d11226253c50189d90cb21c5c7d582f50012224c4e28d6510b6335c5aec1bd1ebd247600f864104021f8c439c3af0cb219e44988f7710ae217c535803907be)))) (q (q (ReplayFast.packedGroup 6 0x2e2c036860b078e42ec65588a7811e0a2a237c62d1d521a2400943599aba1a1c85941a78c7640c4067871d01e6069c17080ff0172049409386e2834f18a406780690e3a18ec4688a9b16020ae479f81511f6602e40d386ff01fe09dc85641a787fe3f7c439852d0dc503ce31d903115de069c0798fb90026410c64483f520963b741ac8b8b019e2b8423788a70d9a13b415c81510171229e31d8ae1019e114c54d88a712923b847944ffd852a275a770c31f0609229e05c84f3024e16ba1acc6b50d661ca46c240f38c762bbc4688a9b011603cc1459023079a13a40568d851ff9069e31d9031153618b431886770d123fe40798a9f079a13a45c5860b034e0e841ac44e9823e43721e6c5a51dc1069e31d860b07ea2bbc4688a9b1b0a3d9c38e81a7114e37d20d3c0f309fe1b3427483cd00d2069c0c781291e190d66079833d06b20d6c0c681850dbe1b8427980b90a06411488980bb2241456e776915980fe0442890c70d1142208426589eca04703cc31481f922b2408a311c63b0c16448434486870732005c31881f9171a188c5d680f722b3063459046238c460ef4287412b81e204ac59080b920fa033c238806ca11318ec54d89f28daf1b4439486d705ca27ca453cda515de07541589031114e3ee400983f50d12412c84448a781e6229c2795157912620e449288cd129614d428f851d08af1bac377845702763efa8aac9cd0b06272a8a7d1471f49450627f913f228239728a4c52f1e71397627f8e5d1519450627f9141228f02340c5914597223f3a8a0cfa501f2135c00d856f079d44fe26c901b0166006c546915b09e944f60eb806ca25f1c741378ccd0e021b4c1228375051544ae00e9125836a35b2364c60b0d921c02891c66718e1447e0de82aa969b0f6c1ef8a4a8ec31cac5a645378a6e1d8288cca13145214c4518511399ba28bc51b85311431443e5e884c6a217106c1e683ff09a23a3a881c873088d43ee0c585b0a1f322843874a7b86a629ea87bc3ef077a10b259ecb3d002d43d61f5842aa1e343c426244ad87e612b421650f199ba14c4517446587de1192877cb591ebe2c4c1518c06a1d7125424f85f0a1b702ac0a28a5884df43a4305808f04de436c35850e98c1633e435d90db884636122c3c299052e13942c38c208ff3342c3fc823c874f277c1d389b49d7f3afc50b50d98492093c1c450d783ae1832868c65721a23482869c65f0cc21d5a868c1d50c19433e00b905ea19b19ac35a50c98742132a863c1b903f143160f4820a847f08fc1104ae59a6e2b945f850b9807200d4272891aa16f0ebc2d64ebf94120ebc51d4a4d9422293451845878b0e3afa859c6371f7103b601a80ec88fb151443f887d110e2d24571848110a6321c26284e109c638842e185c508fa42ca85ac38507163f147eb824f02ae0ce2859c16702022d9a857ca3314062f2c50e50a994621c6c51e50a5848a1ad2850c61914813dce31c8f72a13b0754308509b88be11642e1509787de0e7a849c0490859423602a8a1ca113361435a508583a61832536ca6d0d7d41e651e89bf1d4e269a83bca3b0cb2290a833c39d0c5523ce47984d8a0cb2c4c7a9505f87fe3ee282eca851b12076403583cc9fdf3fbc47b505987f218aa82ac72b1585414e0fb862ea0a32ecc00a4c6598ca1c2a827c49b093e18aa825c26f04d618b2824c5dd0da134060348d00a0873ee40508a7b0c5940c601f80410c6140764dc9015851a273a809d01511f93ee63188c890c5521ce24c84970c550bf633c8a0685eb080417e859d0dc20bd2247c50d0e522d321b4c9ef22ae270a17ec2010d7a1b8443982fd06d225542474753803a36221dac28d13590a161428ed082ab05541c642699ee6182c235806c840308043a98fd10dc20bd42bf85190dba404c80e90c504d21c5c7334269a18a22b41da82690a8a3ee463d43b5a0620ed48958f578ff2207a1dad0311eae0ed2818d08d13c540763a982010e561b8417a85a90b4e0b8c5608d2f09d6024c16c50138ea61b846bd895518ed34be14383511a5d402633c8a14915b22b450a4fc791ca249c4b18a608ea71b8436e87531f8d3e665498a3c8ea73e6436e904504021b8417a85a90b4e15fc170900919ae06f477384eb0dae191c6fc88a1113e216c5898ab70ea627aa804c2e10c822edc36b84eb1e893e663708fb09ecf1aec358826f05153d3650c898d137e28f44d3803114153b9e54f80a1164135ce01e803f05b134be1c5838502ae068a007c72b001d22b64568c7a99ef20842618299052e3b9a65dd0450e1531e61ab80f116412f763348cba91a3019c0eb8a86901718440ee860c8fc70f8c30c45478a8e1d860ca85c48bb3153c26243e797ba0f9a100c6bd0dc20802247c2f50b42167c2ec906905ea16842cf848f0bb30b943968e3b20120b542ec880b2141123e17a859f20621b7424744039fae0e321b4c2f50b3e15fc4d989bb20623f6c4d742fd93ae26b417e82f50b3e1ca4320840318f10bf64fb89ad0dba27b417a857f0a321ca448e82e11d06191c66b81bd13ea27ec17e8d8b11a20ed2100c2011446279c69789bd06d2404c51a86dd142e28fc52182950a8a274c16f8bf3113e3f62350c54515c62c4c7a68eda86d327e4100cd2f1ece08044dd90690dba29045198717142a0b943958d7b158628e43238a070daa) (q (ReplayFast.packedGroup 6 0x1b8454d8f0d01e614b44398d6105b207d47f7801b220601ac8654d6185c203cc31d8ca120a207d40c48e74994323dc0598fee92430b844908ca11cea2c840fa8c410036246264ccb8713a92c0e31d8a9b025614bc64c8b0313f627cc29a89c31a4327c43708ffc999700741cc8ea0998b27ec29a89f0960703cc31d8a9b17f22c0c38e850b19520cc415786f91cfa3d9c23684da99531c74380866f14aa19b406a84db1d3a00741e74c998c762a6c0d3891d0dba27b429889f097ef206c7794ba3923a1b7c18e491d8c7604ac54d9045034e24744fd812b222603cc31d8a9b1296243c46689f5138627b44f885831f5a319c3408893111a19fc67b8add19c61d8a48ec63b15362e8a293ca9b13f5119e5088a4d09850d8e2e088a122ad0c7631d8a9b1e51069e31d8a9b13e604ae079863b15361ca45708e830da21b4c28685090256006c00e831d08ce1b7c36e8a5706c627b432b866f0df23a7405d84e9034e241475083d70b1e337c2e088a10e2219dc31681e103f2149c251846e920b0a544e44527905e20cc40187db0a4e273c4c889c512ee0ebc66244678c761ca454d8e83174603cc394863b15c23a0c368850d0a1204ac00e8ea107ae0e3c54d89c308ce27b44fa89eb120a20ac4f78be909c2163c4c14905875e2d6457182990eba130c2a7853b123e256c4ce8c0b11ae17fa233ca0b131a269c4ea8a19144a1b5c0228be91b32104a18ec12b0c761ca4741801d1d420f5c57086d30da2142428680f3153606f415682b103b62fdc12686bb0946177438084670dc20c74505898d13aa286451286d701ce381a18ec9ed13ea247450d8a01120a0c7248ec53b191e27aa233c9ed138624744f189d913ba43b418ec3af1c0d04ae31d87290da214345708a9b063a04ac72b863b0e523a0c54d8ae10da21434750831d87fe3f9c0478466825718ec3948e831d4218ec3948e83153618ac318867703c206e4095831d17471b847944a579932275a3eacd2113a9149e14a90ed05950c76079863b0e521b442848a9b0da600641b18ae11d061434371831d017639c406c8ee1067a295c6058c79114220843ea8ba30a4d31e63118710981728a432c8a2e9747131c26286d721a214ec1658b85920a286a52bc4e90c461c4445088210faa149c3e9ceed098e1b5e50583af1479149e4e385270595188e2c789ee89d328a45078c0b14010c7615e8c4f063a13a21b1c363057a0cc473e84e989723d9a1b1c2af066f03640ae8700825718ec39486d10a1214347418ae101e62a6c32b812b0dbe19b473e82bd017627b40d38295139e302c4e241a793c6302c4ec412b8cae00647458363060e093c19b86e113de069c505898d134e275450c8fa30255069e4bd89c313e227b429d858f20ca1bca095ca3d01ce0ebc3e982ca81e718ec079801d03aa36940958d5d0d1e1b440d3850d0a122a120d3c12b1aba18ec0798bb705c200740ea8da50d1e13a436886670cee19a48818a870cae438c3078a9b208a42240d390450c4639c436b857f0a5a349a36bc1a51975188e62789ed196e227c5898fab13f513a65828c911509069e26882bd189e32dc18381a682570f5c2748729025513a631d80f303aa183c5d9801d15361b4420d8a85160a3f9c1ff84678d0e4002095c0f303aa369433386570c762edc1708a8721c62ecc00e8a9b0e261b343478409037204ac52b80d518b904ae871812b01aa135a0d3c89f16261bb44fd412b950a0c944f9812b0dc204846958ee1067a1c3c0d2c8a10b820da2079c63b01e6006c0d387290dae06945c684671ad63c541fd850e88cf069c39480f30d1e188a0d2c0f308ce0fec07984670732069c31d860b0d1e10240fc808b1716195c307871d07ae1b5c3948a9b170a37d415682b1034a13a43708ba3025704ac4fd4ba3834e1ca4844412b93da3eac4e1812b112513a62b98161022613a2233c63b08cd2e160d387290c7603cc55a86d70a1d2ad61f784668daf069c079863b11a225b41e1806d0c16243406a86cd0baf136c02f82b8834f03cc31d8a9b1d061b445d5846707ae0e641f783f90c16199c5c581a70a121a346c2846f200219dc8228d2b0e1622842e084e113dd069e079863b1d06119c36983990c1e182c5c58667055a0fe41ce83ef07ae1b445d588d11536143c0d3862d0d121a4486785d70dae27c22ebc55d0bad1b5e33b85190dc60484654833d13de163c55a41a781e618ec741846707de1b445d5850f0da60e64307860b1716199c15682b107ae2a6c0f081f908de17742f381610226069c37084e993de27c42c784e110561f1c28f841f93f614ec4f641a793de270c4bd89d719322e12095c5c1052a25e45f489dc81e718ec079812b1d061b44233841f0a16143420d8d61034d107e7f383ff08de07e475441a78c7640c40958e8308ce0f5c36986d101e6234454d850f17ba01b420d83f3083e183c30582ad0cae11bc00984e90312332c4e18295034e2782237d04b1745119e74f8d5c834f27744ed874513d104ae394871d01e618ec81888d11536069c046808b0256047c27480dd031203c40fc862d0c6219dc34783ff0442182c770841b0dae270c5f288a10b820a5454089dc8257069c045808d0e3a03cc31d903111a22e2c036860b078e119c1ff863103f231e409586e2834f03cc31d903111a22a6c1ac846f034e) (ReplayFast.packedGroup 6 0x163c47a82ef11fa228477c8cad1d96099433f876312030a5c14c873b087604f247ec88b165123d62c7888b1f99233e4458aec916710045c8801b2035222e43b8f1a911306d40fc487b9df22ac4780487993ee270c33c887713f62a5c442887d14e62b7439a82c314fd21de4e188498dbe3ff241ac7370722131a407c78f11191fb6146890684cb1c2c132870e8e3f37b43e443d585ca270a0f8c58f07a9035e76589c881470b9439686da80831c7c34b9048807711cc26a4017875e25f200ac2e10571004e0f888f518ea20ec4808015002e004c020803b01461c4c38a871910f221dc45987ed1bfa203c41a81c90d8a21fc5ac85fd0bf60e8432b8e5b10922a4c44585670e02136c19780d6814720ec48088cf1ac61b0c43f8b5918ea028c7248bbb101f07c447a8015002e004c020863520251fae330830f0dd91f9e2a6865f0dd5028e41d89010d8621f456e87e703e223d4386867701451f9e4678d63067a203c0098dfd002a005c44482ef10762404361887f16262d640f888f518ea01043f587e71d4218d431e88351092301c40f8f5f180605240e38eba901f005c00a8013101e23f419e828f067e37f4444887a91fb005c009801510762404361887d15ba07c447a804111fa1c32467c013002e005445987ed119e37f247ec67711f9254684d84c2918f011477141f19166005400b801303e221e44638013002e00540f888790fda25420f8c83b12021c540f88c751076240476a86be91cf0a44149873b1712239c3b141f1802e004c00a887b1b02024c0f88dfd051e203c62cc34b05b92d5e2838b5696cf36dc5b385c497a71c6c5e94c3b9e02163c6ba483b9166005c00a801318ea31647908c611bfa0b941df8cbb0c8e1904424883b1fea30ec7f7483b91ea07a41f0861d10d61d9c5f4883a9977318454d8dfc992f142c3b04c6198b20a347904c59802e005400988b305c635ca61dc4ff1a1d2d4e286864716ad2c0e25a891494ef13642388c5c92c311b423885ee9243295406a8960923b13bc0c58fb89223413c7dc818b09e91e2e3c5870a91e70efc1708ba2900b3a7c6b5476f94e6416a0d0c5e90be205640d0467b893a10c221ac4390cf6193a065c6c514ee3d7a055cb1315c63bbc37584c30476051423087410ede02ac15280ca86c7317426c83cb0af10c7673d8804834f1b941df82e101e618ec54d891d063a069c21a836313e910d630a857f0b0a385a1b1c3bf05c218ec54d89c3077e0b841b181a70dca247418e850b009200fc31d8a9b086a207a22bc0670af110d644988970b82214c4bd89ef1d2233546914363877e0b84372891d063a01240958c3b11020fd455f8f1f0962062c6308e5e863b04ac31d8a9b13e618ec54d80f3007e0efc17086e5123a0c74370812b054227d4479843517660d8c06a82af122213fc577905106b6248418281b90c5a19dc22b8c669243252468f84f2922300746958d6d0372244433b862b07fe02341af8f0f060924463728f57197523ce15080d306c727d44f886e50b06427c40f889306c627bc42d84ff11e510d631d82a1153604ac1df82e10dca0c743708ea1202e10d241ccc5f130d0c761df82e10639115e2c189f0877f18ec54d8bf913f6115c31d8a9b007e1b4c38983bf01e637d428289ed2116224c42d882113ea27ac1d78db30cb220e222bc12b08ae18ec54d89f30b0a18ec54d89ee907302ec2ff81bd057520062c18a2e88af0efc31d8a9b13da115c31d8a9b01e600fc5fc86d30e2627ec41088932115115e31d8a9b08ae27bc31d8a9b01e600fc6fa85050986325c4fa44578c7604ac54d89f30c762a6c079812b007e2fe43698713077e115c4fd82a11296243c466897b13ea270c4f688010b8a151c62c889311422564377822f0cc63efa400c84d15ba213c58986ef16ea0c1c19e82b71cea2c840da8ca088af0b0426f82a113e60da41b189f10b821b844508d0a877f18ec0958a9b13e618ec54d8df509fe27bc31d82a1153603cc095803f1bea2fe4369871311be13fc1df84351a56252c48788cd13f625ec4fa899513d627c402289111b1e14dc22b87ab100217045fe8f0101ba038416c88d716f1115e41c88931142147428f822f08ad2446428884d0b822b74387833d1642037478089f0886b27cc4f889ef1a560d8e4fd897b13860d8c5f643bf9bea18ec369871317f200fc09580f3153610d41df86770d0e1a24490801d002e23e427f88f7099e1b844888a5713ea1c3444f8b13103e27ea490c8df09fe23e43698713206235b40fa912b0dc227ec15b8a571ee10efe47c84ff11be0efc316862b0b763f7c1ff82b7011a0aec3708ec9099e14b21dfc4ff003a18ac316839907f224842d888f916a6133c37083bf0a59248647c84ff011607e448884cf16a510d66fa84ff11be18ec21a906710e63d4221ac0f3086a37d431d8bf902562a6c6e3403f825603cc31d8a9b0a5e2c0c5c682e117f2248427f88f91ac236644888435007e371e33b84ff1b8d00fe316862b03ea0e7401f4dc797ca227c4388f6113f52446488907d1641366658182e10c762fe40958a9b13e227cc29a89fa9ac32c0c17080f3124223e431d8b8d09fe03ec77382d90d0e07d482c803e924304ac58182e117f2444c370863b171a03cc54d8d61124213ac2d48dc705b1358631d812b0a5e2c0c1708bf92226))) (q (q (ReplayFast.packedGroup 6 0xd7467d8e8d0082143c19586df05c618ec078c64716e2078416a833d01e2343a5b8cb71097e359c078c0f122313a6e432873481e312fc7278eb10a6203c26b3c4bf1d36186c4328ae31e52119a5b8ca392026281a287c71d1d1a0d741718b7119f62b0425f86470c761c047ab815d0a1e359c06c4f5786ba0b8c38e8387067a3a345b887010a5e33ec36f86dd0c8e18ec0208fe11a1f12fc6878e9b9bbe0a3c7964b718df22dc267dc35d05c63a3438e8e9b14aa1be43518cfa9d371c741ae8ac105c63d0c28186dd1d1a18ec3808ae9097240ac7a88e9b12320d4c7ab85b292330b5c16a901b123140ae1bd8367033a421c16b82d501f609e480dc01903f53d0e2f08f429fdf15ac5744d0f9fde343c7278eb10b0603c60788a009fdf1c4475888a110423ca62618d3f097e0ebc00b8a011ae226ba6bcc287214521de746864713d50d76746864713d61b744f884bf1af2406c1d786df1d1a18ec020871d1e5221dc1708b6519ae359c28181bd1fde06d454f8e7501ee0d7436a81b30bfa1be4298885f06c226144cf8ab92047128c6d34f299af2406c36f8f29097e3a3431d804105c2335c36a83310eee3e6c783501b808227d26bcc0411af227d2809c9bb134600c44c44d79932a12fc6bc4d1f9a3e283a64dc06b00ce15d419643379fc2055419b8c9aa00331ec5104ca985ca2d8419582b9099e32a27fbce8d0c8e18ec02084ff18da45027fac6df13c53fc64d48991138e25dc01889c49fbf1b7c63b4fcd8dbe3ec27d9c29513953e8e14689b481e303c44da48fd91fa26ca79ac9e31e6a264a7c2c29512f13a3638e86d30dbe3a3417082e51e513a3638e86d30dbe3a347d84f15811a022c3454e4f93260a3c4c74d7992f626b401889ec8fd3265c5ff899a817302e404240f1851e276c0188978807b03c401e45dd9442163c51544239c9e28a2020c6410e3a1b4402086410cce1c7436f8f150da63a34137404180821904333860d048a182c38e8509194a1c0478a86d306ea07647b3801d2069010633386410e3a1aec3598041011609ec13c860b0dbe3c5436890e915c2142481a801b01f60b7463b40418cce1c743208cf90d661aec3058f150da21a2c21190e90a121774020426b84f209ac359426fa1d209bc30644858a0a18fc1fa8d79093e3602041c485042e1ee43f4807d0b2a020a697c08b1a5d2f763218bdc9ee3199c790437d8d6a0df43584f6b8cb226827b0c3c30c213d5e380836522993d46143902a9e871bec7c28ca4802f005c4bf4f079cea3c1c54f4c0f8ace303a791c1e504053c861958f1f8e4e1c02651d0c908592af61eb8abc97f300747b5433785660cda55ec6771ad505561958a550d46055415c4041957a1c7432086d10cce183436f8701194601048974abd8e3a190436986d10cce182c5618bf9157a43a45d58375175e1c02137c26f1e37091414540b39d7a006c059915d21313c5e2b58ca503ae43047a186109e2b199c4aa871d0c821b444688f0f21d209bc1454f0f8e4632947b38701097239f2786c1ab039d033e06780848ce719cc86b4ef5976a3d9a771c41920652fe631d86670c1a1c745618a9b1f062b8441e868911121d4a020c63b0cce1834305871d107a2b840958bf905ce1d4c0fa905d03b20e6412582451aba1c0402086ba9d93043c08681931de92dc6351838c87ff0ffc7f38b70819b043c08880a701991d4e75486311ada42ec3a945bb803a00642dd86250c192af62878abc9c6b38d43754ec187fa413c7e74e9f811a023c1ae406390a2213c4108b130fa6018c7774e9d936e287474989849cbf160c4f94c698e2e160c6344e5782a601b2068c0d1010938ae71e84e29c2f170441090af21e244e2617cc2f1f15381e1708f45011606240fd8e749bfb089c0d147d99dda130c3ae80c5017e1f626fac68506821c326ecc5351c6a333a404c72f1011371e1b38ff69b670fec6ccc4f10b46360627a891d09e135d67ce8ff09ae7183430581d7079601b26b1c0d50ad2135a6b0c24d03b534868278fb89a3f160c5084d0f9462160c5144cd59e2e2392522ceed0a762912625c34f0025022627c84f307ea145a043c18d189502160428089010e004a65dcfc5069e0e225ddc689177531d62f785ed0976144a630ce2b09f12eee3438012965338047608a4891fb26044cd89ff141a00c450f48f598ca290a467c4d509ae0f14445c0d500d921262838dd88faf270c69089c30fae21244fd4879959229423ebc88b10f22f143eb48798dca233c4f7888b0a5e107c29a89f309f613541d0887913d6376447e48798dca233c4f7852f083e14d44f984fb09aa0e84445887911ea23f64fa865914d923d646789ef1d1e13ec4e1863515de23d448e85a509ea414480b80d3076923d646789ef09f63a3c05d888b09e603744bd8feb13291f5e445881f0dde1bac4fa865f0cae1b9428c89c31296233437182ef0fae27ac638864313da182c1d086c510fe2b8c2648145051a3efa3ebc65710f218d430583a10cbe198446789ef1116270c4a5890f119a1b0c43f887d110e2b8c56e87d110a6130c4f6896d11ea27cc27d88fd0afe164c2ca84f301ba1f5c38683451492297c09a831100da23444d647d78cee1c243eb862c91fb21f456e887f0f8e3d7247ac58319c6099479148cf9386348446787c71116270c4a5890f119a) (ReplayFast.packedGroup 6 0x15f450f51218cb226e283dc35106a6004c1a5872b1a9e103c890912f0e963b148368cd706ca12bc26784d120f611da897c1db0eee2a7c07d84ff05ea1b8a890c72b077e01ac193828920da1ccc0e88dfd1e8a019465051198cb2261a884c72f1fae0e1c1c2819f21fb0a2403650f18c7a12c4358433f867e241a876cadf15f143a618a8b1705be0d2c5bb82d503060c1413881b9047e2d3a0c1d0e9030640aa874c0b70306006a871c4fb07fa13c25c7c471079d07165c786830389437664682d4a1b7367c0cc4b158d7e2c543c04ad18d062b4286bc6570e0131ae14490d90d7507ae0f5863b13ae2a6c4d5905518d52c3e2848b0ea1a30b841df50cf85c20b5454f81891f1d432e0c480fa9dd714247754d4d8a163532864c1b503b142be31f8484a147038405f8c33898e01fc086458781b603dc82845818a0621da0f5c1eb0b02161a54ec50910ef190454e458798d626ac0f586411536275a2c0cd7b13ad151e72e84d887d316046198a6483d7151c02089e9214627040f5871713ae27842848993051a26ac05186470b0d07ae0f589e10a8e142485189930b0e0fa44eb458793ca278c2a390a3138221dc4ee804113d227641f08c0110ca21ac5ac87670b9a277c6ab83a112610fa632380a318ed07ae851887713260fa42a38877214607ac4ec89dd0b0a228464b8d0a87d327944e085c110ce23bc4ee88c9128e43b42c341eb90ee27742c290a313822794464894707c22e841f485c110ce139c70181ea87d3279402089e913c621dc4ee857d0d0a16145d083e1214627044648947121621444508c871b1e338c524899314be30041f48e04a14721dc4ee89e3008227a44f285471192251c48589d700ca325c4f0899312f2276438b8585008a0f842be8ba1105a1a1442b87791c0a400c4508d0516ea37b43af50038b82138243bc54709fe21dc20789d690ef151c27f89d70e562d8463b454793ae0bd44ef887713c2276c29885471382278c17190a313b20ebc0d981bd19ae400a851c72b215d21de2a389c105ea277c4f289d720fa276c4f189d9214627747528877135541f61718e108a8f279417a89df13c6276c4bc8547211241f44eb5089858231da83ecea505ca277470890a313b1151e4f085470e2e42222a3c2c113c214c42c189d713ca23244a3890b0a8e338c73182650ec6010467b89e9112641f463b45478b0614c4450889f114a33dc3e3829910a61e2428f85471eca046a857c6470da5428e2c78c370a76422602089e89533190454c4f698fe23da283ec53b054223244a386ef0dd6198c7df81450276131440e878f0a3e163c2c189dd1d4a2782833c54f018a2f1a82dc1f500791f7e361887f162615343ef8c7294c31fbc04e8a60a0b3162c6cf85c49ecb162c7b240ab95c602ac776504989fa3e5281ac19d0bdd36661fa85011b3140ce01e9031823e02e27cdc57f09e10a162b28f9d0ba2174c1424407880e130a55ad159098929660128a58866f0cdc4dd412f89be3e6a094c02521b5034e00e8ab4810b034c0424125824a021208fc11f010903d6094808481b703d404240b5816a0212052c0a50109006e00d812e8033006406d4133803204ca815c019025d03e600c80f881f7006407d40fd803203f280dc9a70f5a282a80bc98d134e3fac5055013883e27c27fec539075631ca7fbc9b3143626040638c2e81e303c450a4ff38a762f3a7cdcf4f2276138c5e580e712f906ee0ea81ba9f0b15145eb4127824e02127abcbb7019e0ae26bfcd7f0d8511f643e847d15ba099269cc23b1a7131a629a8c6894b3147c28e81390726296279ac3330571242638b85850a8a3b6c40e8ae310422b7442788930e1e09946c786ef1baa1f22277c90909dd3c1e8218ea9209e3c1a794d00706a618c46908f0785a63fca277d01709de32d277ec18d20853af62988bc28c0b1964448857d1142227c4d7885b0c0a3d7a746ccc717de15fc1eb8fce9cdb2eec3174dc3a29627325b6c4b1086112162428b6c9acf14347754ca9871a0e140bf8e6c99370fec315433582b6092c15983348e9f17243a78bec83fb09dc0fe48f9933e00c4518487793b63cd44bc471d931a2f5c50c435d93da2f5c4bd40f1931228ac5198d7113750106746863b00821b7c88486dd06ba1c7443b8ac101e213fc2848d2b1d1a1b7c020864711f226bc14789d891f318ec19b828f11f2277219bc9b31bbe3202078c0f10dbe276c6a3804186ba21dc171871d15821b74746804119520cac0aa87010e963d0c64d87771f360cda43bc35d01e21c7443b8fcd16ca13fc4f648778dbe21dc4eb48f99e5a320243bc0f113da21dc57d871d06ba1b74746863b00820b845b288f90a123c1c69581e113ee27bc687c3e11d0e2f2a67dc58f13e12dc62c7899c86bb03c4746863b1fbe0d7450a8ca913ed0d767ef835d1952270c7ef835d19523a3432389eb0dbe2dc467d4ca98e3a3a343238041195133ee67d8f851a1e0f8477e4d0f980221ac3b38be921bd33ee14a899296e30d7436f8ff71ff90d7636f8c8b01e303c41ae8fde8a1f370c4b9435d9d1a0d7425f86dd00821c74172832b02aa1c0415c82b716c23d0c64d81db00323af2078c35d097e1b7402082e319f6326c28780f106563f8415b822701b343f406c40f199f63a3431d80410dbe0d7417184bf0dba03c2287c6dd097e)) (q (ReplayFast.packedGroup 6 0x21f44438b4918ae200c56e8853190e2264132885c9677195c37a84f909ea17548b186e50e8e45fc60585350afe021c23c871705ae3dac171907722322a5c022887d110e2d2456e8b5110a6321c132902f10bb14cc8af45d58b4a168c2ea90bd00251bd65dd86f522ae03dc59d91630b4a13e4372885d20ee1c545dd86f522ae03dc33b862905ba0cf46e64b3ba13e1b9442e907717761bd48ab80f70cee40443148af1165a302a42ecbbb0dea455c07b90d122420f348b1917916ad1bd637a909f0cb22fa237ac6e509be2eec33b808720ee19647fd4087a282021c1e9c6870de9021e8a0885d0c7a0f4c1f78fb9010e434459d917716af07ac1ab8c7d05ad2cee0248b52810f021c88c48838e2a220a043c6e507de18f431590770e2a021c8ab867710ba1b0c024887f10fa2b8c56e889114fe458c19e8e5b16ae0e848a58be3213e2bdc89043d3a28218f41e98b3b1776414c0094b3b80924464372863d1676448461d8ca320ee32bc72d8b57074220c48a54caf810e19648b191570b0a3bfa651cb5303d645e48b14c3b8c7a217404391570dca0d5c16b86e10c56302c33b8c3b20ee31f6171909e98771c543618adf1d952cee59d82df213d2cee37290d120ee217416b833d0e2a1b0c43e8add0e1a2b2e33b8d1091bf03d418243d387ae450404391570dca44641e988df20ee4564361887d0902457427048df810e455c8b190d12242237c64b909e91bf45e40f586e522961b847c28c0b103a120466f43d38092195c37284bb11be2b2c83b8b3b0a1a1ca477580131d02060481683d2959715fc25d83d7010e455c31e865715961ac43898d7e91bf12ec02486e50c7a195c46f907715961ac4397909e9597217433b862905ba1c5419e8aca91bf12ec28687291dd6237a42ec85d213d237e7408ba50bd1217642e83ef07e60f5c06e808722ae1b9431e865711be41dc63e8e2b09761cbc0ce818b0d6217bc35d8677051214ac38a8c3b181531f606e915722c6457438b8cae91bf44e439582e322ce416c16a485d81ba021c8ab86e50c7a195c608885d02fa06240c5803d009218ac318867705a2427c651916322ba1c5c63e8c3b0d86302c83b88df21a5328e31e8b5309762d5c72d872f07720e1c63a86bb2212091c7e28e6490bb2eec68840878c7a0fd4608808701ee45ba043c6e50cae021c31e83f50092446455f84f909ea452c2bf85010a0a458c83b871b0a8a3adc43f8887213e2b8c4298af70b86448425180c71945021e31e83f51822021c5dd862f03ee0b3416980a110ba318487884b10e620dcc35a4ffb8cc2258c49387150582455c0b186150d86221443e8b1f15ba1c3438584230b2e1b844f1834122323dac03e8aa3008a3fea8bfc5a90b4e004a8bec6b319f21a2a8bdc659147145e615085b522ef2ea48b14be98c76415431d8a9b203920f638b90d282f305e431d883c82f32fa480e917702f12fa68bb82f50dca302c8a59119147219844b188e5124e3a9417291571c2245041f08be902f21f525f4c53b17d220ac14b8ae30fb145de88c8a390dca01943ea8f6b03d245dc75282e522ae3844073914107c23a228bbc065203905e68a586e505ea302c29d911914720b8c7089141209a3cdc50f8ea522423dac063828f008a13140f5882716ee1e0c0bc5175808a2ad28b5c64b0a39434e17a88f31e1b1b8400481ea9dff1b948ac86c31692458c443885310fa2b74728865f0cc2258c4728c8700ba2f7c40d8eff00a612a277fc963124e17240c98de111211e761448f9c876f45ac3728657107a41dc25d91410972128c397865f12c623943598f6b04fe0a2403686c5026a221486988030fe61e741db8bcf808a44623cec96311ca04d4869879d097645043628885163e44647b58661179e011468e89e304160a3c7864e2b8e5e2eec77f9166979f455c3728bcf0e2a0bbc32f866112c62394361906710fe3aec5898eef0dc2302a5e7c7150cbe19844b188e5124e031c3619067178e21fc43e805d17be14ec571887115ba1204599881117c630548af8ec31bc2195412f870c907b45ac3978b0f22322f3c41e9140979f452c0959121018e455c3728f6b008a0a3c0f586e11816108c29d8e2b179e03743ea917185c62dda8b5c72f0dca195c8b6917107fa459c7b784ed22d61b4483b516b8cae1cbc8b883fd22ce06748b683f522823dbc27685f10972161c2f6871522d63e74361828910fa1acc65d8add0cee44b27b7c6e5033a0fd48a083fb09e60f3427d907722323dbc803818f196a45ce07a91270dc545c6372865722da3de483b84f9149e13c48a084fb22d603dc608916f9776326c06d516d8e5e168c2d29166a2d744647b7c6e51ede1f528b3cbbb00260a1c3594f6f8e2a1b0c43f91650dc23dba2c3c3fb07fa161a8b2d14b15c619844b188e5124e1b94605853b052e1f628b0cbbb0d69394638a915d22c61b0c43e888716922b744299137190e363c8b08db71ca1458e32c8a30a2c3457438a86c308c6221c429913710fa2b74385854b0cfe394638a86c310fa2b74132870f110e214c2408885163e457c6cf834702e617242738cb108161964472866121a6297c3d187bf1ca23daa8afc6610cb23f1a8aec4df0cb240ea8acc659215130562cc8c14a2af196450f514b8cb2284a8a0c659140944ee3958d4ea2730d441a98012a25f) (ReplayFast.packedGroup 6 0x14ae11c84a3097212cc6d3806d002617dc09a81631f8d148688c83b70d82221453980870dca112c43e8add038a221c5a8872f0cbe195c35d86b322fa12e433b825304f6315c386874902ee1f548af8b57224212c616f910888d31504673444b810e45ea09dc53b076e197c56e878f0e161c3c132851f0a3a05bc243813b22bd0ede37283b70e2a41da1dbc0910e2e458a048c65902f1021e37280870faa024483b863b213e2a6c1c0c28d2241064e37081ea8123427c04891630dca0edc38a8677010e1f5436187150dca21f41c08add181629445e740918dca021c3ea809103260edc54b819d0e5e1c5433b81630cbe195c372887f10fa2b8c5898add14a21c2c53f88450afe0d141e685ef0d7614bc14486ef1f3a14ac8a58c0b1dda164c0a2915e879b0674397869d097232ea1dbc0910cae0f348b1872f0d6219641db43cd8dca112c1e68c0a88971c6c37280870faa1b0c1c0c5830a6a1c6c43e888716922b744298c871b6e112a0c9c091010e195c5dd8e2b08d2211429080130b0e455c0c98e512242450425890f119661ad41c08889169d161e290801301222bba290cbbb0cae024471591630dca0f346059159050e1ad42518c55183d11a637280870faa195c0488e2b22c60f3460591590b0636521e6c6e10dca021c2cd87d483271b94077c28d0fa9024637280870faa0244370859a81230f3407780910026058c3728c0b1ed618f48a086c510fa2b74442880310fe1f1c32f871504ca315c09d819322bd04ee2a08bd90276192c29043cd81de024400981630dca302c7b5863d22821b144438b5110fa2b744428b1f010e1f5432f87150b2611a48af854117b205040a283cc88d30d142c38a7e81231b94605809122c6160c04891630dca4564362847910fa2b745a480870faa321c225c65f19c61752048c4790dca302c31e91410d8a21f456e887f0f8e021c3ea865f0e5e1c5404882650e1e0d1c8af854117b204ec28f40918e2a12cc04686e51816021c3ea857f0b1e455c5f08f33089611a42f484fb2232452c8b283af0121161e8a081e504b6161a077c6e5010e1f54077834d0b370a5442240ef850e022c04786e5010e1f5432b8715152e21f456e80ef22ae166c6718347051a458c38791210e5e42f42bf859509722f846058fd7088e0e2437085e70bca067c2ef459b8dca2a5c43f8b1316921c54129865f0b36458c3ba915f190e36ec2c18c0b179f1b84422c65913c51dd638a87098b1219fc62b459b81de455c3728a97110e2d441438253011618f48a08f6b010e1f5432f86570e5e42f425c859b22be04d4146806d22420c9c1c481910bb6179c2f291191f4e011426b8111018a452a2cdc6e5152e21f456e87150c7a45047b58087168a166c384859318161b8432c912c81df1b9454b887d15ba1c5414382530c7a45047b580870faa197c32b8e51195a42f425c80ef22be165c2cdca9710fa2b7444288030e2a315c0c9c899223103be728872f152e221c5a88135051a01b489083270712064488c80e71be5021e37280ef22ae1dd483b8715152e021c43e8add09023052043c59b010e03bc7b591570cbe1c5454b887d110e12045a8819322423ba4422915e96af0c440618bd902862e7a0c9c08701de427c7b58a97110e2d444428803163e21f48ab87150b36197c16f819322be015c88c804516ae06f468e8af3006e2a8a1bcc33d06f23c022cdc6e5010e427c7b5877520ee1c542cd8a97110a21f44438b1f15ba2d4462381bd108a448416f911916af011415b82bb060e02ec5ec8b3b82860442422c31117b2050c0a383cc8eeb427c37ac63b20a9166e03b80710cbe2a5c442887d163e2b74623802704722f7c6f08a7f04b209842c3cbcf04150f365cf911883272b741ee8053179e10520b5c53b091903be0c9859b01de03dc16e8f6b0c4e0b5c1eb86f5010e31f407b82dd03c2195c3729077152e221458f8803223201141058f05082903be077859b03260ff41eb80870dca114c00982dd04a603742c3863b223241dc7b580450e2a2a5c7f5888510fa221c4018add16a210540878ded08ba014c1e640ef8b36064c1fe83d7010e1b94077845300260b7412980dd0b0e18ec88c90771ed6011438a8a971fd6221443e888710062b745a88415168a1c3c087845d02d60f3609f915e81df1b9407b80ef0e2e1c548b183cd20ed03be2cd80f705ae31f40c983fb0b3603dc7b58cb5014a021c3729077152e21f456e870f0afe1dd437080f5181602e42c180bb01de458a3bac6e520ee064c2cd80f705ba3dac0438a9710fa2b74387857f03c2427c57b911922421eb40e48e231ede430a2cdc193200e427a077c0f709e6058c26f82c10dca16d41e684fb223241dc8a586c31fd621fc43e80ef15c62b743ba8eed168a1c3c422859a8327064c84f485d85a618ca249c5a30b4a004a0c9c6f51826021c372849301ba03dc06d9119193618cc3a3863b1ed6078416882d3002641dc02284790d8a221443e8887163e2b745a8820b021a043c13f8191027e0e2c1c187130e5e0c1c8b18bd90326118c2dc85d584ca457a249c6f50cae1b9427c84f50baa458c42e833d2272124c2d38c0b167641dc31d872b0d612cee8768a9690bb195c37a84f909ea17548b1857f0dca1d1c8bf8c0b1676004c38b8163010e1b9416b8f6b22320b8c83b8a97110a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42b40094a53801227fe1469074916313fc2818cdd040200fc3708c7709fe140c66e82010c7622c482a89f29163140c27f88b0922b0c1c00a48b18a8a1b9488982010dea27b2425c04515e51b2e15d81d716460ae234dcabf07ea10c4168869b0c5d15c617a850b0ae2270c364c647171915c614a819286670ccc23fcca7066215c2199c47f163a03541998f2e88ff11fc05d897b0d961354308860b037a0ac415989950d921c044fc87130fae1b3432189ea8d9b3fac42587ac8d9711fc4bd80d501761b7c4eb890f119a252c1d083cb07920f0c2688e7d00da27ac04286dd0e02075c33982b7035227c438986cb13f21b1c442887d132a200c56e80451b4e3fac209805301ba0f5c27a89ef07b23be40708d5288ff243c46684d709b60e841e583c9078639f44f582b90e020af43668713037a075430389f9132a0294363888510fa25ec58f880315ba01146d387ad1a3a104c0f0825707ae18c44fb8df920c622d40f1847e8ae3329c0eb82bd194e075c2b88b1d09a618423e5c7cb0555020603586710101224662d8d31213121167d28429079e1362236c06d1f3a17a423684d48fb310a420047d5833a004a3bad0bb0c1d1c7e06389888dd31d4c374808f011607cc82f90b307323622374cd770ea51b6629d87d88cf70ebc32c8bc08c0b260c0638a0e8bbf140c71d457d8a56019482a840f192e18ec27f85910afa267c4d189970d2a266a2c8ca39209a28148978a308afb14ac82a863b081e13fc39582e300ca34bc64b82e30afa26245198a07144240fc02287170b220bc4415889f0e1e0cf473a8b21123207ec0da80dd1a063bdc6b28a2a8b230b8c37289bb17720724724834b10c20b543a68b788afb0b8c04885910afa287438b88b11366002472481eb10ae0d2c54a8db08afb19e41f08e530afa01541d683a5130a2194435804510e21d9c621864f0b9a11ec21e8a530955164633c8a0313fe1c5c448860505e2227a295c091139e270c2c88eeb0a12274402486790a56271425d8b531d020f5c1d08bf48a5725dc2c88509132201142028eeb13a2012433c852b13920edc4d4913f039239241d0885710c2308c437874d03ce1944106828f0456097414185938f6a1efa295ceeb13a219e42958e5310d60e843b38d570b9a272a2c8c72b12ee23144a189cd0b2218ec6a68aff160a26444e289a91392370c02281c91c92215c42f886115ba2d44429874d0412083412b8717063a2dd46c7871e8b2326444e889cd0b221c5c2c94591939a27442ef89c50e2e16422efc50b0db20b9438b89a90b2617565ac8e488b27227c4328e8d1fb227222c8c5871392370c7ed458796b22c4c2fc86eb07424522295c67917de01541eb8b531389148633d868a8897164407284e2815714ec05543818a962f620f6c5a518a505e624e868a81df1ba42614091a13e112c372801f20ee02440bc81ed224214848a080ef09fe14248ab916307c245e40f583810faa0b8c1a582d705aa03740f08e8709cd0e060f6838081df07b489086e5003e41dc3958ac101dd1486372801f20ee325c0bc41ed82f21b9400f907705ca07b48a0850b0db107b60f6882f14e61b9400f907702f2112c1db915707c20b9432b861d1ed607840f487d520f639d20f6d11908961b9400f907702f20edc8ab83e1012207b469187d4876f13fc63641ed8dca007c83b82e502f20244395844b0cae2d9483d82d709fe0374704915682f30244372801f20ee0edc22580870cbe452c17a8c0b0a761484172817922c614ac8a091191ed601142c3877b0f521ffc4278865205e3e8429b915f03ce07b410487d5037a335a2c3c6e5003e41dc29083b722960b9404382f5181614ec5f9452b8dca007c83b852105ca452c04382f5181614ec048872b076e191c6488e832232455c3ea8bf31ea505e6372801f20ee1484172914b010e0bd4605853b0122112c0bc8ea51c22455c61b91408a43448422586e5003e41dc04382f51816452c04883b70cf214ec3858c65114220841528eec81231b9400f9077010e15fc048914b05ea302c2c1858f22c6455c0bc8e6f1d4a45048908f6b00624462048c6e5003e41dc290809122c51486372801f20ee1cac04386570b061614605915719222c1427f81dd027731b489f401f876e1afc00f9163076e112c57a865f10fe221443e8b1314e62b743f2893d0cb2258c3308cc70e6a3c245f7858b04c239cc6dd82c30005007e32b80870e5e148425d83b70dca1b0443e8add009214ac2bf86bd0e1619dc84386b11c8e0a1c00f8c0b0276452c7ce85070be644340cf801300da126c48a45218a424502295c72f0d7a0edc22580870cae1b947b586c110fe221443e8b1314e62b743f281c50a42450425d852b0512391c35d8677003e315c386861b0e92302c2ef81e70b26012c2a08d9d000514ae29091410976021c1db86e50d822214539844b10fa2b740e28f6b22321cbc35e86570a56452c2c385930bbe315c09d85d48bbf1af432b81770b2a1c342eacc0b0cee007c358459b8cc2331c7848e7317dd164e225865f11de457a2c3c52b20ce452a295cf9d1e55148604383b70d822214539844b10fa2b740e287e510062c7c7b591190e5e1af457a865f0cae101402286490a4209fc14482871a3a082c0d581e903ce14ac358867718ae1c3430c817722be012c5a6829d0005) (q (ReplayFast.packedGroup 6 0x2c2c66b48b190d62d444588917126f00cc01a88eb9c8223ea458c7c30e9e0904592891a8f871f0c4974807920e221414a890b0d821c5436f89328f8700dc01c8c9d0d891ebe5ee8fd68f4f13f4531477d8176043447d474f806e00e464e85cb16d624ba2e5c72b121d143671488fe848300dc01a80391d1105ae3628c251c41026e2708a1a81330104516409794a2370c38540958b1e05aa039c50d0dc232da038c60f07322a12006c00d127501be43f887d16262b743768bcd14fd013e3338ae9181d01362b28e4c809711fc26d83cb1cfa0af2006c06f00e20134039804b009e09044b88679001a25ac04d896f152e21f456e8a7f067a24dc0378071009a01cc025804f048225c404c8095001a25ac04d896f152e221458f820b03d2250c0f0888716a2025c475810e8137252c0268073009e01c4025806f013624fc12089710dbe251c14a8943012a025c7f082df040e02ec0de8dc10f4e1ebc54a8b510e6a078416c80dd020e24da103c32b20d5026e36f828f128d01fe0e48af2801b3a044a58241012e003449f809b129e081c6ed8967074204ec49b895305ea031c4ad8b9f00fe3bb2103c06f00e20134039804b009e252c006893f100e0a3c3a689470b96250c1718d7b06960b547e381e1040d172e0378071009a01cc025804f048225c404c80952189026e3238e64801b252c0068943013625542e5409b812e026c32380a31fa2257c49b89570b0a1c5c3a745cb80de01c402680730096013c1208971001a250c0f4894b0e56253c3be85cb16c100364a5872b0dca01bc038804d00e6012c027824112e22b0c6bd840f0c8e253c3e1834b0b96255c718877d07c21ff40f08481153e337c06e895b09ce15fc00645cb85ca1b9475283b71162257c4a982f50e2e172c031895a8f8701bc038804d00e6012c027824112e235ec3958ac30c8e253c1728e75164207843be83b718a91df64ab8e3107c21f0c3fe44b18e96005473a8b21036a07ec703913304e20c14370814f003512161708f3c882f0eec26a4241848212144b54241809a013c037807100e6012c20b8fc7048206f46e087a916b23d7c7404417890a25ac02080f312de24fc71f848512d609040de80f3127e01044b78e51082e24e4079893f008225bc7288637129e026404a8097040607843a984b11c1213fc4288953126e1df47134939808225bc3d788531c1212c6641894a890b09040de8aaa882f105c12084850c7218c4688867717761a240da88891272255c0f0896b17ba258c25887130e2a252c4b7819d06a62bc659787ab9e8e0762258c963037a1eac2c7895b0dc2251c564870d067a0a3c4a584b1127d1eae04c80950e1622843d5820292c7257c38c858516d244da49cc96b012e026c07b8af118c22ab4044895b12be254c2bf85310e323f72242c6391ace01045f08d6b12be25bc4a98939090a255a20bc3f512ae0fbc31c8241082e25ac6b3804101e6257c4b78be112a624e43168d87036a182477190a503b124e62a286770e2e24e220bc9632246105c4b7496387de0fcc1208bdd088e0fd44ab83d70c72254c20b896f0cce182c1d08ee30836258c5b9806d048a1aec38987231c2235fa5b9c3f512ae0fcc1eb806703b241445b98d7f18e615fc2c7852f1762256a5b9c0670e261c647b3895f033e329478c49638cce182c1d08dc50dba256c2c78d7f186a1c4c2978700882f0fd44ab83d7048206f404c80950d8a221443e8b1f15ba120410184e503c20374204867714fe0cf416482dd12850906120893f1d0e25bc5b9841712c52dce0e48e4916e6370220bc6351b4a183c737896b1d0e25bc20b8885152d105e1d086571cde25ac120893f1d0e25bc4018417129e0f244a98715051e251c523853b1c75105e04a809b082d3a1e120893f1cde25ac0268073009e01c4025806f18723f1c0e48aab95563702740c04112dd39be120863b127e252c732d055051a250a728ce3f0e2e257a71fc095012e3bac49b8953018e04443bd8ae3051e3bb44a38e3b8dc2256a120c24112d618ec54d894a848338ec05d89370482025404b811084832d441204e3b9c7625bc759894a9c7738ec15e8307111e195c6d280909c77252c38a8eb312dd38462c2895e9c13257c89b85cb0b0a22c44ab42078392026404a82069be7372c8504ded80da3e745a54acf959e1b126e6c569150d36e62838f18949724bc4768a4a9b6328b438d8a269b3b413c77e4d7793e235ec4e54d659af640a26abc54117b1354e26984cd0d951fde361887f16262b8c6dc8e771aa50f9e11b8fff17be235c3fb80e107ce3b3258ec7011e62035458e4d5385223a542614cfb82820514088459b8cbe166a311c24b02b601b21b4c9ef19f60da2286c6230e15108e2118987139e2fb450f40a38a1a028a311c62313e1353625a8ce7878e10ca672cce5141932be74e8a1095fb191457e4ca39f0240c2217c3d7085d31f682281a698ab2abc6504c5385ca0efa623c0412089310e47982f498772c040798c8305cd04ee27f8c830275211627f8fcf09ea062c4224c1f8972307a611c19d1975307e2b28e7897eb03940708a4a97d30e141c6817f1d56068a5f0c50b203d2f3e2408f00977338fc7804b7996b22b8c88785fc96af215c42f8a6b15ba214c44a8b751b1e25a25a9c5091d452c8e31b860a922b02ec48a4af5a272) (ReplayFast.packedGroup 6 0x243e002800d1c01242e0068005163121060068840845f0014117400b800a002a39ec0050e791cde00287368e77001439d4907800a296a481c005001a29223b1c005001a1d8a3afc00d000a1d7a3a1c005001a1d0a03ec005001a01f23a0c00d0e811d6e006875a80bb003402e4757801a1d5a47fc00d14bd23ee0068bde91d700345c44755801a00143aa46cf81ce1b3a45fc9f30b0a27ba458c64111532e2c6b940a38c8e028a445c49f0b65021e0438a46900f2d645898807010e1baa403ca3d14321b5c2fe47ed8c7a36623e4c2d921960b523e1c7d713f11e6e7ce888b1f3d1df67ce8507119d1bf651e8a190dae06ca23ecf9d1d1d104e54f90cb1ce90cfe02089d4858b3d7c4fa4241985205ae7a09132813f1c2c04f915514a2278204fc70b165a455452889de80ff1bf40ed40778b0a2dd416284e280eb0c1c18a86ef13d100fe0028265190e2d9a01bc00d161200da01cc71517b100de7578fbe80671c6423e401f8a5e3c82002c039006600143e1801e8067003403a82411256001401c891b110215fc3e1803f125e01fc499807712461c6c209887d15ba221458f887f16262d244878037006622a44ac86ed0e1e321c2a4830711fe38a4579809f120606f475d906b067d01de0028075048224ac283901f00ed007e03f8933121e00fc00f892e80ef23fc2098885163e00cc01b8209037a01d47148903000a141c48782411256012401c891b07ea2afc4408b030b4a3f5c8368fa5057900e601f816b125d00d602d85f0800b00fc49786c5001a221458f887f16262d6401f892f122600d401c88ff0cae01fc4998077006e00cc00288a90412082c11882830f7e1e6c0e78c0314be1c5437581490dd900e601c88fe882700fc362892e807323ec01f892f12260904495803700721b144258885037a072440189270efa22aa208c1d71aa6184201ac03f125e01fc4998715007e24bc01a803908223b3448d4411921e244c3e4841312461cbc03a8241125613ec208819d0b4a17b402684f309e23e742b4818907f60a241c483cf1f023f5c69884d88823244c3e4841312461fb420880128fdb01d4120892b0e9f168c8714411848224ac48987c90826248c4878e2b11fe2eec03a84fb007e24bc0198039217a128c25c874f0b9e13541d08e3308221d1c40188068e9f01d427d803f125e249c03f8933006e00cc01c84f11c661b0426a887f110a14bc5898b1f10061bac10485f70821104e493803f125e01fc499871b0d7e00cc01c88851006104c1d0887f162600dc47f87ed0a5e25642fb874e8fdb01d401f892f006a136c05d8feb11f51f26120892b1b4a06f447f807f126600fc4978037006608245668a968e9f1eb447d407f921e01d4120892b00fe1d3c3e48e0b0e4a25b431a8ae90fcb33343808289194d1f26333807e8f8701d448d8241125618e4824474f80fe243c03a87270ace2a9c03f8075048224ac487896d15d101fe47f890f0e9e248c03a85670dbe242c4938037006601fc4818f210656195c3e18209037a3acc06a8a548f87243c3d48b590bf60a540de906b120d01fe01f892f124e00dc019807e8e9f249c3a78903007e24bc01b803300fe23fa3a7c03f125e00cc01a88fb0e9e02ec0868b51110e2ce23a7c90f1fc2241c14a874e8efb0e8476c474f8dbe242a03ac07511fd172e1448ca48a1b2eec7f442bf8e322b2457c4075807e24bc3628917110e2d4403a8937120501d6006850d120e00cc01b8885163e08240de820b0462221c5a88917007e24bc03a80351152243c16f820712661c5447d810d021e031405d82bf060e3f5c5ec844f0a8a1d0470d450d806600dc4428b1f0412221c5a88295051a240c0de890b121e0c5401980350efa0af201fc74f007e120485c403f848224ac01f89130c7e00cc01a8779121e14340518b0f120623ac48b450d921e0904495803f122618fc28689030b962bfa286c923121e0904495803f122618fc28687c3158a1fb23e1c00d122e20743a7891b18121614426888d00ea22a401c89330a8a3b6c38b87451f0a3a4437785c508b234e2286c03f192e244a01fc00d0e9e246c01f824112563bac4918041126601dc03a8035115200e42c2871709ce36f441585c1162621446c7850d124e069c481828d0f92301a286c00d162601044998241125601dc03a88a901e6240c147828d03d61f2437786e10a6a247a01fc8fb0e9e246c48b8241125600fc493850d006600d4063810d0ef21204710403f922e00cc01a83af1866031c4818917075e090449580330072104c3ff8ae3007e130a3a7c90f11f6090449585cb1b6a244c3a7892711fe1f0c27f89170062314c48147c3848224ac2e58db512261d3c4938b61120638a43d48b59051a241c1718b0b117e245a3a7c74f0f860b8c48747c3920e1f0c14689028e9f0904495850d0e9e247c370828f12151d3e120892b1602140c491863711f62c3448b8033006a1d3c41387830f86390448147c3848203cc495474f848224ac6b8850d81e6240a120c7e510da1d34458850d0f86240c3f288b1124e21945ac886d0e9e090448d861511fe24ec48382e116ca24e45858505037a245c549891292771f0c3a680370066082414a81bd127522c6436874d0482246c3e1874f0c2a00dc01988b1120623fc10481bd1272241c14a893b83d6340c487493985c2))) (q (ReplayFast.packedGroup 6 0x420a426c851109a170456e8cdf157a3b2a46dc64113f635ec54d90b091031654388485584e2431a334c6691cfd1c0e0368fd702ba0ae20c9c1930e06434c6954193917e064c172913b12aa220481f857d0e0640ec42a8c84832734ac46d81928f6b1ed448140c98182032453048db8e060022440c99f0b0a266a381c8bf11021c0c38988db1586370a46dc8810e261c0c57f89fe8e0f0a3c0c9470391021c5c50e85990b2e1c0c38386e51a5618ec323864114660bd4501896f211a0f84435886d130a2ae43ed88c703ce25ac2be48818dca409a04fc6bf15be027a3fac88107ea16a4690400b85220a4c2fe800b0fe91af6141875b0f890fce1f98b6c876f324c04cccf71452026451389f1076e2d4c50780a314020ebc7528a1b13060b944ce812b1456236c5bc87fe876f0edc6a181ea89d30b840958bcb19ad12c684384b30972308c00943b79a0a02645138cf718160edc4da89f105ca0c545a982b9014602ec27443b793e233dc5148d05145e267404c8a271c92215c54a83b71456321439a89cb03c20b8c7e043b7933a33dc5148d671dd628045078031130502662da86bd013228bc38b84b103d600244f88cf714521af404c8a2f0e2e069c515899d096207ac4848a0f0b6a237464b83b71402286c69583e1174220b44b1888d1c0a300c6dd890b200643e2258c6bd013228bc38b8909141e27c464b8915136a069c1db831514362b344e5834b096124564848915141d1ec638b87b0922b33dc35e8099145e0a342be49098d7a026448a8a1b0b6a34ac25f91131212272c5d189b51d26260a5d1c915143616d469584bf1212272c4ce8ba3145607a46878a0113e2191c54d491593e228bc38b8cf714523f4450080911eb124262da84bf1212341451789830e2e444c67b8a29133a27c41718fd1227628041d78031136a335c0de85fd10be29ac4128895099624543774909858216d435e8a1b1a5634cc500809919ee28a41d784bf0b6a23745179113186e242451588f3136934ce323905513e132ae49186ee97bf3ce45ef8c5c959b137c2da8d2b1599237e27f8f39121a15e21acc64117c21b8c1ac8c9d03ea3b044058d33005d0d660798da5115e0764125824506b20d5c46f43598c820d644058caa99ef33dc4f84d23920e0282682c6bd013133de35e8a2d12aa26d4516828d1aed333614689ca996f057479a42c7952a120416347e5a2461f9264ed1250c19020603483cb010234c426d4b3b828e2cea62acae91e3d2afe6e98881157e18f4343891c9243248460747e58cce1c944b6863515d2013c3f24c4f87c207c2612c66f181d30866b18e788c8b142c3228f9498333e3c0424c019f1a05fc0be82d697eb15fc2968d2a97bf453c72e4bcd89363e9a5e5c509160d2ef606d8f44976302147038f8e8d93142c3644b89a28e3972422c4711c6621125b9c3c31e212dc62d7914496d71d7c6d0445780d6115a5b4cf9d09b52d9e04284d696c3023c045905e8e432c14586872105cd20e65148839139d2d5e1fe8e6c969b0acc26d4b3994aa1c04653828919512ca61fd8d5e914f3d9c66688a709792c9616880b88907019c8668245150d11ee241847b08292c8689e906c9633017c26d4b0b81aa3c740364335866a1842405caef17763dd400946cb879611da294c213042a25a2181c24d003a076a180c6df13bd0bfe51284fb146d09ce11b8223829221020a8c0910dd504c636f90268143198432f88fa80970ff41fd804b010a09cc0ea80a10c1e1844045862703760c046d7404b87fa0fec0258223208618dc09880db09da1b2c26c82eb0796181c860413187f6012c11180b90606054426d81530a5204c20a8c04b07fa0fec1e581511015088e7c0909480970ff40ea8fe301420af40258ec501160d6c17f908f1016088c0dd81f505d5088e033822284e7021426880a10312063427940a18026028413981ba901701b40eb82bd189e012c127880b0dc5054605c8151023e0af43039042858f0b1c2724b0182c6046a01fc71710a200fa566ca2b14020f844c18d23105e29cc600899c958b1cec3b14aab94562f2c5004aa3936626bc524897494c7298c14689b292e307a4073896b068e0d1414b829912e1298e2c78b71140229244c14a61920e23ea52fc99912fe283452489fc94b71d7c47d4a59936626d42e689ae949738f47804a4987c207a40738e8892e3245c744496f934e1c5c4cf496b81ce0b2a002c0051e2500360068a4a8fef001400687f687cf001400683e6815700340554969800a00345fa459b801a166a4b3c005001a3b924b1c00d000a2d5a001c005001a000a4afc00d000a29824adc005001a2962484c00d1211020e002800d010520d6002883492030034002890092af00347644953801a001459441bf801a00140df494f800a00345a646d9800a003436c4129800a0034094478b800a00343c548e7801a0014473494b800a003474a48c7800a00344634947801a3ffa076c00d01d9250e0028d3a927f001467b4197800a065a49dc00d000a25a2210c00d0841070e0068005038524de0068eba92670014551492f800a30623b4c00d000a1da208cc005001a0462495c005001a3782493c00d1c39248e0068fbe827b0014006813c923f00140068bbc91af001400688d691a7003400288d2923700346824917801a3082489c00d1ce5) (q (ReplayFast.packedGroup 6 0x1cac17187170dca1d2c15d8939060e02ec7778e17112506966ef870a8183119c38b84bf0182119c38b85450b060694177823d15ba1e3c6a0423d80b2119c38b8545103a2234377823d060e0d720d2c4670b06016416087170a8a03c440e888d0dde0c1c0d289ad06bb0b8453841a588ce151425f881d06b903c656e878f0e1e1c2c132851d0a3e05bc2438002814b26bc063897c80b312fc2338059107a242202cc0591142208444f81a508ce151426186410a8a2c4c593895880b3119c2c18519034a1c5c25f85c700b237e44aa8cc701e101662338059034a171c2c18717097e151431b870b0cee35ac31683d700e206d40528657184e2c8a052c5830e2e0994385870f0a8a333c6ec8745111a121c3c7851f02de240c5a080a5124a131405481390235029633b84bf118a27144e48c9b098602941d188f30e6e0a444d445c78b061c5c2a2881d10421e3c4498f5d12b10dfe4578304834b01640d2809906fe119c38b85450162119c38b85450b8e1d86410873f912605422e3c4670e2e160c385854505fa299c826437f88ce069404c858300b21c5c2a288db0e7e224c446882115ba1e3c28e809106fe338c4928c690e1e0994243876316aa24021bfc9c514ce273a0d2c4bf05ea23cc23387171e19030686989088163227c03bcb1302a101662338717097e01dc17a80990b0603040d2837f00b224d44f789f7119a249c4fa405988ce01dc25f82f50132160c20287170a8a1d84446889715ba1e3c429870b0e1e099428e851f090e05bc4818b410162046c02c813700a6171a3b0c4670e2e06942a2815086ff069425f807705ea0304233864701321c5c2a28a9b00120dfc39f858304ca12fc4498897104217044298e371612108c6db8ce3127e1d8a39fc71702a10dfe2c187170a8a228444f8779104217045898b09098a108c4ac8eef0f621cfa0d2c46700ee191c25f82f50132160c37285730e2e15140d2876115361cac0048a9906fe228444f877910422c4c2618b09098a256477784610e7f248c282c0c701550dfe2c187170a8a1c2c33b8a5d05120dfc1ba8bdd00da141432b8ccf185e223405d878f18a20582282c73f0d610696060846700ee12fc17a80990b061c5c0d28df8818314143b089c30a0a1d8423380770ed612fc17a8099018218fe14a81ea8183160c38b854505de37e444f8b1312b23bbc45088210ef2130c5848461124501de0608fd10c7e119c38b84bf0a8a23cc00481eb0dc202440a88ff71126223441085c115ba01dc71b463f818218fc2338717097e15143b088f31fa2064c74b870b0cee18ac316841b1b0d030631f84670e2e12fc2a280c111e61dcc0c989ef0ff21a843708e97105602643858cd319bd1dce31f8afd07ea02b440286310d1e16ea060d0af080a119c0c986150e2e12fc2a288f313de27d43fc86e101321e2c66f8ef70ee602446ec89ad185e030414887fa8ed70a344e1446788ce1dac7e889f28ed71dac25f82f519ba064c233864713e61cac54d8ac310591dae4f9876b0132064c50e84670c8e2a6c53a8eed103a120447c476b897e1b84479876b03d523e6323898517da41544e6446793e623e44db82e5097e261450188e112aa0efc5188a4d05ea28cc4cf8cdd008a119c0d98bc3104606f40e086631006340c77988b503d6255e0cb881291f327cc6b2898511f2280a48ac05d17ed236e25f88f2905b32bc4e64801861a242a38ec0410a4d143e28789968dfb18dc58786e88db7193c32884390876084c10a8595853a0bdc39b87110b2a240a30ec86f0c9e194414d843b086e0844530452793f6187429388f3137e1bf4323828d20aa2752293c6fd091e1bf432386db0a4e26fa36dc61d14321b6c51282f5146e200488988db147a290415089a721e606cc1d48a1911e2263438e80c7103a123454a848107ca2aec47346db905a245437e85050c8e1c4c82286db05c629e2416c9a711b628f448a81c91482187417a8a371002444c50c809911e220b440e882315ba2a543c78a6b127a1c3c28f85fd02de0ea447349158dfa14144df8c6d13f520b630e871c8f1720ac2e08ae31142130c26283a90f151ff60f090dc8ef3227c3e388a1104214f426281390a3d1bf630e88db1e9a1de486887fd0132282c30e8a1914821de446d8a3d05c21b5c5bc882b0b9a289466b81bd0dfa444c2818b068ffb187446d8f4d0ef2187486882f48ef3282c4d3877913aa18744c6828d137e1ff42818a25149223cc52047fd8c3a275414689bf1886236c51e8a0b0c3a28644ea828d137e27ec88982e514ce208c5358f99052a06f45a789e88ef327544fd8c6d210518764b788db14161de430e891517be27ec09dc4ff0e5604ec42286d08ef318744ea8915148226345128a49134d187630e8a3700ca27ea30ec5b5122a29044c688db147a23c455e9045081e325c17189a709fe282c6a48a252082011441687790ffa2ff47d08acd105e29cc477861d03c2078c3e4896912ae26fc54f90cf18812b362708a24957b2b3451284ff15792b3646d8a3d122a29044c688f109be161455e850b141635245d089fb05c6269c022882d0ef21ff45fe900311422dd419e82d701ba139c4178a730c3a07844ab8e75137d2af620789fa92df325c4fd49158c7624544ea905513f5014e0298b6a922b18ec48a89fa92c7017440d49159536) (ReplayFast.packedGroup 6 0x1044ea8017138e30ec27f8eeb1b8603cc4e6800903d61b844e58535199e03c444645dd8e3a005c77589c68b8f005c4e344e9938e005c19f422f90a2224c4508c870b861bac377822f08ba248a264c667187218d40eb8f0e891f06c41824487818e0a4c1558291120e0c3c47d44678a020fd431e8c111b66036c27a4423852a277a201c28919750da632183c90a0e12ec0248432858b1c64361887f110e223c4418b1319da214c18786810cfe02f449742a5886e14e428e4281910e214c43e8add20b108ae16f84b9096644e4884420389763c640d9d005194905a60e48ad482570e0c3538386820f0ebc53640bd8a92197c4ac40b184ca000a052c02d0dca41144f58707013227cc662802d13e6160c4fb8995119a3ae4664867903ce227c4528ba118ca2c4c4298311199e02844bd8f650ebd01ce432889f1d1900b63b589f700c6142454e848f13ea26544f581c9005a0b1433c885715ba2a54388805517de15fc43489ee805b01cc33c802c80e72a74048402d8e52123c4f589950a120a040228a9d13ea072416088cd189a215c42f8861152a21bc5a8874d0f9e01545688e0f0c3223bc106828f005a27bc1eb83db00063f4c0b981690132041c05e8a7d0ca2241c21b822b11f5018e4f68017802e029403989ad13ea121c4f5809117aa217c4128a6b112a0ebc37284bf051e07ac370901309920a9437940178162018c10181b3014a005c38984870b6a04ac04c853b06d2100c17284230cf626844c389cf143e0efc5248a38884725f44cb8ba7138a0efc2c78bed140e3b4c4174403935e19ec4dc4369813214ec05880a50122121c25f8e3900c60b8c0d980a5097e0da40478351029609666508f92825712fc17a8d51097e1b8417a812b18ed02c6058853b0e0e0262058c4bf03660294150848711fa005c04887130dca096444986f3061207ac37080990b1e0a3415182a501621f4c171881d1046353c2408a6b0bf62d0a12cc82108ce2f5c4c34203814a024403180170e26121c25f8ea304b2026429d8e391582080a12cc4bf04b106ce03184bf0a0606cc12ccc8305e906ce0318ea5014a024424380990a7638b40318487014a06ca101d01d097e0a347f841b39d4a12fc14685df01633fc480e40a580c6160403180170e26121c37284bf014a27ac46689ef0c821b4c4bd80b1025626b4063899505ce1d4c02282c103c2361c0fa83a120ba2f8c61990a3071e0e6440e8823104e03946b58add09021e3c58f87830cee3ba45cf81b305de1b8404c90130b1e31e428e851f000610dc09b8259037e080a0d9c0a500c6121c4f589ef016204ac4d6812f851e07aa058c4bf05ea27dc6278098814b121c25f80b105ea02644aa8d7b014a26cc14689c8814b163c097882b105e2b8c5398eed014a2ffc38f89ba8163121c03180b10df9068639d880c816304ac031407380c6005c24386e5097e16d44f588cd13ea26544bd812b075e011417a89f7202606cc5e186e7037a198c3ff84e91de622d44e18005102d005e2e384bf00c61ca409582f5013214ec00b887712aa19042818e831d2e01cc6fc86790bb9005e25f85c700c604ac17a8099090e02c40d082e51d4a0da4048801686d304ac2748da3153e104c65041a1890e068442d88d88343171c031812b097e0bd404c853b0e7d02c62e380630e5204ac25f82f5013214ec04580b10cee09e413d81511cea224c446886715ba1c2c765857f18c6140c5708ea50d2e0682058c08b011e12fc2e3806302560bd404c8729090e02c41728c6d1d4a0a1c1b486b70cae005c2748f9301f635821b4c5e70972100a058c08b011e171c031812b0e52121c1b4850316ca02c42bf8f790fb213ca058cdf9097e0bd404c853b01610da6045808f0b8e12fc1b482e11dce03ec650436980c6171c0958487097e0bd404c853b13ea27ac1d784c3103a12041b440178a7612fc7c58c2f1126216c41085c10986108c00b83a907620ebc05f80c511a6265a287c15d0be5119e42d88210f9a119c28781c90dd2031c264829105560a4c016830f12951ba60e48a9312f9171e24386e50dd21d142e380990ec21d2c502898713420114063828f0fa607ac4138783021a03748b889f48e971d842e380990a761ba4243874b112620845338bd712f91d862e380990a761ba424389b9135e0ebc3b084c28b8f1d1403186e9090e12fc17a86e10c7607ac2e380910ee2224c42d828f13722f544d747458e8a026424386e90ee6224c29d882108ce216c25f901d1fe20a3414b89af12ea263c54981c70db11dce37487450e97026429d81508e8b1b8463b46e980c616043a58745013214ec24384bf0dd21dcc2c7812f1056170458987c711423d743754773897e121c3a587450dd227244cd8a2103d2298c800474b8c82018c57080630b8e0b043a289ad013214ec57d897b13de163c5eb80f110391d1624384bf00c60bd437081eb0dfa2bea374c6370dd11bf631b8b110dfa171e3968ac2890f123c031446780520094264435d8f1e147a11ec839143d030642e84f880c7016416084670e2e12fc2a280c120aa35ec31d82f50132160c031800901e222340a8406388ce12fc02c80c120aa18ec17a80990b06191c3958d7b05c61c5c372854500c617140c88f51047a368c73a833d0e1e2fcc44f423d88ce12fc02c90550c760bd404c85830c8e)))) (q (q (ReplayFast.packedGroup 6 0x26451682a111ba2a5c43f8885110e2c4c4018b51027e07944c1842305de13a425184bb140226740228acf082a0f5c2df865709621eec0c885e70bb6043c06e84f7170916fe54b8885163e21fc5898a470dda117c0a485b7126d13a604c8a2d049a2a5c43f8b1308460bbc4428a730e5e1ae48438657148e1bb42748a290c6a14ac4ce44e982922d6415088dd0bf608dc3f8893683cb0c1c7eb86ed0972195c843413f813228b41268a97110a2c7c13f899d09d228040f2813f1436260c164c099145a34740738423037a3fac18a90a683cb13a4500899d04fe0264516824d152e221458f86af130636ac0f081e90c5a28aa09fc2870926137c2748a01133a09fc04c8a2d049a2a5c4438b51110a2c7c0ba872f0b6a23744c18d1d008a36ac0f081e503d2259c51582c9021e3fac2048191027e28a42f78199038e14bc3c98a470cc623fa274c99d013228b41268a97110a29cc2748dd30a57321451544e9813228b41268a9710fa108c17789830976267424087d110fe2d6439788dd143613a4358863d12e228aa274c099145a260c50d899d0512093415088dd0cae291c447852f029213a40368b8b089e28a4702893689d312ec404857f17d905d604c8a2d049a0d1c3878175195a286c54b887d0fa20b2c0f08099145a2a5c43f8b1316b229fc33b85b511ba3c245158dd308122804514809102a23d7c3f88c0704e72f54139424d945e13a4517852b0e4e0cac12687011c8a329412281d10b72272c16f822b1942401435d82d90c4a3d12126c24d0a561bdc39385b914aa35843bb89cb033e0b7c1158f510f92124c40445b98dbe108a295c4e903ae32947b844e98dbe277c1038fb28913122428083512272124c7c3448988ce28ac16f8099145a0b5487481e113be2b1c26f85b515ba2a542748f09198e18841a184890ed113a66fa84671455038e4c1809901c636c4513899d09d228042dc81bd0b7e3f5c7a480bb0a5516fe04c8a2d01c6289c6d8899d09d2280402285b9037a2bcc1c086c3110a2c7c68e825710fa2b7416f88dd089e16fc2e38bd90a5e0f2c26d80bb0d99171e13f82a1060e08cc072893711fe11e467089028b7f113c12b81bd013228b4361887f16b2237451485fb046a1af21c0c6c3110e2d4467d83808b73011404c8a2d0d86221c5a8887d15ba2214401887f16260b7c46e82b7169e0aec836830713be02ec22786ed0dde044432b85bf0b72369c1d0870f0e16226449d8611145113a604c8a2d01c636c4361887f16260b7c27482b720da0c1c1e286ed0cae184404844e985be34942748bdd164113a60de8099145a032c51440e585be44e41c18dfd02fa3e4a071c2df1a4a26740728f49056e260c02480bb037a038c83f8b2100da02146b0824509d214ac50083bb0456421c4658a7b221114ae04c8a2d05be1c5436644e9813228b416f85070d8a2804443804510962d440f08cff0219038e0de89830b6a026451688dd089e13a428380e3140201143628885110e2c7c5a88d1d021a33ec088823302ce06643a0879689d315940de898305be026451687150d9a2d2c50040e5933a0c1c1938fd71f3a113c4c184e90176038c26a83c51402113c0718099145a1b14022888716a204440c8804c81c716d425f8099145a13ec2838a1b14021b14022888716a2044408680e50e2a2f640a1855101c60662274c983089e3e742da84bf05be026451688dd057606f426b850714021b14022887f110a221c5898b1f16a2347438a86ed17b208d459d8840858b07144af41cf8a5e11da0dac145126d06b639e879683370264516888f11ba196411c875b0f3e06b40e7415794563b544ce40ef8bee03ba07fc7150d8621f459987df14b503f676f830481a721cc224405f8c723e54285902520920f2430781bd1702195c20286671716066c02f81d5036e06d407e82e91966034c370852b20a216ac090830502ae063a069d0c322860b1202fc19b0c7241247ca850b079236245c08b8b01aa136c02f82b905d6054c34686671ee63b7c06980b90dc603fc1a78ee0833718e45c08b8b0cce0f247b984e90336362406a868d09b61b8c0a98edf1dc20b341ab8bbb0811066e31c8b8117163e5428583c90c1e07540fa8bb305da102465980132272066c34786931d6a2c641c442c593ce26ac4f489dd12f2278446482c48a57341c31c904302fe3e2445b83c90c1e2e04812896d17161a3c349852b09b6188c1c687c28a57057c65487c289d318e486e83c91ee618e43078b8103ea432402485d701aa0214232806c85a70b4c6464325867a0d4c1a8870d0cee0c921eacea10c5618c40ea85bb218211cc307433f910e214c1408db7000500fe5a48281007d099e14e861c81e70cfc079852a827704ec5ef40f389d203cc4e8804113aa19144e2826713920f5434a89cc87ab2a7427442678c8213a427f86d1161a099c39582e684cf13a41ea8b0c81e7270c39580f3008218ec4ea8b050b8d03ce2ee867b139227346e182670116010431d89d5034e005c4e3800903d61b844e585350d4e30ec5f080f3109a1d4c33b85c51b0e07e40da8c65032213342688a87060e04840b046a780822754295c0170a56271a33dc9cd00821c5c4ea426780822eec4ea8017138e14ac079c04113aa005c4e38eeb139a18ec0798be112da35ac2048267090643246d286570e2e) (q (ReplayFast.packedGroup 6 0x3a3a01bc03713e1066e20b8b6681c712ec32186b8806f066c04c8a2d006e26d407186570d220e9c517836b0a5e0f9c4048b8b0e2a28a444782a3182d0f9e2bf819b01c60e9c51786770132121c51643a78d221a4c397866d14aa2ba42b6819f071217bc13d818d093e004a1b5c099145a1c5407186570132291c51640e387ce14bc1b58a2f01c6280425d872f013228b401b89b501de21fc58983a71f3a0a2438a86eb0d76190c04844878e2a315a1d3c3a7141d0f9e04c8a2d0d8a0f9c51580e3140212ec397836b145e26740cd8489090e36e4795819d1115121e4c18037136a1814243448986d628bc04c8a2d01c6280425d872f033619dc28090ff0bd1121e04c8a2d141e221c5a8887d09022214539887f16be00dc4da819b0cee237450d87e3187a238c2a6854f01c206fc24343e786d628bc04c8a2d01c6280425d872f033619dc5dd819d0e2a1ce42f7436b806e26d4397836b0a5e159c5078037136a0e9e04c8a2d187e260a071c3a701c628bc514872f006e26d41f3836b86d61c021f3c099145a14bc2b3889b141d0f363978cef18a9038e04c8a2d0b6a1c5407143a7874e28bc01b89b50dbe040a1d3c72f033619dc04c8a2d006e26d42da88dd074e28ac31a8e2b02c6067438a8c57152e15fc43f888716260a3c5a887eb13be0f342f786bb0a5e0a2452386ef133a3e7432f8311141e23fc3c981991c4e260a1d3c099145a1b140cd8677013228b42da888510fa29cc56e80550c3618641ef871518ae1c34139c17704c21da20cdc19b01dd079625d86430d61066e0cd81e5145626741398a2f006e26d404c8a2d110a21f41478a7306ff2b74164c8ef0e2a07146428f09198e05dc00141e583ca0b241d3872f006e26d431a8e2b0d621acc25c828900da0a3c4ef812106fe36920cdc099145a09cc51781e50e5e0b241d38b8b033e0e2438a86a30d520a1c32b8037136a2a5c523887f10fa14bc5718b1315ba12042f787eb0afe124c1328cc714560f9c02f819b13050f9e33587530c56413c8648774874f28a41398a2f006e26d44ce80ef0baa21fa1b9c0b705b90b2601b89b5059212e47e28102859300dc4da82c90cae0dcc5148b8b0632040a1b9c99d013228b401b816913690b261838273145e1cbc04c8a2d006e26d42da88dd0d621adc1bd8287133a1c5454b8bd9051e21fc43e852f13be2c4c24085ef1f8a15fc249844f14360b2451481c91cee1f2c6768f6309822102164c6430c6a2aaa139c72f03ca0c941b98a290cce1b7c7c189df0c6a09cc57484b90d6e0dd41438493052a24644e542738cce1cbc164827286e70794192872f06e60e9c16485db0d520e221d3c3730e5e02645168037136a06cc380865702d226721b9c037136a0dae18d8102864b1cbc1928ae90ad612e433685ef06f61ada192c72f049a0b2452a86a919b10b2625c872f1f0631543578a68849b1cbc0d98701101229520f2c037136a0794259826d0205079604c8a2d049a28bc38a81e5006e26d48438657152e21fc58983a706963332126c1e5067a1c9c16490870366199c3368a5514522ba4404857f049a2672164c4b32272272c01b8fa284db0d3462541e583ca09b401b89b50966004c1a7810283cb00dc4da81e50696040a139c1b3154d093604c8a2d006e26d40e48b37145e06cc380865715a907960f2826d031a124c2d9857f067a02645169091166e1b7c51741e585120dc41b58373013228b401b89b511ba17c42f78f430a5e3e745178a0f0e2a1b0c43f8b13051e1bac3c089df0cae1fdc1a586b11452272c31a815682070a3c4ef4037813228b41268715006d03be04c86c51459038e04c8a2d0d8221fc5ac8a2918062c4c46e809102a2301c1398f5e806f0264516824d006e272c54b888716a221f42408add110a29cc4018b1f10fe2c4c571822b0b6a26740718a0f130601240778a2b03ca28a41648a1b15762ccc18983e71402190c19281030b5a0e84805842c820702ec0818f491d9a3f5c1eb83c721250c96192875f0f22066408880bb0f5e3d221f3c04507c2231c192c6851be21c32164c24d006e272c07182df03ca28a403080ef1456283c4c1899d013228b454b888716a221f456e85b511ba12245de8a0119ae3d141c78045037a037457990670d9a043c0f180bf1b3e06b40cc41e581de28ac12680371396038c4c1899d013228b454b887d09022214539880310fe2c4c5718b590b6a3814477819b09120794500419b941e026451688dd14362aec0bac31301fd03be12680371396038c5078983133a02645168a9710fa1204442880310fe2c4c5718b59054216d430a817514520794500848914360c4c3ef8f5f013228b446e819b038203bc53783e683cb038c5078983133a026451688dd075e300c68a8c95102a23fc5ea82391ec505d601b89cb049a260c4ce8099145a2a5c43e8add05be18d479e81bd02ea28043fe884a82eb0b7c1928bdd221104fe1a99108806f02645168ac90e5e0264516824d027e19dc52889df133a1c2c2bf8a9710fe22145898a73006e0b24523819d079a301201bc99d13060264516824d152e22145398803163e21fc571813f0cee1c341a2870b0afe29440ba872f054216d40f28a0109760b240ce85ef0be214bc28386ef141e1f7c01b42c9977614aa0f2c0451c321da41648235126504fe160872f049a) (ReplayFast.packedGroup 6 0x9c402f86370dea4114868802f0ea607d46c383c306b2195c3358b8b01a204944f98b25017214d406e82d301fa0c1c37888930b823c044f7402f844a18dc4b680d304ee202c594802f06b207d43358d4b01ea03f2138c6f5006e08c404890d10dca4114166888d05820bbc13888bf13e603c629a80f0859b333c4f94271844a18ec27f827704e22eec343802f0c52360213bc63b044a2c341ab8355059a2d5c41d42718c76326c112804909fe2c14586869b101618b40fa80f504ee0f3c035827084ef089479c88df08ae09c668080fc84b7161c03942318e520894032850916ca00b64d68eeb005908960208527044a08c400b86e113da177c1718fc11a3e078489d906e8463005c67a85df13d908960208527002e1b8401b82ef141a08944f6905520fa18ec4fe8c4f14290896293801719ca00dc8898cf5002e0b0407889ed111a35ec0a841f383c231ea0d4c0170e39068e0f589e6830b10ec21b8a6082af0b645578f44820713f426b409985360ea40cb4079a1360eca03ac2930e7500de4f88157145e01d44da8099006e36c4516810314560614361887f051e277c43e8add16b201e43408265051a29fc69589cb067a26747248a290c6a202c5d680f7196a03d405c84f3011213446c44079806e289c04c8157145e36c4516810314561b0c43f8b1300ea26d467488dd017a1fac02e881b0eb61f143ab87a311fe221c429887d09022b744428b1f16b20a0c0d1816300f2162c6718d9f0e1e272c2e48173095226747248d831452102c31a84e71016286a0d1c18d0b12240a0c2c03702ae06140b1857f013228bc6d88075136a289c46e83b7031b21fc43e8b1315ba1d543854185830a28a404c803702ae28bc6d88075136a0edc43f8b591c9226720c2c0370b5e127c0c2810314560ff46ae4185806e16aa081c103145e055e36f89df00ea350a081c075136a055c081418184c2000a0abc099006e36c41db8099145a2214539887d15ba0bbc164899c814f099419f409b814e1cda03ac099145a00dc1508a2711ba026c51485ad0d7e21fc5ac8b1300ea28bc0a88c071ebe03bc04f854b060e06f449b906b1f6501d604c8a2d013628a401b80750b5a1afc443885310fa2b7450d8a270656055c10381bd182e1c9432b87011a5614bc5ba85c5067a0644597415793960264516803700ea16b435f887d15ba286c51386df1636277a04dc5ad00ea00dc5138d271436026451683b710fa2b7424084890e1628ac33b86350c560f5c04d40ef8cc208dc447409f8a92197c52340938cc20c2c4474075813200dc0c28a2f1b620edc43e8add00ea280427b82c101260a845138ce301de055c371809f0c6a2bbc18a826d0afe18c442a84f912920c120abc4f7030a28bc04c80371b62055c1db40ef806e289c04c8db1076e21f456e8ce310fe2c4c05e8b5911ba28a40a88c071ebe152c11b88fb126e24ac528409f813200dc6d883b710fa2b7443f8b59169228b451388dd198e321c243870b1456028448d8677111e08dc6ae8f5f145101d62d68099145a00dc03a86c510fe2d645898185145e105c0a883a10a5e37ec8894075806e289c04c8a2d0e3213dc03a85b9145d01d604c8a2d09ee1b1c4428a73133a024c372852b013228b416086c710fe2c4c32180371aba017c1ea86770d0e18c414a88d117ba444c2bb809f10aa01d41368304812706345178099145a00dc513818101de21fc58980bd110a29cc5ac85ad01260f5c27b88dd17de28ac1fa8689081228045148c0b02a233cc7af854b046e267447d81c109d106360c0818d069a277c14a84f6831b06042d6809309ee0a1c3928037031a0cac045827d223a0e2438086df0346090c75a8225036e3aca0c6c099145a19dc43c8300830300dc5138099145a1c641eb84f7013228b40c083f50319060604c8a2d09ee0f5c0c0818d94560e6c4ce418194020ff44ae8181133a06a401b8a27013228b41eb84f711ba1b1c43f88851006260c02288ab082a0e8422c8185145e0e040c68a291816032c0e384e911f506360ea8ed8830b16e427b41819402267404c8a2d07ae0fec3638885163e200c0c08f811306011420a8185017203d43714185930602645168a2f006e289c363888716a22d2415088dd017602145cf91130b7a08ba0c0cf81065606044c188ab0e4a06147598c39010a28a41d78a0e830b06f41588d1d017209fc0c2817b071106061958f81006e02645cb82b7010a06f404489831a3a06340c08e1481270f5c27b85bf07fa0fec31483f50c4e07cc04985ad133a28040f08099145a058c01b8a270d8e21fc4428871163e200c4c18dab008a08c413f841504b609542518f4b0ca107ce50081e104e207cc13b85ad133a171c21142318f5a36ac0228231082a129449945c7813228b418a8305016a0af40de87ad130516fe51581e107ae16b404c8c9f145916b601b8a2701321c6451644f7939643a427b86e287070b7c57b838301ee37f227bc099145a00dc51389cb0e3213dc4ce81e10e4a081c0de832b05be00dc1db8885163e081413f8be889ef272c16f8099145a00dc51387191bd644e419e82d9076e21f456e870d0cee3c2451583fd10b913a65ac88dd0bf20e9414c890689131c647ec4487806e289c04c8a2d12561c643854417945202442fc43e782e605dc271436b88ba118456742a39122))) (q (q (ReplayFast.packedGroup 6 0x294c0794065802a1cac03280730da1019600a806300820bd4293802f03d601cc207806501e6155c529407380c60bd40208527005e07ac2848009051e41d2032c06305ea0104007840509ae13540ee8ecf1d16316a031c04100c616d401781eb1752149a031c06300e601940d4802f1a8e07aa032c503002a1cb40078405160a01945ef913f0aca2dcc4224063806e003c03189b30b1e0cda039c9b700c700bc097400f80c6003c0d489fc801f02940078014802f01042938063002e00bc0f58015051e314c4d840638082149c00a80a5058215f400a8d7b014900b648f8856802b00bc0f58015005a311c004401580e603c4020852700c600b4623817b014a00bc0c98df9113e2284433818313ee19e409b82010c360bc40f08591153e39d486780d3090a06c474f801521f63ed484784470a59060e32082f120ad03c605286c901e104de0d2803700e627dc45085c113de29944f54073805a311c02081a70a4d018e020852700c601cc320802f03d62c143898b0d005a05ec00440738082149c00b89ed13ee010409b80730306149a0d2c02d13e5060e048858713e905ee17080a4826f311c016c71d002e27b40168bcb014b00bc0f580a3852a03ca016c02d0e39016631f802f8676028c05289f700b227bc0bd802f01e626540f486e1006e163c75c40a382f604dc02c80a5005e03cc05189b31376263c0f48c7b0b1e08f20bdc137014a00bc02c80f30e2605ec05189bb1d322a8c4c740a38e3a005c052802f00b203cc5a98a150146297a0bdc1370e260294017805901e627bc4fb8e9913d62654524897a826f04dc623813700b201042938193014a00bc079817b1536191c38b8a1d1466373c4c286cf140505ee09b804120ea149a09bc0410a4e005c052802f00b203cc09b817b137626c44c78c97154505ee39580410a4e01640528d03062a0b944aa8a9b037a02441a486470b2217ec42b8b31067a0e1c182817b1bf904de02c80410a4e064c052802f01e627bc4fb89ad026e15c44f58cc712f622842e08da8826f27cc05289f7119a01644f780410a4e064c1778037198a060c4f58a6507d220ac58987c71fda147c32f81371955060e0208527002e27b44f980a513ee191c285867906023e54048413b836e08fa07cc7b5042d034e06a88b080b3016406989f5027603e402c80410a4e024412d80d3014a27da069c13b0e56034a09dc0f900b201042938091002e029401780f30dc240245078a151332284c634874913da28444328ea521de26c207cc0410a4e005c02c813b030603e4509418382761c4c02c80d301f227d209dc7130082149c00b80a5217e034c80440f98082149c00b80a5005e03cc07c8a15133227b467a8c851d4a21942ea89b081f30104293871300b20244052802f01e60bbc64880d313ee26544f58c8503d22194436897b16b221c43a680450bf634f4328820b0382095414185931515034e6488059014a00bc09d405981a61b84052802f0b020104293805919ea347c45640f18082018c29340d389fe034c1e184d9121a22c462d40d381e203e40e99101043a034c052802f03fa0c141278d6881f303e427f806d079600ec72c40f981e20294017864509fe243472e8b8901f103c606984ff014a00bc0c191331f021e9c26c84d701e2019c2b1815f0ad22dc40478221060a0d7c3208b0506de2c32078c183226603c4036845b030644cc370802f0c8213fc586872105ce2c3c1b1418389fe029454684f50936191420040d389fe029406980b5016e1e9c2a340d381a61b840c1902b030e2a32052c02f034a0b8c1128657014a08c402f8637164618341e583c3115e0b3427f8323060a0c7c84285771cae135a18fc0a505c6089432b8231034a18dc30688af005e017c59183c3059a0c8c18286df160a1b84092831e86473b041ad9042863f13fc0c180b5151a0d8c2e884d6859b32743a98b6103f108c61188224814b0894052823181221c72052c2250cae0b8c0d2805f0c6e2c8c30683cb0786188c12581d91f8a0c8c64e80a518b9089637082e3044a00dc02085270462069431b831f05c600bc079872b160a34ac4ff833b12ea26cc4db9065199d08c618f82e3005e03cc020852713fe08c411ec6e1006d08c617180410a4e0d34375889310b60c7c11880410a4e26dc4cf8e49146108c617180410a4e0d3437588930b82216c28c863b034a00bc07983590e562c1411e82cd1c9208c21acc02f01e60b8c1da434d863e010429382e30a6a26dc19dc02f051a03ca171c2e3063f3bac0d242e398a60b8a180c5831fda35ba171c6df18fa149a166c97318be266a13bcbed143909c60688ca2846326cc62f8974844b00bc1da80f2834b06a4479802f01e60a344d8414f93da14c44f9403b88ea00ea078c4ff14ed00be370802e814b057c19d402f8e3a00bc1718a990149034e0a7815318b902960178225058215f2017c0a50dca08c4822802f006e089417780d301e2160c01b86e5208a02447f6889f0e16413401b85350dca411440f8d8b111903c60488a3104b628ca069c037117e0244372904505820b344468add0e1603c46e740a58462089432289f3044a190401780d309fe2e3405289ac81a70894320802f01a60b845db8f4517620ae418f88b081a700bc01b85830dca08c482280a5137606945588a58805f08c43728037044a) (ReplayFast.packedGroup 6 0x42ec8958ea08823023c34388890c590f467e28da50c6a0d2c5b0850302760c1407a81251776417c0368d5d0922120a07cc25f01f107ce1e1860a8163313c0ee406580e602c4052823d0162089405286df00ca04dc0f982e10402096c29a865f0cc20a340c18299052e0a5412a865705d6160c1178867069a35cc09a81851246147440786ee869b18d42c341f380ca02c4112828d052e02940bd813704b6095432b81930dbe08043308545047a0bac2c1822f10421b6426181fd0742344a098c583045d033e25b8ce6816316741008661058205ec12d8255019e14bc0988183051e0a4414981a3047a0bac2c1834d030a14743e3884f113e3d946db80b10e1d04c6067859d00ca04dc12d865705be0b8409884111a4a35cc38186350aae0bac0b885630b0607cc7e041318a5e08040bd825b04aa15640c983d1047a1c0c17581a317ba19a45f9829d053607f431a884f10ca05c40078f650c3223bc4a740cf8b3a08040bd8065026e096c12a81310306033c1838315064e3f5c19481a317ba0a7414d81fd05d60e0c0c985450dde224c41084c5098603141d18d2287070f2c5a68d1882630804330817b04b6095414782910526068c11e81310a6a160c1a681850a3a1f1c3c6884f113e225c3858f650ea90d361008469062222341a6878f22d5033e2ce820100ca04dc16f8f49056e07541c18d2f019e12bc89985a1162e158a2d0cb2117ba0f047a08dd7064603dc2768b3c895f0b7c5bb8562819f195c16f8255047a068c14e829b019e2c842cf9133010a105c0ab84af0d0e18d4358459f97ba0f047a084431bae0c8c4b6839f09da3d121c1c065026e0b7c15b81d51e92167410082550cae0e0c2b181a3053a0a6c2cf80cf826a033c050838f120d167e38982df056e07547a482a104b60954590859f03263d042a28a712266208416b8157045e0d4c31a8f0706bd167e0ea80851ae6110c3558e6a87073d2416f834b16ee2c5c8998b2107823d045ee860b06461ab41c1459d80ca04dc32b86df03460a3c0c1832b181a11fe10381d703aa3f8416f847f196e1c0c7a084712266182c31a81568b270d7440e40658bea0cdc03285918dbe068a2c3cc8502e10d561aa81f705c60b522bec5810d123dd2032c6570bea0cdc2be80648b0314ac28480128afb17d403982ef014a0a3c0c184bf0abb1c941958f49040e1c041cd815d0aba01ac06c40658bea0cdc32b819300e61c9436f81a30af61c046538289014a0a3c0c182df00c915ee36f81a3065615e6147818282331f1c08c843b0a3915de1f183a9186904663e3851f05360462252c4a51319148e33b80ac85f721c43e3865305f6148a2bacb8b18e103c63e3829705320614078426784ce21f2074c0e90e6d15ce0fa90dc85a70a5448040338b0a00ca04fc71b013d0b3e16782d28a3314642d945718a3215e22b1c5190dc5158628c85ae8abf14642bd455d8a3215d2099c5190265156e28c902a8037146400d45598a3215ca224c5190891113628c844c806f449c01b4127824e00da222c445006d155e2af80368a8f158c01b4123824600da296c561006d110e22180368a5716a401b45298b4200da293c59f006d145e2ce80368a2b157401b45138ab600da288c559006d142e2ab80368a13169c01b4441888200da037c71500dd055634f81548a07007464e44ff8f6224ea27bcfaf156d13a61858800896b1fd46c64001800214a2254c069183d129680d82008913405c10044878e2a1f7a1ccc3992215121683c820088eb3ebc81b40c98a0e37b2012c025019106fe0008968804f009c0df445b8052252a22cc027128d115e014894288471afc10043f38c7a0fca20bc2df1f25105634390f0882718e487b440f8a0e2c0a205c56f1cd10fa6854813687ab2bac12a43bf95ae09521dbc3991dc50ed63eb807282ff05fc6e343b38a5a00da1cdc6dd006d0e0627c8491173610021b7c6b50d620a1c105436385aa0b7c004400f801e378a098c00f02610d7e007903c86b7003c8984089801e0222006c00f00190d660078c74869b003c47a433b801e3afa19bc00f20ed0c8e0078758863f003c8b44301801e439217ac00f21850bb60078fc285d7003c81342e9801e3e5a173c00f17390b9600782ea85c7003c17642e1801e269212dc00f1469095600788ec847f003c2884231801e0ba2112c00f13a5082e00787308403003c52141fd801e28220f5c00f0a2907760078a228353003c28941a7801e145a0d2c00f1a11064e0078a168307003c4de417b801e262a0b8c00f147d04de0078a3a825f003c32440f386a22bdc00440f18a3a148c0b88f7a815f02bc27140d3810a2d9c5c784d8814b003c80640a38d8221fc438865080e7003c4fc4063896a10b202cc4c3098a03144a540418a5e130a017c00f17da288a00bc32b002b11fc58e400f80b201042938015002e25542be81a9001e018c00a801705ca0a8401781eb11aa28444bf804112aa0efc2938a1313320bd450a8cdd006e33d468f8ba1045e216c4338c031c0a23bc039888d112e2b74429870f0a6e242a039c02f03d636ec49d88ff0e1e240c45288531ec9018e01781eb0146005c00a82e5077e018c00b80151f7a0b940ab86411941018e00b80151d4a0b945578412802f005c031406599521c02031c015005e07ac031804105ea149c0328a9d1af6)) (q (ReplayFast.packedGroup 6 0x1aec2dcc22b0b9e16ce0c1801909630a3c0d144958966127c358438182e21cbc29485a51e2a07740f28373989e07f2168c72f1c5636740ce818b15ee32d43d5860c83f718d40fd427b834609ec168913884f7068c13d801305a312cc4048b210af109ee397819d070e06e616f85788033006411e40fb89721cbc16b82dd06ea0ddc11081b90bdd006632b80df040203c42d7833700ca00647e284b901be02d40c182010e5e05ec17080fb043a088424985ef0bd2064428084fb03fa064c02280c722b5088614382790d6d08767e284b906961cbc7e082dd06ee393427585ee81f73f1425c872f03ba163c07d8287217a2df40fdc1710c86167207dc0b5030605ec7e284b90e5e08742f78191033a0ddc1bd81fb01f62dda10ecfc506961cbc0dc837516ee24640c5821b8c6a38aa0dcc4b916fa1adc8a68f6c80370a1c13a86b680330194078865701be0cdc05a818306961cbc0bd80190712067c0ce82e10036156c182821d043e06e4036804517ba07f200dc34b0e5e0e141708389033a067c0c881fb0442421c25c806d04360c1413e801b03c20b442ed86b3094618d4321817103fa3a141c081dc8443023c644827505ba0c1405bc01b016d07ee17080df04020d2c39784b100261a1c24a849f19f205c40fd85e90c860b740fe80dd189e01140ee810f09f61dec0c98ae308a9006603280f10cae037c19b80b5040216bc1a58289050e0dcc00c81d9044218346d283050d5e07ec40482dd092606c200cc373033e0a1c05a834b0b66004c090830502c204ec00c860d0c22134413d45b38e5e12cc404857f1f76124c24f817103ba07942cecc8103f90dce05a818302f60b84143828906961cbc03684b917ba07f4022837303720c142ad8187206906e60bd813b0372346430882dd03260e8406e80c718650dce0ec82211b4a184418281fb07820dca05ac34b0e5e0b7c18a8b17169e0e1c1c282b903ae07540ce828704420c1411e801b016903c605280f10479161e25985270bdd100e1188386869b094c10b40f1814a03c42ce42058f76004a078c20503260294177822500ca095432b80910cc214ec1708073080602843c2834d0b0e067471580f08b0f089410280a505de064c04886610a760b84201825501421e141a6807300ca195c2dc85b315c60a5c0bd819304aa161c36c81fc8b6701942da840300e6197c12a866111fe1e4c1128205014a0bbc0c980910a760b840508785069a195c2d785b91c56058c0cc834f0ef620ac44f85b303fa16f40ee8bab22da05ec0228e27021e060c06e8bf901eb03d40c745bd8b1e1c447748345868a1d7a2d9c07300ca089410280a505de064c04886610a760b84201825501421e141a686570b72161e39784bb0d760a2471585b3069e3f140368387024208c42c38f5501f916e611282ef0a760b8412a80f182e207a40788e9a869b09541a680f110c9100e039806505c208140c9853b0cc2024437280a5044a095432b8135080616e403685bd0baa190c1a685d103f9175625c81710e5e0b8412a86bb0d620a1c78a8013093e12744b0909303fa32142e8c29710ca2b8c36c817a8b7b12e439782e1032606440ce817b009203142de8643078e079435d8063050e127400945b9826a1cbc0c9806b0512157c2dc819102f603142de85c7897630c22dec17b032645d40fe45b98e5e3b4465d917d0962004c34b914d0bdd100e09a806500e61cbc04880a50cae18d4715819d0b72100c03645b980e6019404886570b6718d4715819d01161cbc6d28c6f17ba22241e0896122da35b22d7c0650e5e024412a86570cee003c31a8e2b0d661ac40b18289097224ac0368135014116a65eb81828247048c1d9439d873a356a266c677001e18d47c1420580e616bc03284cd040a01a40358d74840b133432b85af040a089426c8b0b0b8d133632b85af040a31bc2d481fd044a019427d81dd02f605c452482e0840b16bc2d4822500ca195c1e5804f0402198432f85b3040a3f142dc4205844a13441e581fd0ba205ec27d81dd099a13441e5822504aa181c2de828905c201b40228135033e058447f8793026a181c11280e70b6a08147158163024606645dc45bd8e5e33e435d85e7071209b42dcc295034516ce2d780650b52195c2d983cb0b7205c43978225001e08141708c8514e6228c306827b0b7e01b412885bd09a6174686085c7851a060a2dec72f0b7a067414a81a3043612c40098697229a17a22dfc19f0ad216f61c485ed067a2f6a13dc72f05121abc7ce8d19033e17ca102c607037a05c4397822505c207a4642886d0e9a0814359917d04f60e241c2819f1ae608c2102c27f040916e61e1872f0c6a3694715819d0b7215a47ce8d73051208c41c645b99c560674045872f0bda17cc02d916d0d3a3f9c444862e8b6716bc1e58fc5014916be19b85ad8dbe02922d5c4a91cf916a603286570a0e16a419b856709aa0f1462a80728b530da403245a78c6a332c30545a18a5600dc1d9459f9d423ee407b84168b3b1b7c100436f8afe14ac2c085c31776128c1b7457d975615f45d6458785621832281cb210796155c84e84db0b3e2ef2257c295044912462578491101506de6d28635210a06dc828806d02420c12257cea10822124604580f502760c12208cbbb06de3fe21e8c05f12da18d40f983d10c6a182c6d2805f0822) (ReplayFast.packedGroup 6 0x1cbc32b84b3099a391c0b8849d1e4e02c200cc0af032604bc03280f10cae006408d815f06a244e41b383710966303c843833709321b2c13d415f80ca046c0ce819f0e5e02bc0c9812f1e5607f40af832d064a0e6c5dd846d02e213ec058415f80ca046c0ce872f015e064c0978f2b0cae0cdc10d815f09f613c42f48dd7096610020afc15f00ca046c0ce872f0032068c078827900260a1c0dc838484f3057c32b8065066e046c0ce821b015e064c00c81a301e2023c147818305be41ac7a48da303aa306416d415f80ca0cdc08d819f015e064c00c81a3051e060c7eb83270705046e0578193025e0194397801901e2195c2f785ed079a12cc27d833705a21cbc2f784b3227212e41c4828704f502be09780650e5e03c4057811b0bde08ac2d9411b82be195c032872f015e1c0419b80f1033e067400c81a30436046c1a8913906e20db48be84b3210e12641478183056e39ac590411b897e173a057c15f025e019439780f1015e32942b5856d0512046c2f2824d04f20e1416f833983060c6e147859084f306745dd84bf06960d441b681a3051e060c7f08207164230a46d18ca105b1046e03280af194a0a24078815f0e5e0e24399834b09d502d639786bb19f217941c040af8a5e057c25f812f00ca1cbc0788657066e02bc26686351c5644e40ce8389070e0a2416f82dd02f6060c06380b503ba163c5eb828f091a20740d183d70f1e304428f811301f902d60ce86350e5e119c07b8bad196a2ebc3d58612815f0cdc0af812f00ca03c432b80af03fa046c297872f02f609e414482dd0636060c05a856286370b840fe804502e20804063828f03460d2c55a819107160e1a13cc2e103fa05ec02284bf02e21cbc05980c7051e068c1a5838903221784088876f0efd02ce0c182df0e660adc0ea8f490bc202ca08dc1710a5e077413c811b063619dc34c805510ca2b8c19c834b0346313c14785110a2a2c840c143398e5e0e140bd82df0b510c6e3978e47189e0b76288851500d909e639784b90966179489c8389051209e4036411b82e207741f0852f0e5e1aec35882870cee0154432886b15c61d9c26184e5074203743098da30236167413ccc4f0a29046e89c82dc815f05c419b80650e5e195c25d864303ca1aec143827903ba1a2c0bd86770cae12ec100865f0cc214bc12a8479093a424c2ce83a1026a145426180a111fe163c40e878515ba12043c78711089602bc28f890f023509e6321872f09761aec143804903ca1404290415f825e019439780f10cae16e413c8fef066e0c6c0af84bb0c86140435d837b0be1057e0af8317064e13aa0afc4bf02be05ec0b882e103fa003c7f782010a5e01b428883750716335c0c18339018e3f0477681e1103a2a5430d438b808a095416f8183018e3bb455a881d104e0a4c1488a950f0623bc5f7810d02ce253a1bac17b04020c1c0de837507160b7c0c180c7168e3bb21c5c38b0696158a1c5c2e103fa05ec02284bf0e5e172c1c580c703222ad21bac28706ea0d946d18deb1f820ce218dc0651fde0cdc32b831a84f303c42dc84bf025e019439786570af6174413c846710160d4c0ce80f70bde2bdc65a8bad09721eac73042798ba2019439780f10cae09e41a8836522f909e62e880f10b720194397865704f21ac435984b3050e0dd4258c8c3002509e632b806501e212fc2dc85cb1e2a16f413c821d096116f609780f100ca195c00980190b7917462bd84bf025e019407886570c6a00640d185bd2272173e14785cb8e5e060c16f822b19ae37ac1108da28b7b068c39784b3101217bc0bf837706f60b5c8438dad09320ecc14781830656158a2bdc57b066d16e625f812f00ca1cbc32b82d1096616e424f83010bde0cdc0bf837b15d22dfc1928b5b093211da2dcc65700ca0b440ee815f099a05c4007859d0b723fbc19b459d89661cbc67c86b105121274036851108e2163c849859c8b73190c0fe8f370a223f147eb84eb8af2068a266c06509661cbc32b868703661ac431a83368637057c31a8da50cd23c92168c2d100ca064c18d832b1fae0ca419383370aca0e0a18dc183032612c40328fc50aca0062168c4bf03ba04bc07880650cae0b440c1832b04563f5c19b82010b5e0c6c24fc72f0bde0c041bd8c3086371cbc28884710b1e31bc0fd8b7d0d620a1c34542d183ba0c1c0328657051e068c7e2831b066e08042d7817b0032031c297851108e22f5c2c7882703f61f3c88f8612825f0194078865705a204bc19b4381a2720e22097c72f0702124c1a88287099a315438084b90d7642f4110812f05aa14041bb8f1887031b7c0d1839b0e5e0e0489c8519033a2cbc2bc43818dbe068c259849f03663c842bc42d180ca03c432b82d1092a0e0407dc72f09260d4414384cd18aa1c0425c80fb044213ac16a83771c9913362e986fb0711125639784bb0c862f7435d85cb18a90e06397839b03ba13342bf81fb1f061254305860d2272146485d819d1e2a304457842d180ca0b44321863502e20e04078872f0cae16f42dc82208b7b03c410082d10c8618d40b882e1070216f403281fd06a205ec0228deb030616cc29785cf0326031c262900f104d173e28b82850ac516f62d781fd0afe32040ee438183fa019424981dd0702004c62785268703313c29442d181e2195c032872f092a0b441c08013050e))))) (q (q (q (ReplayFast.packedGroup 6 0x265432189eb0d8a0eee33c888510fa29cc56e829b053a23bc5f7894f06862202199c66706650ed636f84c91f61045608a839b0dbe275c7d882a113ee00544f689f5119a0e544f786c50cf2233443f888510fa0bdc5ac8ae310e229cc56e829b0afe2fc414e8bef07ae25ec27886db0a0219744f5805915260f6c29e88d708b10e5633c858f0d8a0bde43f887d10e22b7414d871106820d0c17b425d8cf21b1443f888516b22b8c438829114e630ac1b0839505261cd40c287b304ba19521cac3611a6a30ac47d43618a7a3ea219ac5270d1504561da811508ce0e6c2da80150d8a21fc442888716b22b8c4018b51117227b44fa89eb132a25ec69a83af17aa131c64a865d05f303144b1411587361b7c00a88cd13da27d44eb89ef132a163c08a815f86860d04362887f05360a7417c87c710e2149428f8bfb05ee192c21d853d11ae1c1460b411593ea265400a89ed13ae163c362887f10fa221c14e8b5915ba12045f8871109c219dc1eb8d1113d60ebc0af8a93022a235a17ec67703ca0bf2199c6731e1d0cc62c78d94830305dc0c043218a2e13c218dcb5915c635f4549409b8902380c27190b70536026a157c529002503ae2cc80eb1c8507ee68a855282bf0e8c21d83d90ec9005600a8fcc80eb0a4403a4103a0662eea003c007072a04f2047c4b3116500560398103063e0c841da80151cfa12e4227831b0df20e6c36f89eb0666159c2da8713119a25ec4eb89ef0b1e313c36289f7110a21f40af808f053a0a6c401848103f6380c157873b09b6265440b83a119290c86081831f0a0e159c38984bb18410c6e081831f0e2613ec2d5892082070cc40818e7d0ade0c6c227832100e60e6c361887d110e2b745a88853117227d44bd89f313ae2be42c182530a6e19fc19a433182060cc43be81031cfa0c840398723073612a427d86c310fa2b74240836113d625ec4eb89ef06822ccc1dd42f7853a0bdc32a843b08722b121ddcf0119be0a6c1ec81be86c33be44f7435b87ba1634270418792f2317c4ee413396f61802081c3610266389489181030a5a329c20d84fd09b20eec15e835b03a2036c55684f301720fc40c385608837040c29683610266389403986c310fa2b74240842f13de19dc66f847907ae3442081c13306c2040c1b081331c4a01cc1cd84d709b6106c2248d110cee2b24217cecb0e16160c50e413386c210bc099807307362afc224c6c110fa2b7423c442f924204ce1b080730a1e04cc29684d3099e0124361887d15ba12046ee89ef0c7a10bc66f41338a1e1b7c1da836100e60e6c361887d15ba377456e80d50c7a0f4c02484490ab6021409981f517ea31243164449889a1194224450f8ace0d842838c25119d11e623c89f286b70af40e8835a88f3160c6fc4361873601cc36f801506661b1c43e888715ba2d4442988b913ea27ac4bd89f313ae2cb42c18af90cfe14cc29b8335921619744ca81c7182d0c6e73e83210ce20f2c19a84da802b1c8c60780150cde0c0e52a866d01aa1e6c18182bc85f7110c04242cb801e01540b8427583ea1f22129c58318ad080e0468bcc825f064c5e181fc81bf02bc29785670326037c0b8812f026e080c31e850f03f9080e0978203194a19bc39186bb051201ca101c5670a5e12ec290412f8b5a037c0b88ca50cde30e431a8245049602d403940df8c2a02ce039872302e219e4057812f03fa037c29785130ace32947f7819305122f0c09b86df03463cdc0ee80a5051e02ca06fc723065a037c52a866d065e067c18d81830dbe0294399822b05be0a1c4048d2509261262097c25301be29540cf83a704061404333866d065a1b7c0d180a5051e060c16f812f20d9037e79080df09d5094e0b8804905c212ec3918679015e095429785130ace32947f781b304520a243378f15092a04dc16585e106c21a2c129827504a206f42fd885715ba2a544378bef1c1e193c3288435072a0bea1b0c1370cf202bc12a8479093a10ac1d08ba50bf20e3c42b8add152a21bc4778e0f0ca20bee2ca85908597064c25d80af04aa0e2419e8361002643ac28081dd0596163c0d18711053a0a6c44f8779030a0bea2adc3bb212d0b2e0ee817b067a0d2c136822501ce0b8478088330fb60b2c0f081e9196605c2290c0af03fa04dc0c9850f86762efc5ea44e5862a0c142ad823c84d309a40348448899b244427844b18a762cfc3e9449980da0ae40d4850e8717194c328867f0879089e1138b8a87071ec442c8c02870331a411e4375847a068a0d0c1a11d850dc618b83191ae900fe43e8add0b0614d401f43678a1621220ddc0851ac606ec10c8d74866f1cec40b42db9aaa3c0208ac53d022a164c26142d1a15a12c215dc63310ba304c3a38c60855b0f5c1ef84f10a0207f2145cbbb1eea004c2598f1b0d6909ee31a8bbb1aba3dd437f90bb07f23f9213cc01317761d1a0fdc2bb180217bc7be851882bf0cc4156812f8eee1f240ed408f811e12cc34386b7048e0a2a08dc29b032d03c603580670abd02be00c807280cb18d4405401981e2019432b812f015e064c00c8567066e080408d81b90b5e057a0dcc3690ad2159459084fb09e63c9c0f68e4b043637da0afc065015e064c00c8f9d051203c42b383370ad2142c32b81dd0b1e07ec05a824b150d046e03280af032600647ce8567066e0da40fe850b025e) (q (ReplayFast.packedGroup 6 0x7c4c982951321077e00a81b3049a0e9c790401f802e00b400a86df03be276c46489790d8a21fc5ac8ae3063e34f416f89c1052e0a6402c83b5003d077e00b802d03be14bc65281b304520a6c362888716a222e443f8ae3052a0a74264424d802a0cac23f822b06a2124c1264119823200b41cd80150dbe22f44cc899313360a544c8847f05be0e5489c89a307a6144c4cb4119802e00b436f839b0d8a21f424082670a5e06cc08c82f7938225e44ee82e781ce3c0208cc6c5110e2d4445c829521be271c2c78118836715b400a847f1fc20b7c115913918523d0462081b30d0e3d12133c017005a0054362887d090221fc39386df1e4229540cf83590afe077c4ed90d505be0c7a0efc017005a00547908a55026a195c362887f16b20a6c00a8295053a17ec2fc81bd038e116c10389c6805b0ce40ef8267005a1b7c72781c9002a005c39385670d8a21fc5ac8b5f0bfa17ec1d0865709b61c0405d83071859099e01686df18ee005c4ba86df13560e6c173826713650b9e4c7801512ea159c39384fb09aa0e84173865714aa17e40cf885f1b7217cc55c9023135d0b9e2b3801509f61354747832d0e4e1c0462a832f08160134236889106ee05fc2d184ef1721099e460858f072a1b144dd887d05ee0a6c24086770d0219fc27084e307ae06fc68883d9135d00b619c802d0735077e4dc828f1fe904061368013033a0e1a016c02d0dbe4222016c02d0dbe393a016c1010dbe34fc00b85b5005a005c00a86c510fe2d645718d3d1706099c4d889ab17e20a6c14e83b500b214bc29e832d0eae23ec22d818503be1cec1c7839707ae0be44d482e713650be643e84810b1e112c49582f685cf12ec00a87270a022a8427a849301b6345c6bc415f8b1e057c7db42678666061e14789da805b1b1443f888516b22b8c4018d3d170600b44d889af17e20ebc0228ef305f2131a080c97f12ea0ccc4c3402d8d8a21fc5ac8d3d110a2c7c19981c90bfa27f44258d1d074a095c14180750f81005e1338101002a00b43928016805b0e6c173802d0dbe399c19f85830e32061c6ca8992830f160c38c8d950a66137c0c345338b061c6446489e312f227743608b2d02aa21fc44382bf0cee1a047968b5910a60d1c6e9875f1a7a14dc4ec853311f50cfe2c18719118a26444e789c112ee1b0443f888702aa0afc5ac88531a7a14dc485865b213617e2080c10105cf00b42d641879506061a080c101005a099c36f839b067e157438c85831b2a2324173455d8dbe399a19fc0150e4a0cac33387010a5e0e6c4e689c70e322cb46398679074231bc4e84101805a1b7c1cd81010d8a21f456e833f0e32160c15f8925106e23240544101939a273c4e387190b0614c435f8b2d15ca0a0433f892b10260402292c28d04490cfe14a89e085cf02a44ed4267805a3f7a0d6cc09054d055638c870881531c642c186c310fa2b74385867f04ca2be443f87c70a623f5419f851f0a3a0a0414b80a908762b12016c0150e4a149419582df035a1b7c0aa819305ce096c0d18267002a0e6c298801904aa081c0de847f026e44e475e81fd07a6003c01685fa8aa728745198c4f140511fe00a82df040e0cac3928deb070a0a243bb41558a4a005416f81ad06561c940aa82678cce11fc38041ad802a0cac3928d251671055600a85250e4a0b7c103839b02aa099c6978da31bd60cf415f4155802a0b7c103855d02aa06b2133c0150e4a14941cd82df0dbe27844708fe10656373c0ab8ca118521b1409a8cb721ae099a292c3390dbe15842a185250aa6158436f856b0c6a0a3c29689dc8ad7158436f856b0735154e36f85610a86158400a85250dbe0e6c2a987e50ad5154e36f839b0aa615ae1478f2d1659158636f8eb08aa70054392806518720d4c07b8cb503b21eac0338d1b0111149636f83390aa60ce41cd82c10a4a0a3c4f0455b8eb601143e28e1e8a4b1c64147858313c6264c3608c5710fe21f475386810cfe192c3e38add15f2000c0b785248aa726dc2a1c9ab0e320022296c5850e3235fc36183d717d5144e00a832b0da9016e5cc805b0111143e13683888993271c02c8976898b141c21944a99e822ef223cc3c3024d116689c82d08893058c0014277939a09dc4c2442f8b1e3c0477d8710863f2b8c5ac8015065629c415b852f037a356479041fb8fc21b0c43f8b59053a3da439b83a903f620a20d6c5731ac103860228b9f021a066407081ac802f005c00a411990fe21f457187c709020a6c69a84c3098a147c28e829d09c204641d78139022e1fec32e82670cfa245a0a7cef10009005600a8072822b150c4a840158736053c3338115063e00544f6842f0a621afc43f887d15c62b742618e5508f1053e0a78072854f2d646158ae305220a4c22d84c7054e3d8a0a7c115063e1afc1cd8449022a0c7c00a887f10fa221c57187c715ba214c13289ed13e627d40a782a51252170c14080528203221c429887f15c614c44948dbe81db2b74132848115c6305454084e11a6e240c001829d0536026c076883500a604042e44449822a397c1cd442f93e6045608a807288372d645718d7d0bfd0eae1d583a30237046c47d43dd8526116c6be85fc876b195c52a85f9026a116a199c1c90d8a21fc148829316b22b8c61585fd06c2116a08ac1150dbe0ed44fb8fb107361b7c4eb88cd0666) (ReplayFast.packedGroup 6 0x1cbc31e818f097637947ce4043802a2d643ad87570f8a17f470f83a1008609345058f0300e9093631e84bb0989051e00a90f30d8221fc5ac8b5f170621f456e87c7028e0bd451b858304a62be414982650b060554325813c828f00540a384630a5e12fc2da818f14163c0c2aa8075107d051e0a381490555037e0cf80de809f011402741ad835a26b20e1cadd12563b2a0d6c0150d8221fc58989bf035a26dc2a181c3040f333c11e41ad802a263c360887f16262d644dc88c1137e007c25f85b50386291c376852f031e06b40e5c1490bf61fc411b8840835b00544d781490b6a1b044428b1f118226fc29f8975008a16dc027418f8c7a141c886804917760fcc65e817f850e004a066c037031d013e4438b5110fa2b7447f87570f261db486d80cc804b141443f401f804a005402789b11432007c508871b02fd01de60a8002809f005400f804f147a0fa481c8a311d6e01dc43f404f803e005417581cb002a1b0c43f8ae3009e06b451b40ed966603b20e5c015137e26dc4a281c3802a44844df401f803e00960c98015026e00940c14057861e072c18e4025840209541488293040e0ea403a802500ae199418781cb038639ec43088930f9e180c379402587620ea43ab8025049a0c442a7882710421f3c44982ab0bee1bca126c757004a1762103c17b17c6208c53585fd03bf072417041b397de1cd47848261122d013e5ac8ae316260a4473b878107b9007e00f8a13002a013c4d8411180ba23ec40d890709560e941ed840c8133166459a81731961011e1838100803f026400f8015147a1c5400a8a3d0d7e21fc14789e315c6261c0638eed0479007e04c801f008e1c5404c801f0222011e00a8a0b0dae1b1418d887e803f101404c801f0b6a011c0d98501002a2904362888514e623c46f983d7051e09741904047808e06ce38a811185221afc43f8b131cee2c54149845b1d8e3d8a023c01511e226345208a25018e1b1461e887f110a21f4443829105262b8c539848116a244a47068abb0752239c03a87370f2a1d440238e2f0221026600f8098806300c435f4099802a26e44dd89bf0e2a1afc43e8add110a29cc04e887f0fde2c4c46080911bbe054460b86ed0e1a1c2c3c3854f046e244a04ac6c310fa120456e8c1501fd00c6055887e805b145c279401f805a060c292802d02f6064c00f846703fa060c09b803105c100b600a8095005a02620bfc015143202445098ea7133100b604a802d202a025401680b301221c54361888f10fe0c441534095802a007c4df89b10e2a1b0c43f8b59162600544df8715012202547c589af01df145c527402d802a007c077802d0131046638a81078d8643bc43f402d802a119c0168a3d130e1c5404880c71d5a12c4040402d82321c54048802d020e25f2016c0910e2a223c187802c823300544c680c70d8a0a3c43f89e915c61f4c11e40ef802a007c23389bf136226bc38a86bf10fe2d6404ac015137226fc0488bd4803f007c04a85250305037e18c850e812b007c30a8015012a026405980910e2a223c1879015005a0a344bb402d8d8621fc571802c8167005453c4095802a26fc46089b9136225d44d989a901221c54073848720ce223c3618ecd10fe0a5414c829716b221c449b8bd5045a1fec329401f803e01cc00a82e9135a27b4361887f162627d457180271cee25ec016c02d17c5009e00a89fa803f007c0c18015032607740bd80c7026e080412a872f00920b8457381fd0c7a12ec01386b90d620a2433a828f08e6018c0d183d7012a08f2013c72f0c2a19dc5dd8353033a009c294835918d60b72013c0c715ce163c776853b103a1234437829105261fec53e401f802a16d40138f4d003e1c5404386bf10fe2d640598a131c922662059c0910e2a1afc43f8b5919aa221c5a8887d0902223c188830f0a9a0a9c47f89a1130e287c5028793018e2aec0cc8b9e804f005400f80270133284c027c999143219640b44027802a009c0278a3d130e1c540638ead185e020611e89e2809f00540b489a70e2a1b0c447887f061e106c4b9802da0ce0a44149845a804f005425d863d0e5e195c0488415217a1aec51e89a700260a241998529033a0b741ac401f802a26fc4dc89b1012200544df871512ea23043629067090e223c065887f01de2d6447d8937013217e200bc6690e05005600a8027002e007c33384951e2e3c82013c015002e007c013804f002e007c01385670101009e00b8015003e199c24a80270166037c61c8635065a00b489581d881f7169c5d78c6e816b18d416640278dbe009c63b402d802e005400f866718aa12e439387010c6a42f435d849306f60f32013c01f002e0054333849507361c9c36f802d1356276c4c9897913b2031c3628c3f10fe14bc29e853915c62d7c38084c7060e0e8c1558293004d00b636f8e4f003e005c00a8667092a00b47f78ca5051202d431a86c5110e2d4445c839b051e26bc1dd89ba805b007c00b80150cce12541cd87270e02315401680fb079a0ddc0ce817f00ca0b5419281e10cee1b144428a730c36441a016c4b90352127c726819d06f6453428c401f802e00b400f86df023206cc052401f802e00b436f8119003e278c14a89cf036706cc00a8f21074e0cb410382df049a35843bb87c8823300541958567181e0cb4181401f802e00b436f811903be))) (q (ReplayFast.packedGroup 6 0x33a44e881c98fd602f415388fa830b0b04361823d014f21f456e80a6830327944c9813d8d82036e4428a7306fe21f2053caf90b0614d405340578126027c47f401f9e12331c0c0873480170e0400580570e2606140ef80db03ba163c1038183003e0b8401a81fd026e07240ee81e31c92215c430829109021d34701813c81b7081c0058183003e13ec3a7820d0346149413681ed1776004c143874703ee09f41fd8c59043e036a106c00b0af1077e0058185040e060c09b81e3003e05c4057800f05c2392442b8add152a21bc240873517de321447784350ca20a3c0f083d7044a083c0d181df03ba163c38883e70005077e1a584fb09e2124c142821d0239030e121831721b2174c061411d860a047474741858016060c1478374827b07f40ee817b008a3ba455d8209041a0a4c12b800c80af002c12e81dd0016060c12a813703c643bc44f80af00ae077c2c78ef91d96099433f857905c20724724831d10ae0c4414882930f1e061409e41df801604dc057837503be060a12ec01f0016060c12a8207026e078c87787a9015e015c397830904ba0b8401a81c91c9207f418e8a6b0622225440f817b0a7e156a12ec72f003e13ec285851701de0c8412e802c8613060c0f190ef113e219427d817117de331c1eb8f9a83bf078c18481df06390e060058072868b003c1c042a799c61d54385870d0b120d12103c24f0016096c05782a70016060c09b81e3040e224c42d8e4905c1081e005820703c50a9e00582a70345005600a841081e30054078439b802a45ca1cbc01509210dbe00a836e872b0054252438f802a158a1bdc0150ae10dde00a855e86d700542ac42ff802a0bfa19fc0151a910ce600a8df286670054403432f802a1222196c015083d0cae00a87d2864b005436b431f802a326218dc01521690c0e00a90b085eb005483842eb802a3e62174c01520810b5600a8dca859b005421142ab802a42aa154c01522a10a9e00a82f4854700547c84267802a2f92127c01505d5093600a82e8849300547454235802a23c2105c0150415080600a89d483c7005410041ad802a26fa0c7c015131905b600a8a1882d30054520414d802a28da08cc0151415041e00a8a24811f005451e4079802a269a021c01513d1002e00a8079001628f4021904d0122023a061c305129213ca047c715152e315c523887f0a36372203cc00b00f226e203bc50b0e5e13ec047400b802a01dc175800b020e005403b89b70186010c17586c110fe2d640288b13001604640a0c54b02a1046600a89b705d61b0443f8b59162602cc43e8add110a29cc162858b1bbe315a061c00b008601dc4dd8a33152e21fc589828f13ca2f4c11e400b802a010c03b82eb0d82221443f8b59137e007c25f89a721e6002a059c6650dda08dc2fd40a3952e21f456e888514e621fc38a80a3061a355a051cb130e2a25340e287ef12be242c15a408f8a2e0264795808f0bd1026627d832081070f8404c88c712e901de03b81190122010c4dd898f1bbe1c5454b8cc318ae028c43f887d03ce078c5ac8b1310e22b742fc889d0dda29f438682f3010501de00a807705d21c4c8798043148226fc00f8dcb051e27a405984fb0186219444f8df32156186c1eb81e109e2124c1428287043a16fc15140c3802a269c25f8b591552002e00a8c4d0cb617f44788b1f14e637cc1c8816d001502ce00a8dcb134e29045128b2b002a23c425f8b59189a196c43180550fc6002a03bc015084a010e00a807700861c5451e40358a0e00d2021c0770e2a00544df807705d20bac00f89a721e6010c0b440358c7a12ec0c7824d1f3a093c12486b91776067401a4043802a269c32b865b0cba093450586c5002a23c443f8885110e2d7c58f8b510186010a03bc077016608f480c81ac8103142c2f5814d076621cc60e84d480ef02cc0d6807700f30a3c0404077802a050417a80b3035a01dc03c8091182e08f47114079802a007c0d689a721e6121400a86c1110a2c7c43f8b5900f2282c781816d802a23c403a87c1131a011468e82351c3d01e631e84b480ef050405981ad003e12fc361887f16b22c4c03b809100f22e0c0b682671c92266a0b6c7b102da267a133c6c310fe2c4c37686eb029239dc43e848104461d5c2c28e0300e901e6361887f16b22e0c03c8c4d133501e6361887f16261bb43758e77110e214c43e848116b217e40a4845f04461d5c2c287f3151e01e203bc01502821b0c43e848115ba0bd40d68a2520821c2c132870f0cfe0a3403b4141816605040d6425d8bd217b41fd84b9033e0f3c72584dc8283007c08380150d8221fc5ac8b5f1706221c5a88885163e142c0c789a721e6282c061898d1792347411a836b0085030e00a80c3131a30b40228cfa816706b400f80b3028227d400a89a1147a23943608a4710fe221443e88870a5e14d429f854116262c7c56e8b5114621bb40c7830f140a1d6c47f87c50f26436c4c38045173e0aa470f414789022b740e183e71df1050600a8091147902ce0d68107002a121432c801513f606b40a08091016505060d6801f01220054360887f16b22e0c43e8add058243cc0a3814105ea28dc2c180a715f1050600a89a70d82221458f887f0cae196c1268a0b0282010c11a8d1d1319050600a888716a221fc5af80c3055605045cf898c81870054061898c849b) (q (ReplayFast.packedGroup 6 0x77e38a86c310fe2b8c17781df040e3bb20dcc0090e5e002c27d837103e215a47ce8b8b05122a5c43e8add0412174c2f290870cee29fc19e8385046206e424e8f2684130e341c4834b046107c627d872f15a6375c26b801308020a1c06f8890804b00240c6802d004a002c03d81070b1e05a411a82d500f21b140f8888510fa0f941f18a7315ba120447383e70e2101ee0d2807a804b00240058369031a00b438a8209004a0836004800b0e2a1cbc177820d0d8621fc5898f8b0cae3c540f2420d86d2036a104c71506d20814012c8e9004a2852102c07b0e2a0da4202872f05de077c361887f110a21f45898a7315ba3e2c32b82fd1d960b244cd407b809201ec28083690c8612ec39784311a9a0fc41bb8013050e037a0efc2ef01b506960ce872f0976169428085f0831b0e3c016418782da30fc0c741858e2a2a5c5238bd9110a21f41868a7315ba37d42cd413d82d2041c08c810395061732066c28f119200944ed407b8a0212ec3978f190bd2067c2498b8b050e171a016c23d09d608f401640378e5e18d45dd8037033e01ea01bc72f0c6a2eec01b807b97161ac435984b921f900de39785150632161c102402d806e0024016807b135a06b438a89ab001618d439789750d8621fc442887d15c62c4c58f82951352263c066805f135e1d4c0f081f51b561eb46c4827f037a0f0c1ff8a8701a2040c31540cd89022b740d68715012626cc46089b1090e2ccc1898c1501fe242c3408a7e80f7002c63b80cd135900b60048037203200b405e406f8e5e18d425d83d308de004c0ce85290bde145416e8b8b1bc900b638a8aed00de1c54016800b0b6a17d45718b1310e20a3c0c38b090f0227743f387eb0d861d0404a887d110e1e5c03d868115ba2d4486d8a7f04be264c4bc8be31c4e04f2037c00b0e2a00b414786c318ee221458f805f13b21cbc31a89930ea607840fa8d8912f20e846d5884b159e09fc0de84a31b4a2a1c35c8657033e19dc037402d805a010c00580cd02e70a5410040cd8c6a2bbc28b8065227215f40ce80f7196a0332016c71515da002c2da80ef0c6a1cbc01681870e2a2c4c14787e70fd61e0455989d90e821b0c3cb887d110e2b745a890db1326389c4bc402d8a2e142c27d8e8f1b6600b42f69133033e34c20b7c39308ad04f6544865481b705b44cc80db152d00de11e80368107071400f403789d604f401b8083017a06b2041c71515da2b8c5898083118226c44dd89ab13661b0c189887d15ba120460a8df5012603fa09ec13d135a406409ec4df001216d40058055027a06b44dd89ab135e377c38a87870d7e0f7c43e8add011104f604180bd851e010a044cc570e1a37d41a1876881071c54361888510fa0a3c5398add00ef2794164899280ab1cbc28b8aa100aa14545c540558e5e145c55085c705120b7201bc23d1f6208f4275800b001201dc1b4803702d20cfc56d86c4806f1c54004807700160da42da86c3110a21f44018add047a00dc4dd89ab136626bc4c78df50056020a01bc3690d8622141478a7313ca27644ee8f2d00a9002601b8073011200dc004819304b6160c0f185350306093c00c8fab18d23fb46ec82910526223433f8681113e10ec006878f0e1e05bc28f4009806e0224005813d00e625b412d858303c614d40c1824f0012068c00c8fc518d23fb433b867f0d02213c44f870f017a07746ea828d000502f619e805f12da18d45778c9b081212f4241806d017a215418281250242414205ec2c108920192044c037049e00241ba4037806e27cc01b80270112093c01f4089806e08f47d84037849e00dc4db814d11c2022405e8a11034a02ac43f40bd806e002c09e824f0112267c470814d136e18d4361887f110a21f45898b1f08d21fac074828d028e273450e80bd15de2ca41e1826881d3028447d853f0dd502f602f8a030c6a01944c29011008a07840fa820904e206f454340258a761b0c0128bc6811300dc4db828f047a278201bc037046a06b404480bd02da0a3c05440bd806e02242c1800b027a18d412786c3110a21f44018add09021c2c33b80bd020e334449640bd80be01e408c863515de10246ae8d8507ae120c864860f074222ac0c740a7852e03a2044c037049e002411e8042806f093c01b803f80461b0a01bc23d006e093c004800b027a18d42a189db055223243618945110e077c0118657030a214c1b7806501ee022201bc24f001604f431a896d00be1b0c43f8b13006e3f1411e8ccf0cae0f440f98da515de09b46c281b7072d008e29a888716a22d242c1803f0502008c0c6822e806f002c09e824f00121b0c443885310fa120456e8885163e21fc589805f0c6a264c2a188c913b233a40c282c1017a1fac05388ff0f7e00dc8a189dd0ea6063459a826503c2367c0b98e1319d6172201bc63500ca3ca42be80f70a5632d42798d89006e134405c4185851e06144e0420790fa2b744428a73018e07de164897281572b8c29d8bd70155077e4ed8043006627720e4c90b1e1104f609e8073027a093c00481a304b6078c00c8344830b21fc43e8b1315ba33a40e4413d849e002409e81ad136e26ec4d58ddf0d82061456c9080827b093c004813d029a05a403c86c3110a21f45398add127a321400f413d83be28cc09e899e83bf1b0c0c0818510fe21f45898add1726077c664823c83bf) (ReplayFast.packedGroup 6 0xb7c6f5910903c201ac70980c9008a281203bc87d15ba2214539807681eb13ec28584d701ea1352090c8cd13ee028c4fa411d81464452080c091222217e48268a5081eb145c0f6832120e60ecc60e84410739037e05a80df01a2093c360887f16b2014443e8add110a29cc88a824f108e2c4c4a680e9804a04b206fc24f02d20a8c6f440d78aae39a2068c24f13ca23244e089e113c61b0443f888510fa2d645898a7315ba02cc0e28ce30282257a05ac0b5008605a401382d5049e1b0443e8add19861c3405ec1e1067a0d8a05ac24f0d8221fc43e8add110a29cc05e80b4819b029c1278a31018f14d409840bd80ee000c5ac80511626093c16f809102a202f43768a3914620c3418581c50a92072205ec003049e0bc205ac24f13ee23344fa89d713e63adc43f888510fa2c4c5398add129a0092053c2a1000501d61a182b480e3272401989c6808f16646c940398a761bac1ae888c805b093c50e8a331406373c1f08786804b2c4c6dd8ce10589002632184fd0f4e0f246ff815d086612dc1bd400787da33c2001c18d05de002403a8039005a000c0f1818302f6064c0ee8ff30449000e02380250d862e542c7887f10fa1f1c56e84811666305477c82651e02337c0038003014e240a004c075007200b4004824d004a0b8c03986c71f6e21f419e848105b500960ee810713662604506853b1f95002e7db8106801301d401c800b004a002405a818d0e5e022c1a9819d011a18d43a981f50f563694543807101be1a4c31540b580160024012803900ea1cbc045819d031a0d4c046863517ba32ec7e2828900da048407e81f5036e1a4c7c4408b8c6a2eec7f48f751aba06a400983f909363f9c2f485f10d6205645c540758072002c012802d00ea022c05e813500be18d45c581f3016902f6039824d172a1b0443f887d162626b401387eb01d2051c4f7408b80ea002c0128635031a022c1ab82e30ae60b5c6c483c30079022e03a800b004a002401c818d06aa18d4126896d005a2eec009862d1aba12cc0fa83f90906362476f806d04f604940688657017203741678305060e022c0f181dd0dda336c780408b8d8e223c43e8bcf020d01d6012800b12da00e401680090e5e01d40ce808b017a0d3c7e28402817b002c004802d004a00e403a808b18ed02ae06b8ecb14a22772045c19d011a1cbc02f896d0c6a1d4c1c781f519760f446c48693217618aa03ac0090e5e002c012896d007218d40c68fc507a22e2c2b4819f0f76082400986a9209e2022023c715060500e601c807300160024012802d0072011c12689ad0d8621fc4438b51117209340558026808f18d44b684fb1b66011c04585a509e606240be8f8100ea04ec0e98f9d08fa01b41c7815b023901d631a8da51b9a1a92023c63509f636cc5778bbb0026410c828838f008e2e2c33580d108f9011e31a8edd209618b41358da50d6a076412585e3023900e600580250c6a2bbc01680090e5e01d40b3808b033a169401c819302f6078c0c1853b051e031c0d18eed04da20845d68893019a02bc11880470de500e6004802d004a002c0b381a500ea02f446081ad135e26c438a853b0d862f1c01c887f028a2b8c58984c30eba1bac491823b075502f600581670b4a067404580750e5e18d457780bd04da2eb422680cd0462040418383191f8a12e44b080f51716073a07ac039030d033607b8cb501e902f60058075017a1c54066416780ea1cbc31a8aef00263ee4828846f076e362203ac72f0c6a2bbc4b680751776004c03290430c5a0a1c1358231063501d627d872f0c6a06742d285ed09e63e746e681891e8d00960128073004a00b40b3819300ea060a0b3c02d004a059c004800b06d207f4058817082cf00940c1802d02ce064c03ac17b018e078c776881d10de0954057800f148a193c187807482cf002c004802d031a1cbc0128171030609540f184fb06e202bc00782050a5e3e7414482090ba6081c4328166840f08a458988710de6193c03ac311086e10ec03a8756840b13ec1b8804d0e5e2b4c26a801304da0f2c14380df084e0472081c9f713de040c4f541f181ee0d5c16b41e78cae291a041c1e70d8a0b04442887d14e62b7404141e7932a3b5c4e140ab815627b20efc3910c41009601289f7004a009c012818d152e0bbc442887d14e62b7416489948373231c02281e704c6187a0b3c2070c3100960c6802d0012002c01281ad1376059c4d98103135e08341024167835a1c5446082ef0012002c03d89af152e21fc58981b9009a059a0dcc1ad0016002403d89af152e21fc589871511820bbc0dc8167936225d47778f8b1ffa419c4914025805a00940b3813d031a0bbc38a86c310fe221443e8887162629cc56e8b5108d222e40cc8a21028e1fac074419985921fa20b3c025031a00b400485b502ce058c02681df031e08d408c807902da1b144438c3f10622d4429e83a30332389a0efc2ef0e2a1b0c43f888716a222e405580db81b62852026c5a5033a1cbc27d804d0bda1e7465d4167804a063401680090b6a002c0ef8235023207c40b686c510fe221c5718b5106c2063c41883a300f2389c0228e4102ce06660cc80750f2907c60b484df0e5e16d417f837103e23e7414482090d8a174c4428a7317de081e1eb8f2683bf00940c6802d0e2a06e4361887f15c6077c4c484551429)))) (q (q (ReplayFast.packedGroup 6 0x44e2031c0030092190c115872f17162c842e381e50a220f1c143806308ee125c3454033800608ac16f8d250a162e2c59083cb213a11dc17d84da805b0044003802500aa027454b887f15c60224584802d006615140c28a20813b190c11f8049019e000c024864305be3f5c5908f57077a10cc4a080d70c1502265068a112012220a02ac00305be34945c58b210796155c6388322800f0e3c54b887d0e2a009426f80070b6a0a5404e8add110a29cc0088055020241a44e2867915a20222080c0030a2e0b7c115815719ae01845de81d705ba20245908dad01d7110c1d94007813a00940088007108e02740088025000e2a5c4438b5100af22e454b887d15ba1c546fa887f1626015c733400780061c5416f800701d6281c5198a15134615145ec83071e920adc05d81bd0d9a2622075c00305be2a5c4428a7301d601845de83c10886402c1cf40eb80062a5c43e8add0e2a37d44438b51110a29cc43f887116262c8409a88b90cf23c242cd865105e61bb2003c00305be190c5db8049177a0ef41f6800717ba182c21684451fae035e35480e4813b0e3c04e40d1800613ec6b18d7500d62c8419381d70e5e2e2c1448f6104a207fc86081bb1616124c54384d315a61f5432640c7814e031a04ec0250e2a004401080a3013a01dc42340a389f6145c07a850b1bae135c2788203080102760088025152e221c5a888b900ee04b454b887d15ba1c546fa887f1626015e6dd8ce1127a015c481407780060b7c6928b8b0a05017604290c0804b1c540c0402180060f246ff87a701ae2c2c29781e680230044013801113ea00444fb8011049a2a5c43e8add110a29cc43f8b59162602cc02887ef0042028c0128659020100864eb8011804205a402e8107008608d4362888510fa29cc56e848105360a7404e801102d2041c11a873b1c1a063c55d80770ec500461f180110fc50276539829d182a06ca03bc8ef00f1008638a80770042445a04ac57f0601008603b9069004201dc02e86c110fe221443e8b5915c62c4c5398add00a202cc04e81c5012a2414023895f1836311204ac9dd1382276c0758174804301dc02e8021012a27944e883311441025602e807700421b0443f887d16b2120402880a305ed008603b9069012a142c2da80770d8221fc43e888716b21fbc5a88051023601744ee89c112f203442838db909ae064405d802081a327744ec83e1058d02d600185070335025603b805d01a21b0c43e8add208e0174361887d15ba19e404b407780ba01dc51c89e3143e239405a8a130d8621fc43e8b1315ba306c6fa8093012902d602e8077016a287c2c7904d18ad02d602e8077143e278c51c80b50d8621fc43e8b1315ba37d401580470e86210c78580030b6a12fc16f80912212291c376844f061a154205ac05d143e28c4826888280ef000c16f8a9705e221fa02ec05d016a1c5403b805d016b05cc021407780ba445c02e9069016a2a5c43f87ef00ee16d454b887f16b201443f7811c80ef029c5ac8b130166014403b89db0122291c376854f126d03a60538eef036a3bb206fc1c1116a0cdc64a40b580ba1b0c43e8add21c2017483486c310fa2b744428a7310fe2c4c5ac805d00ee0efc05980e901bd01760018077016a0174021808f02da0484126822b0d8a21fc5ac81110bf20e841928501034a25947e44111910a29cc401887f15c62d640c7808f02d208d42da813b1a6a0a6c14e814102320cac1758ad1018a08e40884141800621fc16f822b0a0206944b2804908560e845bc413b814e063c0478169046a16d40988119064a0bac11c82d50672186c1ed865b0356065c3cc8813192a0732090c05d00ee05b402180b5004e000c0b4808f0d822214539887d15ba07146fa887f15c62d6411a81210a020694098896500ea34d4481804911960e842fe85f91a2a08e447f4121831e05a404786c1110a29cc43e8add038a200c43f8b59046a16d408c832505d62f5403c8da7116a070422e89570955017602e89f500ba27dc02e824d016a16d4360887f16b21fbc028811d13ae017605a80770242278c509800313421c5454b888716a22214401887f162623942da872f0456261c0488a471f161bb4297854d0a9e145c098830b0bde0174502819110362e7c2608c94824301dc05a812113ca1c5409d41218e2a048209dca150d8221fc589894d13461b04442880310fe2b8c5ac88e90b6a262409d81310122281c5238045075e300c2a78914827714ec776829b017e0162090c6c110fe2d6402880b50b6a01dc3f7811d024104c6001850103da2594190412180060b7c4ed815719ae012407b81bd152617f44ec83a10a022594465411d8146046e04881018d8221fc5ac8b130166291c37685f9061a088c1d4811a81bf093c360887f16260aa440f89e280ef037c03b804302e6009c01dc72f007501de38a80768077000c27d8d6303da00ec89c83510b462b4c1fb846d0aca0744836403b800608ac16f84fb1ac637ac884806b007611b4110849280ef0484360887f16b2014406f810100ee0474423410190fa2b7443f8b5909f6142c26a83a10202454a090c0df01ea04c409089d68263000c06f80f50d8221fc16f807702620bc451c413180061b0443e8add00ea21fc5ac8051110a2c7c27d8d63014637d473189a1130e1d7c3de8131067a413453f41318006) (q (ReplayFast.packedGroup 6 0x2662011c24f00462842027c94d009d00c61c78003012e093400380810d8621f456e80a105ca012401884bb0c7a03bc0558bdd0192104c5db8d0b00da0b74093857f22060eca064c8d1000502ae048824d0d8621fc58980ab0dd502060038031012e02841c78003097618f4283850b1ac602d426a80c903a20b9404083c505da3cec294824722c102860018097049a00c425d80070c7a028402486c310fe2b8c58980e311a22f74209850d07a601b422380ff065a1bac32b8c6f0742130c4f640ff85ba14a409140e3812e0934003803101421b0c43f8b1308ce024484580ab911e0524361887f15c62dbc43e8add10e2275c18589ef13da011c07f868104261942050c50700920fcc1c78507097618f42858081016a14a482840978e2a000c0038031012e1fb43978035097618f4361887f10fa2c4c56e80a111a22f74024806d082602ac32b86eb0a5e20242bf80e30a7620dc38740e3800618f44688bdd00da067c3f6872f006a02b42c38bbb00260a1c07140ab800618f44688bdd00da3f5c7ab819f0e5e07947158da50cee0754158811f02c202ac16e40a1800e00c404b872f006a1b0c43f8b1310fa2b744438b5111721fb40488151111e14bc0a4804901420c2c0818163015a14fc47d892b0155040e31e8bbb1c5632f41248287051201b40098473095902b6397819d0a520d62050c0a713b6264c4f184870196071c49b40978062001c0458715012d022e001872f006a0b7c233808b17ba04fa04bc72f006a0244447830700b7000c31e82df0ae6328415b84171ac21052018c00300b6082c12780070c7a00c404b86c310fe21f45898add08ea195c27b8c6f11a23d9c20c82670cee357204bc03100b6082c12780070c7a0fd4361887f162613dc23a865704de1332018c05b049e001c202805f157e1b0c43f887d110e2c4c56e8b5110a600c445c908b01221bb40a489d7061627cc45f82670a92099433f892e80b7093c003809702061b0c43e848100b60284038c29500e2273202dc003012e001c081863d07ea04140568aef17ba18c47dc8ea11fae16ec347869300b5041612786c310fe2c4c0a882a9052a2e1a081c0bd013a039600180bd047e18f416f857300920fcc12c40d7807a105a05ec0030c7a0b7c2b983f5013d028e4c28fab12fd027e0018aef0b3d025e1278007013e2afc361887d0902028414a800700be093c04f8abf0d86221c5a888b910fa2b7424080a121be028c4298885163e21fc58984050c2a27344e78dc3129a025c3d88dbb04ca24bc47f8b6309161e843df84e7050604146c189908147093c4c2897716362602050c979228627045f689dc813f017c03483070122223a034c0030c7a0b7c2b9805f20d60f4c0ed824501c900c61278007157e1b0c4438b51117221f456e887f1626017c4bc8987130a2604023894d0f6236ec441892b11f500ae0688106804b009404e4021806225fa008c0a713c602cc49b40078022001c0134011800e27dc01080070022275c466832d030900460088021000e093433c825300560da44f9402b8042001c1268a9710fa2b74731888514e6200c58f8b4913ae2334081899513d601d46fa807d12f61f1402280c70372384c4f983d70c2e13ec7cd8c568043001c4fb8021152e21fc5718b6f152e21f456e888514e621fc4388b1315c601a42da8021000e093404f8df9005619e439a8f090b3227b43f182610e861f9c18988110b3610f4327409f800e093454b888510fa29cc56e8df90e6a3c240e2827280d3001c4fb8021152e221c5a888b913ae27cc4f6854503090086010801106ce028c003824d13ee1b0c43e8add110a200c2da89d71bea27bc4ca897b13d600ac02383e1118d008600389f7000e093401086c310fa2b7433c82668043001c1268011152e008443f888510fa221c589887114e62b745a88df9117219e45f787351e1207144f989eb02ee098404f83db0e8601f43af88110f722f9c21e81af0c9e19840508dbb042d0156129814c800f0e3c003804302e6000c0088007008601a405e81690456018c044810102322c8402a8106817b093c166888510fa29cc56e82950402093c0b482d500ef1c3405e873480d300cc0b940558d8a144443e8f5b060100ce019807700a9001e1c7800680cf000c0348067033e0ca424c4063800608ac16f86430092018c03483291eae44241de913907d610b2031c0030092190c115872f17162c840f285c7078e0a1c0bc842c805b000c39782df045634945c58b210796159484e84db08ee021421f861122720acc1c38385033a05fa012c00305be34942ba401b8112018a003c011000e009438a8a9710fe21f45898add003600b448280d719160f5460d8b33090e1c54023805701261a0407f40d780061cbc28580d71716017484e81d5079634645488fd70512094410c81110966004c2948f7e82231cbc72383350bd1017606b80cf1716044400183cb0786181c02e41118006142c30884db1616021425c84431cd5035e001850b033e0ca406a816109b63d5423c40cf9152000a02bc71514fe024c485402d8e2a001c54b887d15ba006c823888716a2015c012401b80062a5c43e8add000e1c54008802d0e5e08ac019808917162c840318511060215fc29385290e1644e40098677050e088400d827c8113000c39782df00d2067c28a91090b0e) (ReplayFast.packedGroup 6 0x1b0c43e8add071e01bc0a6800b04022c6c5288523020d002e037805f017a0272000c011004e00440218007000205b40058031011e04641928d150d8a21fc57189291ffa22144018b59008f0c9408c808f046a063c03c8c95102a17e447f8239152500c60b686c510fe0c94018817300062b8c16f80710a5e144419984cb1fae1072018c16d02321b1443e888510060c94023803102e5011e0a68add011e08d408382e916ea026c599890e8063046404380f7031e069c03c88ab07ae09e428484f080170044000816d011e010c0038031008e01f415187ed001501f60b6823508ce041c0af8078808f05342c185310d862b2443f8af90f8e129a018c16d011e08d401885b501de041c361887d05362b74599804703f6243c6cd8902806305b4361887f10fa221c429817315ba05340478235058202f408382e901da2dd2000c011011e010c003803102321b0443f887d16b221c456e80a30e1a2d14055809300fa16d4285818f0bf21a041d083ad074a135426d82ff0176011c3a1881107160004197407d814e023c360887d15ba2d143868885163e21fc4388b590c2a05346708a6d12561a042fd83ad074a1e6403e87430f4a20440c7838b0422085449981cd1b560a540f740ab95ba2be477c814d020e00ec0b940a380060cf415182df1bd62bdc0fa80dd11ee02ec1974093802200c4360888716a2010c003809302e6000c0c7850b0e5e046416f803b04ea01e447b80bb065e2e7c050c0dd0322161c20b40938022010c0b980030022010c047803102321b0443e8add029a33844438b51110a2c7c11a80070cb619740aa80790126028408382e916ea099419e89331bd607846d5818e814305340218087031e03740228195021d024e47d890b0235021e0798581004100c6003803100d31cbc01a40318022010c0038173002b000c31e82df157e01a413a80491fae14341e9846501ad004600a824d071e021c008888f0d8621fc58986eb0292221c5a88885100600c400a80a10b6a22e44eb809313d626544bd89ed0a9a23fc40a83ab1929028600a8bc508e9004600180110062021c003863517f2032400a865718de439c05086c310fa2b740518a5718de18d438686771d4210241db8d2d03f1028e31a80c905ba3694637828b0a5203fc1d9806d07820e6a050c20b1dea229a043c38f0006001c00880310c6a03244b6806d01aa151c26d83c30d8621fc589808703aa3d546608da4810f049c05c91030766413c48e818b20bd005638a838f0029005e00182df01c60d4c1c3401580061b0443e8add10fe2c4c0088031000e18d40438bf9002a291c376852f060e005c3978071014206a4056821b1716067c2f685f30afe1aa445d8388814318d428b8bab023e02ac1d98127171501c6060804e802f0044018800710fa2b7443f8b13055204140018d970dda0c1c31a82df01c23d2400b8f3d044e028c89a80bb037a04ac366833d16ea267a00ac6c1010e001c01880110c6a195c30583a121ce02ac050801700e2000c00b86350c16439c5fc8aef0b3e2eac07d8d850b42005200bc0030c6a032416f801701e9041614a831e81eb000c31a860b21ce2fe407080e31e9239c41d9904f0b62062c20b40e3800618d43058fd7176a0f041be868701ae2eea070c00305be032e5778f2905a10286360887f162623244ed82a90fce198405040ab8c6a182c064872f043614a40ce80ff12c201b2050c0a70d8221fc5718bd9036a132a043c007006200441c7805d800625b47eb8635019201b406a8f5500ba151c26d84d70786049c0f580b915de13b42cf407581221b1443f8b5919aa221c5a8887d090244444c88977138a273c4e483a50196112c0e080e080af135c26a80bb074217e450289a1173e261a010c00305be0b6457b84f906a6114a008c031002209340108aed01222d644f589f517aa27b2010c38f00220934048803100421b0c447887f16b22c4c0a88cd513ea14bc25f85f903960e842da8322804312fc008805701ea008202bc091049a291c360887f16261bb40a48b5919aa21f456e89d7061627d44f987b1023900864eb8011049a0244360887f1626038c37640118e2a04440488007010e1b0443f887d16b22c4c56e8cd500221bb4186830b0042015c29d853f00ea28340e188fa80af044401880210d8221fc5ac8b1300220244376830b061a335443e8add000e021c29780a1009e241402381050fce2ccc02b404f80060b7c11583010a52149c57a40218d8221fc5ac809119aa001c0888087015614d402780208157001c01881110d8221fc5898b590022021c29780a101820244360887f16261bb45ac8031052a02ac4e289cf075e444208fc72f1756440c25c846b0bde067471540c18006145c39782df045617bc0ce8bbb01820b4488484411e65030680380c081430244360887f16261bb4185830d16b2335443e8add2072365c5ea80a0823b055467088fb09d2046e495870c82230e3c38a803101221b1443f8b59162612fc4478011060e025c082c09101c7291c055c0910d8221fc5ac8cd5222a0c2c360887d15ba21fc5ac81490143072c3f88ce102aa015e47d892b00ad025e00182df20d63d240de80bb1ebe28144d086cd130d00460488cd502a21bb40a489e30fe20042040c36515ed013e053887f162600c429d85410a7e27f44ed8a13009e))) (q (q (ReplayFast.packedGroup 6 0x1ae07e839b024a2e2c10d40658c6a0324000806f01260d2c07480611ce203f202cc01f0012013c360888716a222e443e84811692031c000806f0c6a25b4064806d0136021c03f804b07a203c43048b68809701bc31a80c912da01b404380e30136027c5d58edf009604940604051800218d44b680c905ca0274036808700f900fe506897f05ce271a012c0e900c212a2004c00900020bbc04189f68013000400480290479002600f80010d82221c5a8887d090222e406d8009047a009402880f106d221f42408add110a29cc00082ef03323d3c2c78a20804b000400f80db001208f40168025007e154a004c6c1003e036c4438b511172221453980d10012013c01f911a80a32d24063400981a20004028804900de2d2401980d7012603a40598009037a02ec366806480a321f456e888514e6000417781f71311007e028802700a2007c03a816d011e0004035804f00f21b1443f888510fa2d64571880309022fc469e80590402015c0498b7704ea02f202cc05100ea05b42da818f011e08d414b829905ce0164083853d0fda116c47f8dd1023101ae028807502da08d400082ef029a02a4027401f800201bc028807502d20b5400f809101260d2c04d80d500fa01ac06c80a08123014405b401f80a20004177824f059a221443e8a7315ba071430d8f090586007a03ac051004e013c04b8051031e01e403a8201012201a408c86c510fa221c2408b51019a0b9c08340cd808a1cbc000806f09f601343a780130f7606440878b9f01ba02ec27982851d1d02460288235029a02443628583057e055443f87c7019901d6000805b00e90336340834701730b4c3b1409780a2009c027805105aa024404b80b790c60aaa04bc0490076024c00e813c81230144596814c80a31c540284075800201bc04980d706962ddc1a4848e80b701bc04d809301ae0d2c5bb81f106920c1400180b680a30244028800105de1b04523887f16b22c4c66a86ed0292013c29f899500b627d2028c00105de014435f887f16b22c4c0488151111e33540a4804f005214fc509805b1331015e049802080a30004037805105de024406685b500d2015c35f888f10fe21f45ac8b130902335404b81510a5e0524027853f017208dc03a80bb09b60e84888813301e501d6048888f00020bbc35f887f16b233545898151029214fc05c823710fa12047af807501e7261c1738a1e80af0144034872f0122000403784fb009a1d3c00986c1148e1eec43f88870a5e06445ac8b5100ad0336048800105de1afc447887f16922d645898cd502a2052411e853f0166033402dcd3d0171014602787150122000417786bf111e21fc5ac8b1310e201440a8853f0a82016a06dc00105de036a078cd2904ed02ce063899e80531afc43f8b130a7600a4375405b817202cc116904d0ca100a629d800105de1afc5ec8c7310fe08ec014846100b5000e272800281a7034c00140a7814e08ba077c22b0005012e025800281db2c8400140e99e92000a071cf550005035e835800281ab44240014085810a000a065cd63000503165fc800281833b8400140bd9942000a05cc0a7126d02d617880028157418400140a39fae000a030c0610005028666b8002813b3cfc001409b962e000a04ccaf70005024e16f8002810f03540014081856e000a03fc2bd000501f615c800280df0c54001406590fa2b744428a7300020bbc4cb82c9140d016e5718b1301d1013e11e8000807b000c081808d06a6105c884803d07720fbc72d4021800600ec22c808d0d0e0ff42d1806518263284010404396b229bc021404798fe0f941f180431056219444f84e30c3632e4388404396b221c42fc864f053a0a6c0d0401d800608ac283801d1f3a1594193910920da3d2489c81d109a643d4042401d80061cbc79580b5003a34342078fd720fe3d22020c0030a16141c05a84d509ae0f1483f40358a4e0aba018c003009200ec28081a512ca232c01880f108e23f5c1bb807f053d00c60018501034a259402488cb0e5e2a8456984932272052c88483b91779004628b872f09f6142c04c8aa115a62e4426a40078a1232fa000c011008605cc0038035000200440218713049a093c0238041071e00c2020c1730006041c08c86c510fa120456e8885163e0b7c03c8041085e163c1ad8f010536380c0c7804504c606fa020c00300f20b7c08c86c5110e2d4443f8ae30082142c0c78275008a23dc05d8b9f01420432020c16d009e0c94020403580220004127824d0086001c01a808b02e500d60088047000209341278713000e1c640218173011e00d40b68107046a01e40c786c510fe221c14e829b16b22b8c5a88d3d17e2016402d82f90a7a23ea02dc0030a5e063c01a816d0c7a08d421080ad018a050c5dd810b197a0374040805a808f00040088719049e09343898043000e05cc00182df0d8a21fc4428b5915c6200c02386350195011e3f680790076063c0b68119011e0c9445583d700de0cac69a80c5008d01be00180c10642144416e85e11fae0a24399400b8006002c083858f0d8e21f456e848106f21c3a005c00b200e2b2419e870d15f219dc15d814c8017000c16f8af71bd603740f0832f17a20e52000c38f0022010c0b980070002002c0088027006318d4064805d01c2041c296814d05ba01c2005c011004e004400080070086) (ReplayFast.packedGroup 6 0x1c0108275009200f4290852f00e1001e00580010006001c19d824f04b604dc8108192800f000c0728004800700040398001000a000c4b68635019201b400480a301c603a411280071f3a067c26d8161052a0f0c09281a2800f0004002800300be18d4004896d0146038c0748225019201b402e824f02f6001c0ee81eb01ce0a5426b887b0346054c19e80fc800f0014001805f00ba012c1c74003800201cc00580010022001c0bd8137000a1cbc034806f03fa005400181dd0b1e004c11280e717da20ac4198b590f060b84022810d01762d7403f401380de0014049834b01ae09d41c2828903b5000e008800500d2001c02b874f09f6013413680130196006c069821f0005006e1fd842909e9005611e80068023007c0058001000e0044112824f04b602bc11e8583199e31a47f6888d0cfe1a0444f878f19c602e438740118002001c039806f01260d2c5bb80d7047a0d2402d848e800f00040398001014a001c0028093004209d40558085071e03bc002850b00220d4489c80350d0e0fe422284a0802300140498021013203540d88f8f031603aa003c00100e60004052800105c2093c12d81a302f60014049800703ba09d40558015017607f4000800b003e04dc0228093016a0e0c3bd87ff113e37bc5ba833d09fe026444980dd10b6042469e81951215001e002809308b2023434383fd182602ac8398085071e14240038445099e0eca007c001015d00160008073000200440b8801b03ba0dcc00580010022006c0ee858f015e003c634825b02e20014170801d032614ec2fa840500c608940f4817b17da20ac4178ae30f8e0a5c14c8a7309860a940ef8456803700040058011015e003c0b8800505c200740c9853b0036008c1128c85052e21945718b1310e21bcc328864f045a10dc21d81291dd9008e03780930136009200ec00100e6002c0008005002205c4057800f18d2096c1b480d1016207f200dc38f002308f400080730002003c011801b0022093a00dc0010046003c05781a3003a096c008c0a5000200440ee800502e2022400d80ef01da07f428880951901008e000800500660292008c00100e608f400080050046093c00881010149008e11e8001002200141708171034602bc007801d04b604046c88224803b000400581930a8a3eac40c889510ea379a008c005006608f400080a4800b0004039800102e2004401382e1003a00140ee858f02f6008c1128c85154a2fb2011c06f0126026c03e824116ed00160058001002200740c9853b026e008c0138005015e00a2002c0010016007c0c98171026e0b8417784bb034a140402480af001e00ac1128c8510ca0a5c5ac88711c0a24c432883a1075210ac00283f10f6e0d34009402b812600c200ec001001605c409b80110046009c17082ef02f600ac0ee858f003a08940f480af001e3214432886d052e2d6443887db1c0a194421a896b068e03e2015c001001605c409b82e100de1cbc01d84fb015e003c1128c8510ca2d644388f5f126219440de83a1041e020426a8f9d1a8a030c136836d096633f2014c001025d009e00080110346009c1708029001600040ee858f02e204dc0c9853b02f615dc0168c7f07ca00ac1a0910511dd00b6000800b02e207742c781370a7615dc34186850057002c000858f0a760a7414d81bf001a3c0408b882b0f8e147a014c0010022009c0d18023095e0004005801f02e204dc17081930a7616d4049803103fa0cec0bd8c8f09862f0c14e88230cc6200c06f40278002008c008802703ba163c052801d800205c402481dd012600740fe800f1901009e000802300760292011c00b0002004409b825b049e14d42c180010016003c6334011847a0004052801f0002068c0088193004605c409b8093015e003c170802703ba011c2cc85970086219439a87e3053a23aa013c0010016007c09b817b032616d4098851703fa0cec7bb8bd5055a0f6c42b885f152a21bc55c8e0f14fa369c0cb8450802308f40008023014a000400581a3002207740bd813702e2010417081fd008a02bc00782cb1ca621944358a7310e22ae43288a7d042611ec76187dd1146254a011c23d0002029400081a30002002c0b881370126093c00780b510ca227c03b401f80020952005c00103c5002604380ce8003002400580230d8a21f42408885163e007c01480270c6a0324100818f02da08d400082ef00de01e402782e70152041c0a68aef17561fb4397826d150a046406281bd01fa34741cd812504fe2eec5c586b28053002405b80238012007c005803f004d002e00f80230016014400f8023000201bc02f863512da0324036804b010e0f4403f860909b2136c2b481ea801700a40048023003e000411e805f0016024c1a5824f12da0352011c023005300240134023801205a40c7801f00f2008c127802d06d2034410081191492041a011c009003e01e40b4804f004608040f482d505ea01542c7802a8047013c004801f005a0b5402a40098e2a0024011804f005227b2004c023009e1b044438b51003e002445c8b490c6a03244b6805f00020274036808700fe06f44bd899513d6031c3d689f303c23e7406586311d520e6426d403f800201bc049809b01d201840b58b76804701640048001003e01bc02786c110fa120431a80290192008c032803f17562bbc03d826d018a)) (q (ReplayFast.packedGroup 4 0x2bbc02b87ed17560314004838f00de09b4035400f8002007c00580030326096c2a28005000e18d4127800f03ba0d7c35080a71d2e20ac427882104ca30542708e91022a101c029400f8002002c12780030326096c2a28005000e00241b58583001e30bc7d580391fda02ec4498113109e20842e284c303220e846378b8b071e0c640b0400f80020062004c001000a001c31a823d01c20292003c00100e6002c0008009001e077411280030326001c29d858f00220cec261881d090200bc0bd40118002007c0058007001e07742c780110012089400181930a7604dc002817b17da0a544158ae30f8e0a640248eed029e147c08181390f122c02007c00b000204dc0018193000e14ec00280110fda0cec261882314d6003c2fc40118016000412d800f001208940018193000e14ec09b824f1f5a160c634888d05320a5c71a86810cfe2b7421d8ce300190026000807300160004001800f0326001c29d800906762f0409b40098012024c002863d0ae6093c024803c8013002c000800f0006064c003853b0dd6224c008800903f90046000885b001e04dc0018bd50325002600580010006064c29d86eb111a2b7444985c10126001400481dd19be10bc1eb8aca8013024c00283d308b1001e00080730002001c11e80a4800f000400180050126) (ReplayFast.packedGroup 3 0x80730016000400880af044a000c0c9800903ba0b84002853b0b1e001c0fe817b008a2fb4073829514962ee4415882f034602ec05f8ae316261f1c14b8b1f00de01fc261875d0de6147c28e895b037a0e4c0b2843904663c8c00640078016000400481dd000a163c00181930a76004411280070bea10140bd8bed10562b8c3e382970532130c152816f0a3900160008011044a000c004800f000a001c31a80c905ba02b414a803703450046004800f0e5e001400386350006022c04980ef018a019c5c5821b033a005a004c00f000a001c31a80c90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h25 h28 h32 h44 h52 h53 h58 h59 h63 h76 h84 h120 h122 h125
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u89 := (R u25 Z1216 25)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,Z4104,Z954,Z954⟩,Z1795,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z302 71),Z3860,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1164,(R u7 Z1968 7),(R u63 (R u53 Z2821 53) 63)⟩,⟨⟨Z528,(R Z3946 u84 84),Z528,Z528⟩,(R u125 Z1469 125),Z2254,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z721 71),(R Z4022 u76 76),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1631,Z2383,Z3437⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R (R Z1053 u69 69) u117 117),Z4126,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1833,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3883,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1269,Z2005,(R u120 Z2897 120)⟩,⟨⟨Z609,Z3962,Z609,Z609⟩,Z1514,(R Z2300 u61 61),Z3303⟩,⟨⟨(R Z786 u76 76),(R Z4041 u84 84),(R Z786 u76 76),(R Z786 u76 76)⟩,Z1693,Z2412,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3746,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1091 70),Z4156,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1880,(R u120 Z2684 120)⟩,⟨⟨Z431,Z3907,Z431,Z431⟩,Z1322,Z2135,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3984,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u63 Z1549 63),Z2339,Z3327⟩,⟨⟨Z849,Z4063,Z849,Z849⟩,Z1725,Z2455,Z3547⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3783,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1127 7),(R u6 Z1924 6),(R u53 Z2762 53)⟩,⟨⟨Z478,Z3923,Z478,Z478⟩,Z1405,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z682,Z4000,Z682,Z682⟩,(R Z1586 u127 127),Z2361,Z3384⟩,⟨⟨Z898,Z4082,Z898,Z898⟩,Z1754,Z2474,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z975 u28 28) u52 52),Z4110,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1803,Z2586⟩,⟨⟨(R u71 Z310 71),Z3866,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u120 Z1204 120),(R u7 Z1976 7),(R u120 Z2839 120)⟩,⟨⟨(R Z549 u44 44),Z3950,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1488,Z2261,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z729 71),(R Z4026 u76 76),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1637,(R u63 Z2390 63),Z3445⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3716,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1057,Z4133,Z1057,Z1057⟩,Z1842,Z2639⟩,⟨⟨(R u1 Z373 1),Z3895,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1286,(R Z2034 u56 56),(R u120 Z2901 120)⟩,⟨⟨Z618,Z3966,Z618,Z618⟩,Z1519,(R u125 Z2312 125),(R u120 Z3307 120)⟩,⟨⟨Z792,Z4048,Z792,Z792⟩,Z1701,Z2421,Z3509⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3756,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u70 Z1099 70),(R (R Z1902 u69 69) u117 117),(R Z2697 u84 84)⟩,⟨⟨Z440,Z3911,Z440,Z440⟩,Z1339,(R (R Z2142 u41 41) u58 58),Z3095⟩,⟨⟨(R u6 Z653 6),Z3988,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1555 u32 32),Z2343,Z3335⟩,⟨⟨Z860,Z4067,Z860,Z860⟩,Z1733,(R Z2460 u44 44),Z3560⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3789,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),(R u70 Z1940 70),(R u120 Z2791 120)⟩,⟨⟨Z490,Z3927,Z490,Z490⟩,(R (R Z1425 u76 76) u84 84),Z2201,Z3178⟩,⟨⟨(R u7 Z694 7),Z4004,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1617,Z2368,Z3390⟩,⟨⟨Z907,Z4088,Z907,Z907⟩,Z1772,Z2482,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1013 53),Z4115,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R Z1822 u52 52),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3875,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 (R u25 Z1225 25) 57),(R u71 Z1991 71),(R u120 Z2888 120)⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z3954 u32 32),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1500,(R Z2272 u76 76),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z739,(R Z4033 u84 84),Z739,Z739⟩,(R u1 Z1644 1),Z2395,Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3722,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1069 6),Z4140,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1850,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u25 (R u1 Z385 1) 25),Z3899,(R u25 (R u1 Z385 1) 25),(R u25 (R u1 Z385 1) 25)⟩,Z1309,(R u120 Z2043 120),(R u120 Z2906 120)⟩,⟨⟨(R Z630 u69 69),Z3974,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1525,Z2330,(R Z3313 u127 127)⟩,⟨⟨(R u25 (R u1 Z806 1) 25),Z4052,(R u25 (R u1 Z806 1) 25),(R u25 (R u1 Z806 1) 25)⟩,Z1710,(R Z2433 u127 127),Z3515⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3760,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1105,(R u6 Z1909 6),(R (R u53 (R Z2722 u49 49) 53) u61 61)⟩,⟨⟨Z454,Z3915,Z454,Z454⟩,Z1356,Z2158,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3992,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1565,Z2351,Z3352⟩,⟨⟨Z876,Z4071,Z876,Z876⟩,Z1743,Z2464,Z3572⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3803,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1148 71),(R u70 Z1949 70),Z2796⟩,⟨⟨Z512,Z3935,Z512,Z512⟩,(R u25 Z1429 25),(R (R Z2217 u105 105) u123 123),(R Z3182 u61 61)⟩,⟨⟨(R u7 Z701 7),Z4012,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1621,Z2374,Z3420⟩,⟨⟨Z935,(R Z4093 u32 32),Z935,Z935⟩,Z1777,Z2486,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,Z4121,Z1031,Z1031⟩,Z1826,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3879,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 (R u25 Z1232 25) 57),(R u71 Z2000 71),(R u120 Z2892 120)⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,Z1510,Z2276,(R u63 Z3270 63)⟩,⟨⟨(R Z763 u32 32),(R Z4037 u84 84),(R Z763 u32 32),(R Z763 u32 32)⟩,(R u65 Z1670 65),(R u63 Z2401 63),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3737,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1076 6),Z4147,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u53 Z1866 53),Z2676⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3903 u76 76),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1318 u89 89) u122 122),(R u120 Z2051 120),(R u120 Z2910 120)⟩,⟨⟨(R u6 Z638 6),(R Z3980 u76 76),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1532,Z2334,Z3320⟩,⟨⟨(R u65 Z830 65),Z4056,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1720,Z2439,Z3524⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3776,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),(R u6 Z1918 6),(R u53 Z2758 53)⟩,⟨⟨(R Z469 u76 76),Z3919,(R Z469 u76 76),(R Z469 u76 76)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2167 u105 105) u122 122),(R Z3103 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3996,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1582 u127 127),Z2357,Z3376⟩,⟨⟨(R Z892 u84 84),Z4078,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1748,Z2468,Z3578⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3830,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1155 71),Z1958,(R u63 (R u53 Z2817 53) 63)⟩,⟨⟨(R Z521 u76 76),Z3942,(R Z521 u76 76),(R Z521 u76 76)⟩,(R u25 Z1440 25),(R (R Z2222 u105 105) u123 123),(R u125 Z3193 125)⟩,⟨⟨Z709,(R Z4018 u76 76),Z709,Z709⟩,Z1626,Z2379,Z3432⟩,⟨⟨(R Z945 u84 84),(R Z4099 u32 32),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1784,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3656,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z972 u28 28),Z4105,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1798,Z2579⟩,⟨⟨(R u71 Z303 71),Z3861,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1187 u32 32) u56 56),(R u7 Z1971 7),(R u63 Z2823 63)⟩,⟨⟨Z529,Z3947,Z529,Z529⟩,(R u125 Z1470 125),Z2255,(R u63 Z3219 63)⟩,⟨⟨(R u71 Z723 71),(R Z4023 u76 76),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1634,(R u63 Z2385 63),Z3439⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3712,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4129,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1836,Z2626⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3884,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u25 Z1274 25),Z2011,(R u120 Z2898 120)⟩,⟨⟨Z610,Z3963,Z610,Z610⟩,Z1516,(R (R Z2301 u41 41) u61 61),(R u120 Z3304 120)⟩,⟨⟨(R Z787 u76 76),(R Z4042 u84 84),(R Z787 u76 76),(R Z787 u76 76)⟩,Z1695,Z2413,Z3501⟩⟩,⟨⟨⟨Z141,Z3749,Z141,Z141⟩,⟨(R u70 Z1093 70),Z4165,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1883,(R u120 Z2685 120)⟩,⟨⟨Z433,Z3908,Z433,Z433⟩,(R u25 Z1333 25),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3985,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u63 Z1550 63),Z2340,Z3328⟩,⟨⟨Z854,(R Z4064 u32 32),Z854,Z854⟩,Z1727,(R Z2456 u44 44),Z3548⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3784,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1129 7),(R u6 Z1925 6),Z2770⟩,⟨⟨Z480,Z3924,Z480,Z480⟩,Z1408,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R u125 (R Z3155 u117 117) 125) u127 127)⟩,⟨⟨Z686,Z4001,Z686,Z686⟩,Z1614,Z2362,Z3385⟩,⟨⟨Z902,Z4083,Z902,Z902⟩,Z1760,Z2475,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z976 u28 28) u52 52),Z4111,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1806,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3868,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1210 u84 84),(R u7 Z1977 7),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3951,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1490,Z2263,(R u63 (R (R Z3232 u59 59) u61 61) 63)⟩,⟨⟨(R u71 Z730 71),(R Z4029 u76 76),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1638,(R u63 Z2392 63),Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3718,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1060 6),Z4134,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1847,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u25 (R u1 Z376 1) 25),Z3896,(R u25 (R u1 Z376 1) 25),(R u25 (R u1 Z376 1) 25)⟩,(R (R Z1295 u28 28) u58 58),(R Z2035 u56 56),(R u120 Z2902 120)⟩,⟨⟨Z619,Z3967,Z619,Z619⟩,Z1520,(R u125 Z2318 125),(R u120 Z3308 120)⟩,⟨⟨(R u1 Z795 1),Z4049,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1704,(R Z2429 u127 127),Z3510⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3757,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),(R (R Z1903 u69 69) u117 117),(R u53 Z2703 53)⟩,⟨⟨Z442,Z3912,Z442,Z442⟩,(R (R Z1347 u28 28) u59 59),(R (R Z2143 u44 44) u58 58),Z3096⟩,⟨⟨Z656,(R Z3989 u32 32),Z656,Z656⟩,Z1561,Z2345,Z3337⟩,⟨⟨Z863,Z4068,Z863,Z863⟩,Z1736,(R Z2461 u44 44),Z3564⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3791,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),(R u70 Z1941 70),(R u120 Z2792 120)⟩,⟨⟨Z493,Z3928,Z493,Z493⟩,(R (R Z1426 u76 76) u84 84),Z2203,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R u7 Z695 7),Z4009,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1618,Z2369,Z3413⟩,⟨⟨Z913,(R Z4090 u32 32),Z913,Z913⟩,Z1773,Z2483,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1019 53),Z4116,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R (R Z1823 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨Z315,Z3876,Z315,Z315⟩,(R u57 (R u25 Z1226 25) 57),(R u71 Z1993 71),(R u120 Z2889 120)⟩,⟨⟨Z580,Z3955,Z580,Z580⟩,(R Z1502 u32 32),(R Z2273 u76 76),Z3264⟩,⟨⟨Z746,(R Z4034 u84 84),Z746,Z746⟩,(R u1 Z1647 1),(R u63 Z2396 63),Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3724,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1071 6),Z4141,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1851,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3900,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1312,(R u120 Z2045 120),(R u120 Z2907 120)⟩,⟨⟨(R Z631 u69 69),Z3975,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1526,Z2331,Z3317⟩,⟨⟨(R u25 (R u1 Z809 1) 25),Z4053,(R u25 (R u1 Z809 1) 25),(R u25 (R u1 Z809 1) 25)⟩,Z1715,(R Z2434 u127 127),Z3517⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3762,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1110,(R u6 Z1912 6),(R (R u53 (R Z2725 u49 49) 53) u61 61)⟩,⟨⟨Z457,Z3916,Z457,Z457⟩,Z1365,Z2161,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3993,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1566,Z2353,Z3372⟩,⟨⟨Z878,Z4074,Z878,Z878⟩,Z1744,Z2465,Z3574⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3805,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1150 71),(R u70 Z1950 70),Z2797⟩,⟨⟨Z513,Z3936,Z513,Z513⟩,Z1430,(R (R Z2219 u105 105) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z703 7),(R (R Z4015 u76 76) u84 84),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1622,Z2376,Z3422⟩,⟨⟨Z937,(R Z4094 u32 32),Z937,Z937⟩,Z1778,Z2487,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z4123,Z1032,Z1032⟩,Z1827,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3880,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 (R u25 Z1234 25) 57),(R u71 Z2002 71),(R u120 Z2893 120)⟩,⟨⟨(R Z601 u5 5),Z3959,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1511,Z2278,Z3276⟩,⟨⟨Z768,(R Z4038 u84 84),Z768,Z768⟩,(R u65 Z1673 65),Z2404,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1077 6),Z4150,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u53 Z1869 53),(R u120 Z2678 120)⟩,⟨⟨Z421,(R Z3904 u76 76),Z421,Z421⟩,(R (R Z1319 u89 89) u122 122),(R u120 Z2054 120),(R u120 Z2911 120)⟩,⟨⟨(R u6 Z641 6),(R Z3981 u84 84),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1533,Z2335,Z3321⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4057,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1721,Z2443,Z3540⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3778,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),(R u6 Z1920 6),(R u53 Z2759 53)⟩,⟨⟨(R Z471 u76 76),Z3920,(R Z471 u76 76),(R Z471 u76 76)⟩,(R Z1373 u123 123),(R (R Z2168 u105 105) u122 122),(R Z3104 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3997,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1583 u127 127),Z2358,Z3378⟩,⟨⟨(R Z894 u84 84),Z4079,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1749,Z2470,Z3579⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3854,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1156 71),(R u7 Z1962 7),(R u53 Z2818 53)⟩,⟨⟨(R Z522 u76 76),(R Z3943 u76 76),(R Z522 u76 76),(R Z522 u76 76)⟩,(R u25 Z1445 25),Z2250,(R u125 Z3194 125)⟩,⟨⟨(R u71 Z714 71),(R (R Z4019 u32 32) u76 76),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1627,Z2380,Z3433⟩,⟨⟨(R Z947 u84 84),(R Z4100 u32 32),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1786,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3658,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z973 u28 28) u52 52),Z4106,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1799,Z2580⟩,⟨⟨(R u71 Z308 71),Z3862,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1191,(R u7 Z1973 7),(R u63 Z2824 63)⟩,⟨⟨Z532,Z3948,Z532,Z532⟩,(R Z1475 u89 89),Z2257,(R u63 Z3220 63)⟩,⟨⟨(R u71 Z726 71),(R Z4024 u76 76),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1635,(R u63 Z2388 63),Z3441⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3713,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4130,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1837,Z2627⟩,⟨⟨Z368,Z3885,Z368,Z368⟩,(R u25 Z1275 25),Z2016,(R u120 Z2899 120)⟩,⟨⟨Z612,Z3964,Z612,Z612⟩,Z1517,(R (R Z2302 u41 41) u61 61),(R u120 Z3305 120)⟩,⟨⟨(R Z790 u76 76),(R Z4045 u84 84),(R Z790 u76 76),(R Z790 u76 76)⟩,Z1696,Z2415,Z3505⟩⟩,⟨⟨⟨Z161,Z3753,Z161,Z161⟩,(R u70 Z1095 70),Z1889,Z2687⟩,⟨⟨Z434,Z3909,Z434,Z434⟩,(R u25 Z1334 25),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3986,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u63 Z1552 63),Z2341,Z3331⟩,⟨⟨Z856,Z4065,Z856,Z856⟩,Z1730,(R Z2458 u44 44),Z3550⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3786,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1130 7),(R u70 Z1935 70),Z2771⟩,⟨⟨Z481,Z3925,Z481,Z481⟩,Z1414,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3158⟩,⟨⟨(R u7 Z688 7),Z4002,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1615,Z2366,Z3386⟩,⟨⟨Z903,Z4084,Z903,Z903⟩,Z1763,Z2476,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z977 u28 28) u52 52),Z4113,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3873,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 (R u25 Z1220 25) 57),(R u7 Z1978 7),(R u120 Z2886 120)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3952,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1491,Z2266,(R u63 (R (R Z3233 u59 59) u61 61) 63)⟩,⟨⟨(R u71 Z732 71),(R Z4030 u76 76),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1639,Z2393,Z3458⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3719,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1065 6),Z4137,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1848,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3897,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1306,Z2038,(R u120 Z2903 120)⟩,⟨⟨(R Z627 u69 69),Z3968,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1522,(R Z2324 u105 105),Z3309⟩,⟨⟨(R u25 (R u1 Z800 1) 25),(R Z4050 u32 32),(R u25 (R u1 Z800 1) 25),(R u25 (R u1 Z800 1) 25)⟩,Z1705,(R Z2431 u127 127),Z3512⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3758,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),(R (R Z1904 u69 69) u117 117),(R u53 Z2704 53)⟩,⟨⟨Z446,(R Z3913 u32 32),Z446,Z446⟩,Z1353,Z2154,Z3097⟩,⟨⟨(R u70 Z661 70),(R Z3990 u32 32),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1562,Z2346,Z3339⟩,⟨⟨Z866,Z4069,Z866,Z866⟩,Z1741,Z2462,Z3566⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3792,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1144 71),(R u70 Z1944 70),(R u120 Z2793 120)⟩,⟨⟨Z495,Z3933,Z495,Z495⟩,(R (R Z1427 u76 76) u84 84),Z2205,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨(R u7 Z697 7),Z4010,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1619,Z2371,Z3415⟩,⟨⟨Z916,(R Z4091 u32 32),Z916,Z916⟩,Z1774,Z2484,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1022 53),Z4117,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R (R Z1824 u44 44) u52 52),Z2594⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3877,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 (R u25 Z1229 25) 57),(R u71 Z1994 71),(R u120 Z2890 120)⟩,⟨⟨Z590,Z3956,Z590,Z590⟩,Z1508,(R Z2274 u76 76),(R u63 Z3265 63)⟩,⟨⟨Z752,(R (R Z4035 u32 32) u84 84),Z752,Z752⟩,(R u1 Z1653 1),(R u63 Z2398 63),Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1073 6),Z4144,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1852,(R u120 Z2674 120)⟩,⟨⟨(R u65 Z399 65),Z3901,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1316 u89 89),Z2048,(R u120 Z2908 120)⟩,⟨⟨Z633,Z3976,Z633,Z633⟩,Z1528,Z2332,Z3318⟩,⟨⟨(R u65 Z821 65),Z4054,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1716,Z2435,Z3519⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3763,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u7 Z1113 7),(R u6 Z1914 6),(R (R u53 (R Z2726 u49 49) 53) u61 61)⟩,⟨⟨Z466,Z3917,Z466,Z466⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2164 u105 105) u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3994,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1571,Z2355,Z3373⟩,⟨⟨Z880,Z4075,Z880,Z880⟩,Z1745,Z2466,Z3575⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3806,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1152 71),(R u70 Z1951 70),(R Z2804 u117 117)⟩,⟨⟨Z516,Z3940,Z516,Z516⟩,(R u25 Z1433 25),(R (R Z2220 u105 105) u123 123),(R u125 Z3186 125)⟩,⟨⟨(R u7 Z704 7),(R Z4016 u76 76),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1624,Z2377,Z3425⟩,⟨⟨Z939,(R Z4095 u32 32),Z939,Z939⟩,Z1780,Z2541,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3707,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1035,Z4124,Z1035,Z1035⟩,Z1828,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3881,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 (R u25 Z1235 25) 57),(R u71 Z2003 71),(R u120 Z2895 120)⟩,⟨⟨(R Z602 u5 5),Z3960,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1512,(R (R Z2297 u41 41) u61 61),(R u120 Z3301 120)⟩,⟨⟨Z775,(R Z4039 u84 84),Z775,Z775⟩,(R u65 Z1679 65),Z2409,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3743,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1086 70),Z4151,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1874 u5 5),(R u120 Z2679 120)⟩,⟨⟨Z424,(R Z3905 u84 84),Z424,Z424⟩,(R (R Z1320 u89 89) u122 122),Z2059,Z3052⟩,⟨⟨(R u6 Z642 6),(R Z3982 u84 84),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1534,Z2336,Z3323⟩,⟨⟨Z845,Z4060,Z845,Z845⟩,Z1722,Z2444,Z3545⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3780,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1122 7),(R u6 Z1921 6),(R u53 Z2760 53)⟩,⟨⟨Z474,Z3921,Z474,Z474⟩,(R (R Z1374 u89 89) u123 123),(R Z2169 u122 122),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u70 Z677 70),Z3998,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1584 u127 127),Z2359,Z3380⟩,⟨⟨(R Z895 u84 84),Z4080,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1751,Z2472,Z3591⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3858,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,(R u7 Z1965 7),(R u53 Z2819 53)⟩,⟨⟨(R Z524 u76 76),(R Z3944 u76 76),(R Z524 u76 76),(R Z524 u76 76)⟩,(R Z1452 u61 61),Z2251,Z3198⟩,⟨⟨(R u71 Z717 71),(R Z4020 u76 76),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1628,Z2381,Z3434⟩,⟨⟨(R Z949 u84 84),Z4102,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1789,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3660,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z974 u52 52),Z4107,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1800,Z2583⟩,⟨⟨(R u71 Z309 71),Z3863,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u120 Z1198 120),(R u7 Z1974 7),(R u120 Z2838 120)⟩,⟨⟨(R Z548 u28 28),Z3949,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1481,Z2260,(R u63 Z3221 63)⟩,⟨⟨(R u71 Z727 71),(R Z4025 u76 76),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1636,Z2389,Z3443⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3715,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4132,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1839,Z2630⟩,⟨⟨(R u1 Z370 1),Z3886,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u25 Z1277 25),Z2022,(R u120 Z2900 120)⟩,⟨⟨Z613,Z3965,Z613,Z613⟩,Z1518,(R u125 Z2305 125),Z3306⟩,⟨⟨(R Z791 u76 76),(R Z4046 u84 84),(R Z791 u76 76),(R Z791 u76 76)⟩,Z1698,Z2419,Z3508⟩⟩,⟨⟨⟨Z164,Z3754,Z164,Z164⟩,(R u70 Z1097 70),(R (R Z1901 u69 69) u117 117),(R u120 Z2690 120)⟩,⟨⟨Z437,Z3910,Z437,Z437⟩,(R u25 Z1336 25),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨(R u6 Z651 6),Z3987,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u63 Z1553 63),Z2342,Z3333⟩,⟨⟨Z858,Z4066,Z858,Z858⟩,Z1731,Z2459,Z3555⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3787,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1132,(R u70 Z1938 70),(R u120 Z2790 120)⟩,⟨⟨Z484,Z3926,Z484,Z484⟩,(R (R Z1422 u76 76) u84 84),(R (R Z2195 u44 44) u59 59),Z3172⟩,⟨⟨(R u7 Z691 7),Z4003,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1616,Z2367,Z3388⟩,⟨⟨Z905,Z4087,Z905,Z905⟩,Z1769,Z2479,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z4114,Z1004,Z1004⟩,(R Z1821 u44 44),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3874,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 (R u25 Z1223 25) 57),(R u71 Z1988 71),(R u120 Z2887 120)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z3953 u32 32),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1499,(R Z2271 u76 76),(R u63 (R (R Z3234 u59 59) u61 61) 63)⟩,⟨⟨Z735,(R Z4032 u84 84),Z735,Z735⟩,Z1640,(R u63 Z2394 63),Z3467⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3721,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1067 6),Z4138,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1849,(R Z2643 u113 113)⟩,⟨⟨(R u25 (R u1 Z382 1) 25),Z3898,(R u25 (R u1 Z382 1) 25),(R u25 (R u1 Z382 1) 25)⟩,Z1307,(R u120 Z2040 120),(R u120 Z2904 120)⟩,⟨⟨(R Z628 u69 69),Z3973,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1523,Z2329,(R u120 Z3310 120)⟩,⟨⟨(R u1 Z804 1),Z4051,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1707,(R Z2432 u127 127),Z3514⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3759,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),Z1905,(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩,⟨⟨Z453,(R Z3914 u32 32),Z453,Z453⟩,Z1354,Z2156,Z3098⟩,⟨⟨(R u70 Z664 70),Z3991,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1563,Z2348,Z3341⟩,⟨⟨Z870,Z4070,Z870,Z870⟩,Z1742,Z2463,Z3570⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3801,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1146 71),(R u70 Z1947 70),(R u120 Z2794 120)⟩,⟨⟨Z500,Z3934,Z500,Z500⟩,Z1428,Z2214,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R u7 Z700 7),Z4011,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1620,Z2372,Z3417⟩,⟨⟨Z924,(R Z4092 u32 32),Z924,Z924⟩,Z1775,Z2485,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1025 u5 5),Z4120,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1825 u44 44) u52 52),Z2613⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3878,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 (R u25 Z1231 25) 57),(R u71 Z1997 71),(R u120 Z2891 120)⟩,⟨⟨Z596,Z3957,Z596,Z596⟩,Z1509,(R Z2275 u76 76),(R u63 Z3267 63)⟩,⟨⟨(R Z760 u32 32),(R Z4036 u84 84),(R Z760 u32 32),(R Z760 u32 32)⟩,(R (R Z1661 u41 41) u49 49),(R u63 Z2399 63),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1074 6),Z4145,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u53 Z1860 53),Z2675⟩,⟨⟨(R u65 Z405 65),Z3902,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1317 u89 89) u122 122),(R u120 Z2049 120),(R u120 Z2909 120)⟩,⟨⟨(R u6 Z635 6),(R Z3979 u76 76),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1531,Z2333,Z3319⟩,⟨⟨(R u65 Z824 65),Z4055,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1718,Z2437,Z3521⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3775,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),(R u6 Z1915 6),Z2753⟩,⟨⟨(R Z468 u76 76),Z3918,(R Z468 u76 76),(R Z468 u76 76)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2166 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3995,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1572,Z2356,Z3375⟩,⟨⟨Z889,(R Z4077 u32 32),Z889,Z889⟩,Z1746,Z2467,Z3577⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3823,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1153 71),Z1952,Z2806⟩,⟨⟨Z519,Z3941,Z519,Z519⟩,(R u25 Z1439 25),(R Z2221 u123 123),(R u125 Z3192 125)⟩,⟨⟨(R u7 Z706 7),(R Z4017 u76 76),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1625,Z2378,Z3427⟩,⟨⟨Z942,(R Z4096 u32 32),Z942,Z942⟩,Z1783,Z2560,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3708,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1041,Z4125,Z1041,Z1041⟩,Z1830,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3882,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u25 Z1237 25),(R u71 Z2004 71),(R u120 Z2896 120)⟩,⟨⟨Z607,Z3961,Z607,Z607⟩,Z1513,(R (R Z2299 u41 41) u61 61),Z3302⟩,⟨⟨Z781,(R Z4040 u84 84),Z781,Z781⟩,(R (R Z1687 u105 105) u113 113),Z2410,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3745,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1089 70),Z4155,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1879,Z2681⟩,⟨⟨Z425,(R Z3906 u84 84),Z425,Z425⟩,(R Z1321 u122 122),Z2117,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3983,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u63 Z1547 63),Z2337,Z3324⟩,⟨⟨Z847,Z4061,Z847,Z847⟩,Z1724,Z2450,Z3546⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3782,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1124 7),(R u6 Z1923 6),(R u53 Z2761 53)⟩,⟨⟨Z477,Z3922,Z477,Z477⟩,Z1402,Z2170,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u70 Z679 70),Z3999,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1585 u127 127),Z2360,Z3382⟩,⟨⟨(R Z897 u84 84),Z4081,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1752,Z2473,Z3602⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3859,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,(R u7 Z1967 7),(R u63 (R u53 Z2820 53) 63)⟩,⟨⟨(R Z525 u76 76),(R Z3945 u84 84),(R Z525 u76 76),(R Z525 u76 76)⟩,(R u125 Z1458 125),Z2252,Z3204⟩,⟨⟨(R u71 Z720 71),(R Z4021 u76 76),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1630,Z2382,Z3436⟩,⟨⟨Z950,Z4103,Z950,Z950⟩,Z1794,(R (R Z2566 u49 49) u58 58),Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
