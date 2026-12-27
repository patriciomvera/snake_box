import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1835013) (lf 548883) (lf 548883)) (lf 8560118005452542083208) (lf 1630279) (lf 131407411994831)) (node (node (lf 1695879) (lf 1916945) (lf 1695879) (lf 1695879)) (lf 106114751783081) (lf 7449731147) (lf 140754602934462)) (node (node (lf 120407060603027) (lf 15704997946) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 139103322218701) (lf 3211553)) (node (lf 6644097059) (lf 69823216705567) (lf 7584161895) (lf 3440987))) (node (node (node (lf 303109) (lf 1245191) (lf 303109) (lf 303109)) (lf 1053937981860438178) (lf 128106595131529) (lf 13577312605488510992432)) (node (node (lf 3422773267) (lf 1835160) (lf 3422773267) (lf 3422773267)) (lf 3691405347) (lf 1513254010252525584) (lf 141304224555201)) (node (node (lf 6241624093) (lf 15436677222) (lf 6241624093) (lf 6241624093)) (lf 104466222637226) (lf 140202833862863) (lf 3260715)) (node (lf 95119098552483) (lf 140200551866543) (lf 1080992019110232232) (lf 3342703))) (node (node (node (lf 110512261243017) (lf 1835143) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 120410416439491) (lf 811059)) (node (node (lf 810733705035423876) (lf 131952670539816) (lf 810733705035423876) (lf 810733705035423876)) (lf 1499191) (lf 186923151294484) (lf 3326211)) (node (node (lf 6375612447) (lf 2031840) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 9445746397716005126304) (lf 3178809)) (node (lf 88859811084653856798556166) (lf 106115691421873) (lf 68727060930605) (lf 3375485))) (node (node (node (lf 1417349) (lf 11275477032) (lf 1417349) (lf 1417349)) (lf 12819226795) (lf 14027432139) (lf 1711436585126035516)) (node (node (lf 828746454143238280) (lf 102266795671606) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953542185) (lf 999920078253801626) (lf 3293453)) (node (node (lf 8191210140627843104918) (lf 17047683198) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 1603340847951675428) (lf 3457347)) (node (lf 1384489) (lf 9445602263833815416992) (lf 62129856897071) (lf 1187973)))) (node (node (node (node (lf 1335429) (lf 1916933) (lf 1335429) (lf 1335429)) (lf 32438747504683) (lf 127007083520195) (lf 140203773452495)) (node (node (lf 927837191354318982) (lf 2031761) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 14027448523) (lf 141304359002337)) (node (node (lf 120409073901723) (lf 139650460008506) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 1135030266232406172) (lf 3309861)) (node (lf 11476967587) (lf 106115691405495) (lf 136905372803303) (lf 3375461))) (node (node (node (lf 1351813) (lf 12080021511) (lf 1351813) (lf 1351813)) (lf 3288703013) (lf 1044945627757707400) (lf 141303419363561)) (node (node (lf 10403111059) (lf 2031768) (lf 10403111059) (lf 10403111059)) (lf 92484965266054652776169490) (lf 132506252353743) (lf 141303419248833)) (node (node (lf 14832345243) (lf 16913072252) (lf 14832345243) (lf 14832345243)) (lf 104466155389082) (lf 1008928926708908190) (lf 3227955)) (node (lf 774711505958748292) (lf 7084410014100092207262) (lf 130307900137643) (lf 3457393))) (node (node (node (lf 237585) (lf 1917063) (lf 237585) (lf 237585)) (lf 3288719403) (lf 981897982156300482) (lf 2072757)) (node (node (lf 87421443301523) (lf 100067638165556) (lf 87421443301523) (lf 87421443301523)) (lf 11437233557518980268054) (lf 188022797156374) (lf 3482023)) (node (node (lf 4228112407) (lf 131956831289446) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 811075) (lf 3522875)) (node (lf 127004935774371) (lf 106115691323553) (lf 132507057873101) (lf 3473789))) (node (node (node (lf 918828892453732484) (lf 12215001142) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040583343) (lf 14027432133) (lf 1153060608667254972)) (node (node (lf 50029859676187) (lf 15033876534) (lf 50029859676187) (lf 50029859676187)) (lf 101717107974297) (lf 122060489179290) (lf 3244303)) (node (lf 106113677910169) (lf 9298023808193998979228) (lf 13208337187768711561254) (lf 3490125)) (node (lf 89462576903014139050622984) (lf 13356277955) (lf 69826438291503) (lf 11275378728)))) (node (node (node (node (lf 1597575) (lf 2031621) (lf 1597575) (lf 1597575)) (lf 102815948431523) (lf 1035937878814244998) (lf 8855513644349823500462)) (node (node (lf 663569) (lf 17046839422) (lf 663569) (lf 663569)) (lf 8855234388183685070992) (lf 13893198023) (lf 141304358969537)) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 6376087583) (lf 3309863)) (node (lf 29139809902627) (lf 106115691372719) (lf 136904835915945) (lf 3506533))) (node (node (node (lf 319495) (lf 12482723847) (lf 319495) (lf 319495)) (lf 11879686315) (lf 1486230763086635074) (lf 132506789224625)) (node (node (lf 3556941843) (lf 100066832859176) (lf 3556941843) (lf 3556941843)) (lf 29140480991253) (lf 132506252353737) (lf 9482761497348356702400)) (node (node (lf 12684861589) (lf 15705260122) (lf 12684861589) (lf 12684861589)) (lf 35738222026781) (lf 141302345490641) (lf 3473717)) (node (lf 1368103) (lf 1581121) (lf 1071986469458493610) (lf 3424627))) (node (node (node (lf 368669) (lf 2031751) (lf 368669) (lf 368669)) (lf 7449468971) (lf 6241755211) (lf 16712016057)) (node (node (lf 711652314142883974) (lf 119858847760436) (lf 711652314142883974) (lf 711652314142883974)) (lf 104465954168982) (lf 1558297154291458074) (lf 3178761)) (node (node (lf 12819112095) (lf 16108044400) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 7047241765) (lf 3375425)) (node (lf 100617059360931) (lf 141300197728433) (lf 139104396091565) (lf 3408255))) (node (node (node (lf 385055) (lf 12886089792) (lf 385055) (lf 385055)) (lf 62125695688745) (lf 15906480325) (lf 210015244501054)) (node (node (lf 50031738740763) (lf 16644489270) (lf 50031738740763) (lf 50031738740763)) (lf 101717107875993) (lf 6241869853) (lf 3358995)) (node (lf 123705863938201) (lf 69823350956091) (lf 128108608413863) (lf 3342673)) (node (lf 89464347826477860678582280) (lf 1613893) (lf 132507192090831) (lf 12214902838)))) (node (node (node (node (lf 873787397950718084) (lf 17046683653) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361715875) (lf 110514274869385) (lf 1974385)) (node (node (lf 1712273) (lf 12483493946) (lf 1712273) (lf 1712273)) (lf 3959857203) (lf 16040714439) (lf 141304224751841)) (node (node (lf 4093911069) (lf 138551351017536) (lf 4093911069) (lf 4093911069)) (lf 11584834533905444192282) (lf 8523603999) (lf 3522857)) (node (lf 3020234789) (lf 140200686117023) (lf 132506789159081) (lf 3424615))) (node (node (node (lf 1368199) (lf 1638407) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 129206509478091) (lf 8892402629997261095088)) (node (node (lf 99516071190675) (lf 119858042454056) (lf 99516071190675) (lf 99516071190675)) (lf 11363464594523139899412) (lf 761925) (lf 3219847)) (node (node (lf 1302559) (lf 139652607492186) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 141302345474209) (lf 3424567)) (node (lf 56628540153895) (lf 11806208975238779568160) (lf 8389533805) (lf 3252619))) (node (node (node (lf 1286289) (lf 17046757502) (lf 1286289) (lf 1286289)) (lf 11879702695) (lf 6241755205) (lf 208915598770268)) (node (node (lf 101715631349897) (lf 131953475846196) (lf 101715631349897) (lf 101715631349897)) (lf 1515577) (lf 122610379350171) (lf 3178765)) (node (node (lf 14966579355) (lf 16644964464) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 1603340847951921220) (lf 3522881)) (node (lf 6715398561535624495238) (lf 9445602264933595545776) (lf 1135039063399170220) (lf 1089543))) (node (node (node (lf 1433745) (lf 1835025) (lf 1433745) (lf 1433745)) (lf 62126769446953) (lf 5436465223) (lf 141304358756543)) (node (node (lf 10404369013426501156891) (lf 13423296570) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115288703129) (lf 139103322218715) (lf 3195163)) (node (lf 8264866511433774596240) (lf 69823350956079) (lf 1071984270166769830) (lf 3473751)) (node (lf 101716705222793) (lf 918844288368394372) (lf 132507192058031) (lf 12885991488))))) (node (node (node (node (node (lf 548899) (lf 1835141) (lf 548899) (lf 548899)) (lf 8560118009301034123400) (lf 6912794691) (lf 131407411994799)) (node (node (lf 1433759) (lf 16107044881) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 6375989319) (lf 1153061708313116862)) (node (node (lf 120409073885339) (lf 131953878499386) (lf 120409073885339) (lf 120409073885339)) (lf 106115288604825) (lf 139103322218653) (lf 3178789)) (node (lf 3422904355) (lf 69823216672815) (lf 7047274537) (lf 3490139))) (node (node (node (lf 565253) (lf 1245319) (lf 565253) (lf 565253)) (lf 1417261) (lf 1044949476249747652) (lf 13577312605488242360368)) (node (node (lf 10109040946669330530323) (lf 15436284006) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3691405331) (lf 123709085573325) (lf 141303956250849)) (node (node (lf 10805813403) (lf 1917128) (lf 10805813403) (lf 10805813403)) (lf 104466222637210) (lf 140202833862815) (lf 3309867)) (node (lf 99517145063587) (lf 140200551866527) (lf 1117020816129196200) (lf 3375473))) (node (node (node (lf 6198790635083801870468) (lf 15435874311) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906349229) (lf 129206509461699) (lf 24831082546)) (node (node (lf 1237015) (lf 16644374568) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 778311) (lf 3350935)) (node (node (lf 2080595991) (lf 16913268860) (lf 2080595991) (lf 2080595991)) (lf 68723839311925) (lf 1153045214564843680) (lf 3359035)) (node (lf 88859811120685952352403462) (lf 106115691389105) (lf 8389501005) (lf 3391869))) (node (node (node (lf 1417373) (lf 12080021521) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 13758980293) (lf 17249050845)) (node (node (lf 828750302635278472) (lf 105565330604086) (lf 828750302635278472) (lf 828750302635278472)) (lf 1405154423445291048) (lf 122060556427418) (lf 3326221)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 1892455) (lf 3162443)) (node (lf 26940786663461) (lf 1597507) (lf 69826572574799) (lf 1245189)))) (node (node (node (node (lf 1597573) (lf 1917061) (lf 1597573) (lf 1597573)) (lf 1342097980676988962) (lf 127007486189767) (lf 140203773452463)) (node (node (lf 139273) (lf 16912449553) (lf 139273) (lf 139273)) (lf 132504104607917) (lf 14027448519) (lf 141304359002305)) (node (node (lf 120409073868947) (lf 13423345728) (lf 120409073868947) (lf 120409073868947)) (lf 7084382990303170461848) (lf 1826911) (lf 3162407)) (node (lf 11476983971) (lf 106115691405487) (lf 132506789404873) (lf 3391845))) (node (node (node (lf 1613957) (lf 12080701492) (lf 1613957) (lf 1613957)) (lf 4094042157) (lf 1044949476249747592) (lf 141303419347177)) (node (node (lf 84672462880915) (lf 16912679036) (lf 84672462880915) (lf 84672462880915)) (lf 1482805) (lf 123709085556937) (lf 9482770506747171700928)) (node (node (lf 10805813397) (lf 17047289982) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 1144037465621381278) (lf 3375413)) (node (lf 810740302977712260) (lf 9371810785588751483038) (lf 131407411765419) (lf 3482023))) (node (node (node (lf 368657) (lf 16107044871) (lf 368657) (lf 368657)) (lf 3288719399) (lf 1053955576194228418) (lf 16913465524)) (node (node (lf 100615582834835) (lf 102266661453876) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579116744491030) (lf 1794139) (lf 3514795)) (node (node (lf 6375596055) (lf 16644882534) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 811043) (lf 3178813)) (node (lf 100617059377319) (lf 106115557171377) (lf 132507057873069) (lf 3539325))) (node (node (node (lf 253969) (lf 12482723857) (lf 253969) (lf 253969)) (lf 8781505959783715651750) (lf 14832771277) (lf 2089087)) (node (node (lf 32437539397651) (lf 126456051843126) (lf 32437539397651) (lf 32437539397651)) (lf 106115288719529) (lf 1810525) (lf 3260687)) (node (lf 123705863954585) (lf 1564735) (lf 13208364209916567142438) (lf 3178833)) (node (lf 89464347826477860678582308) (lf 13624713411) (lf 13503521126143398363182) (lf 12080021509)))) (node (node (node (node (lf 1335443) (lf 2031749) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 1035941177416278150) (lf 9372026984762365821102)) (node (node (lf 1187977) (lf 11275534376) (lf 1187977) (lf 1187977)) (lf 8855301943827497320592) (lf 14966972619) (lf 141304358904033)) (node (node (lf 2214830107) (lf 15705047104) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 69825364451407) (lf 3408169)) (node (lf 2751766563) (lf 106115691372703) (lf 128108608430249) (lf 3539301))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (lf 11611234469) (lf 1486237360290627659) (lf 141303419117745)) (node (node (lf 3557007381) (lf 102265856147496) (lf 3557007381) (lf 3557007381)) (lf 11363464596172608782372) (lf 8265082710607389065360) (lf 3162371)) (node (node (lf 14832345237) (lf 131956025983066) (lf 14832345237) (lf 14832345237)) (lf 68723839311931) (lf 123710025113761) (lf 3522869)) (node (lf 30239321546787) (lf 35738356260913) (lf 129758144315562) (lf 3473779))) (node (node (node (lf 630813) (lf 16912449543) (lf 630813) (lf 630813)) (lf 7449468967) (lf 7315497035) (lf 141303956185273)) (node (node (lf 819742003801809030) (lf 15033860148) (lf 819742003801809030) (lf 819742003801809030)) (lf 101167352037526) (lf 1558296054712582170) (lf 3211529)) (node (node (lf 14966595743) (lf 2031850) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 7315677221) (lf 3408193)) (node (lf 127005338427555) (lf 106115288670369) (lf 1135039063399416012) (lf 3441023))) (node (node (node (lf 647215) (lf 1638417) (lf 647215) (lf 647215)) (lf 62126769446959) (lf 15906611405) (lf 1720444884026638398)) (node (node (lf 50031738707987) (lf 138550679928886) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297257) (lf 8389369933) (lf 3522835)) (node (lf 123708011454621) (lf 35738356211759) (lf 131407143297191) (lf 3424597)) (node (lf 89464347826477860678565896) (lf 565315) (lf 132507192090799) (lf 12482723845)))) (node (node (node (node (lf 1089541) (lf 17046741118) (lf 1089541) (lf 1089541)) (lf 129205167055019) (lf 128107132035271) (lf 62129856946225)) (node (node (lf 1204243) (lf 12886147136) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 16040845519) (lf 141304224751809)) (node (node (lf 6241394717) (lf 139650862661696) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 123710025195727) (lf 3162411)) (node (lf 3557105701) (lf 105015911309487) (lf 136904835670185) (lf 3457383))) (node (node (node (lf 1630343) (lf 1638535) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 120410282221763) (lf 9445818464107209818288)) (node (node (lf 99516339658901) (lf 15033761832) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608667668) (lf 761877) (lf 3227907)) (node (node (lf 2214846491) (lf 15436873830) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 1153045214564942032) (lf 3473719)) (node (lf 56628540137507) (lf 11806208975238779502624) (lf 7584194637) (lf 3449251))) (node (node (node (lf 1417361) (lf 1245201) (lf 1417361) (lf 1417361)) (lf 12819243183) (lf 7315497029) (lf 208915598770236)) (node (node (lf 6789122479188201341064) (lf 16644472884) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558581) (lf 121510733373595) (lf 3195149)) (node (node (lf 12819095703) (lf 138554572243056) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 1603340847951921188) (lf 3547567)) (node (lf 8486285992611741450374) (lf 9445602264933595545760) (lf 1957999) (lf 1106053))) (node (node (node (lf 1695889) (lf 1835153) (lf 1695889) (lf 1695889)) (lf 91880723694654925561987088) (lf 6376005711) (lf 140203773386943)) (node (node (lf 102815008792731) (lf 119859250413626) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184565) (lf 123709890977949) (lf 3244315)) (node (lf 8265006124671624773776) (lf 69823350956063) (lf 127558852591782) (lf 3490135)) (node (lf 128104984289417) (lf 109964384813188) (lf 140203907735759) (lf 1638405))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874309) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 6912860231) (lf 140203773485263)) (node (node (lf 1695903) (lf 16107315312) (lf 1695903) (lf 1695903)) (lf 132504104607919) (lf 7449731143) (lf 140203706269886)) (node (node (lf 102815008776339) (lf 16644522042) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184553) (lf 1008927827197264028) (lf 3195173)) (node (lf 6644129827) (lf 69823216672799) (lf 62129454243881) (lf 3318163))) (node (node (node (lf 1122437) (lf 11274616839) (lf 1122437) (lf 1122437)) (lf 3020251173) (lf 936859236700815496) (lf 13577312604388730732592)) (node (node (lf 10134659219) (lf 1917080) (lf 10134659219) (lf 10134659219)) (lf 3959840803) (lf 123709085573321) (lf 141303956250817)) (node (node (lf 10537361557) (lf 16107765872) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 140202699612367) (lf 3178801)) (node (lf 99517413531813) (lf 140200551833775) (lf 1117024664621220008) (lf 3408241))) (node (node (node (lf 7379382255801213173892) (lf 15436144742) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488486564) (lf 129207314800843) (lf 2072825)) (node (node (lf 3691175955) (lf 138549740404776) (lf 3691175955) (lf 3691175955)) (lf 11437260579666835947558) (lf 778263) (lf 3416479)) (node (node (lf 4228112411) (lf 17047486590) (lf 4228112411) (lf 4228112411)) (lf 68723839311917) (lf 1153045214430625952) (lf 3391803)) (node (lf 96218610196643) (lf 106115691389089) (lf 8389500973) (lf 3416479))) (node (node (node (lf 1679517) (lf 12080783412) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 14832738507) (lf 16980484317)) (node (node (lf 828750302635262088) (lf 13423263798) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115288719541) (lf 999920078253801626) (lf 3162383)) (node (lf 1297054836638056464) (lf 139101174472861) (lf 13208364209916567371846) (lf 3195211)) (node (lf 31338833174565) (lf 6644392003) (lf 69826572574767) (lf 1245317)))) (node (node (node (node (lf 1204359) (lf 16107044869) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 127007486173379) (lf 9372026984762366017742)) (node (node (lf 270353) (lf 16912621692) (lf 270353) (lf 270353)) (lf 132504104607913) (lf 14966989007) (lf 141304358969585)) (node (node (lf 837756402579759250) (lf 119859653066816) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 6376087631) (lf 3211559)) (node (lf 93469629776035) (lf 106115691405471) (lf 132506789404841) (lf 3424613))) (node (node (node (lf 73735) (lf 12214255623) (lf 73735) (lf 73735)) (lf 7315267629) (lf 1044949476249731208) (lf 132507057856689)) (node (node (lf 1220629) (lf 17046896766) (lf 1220629) (lf 1220629)) (lf 31339638579237) (lf 132505178579145) (lf 9482770506746634698944)) (node (node (lf 12684894365) (lf 15034171482) (lf 12684894365) (lf 12684894365)) (lf 35738222026805) (lf 1144036915530023070) (lf 3391797)) (node (lf 810742502000967812) (lf 9371810785588483047582) (lf 130857723322570) (lf 3359091))) (node (node (node (lf 630801) (lf 16107233392) (lf 630801) (lf 630801)) (lf 7449485359) (lf 1679437) (lf 17249018089)) (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 52233044189211) (lf 3547567)) (node (node (lf 10805829787) (lf 138553901154406) (lf 10805829787) (lf 10805829787)) (lf 95509714830349899919622172) (lf 6913024067) (lf 3277119)) (node (lf 127005338443943) (lf 141300197728441) (lf 139104127639757) (lf 3359103))) (node (node (node (lf 385041) (lf 12483436602) (lf 385041) (lf 385041)) (lf 1450033) (lf 15906513101) (lf 210015244632158)) (node (node (lf 50031738724379) (lf 15704965174) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719513) (lf 6241869901) (lf 3293455)) (node (lf 123708011454623) (lf 35738356244535) (lf 131407277777095) (lf 3211601)) (node (lf 89464347790445215167578120) (lf 13624729795) (lf 132507192090855) (lf 12080685108)))) (node (node (node (node (lf 1597587) (lf 16912449541) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 1035941177349128326) (lf 9372026984762097385646)) (node (node (lf 1319057) (lf 12080840756) (lf 1319057) (lf 1319057)) (lf 8855301943827497287824) (lf 16040714443) (lf 141304358772929)) (node (node (lf 1946378261) (lf 131954281152576) (lf 1946378261) (lf 1946378261)) (lf 11584834534455803985946) (lf 69825364451359) (lf 3424553)) (node (lf 3557072931) (lf 140200686117047) (lf 136905372803273) (lf 3359079))) (node (node (node (lf 1122439) (lf 12885426183) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 1486237360290619458) (lf 9445818464107210014928)) (node (node (lf 10182836931262867980292) (lf 105564391079976) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11363464596172608782356) (lf 8855378520966094717072) (lf 3187075)) (node (node (lf 14832607389) (lf 16644784218) (lf 14832607389) (lf 14832607389)) (lf 33539064504365) (lf 141302345474257) (lf 3359031)) (node (lf 30239724216359) (lf 96716463925156082222497824) (lf 130857655943338) (lf 3506547))) (node (node (node (lf 630829) (lf 16912539772) (lf 630829) (lf 630829)) (lf 7449600047) (lf 5436448837) (lf 140754200363192)) (node (node (lf 819742003734659206) (lf 126455917625396) (lf 819742003734659206) (lf 819742003734659206)) (lf 855785096552431766) (lf 1558297154224209946) (lf 3227913)) (node (node (lf 10671579287) (lf 16913350780) (lf 10671579287) (lf 10671579287)) (lf 139101174472891) (lf 6644342821) (lf 3440961)) (node (lf 127005875298467) (lf 141300197630113) (lf 1135039063399415980) (lf 3473791))) (node (node (node (lf 9961593105864873607174) (lf 1638545) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672361) (lf 8707854109071898132676) (lf 1720444884026638398)) (node (node (lf 10404224882845128286226) (lf 139650191573046) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297241) (lf 8389369885) (lf 3277077)) (node (lf 123708011454617) (lf 35738356211743) (lf 130857454854342) (lf 3359063)) (node (lf 101716168335525) (lf 630853) (lf 140203907735783) (lf 12483338298)))) (node (node (node (node (lf 73733) (lf 139271) (lf 73733) (lf 73733)) (lf 129205167022243) (lf 114912455614601) (lf 62129856913457)) (node (node (lf 1812111379) (lf 1638552) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 8781650092566125297862) (lf 141304224686305)) (node (node (lf 4093878293) (lf 14631370842) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 140202833862875) (lf 3195179)) (node (lf 3557138469) (lf 105015911309471) (lf 1117024664621465800) (lf 3285391))) (node (node (node (lf 1122313) (lf 14630469639) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 129206375243971) (lf 9445818464106941382832)) (node (node (lf 702645114753925252) (lf 126455112319016) (lf 702645114753925252) (lf 702645114753925252)) (lf 12148056213) (lf 565269) (lf 3285391)) (node (node (lf 2214846487) (lf 1917152) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 1013431976714698912) (lf 3506487)) (node (lf 56628540203047) (lf 11806208975238511067168) (lf 7584194605) (lf 3187075))) (node (node (node (lf 1679505) (lf 1245329) (lf 1679505) (lf 1679505)) (lf 16040468655) (lf 7315628109) (lf 208915598639164)) (node (node (lf 720660063086346376) (lf 138550545711156) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813353) (lf 122610245001371) (lf 3244301)) (node (node (lf 14966579351) (lf 139654083887216) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 1603338648525766692) (lf 3391811)) (node (lf 8486322024707362447494) (lf 9445602264933595480224) (lf 69826572574823) (lf 139269))) (node (node (node (lf 1302663) (lf 15435874321) (lf 1302663) (lf 1302663)) (lf 91882494649641645491191824) (lf 7449747535) (lf 140754603065566)) (node (node (lf 120407194837147) (lf 15033909306) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 139103053766861) (lf 3277083)) (node (lf 2617548835) (lf 69823216705591) (lf 130857387475110) (lf 3359067)) (node (lf 6789194545579406164104) (lf 112163408068740) (lf 140203907735727) (lf 1638533))))) (node (node (node (node (node (lf 1204357) (lf 15436128358) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 113812943986883) (lf 140203773485231)) (node (node (lf 1695919) (lf 2031633) (lf 1695919) (lf 1695919)) (lf 106114751766697) (lf 7449862223) (lf 141304359002361)) (node (node (lf 120407194820755) (lf 138550948364346) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184537) (lf 1135028616763637916) (lf 3227941)) (node (lf 11208532131) (lf 96114251527134608856825886) (lf 7584161833) (lf 3514795))) (node (node (node (lf 1220741) (lf 11275395112) (lf 1220741) (lf 1220741)) (lf 7315234859) (lf 8560226109437932765320) (lf 132507192107241)) (node (node (lf 10403094675) (lf 16107372656) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 132505178595529) (lf 141303956119745)) (node (node (lf 12684861595) (lf 2031816) (lf 12684861595) (lf 12684861595)) (lf 103366643761306) (lf 140202699612319) (lf 3211569)) (node (lf 6641602578041397330052) (lf 140200551833759) (lf 131407546245323) (lf 3441009))) (node (node (node (lf 7379454313395251101828) (lf 1916935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 129207314768067) (lf 2039989)) (node (node (lf 3691241495) (lf 139649252048936) (lf 3691241495) (lf 3691241495)) (lf 11437260579666835947542) (lf 581655) (lf 3449251)) (node (node (lf 6375596059) (lf 15705358438) (lf 6375596059) (lf 6375596059)) (lf 68723839311901) (lf 843875) (lf 3440955)) (node (lf 100616656707747) (lf 141300197744825) (lf 139104396091627) (lf 3441021))) (node (node (node (lf 1679533) (lf 12214255633) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 15906480331) (lf 16980353213)) (node (node (lf 1269787) (lf 119858981978166) (lf 1269787) (lf 1269787)) (lf 101717107974313) (lf 120960977551514) (lf 3211535)) (node (lf 88521357631641) (lf 9298010295745849426076) (lf 13208364209916567371814) (lf 3342667)) (node (lf 31339370061863) (lf 11880144576919061954627) (lf 69826438291535) (lf 11274616837)))) (node (node (node (node (lf 1335431) (lf 16107217008) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 927851487757353094) (lf 9372026984762366017710)) (node (node (lf 401425) (lf 17046683665) (lf 401425) (lf 401425)) (lf 7084346957107568115856) (lf 16040730831) (lf 141304358969569)) (node (node (lf 981871590655615122) (lf 15033958464) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576115739) (lf 8523604059) (lf 3227943)) (node (lf 1351717) (lf 140200686117051) (lf 136904835915977) (lf 3457381))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (lf 4094009381) (lf 1663051) (lf 141303419314385)) (node (node (lf 1946329107) (lf 98967321215016) (lf 1946329107) (lf 1946329107)) (lf 33538661834789) (lf 132506252353741) (lf 9482770504547611443392)) (node (node (lf 14832378013) (lf 126458467762266) (lf 14832378013) (lf 14832378013)) (lf 35738222026797) (lf 141302345490653) (lf 3424565)) (node (lf 810742502202318980) (lf 9371806279240076607646) (lf 130857723322538) (lf 3391859))) (node (node (node (lf 368645) (lf 2031623) (lf 368645) (lf 368645)) (lf 4228243499) (lf 5167996997) (lf 17249018041)) (node (node (lf 100615985488019) (lf 13423247412) (lf 100615985488019) (lf 100615985488019)) (lf 104465954168998) (lf 1558297154291458122) (lf 3383707)) (node (node (lf 10805829783) (lf 139653412798566) (lf 10805829783) (lf 10805829783)) (lf 106115557187765) (lf 6913024035) (lf 3350935)) (node (lf 127005875314855) (lf 106115557105825) (lf 139104127639725) (lf 3383707))) (node (node (node (lf 647185) (lf 12885426193) (lf 647185) (lf 647185)) (lf 35737416622121) (lf 14832738501) (lf 210015244632126)) (node (node (lf 32437673615379) (lf 131953610063926) (lf 32437673615379) (lf 32437673615379)) (lf 136902151184567) (lf 8389369947) (lf 3326223)) (node (lf 106113677893785) (lf 35738356244527) (lf 131407277777063) (lf 3244369)) (node (lf 89464347826474012186542088) (lf 111063963566275) (lf 140203907735787) (lf 12214255621)))) (node (node (node (node (lf 1597603) (lf 16912523388) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 128106595147973) (lf 9372022478413690945710)) (node (node (lf 1450129) (lf 12215058486) (lf 1450129) (lf 1450129)) (lf 3691421747) (lf 14966972615) (lf 141304224751857)) (node (node (lf 4093878299) (lf 16644571200) (lf 4093878299) (lf 4093878299)) (lf 11584825526706189451290) (lf 8523604047) (lf 3457321)) (node (lf 29140078370853) (lf 140200686117039) (lf 136905372803241) (lf 3408231))) (node (node (node (lf 1237127) (lf 12886007872) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 120410416455883) (lf 9445818464107210014896)) (node (node (lf 86321931657363) (lf 13423149096) (lf 86321931657363) (lf 86321931657363)) (lf 11363446580124630417428) (lf 8855446076609906966672) (lf 3195139)) (node (node (lf 8117414157133615939732) (lf 138553095848026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 123709890896033) (lf 3408183)) (node (lf 56628003282983) (lf 11806208975238779568176) (lf 1941613) (lf 3539315))) (node (node (node (lf 9887797121271134814212) (lf 17046683655) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702699) (lf 7315529805) (lf 2072701)) (node (node (lf 88520954929301) (lf 15704948788) (lf 88520954929301) (lf 88520954929301)) (lf 104465886920854) (lf 122610379350219) (lf 3293449)) (node (node (lf 12819095707) (lf 17047568510) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 7315726373) (lf 3473729)) (node (lf 127005875364007) (lf 7121298999747529801888) (lf 1135037413930401964) (lf 3539327))) (node (node (node (lf 1302673) (lf 14630469649) (lf 1302673) (lf 1302673)) (lf 62126769446957) (lf 1695823) (lf 141304358887615)) (node (node (lf 10404368998033204142098) (lf 105565599039546) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288703145) (lf 123709890977997) (lf 3162395)) (node (lf 7084274890716363292816) (lf 69823350956087) (lf 130857454854310) (lf 3424599)) (node (lf 128105521160359) (lf 112713432342723) (lf 132507192058063) (lf 12885426181)))) (node (node (node (node (lf 172037) (lf 1187975) (lf 172037) (lf 172037)) (lf 837765199746654370) (lf 128107132035269) (lf 13577312605488510992464)) (node (node (lf 1812127763) (lf 14630977626) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 1712209) (lf 141304224686273)) (node (node (lf 6241361941) (lf 1835208) (lf 6241361941) (lf 6241361941)) (lf 105015911211163) (lf 123710025195679) (lf 3244331)) (node (lf 88253503491431971867082756) (lf 140200551866551) (lf 1117024664621465768) (lf 3309935))) (node (node (node (lf 1188959098322862084) (lf 1835015) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12684992677) (lf 129207314784459) (lf 9445818463007429755056)) (node (node (lf 810733704834072708) (lf 15704850472) (lf 810733704834072708) (lf 810733704834072708)) (lf 846777897163456660) (lf 6241689621) (lf 3293443)) (node (node (lf 4228128799) (lf 16107962480) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 1153045214564941984) (lf 3522871)) (node (lf 88858040197222780681601030) (lf 11806208974138999439392) (lf 68727060930637) (lf 3219847))) (node (node (node (lf 1286277) (lf 11274616849) (lf 1286277) (lf 1286277)) (lf 11745452199) (lf 100344827939109294114947140) (lf 1711436585126035516)) (node (node (lf 828750302635278484) (lf 139650057355316) (lf 828750302635278484) (lf 828750302635278484)) (lf 35737953558569) (lf 122060556427466) (lf 3260685)) (node (node (lf 14966841503) (lf 16913465468) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 1603340847549022244) (lf 3424579)) (node (lf 8486322024707295297670) (lf 9445602264933327044768) (lf 62129856897103) (lf 1089553))) (node (node (node (lf 1433735) (lf 15436226662) (lf 1433735) (lf 1433735)) (lf 106114751783085) (lf 5302214727) (lf 140754603065534)) (node (node (lf 102814874558611) (lf 126456320278586) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 139103053766813) (lf 3178785)) (node (lf 2885984291) (lf 69823216705583) (lf 1908841) (lf 3391835)) (node (lf 8560081976655523119240) (lf 112163609419908) (lf 140203773485287) (lf 14630469637))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21d2527c96b0ab51e363dd878c949b0a5c50c82db149928f62dc89fd147a1962526c7c70e720b1a39fc75b0e7d292e2ff867c9493176c2d74a478faa188c3d4c7ab0f51291634e854294870dc43374a41858e269c16246e98dd201d23acc01502161d6251fc3390cb928f64db87c0947719740cd87cb0e660aca3e6c7cd0f9e1e8a51cc6150b5928de30d865c946b186c3364a33852e0aca50ac19b13691cd650a87349463176c3364a2f83c61882516c5b70ab128ae0dc8566939706e4321856713961eba436c3771426207e16287d30e731eec39c477b8fa61cf63dd87988d970adc25e855c80b7222402d8095012601643f0864710ba037405f80150d960264049805d0fc20ff421688748d970264049807b103e01743f083fd10ea163c20a842480b721ec444850b0a5e28ac42e8865012a024c02c87e100b6032c17a80bf01c9016e0618099012a024c03b881f00ba1f8443480d5052e004c00a80a50152039416c8309060e2184438805b0e7a1b2c3bd84c9080221d41fe842480b701e402d82c9058e06e41b5837706da21fc448886d0cfe0ca42ff82209457191c4444a29885621d2513c2790c4128962ed85649447176c33e4a2183aa15f23acc44b09d11b363668758943f112c273496b92d61e324cdc2e507c11ade3df86b68d731ae41f9899a931f263c03a4a1d852e0b1a50dc32d07711b6636c80568d6b073c4e446b38d6a1aca50cc3430cb9285e03a85eb0dda1e143cf47638f7a1d8a507c3eb08c60ff24f3c547129617b44a949e3856e0ae416c832b07c127460e78202938b0d944e249cf8bf2074c2bb49c985d60b3a4ccc1730a0614fa40cc67d0d020e644d647f788e601a428185d68fdf11bc1fe47e38bf218f23cac14f02b60f723c7c4ff13311cb61ca86808e430c0c0ba80e28d9f102c2ba46c58c7e097431a44c786ee19ba161c81105861b14364857f05b2030c323872d0fd61e243678795098e1fec2cd858f0fce201416e85470fde15a40d882d28d930b6432a46c5858620444f386c50fee1a9c40046c78c361962362c2d901860b6c17087ef0fce191416882d3102a0dac0e7880510021a8c347880d103225dc4e8861b93821f02161c81105861f8c32387eb0c36030c36287f70caa008432288150e5a1e3c36487310d8e1c82396c645102a15fc011802113911b1e4dc82970fe627dc3f746c58c3619542bf80230042007c32288150686273c15d461b8042007c17a830706121fbc3fb87e7052e0adc39686c50e26186c010801f056e1cbc36387c70e561b3c3d68645102a200432185470ff620244f18804941717bc4d549e3868625dc32d880d0b6e12c42f68634939f1cc4364878f1393283c2b085b91019186e010801d0afe278a161c8110c8e1fac06182c310021a9c34c86a30d1e1fdc40a880d1032186c1b58a0a8587191c3f587e30042007c17a83070612194c3f787f70fce0a5c15b872b0e5a1b3c36287cd0e261d4c161881906ee273c33781b10372176c2bb88048587008400e868d101a09e40f482c30d0e27241db4a158f9e1e22509c3770ce11dde3dd87768eeb1f3c3ba49e393c607ba508c9b70f11283e2bf8589137e20123a6c6eb0f3a1d324e4c343102911f623d847c8ddf0bdc4e446c380ea1b0c3774a0d86720c4a505c37705a21fba504c7c7140f16e432c4a0582160ca238cc6cd0e31280e2f3866c8e2b1eec38a4a0193fe19724dfc023004226fa4ffc96b0e5d27f62ee89fb8a8e15924fcc5470ad127de1c482d093eb073c2bb49f38c1219f24f8c265011127be20085648e9727b43a9447d88fa19b21a6c74b069927b63e2872c8e43008400f87208f171f143c549e793ce1faa4f5c32b064527a639a87cf0ea11bde3de86f693cf191c40849e58ce2121c33746f98f7e1be24f1c57f004200740dc81f3100a09e42c4880c93c316e42c089b493bb277439549df8bc619b24eec6cf0f9a19c24edc28d07bd186e010801f06860aec395872d0e5e1b3c36286c70f9a1d4c3e3866f076e186c32d49d9895218ea4ebc3330cb91c5e364871693ab190c39587cf0f59274e1aa83228f871f143e149d18d4619bc2ee880c939f008400f8297056e0b144e6c9830e55272e362879693930a341f049c7888e13a2399c6cd0e6527161b180689387268439849c18f9e1f3235ec6bd01ed26fe2a3855c937b1ad438d820a8e1f1ee438749bb86221d0e36787428e430adc39046e780ea1b9c35c871d04151c8632387ea8d7b1bf435e8721041526e614c8339056526de3e78794936b151c2ad49ad893226b24d9c21d0b6926c60e485910af526be2f685b4935b09a404449ab8d1a19f24d4c46709cd269e06380c512e11cee39d879b8f561e6a4d2c10b09c5268e1c6832293431b243c7499f83720b124cec4730b59198e331867c93371adc0024985800a06744c2499989fa01a24cbc3a1065126561ae897e932716bc2da824308ce01a24c8c2650319263e37386db80ae1ae436d498d8d6a02c4359c6b30009262e22385b2931302cc4c3c005130b015c35987bd0db1260e3e7873493031b943de876a92ff173c2e6806892fb11144bdc52509bd25e61be866e92ef16e44bac3430cb525ce22083ee92e306ec0de896f800a01d435b87bf0dcd25b6373807492d71b1c3e3496987d616b24b3c041040125964a5858112b1) (q (ReplayFast.packedGroup 6 0x261a3e7c2790f9d2b9e14c876895cb19144624ae390922b863b487d093bb0dc44ee880b865a202a56fc9450a1e24b256ec29f05892b6e246849708552b6645a858712292b5e10e85d495ab05640874ad184c6099c0c64aa583a615f24fec8f1120a21244b049e9843a2adc2d749d3956e16b24e1c087092616d43ed821e90b3162c2ba40d382ba034a42ac37106fa238a428c159021921362dc895090930df4338462b810201f429546298c5218ac2d6484582ba0342420c15d01a9011604980449077203c4644837852208f4419c2310b5d20be19c85b9101e27fc32d482b80ca0432413c03b007215f2411c5ad0fb617620d3c189034d203e0cd89b890170a6417087fd83360aca3fac36d05be0eda3f0c44707dd1f6e2d682370b69069e11981a68f9f0a7c1b682df03720b143e2c9e9076d1efe0cc89b48f7b0a5c56847bb8b06270a3dcc58113f9006640780188f6b1fe43da47b38fe21eca3d8c8170f611ebe40187ae8f5b204c3d647ab90361eaa3cec80b0f391e1e3fe87868f0b1fb43c247838fca1e0a3bfc8070efd1df63f4877c8e9f1fd43a747b78712274a044c7e1011100d60128034812f00a4552404784ae025a022c025008d010e0128042807f0094022402d811600b401f40898fb60222008c0110111003e0078088801b00340444019909a00623dac83700311ece41780188f63215400c47af908200623d6c85100311eae42c80188f3b212400c4787907600623c2c82b00311e0e41180188eff211400c477d904e00623a7c833003101fe03f801880fb01f400c403b8076006201cc039003100d601a80188103020400c4037806e006202bc74f00ad00163a7800480eb1e1403a46bf8f0a1afa36bc7850dad1b7e3ce86de8d831e7436042a98f720aa235dc7b90d751c1e3dc87068dab1ee436a47658f7e1d9238ec7bf0e391c163df87048e371ef438d470b8f7a1c2a394c7bb0e511bae3dd86ea8ed31f143d746ed8f8a1bb23b0c7c50efd1d163e287448de71f3c37946e38f9e1b8a3adc7cf0ef9028e3ad80a28e931d6c3a4445f8f0e117a3afc7870f050f9e3d583e68c871edc321475d8f6a190a394c7b10c851bce3d686428de31ecc321445f8ed2117a1f3c76107cd1bb63ae83e68dd71d7c1f342a98e520aa2051c6f301451b8e37880a280eb1bb403a46df8dd601d202bc6e300ad1b7636e80568d831b7c02b40058d82001235fc6bf00091aee35d8004947b160451e43878bba0e1a508c5471421269e01789a692e300c44b84a73807629ca40cc03b10312b4e1848a8c950716045414acf86122a72538c2ed14e128562c18a1493331a844cc427d811e09f20b2c08d02c909ee047827a833f00840cf41c1806207020dfc031037d070e01881c289430244250403f803a00fa05ac01f01692a961198aa4812f025c5674a6d813229b23f7c02b0fdd105601d8414881f00ec207441180761042209c03b08250fee01583fa808f00d402344b3813212ca25bc099096d12d604c84b4817b009c05e40bf804e02fa148c09705210a3e04b828e852b025c14a4177812a05da021c0350085011601a804482f302540bc49ad807626b2068c03701a1034e01b80d283bb00e40ee41d98072076206ac03701a9030601380c08527025c14941af805206ba0bdc09502f5077e01c81de83b700e40ed43fd80560ff21fcc02b07f10ffe01583fe835b00a40d641a9805206a20d5c0290355069e01481a6954f009c5534a5b88c6296a507c02b141d2b4632082a1033e156a567c23105252b3609a85091597019c1b44ac98936123431e4ac7888a18042d64ac5808210aa561c04101c92b062d484e6957f04241914abd85661cbe3dd872e9577048c1ed4ab982b20c8a55bc5c90b9601a255ac21506411b963728074956710e42d64ab18a3a1a02557c25504a60b12370c0570f0a1b82236c63708da18f2556c15307bd2a1e543861e955705cc1ee46b78d6e0012554c32b06412a9e0538125017d2a960c481ac954710042154aa183160c824c0c4a10bca260254fc7cd0c412a7602080e28e9b17fc342454f8bb615d20ddc1bb0a9e159a1c3c5df0bc201d43a683869303260403a4a9b843a0c8254cc32b07b12a562008a94952f05b40848160952b127c2124a938656196a548c5b90cb52a3e2dc8a88951b166c32a4a8b8d5212c431e4a898c422a1e32d8a858f861e922eac3290642049c4c945d38ba6019c2ea4a838a8e17742b34a81839e0b3a53fc587144d29f64bc866f06e2238a53dc1d505ad29e61c28a778a3219c23ccc7990f761f4c3374a75917624fc4a288fd04f20dc41db4a73881e122c24c86388a071404281806894e30e4c06682d094df2404199891294db11b42594a6b85be29a614f8a6786da0b123d7c7af0c8527c601c89f094cb17f41d0867e94c70a0c2fe863c94c30e9c3404a5f85320a5c47049c38336270c50a4a5d8a8e251a372c7bd0dc9270e4e182b294b70fac2254a118aca28442ac4a5985320aca52bc39f05ad2946343867c94530ce4442c7c70cbd21fe13c862490eb16042ac405d90ea21fc02d80990126016402e84eb0c8a22342848a511122295432686a3110a160451e84011451295604c80950a85294604c80950d1e150a43aca510132024c3f0805d10ea10ac216840907f91dce3dd877294a71a3c5254a518b1e) (ReplayFast.packedGroup 6 0x205440b888b10a6142c14c85190a2e143c49b88ab02ea14fc2a184eb09f613dc24f80690446117c38e8435066e2cbc398872b13421d0c4e086f30d7227f42a580eb1645117e4b68b1f0dcd10d62c387650db616ec5a983f50f121e44379845f0a9210d2364c2750d9219144ad891905c22bca364c2750226191458985870d4e0a645a787d30fa21e343978b530ed224a40cd88151116214c2a385490a962534584858f0d912d3e44688170d4e0c3433888490cda0dac47985db0bba2554177894d059e075c5a6c83707be0f640b98367046a264a58ac66d0bba251a589c64512b509d613a88c295eb2d3c57a427584ea249a578c9a10de107be0cd81ee94ab0244047862293fb0dfc4f1c5e50cdd26660cd8b1280b7295404a809900b6151213acaf1169a044c13a895f0a16143c49a84f91112204c4cc853b0956271458a866884eb2d344ac895f02260c34454817513c609d43e849e39112204c338866d13fa0dac2ed895305da0f6c1ef83651326095c41b427582260a64454878b13da1da45a887d30faa1c543d488a902ea221c42788891026204414c8587033615242a3854b16a62c2416c82dd165e09d436d86d90da61c343b686b3005a02c44f182b904da0cac0f683db03860dac03984a10dcd09d611182750b7a140c312849f0a892cbe14c8337165d2c2614c833516120adc4c6c98d0db12d4e1fa85bb16052d460898175110e213c4088299061a19c433689fd06d60e041bf85e305da25b41ed832b16592bce1b88af515e619c25a6c113169a2bc65a88b5313da1d4c5784b5585c2245a5a9c80b122d2d461b88916969f1d543a987510e5e1d144e0833514b20646189819106212bd61968af495e3245c1968af0969b1a844af41138226234a373c5e504e21b9a5a5c33d0cb92d1619d85c18b82196a517ca830b7228bc4da4a478676196a3d0c7a10bd51b9e523866e8d2f0fac23183f88227251404dc09b128222ec34b86a5121e21e441f811310151a5e04d89410d2e250c19c88bb10f2200441f8299127e1b9c5a4867113ca19bc2f28a750f8e1f0439787430626051c5a2896c96930ce4548c7d10f862a425a3c18504151b9e04d89410d2e24fc4a188bb0dce2d1c3e385170e5e20fc4008879163e0ce414c8b44968f0ce443c8801107e28fc32d84f309ea170428b8aea8dcf250404d869712860ce445d8879100220fc14c86e714ea1f1c3e089c10cda178c58f8801107e2d163948b2d83362cb45904a7586722a42373c3390e561ccc4e087cb0cda28fc32d85e309e613d42e08aea8d2f22ec43c883f05320c3434d8697121e0dc419682e114ea1d543a987510e5e1d144e0833514b20c4c1888671032327943378191028e09443734b438f861cda598c2990f821d0c188825100ea1b7c39186fd166127fe4ff82b4968300cc01784c8967f007c01082b8967b0dc43384b3b9676137a26ac5470ed11146268845109a92cee0ac84e69673075c2be4b378e8a1d4a59ac45d0db52cce10385ae8137026c4694b2b8676196c1138310963f0e041bf896c8f7f17143df4aef853e2bba432c865001a004400787848137251404d8b1f165624b456f867109de186c51f4b2b81360a6458f838106fe20fc4008879125a2b7c2778a3f0f8e1f04394875b1382133c268866d090203cc590896c937b186c33849bb8a8e160c2ae424f849e082a37bc00f0ef9089600787ac84130a644dd417f82fe0894105409b928a0a6458f83391656200443c809b00e214644de86708137250445d887b10f22004265829906722ccc12386f705ba0b84474890f11422cd433787d10f861d1451f865b06260c4427984f50b6e081c10486c1127a262c37e85af01ee16cc04d84950f5e29c40074b35848e21ec40182990672176c2f285e904a224fc49d83110b1215d42bb874903aa1f2c32d8a710b6e2c1424586348def21e4400829906722cd437b866e966b0a6419c825106221d1c397880e966722ec43c880109960a6419c8b33137b1f4c3e887290f861d1451f865b062213cc27a8185044e26f2599c83f100221e419c89e50dbe01d437286fd0e462cc451f865b09e613d42e286d896630a643e387c10e5e1ca43a18313062206141058051032e03dc596c0b105711bde3e987d10e5e1f0c3a28b09066a28fc18984f3165a1bdc36c49bb866a089c4dd872a965f02cc15c4b2d85322c2415a80b101ed2cae14c836b06fa0dc44a088e9121e0bbc48f86550b2a163c167893f127606c42a38a830f361bc2594c58f0ca92c9e2ca891e964b165432a4b2384160c5a35ccb210de6157415286b89643152c2a486b6963f2c744a1411385c20cb41b882990e5627b43a189c10ea60c4c188866f0ce20ee40a38251090e044c37286ff02c92c7632289409637062c10f4b1992360db447a4b178de61e242ad4b1592fe254a589c08b011e07ca588c0e709c5094e126825303d52c3e19580e706252c362ee8910937b26f436c4b0b842616ba584c299066e2c1e05982b4960b004400680389607066c2b04b018926296a57fc5ed0ae92bf649d85dd127d0cd614c833495f727344054af98c8a24d257bc87d1086263a578c8c315e2256257ac279076d0cd619a8197056507c60f981f102fa070a579c6cd0fad2bc613c82e1076d2bbe1be82c695db1f443364aeb87020dfc4c74ae981e6))) (q (q (ReplayFast.packedGroup 6 0xbd43c14b6d8c062db25cfc5ff0cfd2e462f685ac970f05540684b85867e067415d4b698ab2114c2194b63865a0a643dd4b1f8a2e280a56ac1210031018603081da949b0434271406184ce0182319c6330409201e0058009000e04842dc8977100e1f1c0128b628113006c1cf867f059e1a041338088932f0dec4c747318a1e19c234dc00b0012001c34d86910f62048440d4029888a17c42d640258036009401485910e61210626f849b0b591ff630285250d09050609f81410ce11fc612d82928fbf0e7c34247d984ca076a3cfc27906862a223bec3b70cb617ae3e187528037002c004800700361eb2044c5210111006e00d86470fd90dfe277865c836b02c4051401b8036200a0a7c36d163d018612f85ae80bf09a41d6401b96d2191400d40278436265a00dcb690036206c34782ab170a018402f800b0012001c3d88369004e2e143fc87f100be002c004800706d60db43a786810646147456a4027970a1fe41a18b690036206c347800b0012001c3f2814f06121df43f8829705b6009c01281b50772058c06e80c310822934275853e836b0d0c3aa872f0ff9006e0da800b0012001c3f28b69029e0c243be87f1052e2e143fc82db0556018402f8377170e1ec41b48b9d13ca29e400d85eb0589006e3ef87d90686006c39b89ed06fe1da22f5c00b0012001c3f2814f06121df43f881b90fbe1f645c287f906ee2e744f28a7900ea1e7c337834305b6009c0128b9101ba058c1dc87530f8625dc2f54b9d86860ddc14b82db0fa61f5c39787390d9a0acc1628b9b83c62e525ccc4ef0a1e26f450c4b878c8a2da20dac00b0012001c3f28b69029e0c243be87f1052e2e143fc82db06e609bc0da82c50e721d545ca8b86972f143c4364b9586860eda1bac29705b60dd406382c6960f0d045834b938a421a4c33e4a1b85b60db450d4b918fe20a5c5c287f905b6002c0048007018603540aa82c702b60db4191874e96d3002c00480070f5900ae01580250b322da20a7c027004a001c07080e5029e03525c7c7c70cb92e361b48322970b2e144094b5f8016002400385950b1e2d7a5c2c803170a1f92572c1b915c92c963528b24971727fc32d4b8983b215da2e0c1d90af9052e1c282c7029619c21a4c3490b812e1e32287b0970b0c1c5c04b8389e619625c0c027004a1b9a5bfc72911092df61e2853e8b5704242d584e896f7042427145ab8b560ca25bcc35506412dde1a7832096eb09741484119877a04641db4b738d1219f2557c273155e18825b8c26d093e18925b7c1750a7d2db610d85ae96d70ddc1624b69896210b2044c52301112d9e2ba857b0bf207625b2c061004a00a4100820504b20a4a5b1ca2f0ef92d7e5af801896c309e43fa4b5f82421dfa5aec19b0b0e09e44c28755076d2d6e2878a1296b315dc2be8b578b1e103a5a8c38f0d221a025a7c5b900312d360598b4987ea0fcc4c34b418de61f0259fc157075105ee0a9817a9663019403185d6965b16542164b23880610144b74b1f858e1cfe39f8642961312c42154af587d21052579c4b10a892b963cb8566952304a41934a55864608d41944387852e16042a38a150f7606e43c48343136e260c2b382c9058a05241c34a3d86661f3a517c34305c2066c4c24a1194fe26e63c587a4930b1e34397855b102f190415947e782a605da3c8caf10ab11db643d800f001a1eba393c4e309d204d4232806888b3152c14d872884f706544c2422f8692171432d42098a960a6c3b441218b72151c2c085dd04f61c9c2b28a11147a1e5c39e802308b21e2c3e187a7136a196c52a861f024208bc10447278bba09ec261866c8e131154250427b8bba16042a385b90fa61f443ea878d0e7a1f0c3d489b50ab226fc5418a2f0cb2196c52a8621045e05f422c824b02421b6c37087270e1209ec4ba819e8e63073c17982008e3b003c00880368dcf05d407246c98a26280a2b7c5ed0aed11f62e3895284eb0a2c31d4191822609d40c888c108fa20943f3885f06720a645a4867113fa279453a87c70f821cbc3a183110626051c03a896d0e4605fc15c80b116421ca223ec339061a0dac1be8371116222d446186a705de23043f488610cae195416781b10b72196c3e3873d150622f40eb856f169a22fa0c8c27502261b240c883390532066c2c385b90cb61f1c3c6872f0ac20e0625e82b886ff2cb44b642098db611f43b684a083230dfc3988883101a212c285833903220b8448a88a70d4e05d429f84eb147e1f0428c85170a1e1c720c8c3390532064419c8299147e196c27984f504121b6c407872b0e86270418883130cde27940a3825112d906463e387c10e5e1d0c4e089b9066a06421bfc3390f221b9c3c88a750f921ea41bf8091011e161c2dc862486ff1e4453a87c70eee2d0453a87c1138219b42f1829906721f1c3978b3f0f1a0dfc1c0896d0336161c2dc8b2d0ab51e4619c82990e6219c43e987d10e5e1f0c51f819b09760ae2398c36b06fa0dc4477891505de1a9c16788a702ea0f7c1ed825904760a4238ec9c1166219ba364c6c904e91b9e54886708d93195c32546b98f8613bc51f445f8f821d6c26743378e921f2a13ac275066e2b9221ac273076d0cde13a829902261b2419b864510a6222c4ad891906e20cb41708af4866f191419b895a87f3105c1f483f8866f1a9c2c3819b111a) (ReplayFast.packedGroup 6 0x1f044e0867106d630044658b3d1092233446481d705de0b3a069c6470a36147c432864511ba23642dc865b065630d42da85af09ba10fc22383270bb2232c0318241047a2efc4668c370f0a2d64353864713e2075c1ee81750182034a61bc1d3031930d6323864511ba097c10d826104ae15dc465864d0ca22efc1ec88cc985f142c323864511ba176c24d8c35186e237c33687d10f8630bc27788d10a3e219430188d6985f19642dc8c2e986f126c291860b10c930d624d850b0c8e235461a8c3711be148c432860711ad30de32388d50a8e176c32288dd0242236433686a30fa61e3439e85650802233c2ca84b10caa108c2158c3307e2283c2ac85b711ae18fc2f985b3046207e41474c358b02160c46788d9115e1a8c569889498670c1c44a4c2f985e2362618c447081d30be2f688d6985b01642ca84b1164a14ec1838305008630ae5968c2988560fa43f74c278b2a108a612c29f183d308e465829f11913086232844a983f2d0432c4c1d920622cc47f886b11c220c41c3483b907622c260dc2db05c222c260cc4e909be04a40864c1780c6142260ac5b91205304e054810c98230164006871c981f09842da4c0d8a8e303243ac54710e930362b285830b022302605c4ef1259106620c841d08e92fc63228bf11285302610b8320980f12dc27484df025211ac28444b78912118425b4c05941e13a426f812908de1422601c1cb059d300602c821b0ba92ffe098836897fb0e945fc4bfb8c0a19f25fcc6070cfd2fde18383da97e719144aa4bf18c8a25343478bf117e619f41348bf70f6218144aa4bf78c8a191c46e8399074e056c0a883a31232241c52f88ab1252151c56788c517eb27544054bf38c8a1a3c2a3864711ba14840af87b1072e0e941d08919120e297c32187331156202c4628ad312512fc6322868f0cfe1a0429085230f62181c4aa47b180b2003c008800d0f612fbe20a8bed885210ac23483fc97d7096c1014be982b626b25f3c04104092f96020820292ff099c307c05912fd0e1e2dc8386832319ac0c8409b8556026a306c60d010e183a5aec2e116b9002e010800a804b00840124b2380662c8a0c8c2ab0321026e335809a95ef201457b4b6385c22d8a5a9c58716a5270e24d89c28f7f160c3df4be38bfe15f25f0c227168d2c6e12f8b1a833306240cc4bdf8efe18144a3477f80b2003c00680110efd2f76170882e8f6b0164007800d00221ed2367c6cf17b52e1e0548b8697b701640068011001e201a5ecc8f30c8a23c24f8c05913e125fe007897e97af0df456e4a3385b628ca5eac39f059d2e2e19c8b8a96c30ccc5b04bd38672196a5e8c377130d2f3e1998bbf0bd62d825e6c189035127be4f78424979708742d74bc9838e0b3a5e3c013017d2f1626e83229787166c216455b87da103a0bec54b02fa156a5dec017081d2bd61ca89c89123170c4c7488d8656222651b866e90f72cb457a842a90e3151c2b34869835e0632430c2f501a121762de86d881330ddc2a3858303721e642b34095840a080c0c381ac80b3016443d4093852e0ad203dc10f064501e6009810c80b714644b6405980b221c402d86a7111101de1a3805d89ea197202cc889012a21745de888d1786224402e80990a7a142c323807900ee01ec432805905ea0c244348861173a284a02cc0950126016407280e3014a02fa393c2730e4d2f0e02d868f11112f063e9866c977f0ccc32d447b88f6121c30f4bbd80b61a644444bbb888e137a0fbc57d0aea07dc2d24bb985ae07dc1684bb782160c9a5dac5b917672ebc2ac4bb18216139a5d7c9a10f9219625d6c2dd0f75034e06980aa97572a840ec4ba981ca038c05280d4974f10ac2168ba587d20ff25d1c42b15ea10b25d0c711037d2cde14686368fb30b4c3ec82d08feb0db414f87f5166e0c425c0c21d0b650d661ab835900d126462d38241132217525b2c21b064209a42d7433d8cb219742df833d0db10bfe17f830100852d7e239813500d12c16091810e902f1e3439788170ab92b5e0e68576956f0e643404a678c160e5c33f47b390d2003c00680110f65093634f828d0c7d050633789e5028209344b649e99232241c53388f293a712c43548544938b008c0108560932b102401d49938aa6205a3c1c85d001e00440068782930f0a5c16d82c48e4f09dc4c74007800e1c9a38ec0070e3925fe0038b04904f001c4f4481b800e2b5a03fc00700fd18ae003862a9027001c4e9407d800e01f201bc007006d020600380808073001c01c403b800e00ea403c007104d140e00385028bab001c2ea4803800e2ada3fbc0070fed1fe600389c48f1f001c3c74069800e01a23f6c00713251fa6003897e8fcb001c4ca469b826a04a4192438785ba0e1a13dc50f0cd9094e093810c833308cc10f419382560f72044c51906f619ca015c3430cc100961fa83f304f5006e0db82530acd002e0cc8193130d00262cb8654800f006c3f6800b0012001c32387ac8037002c004800700360b6440987e50f0e200c5c087f905c21fa4015859b16c9006e0058009000e1eb400d800b0012001c40180890fd20094179877f0f0e00ac2cd801916ca1a6c32a4089801600240038ba10c8a1ec440386550f0e16545af8019103620bc044874e900f002c00480070d4e1a3c35187f9103600642c388069743006c0058009000e)) (q (ReplayFast.packedGroup 6 0x193c464416180b2191c32288dd024223542c785750812102c2bb81b10b7219643e3873911ae21940b0815b0192033401d88c91036193e46582cb86fa0a7c16541618c8e234c32288dd024223542c78575081621940b584090aee186400088d7159e058401d818b0b6a16bc21f85d900c602fc06e80df083a193c2a141618c8e22bc2c388d302d6191446e85b90cb21f044e087c90f521f1c3b9800110c620a40098107015607640b080ad14e20dac26088cd0cde0fd44c0887e89030164323864511ba16e400088d7152630942408c510cb21f1c3bb8c571802206c467858f0aea1004205840909922194469807d0186041444a816b02c13166064807c98af0164323864511ba2a4c00084810d0a237c2dc8c510cb21f044e088cb10922324612861911ae30f446682ef0d6a0b3c08981d70d4e20dc1ef83d902e61fb411a836698a3191c32288dd15260004240868511be16e446b84eb09de0c3c46988d1088a138c10c88cb187a2334353853f01a605b44324c4f8c9a14ea240cc2515261864000864711ae191446e8481189e13ac277830f11a62344222843f09c6055c4f885770b1e12d429d4c4f8c8e191446e8c4f11be0dac2dc8c508903191c32288dd189e237c1b58c25152616e432685770aea09942408c51937a1962240c0010c8e191446e84eb09de0c3c46884910901313e61286470002235c52988d2984b2a4c323864511ba000446a812111be314433e4a938c8e191446e85b90002235c6238a9311be17fc30288d510ca151c62788c918ae1a0437a83a3184a232a62bc6471526237c628c68f11a5313e3238001074e1a0432782d1019a2252549c6470c8a237454988cd11ae311c2ed85b90002048446a860110ca313c4648c510c8e191446e812111aa16e462986590f921ea453f88af18ab0bcc5404c538002191c46b864511ba13ac277830f11a2138c223815514f7041c53d807c989f191c32288dd0002312450984eb09de1f4446887c309c62efc08488ca9527191c32288dd11ae311c2ed85b90002313c46f812111aa18044328c531526193c62684eb11a605b429f4a938c8e191446e866d11a61f44353816d0f862a4c1ed4c538c8e313c46f85db0002191446e8c518dea3132627c6470c8a237446b8c47000218143488ab710c9313651a865898970bbc6214c498cb2186c5094c478c06181c2f988d511be311609088d8988705740af82d0988308c414743c38786195261fc589067530ce521861b177d30be0e4820096b3075c2bb4b4786fa285e3b487d10ce9000632380008deb09a4323864511ba13ac277830f11a21254240c4e302ae2192000c00111a50cee0af85770aea125c4f8430f8c8e191446e84eb09de137c468421980b2042c0818109088a10fc223886500d21e1410c86df0b5e09a4568823f0641060e3c6864707e61564375857f0802100c2ba88d481e7060c10540d38c8e000433e88df01a619c41b5830e81a7191c000867d11be03cc46880d309d6138c07384df0c8a237427a84f3048e218c3f587d10f861d14240836b04c216bc2db865b0dbe232c5df833b119a1b841c8872311920a7c3b48b4706311b7e02c8447087e040c0858069132201fa240c7d10e8a1f0c32380010cfa237c07988d101a613ac27184df087e1204073864511ba300446586df119a2efc1b883330b6e2ccc18a46df80b230cc1ed83d902e609fc034448180b2049c3f6820f00d1034e323864511ba034c46b8c0111960c3c3e887c30cb2197450389d70b6e0cac46c88cd050a1b7c31b430f80b2191c60088cb10922cf446488cd05de0b3c12f825907b20f7c09687ec81e7091c323864511ba218c41484ef01a61bd43e089c10eb619c433684cf09a21204217814512da235c323864511ba13bc3f58829180216b446585b7061e03cc5908c1e8deb191c32288dd09de19641bf85b70b72235c19588d9180216bc465825713ae18dc46686df8ca20f62069c6470c8a23741b582610ce21f443e186590b6e285a000c6470c8a23742858c2f0002237c34785210a46147433f886511a20e84130839709de232c46689d70f821d6c26788d7085e16d2000c6470c8a237400088d502422364069850b185e191c00088d50c8a237409088d90d461b7c37a8b590c6a16dc620886502be30fa620c12111b21b7c3518547092e146c46884ef0cb2233c3e38c2708561e3432a83f103f215642c188ae987f0164323850b185e000446a864511ba048446c86a30dbe1bd411e85b70a8e054c28f815911a213bc32c8c1f0f8227043ad85450ce213445af830f0646232a5acc6470c8a237409088d9050a096c4668b590c6a16dc61c8c01119630f65df8c3b8c362cf261cc64711ad30d63e18bbe96b3191c32288dd0242236412b862d142f16bc46b46f58c7a034e2ca88ce800330bc323856300021a8c2c485770aea125c069851f10ca096431e86df8962233a069c6470c8a2374335850b10c620a4468852d0272057c0ac88d709de186405a87c10cb20dfc2db832b0c6e16bc1918231163502d64e0875b0ce219b426782550902285a000c6470c8a2374617850b10c620a446c85b911ae034c46884ef0cb21f1c3e0877313821d6c338866d099e134412a85e3085e051441186df12da113437a8765086200041f984c1022a02d2069c6470a16146c28f886501a6) (ReplayFast.packedGroup 6 0x242447f8cc98242240a663c125021933160898906941b0a645064cc3909a2f4c58188b282570384071812b017d1c6638c88ba98bf0e5462f41dd83ba02145078013002e0ff40328cc1821a139a272c52509c932fe4ab86710fa632de3c68a5d0aba235c0cd88be83bb077400b8cb7197b16541fd4b1592a2255c65e8b148037214c445894d118a23cc46e8297003532e6090893a995f223c42b88c7129e237c1c388f483bb32dc657801707fa283c1fd806708d2105c2c7859b1972146c5c084e7063e077432381ae83bb021c0ee4cbd8fa632ee3c6855883bb142c0c681dd071219140008955196624fc3e88b15128932e65c0860d093932de50784df196b146c4a04cb3909a1f0c658c975121d32be2928cad941e137a655c35d00d125c64b882c4995301a421f8812994f09941d64ca582aa02a406a4ca3929a13bc497436780ca019c1b34ca18d5205823d5c00f0f55327e234846f0a8932761408c9b87220f7a64cc28d0b1a080a64bc5f10be63042617c1a3185d3256258854299270a9c3794c91834a0afa574c0ed15d1109e5078426991f0e9c2918684991b0564194811d046a0882645c33917a60cde19b831299130bb416a4af583962bd2643c3a5074e0042642c52116e515e6304857899070d0c1dc4c8192fe15ea63fc389064531f612d863a8f57003400887aa98f7126c0af8269001d31e61c989f105ca0e4460882d298ef180c3008c1098eb18f431a823d051d1c1e38386dc98e70e9c3424c7185ce2a02637c5ff0f3931b613c8a8898d7275c18984eb162131a6101820104720a4a633c2e7180531962bb81d70d9d318e245840e98c3075c1d282ce98bf1ac433e4a938a3e2a4a5cac5f3166b0a0c31c44d384b20a421afc4ef09a508b61b0835f00d1050627184df020610fc034411b86861d543e387d3172a0ee44ba8a19045a050408d8b3494831ce4394854d148131762da87db16351d2e1db874b05652ad617a82f300850d6e1ad8ab48fcf15143f3853a93ab202c2a389d498b7182c33f462f8c5e14fa62bc35306a201a2629c35d06b601a2628c389059d2646108832080b301644c84b5f80b22d7a17fc05905fd001e02c80068e3b016438e482780b2209a40dc0591035204e02c8812801f0164007400d80b20032008c0590021140e02c85028bab01642ea480380b2200a3fbc0590fed206602c88188ff301643fc478f80b21e3a021c059008500fe02c803e935b01644d6406980b201a23f6c0590fd91fa602c87e88fcb01643f24c4780b20c841918215020601a22bcc40b0af12fa602c860f001a0044007803b0af12ae611f81ac844b01640088224950b19fc4bf82d68f2725741bb89148e3323a40dc893a8def14fc2a1846b09690d6602c8358890b163c21143b380b21fa42d7434d80b2004437b42c980b20b4c2bd8be90aed08ae542861e829304a4512411d82be2ae200dc2dd0372160c2a3819b0aba1e243c989b713061c6439988710ad20b14164801b03d60acc15b8485029208ac1d9811d0dca0d32612c26703b1087e2d985ad04c6087a3a7c059001e0034008874e80130c143528008982712441f6844897cb005c22182209527016421f806909f603f427140af8b2215da051c6db0d6e02bc07580a294a7182c3424a2582aa304a4c0c4ef0cb121ee08183268fd7000446d47858b322f92327c15f02ae138a10cc34504ee0eda0b0c1750a8504062fd867c81a7166431f40018c8e058446c80010d46234a000c64702c22364327858911ae17b42bb8aff020218f412c800110ca102c467400180b2191c0b088d911ae193c2f68589020218d440180d30002282c46f850f11a203f43f584e282030164069864702c22364327858911ae17b42bb8aff0002282c46f848b0432172c4018101135e097c58d886501f613a428788d08203016432388d702c223642e488030c9e162457f848b00020fb4224887b09c603f40808865139e1e1243dc0590c8e058446c88d710061fae27d88d284330164323816111b2193c2c488d715fe122c2f68577000216b42d7863707da118412f818b04622c6c224886500fa01a410c84e3000e04cc19186f582b602aa069c64702c22364327858911ae2bfc2f68001112a234c46786a301a6102c258886502d6150a327c0590c8e058446c800111ae191446e88d30d46233c2ca84b10caa14ec2a1812f100618d431f8c470be221940b5848190f60c3e02c81f90085060e1848ac282c3191c000816109d6234c0c188cd0d4e2dbc44a41838c8e191446e85b902c2193c46f812111aa000427584ef11a2235c18784e304321bd424085190a2e232c073842f10c61fac4148bbf06e20ccc3e387c113821d0c4fe83130dd2190415282a703061aea37ac6470c9e237c000830f0c8a237427788d111ae13ac27182191196111446985db188e1bd44328c53029a232429f89790d4e1f4461a88cc8c9f191c46980010d1e19f437a868082c3191c46786470c8a23742dc86590f8e1cf4240800111ae130c469816111be294c34788d50cfa151c2c08a2482c3191c44a8481098a191446e85b90cb21f044e0800111ae048428785170a32235446881610bb6311c300866f10ca0dac2d588cb06fa0dc44648a711199058602c86470c8a237409088d50b1e16e432c87c70e72235c2bb81b102c2097c13281d70baa)))) (q (q (q (ReplayFast.packedGroup 6 0x231446e88f3176606e42ee897905ba207a6a8c191112923264578a2b1191353e4aa8a3d1202064467288d90f9f235445788cd0f9e232251ccd1b108228e251ec909129e2574463891b147a23d26a5c65305ea1f9a1b3cd4b06cd35362c783fa9a9719146114c1d983a232a6a4c8bd1222202c46a4bcf8b722f3a1b3c1dd18462ac41fe83fb00ca019c2ca859b1a921a4432386810cfe0d9c2938b7507b20f7418381789a932ac45eec8fd0c8e2f726a3c5b916c52f7649f89431176234c5ee890e95631a3c5584c3b9876275a6a2c9d70c36290a6a1c5dd148529ae0dc8a6a9a83197467288cb1a7f286447b4abb99ca2aec4654d3d819a3042586cb3d161a19b269dc77b12f134e631883de9a6f183c60882d49a6b2704480897911d934ce481819111b134c6054803696332c644844d2f91fe0dc44884d2b82ba34aa696c37711ed34ae0aa84e09a53243c52188fc908311144204d2784fe0912586cb0d122934963da874f167a1eaa585cd230a3e2c2c2714d23888a146c26f4ceb8b5e25fc6758614862f138c273852514b5093e18b824f06252aee1a188f6824f049c55d41938262064a690c9051186252c4ac8917147a23c2383c707033d347e14f88f09a3b2f6c55288069847308c4a940a5814a00da611c7ef141e308c26f4d1b8b5a098c2d94ad5801a1ec43bf800f15aa1eaa68cc20f1a3201fa611c7ef07fa283c0328067184534660e2818c9a2f06840c64b0b810618545854d1581061852689c95f129633844ac471d8e3a1f660e582cf05ae0bc43ec4d11824223ba687c121122934365e988d29a1723dc1bb88e09a1305b44e94cc386720c5a611c4e710a2004c10f4b0b81fa041c5858068813302643d94b9189be330c27346978d2e2e442d14b0b961601f252fca5f1845330e0ac8cc29a03075c16b471d801a1c7430782d69767241c1be88f29387066c46e4969850a18ea210c00d021907762108d0112d2270c0ee846f09d60fc42bf83ff0b2a163c3228bb29a0f146c24e49c3884234044a9896987d616cc6688969063e13a40af89c29a0b15643c587a50c422542681c2150b6514be0af852e9a031fbc0ee4cff99a2085467ec5af0b66111430a4cfb89ae16b424d8614995f00542238cae99f313ec03443c784d219f21e2c3c5078e150a675c18d00fd058634a81609387126c00844218842077467c84d719ee057c3f7801713860042672c33906662332670c547176931f61348c7c996b00440078cea990f335c670452f810a055c52d84e8884333940ee846f07fe10843f7841f141e13ac1f8857f190e33e40af852f002233ec65a452f92aa096c134808702be142c275836b0a5614bc31d8cd70cb226f44ab4cfb8b2a163c5d94a6f94de197267cc1dd0fde283c00a8caf995e13a25d9c95519ae29745d94cbb99761f1a643c015195e13a40af85250a3a321c28480d5026604bc06e88a099c31f0c32c8954995f04a40ab810c882f32bc4ae41dd83ba105c50785b3063e139a415c5950b1e18520eec1dd1056105a666c96112be33844a5482b941e333467b882b1386137a415ca0f105533de13485ac9917269464584de99eb00342498bb099e72ec43ce4cf1928e17744a84cef8c262f6a5bec3c716f9336e48289610322236a66cc90712c6064446e4cd585320cb41894cc7998e235c0c88900998f044c4844cbf810e0ea2645ca5b07d602023ecc0a901a119e65378ce289cb0d0c5ae4417941e139420b87d90c9a139450784170fb2322c0ee8cbf0cf21a844a0467989be1f6433c8ccd0d5e146c6764cbf89ca283c20b87d90d3a25023ecccd50cd1105e64584e5141e333420b81dd06d60fc42bf8cd919de32fc656850b0fb2331c008849b19b617062c885c0998f142c1f8857f198e0fea659c00d00311f6666c8cef195a142c5078ccd06d60e243ec80110a3600044aa8cb312ae1f4433847d9941e0fec2c7859b09ce042c32880370fb132fe0ee8c8b19de3364507836b07e215fc2cb858909be142c3238cbe99df283c6668cef09bd33665078ccd12f633b2645c4e5141e0dac13482650742137c6728c8a999723c416d89169917105c1f8850b12a615f43238cd889cb07746458ce509c920ae41584e689cb283c66684e519e2337c41584df0a3632d42ca858f0b3625543238cca99e3283c27344e5941e25ec41584e519d920ae008800d10560ff2677ccb519db0044675c00d0f39322e6458ce58c8a254a645ca0f09ce33946454cc78b1e336a661c0a7198d322e50784e709be322c0418cdf0a160dac1f8857f12a6166c4ab86710fa61f443c687c312aa330c0004ce98106339e043852a9917020c66f836b074a14744a0858f0b362554073884d0002307452f8c8a99cb020c66f859512a5338e426865a99c304844ac4cdf87f60ffc00a882a883f107c23483fe99bb11a431d4417882e0fa41fd4cd994ba15fc65f859719b1334e0d082449983099463dc217031921a61d083a3001d077666081dd002e0dac1f8857f07fa283c1fd80671702105c26f815f18f6003c4f8821707422a94669859b0b2a3374324886899bb142c66dca5d19b3255c33887d30f1a156466bc84d12a9335618d84e699a72e044a94cd184d209842d74cc1802e0ff450780651981333e354863a99833304666c15f02ae1382660c013198133166628ccb8226) (ReplayFast.packedGroup 6 0xfac2748129021a01a40a6895313161a5c11a8231083e0ffc60285930a86336c35583d705f222a2135c3f90c8a09aa1fcc17b04d60b5627c894084d7094c0ee862904d62ac4602426b84d605ec23783ff0c52166c3ce83fd002e005420f8a0f04a613ac0ee8c0509d213ec512810d010a020c0a68c2303b6150c32986a712ae0b544aa8cf11a6a29ba135c17b08de18a43ce83fd083e283c1fc825309d607741f8857f180a13a427d810900d2340c306849d002208343068cd714ba255c6438cf1128e1e5c2b381b104d609b4682462982f611bc1fe8015083e283c12984eb07e215fc60284e909f618a4656810d029a150c3498d128c5305ec23783fd04a6301427d8a0f09d2005420f8cad021a02140a6854312a618a46114cad82f611bc5078253180a13ec0348d0312a52f7648b834311b52f1642a8b18978319744af4b7592c224146a2891690a3315c10a8a9b03560a2c62b82448d37163c1ff44d798ae0c92129c2530c8a135c0ee8253156221440bd84d908de1424031812f026a0ffc2cd8b7506462f7226bc2530c8a2144129817b08de077426b8ce907fa0ffc28480170b36163c0318cfb04421a6c5e244d790a2094c0bd84d70a1611bc27587ef15320ffc68d858f12ae35e464387d090a3094c0bd846f0f3b16541ff43fb91f222dc49088e514d6242a129c25312a50c5e51787c684a7094c0bd84d71a362a644a042538fde05ee1fd83eb195a191426f879d07f60fac3088cad002a07740bd8bc115620c5c293885104a6018c0918cb90b362f745bac69107ba2dd433f4cb9862e33744284bc182f61e741fd83eb0c2232b465c8cc71782166c2c786471989331e1f58015083e139c42881230c9a15125e0c083178119e63e1867912a932e654c8bc50b36248a5e2c647198d2a6628d851f002105ee54c83fb07d6139c0818b3b0f3a184465681dd02f614940088d4b07e215fc5e285a11323193462d417b93222a641fd83eb16761e743088cad03ba339c0bd4bc587ee163c0348d5f041a2aa258ac25f059d05ee65c850b07d62cec008849b09ce040c0bd8017002a337c328864705a20b3c05f8d2b03b603942c7804493232a641fd83eb09ce040c59d879d195a07744c885250d22004458a8c5b178a352e2cd891e978b005c0d585a107ee2f124c8ca9907f60fac59d879d0a16184465681dd1a9635342c88305050226441958d598c9a0f626a6c3f10afe19343288647196e0cac66b895519c625ac5814d4b8a16004424d8d4b1973164465c4d4b802e337c17782cf03b6349e2c7891e99bf0fa400b85c112ae0fc42bf8d790fa61e3466b8a5d0ab12c561a782fb196d2a661fd83eb1676146c008861103ba32b4558879d0a160fc42bf8a9919be164466b8a5d1629337e1f58b3b0a36004455884e70206142c1f8857f083e191c66f89571af2352c6b14cf39ac6255a66fccd70fa61e34581cb0311ad2a6628586a719be164418282811532264266fccd70d4e0fc42bf8651000232dc1958d5d16072c0c45f4cb78642095c1ec4bc598ae2f140344b27850a0f723cec79d164e32b23ceccad0c8a0fec656879d07d6147c2ca8bc199be139a3cec3fb0a3e146c0088cad0d460fac27381030f3a07745588d1b0b12165c2ca850b07e215fc679853307fe019c5e0864706d20c825e0c6a3050a191c31d85db12ae32dc5e04cf38d46107c2a2462f8c5e14f266ec06507fd32f612f82630af932b61fd83eb0c22254a645c351178b08346934b0191e20ddc48b479d84ae1e72420c23106411ebe10683208f3b08341318cdd00d1184659d88411a3600421fdccad1ab219141b3879d0f5e2c0459d8d591ac207746798bc50a4a003c6048d4d0c9a184411f83fb0b3606ba604c68d14c92f166ac879d0f5e0cac6a6850b1b0226464ab8cf10cda1f443e18d5a8f3b1ebc6ac836703ba19143ce8c8b132235da3cecb0117622cec5e285250f3a30240074bc596022cec65e8cf315420c8410b800f092e126c28d857d19711ebe3d78367141e35f23d7cd5906ce077432287af1afe137a3d7c1dd06ce2a6c6ac8bc5156235ec3d74bc59b0207741b38a9b1ab22f145d88d4d1a9d360665e8d589aff118c6234d7d89ce0c742d94d7b8a4e042c0138cf49af333c43364d7789be138c231810300d133ce5808cf29aeb042419446978b16163434b4d73892e126c2be4d7198f6074c0074ad184220632308c6810cfe149456886109387270c4624d6f80fe020403e8cee9adb1e4c4774d6b8d5214ea6b4c91106ee23aa6b3c21d0651359647683771225358e4768a13122535863f786471ab1357e52e8cd70ab235764d087c91ab7338c4aa4d5986ce283c5d8895317021eb26abc1090a3e138263dcc7b001d35565c08081184716b468d861486cf308c32283669a5734ac0684cb992ae255465c89509a9f01fc040807d15a928f651e89629a97352c6a3c1d7059d28e646388df1a8e246a1b3c36718460fec2ca859b0b1e355c6628d5718460fec2c7859b0b2a0ff40328a0f083e1fbc1b381dd07e215fc51c86a70a8a05d46a78d551aa7354c6a88c1c9a9f0bbc6ac4a399aae308c1fd858f0b3616541fe8065141e107c3f7836703ba28e46a78d4b1ab30b4451284e69aaf191c6114d359a6a1f026aac90912c6253c4ae88f50a8e16e414f87909aa7297c483894d12b6)) (q (ReplayFast.packedGroup 6 0xa2585cac112821a4c28e8b0b12a533ce53588f096670ccc3e18745177e0c442db8b3299cf0e9434d4cab853e1da237ac6f5119d32761d2867e99270e9c3d844bf897e1572611c3a1103601fa5e0cce50cb52c2e2f7867c8c23111c308424b8f361ea42f0887104961882576c0b100492b0602d8960827b04f40b2405b80b622a250bc547136a00942ac46af922a324c46c459d842a2eda1a5c25f0316077a02dc05b0b3e167450b834b0d5e25024f7c7d30ce51f965738aec8f1f042c04046af8606010427c86a102ea1c8429f851b0a3e2ea464e8c108697254c6118a1700b616744a58959122e1abc27e87e5069513f62ee85471616236a1a5c17b18a613f421f811106962ec420d83ef0f591abe02d8959129617742a389171846236c50b89ef0d5e1e3c3f484ff15822c2e482829915c2290a3c7c05b1296151c48b8c2311b6285c334878f195527be02d8959129617742ce859f0082285c2bf84f9161616dc3f485cf1782241452187d30faa1e3439e87a913dd2f0608181410a36147c34d821b064d2c2e50b84f91296151c61188db00b616740bd8bc1182e348c585869b16ca32ae48282990e522922649ca4912052b060818ac110f527be30f849f0afe151c2ee826b13dd26de2a385dd136a1e243c589b70f4a159454a861e8f1f1e3c2e784fd19fe32aa524c371065a0a645244c238c92285a5eec2fd017605c45614bc189560d2a5c0c121127d291e10e818c9457256c48c8d43120d285e02d8ccc93bb13dc255853a80b7016c4b0499b99261aca4c4c4030dd925ae14c8a1690a321ec081876d84c20c8a37ac2990de51bae39b82c48ba317441b186688c4f00443b645a398ae0e2c1ee448791fa0a64469447d85fa22a202dc05b0b32249a23acaf10ab9084e2e28a4683430684109824484eb0c0c0ba83e0822310fc5c040f395a21bd4006409b820613a202dc09b08fa254c079895f0136189c2db894b0b46172c40185c900b625044828c3d122e194c0b989d280b70444461895f1282142c4828887102209d448b8315177e121c3e084f313821b6c02d40f392a6026c2e588030b9225044a588c301e6040c2bf865308ea33cc46d819b12be245c18a8bdd16aa214223ac35919cd03ce28586971281026e4a985a301e605ec23a896b0d3e1fe432486690052236c3c784f901361baa4b5c5a301e6266c461891712d624144ee864911b525ae4c489410a3e146c4b5498981e626242d1499b8a1626266ad89408dd71bac48240f381e6254a4b5c6290d3503ce079864a90a3257c2a38887109e20444b5854710a21f4c501899a90a31cbc40b84590e520aec1f9829d13111bae375885092d713cc6a6896b1781266e3e3811b132f0de44cb49698e5e046a112c5e7080a1592079c94b1186168c2a380f3044a2502375c38b071a1a6a112c4b1044a1aa448286eb0a3e146c34d85f312d11bae2588d5f045a1aa42bf879d04ea0a2c2ed85f10be61a6c0b6899b11e234ec51540f392be151c4618887109e20442bf84cb122e0c540798c23120a30f459e8c3b0b861f4c3e884f50e7a015c36e87670dd610cc23f85e70ac91bae2a38769054e0a9435d83f308061baa611c941044b12c46af8d77044a146c61140f381e612b46af894081e7257c4a0850b062a221c42788110afe089448283710666121c27a84f30db6016c3e987d10e7a06dc28b80f280b70dc4443884f13ca19bc2f4805a862b1efc4b58d7a81e71e2c3a287bf0dc21b6c391896d028e0c540798312890f24141998547110e213c408857f099619746a287c70f82121c2f4878d1a9a14644b686f30eca0a9c15284330d6e2c8c1f986ea844b0d646c389a51776137c3d68445043a18a419381090449361e329821513162edc19387ad09b62e02679c10319e5361662b8c469b070a9c5914d81811a023c1de434d801a0d3223cc4790ac911d62e3843f095a13f423a4cab988e0d6c6554d7f94062bac3384d7d86b61e3a6afc5c902f6357a6bdc5c5068a196a0dbc1b70bd221c26bbc359188d09d625886a90f3a172c13a479d80d205cc3ce4d61842a01a26afc5c9087e13dc23a4d5d806600c42b44d5b89f21a74516c4b10a750d2e21f847480bb0d2c02e426b8afe0fc4516826a979b08cc5e6499780ee265a6a6c3f50b8615626a5c6a91a6b05d464a4d2b829a048c0bb4c7998f20b42689c4af00d1341628f84e299fb289c45f4cfb89ea13cc36c4c6d866631b267cc0cb006d15362a6856483a3018467c81d119f929263a387d3062219bc1038a4899f3062c0304cf586720a641884cf398ae339e27385a9064d337e338866d1ada17746b44cdd86a208dc1904cc7938233ca580cb0112c132e626e83ef00fd32b667a89a4991314940804c87873a0e6c0074c2399a2057c34d4c17888e0fbc2d68499184518565c0821d031a11142d782670c291b1e363866e964f138c26f8103087601a2568c10b134a295419184e90ca604d4232850894df0424003ca55000d1e76329853e8e4b0d445508ad0800f001c191469b801a089234bc1410ca713dc67c462999a211062f98c00883f0e2464443f987162c9a13ec6e50e4a09f21b3c4410021094e0338c1683bb08fc1b4417b82f611bc135869b03ba09ac12983670e9a254a1f5c011021213a21b3c17b05aa09ac129817b08de07746568367002a) (ReplayFast.packedGroup 6 0x23f44a288d3117623a438c880f06fa273456e41258d4a02f60128654814f029c09280bc8f5b005c0d6479d968235023c8c6f50f22142237ac4730de91e4609a812f07c11bd6235863e8d7b2304481894911b2245457d86bc81fb22bc53f88cc804b03f432280248dd70a6446b44bf84f21d2a012c02501fa1bac37a80fd0f222ac4347867d04d2176c012894d097e25242dc87ad11aa15fc45e879f122236745ef4791804a24ea37ac0250f5a2354012894f004a23fc25f80fd03221bae2cd89208acf1f144c3426b9822003409542239196354446f413b832a04ea012c7ad16c6297c13584bf01fa1bac2cd8025120e231447988dd05ba06e44aa8c7312322bec4f4402581fa166c60e8a5f0afe28a411186810cfa0dac2ed802509c9088e34786910de900962dc85470b3615fc2b387910e521bcc3b489dd00461d1c3e387890f2e1e744f08d5d0446232419c8a0d142a197c42f88b109ea028c07780248acf1da43cb87190acd28a62a3890317ea2b943488a228dd724a43d684bf0dd623e425f87ad04d603f4348867d124a16e4340839716c6297c5dc8d39092a137c27585470e5228a44674bb9977224f25b1c26b01fa1eb425f8aed198a2ac4347836b0cfa354c2cd8da1120e231446e891919262d8c3028cd69b43176c2bf84e597ea16e454488b311ee13944654a8999ca16e42a38bc115121f1c3c6873d0e5227842b3829903c622ba5fac5471206230446c891505322fd26a9c9290dd7249437588f8998b250c578c93f11fa1bd62dc8bc10f8e151c24387288dd716e42a38bc10dea1f02135c0fd04d6166c25f8da5125110866a98caa84d709ac3d68a5f198a03f425f8a390d4e16844ee879d044615fc0008c1719562bc44ae88c111de151c16e81b906fa2b9c375426b81fa12fc2d087ad1472331421084eb00021a9c4ee879d044615fc1358c1688430bbc35389dd0f3a018c627853f09c612942108a2507220b4260bc907102a214c445895b118a258c4e18dab0532151c57386430de61e5c3e887330f1206dc1128b2f16a62bac36c86750a321b92135c0fd000212fc3d68a3905de3314655833905322bc42a386f112a226841358c1695e30a642a381210b72231c5788a14982f1a9c2d089dd0f3a151c39487c70cbe229c2db8175182e150c2528da09aa7354c46388f511be0b744174a399a6633646558121147134ce699895c9b57256c2ee89629a2b021468a4da98d4e0f626d3c4730bb13696560892a975b16e45d649b792c6270c4db4da18d4e368413f8cd107bd368635385a1105620dc56a85af02da08d41f04cc58f5a12fc6624cb3801e32ca6c5c4610969360e13b8a8e9a7336745854ce7824224aa115c22b0cb132ae664890898e71a44340867d0c0a362a572c8c111de32ac5724bb98d221a0433e839707321814585c00d001e00443c34aed8d221cb2560c121124912fe25f80fd0b2a24824b4c8d510fa210c40288bd11fe24446978d4905c225a225fc4bf01fa1654494499d933a269a25fc0fd0b2a23e42a380fd0b2a165c2bf8647116e1bd446787890f821cac14c8339033628fc25f82b8934f1a8c2ca8597008a0c1c0ba80e30a862ea40ad8d38933b0bbc2ca8597008a05d407180e50c5e032c27d80be8f5b191c07e46638c8e044a2cfc7c70cb5101627b843709bd06ee3028da681470a7c2a386f10c861e443cd83f507e615942b381bb080a06f44d380a312d90b56257822c83430b7446d414989be052427440fd92a60b543318ac10c0a181c34d839901fa1a2c34040fd85aa2b0433186050c0e1a6c1cc894b0a8e2c2c2cf890512b2257c2dc899d1776138c26f810701fa055421f85a70f5a2ee403488f1050e0a7c0d0832b1682196a4cecb0b12b2257c2dc89050cc62b0430286070d3604e42ed894b0a8e221c408857f09d619643e387c90e7a1ca41258565054a360a16ac953133a19243318ac10c0e181434d89171296151c585859f120a236c14c82d509c6193c0738155177223c4394836d0e8e335216ac2d5133b198c48b894b0a8e2c2c2cf890512b2257c2dc8bbf0f8e369456086070c0a1a6c1d3894b0e7a176c2bf864b05ce0b3c0d888708cc7198c4a9497d81662bb2331cac1133a36844ce86491582198c4be84e3122e241463988f106da0a7c073894b0a8e236c19687290e8e0c4a639cc7319cd198e4ce866315812676585895912be16e44828ac10d0a26744be84e318be039c0ab88f1066e1a6c1cb8916933b25644af85b9120a252c2a384eb133a19646c987c718be36926d3c39707321a6a19bc29f06662efc1b6833698bf317c6478ce799ce1a126d2c8f1053e1ca26d1c2730bc22a3a65fc49508951af648a88ef14d623021dcc085197d09261d2868482770edc1dc824902761af26d0c68b0cf9367e24c849507de02026cec695156d366e6cb8d998ca6137a549c6531526137a6cbc4450fb5317e62f86849b2b09a41cc874f0efe1ecc14f85470de5324e34082691925364e22288229b2334dc0668bb89b1f36340718ba9074a30426c6c15102b6038a5a7c00d001e2d3a655ccab11dd267621f899c9b170e5c1cc87b09b130a1c1eb4d87920e23cc14f86f29aef11cc26f4cf399e6252a6afc3a315a201f2210c14d024610826adc46509d1351626c8a549a8717f433f4bad853e0ce45d64d3b9006))) (q (q (ReplayFast.packedGroup 6 0x1a8c36285950b6e19544ba87c70e52297c17a889887a7191414c84fd145a147428d851f0a160aac3e286a707a6258c37987690f121f444948c2312b636ac33a8bb305de19542bf859b033a305a611c1930b2a308a1e9c51f0a36147428583d305321bcc3b487c10fa228fc02e8bd3045e13cc2dc884b101a220c6bf895c87a70aac3e2819307a5308e25880091773010c5d141938d4e10840ba830717ce165c0228ba901ca038c0658c11017e0a141c8819287a70f4c2ca889c87a70a6437987690f821f4451f805d17a608bc27584f30b6e0f4c49588730ff620e46bf43d38d4e12c44e983d316491f1614c82ab17721bcc3b487c10fa22f0469285b718461b143e285b912b91b16351859509621b12611c90b167a24aa2abc2830aad28b65168c1d8a8e24ea556c6a5060a0a34564852b02be2ab2536c63d14da18da516c93b09fa28b46118c1d184e30a63228cab120d309e6118c1d0a1624fc5c089449847149429386910c4e0e5c33f860712792fe61cb8bf8983b22845fac91f17cf0c1c5924be5872e2f7e3468d42971701042cd8adb0a5605740a98ace8f8b1f145864a2d89fa28b45c58bc58c8a241a5c5c4fd145a142c5c58645177324644648962971713f45f88a2d91fa28b448782990de624fc3e08976945b23f42858299145a1ca43e9890f167a2512516c93d0a4a149c34685ef0cfe0a6437987c10e56243c3138cb11016096c2db88bb0aaf165c31b44fd817a252c2a384fc87a70f4c31f44fd89fa2e2c05e89050aae1a8427c8b6f1151155e14c895f06721bcc3c487c10aae25644b285b90ab212e432f45578d52249c69a88a889fb2e2c2ab84f9017a245c4a58a2d12a613f44b08a2b0d12181c302869b11522b160b5853e89fb256415584fc945b13e434e8a2d124d155e05e894b0a8e155a551c4b11589155e05e890512be245c1968b8b0532252c01286f30de21f04395879b1152196c4eb84bb056a0ae449382d905c2063c4618041040206c42dc855712b215a42588aa2971702f44a04b818bba1f920cec5bd033a26d219ecb450679271663389c48dbf057c36f41b5853a06d25bec5ff0d1e19f428e85210cfe057c4f8857d17b609842da8cd108ce304a4b8c2c7018e03144b840f3821603ca2b3c2db0acd271617e8d908f7b27143de4b738b02368a125c5810495269e4d3842084fb023c13e4b63871632da3ecc0830fb12b560088ad48dbf020c64645a98b521b7a5afc6a51859016610e8058969f00445a741b78b0606da58fc29917152c163038c2295f7148c6ce4aed8532330a572ccaf17752a262588c2694730c345e245d18d3e1742515c51d16e527a60438be492d3053458246bd84862d7a357c30317cd185e046808f077d13962a38728817b191405e43358602195217dc3090ca9088e5148894824b0ee434240bd817a253409280250446139449486a70a8e241c616895b0caa160416c82ef05f60c146c388dd182e2314395833489cb185c4944223817a25342a38907024a0094111896309ca28ac3e88ae70001139649484818d461954576848084472fc405ec12509ca02f4012822311fe32ac30b88f88447009409284e50842088c45144218d4e0c1c32a4223824a1394353802504460bbc32a4223824a139435380bd004a088c32a892519ce2ac433e8397078a123c69c42238a8e049427286a7017a009432a82d905f60c141838a5f0c2e088c32184210e66203c46046178d4e1954183830500862ac440c8d9d072e2df41e28429094a00443f744e5817a0494012861711fe32ac34784e511fe32ac34786550c8e307418488988c2f185c35789208c2f02f409280250c2e1abc4a489110b720ccc5df87c70f821cbc3a186bd13d21a3c3238001129e352414c8d2f00820c4c51c8b108d7b16e45df87cb0d9a23ac19b8b6101ce22f418480410caa28e427146af824a02f42a389690a8e049405e86af0d7928e629a8c2908591af630b80bd004a195418483010d7a28e42c0867d0bb62a2230bc617114527a632a864705e6352230bc125017a151c30b896989ca1abe34786470002339414c87290f8e338c5e085b70b721abc4ae44e5817a049401286550c8e0bcc51c8bf5156219f42c0836b0bb6139230bc547017a191c52f87290f8e2f042dc88a6817b049435180bd0c2e30b4183889c8c2f02f44b482f5024a00944f4861692d302f457288a306020c244b4894f1416251a572c125017a151c0128ae506020c2452f87690e6e0fec576c6a30962325429d80d918552b960128ae50c2f2274240c6a30962150c29d812f0ca605dc0428083090218fc31e85cb0c2d2b963518ab1135617f41d481510a8612c444e40bd824a1a8c05e49e98d462ac450589ab19120e941d389e894530b6c44d4125824a2fc447e812515ca0004514833915da1f0432d8af18b7224fa576c69100021a041b5867d15da1d0c50680e709d212546ca4ae595ca2fc40924ae58c8e28a4578893a94d72d044bb4a4d853e1cfc5354a29824a282c49e49e9801a004460c8cbf00ca11945264125824a27364a1893b17022512466c041180a301c21648918e52046a092c93b128a151c092890f128623f443c883f1002191c469848715ce1ca43e887c71a522c7c59e8cb100ee35ec2f485191121232659e87c595ce1f42092c647024a0b6418282ef1286) (ReplayFast.packedGroup 6 0x98c1c2cb310709350602f8d41075935562ca8ad303f21e0c2f9863c981f13dc21f8d5700be303c1d64bb1976218446aa4c8d8b0a289a5bdc3ad0a3e04245bd8c8d152536866688cff075a194c28f81409b3b0d0c13c81b90acd1c664a68963123223cc46e88c51b561c6414b81b9022136564ab8cd719e203f46c8497192e2231a07ec66f0fa21f543e187a90cb632c41a180fd11b136464a6895b123223744b888c4898f246446e84c715c30a5c5704367894a101c1b38d069b0f147c6394c7b95a2021c661807f034f31ec0d38c17982e07724d3c9a70a3e34d26bfc32b1af719c430d865a9ad32e1c1944d5f8a36147c5854d5d851e08c411d832081330d343da80990efd354e12081ac9aa3194c59347af86d21eba6a1c083010e098c4bf8329064207fc08181dc9a83096c31e4d39934a085c1068b2700fd09fe13f85a28b431a9c210830702ea2ea40fdc5a103f60f7a69ac30702ea2ea2697ca2d19be1f4c3e887c3119e0a5c3948547122225dc4a44d2d8e5628ca64bcd790fa21f0c64b4d259582255a5b7c6a716dd2b0656089209a230c1c0ba80de9a1f24a427584f70ca6315c673838d07162b54682c36b19fe364c2db85db0d8e24aa673c6530b3a2a6c65b4cc9914604844534cc5934a137c6918141196e003c02c8b65047e185264bcc971225330e2238bbb0ca61af46814cbf9ad204846b64cb79a9e111c5dd84f707fe208c3f08d9f082532c66878910995f33c43374c9792ea235a649c2f5170d323667f82150d7a0c9a263ccf1098d28b647a8a2d11d5018614b82db00c131ce4bd810915a2359c03e497b810602144bd4c4582120e7452a86531a0930861c78680981b021459548d591aa237c62288dc9807019403185d897cb20244238881131d135e0428083021201f41f5822108ca135a5c0c1cb04051eae3d589628edb1db419347ab97021eaa582c39b0881287631f863504ba0a3a4a3c2c715de34b2457c60f18d11bc62748c2109c516c667885b10fa61cf4378481f928e235c4a88971117d1e461cd8c028e330b6c16f88ae8de330344a3467385b628722d8cd650ce516ae1cd839d15a913f611f81ae89670974101438586420da6121836882f3090c4d44111903e19ba030c9ff0cb900a601485b10d4a13f40308be519122c12030c93d09fa00a42d886190c8a018449d817900020ec441f8945128623a445d87190a8e0a5c0cd858305ba1da437887130e6e1e5c4d0811082f31914352828d0b2e0c14556879101360504271806700c6172c1a881090c5218fc1f0860f09661e140bc4111836e1efc0f582c5044a0e1413e4061805213f41c482ef059e0b446c2806500ce17240888ca900c2325c2cb8aad0b5516c649e802909fa191463986910b62009c582cb050c4d31ce32289cc985b0a8c35d467399e219ca055c0b9019202aa4d4c5d91b4e26a2014c6470051295e3078c1114ae1eca615ca550441309e1b9827307791536201854c832f1b4436c802d032e07ca60bc10306512c162938a1187461a024b8ca1114291f7e14b837705b625c2014c645005213f43ef88d511ba236409088df11ae009c2d888650ffb0e8c58240278ffa042c0134b058212359c041852712f6357a575c3a107461ed24bdc44707d51ff6303821b160a111c2da45b18a4a1ff4222860512f613a41298da7063e16c23efc943005227340148aeb09fa14946028c07121e24ec60b839f0fbe1a0424c864d0846247a575c93b005213f44878c17073e24fc2dc858112ee1f1c51788bb05e62f5416881cb15d5305e2a3893f11d225dc14b8b409813094c6d34bb38742181c6004aeb9822149c5954ae3852e1ca24dec11d14aa2ffc05548918ce219b41b585db103504c614b837705b62242014c64500022b8c5758131128a124c28584fd127a34ec01481030b6e139c566832306d6250c4de8cb095d704c427e893d0137111404d8d3a82632b8c32284fd176614ac674811d02b205740af8acd06522954273836900ca04c40558aea976713f43228b2b0c4e24f431485cb1006050456688509703246c47a82db052e0d0c4a788c712ae1eec2db86289657020c08484e309d2119456682530a120c9c09980f315d72bac225801704412bae223821d00f92b8e27e8c090d1a322457185270c4d2b8e3468c090d02282c43483a319d928b668888f29193188c2dd84a08fcb0a7c57141bb8d0206ec33e47c5840a080412c81de89fb250402d800086930e945ef405b89fa091c4a5890506921f142a3851d12c2016c4a5851d12c2147c28d869b0a161f945c089588fcb249c1428a8b0be6254a3e2c24709fa0d2428e89051296142c2a389611192245a1a4c941048f13f45168349048e151c47f42478a3a146c28f82470a8e24844a786a70556308c0c883d3860a2a32123c6450c82147428d851f0a16151c402887d0efe253c488894d048e34bc61d8c3d0ce213cc27a87d10f861d145958cf50dc21c8c5f0434989fa28b428e851b0a3e142c1e988ff129e2b9c3e887c5069219144a6434985560d240c988a2869323fc19c894f05321bcc3e08ae70fa221f4402884312922f4c3f2865d00ba0d24338845d0bc62baa3e2cb3d12211b162cb82fa87a713f4516851d0a36147c1e989090e9e1b1432288f9120e0aac6118cc88d8b242432288f9120e332447b89070556)) (q (ReplayFast.packedGroup 6 0x2b440048c731776247c2c781f9007607ee40d8603001d07e66408d1c834f15dc0e9818b1aea2fa2095c57d1a3a062c6ba40bd8af625fc2ba403f8b22103c4d8803e813712542488574813315dc24c857a807f103c01c857a801300a4004868f0a3a2ac405e83a10746069c00dc00917e2191c00086450052147405e830d15620e8c347867d135a0e7c1d08b510132277400d84a50c0a125429d85430ba613a4275865302160c7c652831b1a5604ac14a8245031e06ac00b83fd084615fc01f8911106a21bc45a88e3070e245201fc3430135006e1d183a11822003400d812b007d02660048bf100021914014851d0d1e19f405e8ab1073e0dac5a880990c0a12542478cd70ba6137c2748543121613ac27b865302160c7c18d816306860ffc6cf802b0f961b3464183bb183609b466941a79912282c0c9c86919d903f63d38cfc8137335c52e8a4f0cc102661d183a1161500fe1d183a10f05006e1d183a106d621944348aeb14ae0044006877f0f620d346ce80188013000412386470c8a00a401f86a70132002428d851f0036308c56a827f136e19445b18c5709ee15140ba863e8037006c1c58b0a8037191c322801b03261e0c2208922803724a449585a11991002601f809900521a9c18686470c8a00241e98b5f13ba026c1c6838b15aa12941e2853b0a86195432981750035026e62b800715a2069c1908109020618342e98724801300fc04c80290012011407e89a71246026c34b85cb034e18a41c68782834f07446c240fd861a00fc04c86470c8a00244948ac1082d002601f8099000219140148009145a0a5c07e836b071a069c52e89570e520d9a0d3cd0f198903f6014803f0c8a00244948305000e040c07e8c5700d20a1c6d440fd83a2349204cc0290d4e0e2417789f7059e03f404c851b0a3e34da04cc2ef071200a435381a7013205d44ee8c5707b503f612f825906520f7c0ba8b8681330bbc1c480290d4e191c00381a7154e10840ba899d03f6039201fc6470c8a00a407e86a30132146c28f8481007e16542588655174635040fc830b01b22bcc6a2865283f316546a08d5503f100fe24080290132147c28d850b01fa0004322803f1abe24a43d58923088218a41b585b7100635ec1958850807f120401480990a3e146c28580fd0d4619142cb84c7007e1e0c14184db08263504653805f095e07fc2ab82410bad104e14185970c8e19146a184131662155a26dc4410c52086c1b585b7100622ac4568d7f10f5120601480990a3603f435184810b2a12c432a8ab517451206014809901fa357c582892288270a0c6a1863708da1ebc2eb4099805203f404c85950901026604c8922834f001c5c382d0813303f432280290136069c34b82150b96340c4c586290b5e283c20a85db1512104c2638929125602640848c7309c60c9c1b584eb1119131e35186c48827026c3c1810918e62a4c271836b042a172c27588ab064e16bc456832b0bb622220d3c029160a3114608860f05a60bd43c140fd8002191401480fd0a16069c66b895512ae35e43e887c312ea32c2208c2f30f21069e28f86450a362b5432384110436069c6078da100be14e20d3c3210652040c26c84dd06d22ec207ec6450c8e000407e8a5d034e28b414b841312ba246c5358962882728b452e84c70e5232fc1b3c7d3195d069e07e860d034e19143238029188a104c1b5839b0b560d9c6ca80290c8a16ac252859b0b52042c18f84db1a9e12440e384df1a2e194a2d4c4e309d21fbc2488422882700a43228c4501fa18340d3800715a2104c2d444db894a341c50784db189e108a2d4c64512ae191c4aa8cf119ae207c658441385e61c743ec8bc906ce353a07ec6470c8a00a407e81d108262dec6d082690a73176412188230b521db2209c1d1000e2b440818c4719860da40ee86151a9d074603384f7028104ae0208309025503f601481a70c8a191c0008c4503a2104c1b585ab094a348c22284eb09ee194c4118cff0bb626b42db853901fa253c4ae8971123514e62cd842308560fc40208cc9129e25742c08ce0882700a43228c45034e191c0038103154e104c29c8d23088a13dc3298c4706d2340a29ccad504363004190897f18f507460148645188a069c323894d1b5607442d584a51a46111427b8653104633fc4d685b71b22166c215804111550746322894d1b5600a462281a70c8e001c55384131b2216dc0e882d719260b3a209c59b05e61c7432a82d11a4614e40c18b86834f191432380291252069c285851b0a3e24ac56a8d2f0822335c64b44118736300410d897f140a0b5c16782f51089069e32289291a4a00a432289290c8e322c0d3841108262ee45dd41a799ce069c6078b7b1b420ffc10d85d90482090c3f08cc1176e1e1a0d3cad11b0e32dc6628a9b10362ee44bf81a699cf339c6078b7b1b420ffc10d85d90482090c3f08bb71a31339e5688d87196e331410e881b0ca62ee44bf8d16991700a432289290c8e311466284fb0ca608545dc85ab19ce2b441b481dd198633aa5dcc653042a13ec27b84eb1a0a111467383690b65006e2bf801b0b6e33fc66b49b78d4e0f4c2108bb884ff12ac2998c5704fe21440344725812e01a43928c8b1a9e0d9c56a463f915a3324455401b8086006c6648416803725344ad801b07e226da0fcc59515a607e43c1863d0c7e) (ReplayFast.packedGroup 6 0x2b341108bb6800f0504004800701e6162435185f70952026c31e8635047a36620eeccd70fa21f0c4ba890a835f06c40d78aa08357036402140f3800e05040ee820d001207742c8858f008a03cc0a080070356021427b865318ae084419083891a6a22720eec14101e6002400381ab002e026c21084df0fde077444e420d89be122462740f3800e0024106858f028203cc491420d8012050400381ab0c8e005c0798087010a026404d81b10392075426f83ad0fde2a840ee81af865606ba0eec4a5088106ae0048141000e03cc0438645035607742e9817b078a35bc0858ad109d20e2424a853883bb002404d84df09d213dc0858081081a0fbc2ba848f07fe06d621086a708560f4c02141ab8012001c0a080f3035609fc00441ab8282191400480070c8e03cc23b80870132026c26f84e909d613dc32980e7021602041f1840d07de15d41f885db091e0c6c0ee829503b200044aa8cd70ba60ffc0d58659048a10ac3e387c90f960c7c55a878d0f520b4412380c306860ac40da820c83bb0ffc0ee842a863715d42ed83f101ce191c195831b0002335c1ff842b03ba010c0ec895505ea197416887c70f921f2c061878d0f5206d412382b1041b083444442b192ba29fc463420d8f1a091c3b984c106f60832123cad9160508361bc801f08b2211c440896e83f31e342af82b10e51077602088a481e711143008d9a800f050400480f30b1207740038017139e003c08486f0800f00240a080f303ba1a8c2c483c300720d9c6a884f7000e315c145820d00220e343ca8a96800f050400480f30b1207741e180391aa2001c10683eb14b60fb454481f8841b1624041820d08d60c820fcc007001203cc2c4814103ba0f0c1b384eb0c8a15d405e857b0bb617e4084832300020dac1ce81d9098e22ac45688890686242a003c00901e616240a081dd07860d9c27580391aa21914351832b04761af431b85db0bf200441f5810907da001c2bd836b073a076426388ab111222b20eec5ed0d2e074610a85cb0b5d04ae00b801301060e34309812a835f104c4954189830e06242bb8325064103ce0e8814101e6002413f80170de2042400782171ae2191c322846b0642077411f86a7035e0c1432a41dd802e168422584df09d213ec08481dc83a30744004858f01e6248a0e8c0f30012091c1e1818d8076102449140f382820024079818d0b1e19140e886970c9a1bdc0a8800f1ae209045b641d198e607ea0c6c0f3043a050432280090d2e191c031800103a20dac235839d071a0424271832709d60cac3f6823f0bb606340e484be83a331cc0fc82411ae103ce00480f30b1e16442bf81410c8a074434b8647096a018c2408567017e135c26d860318ee34443c14567934a167400686bd16d9136e26b85db0c0621943d887b500220d345a7879f0031135e4038447104512063228d8702a219342a140f38282191400481d10902361c1c680f2890311ac5688039088e0044301882281e700240a0864503a2191c34b806309020854041897b1b0e01f432780f306d6056c0a8859d09d6030419587ed0002176c26b857b081e2b3c25fc4bf1112257448d88c70b722d7225fc95b17b2231448c89c3052e0b6c25f44d7800206c40ec8acf125222244ae891b11ea16e44c38b4300551206240846b03f20da46234481873a361a1e1c10b09ae26920a0c00909b616240a08567002e273c24080850bee0264367857503aa318c1d686a5078618f22d0c065159515f65ce866e8acf002426d8589090217dc04d857509d210343c7450984a614241108135176d155e222855689b7191424084db180a301c00484411245155e30089b28a7312442e044db80122b1c2228c0909bd135e6ad8758890305040048481071a135c23544818902135e6938008890319140a0800908d6191c606446b817a27c44d68576864b09a430941ff84ca15f20a0c1410c8a2b44004858903fe021404385f70132026c3678575081a122c04081c903162a841948103064a1a9462b8d770c690c962c48d5d14e6191c1b441ff801216240ff846b0d4a191456880090b120c9401c836704a6135c05e801108120a142fc8a6c83ff00242c481ff08d7273c537800e83ff191456880090b120c9401c836703fe0fb41f584e90bf2040c2bb850904b211cc2358638807300e401d857a86cf137c2718109017a0fb401d432595a207e42f68803100e040c4e341ff8c8a094c00485890af615d42fc897f044204243238acd06490506004814103fe0d9c49e4441881612121e2c40d12e507fe0ff893c84ff163c49141ff828200243228c091a4e07e20a0c009028209fc49e414183fe19144d2800909be138c084814119de0f146b7844b0c8e35c403381af0b2200fc46688a0878b34e45938351064105060ff89a500122eec0a08351153600e401d880700fe15ec415891e83bb07746b841ff83fe00240438085078a163c36786011279104e46b88ed122625446b288bf04f2159a1e2c1ff00120f141b38922878b07fc004827f12450d9e5638d7d181109fe4d286011776206c04041ff801219143238ad11656247c2c781ff18122b340fc832119de091c10b899483ff002448f858f000e040c322864716562b440ff8cef048e34e4204803b0642077461b41f995a231cc5b68011001e00ec0fc42478af615d4133861283ff))))) (q (q (q (ReplayFast.packedGroup 6 0x12de0c581d8896b1d342ff83a717b5061e357818703bd12ce0de887086cf03341b344918c1232d2240c9590b0e230a122c9410012075c01c80830c16294c33e83a5072e1934122447d8f861d141998c6a888323f4474836d121d109e25b8426883f360439386db065e0eda18ec32f0db5075e29385250c4e0c7401386071282002420f8bdf173e1a44343843b03ae23f44a1890f088224fa0ebc009083e2e7c30381d70c9a15da220c8e911760a7c1b68b6116661d4a21dc5910325107e00486070a4e1494132826108d62f8c2da858f18610c7618e895300121a44533431d863a17f44a98009187e2f7a18ec95112a600e400486471202244c46b841f063a22fa20fc27905320cb40cd82e1105e1d2c4aa836b0d0e316a20cc279118902be0e680ae863b164418e44138106021c235874c864b24141928916881b073c2bc43c5878a13a21ffc8631332217a1f5cccb11b50f1624883ed0de10f0e1818a9c821b019421d807d02190e163fe869a84332d142f5821886cf0ba4168432599e611f44614289851206941024107820e1bc2122c685024a11aa0fac28707ae07d4122431f92b623145138918863b182c56b431b9a1a23f2158c90719aa24620a4c14908961bc40328a24852b1a140ab86f109d20fb42ba427f81061a140ab86f109d2005c1f685c0824b1824092425d8bea26aa123c3a518b5085e170889280c30d0c030402b868600ac14b82db13fd08462c38bb483f722bc4bf84b283bb0ee41d489f117d5074e6a488fe835f14944f941a78d22149c55b41938c062b5a0c6c6011b2506260e782f305922a0205ec6030b6900e600380390a4e0e8c5374039800e002405e85250072163c0c68189001a0e844c8418d802e003c207860b1549062600380bd001200e42c785250312074a01cc007017a1494004818d007200341d081ae831b003c434860b034d03ce1d08c5a8073001c05e80f30a4a002401c8189804e248a079c007017a149400480f30073004401c40f38c1601fc2048574817b02f40038009031206340798193001e19344f94193817a063400480070312064c0e9c01118de2f6a0c9c0070012182404083c514a230120c6c009000e0624009810b134a00342748609088a10dc528850883130e8452940f381e6003c00480070c121b3c2ab892281e7001c004803901e611ac529801081e718242068574817b001c0048b7d0d1e147455889f30742064a01fc7390ce5001e00380bd0a3e002401f858901e62ab40af81090106312c0c485ed1ace2e220c4c0bd000e147c49e40bd81e6002401f85890d4a001c0bd852b02f602f40078246817b17e414287e308da14cc2d1403f800e00fc079815f021202f4322851f0a1604746c28a55065610fc4d48b3b0b5a13ac2ed8943128a05e651b866c825711bc1ff40bd800e00fc0af8109010603cc004829501060214309801702562d5c0d3403f807e1914003800902f202f42ab800e817b002400380f3007e191405e818902f2189c32281790b2235cc249849b158e365c0ec85b5106e26a41c482ef063a35620c4c17b0a5502f600486450a3602f42c8858f02f201143078c110f06107c69a40bd8a3611ac05e81fb0a360974123403f8c8a002413f8009000e05ec2358cef0282281410680bd01e6191c0c480171ae2074c194832109b2137462b85d309fa0c141018419007d0626004800702f611ac6778141140a063405e40f3800e002407985890c8a05ec0c48017139e003c28f810902be04746b38647159a168450f41898012001c079858902f6191432381890bda2bfc0e88ca90206077428f836683ff24641bb88f283bb11ac12e8be88313002400380f30dbe1624323817b0c8a11ac0c48039001a06be0a08a04831316240bd846b002214ac2fc8141041a1a8c1c2863682f7125c24d857481e7191407980070a160024323817b0312163c32881af0212057c6218d6703b906be004800701e6191c0bd81890b1e1644000850b001e35c410b817909fa0c8464381ae83130624041810902be359c30981a6831311ac0078d71042e05e460b818882f7002432380f3000e08442bf859103fe0ac40bc831b02120c7c03e8447167630242d6817b0ada1f8218dc00d00220c6a158c2b103ff002410885910afe191c079800703fe0c940bccb6d0c06086c2da84dd02f21db2192c51f1532003418dc7b510ca2f6c3d8834d0032176c5a7879e83ff001c28f80090422163c32380f30a1633bc0ff857103ba19441cd82ce83bb235c0d7c955035e335c4ba891b03ba358a0ffc2110012174c0bd80f3000e32f40ff8a0519720ca20ffc32503fd084610880f3000e14ac18d82110012191c003810906cf057c18f8039088e2cec5668322863f05740af89bc86370844158c00719d20024079800719de04240af829598560ca2108c00901e6001c28f80bd08d6091c108825d8c06086c2da8a05088e00ea123c51f1532003401c4211801203cc003851f08d633bc0a08a050422351c4308d008423001c28581af12aa2aa4671420d84ba09642bb41af998e1f020a0c25f04c615da079c6450012001c24d84970aea163c2c88d73010e021432380f30aae07541d681ae81e700243238007092e126c2ba84930a36021c04280f3158e208c6048471195a0f1431540f38a36021c04285d302f60f143158cad04a6) (q (ReplayFast.packedGroup 6 0xc0418487b50f6621941a6829704f20ecc2c7877f078b066c0dc854703d61c4c3c589ed0d950ece0078011001a00d401d8bed16150e162ca8b08867f2c2c0078011001a00ec01a857f17d90cc60318215076504d609a850683fb025c02381fc83670b8413c819b06ee284c14b886d0fa61d2c0d9878d0e5e1ca419f834116a60adc2a4898c864b30942bd431d9746021456d81778a76150c0978176857b1a9c1e94281930a167a12ec3310639092660985ac847f0fa45b3405f864e0c840ab805e84670dac190822883eb103c631808703e908a658c8a391a1508664738377121907d62fb8c7483c713bc48c41dd841a1f8a0ebc0cd02ce02ec06d41cd94aa2ffc191403f94260ddc01f87d2839729f4685866e838f35b448a88d90ce623ba0ddc5bb10b906b60cd85870b7226120d3c58f129e066c4f0417d936a18840be822903c61c1a0c3cc0b128505be4f6876904120aec14e86b306821b6206bc041060607341468c990d5e183c0b480d7048208cc11f8d8d03e9035e02080a5051a0c0c64c86af039206b206ac3030082061c10140a58556000405280410e422502064c529004e14aa052c303014a03340b780bb01ae069c06484a5095630441c881dc819303540528649034e166c2cc80c9199a05841ca85211389069e06a859b128105be06a859b060605bc56140a581aa166c1818041014a2ea40b7c1751281029606a859b0b320324181804102b605a40ae8ac30176077403380a5083605bc4a0850302c233320b7c15d0a7a2502052c15b03ba166c0b780a507ee1094255894082df056c0ee815d0b36005c4a084ab084a1fbc29e40d58192010406a808502de005c5f7416f860603540b48ac30192033402082bd0f890356064830300820354561816f0c8e069c6088adb080e12640e38013019619240ef8203051a0f541e486831999069e0b780c90606010414086af0406068c0e581a681ab03241818041017202ec06b81bb014a075c2148407182203541408b8083af02941fb822d00d20a1c0eb40c9860601042c981cd01923044205816f085602e424789f501a903262c98303008230bc064815b02d201f45618409017610ac214846903bb08b46c48068839b0734140820283af075c10183d7059a077a0ebc08701060a0410189f107ad05be1818041158610ac214816f08d208b46488068834f077c0438083034d071e01b81bb81aa06be0d181c70401069e20a801501a9062654081cf05910526247849b0a8504ee147825704b60c82092c10d0caa132c004800712121914000818912c623d419c89450d4e1a8c48d8b1912ba0b6c10c89770b722c7c3e387c10f960cdc05880b30e5e1d0c3668a33027633d2086c309115902ae1a183771432046c3e5872f0e721b341598b9b16d5028e39c811a804f02ac01381250a3a1a3c00481af031a2df40518149196902ae01381250a3a1a3c00481af031a2df401c81a70219028e0928027007214740048b7d0c8a028c558868f031a2cfc1b581af04ba1bc41e280170af619e40d881d90e6e191c17d8a5f000223b451482c481470494013851d00122df412e8951014602ac092802700122df428e864504ba1a3c33e85db0afe164466b891318da22fa055c027024a002401c8b7d1201028e092802700122df45f94027824a14744a980270c0a28ac20284b50cf9009e01381250a3a254c52581bb0cfa1a0448b86070bde1a6c1d183a703ae241447880a312bd009e0928689004e1a4c4a9851d0156317c24282490cee1a6c02d88db06ce22a2055c1250d261a24013895f0d2a02ac690851d03ba1a6c48288f1053e245c1b6805b11b6028c342844b02a21cdc19288a909ae363a051c139066625642ed89651b06252c4ac8887109e20444b285b9014502ae0928689004e241434a891712be1a4c4ac88f112a60a7c1b685ff08961d4c5b088c30e6e077428e874d167e2b9434d88a9070a15dc0d881c9130e201c05588da83bb04943448027120a23c414f8695122e0db44af869312b2254c28e80830c0e1a1422587370ea62d844618413004a016c46d88a9064a077426bc041124d104e0928689004e241434a891712be1a4c4ac8953053e0db4225875316c2230c28e8413070b164c493402792a6009c1c244bf8b9620cc31b41d783ae049225ac6931b2512460088cb28493181c12444858e9a0e9425a410d824a1474008800f0219112e092851d08f909fe1cf8680848b16fc5c141d789f2193a0c6c60b0cf905262938a60824b250401c824503ae00240a4874d0bfe19f43488b1d04ba063459f81250b1e15dc271825318122c6c2d7418d896a11145638d77031904964a081d7001205242ff867d00721d345728125081e19342ba4125807200240d78691024905264a08009123e2c7422581d702921a0433e85f502ae14bc60383c50909052613f8677123e2c744a0868d089600e400481d7180a301c25f80850922052453d86f0897f250434681d7163a301c602891f0896069c04280390012124437880e71226335c4aa8901066e23b2248c58f0812108a14ac591031109fe4a0844b03ae1a141d38085001209fc14a444b88962504004824503ae27cc65a444b8922250400482450cee247c2c786ce821b00343788c19001a043422544919282002412281d709221a1219ecb4519f60cf2259c5e10965) (ReplayFast.packedGroup 6 0x241c00089031956170447f8295116517e635385f9195623fc59488f88bf32f9c47c45cd853a02c415b45a38d120a4c5fe84b38a721a0223cc711038105f602a817c81470b6c051423f8a8e11e2085c017047d03fe2c084b280fb03fc03e4105820a01f205bc0b700f902e605c807c817f042c03e4015802a02fa087c015021d004e009810e81a3004c068456d913e0dfc45543c989de22e2096c1e31219048e096812309b507fe0ff8962863f006c45342bb8d222fe433e86810c0a15b2149cbfd074e0f2213ec68f04e20e8c1d083c884e31a3c340867f0c0e14e2118c2310bba19bc3e887d50f861ea41388585191a0c7c4c0890c84e323144c088b88463253447589111946139462442218b0a21fa0f7c193016907ae4fe8271153d052e3b6800c816b003430086ce81530e245bc87b706aa2d8c1ec83db024e1014118806913ee2f24054807d044225a42e68d7d0c2101ee23983db07b204bc11e80688037249405a8293003602d44a482bb11de01ec000403b8b0606e438987370f2e1f440f5814b036e00ec13e407b852e220c406864512b6151c27787690e52307c38987c70b86171402e86dd0daa00b40f7807b118107be0dc82dd0b0607ba15dc01b07ae0aec00043d7860e1a441ca82cf0d0219fc538849b12fd0aee49f80b500360aec4ae88c1060e19144ad89491106212c40686a702ea168c655838907ae0b3c1ef835109a5168e277850f0336160c2a3829915ce168c32186f30f2e1d7c3998789036e08942688b2f0f7e3534078898e8577006c03dc2bd127d006e05a8949122a2c4c32b82bb06122b4c2fc88ef0002006c1a1854712660dfc49f87c70f821a3c39489c112ba0a64655850f00f517e600085f9016a25242a38b13122a0a5c5a08a188bf302d414984ef1625174e16f85d28147028c4c345eb85be0a5c30f42bb91822c4c48a80b51292220c425880d0b06191c46c834305c2066c18a801b057624ca180cbd5073e1a3c340867f0a4614844bf42bb86fe13bc3e384270e5e116440b829d169a0aea149c01b1265071e0078948816b0a4c003895b0d3224fa003c613122a17e44ae856300020aac1a183010e5e1ce4003829511de35b42f581c705b6264c2628d7a800f1cbc1a182ab12ba220c42588c11a660b840cd8007057624cc25d850f17320dfc1bd80b50f81184e14986a7127d0c0648a87c70bf2257446c8975068616dc1bf8933000e240c524884c85270a4c17a8612852717e44ae8883109620344778615122a1e4c30982d906120c0446088d9052e0a4a30fc19b04b11856183861396522492307c29703361bcc696460d852e066c58b45f9927e2df44a845eb95c623ba2f0c307084205d42c7859114ce2bec02285571751174e1a182971475109e50082b28527066c589825982360d0c55e422382be11aa0d3c2050402011c12c8293006a019c2d98c13084d04962cd895d11aa069c46341078446225a057c009114a248c09285db015e041a092c0090b2222940138125052a174c003893d098e1782083c591004e1b3c2bb85750392102403e81070a3e2e2a2f0c645039619e43e845df8012164401381248ba7174c353893c8ba70c1400485910ca9041e00a8085020d063634089f3031a17461d1800c81570a5c17080aa8b830b844bb8343035a1f1a2dfccb1123116ae0a886f6842f226c10b88948b531814303800c8b4f098459c855b0179168e14c875c8b3b22e428788c68af314043fc450580ce018c28285d08ae3237c484891b118e003c4a740cf921a0dc447d4037819e00da272c50f125d074e52f872f09ca074a2b6c399001915ae0ba86a907c1032e23986bd01950a46148867e87af0f5c42084d3059d159e1428c9a8aaf1cb457d85568abf05d42a24325864a15d22abc521001914e629085388523126c064425b87b60f8412d82908a73148c006445b8be217cc006416f85c2066c2c185470f1627b450a855d170a116c1f9816e88bf117c32c44798b02177c23c861e8a67151c2a581c08a5f253c47a88c70a570b7414b8a150e6a267a294c29f0e7e2b72293c5af092a16ca233c5af0b6a119c224452595c2284a28ec2790b0e07aa0cec085010e0eaa0bec581033a16f40be4509924a24a4090892082af0c9c1908157075913f62ee827a89bb0e8c1d0800c81970c8c66e812900d101ee3518d790c8e0024338866d11220dac2ed82d11802032c066800d00fa110c41180650b4201ea0e6caa70399136e10e832689b323a442488fc83f731a404181fa89af2dd44af449988ce304c24c44b582ba2ea2040c6010c06003203fc38d001901f603e808100fe003224cc5a70ae912162e484af0c69120e62b838d07b911a60ba83c288a7073c2c6856e889717e42fb800c8837143c49b4227881621620c2c7470f021f1c1898311099e197c0c283e508a6089c57444158a8e22945be88a28827161c45c440d8b0e2312203c4b114c5101611882908033010400c43f7874a0e9c206800c84ab19b412a867087ab0c0c4ed43c9801a14845fd43b38d4e19521a6c3a700190cfe486880b117109ae0208bc28077280c2f384830ad500d611e8292803312c42cc842a80230a342cc8a8a801f0a644ea400d8d36003c008800d006a1e0c00c864704d50066007800d002200d401d869b0c4e2c2c1c280190f060cfc16c830705ea))) (q (q (ReplayFast.packedGroup 6 0x61434781010bea182c304818d0a72071c0064101830a00045f881010a7219ec303826314ba04c407e859f0e520a6414b802b060223b2080cbf1000203cc0c2868f0d0209a408081c7001a18140a4848f14ba04c40b1853b09d62494138890b18421cb40158a5f06722dfa138c36b12ee1f1c3e58c1f0f1a1b3414c8297190600ac156839f13c223aa0e3c0850b5504060c282690d1e17ec5058101001a29740988151074e0e8c29f8a5f157613ac5bf40f3830a03cc29c86070c16297413185fd0cf6142c013864500022fc466b80fd0cb61f1c3e087290eb60a6414b802b06020ca447380e709de134207ec32b06720c8401540f3830a03cc34783d3004e19143408afb103209a400684a5029214ec0b081730086141c237842481e706142ed868f004e0e6413486450002071c079827d073e0e8c5f889ad001a12942fd81490a7605dc0978ad30036141c23784230afe244c0988a5d0f3e03f457188b0838f06141cc82690d1e071c13885f50c12163c006865502a20b6429f84eb0c8a335c000802b0c8e2fcc55d868f0cbe1f1c39783fb101e2b4c45f4271838e000401582990c8a191c0c2839904d21a3c0138bf114ba04c455d86f30f82197c275812d0a7e14ec4bb8151094a12c424841c7800200ac3238185073209a4347827116fa17bc1d48bf102a22aec29f84eb038e2b4c5c783fb8532105439441c79576071c0e985b911090e663478680830b191c0c242478b722efa0c2c68f0a4200ac013824709660e64322800117e219fc33e833906d6142c29c839707f6101c2a38843100a21f44978ca3030a228c56981d2880f0e5c013802b06721ca437987810f8e1cac203833f09de133c32f842f0b6e33dc09844078d1e166c569889b12ee101c18f43fb9242151c39487690f8e1cdc1fd890b113a25dc263801a87331a3c1cc41c7922a071c46044b38d1e14842598a5e8a4319fc33e83a10a7112ce347827106021bac01543998cfa327429c424787322df4347867d0a72091c476439987322df4347867f0cfa0cec2c888be87332df446b84b30c8a1a3c33e8523067615fc2c4858f073112ce347867e87332df40f0804519ae0b04306831f082a255469a85c1122504061cb8399001a14e4347810086031a3c1cf830104fe19fc17a85230a7214841318d69150906363478c5b096503ce347818d01e614e230ac02b032200022e8ca270f9a09ea1c3c5d10d0104c630a89130c9e255c1c389531102211c52e88090cf204c461c467992a62294491884d0b2a23b417a86830ca9193e4a98923114a0e1c42685950c2a244c52e868d0d8a195400088bf05ea0d0c30788ec863b0c3c18e41af808206bc2588aa3085a0fa405c8cf901c1189e03284af08de1f9a30ac8a512a6185442640d38d520a3425880d2870f21344a98589070e193c48988a50842189a327c69b12a60e1c05788bf109a19e42fa89570c9e23b43438b9d11ad1a6e1c3864f11da213433c85f512ae176c4a989790d2f00e40154387914a254c426858912620e1c489842117e90e1e32788ed109a19e42fa89570bb60ddc33787d10f861a1c1c388d68d0f191c4a9467992a6213433c86838d4624f233cc93d12a621342c485b70c6a12c449146778d262994330c5390cf9194e1c68abe8bef17dc1134651868605e2327c923114a213449e89530c9b1a8c17a8b288c4f009c3238039015e044c015461f889618e230acbe712450e461c8839300190f66354822d07b60f640b9828b00d1184e29c8682821f043c0aa8012821f34c40aa810e8c23260449845e185920b3a2e9c02b1209155e2f685158ade12fc58d448d8a2a0dec33844278d2a2bd42ab42af8a8e1e2c3e1876913c20abc32d43d582ea1aa41ea438786860dfa133c50b0a8507e625886a903ba112c36740a3839e1ad417582c88057099c01583870b1e23e2015c89900022f1414b82ab0582123448180a3070e158c3f9886b106230542e988f715760b6c4bb85c10056109c3e387c9116602c44be81950e721ea40fc88fd11f215445908613155e1c340e0861e8ba7108447e448d8c2a123444c826711ee191448380a30ba622cc26388fc891b0e1c2c486a50caa0c1c44c40d182b60342051c64711fa13ac1c388cb014616242c8858f120622cc02288990c4e1a9c5b78175060e178407185450c220574246852c8c4f23dc2e08bc4814723f447c80a311ee108444c40a38c8a241c31380a28c57145c4ef46278582099a051c4ef11f6009c48483b111960e1c3f9886b106223841148a5f05b6028c12c81b1031e22642bb85db0cde2e74459830912cd09c614982708c3f242447087f310d620c447b822901450e1e1c388988c2b191c4654387870e242447f861511ee151c3f9886b1062191400082670262241a1c3c00911f623fc2a3886b106223e40008bf109de226447e868f15a622cc1338387052e240c3948be70f8e34fa30ac8f917ce30a2309c68f15a6226218bc31712e90bb60ba82ed07bd17e61bd8a76869317941bc866e84cf23f44708645000217e434782670c260d2429c868113560e9c2fd874e8c2723dc48389030b8222cc47c82f31519099e34782ef0aae0e5464e8267059d1846353800916de2ca40ba851b008a03942a28d8b172117e644c8645120e23f447082f50bf223dc30886a30caa165447c46118c8a) (ReplayFast.packedGroup 6 0x20444b7420d8c6a18dc2bb8575095212c41068bbd03b109c633f867d072e14e211bc693046d001e13880070f860ce417f837f12710c2e2cb810d0ca90bfe13887c30cae03cc17f4271800e009c2ef805e80e301c407b40078616001c3e18a75127e1a943e1830b14ea24fc13880090f8629d4192830b061a2f4c49e85b70bda14542d7430b800e1a9c138800913da1f0c1858a750caa0c962c4831e86170b6418283070649001e1388009049227b43e182ab121e29d448a85890d46195416c880f116a001c44d427184921f0c32b8271025a28fa138c7c304e20c2a192c80f112509c613886b90f86227c210858914ea24ca185c65705ff061c51f42718f860ce4138837f125d09c614c84d484931d143e1897506e216dc67a8207049204c41d887c306720dfc13883a9001109c64f687c30672195c19f892d098e15b2124c7c312ee0c7a11bcafb08b62fe4330422b8f8608ac51f40078b22131c21080070b722f02118c29510cd08ae14c833909de1f0c5e989ed0ed208ac0588553057108ae14c87690f862f4c036806b00921d1411586fb0e3e03dc5f08aec84570a643b4881d0fba152410486ba84470a1435481750ad60f7c35e8c7c8423019c0318506835306a415f40c1852a002200ac0c1002a33e4168420f8a9607e615286f283c7351c69e82d083a717cc2d7820f1951042e336810b0cdd06de0db85e906f21e620e3c5c3175e35320c2c4e50a1e048449b41598b7219643e089c10f8e1dcc336867104aa178c0a2896d0eca056422783f30861056610884c1013a2c820a4c61b13010496277850f1875042e287821880bf017c4a2410184e216ba02fc05f125503660b6848280bf017c34c86a70d46124202fc00100be165406c8645038d0366155805f0b2a2574080864512c6049406c85b913420bbc3e48009127213bc32f832b067213f4015817313ee043c63f40d991ea2574080894f118e258c5d680d882030004021864502021a9c0e341018b1e017e02f84211159010e2c7808309622f9c0da804303f2102421687ef1a1103664b182ab082d017e08580d90956127c04180f30c8a017c0a48101007212440ac8645000206144ad891512660d0c0c6c4ef031906163228001030a104c2068ad9068617041e4818d8a1e05e20c2c185031a074c20c891883a716e4543822b0686078a0c6c937121a22e42dc879e830b188c3d189c10cda143c2ce89370b8224320acc5db082a09242ba41498c8a18fa02fc08301e6191400086470caa0bd400d805f030a071c0ff85be80bf020c32a82f501e61914323810b01b212ac0c680390922017c09a8149080e15f44aa4149894a2db4006816b158a0564111815d1ace073406e841d0649017e07980830caa0bd40c680390c8a036425284ab00be05240a0800d02d62b14283813302520c8c0ad80dd083a15ec0c58324831b19140c68000821703642558655010603cc2db810b05ea006c32280010bb208dc121823303a6063402fc32100be055c132857683a70024118852e821703642558655010603cc32386450616176411b8243021618fa0d5c32102370e741cd800c8217191406c84a5010603cc0808321073a11aa080c6150921036606c810108e6042c0218ba68217036408084730caa020c07982f50c8a00046d3806303a6141a080c6550a8a06ac2168471174d036632a810b01b2150c0d58ba681b3042c32a808301e62e9c02182ff01b2151455a81010c8a000408d81d38072063601581910319046e0bd813502910406322808301e6006c32a82d9030a040428d8a2d11aa0a5c0e3811b196104060808009026a141c08e81290295042e32a810b085a108c02182ff01b215142a1850109ee125c2d0814981e6020c24880010a5a064408e802a8217019432a808301e611bc2318c9f0a761f9c06c816b0a162b6c19a82f50856003420086450002346c2d08cd712aa255c2d88223028208cc07e8d7a8107165435184b103a6020c03384711439020e0e983fd0b2a1a8c32a808315e603645d283848107074c2ca86a30caa0ff417a83350962191407987ef02160fa40048385026a03642a18083010e052463a41d387fa16543518655096219145448b2d01b215142a184970b3e074c0ee8c75001a17b428f850700c62cc450e41d38b2a1a8c258865507fa2cb406c85450b3e2a242a1849705ea0cd432280f3001204d4041c50b0a5a020c08e8c750ae2176c0e9459f80ce11cc50e41d38452074c4f743fd89621a8c2ca8043070a10b41f4862707f9046e1bb811b173224ba08dc37702362e6445c411b86ee2e744cf87310e7221dc41e87ff023515f647689131aca235c2be88be89fb0f6c12d806700c6141c29f854502be12942964407882a101a1fbc3f718a912ce348833b8cfe0cec33e4491838e000220ac951114a19144aa8415092222fc00085c11226108449e44918c8a2554678829519ae02bc30889310f82143c4e08923127a0af46b1448f8b82000220ac9230b1e33c4203c95701e624f21fdcdab12990ea62f685ae874f0fcc2ae43998be616ba1c3c59313a10c0628685110dd10ab627e877b150509f62c989f484e30504620863884c714e41c341ff8242170445e41c792c6246c4ae85c1118d06364ae8963123623d45e788c6830b07fc38c4101805628f466c819119ca1f3a079c64701e6)) (q (ReplayFast.packedGroup 6 0x163c0b48835107e1084410416982d220b4322885300021cac3e08a19052e0b6c1a184bb056905a61d887c1028a210c41c883f0c8a191c14a88531052020c4ba85b91095059e2c882fa828b051442b8183109d0516427883f006605a441e802f0a1e13243bb87d3028a062c0b385630bb6177442586a30b0620e441284b1098e0f4c32a831d0c79062e0b4883d006200bc019884f031613243bc879b13f1062e287805f030703cc41f4169909e158c0044167909e059c42585951071059e427883f01e6215c090864510a504b61508c2c824f162c0ee4107833a0eac13485a681c3087410a810501f610f4034405b8c8a171c34f864911b6049c083866900b60384281894081c31a7c2e386450c92236c09381070cd20a2c282811f0962333c1ee845b02be325202dc69f0b8e191432488db01c2049c083866909fe34ec0e9800d0ca6016a070c64501c2249a093c645124d041e3fc85c70c8a12b4070894b020e230c2cc824c81c317b407041078c8a0d544828299020e066c2c18475020e0d541958645120a066c14c86f30e560e02070c69f01c1041e34f864513ce151c4a5895301c3162c2e38b37045d025e6098822811b013404b8591087602d4093804b0c8a0004323829501c202342ed8575081215dc0e4810702d231641e1408d857a017c0968039011a2e2c6028c0704d504b615e830500be164456f866d0fa2228402081691b1a022c0c18aa70646250c02e802a824f01341e9809682172b4c450408d805602343e880071155041e04b804d057a2282070c097009a0c1459240978b22013418283b3123d02364bc88e881170f44101820503922ae2026c591009a15d42ed857b03620a5402586450c8e2bfc18f800100be022c03687d10f86038404b8ad3008210ac5f686ad0a6a14c45dd404d8c8a012c14a86470002017c2c8804d011615bc0d888ab112e226c14b810706862f4439b87c313da1da44c9865a8117041c02f831f0116176c2bb81b1011a00e404b87c70e72226c5e88896811b00ac45580070e6e2f5c44b408b863e22ac03687d10f86001c34b808a809b0a54025843b0b22013404685770362042c263891e8217000402f831f01c21f1c39c88e517a2242a070c6450002025c01c802b14ea24a204bc08b126e2464479829705b62e5a046c6450002017c2ed85ed0c020c7c207806d0fa21f0c3a2808d007200ac114800712860ac454c80e7138d0236494808b940e25dc096406d821600e40e5404d861216440208409081601342f6806b8ae607ea026c0410612164421d80b51b1a2b4c3238645009615dc0e48c59159e03840b3816b039a1ab44098803141e16bc13581990c65012e2c8802701e617fc259857703920134184806b0c8e01b4025806f812e354c2d7406d81e6247a035c68d0675013607988a0809701040d340498616222c035806d009601bc024804d011a2bdc443808b10be216c0c5888f10f2131c093418b8316221a093c1211105023644380010116217c4438231011a21bc045885f110e164442d842110f102360c7830b1116221c046837705b6320c3a98751049227044358731024d07a634685f50675063e443888f031703cc43c41418d2619dc53285fb04c5024614683030f0901f603e8068811f0b9c0e78c710b260b22045c88701161914445408b80020504441806b00da012c0378049009a022c57b8585011e02440cd85b913c226e4312414182820cfc4374141800201ac036804b00de0124026808b15ee078415582e10686185c3aa87150b060ffa045c06f00da01ac026804900962f940458647110d049e01c887681170c2c445808f0122049c44185b90b0e1894185888b10c6049c441819b0b0e16e40c7808f01161e9c38a8a2f133207b443782d905ba06c4433809907220b3a093c235049e218c185888b031e07842b781410362062c0ec81e9024e21bc1a18334824f0c2c445818f0ade06c40f48713045621ac1c48c7f110e00e417786a513ee043e093810e866b1c5c3ab82e10c2d08d61278863046a063c2b78b1b031e0c2c445832b0ade06c40f487130f86221c01c837f10ed093e2f688630616222c0c78335070a093c0f443858656023c04687130e2e08ac3ab886b0baa1fb41b5835310de0b841da4335831e17b4431830b11160cd40d881e90e2608ac4358327135e16bc4018103093107a60cd808f011607a4170886f110e0cfe42d8be710e50cd60c7856e86171914443424f836215ba117c5ed0b8e16bc2d686370c6a12fc12b848908c20a3c00687f900d219a409489a30aad063e443858f10e5051613d883c823f05b429b845b199d043617c856a81ef017c4b0406184360e2c190405f9256017c4a282bd123619144b18001068603dc2ef893906fe1f1c45680410f921ea43c6895d0b3604342dc8061129e160443a89e107e2063c1358b71040901864a2892b00be0af448d864512c600042ef8939115a166c277895708760a5405a88f502d60184056818281ef251402f86a30615017619a805c80e3116c2d7405d853227b419c82b90f860ce432e811f17a6117400f822b0e8a0a6411782090d821b8437e8723049e13bc3e1805d17a61d1414c80b10ed203dc0a28cf5141a01c45f043358f862f4c14c85530ed10c9634a8bf9064909c634a85ff04e10c9634a827115f6181400642ff909e) (ReplayFast.packedGroup 6 0x1a3449f85c10c8e234a0cac1af127607840648061004a2b7c346890f0a8e191c18f88d30b7216044bb83430f8e1f245b9878d0f5227844df847b032a1cf42888ae30e520ecc14e824f0ad106be0648adf009624f2064c025121e195c01386ad00be00e401580c911d206bc2cb80090c8e234c003873717a206c42b7893c835f00e40d7802a819300e401580c9035f009c33140c9804e009432b86ad0052114c49e40258a16032449e8a0b15be1a5c49e80c90a16282c56f805f121e0c341b881af11d2009414f85db1a5211f43e841af8a16282c56f86470226114c0044025921e0324285893d1416017c56f802511d2191c46982db00120c342b784bf03622c6c5eb83a90e6e16dc61a41a7849211e2064c93d121e03240158af10a1620040d3805f004e1a0433e8a4b00c20dac303834d12761434474829f0c8e234c18d82db04ae1f1a0d3c0c915e2243c01586571866176c57e80250aee2efc3e0874306e206bc3358adf0a162c440d341af9812094c58d833e834f283400040c98072142c0d78ade804b243c2858025034e076c340867d074617ec06441db80722b7a0d3c657127e069c4e6850b035f1a0433e83a30192181449e41a78b22123c45d40258a1600ac0d38adf004a164433141a7921e00ac199850b004e01840d38c1d0c8e121c3ce8643099a1d24189893d04fe11020d3c57f0a1616242c8893f117609e45118a8e82cf077c1a5839882ab102c253842a829b05340aa80e2821f080411c8202819f16640d74061807603cc496403b80c200ac02f816711721ffc57c893700762434067864711a2066c14c82e104b100ee000810f126624b401d83c3125d00ee030802b021e2be449b833902ce22e41d8893300be00ec47382ef034d043e323810f11a104ee2f281ea821f0184015805f02ce18640c840618c8a24dc030890d02ce22e4496864711a21704499808312390186030832b02ce22e432388d10336191449b892d0d4e0d440878933082616e414082d905ba227c4738c510712134c176410f80c2315c49686a71262043c09d83cb034d00ee0cd829705ba0acc3dd89ed0b8a00ea0d3cb25123904ee2e484af0d4e333c22d816d07be0c1c44f410f98ae17241c6838b0782116c06c40618c8e2344496816711720f2408788e700c216dc09d836b0a560c7209dc05f0c8a24dc32388d1021e08641e4892d0d4624c4030880302e60fe40b38bab07ba09b4316813b0ade24ba030c05f0c8a24dc32388d1021e086449881db00c2069a0edc05f0c8a24dc32388d1021e086449683c90d4624c422d85ed071a05b449783dd04da04ea0d3c1670c8e0f2402f8645126e23440878219125a1a8c06c826d027624bc2c4820c8277191c46881671172043c47382dd052e24b41e483b50789036666784a9095e0364006410f925a0f241da86a302ce22e432388d11262191449b810f121a0c5c2db813b073a0e6c22d800d095207440d3413b8d462a6c1908323042a086c09d83d303b60b5c0aa845b13b200321e9c5890bda18da1e4c64711a2191449b892d02ce22e449985c1121a1a9c1e4810f85de27dc1c4810f18fd0f46353817517ed0f2632289370c8e23440b388b900be24cc49685c1121a1a9c090892f113e10840ba83070b1e0f6c022838d1a690f1e2dc82790ef90f0e0b3804312390ed60b388b90b060c7648e8043125d0866486816711721ffc47382190639061e2f1822a82cf19140b383b5125d059e0b3818701e6017c49b81211266131c44f416782ce24b21dac08d1261059e322889f098e24cc079805f126e04842dc892f02ce0a54353808d0432101c36343838706278a13fc27f14162ff433e834d0d010ece114870f037d03760b58c5901b90e5e2b3800c869b0e5c302834c87572f342da4381870210c21cbcd1507550e1617e8c908193032400683c70d010e063b2822a86ff284c45a434d874a0d3219fc5db0b5e101c4a9433d86b21db219dc1310cb10cd60c786f28343230c0d088f086530f7c0ac832885ff07ec0e94185824222f2096c50f030a24ca017c02f0259012602482fe860300bc0248300807700bc01d431d809200bc2f54259809200bc12c417d809205f212ec04904b906ee02481ba82df00bc024816e861700bc0248b488367012401781b2860b00bc20f42fb80920cf20cbc049032d0b2602487de856300bc0248726852700bc4cd426b809200bc50b4269805e01244cb4263805e01245744257805e0124520400b805e0124005424f80922c8a126c02f1641092601786be800b00bc0024235805e1ada118c02f0d7508be01786b2845700bc024896c845300bc02486e883f7012401786e483df00bc02486c280eb00bc024807483db012436040578092015a0eec0490db5074e02486d8839b131c5f380828157012401788cf12521fec45b890b015623920d3c63b18fa0a3a0ccc1991295034616980d1059d06762f78bfd0526184a0ccc905122e230c52688f0831f347c482418b92c224144a588f10a8e1f920c1c59303dd05a603480bb0351056612b8404828b012401784ef0b72117c32c87c10eb60564268403382ea274a017c02f109d00c62258c64805f20fc0798857028a210c41c858f02d21dd44c18031005e00cc264850f104220f43238421007220a441a883117a220b414a864d032105a60a288431072)))) (q (q (q (ReplayFast.packedGroup 6 0xbc00485890caa0b6417a8007041a15dc2ba801b0b6e06c4132825f03ea03f41f6865b0b6a1f1c598872f0e720da419082330056297c162883a800f00940798035002a1a8c00485890caa0bd400f803b008a00bc000805f0bb617b403681310fa21f0c0038981005600e4030401b8aee15d40ec801703e90026012801f006a00ec0228015005e1a8c32b80f300be0024030801b05ea19540218923009a116c04384a900de200c0b880e502661512037c5af188218ea026c0430a5a003402681710be6200c6688b150b5d0136072862f0a8608440998d12808705ac06680e2805f1a8c2108175060e038c01780431b1a05741ef86311941010e18381750d460e5c69a402f82ea0c1c07186e70d4602142548d35194215142498497025604cc1f78bc719f1006e27786570155005600a80350036007c01d8045004a03cc01780c11a6a1a9c0ba83071b1a05341944015808600d400d801f0076011401280f300be0bd430a80c118a20e241e886e703aa0d4c00a4043803e195c01280f30a12017a01dc025006a007c32b80f300be131c284802501e6025c0308035098e006c2dc89810f8227042c88421011900d644e801f804a03cc02f801f005600d40e686a30b2a1954000803b01060bcc42a809700c22e6444d40358002195c01280f3003e00d402f802b000e00bc3e8808d001204b45864035804a03cc00f82bd005f185402f401f804a195c01c80af006a0af4017802501e60184277805f063e28242778773003e143c0a28892805f009401a82bd0cae03cc057803900c2017c210801b0b1e04b401740358cae009407980af0c8e00e403084ef00be01342cd831f140e1f044e0875b016a0c24020808d025a337c0218891099e10442178a3100de16b401a8204811b017c14a808d080e01b205ac06111360094079805f0a1e284c6648295112d013601280f300be195c05786470072018427780b511aa16fc0ff801b009902d60128657015e191c01c806109de02d4060804d842e2364026891481830094079805f007201842778657140e1f044e0875b0a1e1cc413d8043099e13441b585db085e039c2d6832318060da205ac02501e6017c32b80af00720184277801b140e1f044e080c105ea163c32b8025015e00e403084ef01e6017c287873104f6010c1b585db1802078c04280b4818313bc50387c70ee6007c3e089c10a1e05141bf88b0809b28641a187c7009a0c7a057c039039a12c43518647007602bc29d854302ee0844695812f02a22e32057c1cd0d46165432a80af0c8e00e4079852d023a054c2d0813515e502be258808502ee2b241878ada80771654258803b16be06d424b89b6803f008c00f84c0813b1a046218290809b06b4449404b813a045407a4043880e28d419d402f830a04844028144804b191c48f802f0b1e0024030893b0a8e302c0578657139a166c45d857f127e16e446980250c1a23a2017c0af127e16e448f86570086002449d89cd1816151c2c0804b11d200bc323869111a6183408588ba805f02bc49f85810a8e16e4400890f0cb22ed460f87c70f920fcc1fa82a1054600bc3c6873d0f5208bc3b7823f0e061284110862504ee1ef2025c0611816191c012c8d3015e24fc2c085470b72200401288a107ae243c4bb8343183e2ed415787c70f822dcc14d829d07e61e5c3d2878d0eb608c4135823f09a203a41144043809a0184057893f10020094025805f028a010a025c0af127e247c025864707ee234c45d85c1121e0bbc34886548097247c49e804b02250136057802700be00e449f85b9004a013426c87d10f86191c18d40af923e1654057893b0182251434680010a8e22845f38ad30caa243c45d82f50686183c47440c1815e00246058025123e00044508be70182243c2ed8650818302bc49d8547000200246058061004a247c4008be7121e30ec1a18b99143214940bc802b06d60dec1bc87c711d224f42f384590e520bd440d8229053a0b4467c83e3046102be012891f0b2a02bc0308c0b1142191c5f388d3121e0d0c0f4805f173205e41b583770bb623a417a822703c502be012891f004e00e402f86470056234c00387d1015e2f9c45040af967a243a021c8bb011a24f2014c645005100ee15e8042805324a40148943039a22aa014c03b007200a404b864719b1025e0578008809b00e40608614807724a4026803b057a250a01dc8ab012e0134014895b12c600ec0b782ad129905be494858f0842250a04bc04d012e1a9c4a14097836224a402683070052191c46e88c512c6106c594894d07f6151c0dc88f3059e31441b5896b005501360148963083600ec4ad8929102a246404b87d30fa21e3439e88ab009a253415687b9036210040ed88c50c8e270c46e89bb097a05ba0edc59b0c8e01041848201021e1eb45f6404d8052258c20d80970fa622ac38a81db009a25520edc9290c8e23742c789190052258c4ad8815118a270c0d982e111e6147417a81b10bc1025e48c80290076258c4948a13167a09ec33888f3120e176c1fd840706d622442c786470a9e2d6420480970d9e1684082c105064506be2468255045502be04680ae832b128402b87708227009c2ff85770aea102c20484670193097c25b402981e6250a012c93d0a16009415d8adf005200e40158647011a044a012c0c915be243c0ca88bb004a) (ReplayFast.packedGroup 6 0x1dac07f40f98a92152c2e989c1130617e41a48229018e1c3c29982ca81e307ac082833101e203e40ff81f706ba040c0a541058c061804082811f83fe003208bc1950c4503c60f58105066203c2082c6030c020034084820081ff06ec25082b10c4903e63f4813681d7097418280eb062503c60f5825302fa065c62980690476040c26d40838536020a071c36f0869035e2a481a6804303fc39d802081ab0bc40d040d3844204ba068c1d501a1030e08a85d303162d1a05bc4a9104e26cc10e812306a6124c5488540802f005c41389b300ca083204ac1e9047208b414585cb023e0f82048c4ef183d01761a780f0800300040ce8113012a017414680b70122247a05bc05d012a067400080d301f902b602d80b48123035c2cc809101aa07140b380b48117065c2d6405d843e0b64000819d022603f402e80f701d2025c02081750d2a2b0c0718ba90266084429184ab02c1017605a808b09d601742858113033a03f400080e90a1e11a465282008117017410f80e1025a03f43f58135022604540ce81e100020b642dc865901d21f0428785170a3205d423489c11586030c1c180ad045608a438786f90cb21f1c39c872f0ee61f0414b8c1f0982093429985550dc60b2c15c811701f1017610f80e1025a19ac089819d01fa010408a800105b203a40ba84691752056c0ae810509d62b1429e84ab02a616e42c9808b1b1201a402e87d109de212405b85d2820b087c070812d0b72087c070812d022a1fac14b80950002196462687c10bb617744e0812b1092174c121810484af1a8413a85790abe12ac3fc421f81d2044c04a800102ea1a840ce82750af21fe41aa836306ca0b6429f825508c2128c05a8d1b043e00345e3815d01bd03c60828b6d0c0200f407841c98392291a082cb6d179616b40ef819702fa00f40068c570209061e2f28186826f04dc2d640d781ae021412b42758d4209d433482870a0504de0be806880bf042422d805e812b0b640ce8113026e0004146809501f9090605e80b4812b01042cc809504820812063c0c7018a0122121c50f01c204b432c8c4d183e117c3e085db0bca178c2a4842f1382208c53c844d070104de07e82d90002067409b80e9008205d434a824304da369c0714137833a010400082d901d209b409b815284db05d4350866501c504de020817508d22ea46c6815d026e1af46c48da6826f164c29f853d011612ac6c485d8816f040c26d8137016e065c01c40f181e2003202ec7eb0f8601742e9898101e1090e143824304e909960ef81bc84c300543ed82390379097e11c825983be07dc0de40e381c612d429f42578b320a3404384a70c3e035212ac6a10a061512129c1eb037908ee05f820083f312c431d863504761664147406783f20a4a031c06700c6084211cc1e903ea01a211bc10903fe0802119c4a903ee1502113cb0f040103c6084832281271fac08a8001012503b607880ed05fd064e0c980e4804f17fc3448c85004e2e7a110c11505be04fa10cc1d50bc1085e31084570c4505c60b881f50a7906ae0208425095612940fe8c530355013e028804e80bf2f2c02f41d785d2075a108c4cb0a0d004e2658012841b132c224403989ce00e2100c4e3007102fe05f80388207040c01c4109821200e20ffc51f007107de28d803883eb13ec01c41eb89f200e20f4c4f70071077e222803883b710dc01c4197888e00e20bec43f0071013e027817c803b00740cb408b879a022a067c2e9019d035e2c980d68047008c18541558b160552051c5930145073e1728c7880f71af403d41cd84922e820d0c0410b2606820dec4df007106d62708038835b13a401c41a1839e0e1c08787f11501000600083ea833b00040d04199800212020c7c0010669062e000818e8093000402441858002062a0bcc00109ad05de0008b0082df00046654153800233320a7c00119b5053600081f6828b00045aa414180021aaa09fc001118504d60008810825f000448b412d80022562095c0011295042e00085a481e700044b24015802a15d205ec0e90bde1a4c33f81410002042c2f78693046e03cc1dc894b004f009c525815f0a7227c41308be3017a0fb4233410b800208dc07985630216137407e84b10a8e066445481218b3201045d14115800223c2089c0011151042e2f78b9281fb000449340f38d260672074c0011281017e02f85ae8057000433f802b0d0903960008b9f00561d32070c00112bd0306000864a816b00044a9409f853e053a04ec3950139025e0138038807f0a5c16d8a13007e149443687d30fa20b0c0c0872f0ec21344267809f02860f9411886fb0096025c07a40af956601a2055c6c9035d026e5b285b30b5e055c24a81aa812f0d0415a408d849e0a743b44083853a08c203fc38f0e9901f60f787a080db18dc298863880c3057c1d7405f8b5a086c10a80e1001a10e44f4807c809b1a84334854102e61fa201ec38b00fd00ee2e181dc8073018449a403593fa07ec17d402f851a15aa015c5390d6100a610d800c8003000401440258a8e17742c387d30faa1e3438a873d0f5215740f987b90c460fc401e8a94804306f41b982c4803f0edc09f83be803b007401081f280370b9425784a907220f6200ac09b0ab5000632380008013143c0a2400782921cc2000c01f0cae00940798001006a00ec02280150d46)) (q (ReplayFast.packedGroup 6 0x13cc0e340238206200c02f40218d2617d405e858b0962049c31e86350a7208f43fb853a803f0004060400f837a065c11d40018c9203a405a802300a6174c00780010a06199410a8526800300041aa802d01ee1fac010813f033204b4350801f0cd204543f48297008e05cc0958027001e180400086a106aa19a43f481730042173c12d810b029a05ec245804c80a7008c07480b5005a03dc3f580210321013e01e800d02da0f6a023c5dd0a8e272a011c0b500b60002010c001015a00040118021008e03da010c0b501d204b4027812b0bba000401182eb0a8e03cc350864901521fac2e98ae70f2e1f4443881b113920dac1c886750a1e0082011c02301d1013e07480010046028c07e40238226008c07e404b82da0e4c1ef4047884e000434582eb013900b6192800080530e440f1402380460002013c001001e1804252833104a9003e00086a1007a0d6c5bc8503001d008e0208257060609b200fc0010d420d541c480a916f219a41758159003d003e0078028804307ac12c401f95561fa2007c00106aa0e34334832301f61fa2000c0e9001e00042d180b48003003c09781350c921fac08a8001052e02d405e8027003e04b4079812b0ba600842a386f30e520db419687890e561d1c15a8a5906222c1c058817f04d61c6c0dd401f8d122ecc2908539142216a200ec3f3004608bc13b832f003e03fa007c0e9003a04bc07b80b5008e00b432487eb0ba60cb414c83710256151c2e3869d0e521d1c3e9800f062204fc103804f00a6012a016c01d016a171c34e862900de19a462984af005a01ac07e406f803a02d42e385030cce085404d406b88b607e202ac3f3004608c413184f106021342029c1ff00e1013e287867501fa176c25885990c69011e2e3869d0bda011c2d785570b1603f2025c5c70d3a07ac33482270ba5011e2f685c70d3a2db40e885030cd2314c25784850b1a01ba016c69d022605ac52285450cce0472012c51308fe133a00ec0f7016a03f400e812f0ba6009452187d3005a0b640238055058204b452187d50f521f4c39e878d0fa204d40f0804b01e604ac2a38a830a9a013c112876915ce0a94153822f04921c0c3b58711033e06fc4da82731191012e2c98188808f0b64097818b0002044c110872900a601042a387e90256164c02385af0b66283c214852700d5011e0238203040a069458d402d825a04bc00e85d3004a290c3eb86cd01fa00b402a804b01c60cb403a404b858204b40978a430fa61cf43e8813503c20414079812b0a8e2a0c2a681330ed100b609785d314861f5c36687d50f521f4c39c871506e204d40c5811502221ca44a381810a8e1524062824d0da61c04016804b034e161c13c8a270aa607ca025c273184e046409e4025825a007407e85db0bba178c2f2812b004a1f4c0258073007f1ce40c581150e52251c2a5803e804b04b42ee812b0bb603f4012804b809601d632487ea80a7044c5ee8220804b04b42f285e3025e17e40fd86ff0ba60dc42ee85db00ea014c01287510c3a0ef408c816480eb04ac07e807384fa0152012c12d0bca178c09785f903f6174c0c38b3d004a078402ac649029d014e08a818b0ba6260c10786f3128e00fe2a480c6804b04540c586ff0e0a174c1b88135004a1e243a884c515de027c39b854b049a1d14075805500a60fd42dd81650ac2286c0cf4025822a062c07c86f2803b02d407e8135025e04b400e86490fd6020c3e987d10faa1f5c3c687390e7a1ea4366803f01e604ac2a389fb15061534112840103620b2408a8073011a0824394829d046a1c340df827903360092039c7eb05b20514089813f008206ac0fe83f1141e15642db85b2807f007432480830fa61cbc3f5812f061a02d407e80f10a1e022408980730332048c06a86410aa2045415b84bb007d01ce09787d104120224089850f0ac61f4c39c8715025a01d403980930582035409f8279033614740f981c3005a1b5c3884093825e04d40bb81150ce6261c0d98525018a035a044c16f028a057408940758fae1b343ea87a90fa61ce4096812f026a01d41bd8375022a044c06a813f04f2174408c808880eb04d4097812d0faa1ea43eb86cd011a1f4c39c87d100ea044a046c37904e6046431080898b7a022203ac2090ac604bc1158075026e1c440cd813f038203545e8811481071fac096812f016a09ec07880f304f603c409581350105022610b81168107022413d866d069218ac0418797098627ea041c22b0eca08a42a3878b04121da4046808307e62da4376401d825a04bc09a830d016a03f42ed85dd0bc6179409580f10a1e052c3e9872f0c921fac22c804b003a06642c3812304fa19042a48551022a21b42e681a6809705bc0a2827d027d00763e987eb08b21f5c36687390e2a1e3409685dd025617942ed812f00960dec1ba811504fa04fc13c819b16a6046428e801d0e16070a025c7eb0faa1ea43e887610fa61cbc3b9850f025a177409585e50bc604bc09a8187009604dc1a080b30336044c049815d81aa04fa025c5e50bc6061c0fd86f901fe0fd42768451009613020a5c50f025604b4097848d0e62284c0d7807503f605dc38886d10c9209f43f58199027e09e40cd82e1026e1c4c01681f0826f04d43c589ed0412173412683a7009104ce15282a70399048e3948297022a041606a811281ff) (ReplayFast.packedGroup 6 0x16dc19b8c3d1866051c28b825100f900b6039812f0ba60ccc0c581150fea0c4413787470e8a00fc3e889e4804f01cc08a809701ee000c2b186190046174c0c58333004e16dc19b8bbf187a30cc0a387c10a2e01f43a182510621009e00185ed0b1a037402f80f0804b006c074800b016a000c08480970bda114c01180eb008a078c08380cd02d6053c06f82d31006075404580b8803701cc074800b0006006405980b500e6000c00c84b1025e025c07b802300a6174c40180db1879004603980030b16042407f82190062174c0b580f9186610242a7400b822603a43548003020200bc005804500f204340948141095e07a46b581ff00d1002e08084b11a9600cc11180f080070904039813501ee04ac2a38011025e002c186801b0a1e13bc016813f0b060c540db8027004a000c3e987d10eee1f0c3b0898100ee1344267803b00ae08ac3b381430862100c264400380e604d4277850f0256284c2fc8731015608a413487650f8e1f04394875b09a2000c267402d80e604d4008812f01ee006c28784ef016a03a409580fd0962002c18685470b3200b40c6827b015a0cac1a283470fa61f442db85c303da1ca43b08b950dfa134407380a1064603d409c8113019e0eb2016c5db022603f405a80e9001602a40a58803013d000e05080d5000610c2012c6c90bce1f4c3e8873d0ec200942b2401b81d201fc005401780e632ec5df400b80e6005c09f85d3002204bc07b812500e604d409585830a8e03dc013812f036e174c00580891876275c2f385190f8e1f243e081ef0e52083c3b382a7049e012421983f307cd002e03981350256160c2a380f7004e06dc18a84f503ba002c28c85170455002e09a80730256160c2a380f7004e0c5427a81d30ec62cf43e987d109721e3439e872913760894153800b0866262200bc11300e604d407480f7002204bc2e98371066604ac2a380170316063c0c287290f82146428b87470fa62efc03b8311039600ec128822a802f033c07e4011803603a4008802d016a03f4089800180ba12c408f86a90202157c6a5804f0002126c2498017102601940ac402d810e02d2008c073026a03a400d812b0a8e03dc2e984ef002204fc2c1850f01fa02d4089802d0316063c06187290f12179c2f487810f7e353407684d0805b12c4354855f1a9602bc09886a9005a200c03d86bd01760e440918493075500b6098809b08ca16b2008c01b01d21aa409580f7022e0a34287801101fa012c01640118a8e030c2ed801101f901a605380b4803703a403f80e90d5204ac2a380f70ba6006c08a837d00d204fc0dc8529016a0b6404a8113006603f2034c113014a03f200dc0e9016a04c400d80e10d52025407280a7051a01a203fc023016901c6039813501b2084c0e9406d80da060c08f811d00fd00f609b83230642040c6b040399802024a011c0390242008a00fc05d003e02c4065823900e200f2043c6a900ba047c08b8086802f02dc00b411982320722043c133051a013c0b98803010d01761c5821b02b500ae05a839f029a16a4015401f80ba007a04ac095003d006e00d801e82bb0e1400f415b96ee007a0acc169003d0436086801e82ab0f6400f4153839e007a067c0cf003d02e605c801e814b029400f414f83ae007a0a6c367003d052e5ee801e8293319c00f4145985e007a0a0c22d003d04f6638801e826f0d6400f40d581aa0aa2099c6ef003d04c6172801e82530d8400f40bb8176007a093c0d505c5048e15f801e82430d5c00f411f869e007a08cc1a3003d045e17b801e82230b9c00f410985d2007a082c2fd003d040617c801e807308e401c801e816716dc02981308047008c3b680b3064d00e6011803881ff007c2c58031073a0d9a01cc039016205f419e40fb84be01c630081df0fb5006600f858d17ba00644018070805f007c354828d0b1a0f54017822d095e11b437a844b02be35aa07cc01f0172316406f40eb83ee03aa06dc50b02e1029e22d88030c75026e00f822d07b2026c1c880bb0a4e2f3415f4079803e0a1414580f10472036c16a8d6a80d3007c07c80e10d520a1414580f1047201a429f80e5079e00340ed81b500f2029c0d440f9803e006c35481750ace03c42a081e9047208b4145810c81e307dc08f40eb83be06b413281291025036e00f86a905f204340ba8285051608cc1ed800d02b607fc06d8d6b0176344a06ec5ed0b1a0982047c08f003d01c600f84b105fa0104144842d08e201c200cc01f0962162c17e8041003230bc0aa840901d602e406e40eb88962cd400640e58d5205b40ff853e81c7007c2c582e504322bfc2fb8031081200dc0e74079810a07dc03c81b481c3007c35482e500ca05cc0fa83d904660e4206cc4f51695035e0ef849c81ab0aac00f402b980200aa060c5471682091a05ecc010baa02ce0588215047102c611b8259001902be538845a815b052433640a989620482051c10913d5027e0e880ae810f021c2f880d880c7051c26740018002018a04ec0010325026e000821080570004015409380020392046c001180502260008178810700040a9407580020502039c00101c101c600085d680df00042ec403b8b8a00ea036c0010b26060c1d1819280d708dc0c1405f850601b202dc1970b69014e2f684b10b160402026c27d01f9011e0c38620805b004422d80b4804f))) (q (q (ReplayFast.packedGroup 5 0xc0398007027e09e40cc80bd0bb602040518a8e80230014005801f01d1002e001813500e603dc003813f0022002400540118002000c03985d301ee16e40038199027e04bc03a8371048e0ccc13c87c90f961ea4366887f0776127c0b180e904ce30f2005c00100e604d400185d301ee16e40038199027e04ec005811503160df400887d30fa21f5439c87290f861d143d485490a96091403880d904261c6c11781dd0416031418c82cb058e03bc0f3804680230004039813500060df400381990b7204fc09d8a790c5607ec01a80170ed61f243e0878d0e721ca43d4820f0a92031c16582c703ce079431287090ac1002e002813101d203ec1c8802902a6351c0688b8701e200340d68197006d001e07e80050002001c0368073000e025c00585d309de19643e3873901fa001400080070bfe013408a8593030615dc04281b1002204bc04e8a6902a2044c16c80411b1d004600c800781fa01cc07b801b001626043e089c1000e04540088b5b025d001e0028073001604f41b58006803703f4002808f01ee00440bb801b022600140478119025e04542c980f70082041400e87c11382284c074850b001e07a411c803d021e3634653401d80e60014005865901d213ac035401b800601cc0028001002204bc04785930016174c0c58247066630cc3e085db01d21d0c1888113040e0104082814b0b6a016c3f685af028a05f405c815d00dd005e0018073026a1f1c3e98a790069002e00185b900e50016000813500e6000c00581150256020c07985b90a8e025c2778091176a196415182a107e60fd43e387c90f82001439e87a904961d6c3b3823f009210c403984ef00c60d7a005c0fd022600040398003026a020c04b801b027e04ac2a385b901e6002c097802b0ba6091c199801701821f1c3e487c116e60a9c152878d0f521d6c3df887f08aa015200dc113000201cc00181350106025c074801b0222078409585470b7203cc160800b025e00ac02085d31302010c199801701821f243e087cb001a2dcc1f983f5054e0a943d4875b00ce1b3423b80550e820144093801c80370e940a4400b816a002c00cc32501d100460528112801700040414003825a000612080730006044c07480010022002c07b8177000e03f400c80b2800302d40018113020203a407e84b102ea274c11180211a96162c01786a90022002c2f68001090a01840aa401181fa008c00d812f0006044c0748021002203da011c0730036000c05a845301d202cc07e401b800602d407180fc8017044c03980e9012e002c09780f70006158c30c801b004a04540bb80b50bda008c01385d3027e034c01682070b5e) (ReplayFast.packedGroup 3 0x4002800901d209c400585ff0071002e0008005001217fc003800b021615dc00a8c5c8017000400280730006174c00485b9000e066409f80e904e204bc12383330f921f2c3d486cd10fe2d8424f81150226000c00080050bfe323c003813f04e204bc13c810918c2024c29c800d06d6102c24e844307762f8c5108163059a02e406f400981fa000c09a8073001603dc0038009027d002e00180730016001c09f8011025e03a400b836b0032034c1e3832b003603c40ab8215043a08e4007401b800a180c002800116da086c3b6805b0b6a02fc0be805900dd0066002839b023603c42058601094a035a00bc001000a)) (q (ReplayFast.packedGroup 1 0x264205810a800701cc0018005000200240748271025e001c09f800d06d6002c1cf80d3078e0cac1d183a10bfe025c06481d90b5e0c9c0468012801b) (ReplayFast.packedGroup 0 0xb5000a000400380090016003426e800317c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h43 h44 h50 h53 h58 h59 h61 h64 h106 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u44 (R u43 (R u42 Z2224 42) 43) 44)
  have u36 := (R u44 (R u43 (R u42 Z2225 42) 43) 44)
  have u60 := (R u44 (R u43 (R u42 Z2226 42) 43) 44)
  have u12 := (R u44 (R u43 (R u42 Z2227 42) 43) 44)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3923 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1001,Z1746,Z2844⟩,⟨⟨(R u71 Z310 71),(R Z4005 u53 53),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1194,(R u7 Z1974 7),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z613,(R Z4085 u53 53),Z613,Z613⟩,Z1417,Z2369,Z3470⟩,⟨(R u1 Z808 1),Z1550,(R u50 Z2648 50),Z3737⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3943 u12 12),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1053 u69 69),Z1841,(R Z2881 u64 64)⟩,⟨⟨(R u1 Z385 1),(R (R Z4024 u12 12) u48 48),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1231 57),(R (R Z2033 u36 36) u48 48),Z3306⟩,⟨⟨(R u6 Z653 6),(R Z4107 u36 36),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1476 u89 89) u125 125),Z2416,Z3522⟩,⟨Z872,Z1575,(R Z2696 u114 114),Z3825⟩⟩,⟨⟨⟨Z187,(R Z3964 u48 48),Z187,Z187⟩,(R u70 Z1102 70),Z1889,(R u57 Z2927 57)⟩,⟨⟨(R Z473 u106 106),Z4044,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1322,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3327⟩,⟨⟨(R u7 Z695 7),(R (R Z4144 u48 48) u60 60),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,Z2485,Z3581⟩,⟨Z921,Z1615,Z2768,Z3873⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3982,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1150 71),(R u70 Z1935 70),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z577 u108 108),Z4063,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1386,(R Z2324 u105 105),Z3378⟩,⟨⟨Z735,(R Z4166 u60 60),Z735,Z735⟩,Z1519,(R (R u50 Z2567 50) u58 58),Z3627⟩,⟨Z951,Z1639,Z2813,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3929 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1006,Z1775,Z2849⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4010 u60 60),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1202,(R u71 Z1988 71),Z3293⟩,⟨⟨Z622,Z4089,Z622,Z622⟩,Z1421,(R Z2381 u106 106),Z3495⟩,⟨(R u65 Z824 65),Z1561,Z2678,Z3775⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3947,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1069 6),(R Z1849 u108 108),Z2890⟩,⟨⟨(R u65 Z405 65),(R (R Z4029 u12 12) u60 60),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1237,Z2045,Z3310⟩,⟨⟨(R u70 Z668 70),(R Z4111 u36 36),(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1480 u89 89) u125 125),(R Z2430 u107 107),Z3557⟩,⟨(R Z894 u114 114),Z1581,Z2736,Z3829⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3970 u53 53),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1113 7),(R Z1900 u69 69),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z501,Z4048,Z501,Z501⟩,(R Z1346 u59 59),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3335⟩,⟨⟨(R u7 Z703 7),Z4154,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,(R u57 (R u50 Z2496 50) 57),Z3596⟩,⟨Z928,Z1621,Z2782,Z3877⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3986,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1156 71),(R u70 Z1944 70),(R Z3208 u125 125)⟩,⟨⟨Z584,(R Z4069 u48 48),Z584,Z584⟩,Z1404,(R (R Z2328 u105 105) u125 125),Z3385⟩,⟨Z771,Z1533,(R Z2618 u59 59),Z3677⟩,⟨Z972,(R u65 Z1670 65),Z2824,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3933 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1035,(R Z1796 u107 107),Z2855⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4014,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1212,(R u71 Z1997 71),Z3297⟩,⟨⟨Z633,Z4096,Z633,Z633⟩,(R Z1450 u61 61),(R u43 Z2395 43),Z3505⟩,⟨Z847,Z1565,Z2682,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3951,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1086 70),(R (R Z1875 u5 5) u53 53),Z2904⟩,⟨⟨(R u42 Z431 42),Z4033,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1277,Z2054,Z3316⟩,⟨⟨(R u70 Z676 70),(R Z4135 u53 53),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1484,Z2469,Z3568⟩,⟨Z898,Z1587,(R Z2750 u125 125),Z3837⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3974 u60 60),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1126 7),(R u6 Z1914 6),(R u122 Z3093 122)⟩,⟨⟨(R Z522 u107 107),Z4054,(R Z522 u107 107),(R Z522 u107 107)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2299 u41 41) u61 61),Z3351⟩,⟨⟨(R u71 Z720 71),(R Z4158 u53 53),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,(R u50 Z2545 50),Z3614⟩,⟨Z935,Z1628,Z2794,Z3882⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3990,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1170,(R u70 Z1950 70),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z596,(R Z4074 u60 60),Z596,Z596⟩,Z1409,(R u42 Z2336 42),Z3401⟩,⟨Z778,Z1538,Z2630,Z3696⟩,⟨Z976,Z1693,Z2835,Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3937,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1043,Z1829,Z2859⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4018 u12 12),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1223 57),(R u71 Z2003 71),Z3302⟩,⟨⟨(R u6 Z647 6),Z4100,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1454 u61 61),(R u43 Z2401 43),Z3515⟩,⟨(R u50 Z858 50),Z1570,Z2692,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3955 u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),Z1881,Z2908⟩,⟨⟨Z450,Z4039,Z450,Z450⟩,(R Z1294 u58 58),(R u44 (R u42 Z2128 42) 44),Z3320⟩,⟨⟨Z686,Z4139,Z686,Z686⟩,Z1488,Z2477,Z3575⟩,⟨Z907,(R Z1610 u64 64),(R u50 Z2764 50),Z3854⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3978,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1142 71),(R u6 Z1923 6),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z570,Z4059,Z570,Z570⟩,Z1375,Z2306,Z3372⟩,⟨⟨(R u71 Z727 71),(R Z4162 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,(R (R u50 Z2562 50) u58 58),Z3619⟩,⟨Z945,Z1635,(R Z2805 u114 114),Z3897⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3999 u48 48),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1181,(R u7 Z1965 7),Z3247⟩,⟨⟨(R Z604 u5 5),(R Z4078 u36 36),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1413,Z2358,Z3443⟩,⟨Z787,Z1543,(R Z2643 u113 113),Z3721⟩,⟨Z994,(R Z1742 u114 114),Z2839,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3924 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1002,(R u43 Z1760 43),Z2845⟩,⟨⟨(R u71 Z311 71),Z4007,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1196,(R u7 Z1976 7),(R Z3261 u125 125)⟩,⟨⟨Z616,Z4086,Z616,Z616⟩,Z1418,Z2371,Z3488⟩,⟨(R u1 Z809 1),Z1552,(R u50 Z2651 50),Z3739⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3944 u12 12),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1057,(R Z1846 u108 108),(R Z2884 u64 64)⟩,⟨⟨(R Z391 u41 41),(R Z4026 u12 12),(R Z391 u41 41),(R Z391 u41 41)⟩,(R u57 Z1232 57),Z2039,Z3307⟩,⟨⟨(R u70 Z661 70),(R (R Z4108 u36 36) u53 53),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1477 u89 89) u125 125),Z2418,Z3524⟩,⟨Z873,Z1576,(R Z2697 u114 114),Z3826⟩⟩,⟨⟨⟨Z188,Z3967,Z188,Z188⟩,(R u70 Z1103 70),Z1890,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z474,(R Z4045 u60 60),Z474,Z474⟩,Z1339,(R u44 (R u43 Z2175 43) 44),Z3328⟩,⟨⟨(R u7 Z697 7),(R Z4145 u48 48),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1494,(R Z2486 u108 108),Z3589⟩,⟨Z924,Z1618,(R u50 Z2770 50),Z3874⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3983,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R u70 Z1938 70),(R u122 Z3196 122)⟩,⟨⟨(R Z578 u108 108),Z4064,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1399 u12 12) u60 60),(R (R Z2325 u105 105) u125 125),Z3380⟩,⟨⟨Z739,Z4167,Z739,Z739⟩,Z1522,Z2594,Z3661⟩,⟨Z952,Z1640,Z2814,(R Z3903 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3930 u53 53),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1027 u5 5) u53 53),Z1778,Z2850⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4011,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1204,(R u71 Z1991 71),Z3294⟩,⟨⟨Z625,(R Z4090 u36 36),Z625,Z625⟩,Z1422,Z2382,Z3498⟩,⟨(R u65 Z830 65),Z1562,Z2679,Z3776⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3948,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1071 6),(R Z1850 u108 108),Z2896⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4030 u12 12),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1269,Z2048,Z3312⟩,⟨⟨(R u70 Z670 70),(R Z4112 u36 36),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,(R Z2433 u107 107),Z3563⟩,⟨(R Z895 u114 114),Z1584,Z2742,Z3830⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3971,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1116 7),(R Z1901 u69 69),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨Z503,Z4049,Z503,Z503⟩,(R Z1348 u59 59),Z2276,Z3337⟩,⟨⟨(R u7 Z704 7),(R Z4155 u60 60),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,(R u57 (R u50 Z2497 50) 57),Z3598⟩,⟨Z929,Z1624,Z2783,Z3879⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3987,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1158,(R u70 Z1946 70),Z3211⟩,⟨⟨Z586,Z4071,Z586,Z586⟩,Z1406,Z2329,Z3386⟩,⟨Z772,Z1534,(R Z2619 u59 59),Z3689⟩,⟨Z973,(R u65 Z1673 65),(R Z2829 u53 53),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3934 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,(R Z1797 u107 107),Z2856⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4015 u12 12),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1213,(R u71 Z1999 71),Z3298⟩,⟨⟨(R u6 Z635 6),(R Z4097 u53 53),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),Z2396,Z3509⟩,⟨(R u50 Z849 50),Z1566,Z2683,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3952,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),(R (R Z1876 u5 5) u53 53),Z2905⟩,⟨⟨(R u42 Z440 42),Z4034,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1291 u58 58),Z2059,Z3317⟩,⟨⟨(R u70 Z677 70),Z4136,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1485,Z2470,Z3570⟩,⟨Z900,Z1589,(R (R Z2751 u113 113) u125 125),Z3839⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3975,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1129 7),(R u6 Z1915 6),Z3096⟩,⟨⟨(R Z525 u107 107),(R Z4055 u48 48),(R Z525 u107 107),(R Z525 u107 107)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2301 u41 41) u61 61),Z3352⟩,⟨⟨(R u71 Z721 71),(R (R Z4159 u53 53) u60 60),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,(R u50 Z2548 50),Z3615⟩,⟨Z937,Z1630,(R Z2800 u114 114),Z3883⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3991 u36 36),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1172,(R u70 Z1951 70),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z599,Z4075,Z599,Z599⟩,Z1410,(R u42 Z2346 42),Z3410⟩,⟨Z781,Z1539,Z2639,Z3710⟩,⟨Z977,(R u50 (R u42 Z1701 42) 50),Z2836,Z3911⟩⟩⟩,⟨⟨⟨⟨Z35,Z3938,Z35,Z35⟩,Z1045,Z1831,Z2863⟩,⟨⟨Z368,(R Z4019 u12 12),Z368,Z368⟩,(R u57 Z1225 57),(R u71 Z2004 71),Z3303⟩,⟨⟨(R u6 Z648 6),Z4101,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,Z2410,Z3517⟩,⟨(R u50 Z860 50),Z1571,Z2693,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3956 u36 36),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),Z1883,Z2909⟩,⟨⟨Z459,(R Z4040 u48 48),Z459,Z459⟩,(R Z1295 u58 58),(R u44 (R u42 Z2130 42) 44),Z3321⟩,⟨⟨(R u7 Z688 7),(R Z4141 u48 48),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1490,(R Z2482 u108 108),Z3577⟩,⟨Z913,(R Z1611 u64 64),(R u50 Z2765 50),Z3861⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3979 u12 12),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1144 71),(R u6 Z1924 6),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z574,(R Z4060 u60 60),Z574,Z574⟩,Z1376,Z2311,Z3373⟩,⟨⟨(R u71 Z729 71),Z4163,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,(R (R u50 Z2563 50) u58 58),Z3620⟩,⟨Z947,Z1636,Z2806,Z3898⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4000 u48 48),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1184,(R u7 Z1967 7),Z3257⟩,⟨⟨Z609,Z4081,Z609,Z609⟩,Z1414,Z2359,Z3445⟩,⟨Z789,Z1544,(R (R Z2644 u113 113) u123 123),Z3722⟩,⟨Z996,(R (R Z1743 u106 106) u114 114),Z2840,(R Z3915 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1003,(R u43 Z1763 43),Z2846⟩,⟨⟨(R u71 Z312 71),Z4008,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1198,(R u7 Z1977 7),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z618,(R Z4087 u60 60),Z618,Z618⟩,Z1419,(R Z2377 u106 106),Z3489⟩,⟨(R u1 Z811 1),Z1553,Z2654,Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3945,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1063 6),(R Z1847 u108 108),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z396 65),(R (R Z4027 u12 12) u53 53),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1234 57),Z2042,Z3308⟩,⟨⟨(R u70 Z664 70),(R Z4109 u36 36),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1478 u125 125),Z2422,Z3545⟩,⟨Z882,Z1578,(R Z2699 u114 114),Z3827⟩⟩,⟨⟨⟨Z189,Z3968,Z189,Z189⟩,Z1105,Z1892,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u43 Z490 43),Z4046,(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1344 u59 59),(R u44 (R u43 Z2177 43) 44),Z3331⟩,⟨⟨(R u7 Z700 7),(R Z4146 u48 48),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1496,(R Z2487 u108 108),Z3591⟩,⟨Z925,Z1619,(R u50 Z2771 50),Z3875⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3984,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R u70 Z1940 70),(R u122 Z3201 122)⟩,⟨⟨(R Z579 u108 108),(R Z4065 u36 36),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1402,(R Z2326 u125 125),Z3382⟩,⟨(R (R Z761 u12 12) u48 48),Z1523,(R Z2615 u59 59),Z3663⟩,⟨Z953,(R u1 Z1659 1),Z2815,(R Z3904 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z1784,Z2853⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4012,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1207,(R u71 Z1993 71),Z3295⟩,⟨⟨(R Z627 u69 69),Z4093,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,(R u43 Z2393 43),Z3500⟩,⟨(R (R Z840 u89 89) u113 113),Z1563,Z2680,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3949,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1073 6),(R Z1851 u108 108),Z2898⟩,⟨⟨Z421,(R Z4031 u12 12),Z421,Z421⟩,Z1271,Z2049,Z3314⟩,⟨⟨(R u70 Z673 70),(R Z4132 u48 48),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1482,(R Z2434 u107 107),Z3564⟩,⟨(R Z896 u114 114),Z1585,(R (R Z2747 u113 113) u125 125),Z3833⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3972,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1120 7),Z1905,(R u122 Z3089 122)⟩,⟨⟨Z506,Z4050,Z506,Z506⟩,Z1365,Z2280,Z3339⟩,⟨⟨(R u71 Z714 71),Z4156,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1505,(R u57 Z2502 57),Z3610⟩,⟨Z931,Z1626,Z2787,Z3880⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3988,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1163,(R u70 Z1947 70),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z590,(R Z4072 u53 53),Z590,Z590⟩,Z1407,(R u42 Z2334 42),Z3388⟩,⟨Z775,Z1535,Z2626,Z3690⟩,⟨Z974,(R u65 Z1679 65),Z2833,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3935,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,(R Z1798 u107 107),Z2857⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4016 u12 12),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1214,(R u71 Z2000 71),Z3300⟩,⟨⟨(R u6 Z638 6),Z4098,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1452 u61 61),Z2398,Z3510⟩,⟨(R u50 Z854 50),Z1567,Z2690,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3953,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),(R (R Z1878 u5 5) u53 53),Z2906⟩,⟨⟨(R Z442 u12 12),Z4035,(R Z442 u12 12),(R Z442 u12 12)⟩,(R Z1292 u58 58),Z2060,Z3318⟩,⟨⟨(R u70 Z679 70),(R Z4137 u60 60),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1486,Z2475,Z3572⟩,⟨Z903,Z1608,(R (R Z2752 u113 113) u125 125),Z3840⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3976,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1130 7),(R u6 Z1918 6),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R Z526 u107 107),Z4057,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1373 u123 123),(R (R Z2302 u41 41) u61 61),Z3353⟩,⟨⟨(R u71 Z723 71),(R Z4160 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1511,(R u50 Z2551 50),Z3616⟩,⟨Z939,Z1633,(R Z2801 u114 114),Z3884⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3992 u36 36),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1176,Z1952,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z601 u5 5),Z4076,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1411,(R u42 Z2348 42),Z3417⟩,⟨Z784,Z1540,(R (R Z2641 u113 113) u123 123),Z3716⟩,⟨Z979,(R u50 (R u42 Z1710 42) 50),Z2837,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3939,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1048,Z1832,Z2866⟩,⟨⟨(R u1 Z373 1),(R (R Z4020 u12 12) u36 36),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1226 57),Z2005,Z3304⟩,⟨⟨(R u6 Z650 6),(R Z4104 u36 36),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,Z2411,Z3519⟩,⟨(R u50 Z863 50),Z1572,(R Z2694 u114 114),Z3823⟩⟩,⟨⟨⟨Z141,Z3961,Z141,Z141⟩,(R u70 Z1099 70),Z1884,Z2910⟩,⟨⟨(R Z469 u106 106),Z4042,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u122 Z1315 122),(R u44 (R u42 Z2132 42) 44),Z3324⟩,⟨⟨(R u7 Z691 7),(R (R Z4142 u48 48) u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1491,(R Z2483 u108 108),Z3578⟩,⟨Z916,(R Z1612 u64 64),(R u50 Z2766 50),Z3866⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3980 u12 12),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1146 71),(R u6 Z1925 6),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z575 u108 108),Z4061,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1377,Z2317,Z3375⟩,⟨⟨(R u71 Z730 71),Z4164,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,(R (R u50 Z2565 50) u58 58),Z3623⟩,⟨Z949,Z1637,Z2811,Z3899⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4003,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1187,(R u7 Z1968 7),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z610,(R Z4082 u48 48),Z610,Z610⟩,Z1415,Z2363,Z3446⟩,⟨(R u1 Z795 1),Z1547,(R (R Z2646 u113 113) u123 123),Z3733⟩,⟨Z998,(R (R Z1744 u106 106) u114 114),Z2841,(R Z3916 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3928,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1004,Z1773,Z2847⟩,⟨⟨(R u71 Z313 71),(R Z4009 u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1200,(R u7 Z1978 7),Z3291⟩,⟨⟨Z619,Z4088,Z619,Z619⟩,Z1420,(R Z2380 u106 106),Z3491⟩,⟨(R u65 Z821 65),Z1558,(R u50 Z2660 50),Z3763⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3946,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1067 6),Z1848,Z2886⟩,⟨⟨(R u65 Z399 65),(R Z4028 u12 12),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1235 57),Z2043,Z3309⟩,⟨⟨(R u70 Z667 70),(R (R Z4110 u36 36) u60 60),(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1479 u89 89) u125 125),Z2424,Z3546⟩,⟨Z892,Z1579,Z2729,Z3828⟩⟩,⟨⟨⟨Z190,(R Z3969 u53 53),Z190,Z190⟩,Z1110,Z1895,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u43 Z493 43),Z4047,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1345 u59 59),(R u44 (R u43 Z2179 43) 44),Z3333⟩,⟨⟨(R u7 Z701 7),(R Z4153 u53 53),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1497,(R u57 (R u50 Z2490 50) 57),Z3593⟩,⟨Z926,Z1620,Z2781,Z3876⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3985,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R u70 Z1941 70),(R u122 Z3203 122)⟩,⟨⟨Z580,Z4068,Z580,Z580⟩,Z1403,(R (R Z2327 u105 105) u125 125),Z3384⟩,⟨Z766,Z1532,(R Z2616 u59 59),Z3670⟩,⟨Z956,(R Z1661 u41 41),Z2823,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3932,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1034,(R Z1794 u107 107),Z2854⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4013,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1210,(R u71 Z1994 71),Z3296⟩,⟨⟨(R Z628 u69 69),(R Z4094 u48 48),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1440,(R u43 Z2394 43),Z3501⟩,⟨Z845,Z1564,Z2681,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3950,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1074 6),Z1852,Z2902⟩,⟨⟨(R u42 Z428 42),Z4032,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1274,Z2051,Z3315⟩,⟨⟨(R u70 Z674 70),Z4134,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1483,Z2464,Z3566⟩,⟨(R Z897 u114 114),Z1586,(R (R Z2748 u113 113) u125 125),Z3835⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3973 u60 60),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1124 7),(R u6 Z1912 6),(R u122 Z3091 122)⟩,⟨⟨Z512,(R Z4051 u36 36),Z512,Z512⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2297 u41 41) u61 61),Z3341⟩,⟨⟨(R u71 Z717 71),Z4157,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1508,(R u57 Z2503 57),Z3613⟩,⟨Z933,Z1627,Z2788,Z3881⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3989,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1168,(R u70 Z1949 70),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z592,Z4073,Z592,Z592⟩,Z1408,(R u42 Z2335 42),Z3390⟩,⟨Z777,Z1536,Z2627,Z3691⟩,⟨Z975,(R (R Z1687 u105 105) u113 113),Z2834,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3936,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,Z1828,Z2858⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4017 u12 12),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1220 57),(R u71 Z2002 71),Z3301⟩,⟨⟨(R u6 Z641 6),(R Z4099 u60 60),(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u61 61),(R u43 Z2399 43),Z3512⟩,⟨Z856,Z1569,Z2691,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3954,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1093 70),Z1880,Z2907⟩,⟨⟨Z448,(R Z4036 u36 36),Z448,Z448⟩,(R Z1293 u58 58),Z2061,Z3319⟩,⟨⟨Z682,Z4138,Z682,Z682⟩,Z1487,Z2476,Z3574⟩,⟨Z905,(R Z1609 u64 64),Z2753,Z3841⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3977,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1139 71),(R u6 Z1921 6),Z3158⟩,⟨⟨Z554,(R Z4058 u53 53),Z554,Z554⟩,(R (R Z1374 u89 89) u123 123),Z2304,Z3357⟩,⟨⟨(R u71 Z726 71),(R Z4161 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,(R u50 Z2554 50),Z3617⟩,⟨Z942,Z1634,(R Z2804 u114 114),Z3886⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3997,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1178,Z1958,Z3246⟩,⟨⟨(R Z602 u5 5),Z4077,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1412,Z2357,Z3441⟩,⟨Z786,Z1541,(R (R Z2642 u113 113) u123 123),Z3719⟩,⟨Z986,Z1720,Z2838,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3942,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1051 u69 69),Z1837,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z379 1),(R Z4023 u12 12),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1229 57),Z2011,Z3305⟩,⟨⟨(R u6 Z651 6),(R (R Z4105 u36 36) u48 48),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1468,Z2412,Z3521⟩,⟨Z866,Z1573,(R Z2695 u114 114),Z3824⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z3963 u48 48),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u70 Z1100 70),Z1886,Z2911⟩,⟨⟨(R Z472 u106 106),(R Z4043 u53 53),(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1316 u89 89),(R u42 Z2135 42),Z3325⟩,⟨⟨(R u7 Z694 7),(R Z4143 u48 48),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,(R Z2484 u108 108),Z3579⟩,⟨Z919,(R Z1613 u64 64),Z2767,Z3868⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3981,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1148 71),Z1926,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z576 u108 108),Z4062,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1380,(R (R Z2323 u105 105) u125 125),Z3376⟩,⟨⟨(R u71 Z732 71),(R Z4165 u60 60),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,(R (R u50 Z2566 50) u58 58),Z3625⟩,⟨Z950,Z1638,Z2812,Z3901⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4004,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1191,(R u7 Z1971 7),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z612,Z4084,Z612,Z612⟩,Z1416,Z2365,Z3469⟩,⟨(R u1 Z798 1),Z1549,Z2647,Z3735⟩,⟨Z1000,(R (R Z1745 u106 106) u114 114),Z2843,Z3921⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
