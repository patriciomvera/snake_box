import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2023603) (lf 286739) (lf 286739)) (node (lf 6912532515) (lf 16107044869) (lf 6912532515) (lf 6912532515)) (lf 14161600707) (lf 68725718605909)) (node (node (lf 1695903) (lf 3211529) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 16107315312) (lf 4228259887) (lf 4228259887)) (lf 119310502125765) (lf 122060556402848)) (node (node (lf 87421443301523) (lf 3547567) (lf 87421443301523) (lf 87421443301523)) (node (lf 846776247694688404) (lf 136352864600136) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040730831) (lf 8781695141208057757862)) (node (node (lf 4228112411) (lf 3342703) (lf 4228112411) (lf 4228112411)) (lf 106115557138589) (lf 52232641470535) (lf 9298240007368016167116))) (node (node (node (lf 172037) (lf 16712122600) (lf 172037) (lf 172037)) (node (lf 15637815433) (lf 12483354682) (lf 15637815433) (lf 15637815433)) (lf 125907571876035) (lf 139103053766813)) (node (node (lf 5570207763) (lf 3522835) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 15704719384) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 15504007363)) (node (node (lf 119307280490633) (lf 3244363) (lf 119307280490633) (lf 119307280490633)) (node (lf 991257) (lf 131955757547606) (lf 991257) (lf 991257)) (lf 132505178595529) (lf 16175145189)) (node (node (lf 1318945) (lf 3424633) (lf 1318945) (lf 1318945)) (lf 69823350956091) (lf 9076798001593970114710) (lf 140203907735787))) (node (node (node (lf 1122313) (lf 139104060407996) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 1917063) (lf 129204361715875) (lf 129204361715875)) (lf 47834058006599) (lf 69825364418591)) (node (node (lf 46730922074131) (lf 3195173) (lf 46730922074131) (lf 46730922074131)) (node (lf 8855301943827497320592) (lf 138550545711156) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1679437) (lf 128108474425509)) (node (node (lf 87421711769747) (lf 3359067) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916399583387) (lf 139653278580836) (lf 103916399583387) (lf 103916399583387)) (lf 6107586579) (lf 129207851638955)) (node (node (lf 2886000675) (lf 3441023) (lf 2886000675) (lf 2886000675)) (lf 140200551866543) (lf 136903762026649) (lf 9372026984762366017710))) (node (node (node (lf 1679517) (lf 1148553160883421374) (lf 1679517) (lf 1679517)) (node (lf 7315234853) (lf 12886089792) (lf 7315234853) (lf 7315234853)) (lf 127008023044291) (lf 140202699612319)) (node (node (lf 117108525703317) (lf 3391797) (lf 117108525703317) (lf 117108525703317)) (node (lf 837768498751226002) (lf 117660629778496) (lf 837768498751226002) (lf 837768498751226002)) (lf 14832738501) (lf 1612349146651181094)) (node (node (lf 4093878293) (lf 3424613) (lf 4093878293) (lf 4093878293)) (lf 68723839311925) (lf 1531270608053633044) (lf 132507057873125)) (node (node (lf 55528894275619) (lf 12885426181) (lf 55528894275619) (lf 55528894275619)) (lf 869299194305052832) (lf 122610379350219) (lf 132507192074417)))) (node (node (node (node (lf 1204357) (lf 135255098540210) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 16912449541) (lf 15503515811) (lf 15503515811)) (lf 1613893) (lf 68725718556749)) (node (node (lf 139273) (lf 3244301) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 16912621692) (lf 4228243495) (lf 4228243495)) (lf 119311039013061) (lf 1859683)) (node (node (lf 711652314142883974) (lf 3227973) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 516119) (lf 119860995244116) (lf 516119) (lf 516119)) (lf 14966972615) (lf 132506789404901)) (node (node (lf 6375858207) (lf 3457393) (lf 6375858207) (lf 6375858207)) (lf 139100905971885) (lf 1540282755446358038) (lf 9298226494919463764140))) (node (node (node (lf 1220741) (lf 2072701) (lf 1220741) (lf 1220741)) (node (lf 127554490237064) (lf 13422878792) (lf 127554490237064) (lf 127554490237064)) (lf 117111747322053) (lf 16980353229)) (node (node (lf 82814444134824463330082835) (lf 3277077) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62126769446957) (lf 139648178307096) (lf 62126769446957) (lf 62126769446957)) (lf 120410416455883) (lf 8634112179769926238370)) (node (node (lf 972861642219094152) (lf 3342673) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120705049) (lf 125358956118106) (lf 8120705049) (lf 8120705049)) (lf 16174948557) (lf 136905372803273)) (node (node (lf 10805829785) (lf 3539321) (lf 10805829785) (lf 10805829785)) (lf 4228341807) (lf 119311441764505) (lf 132507192058063))) (node (node (node (lf 237585) (lf 210015244632126) (lf 237585) (lf 237585)) (node (lf 1053937981860438178) (lf 16644104312) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687948871) (lf 14967070927)) (node (node (lf 46731190542357) (lf 3211559) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 116560715481146) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 128108474179749)) (node (node (lf 120407060603027) (lf 3178845) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 138553901154406) (lf 102816351084699) (lf 102816351084699)) (lf 14295916691) (lf 1062978719843958954)) (node (node (lf 87650737709102135901454371) (lf 1105925) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1144019871287689374) (lf 136903761928345) (lf 9372022478413690945710))) (node (node (node (lf 385041) (lf 3219847) (lf 385041) (lf 385041)) (node (lf 12684992683) (lf 14228267092) (lf 12684992683) (lf 12684992683)) (lf 8486466154191170060422) (lf 14967087321)) (node (node (lf 7822122132367603810436) (lf 3408183) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 29140480991253) (lf 15705047104) (lf 29140480991253) (lf 29140480991253)) (lf 1695823) (lf 131407277777123)) (node (node (lf 10537361557) (lf 3359079) (lf 10537361557) (lf 10537361557)) (lf 68723570810909) (lf 121510330785989) (lf 139104127639781)) (node (node (lf 11611185315) (lf 14227767301) (lf 11611185315) (lf 11611185315)) (lf 4765294659) (lf 121510733373595) (lf 1085498367919587536)))) (node (node (node (node (lf 1335431) (lf 17114783975) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 1187847) (lf 11879637157) (lf 11879637157)) (lf 46734412161093) (lf 14832853205)) (node (node (lf 1187977) (lf 3162383) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 102264782405656) (lf 11879702695) (lf 11879702695)) (lf 128106595131529) (lf 6913024067)) (node (node (lf 1253401) (lf 3375433) (lf 1253401) (lf 1253401)) (node (lf 3422871575) (lf 131955623329876) (lf 3422871575) (lf 3422871575)) (lf 1712209) (lf 136905372803303)) (node (node (lf 14966595743) (lf 3391859) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401697948) (lf 122610110881991) (lf 62129856897103))) (node (node (node (lf 73735) (lf 208915598639164) (lf 73735) (lf 73735)) (node (lf 32438747504683) (lf 14362402902) (lf 32438747504683) (lf 32438747504683)) (lf 7822338331541218279556) (lf 9298154428528259072156)) (node (node (lf 14161191059) (lf 3490073) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 116560312827956) (lf 106114751783085) (lf 106114751783085)) (lf 129207314784459) (lf 55531981545509)) (node (node (lf 32437539397651) (lf 3473749) (lf 32437539397651) (lf 32437539397651)) (node (lf 11584834534455804051482) (lf 136354072559706) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5839167571) (lf 9150666052579048063176)) (node (node (lf 12953329821) (lf 3391869) (lf 12953329821) (lf 12953329821)) (lf 69823216705567) (lf 136903762043081) (lf 140203773485287))) (node (node (node (lf 630813) (lf 1720444884026638398) (lf 630813) (lf 630813)) (node (lf 3288703019) (lf 17046757502) (lf 3288703019) (lf 3288703019)) (lf 113812943986883) (lf 17114587351)) (node (node (lf 83418980732527781374738436) (lf 3244331) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 417811) (lf 126456320278586) (lf 417811) (lf 417811)) (lf 7315628109) (lf 1044961022799544484)) (node (node (lf 120409073901723) (lf 3211615) (lf 120409073901723) (lf 120409073901723)) (node (lf 846779546229620890) (lf 16913350780) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698569923) (lf 62129722662989)) (node (node (lf 15235063971) (lf 1089553) (lf 15235063971) (lf 15235063971)) (lf 35738356260913) (lf 51133398278171) (lf 1657386792662171696))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 14630920282) (lf 15906250925) (lf 15906250925)) (lf 44535120453701) (lf 14967054497)) (node (node (lf 1237015) (lf 3359035) (lf 1237015) (lf 1237015)) (node (lf 11363464594523139899412) (lf 139650862661696) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989323) (lf 131407277777063)) (node (node (lf 12684894365) (lf 3506535) (lf 12684894365) (lf 12684894365)) (lf 106115557187741) (lf 121510330671253) (lf 139104127639725)) (node (node (lf 125906229436579) (lf 14630469637) (lf 125906229436579) (lf 125906229436579)) (lf 6644359235) (lf 120410684874907) (lf 1085498367650955440)))) (node (node (node (node (lf 1597603) (lf 2039929) (lf 1597603) (lf 1597603)) (node (lf 15637733513) (lf 10201653272) (lf 15637733513) (lf 15637733513)) (lf 97926090784102505085681668) (lf 121510733455565)) (node (node (lf 1204243) (lf 3293455) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 117657945423896) (lf 12819226795) (lf 12819226795)) (lf 8560226109437932765320) (lf 15772459235)) (node (node (lf 84122774184073) (lf 3490121) (lf 84122774184073) (lf 84122774184073)) (node (lf 434201) (lf 119861129461846) (lf 434201) (lf 434201)) (lf 12396716465226540220432) (lf 16712016103)) (node (node (lf 12819095703) (lf 3539315) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 8191327264458147414166) (lf 69826438291535))) (node (node (node (lf 1122439) (lf 16980476124) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 15301927012) (lf 102815948431523) (lf 102815948431523)) (lf 8412670172896167501956) (lf 52232909938719)) (node (node (lf 14161240211) (lf 3244315) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 126455917625396) (lf 12953460909) (lf 12953460909)) (lf 129207314768067) (lf 1603336999258325028)) (node (node (lf 50031738707987) (lf 3424599) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559987) (lf 15705342052) (lf 105016045559987) (lf 105016045559987)) (lf 6107619411) (lf 130307900334283)) (node (node (lf 2617548835) (lf 3539325) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 16711885013) (lf 140203773485231))) (node (node (node (lf 1417361) (lf 140204243271902) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 12080783412) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 122610245099727)) (node (node (lf 99516339626131) (lf 3244337) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 138550948364346) (lf 12148170915) (lf 12148170915)) (lf 15906480331) (lf 61029808365639)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 139654083887216) (lf 68723839311931) (lf 68723839311931)) (lf 51132995624981) (lf 68726792429645)) (node (node (lf 12013887651) (lf 12080021509) (lf 12013887651) (lf 12013887651)) (lf 106115691323553) (lf 12765570287955624935450) (lf 132507192107241))) (node (node (node (lf 1302663) (lf 3514795) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 15436226662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477220814650114056) (lf 14832771233)) (node (node (lf 5838675991) (lf 3522875) (lf 5838675991) (lf 5838675991)) (node (lf 103915996881045) (lf 125357748158536) (lf 103915996881045) (lf 103915996881045)) (lf 7449862223) (lf 131407143297191)) (node (node (lf 14832607389) (lf 3342701) (lf 14832607389) (lf 14832607389)) (lf 139100906021045) (lf 972894631594852500) (lf 139104396091597)) (node (node (lf 125906229502117) (lf 15435874309) (lf 125906229502117) (lf 125906229502117)) (lf 13624713411) (lf 990912328639266970) (lf 679987))))) (node (node (node (node (node (lf 548883) (lf 1859795) (lf 548883) (lf 548883)) (node (lf 6912598055) (lf 16107217008) (lf 6912598055) (lf 6912598055)) (lf 15235342531) (lf 51133398294557)) (node (node (lf 1695919) (lf 3227913) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 16643981329) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 122060556337312)) (node (node (lf 118207768879251) (lf 3359043) (lf 118207768879251) (lf 118207768879251)) (node (lf 103366241058964) (lf 138551887888456) (lf 103366241058964) (lf 103366241058964)) (lf 13893198023) (lf 9076843046387410583718)) (node (node (lf 6375596059) (lf 3375473) (lf 6375596059) (lf 6375596059)) (lf 139101174472885) (lf 52232641470487) (lf 9298240007368016167084))) (node (node (node (lf 303109) (lf 16712122584) (lf 303109) (lf 303109)) (node (lf 96768164659336) (lf 12885426183) (lf 96768164659336) (lf 96768164659336)) (lf 117111747289283) (lf 14832804045)) (node (node (lf 1812127763) (lf 3178773) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 131951596797976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1486230763086635074) (lf 15504007331)) (node (node (lf 720660063086346376) (lf 3342667) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362510361) (lf 136353804124246) (lf 4362510361) (lf 4362510361)) (lf 16174948559) (lf 136904835899593)) (node (node (lf 106113677910173) (lf 3449251) (lf 106113677910173) (lf 106113677910173)) (lf 8523358271) (lf 14564384981) (lf 132507192090831))) (node (node (node (lf 9739988966106397196292) (lf 2089087) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 16107044871) (lf 129205167055019) (lf 129205167055019)) (lf 56630151028807) (lf 12913148743045081579550)) (node (node (lf 29139004465171) (lf 3227941) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 139650057355316) (lf 1466419) (lf 1466419)) (lf 5167996997) (lf 130307497681093)) (node (node (lf 102815008792731) (lf 3391835) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 15705358438) (lf 105015911276715) (lf 105015911276715)) (lf 14430150867) (lf 1071986469458690250)) (node (node (lf 3422871587) (lf 3473791) (lf 3422871587) (lf 3422871587)) (lf 140200551866527) (lf 16711885001) (lf 8855513644349823500462))) (node (node (node (lf 1679533) (lf 3162371) (lf 1679533) (lf 1679533)) (node (lf 7315365933) (lf 13422362641) (lf 7315365933) (lf 7315365933)) (lf 127008023109831) (lf 140202699579599)) (node (node (lf 117110136316053) (lf 3424565) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 119859653066816) (lf 1482805) (lf 1482805)) (lf 15906480325) (lf 1612345298024710182)) (node (node (lf 6241361941) (lf 3457381) (lf 6241361941) (lf 6241361941)) (lf 68723839311917) (lf 12544200348022960848916) (lf 139104396091627)) (node (node (lf 55528894341157) (lf 12885991488) (lf 55528894341157) (lf 55528894341157)) (lf 106115624206496) (lf 122610379350171) (lf 132507191877809)))) (node (node (node (node (lf 1335429) (lf 17114800375) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 16912523388) (lf 15503581351) (lf 15503581351)) (lf 46734143692867) (lf 68725718556701)) (node (node (lf 270353) (lf 3260685) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 17046683665) (lf 7449468967) (lf 7449468967)) (lf 128107132035269) (lf 6913040483)) (node (node (lf 963853893275631750) (lf 3342661) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 319511) (lf 125358553464916) (lf 319511) (lf 319511)) (lf 16040714439) (lf 136904835916005)) (node (node (lf 10805829787) (lf 3482023) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 1540278906820018198) (lf 9298240007367613317292))) (node (node (node (lf 1351813) (lf 68726792364093) (lf 1351813) (lf 1351813)) (node (lf 127555161342088) (lf 14227767303) (lf 127555161342088) (lf 127555161342088)) (lf 125907840344261) (lf 16980353181)) (node (node (lf 10134659219) (lf 3211543) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 102266661453876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 129206509478091) (lf 1876069)) (node (node (lf 972865490711134344) (lf 3375445) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (lf 16174948553) (lf 16712081641)) (node (node (lf 12953329823) (lf 3187075) (lf 12953329823) (lf 12953329823)) (lf 4228341791) (lf 14564384969) (lf 132507192058031))) (node (node (node (lf 368657) (lf 210015244501054) (lf 368657) (lf 368657)) (node (lf 1053944579064430763) (lf 16912449543) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98530627489893313900199942) (lf 17114587355)) (node (node (lf 46732801155093) (lf 3227943) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 117660227125306) (lf 3557187603) (lf 3557187603)) (lf 7315529805) (lf 130307497435301)) (node (node (lf 120409073885339) (lf 3195229) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221098) (lf 139653412798566) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698602707) (lf 1071985919098699946)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 1144019871287591070) (lf 9150562459341049888920) (lf 1974385))) (node (node (node (lf 647185) (lf 3227907) (lf 647185) (lf 647185)) (node (lf 15906218155) (lf 14362001425) (lf 15906218155) (lf 15906218155)) (lf 8486466157489772093574) (lf 14967087313)) (node (node (lf 7822230218758660702340) (lf 3424567) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074917) (lf 131954281152576) (lf 4094074917) (lf 4094074917)) (lf 5436465223) (lf 128108608643271)) (node (node (lf 12684861595) (lf 3408231) (lf 12684861595) (lf 12684861595)) (lf 95507501207548606221221916) (lf 121510599237829) (lf 130307900350669)) (node (node (lf 12148056227) (lf 14228168788) (lf 12148056227) (lf 12148056227)) (lf 5033730115) (lf 122610245066955) (lf 1085498367919587504)))) (node (node (node (node (lf 1597575) (lf 17114783959) (lf 1597575) (lf 1597575)) (node (lf 15637733541) (lf 1105937) (lf 15637733541) (lf 15637733541)) (lf 55530505183301) (lf 14832853197)) (node (node (lf 1319057) (lf 3211535) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 105563317338136) (lf 12819243183) (lf 12819243183)) (lf 128107668971721) (lf 6913024035)) (node (node (lf 1677910037) (lf 3408201) (lf 1677910037) (lf 1677910037)) (node (lf 4228177943) (lf 136353669906516) (lf 4228177943) (lf 4228177943)) (lf 62127843434569) (lf 132506789404873)) (node (node (lf 10671579287) (lf 3424627) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401632412) (lf 119311441649815) (lf 62129856897071))) (node (node (node (lf 188423) (lf 1711436585126035516) (lf 188423) (lf 188423)) (node (lf 1342097980676988962) (lf 14630469639) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8412634141899923931268) (lf 1826911)) (node (node (lf 10403111059) (lf 3522841) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 117659824472116) (lf 12953460911) (lf 12953460911)) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 50031738724379) (lf 3490133) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455803985946) (lf 138553095848026) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6107603027) (lf 131407546245347)) (node (node (lf 12953329817) (lf 3416479) (lf 12953329817) (lf 12953329817)) (lf 8523341871) (lf 119311441666201) (lf 131407411994831))) (node (node (node (lf 630829) (lf 140204310388927) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 10200743953) (lf 3020251173) (lf 3020251173)) (lf 118210990497987) (lf 14967038111)) (node (node (lf 86321931657363) (lf 3309867) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959840803) (lf 15704997946) (lf 3959840803) (lf 3959840803)) (lf 14027432139) (lf 1062975421309026468)) (node (node (lf 120409073868947) (lf 3277151) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 17047568510) (lf 855786745484361882) (lf 855786745484361882)) (lf 14698569875) (lf 62129722662957)) (node (node (lf 11476983971) (lf 1187973) (lf 11476983971) (lf 11476983971)) (lf 11806208975238779502624) (lf 52232909905947) (lf 13577312605488510795824))) (node (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 15301640209) (lf 12684992677) (lf 12684992677)) (lf 1477224663142154308) (lf 14966988961)) (node (node (lf 47830433718291) (lf 3391803) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996995749) (lf 116561655005256) (lf 103915996995749) (lf 103915996995749)) (lf 7449731147) (lf 135805324288199)) (node (node (lf 14832378013) (lf 3178861) (lf 14832378013) (lf 14832378013)) (lf 139101174472891) (lf 990910679573217476) (lf 139104396091621)) (node (node (lf 12148121765) (lf 14630821978) (lf 12148121765) (lf 12148121765)) (lf 6644392003) (lf 999920078253867210) (lf 1085497268139327664)))) (node (node (node (node (lf 873787397950718084) (lf 3080313) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879620745) (lf 12080021511) (lf 11879620745) (lf 11879620745)) (lf 97926681079912863791333380) (lf 139103053766869)) (node (node (lf 1543675923) (lf 3326223) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 119856968712216) (lf 16040452267) (lf 16040452267)) (lf 8560262138234951729288) (lf 15369789635)) (node (node (lf 119307817394327) (lf 3539273) (lf 119307817394327) (lf 119307817394327)) (node (lf 991285) (lf 125358687682646) (lf 991285) (lf 991285)) (lf 114912858317001) (lf 15638257865)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (lf 4362592315) (lf 9076798002144061571222) (lf 69826438291503))) (node (node (node (lf 1237127) (lf 16980476092) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 15435874311) (lf 129204227498147) (lf 129204227498147)) (lf 1630279) (lf 69825364451407)) (node (node (lf 7748434236364146507923) (lf 3277083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 15704948788) (lf 16174686381) (lf 16174686381)) (lf 981897982156300482) (lf 1603340847750348836)) (node (node (lf 10404224882845128286226) (lf 3473751) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105016045559963) (lf 131956697071716) (lf 105016045559963) (lf 105016045559963)) (lf 5839151171) (lf 130307900334251)) (node (node (lf 2885984291) (lf 3359103) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 14564368537) (lf 140203773452495))) (node (node (node (lf 1679505) (lf 140204243271870) (lf 1679505) (lf 1679505)) (node (lf 4094042157) (lf 12482723857) (lf 4094042157) (lf 4094042157)) (lf 127008023060679) (lf 140202699612375)) (node (node (lf 117108525670547) (lf 3309873) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 139650460008506) (lf 12148170899) (lf 12148170899)) (lf 14027432133) (lf 61029808365607)) (node (node (lf 1946378261) (lf 3342691) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860085) (lf 138555109113976) (lf 68723570860085) (lf 68723570860085)) (lf 51132995510293) (lf 68726792429613)) (node (node (lf 15235113123) (lf 12080685108) (lf 15235113123) (lf 15235113123)) (lf 869299194305052832) (lf 12765561280206010400794) (lf 132507192107217))) (node (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 1916945) (lf 1433647) (lf 1433647)) (lf 1477224663142154248) (lf 14564335777)) (node (node (lf 5838659603) (lf 3277117) (lf 5838659603) (lf 5838659603)) (node (lf 103366241173668) (lf 126457259802696) (lf 103366241173668) (lf 103366241173668)) (lf 14027448523) (lf 135805189808295)) (node (node (lf 8117414157133615939732) (lf 3162479) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 990909030104334484) (lf 139104396091565)) (node (node (lf 8412526040113556504708) (lf 15436128358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14161584323) (lf 999919527894007962) (lf 203416228479026))))) (node (node (node (node (node (lf 548899) (lf 1859763) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 16643981317) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14161633475) (lf 68725718605901)) (node (node (lf 927837191354318982) (lf 3178765) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 16644186232) (lf 4228243499) (lf 4228243499)) (lf 128107132035271) (lf 122060287901856)) (node (node (lf 118208171548823) (lf 3391811) (lf 118208171548823) (lf 118208171548823)) (node (lf 417815) (lf 139651399532616) (lf 417815) (lf 417815)) (lf 14966972619) (lf 9076870068535266164902)) (node (node (lf 4228112407) (lf 3408241) (lf 4228112407) (lf 4228112407)) (lf 139101174472877) (lf 52232641372183) (lf 8855504637150434525356))) (node (node (node (lf 565253) (lf 136905708339416) (lf 565253) (lf 565253)) (node (lf 127555161342116) (lf 12886007872) (lf 127555161342116) (lf 127555161342116)) (lf 125907840311491) (lf 16980353237)) (node (node (lf 3422773267) (lf 3195157) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 136349643374616) (lf 1450033) (lf 1450033)) (lf 1486237360290627659) (lf 15772442819)) (node (node (lf 7969714099905612644488) (lf 3178833) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120705077) (lf 138552827412566) (lf 8120705077) (lf 8120705077)) (lf 14027432137) (lf 16712016101)) (node (node (lf 10805829789) (lf 3473785) (lf 10805829789) (lf 10805829789)) (lf 69823350956079) (lf 119311441764553) (lf 132507192090799))) (node (node (node (lf 13490135177) (lf 69826438225983) (lf 13490135177) (lf 13490135177)) (node (lf 129205167022243) (lf 16107233392) (lf 129205167022243) (lf 129205167022243)) (lf 56630687899719) (lf 12913288357382577569822)) (node (node (lf 46731190509587) (lf 3309861) (lf 46731190509587) (lf 46731190509587)) (node (lf 434227) (lf 105565599039546) (lf 434227) (lf 434227)) (lf 7315497035) (lf 130307766132933)) (node (node (lf 120407194837147) (lf 3440987) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 131956831289446) (lf 105015911276699) (lf 105015911276699)) (lf 14698586323) (lf 1071986469458690218)) (node (node (lf 3422904355) (lf 3506559) (lf 3422904355) (lf 3422904355)) (lf 864796144299262110) (lf 14564270233) (lf 9372026984762365821102))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686315) (lf 13422960712) (lf 11879686315) (lf 11879686315)) (lf 7896134315035445444742) (lf 140202699579551)) (node (node (lf 117110136348821) (lf 3522869) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661834789) (lf 125357211287616) (lf 33538661834789) (lf 33538661834789)) (lf 15906611405) (lf 1612349146650951718)) (node (node (lf 6241624093) (lf 3506533) (lf 6241624093) (lf 6241624093)) (lf 68723839311901) (lf 1531274456545656852) (lf 132507057873101)) (node (node (lf 10773132750418740527108) (lf 13422362629) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 106115489988768) (lf 121510733439179) (lf 132507057856721)))) (node (node (node (node (lf 1597573) (lf 16712130791) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 17046683653) (lf 127005338427555) (lf 127005338427555)) (lf 55530236715075) (lf 12839352759550854397980)) (node (node (lf 401425) (lf 3293453) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 17046839422) (lf 7449600047) (lf 7449600047)) (lf 128107668906181) (lf 6778806339)) (node (node (lf 963857191877664902) (lf 3162439) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228276263) (lf 126458065109076) (lf 4228276263) (lf 4228276263)) (lf 16040845519) (lf 128108608659657)) (node (node (lf 10805829783) (lf 3506545) (lf 10805829783) (lf 10805829783)) (lf 7084401006900703232156) (lf 1540282755446259734) (lf 1957999))) (node (node (node (lf 1613957) (lf 208915598770268) (lf 1613957) (lf 1613957)) (node (lf 127555161325704) (lf 14228185172) (lf 127555161325704) (lf 127555161325704)) (lf 125908377215173) (lf 139103053717709)) (node (node (lf 10403094675) (lf 3227927) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333661712) (lf 105565196386356) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 120410282221763) (lf 59930162520133)) (node (node (lf 972865490711117960) (lf 3391829) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638710399003) (lf 15705260122) (lf 34638710399003) (lf 34638710399003)) (lf 8855378520966094717072) (lf 16175145161)) (node (node (lf 106113677893785) (lf 3219847) (lf 106113677893785) (lf 106113677893785)) (lf 8523341883) (lf 16711885015) (lf 140203907735759))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 1053944579064422562) (lf 16912539772) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98531217785703672605851654) (lf 14967070879)) (node (node (lf 46732801187861) (lf 3162411) (lf 46732801187861) (lf 46732801187861)) (node (lf 483379) (lf 119859250413626) (lf 483379) (lf 483379)) (lf 6241755205) (lf 1062977070778040516)) (node (node (lf 102815008776339) (lf 3277149) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221082) (lf 16108044400) (lf 855787295844221082) (lf 855787295844221082)) (lf 14430134467) (lf 1941613)) (node (node (lf 11476967587) (lf 1106053) (lf 11476967587) (lf 11476967587)) (lf 1144019321196232862) (lf 1794139) (lf 62129856946257))) (node (node (node (lf 385055) (lf 3260675) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 14362484822) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 14967087265)) (node (node (lf 7822230220957683957892) (lf 3506487) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074901) (lf 136352327729216) (lf 4094074901) (lf 4094074901)) (lf 6376005711) (lf 135805726957799)) (node (node (lf 14832345243) (lf 3424615) (lf 14832345243) (lf 14832345243)) (lf 106115557187765) (lf 121510599237781) (lf 130307900350637)) (node (node (lf 15369281699) (lf 14362001413) (lf 15369281699) (lf 15369281699)) (lf 5570601027) (lf 122610245066907) (lf 8892402629997261095088)))) (node (node (node (node (lf 1335443) (lf 16577781975) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 1187975) (lf 11879637129) (lf 11879637129)) (lf 55531042054213) (lf 16980353243)) (node (node (lf 1450129) (lf 3244303) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 109961363914776) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769540) (lf 13060754226330580041762)) (node (node (lf 10330320810210796666888) (lf 3424585) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1396149972701069334) (lf 138552693194836) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 62127843418185) (lf 16175145191)) (node (node (lf 12819095707) (lf 3473779) (lf 12819095707) (lf 12819095707)) (lf 9298010295745849426076) (lf 122609976533143) (lf 69826572574799))) (node (node (node (lf 319495) (lf 1711436585126035516) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 14630838362) (lf 102816082665643) (lf 102816082665643)) (lf 8412670170696942895236) (lf 52232909938767)) (node (node (lf 12013723795) (lf 3162395) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 119858847760436) (lf 16174686383) (lf 16174686383)) (lf 129206509461699) (lf 1603340847750594628)) (node (node (lf 32437673615379) (lf 3359063) (lf 32437673615379) (lf 32437673615379)) (node (lf 11584825526706189451290) (lf 139652607492186) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5704933443) (lf 131407546245323)) (node (node (lf 7084274890716363292816) (lf 3441021) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8523341855) (lf 136903762043033) (lf 131407411994799))) (node (node (node (lf 9887797121271134814212) (lf 140204310257855) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009387) (lf 10201735192) (lf 4094009387) (lf 4094009387)) (lf 127007083520195) (lf 17114587343)) (node (node (lf 99516071190675) (lf 3178801) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959840787) (lf 131953878499386) (lf 3959840787) (lf 3959840787)) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 837756402579759250) (lf 3318163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1548349) (lf 136355548954736) (lf 1548349) (lf 1548349)) (lf 1744981) (lf 68727060930637)) (node (node (lf 12013854883) (lf 10200743941) (lf 12013854883) (lf 12013854883)) (lf 106115691421873) (lf 12765570287955625001034) (lf 1657386792661942320))) (node (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 15302008932) (lf 15906218149) (lf 15906218149)) (lf 12101424440460528091144) (lf 14832836817)) (node (node (lf 2080579607) (lf 3440955) (lf 2080579607) (lf 2080579607)) (node (lf 103915996995733) (lf 117661166649416) (lf 103915996995733) (lf 103915996995733)) (lf 6375989319) (lf 128108608413863)) (node (node (lf 12684861589) (lf 3244397) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 8117540287063797563540) (lf 132507057823949)) (node (node (lf 15369347237) (lf 15301640197) (lf 15369347237) (lf 15369347237)) (lf 97322144410151951708749891) (lf 999920078253867162) (lf 811091)))) (node (node (node (node (lf 1089541) (lf 136905775456473) (lf 1089541) (lf 1089541)) (node (lf 15637815461) (lf 12080701492) (lf 15637815461) (lf 15637815461)) (lf 112713432342723) (lf 121510733455517)) (node (node (lf 1812111379) (lf 3358995) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 125354526933016) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443769480) (lf 15369789603)) (node (node (lf 88520954912905) (lf 3162443) (lf 88520954912905) (lf 88520954912905)) (node (lf 532505) (lf 126458199326806) (lf 532505) (lf 532505)) (lf 14027448525) (lf 136905372803301)) (node (node (lf 14966841503) (lf 3375481) (lf 14966841503) (lf 14966841503)) (lf 35738356244527) (lf 9076770979996205891734) (lf 13503521126143398363182))) (node (node (node (lf 1368199) (lf 16980345020) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 15436144742) (lf 129205167038635) (lf 129205167038635)) (lf 47833655337027) (lf 69825364451359)) (node (node (lf 1220629) (lf 3359011) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 131953475846196) (lf 132504104607917) (lf 132504104607917)) (lf 1053955576194228418) (lf 130307766132963)) (node (node (lf 10404368998033204142098) (lf 3490135) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916399648939) (lf 136354743648356) (lf 103916399648939) (lf 103916399648939)) (lf 5839151123) (lf 130307900137643)) (node (node (lf 3422855203) (lf 3383707) (lf 3422855203) (lf 3422855203)) (lf 140200686117039) (lf 136903762026697) (lf 140203773452463))) (node (node (node (lf 1679493) (lf 140204243140798) (lf 1679493) (lf 1679493)) (node (lf 7315267629) (lf 12483436602) (lf 7315267629) (lf 7315267629)) (lf 118211393151171) (lf 122610245099679)) (node (node (lf 117110136283283) (lf 3326257) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 109964048269376) (lf 12550824099) (lf 12550824099)) (lf 14832771277) (lf 56631493189671)) (node (node (lf 4093878299) (lf 3375461) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860077) (lf 139654620758136) (lf 68723570860077) (lf 68723570860077)) (lf 1531274456545771588) (lf 13429734148748914294828)) (node (node (lf 8338730055520019054755) (lf 12482723845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115624304816) (lf 12765570287405265141786) (lf 132507192107185))) (node (node (node (lf 1695879) (lf 3383707) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 1917073) (lf 3288719403) (lf 3288719403)) (lf 1477224663142137864) (lf 122060556402896)) (node (node (lf 5838725143) (lf 3350935) (lf 5838725143) (lf 5838725143)) (node (lf 103366241173652) (lf 15705112648) (lf 103366241173652) (lf 103366241173652)) (lf 14027448519) (lf 9076870068535266394310)) (node (node (lf 1302559) (lf 3285391) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 990910679573102740) (lf 139104127590605)) (node (node (lf 1368103) (lf 1916933) (lf 1368103) (lf 1368103)) (lf 15235326147) (lf 1810525) (lf 2023651))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1728691) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745419427) (lf 16644087928) (lf 11745419427) (lf 11745419427)) (lf 8338874188302428700867) (lf 68725718605853)) (node (node (lf 1187857) (lf 3195149) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 16912449553) (lf 7449468971) (lf 7449468971)) (lf 128107668906183) (lf 120960776274080)) (node (node (lf 118208171532435) (lf 3195205) (lf 118208171532435) (lf 118208171532435)) (node (lf 516135) (lf 117661971955796) (lf 516135) (lf 516135)) (lf 16040714443) (lf 9076870067985174806694)) (node (node (lf 6375596055) (lf 3441009) (lf 6375596055) (lf 6375596055)) (lf 139101174472861) (lf 1540282755446358086) (lf 9298240007368015970476))) (node (node (node (lf 1122437) (lf 16712007896) (lf 1122437) (lf 1122437)) (node (lf 1044931881714614408) (lf 13422362631) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 125908377182403) (lf 14832803997)) (node (node (lf 5570256915) (lf 3227925) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446959) (lf 138548666662936) (lf 62126769446959) (lf 62126769446959)) (lf 113813212455107) (lf 15772442787)) (node (node (lf 972865490711134356) (lf 3211601) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8120606745) (lf 139652339056726) (lf 8120606745) (lf 8120606745)) (lf 132505178579145) (lf 15638241481)) (node (node (lf 106113677910169) (lf 3506553) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956063) (lf 136903762043093) (lf 140203907735783))) (node (node (node (lf 7379382255801213173892) (lf 210015244632158) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837765199746654370) (lf 16643981319) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 14967070935)) (node (node (lf 46732801122323) (lf 3162407) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 109963645616186) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 130307766132901)) (node (node (lf 102814874558611) (lf 3490139) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 136354877866086) (lf 105015911211163) (lf 105015911211163)) (lf 14295916739) (lf 1071986469458493610)) (node (node (lf 6644129827) (lf 3539327) (lf 6644129827) (lf 6644129827)) (lf 1144019871287689390) (lf 16711884953) (lf 9372026984762097385646))) (node (node (node (lf 253969) (lf 3195139) (lf 253969) (lf 253969)) (node (lf 11611234469) (lf 14227767313) (lf 11611234469) (lf 11611234469)) (lf 8486430125394151096454) (lf 9371950412022486253726)) (node (node (lf 6641530511650192507012) (lf 3359031) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538661834773) (lf 126456722931776) (lf 33538661834773) (lf 33538661834773)) (lf 8707854109071898132676) (lf 13208364209366475784230)) (node (node (lf 10805813403) (lf 3539301) (lf 10805813403) (lf 10805813403)) (lf 68723570810925) (lf 119311307530437) (lf 132507057873069)) (node (node (lf 10773348923200854310916) (lf 13422862408) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1597507) (lf 121510733439131) (lf 132507057856689)))) (node (node (node (node (lf 1204359) (lf 16712130775) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 17046741118) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55531042021443) (lf 12839492372788972978204)) (node (node (lf 663569) (lf 3326221) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 98966247473176) (lf 11879702699) (lf 11879702699)) (lf 119310502109321) (lf 6778806307)) (node (node (lf 963857191810515078) (lf 3211591) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228276247) (lf 15705210964) (lf 4228276247) (lf 4228276247)) (lf 8781650092566125297862) (lf 15638257893)) (node (node (lf 12819112095) (lf 3359091) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697964) (lf 12617996332616565440534) (lf 69826572574823))) (node (node (node (lf 1105927) (lf 208915598770236) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 14362001415) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 139103053717661)) (node (node (lf 12013707411) (lf 3375385) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 109963242962996) (lf 11879702701) (lf 11879702701)) (lf 129206375243971) (lf 59930162520101)) (node (node (lf 1269787) (lf 3424597) (lf 1269787) (lf 1269787)) (node (lf 11584834534455804051498) (lf 131956025983066) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1728595) (lf 16712016073)) (node (node (lf 10805813401) (lf 3375485) (lf 10805813401) (lf 10805813401)) (lf 69823216705583) (lf 14564384921) (lf 140203907735727))) (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 17046683655) (lf 1417261) (lf 1417261)) (lf 98531217821735768159698950) (lf 14967038159)) (node (node (lf 83417800140907063963435012) (lf 3195179) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 417827) (lf 125356808634426) (lf 417827) (lf 417827)) (lf 7315497029) (lf 1062977070778040484)) (node (node (lf 120407194820755) (lf 3342685) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844155546) (lf 16644915320) (lf 855787295844155546) (lf 855787295844155546)) (lf 14430134419) (lf 68727060930661)) (node (node (lf 12013838499) (lf 1187845) (lf 12013838499) (lf 12013838499)) (lf 1581121) (lf 52233044189211) (lf 1657386792662171728))) (node (node (node (lf 647199) (lf 3326211) (lf 647199) (lf 647199)) (node (lf 12685025453) (lf 14630469649) (lf 12685025453) (lf 12685025453)) (lf 1646665) (lf 14967054545)) (node (node (lf 7822230220957885309060) (lf 3522871) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33538661720085) (lf 138551351017536) (lf 33538661720085) (lf 33538661720085)) (lf 7449747535) (lf 131407277777095)) (node (node (lf 10805813397) (lf 3457383) (lf 10805813397) (lf 10805813397)) (lf 106115557187757) (lf 119311307415701) (lf 139104127639757)) (node (node (lf 125905692565667) (lf 14362386518) (lf 125905692565667) (lf 125905692565667)) (lf 5570617411) (lf 122610245001371) (lf 1085498367919390896)))) (node (node (node (node (lf 1597587) (lf 1144050661371723990) (lf 1597587) (lf 1597587)) (node (lf 15637815463) (lf 10200743943) (lf 15637815463) (lf 15637815463)) (lf 55531042086981) (lf 14832853149)) (node (node (lf 1712273) (lf 3260687) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 116558433779736) (lf 11745452199) (lf 11745452199)) (lf 7969930299079227113608) (lf 15504023779)) (node (node (lf 88520954929301) (lf 3457353) (lf 88520954929301) (lf 88520954929301)) (node (lf 532533) (lf 139652204838996) (lf 532533) (lf 532533)) (lf 12396576851988690042896) (lf 136904835915977)) (node (node (lf 14966579355) (lf 3506547) (lf 14966579355) (lf 14966579355)) (lf 9298023808193998979228) (lf 9076798002144061571270) (lf 69826572574767))) (node (node (node (lf 581639) (lf 139104127525053) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 15301640199) (lf 129204361732267) (lf 129204361732267)) (lf 8412670172895966150788) (lf 69825364451415)) (node (node (lf 12013756563) (lf 3195163) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 125356405981236) (lf 132504104607919) (lf 132504104607919)) (lf 129207314800843) (lf 1603340847750594596)) (node (node (lf 50031738740763) (lf 3408215) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584834533905444192282) (lf 126459138850916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5704933395) (lf 131407546245291)) (node (node (lf 1335331) (lf 3473789) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 14564368585) (lf 140203773485263))) (node (node (node (lf 1286289) (lf 140203773386943) (lf 1286289) (lf 1286289)) (node (lf 7315234859) (lf 12080021521) (lf 7315234859) (lf 7315234859)) (lf 118211393167559) (lf 17114587295)) (node (node (lf 117108257235091) (lf 3211569) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550840499) (lf 136351925076026) (lf 12550840499) (lf 12550840499)) (lf 14832738507) (lf 1892455)) (node (node (lf 981871590655615122) (lf 3342687) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026805) (lf 138554572243056) (lf 35738222026805) (lf 35738222026805)) (lf 51132995625029) (lf 68727060930605)) (node (node (lf 15235080355) (lf 10201636888) (lf 15235080355) (lf 15235080355)) (lf 106115691421857) (lf 12765570287955625000986) (lf 1657386792527724592))) (node (node (node (lf 1695889) (lf 3482023) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 15435874321) (lf 15906349229) (lf 15906349229)) (lf 12101424440460528091144) (lf 14832836769)) (node (node (lf 47830836387863) (lf 3506491) (lf 47830836387863) (lf 47830836387863)) (node (lf 99517816152213) (lf 119860189937736) (lf 99517816152213) (lf 99517816152213)) (lf 7449731143) (lf 135805726941383)) (node (node (lf 14832345237) (lf 3309933) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 990910679573217428) (lf 132507057823917)) (node (node (lf 15369412773) (lf 15301910628) (lf 15369412773) (lf 15369412773)) (lf 13356277955) (lf 999920078253801626) (lf 811059)))) (node (node (node (node (lf 73733) (lf 136905708339416) (lf 73733) (lf 73733)) (node (lf 15637717129) (lf 12482723847) (lf 15637717129) (lf 15637717129)) (lf 117111478853827) (lf 139103053766861)) (node (node (lf 3422724115) (lf 3473683) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 126454038577176) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443753096) (lf 15772475619)) (node (node (lf 119307817394325) (lf 3195211) (lf 119307817394325) (lf 119307817394325)) (node (lf 991297) (lf 15705227350) (lf 991297) (lf 991297)) (lf 14027448521) (lf 132506789388489)) (node (node (lf 8191210140627843104918) (lf 3408249) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244511) (lf 9076798002144061472918) (lf 132507192090855))) (node (node (node (lf 1630343) (lf 139104060407996) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 1916935) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 69825364418639)) (node (node (lf 29138736029715) (lf 3178789) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174817457) (lf 136351522422836) (lf 16174817457) (lf 16174817457)) (lf 1053962173398221003) (lf 128108474425541)) (node (node (lf 10404369013426501156891) (lf 3539287) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916399648923) (lf 138553766936676) (lf 103916399648923) (lf 103916399648923)) (lf 6107586627) (lf 131407411962059)) (node (node (lf 6644080675) (lf 3408255) (lf 6644080675) (lf 6644080675)) (lf 140200686117023) (lf 119311307448473) (lf 9372026984762366017742))) (node (node (node (lf 1417373) (lf 140203706269886) (lf 1417373) (lf 1417373)) (node (lf 4094009381) (lf 12885426193) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 140202699612367)) (node (node (lf 99516339658901) (lf 3375413) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550824083) (lf 116561118134336) (lf 12550824083) (lf 12550824083)) (lf 15906513101) (lf 1612349146651181126)) (node (node (lf 6241361947) (lf 3391845) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860061) (lf 139654889193596) (lf 68723570860061) (lf 68723570860061)) (lf 1531274456545771540) (lf 13429788193594314162220)) (node (node (lf 1351717) (lf 12483338298) (lf 1351717) (lf 1351717)) (lf 106115624304800) (lf 122610379350227) (lf 132507192074449))) (node (node (node (lf 1433759) (lf 3178761) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 16107044881) (lf 3288719399) (lf 3288719399)) (lf 114912455614661) (lf 999920078052524192)) (node (node (lf 84023517438318590189256710) (lf 3522881) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517749035156) (lf 131954818023496) (lf 99517749035156) (lf 99517749035156)) (lf 14966989007) (lf 9076870068535266394278)) (node (node (lf 2080595991) (lf 3309935) (lf 2080595991) (lf 2080595991)) (lf 106115557138605) (lf 1761367) (lf 139104127590573)) (node (node (lf 56628003266595) (lf 1917061) (lf 56628003266595) (lf 56628003266595)) (lf 13624729795) (lf 51133398294605) (lf 2023635))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a2443e892b135e34e46a58d5586aa20c26a9c36d079932d665a8d38976729a42fe8633012602440398a15176604b40864bb381e229b405e853117653546659899c9a9f35144ce4d4d8a6235226a5c0bd01960bf452c4d4981f216226a3c92b1a8b03e443e89350b11350e32586829a8314c42ae4d3f8f1a1b7a69ec55302a934ee3c688589a7314c42af4d3799c61ada69ac6151079301e25e85fa91ff204c603487b90f623fa699cc8b106534c64198b7596ea2582697c4130d6934b629d88629a5702f417f4d299422273c04380c101922e4a433c9ad10cd2e6e5cd80709a4f03e42c54c4d81963132442c88500a934965bb89a09a4714c4065855e90cb105435a486390ca218a690c39906aa0f8268fc4450b0d34761aa83e514c1346e1b088309a33105435a8c1b0ab931262a58c4892ff01c43ce889912aa25fa426c3a1109924764d5891c87230fe426a8436871f0e4402f838e9a2f15142fa4c3b9a2a307c3bc8c3a9a2b20f441d862f18dd344e3458b470f3e2d3a688c831135e21f44dd8b86991b14a464640b5816a042260fc387183d343e2a585430c6134363d5820d0dfd34266848d0b8c521df441c4d099886341e41c883b0c56307a682c85910ba0efc5e84d0389ca019431587889a0313842184cff8b5a2c6a67ec4e1086d33de679877d0efe33da67dc6970da133e6679877b0ef233de5d1806519eb0e1c41e4cf3907220ec1c28ba38c422e8a678c1b3025533be2e2868499db0e0c17e4ceb88b21bf2619c5a9186533a6327867c97ab1eac5ea4ce78366049a672c4210da1338e5e2881a99c31fcc14a87e899b333644f44cdf857208b266ec2070451336666c8c5699b7158466cc92d10e6335e4cf881a99ab2704669c8751035245e4c5891699a3304440d4877922e21dc4d2881a999f1d343664ccd885a15f2665cc17133d33261398064998f20f441d82fd02ee2e32662c69f0df9330e4168cc1981e26ba65fc78f184132f63d08bce99770e8c4254cb997f2161a65bc9a3127132d65d48586996726f449a4cb18b8e209a657cbeb12b932b622286de99571a644044ca983ee1c8434c87610d9d31de2768c76994f0b5c1b682fa994b0afc1ed489b92ae21c603888711135328e1ad8330994320143a24c758a9631d264fc9f9180627d264ec80f1045326e1bc883e99331dd40324c97870620f264ac799108d324e4dd887d12ba1ae2648cc1d17d1300e01280231805323e21686cc991b1dd43f94c6f8ef231ba645cb75125d32263c78c878d161b7a642c68b0dc5320e345878f0dc132063318c7f8f76216263ec45b0df931ee14e808498f310ec36f4c7789de211a470c9b311c131d6323859a98e7203c638c5ad1045257e4d9895e98df1dec03248b192b222c2636c78f109131ae3118c69885215ca43ac875134122d64d588b498cf1cbc4124c65833a0f2a631c84b09f22122630c2d7069922de4d688b698bf1d3c5f34c5d8b0e13dc4234c5b8f2a211a62cc2bf07c5315e0128021189931563d68c538a461fba628c1f70e4e1b3a627c42f00c93136298856098970d644184c498cb2311e25b85fa988b108c2b94c438efe0192615c8131855310638c8820987f18cc4234c3d8f4e216a61dc62d107130e64cf8c37936626c261ac5a7104530ce2a1859c986316c440f4c2f87762e22616c87312d530ae2a185a30ca2166a614c2bf07c930962a28c24984f12e42fd4c258c2217d2472c87b11c9308e15f822a984321f44dd8848983f0e1403249338ac221e643c8932983b158460dc963131624c260cc913182f26cc4964c15901e304e2d68824982321244ce8c0f937a26ea606c74f13e9302e5f5899c981326844d18986980f196c2d04c0588861b7a601c68b0d71232e4cd88ca91e321f44784bf388b62fca600c87912312ffe3b4883a97fb11242c384f90dbd2fee4288bf99272268c4e04bf788b61c0a5fac5390c6a11242c34bf38a8616942ce4bf18e1a1c0a5f7c38307c92fb61c1883a97d726f44b44be9882a1ae25f3c68b0d6d2f964058be38b8e208a5f0c7550eae01525efc0dd0aed2f2e26b8bca97bb1b4436784e30eee01925edc6d10d9e138c2184bd18a162f425ecc7bd0a1602125ebc2450e952f563d4808497a720344044bd1854202125e7c80b10b12f3611f83529797136441c4bc9900e0cfc2fa4bc78f5a21625e2c95f1366267a5e1c0fd01f62df25e0c98b12dd2efe05e855e977b204c1e1866510c12eee0a985f49773269435a8bb790ee258a5dac4150ab92ece2c4855f17532ea449a4bb189ca1d0a5d7c811175b1a7c4044bab818e157a5d4c87d12552e9e39286cc9723001c0f18b90974b154c2a8801a9747187c0324ba186fa2e325cfc7450e9609dc26c8064973b0a740ee4b9b91262e6602a886990d2221a431c863000d2e5e35284b90e912e560668b93800e2e4602a886313562212473c9bd11cd2e3e44889ab12492e363b8876f00c92e2e25b865f0be52e2616b836d06992e1e1d68848970b1d3c5c1c361105d2e0622d859696ff12cc2034b7d8402080c5bdc00700e2219c4d6889296f3224c0384b77905a2dd643a89b496e70ff41fc874296e30c7c5754b6f8a9a153c00d4b6d84121c0a5b5c0dd0af12da60f582fe96cf07dc3684b6396c207dc5b14b6594aa0c745304b6385f62d8618d831f1559) (q (ReplayFast.packedGroup 6 0x208272ace5d008a27ac2e281b3025a39541ef4e958f1a21142c6843b0e013a4e5858e919cda397a747c1d503a60d2a746c0f9152d3a2e5fc8d489d13011424f4e87998220ba742c355136626c44174e5581563952741c26706953a063d888609cff1e34662ccc5161d39f610086930dc139ee63a859b0a9e055a73cc321162530c6407872f186139de25885f2971f2e3c0384e75848a0d2a739c7ff0b3139c618c8a969cdf204c328885c9cdb07dc653496f931225bc3e886e1054a07f41154e6b8f1e1d3c3e8882f054a0d541ee4e699626399e1908a969ccb114c2cb4e638cb62182730c1fd0445397e18d8ab09cbb01140d985c50255396e605881a9c9f393c36f4e598e4a208272bc74f1c91360e6c189689cab0db41b880ec9ca712d42034e518a722c22727c7f50b15393629587f09c9726844d189c1108d39263e88e47905e391661b898499330d4c1a5816b173d1e0e3bb8c988f031e0403187829abb02e46ae490d93562432721cb0d0f622c3a720c6b70d761a3420c4e3f859a0eb41984e3d80c2017c3c24e3b8a8a186c41e8d17079317cc13b816b179601921e3c3c900fe0f1a71cc445103635442c64e37876a38d6320884a9c6736145c34e318fee24644244df38dca37cc4b64e2f8c5e18b40324e2d8c5218ac0324e2b80c2018c1c64e2985fe0bec0ba80e89c4f2b4c1ac8ae897b72f6c01686d09a331a2c68c4e258e5620824c8c9910ff5388e20a8af69c4307b43674c198aba306423c4c7b807a31ea70fc7af0782216a70ec2b50f5e1fc270dc5331769386638e86d49c2f152c2fa4e158ca236ca709ca49010938460cc85a09c1f202c4098b22880b17d42fb8405097938363458b429c1705ac2fc4c2d888a1fec61686de9c1326ac4484e0787f212f2657c6df195e1ad26cfc02902ea31ba6acc7fb1ab2161a6b9c029005a15ea02bca791bba2a244968a8514ea372c02b85fd0c2229a4298881b1996267c20a89b314ca26c4416874f15021c4c6cf497b935625ea49acd731269306e2ae8c1b0d7124b602b8615125938161ad89b5106537ee405881e92c7184402b49318d163652496c0570c222a246e58dfb14f22ecc04b80930bfa29a429886850b8e170c52a8a65088a24c454089631c0a1b7c3488693125a26cc49b8d26925b24b44d8855d0abe20b420887571a5138163c6878f179e2a324b1c53112de262c49d8d26926329e42988445126229d404b80950e3a1fcc3b08a7c9263025c04a868b082a15744958931137a262c4b489630dbe378c3c68a810e561fc2701c5e51011380649580f9137a24d42c54dfb9bf637fe40688209bf31d3c6fc492f934624ba6fec349101137ee02b8dcb0bfa1c2c388871714ea2a045328ddd15121d3c3088a690a6237e620a855d16ef2ddc49748738f9e21cc4c24df78f6221626f8c9a312c124666f889c291db23b448c4dcb9b9637dc54285ad14d91d063a085fa90fb1d3c43e8c88922b268c48a4df794da2ecc04b8093064229542d786849beb037417e48ef920223ba6f9c9a3138221226f8cbc10dbd301e00b80b3180d37be3a083529bdb1e3c6f5ca791bd31a7c53e4de783ee088a6f2c0b702a9378e345874f10c937863c687449bbf10542b24ddd8c2a015a6edc399109136863d38da09bb311146ebc5870dbe37565e0893a9ba732246b5884a9ba335ac4234dcf8e9e34926cfc097012a1d346cf87ec9b9b082437f405780ae372e5d98dc29b931e343a14dc785ae32aa6e2c70b0dfd370e04b80930d0937064c589889b7f202c4114ccb9036332c2ae4dbd9026165a6ddc2db101136e62a185969b6f1a5c0fb870f0da136d61d088489b67204c42c4db1888a321a6d7c76914f9358e3c7844516cb32e442340579ac62a142e38a5500b6015c2dc863116ca2fbc18c8a5897df02540498bee96cb358c54285c716c936b618986e4912b22540384d259a4a206a6d5c4450b1536a62228d269b4f30e440d4da58e121b326b1c05700b6358c3188da38b76356a6b1c31b1ac629626d0c81110b1367e3cf8a7c9b3b1e343f74d9b816a20226ccc01702a6301a6cbc3db16c536563a786b49b270c7c5424d7f83be1ada6b2c82d0e9e29d25d9cd7f1aca2a144058bb31b2316e44114d8f8bfa20c26b2cd5b1aca2ecc049809101c619a40964d8d9aaa0f826c5c35b106121f64b4887d135e20b2439c873136220b26c4c7130e3e29e43458a749aff35fc5d9807700e618443334d7f976635fc5428c35901e30d26bfcd7f1765361e5f589ae9b0b1f3c4ddc9bb1b0726f44c14d818f8e1d0a6bfc09301220c6c1908a5914aa16a4071812c9afb33044184d7b905a33044234d798f1e35de66a884697af1a9c5eb4d3f887634fa6aecd5d101135d62da88229ae721f46b8c99d103535be3c688469ac31c2c3e34c9d8e9a1ad25d9cbb30cd2358464e8a849adb21f44c782c50ff530b6616899091d7268c4754d6b938235a64d1896c9acf271443c855c9ac335846b2c31b14b135866b08d63812a024c18f8bef14c135865d9805b00ae191c31848ed92b223b26afc69914f9357600a80170d51356649b89b31321355e2988445082a161c5d4855c976719a46ab8a85176635646adc32114a9356604980910255355e53480911766024c0958a55104629b429886330bfa01dc03988011016199c6a48615126a) (ReplayFast.packedGroup 6 0x26cc4a148f3936623ca44fc9bd113d22664de8898839326f40e44897937a225a480c9bd128102a648080a891f3240447c48b3920222ca482c959128d240e4ac893c8ff726643fd48bd932e1fea450c9930ff5227e4c787fa913b26543fd469592b61a521fac90507e9226648183f4839322f40e440a9914202a244bc89d0151223e44f80a880e32264038488b912e01c202ac88f00a92226444805490df222c02a400790de001a436c86d000d21ae4358006995f1a2c6574bc380662f0a5bec03516f9357605b8d5c980f154c6034d0d8aa63662682c03f1a09340634c8eb8987b204461e4bd98d46343228bc03f17b103fe01980fe855b023415640d180420342155c08d0555079601181e483cf008c0f34205806a0812225c0370895113e01b844e889b00dc226441b804a106a20cc0250831010e0478516803f007c0214519811e1462067c021019d262e04a898a99fb00b46804cc7805a33f205ac03b01692fce40a8bf288db00fc2364465807e1192234c03f08d111ae01f846a88cf00fc2334435805a10d2296c0970a59039e01480e681d700a407540e9805203a2076c02901d906d604981b4808f00e40234bd1807e2f42084c03b0211043601d810c821700ec085410f8076043a218c02d086103be01480ee85830254160420f807a083a21bc02d086d10ce0168432887300b421c41fb805607ea662c4d51c0d0e46016839097ab1c94412498b84ca0b024b0c6990ed61b3a443c96116263b4c4434909808a04aa443ca6913d6221c58a8373107a20ec7168771161d221e4b08b13162224243ff888707762c5c5168a69076e0ee4042839917aa25844c54bd5902a2c1c749874f103621d44da89c1105a212c2fe86330c6e2c245878b6f896e17ca4d8c4b70e9126261cc8cd092db146c24b49619212221c5168a69076e27ac4068961057e1cac41385c70b86011c115822d0396083a4b0c909101a2c3444383bb162e2c443c7880f160e0e6442489c1134625844b6898915620c6454b8e9b0b8e2bcc41384450e4a32245854989921220345868e6d194e2c2c0ef868b1d3a1ada484c887145a29a41db83b9010a262448482bf17aa1c543f884fd198924265888a6913d63b545898909198e397a4d0c4630e0d2426589888707762c5c1cc8cd11626397c4c4888707762c5c587878d162a2c4c5168a69076e0ee40428399079e0cac7368b0b0e9e242440d899f134226cc4d189b1138220b442585fd0c662dbc27e84631daf1a0c33e81b30b95331e1b98e6d198e20ec41e8ca71c7a13940f98064998f0b5c6634ed5988226264c48e2516263b4e18d832115622a5c768c36d1d9f06cc6144e91896e1d0a73fc1ad07c9366e28684ff0fe135fe3f585010fe526265868b111312262e5898b0d110e0eec58b8b110f1e0e647488b0b0d1621244e089a312c20c6c5588e9d1afe329a4c4c9891d2e2bca4c4ce5916163a74345888707762c5c3c78399109227044e189a3131625844b689890d6a32245d2c4710f9d2dbe319869f145a27ac383820916de2c1c31b8b09096e2e925b7ca2d13d62dbc2cb85a10b5e366a484c74f14ce27a423784590e3639fc42489c1137e270c4d189b3131625844d88989105a242426487ce9c8312dc34f87b30e852e965d285f292131d3c416882f02ca1f4412d8055111622244be899b11f624241b582eb1c813b3625b850e9d9718cc33f4ec98b56165a763c3b310913b16022812c98fb205463e48e39346238a761c81510113b0631b8b089d7f07d43674ebd901a310275dc80b10b53ae63b5874309aa1b3275bc19706993ad629c8b069d6714a43414eb18eca1d9c0324eaf971a20ea735c23d0695221e4438b131cbe221c589836d1cd60f7a704ce0900e13ab613582489d5711147274e7786d220c2735c1b31ccd223602a89551119395631b85390b0d390e3fa86b497c3334c4c3496f82ee19fa4b4c807069924e63a686d2910f395453489eb18e63aac58a8eaf1c862c5c4438b11057e0f741f1835506e20dbc03282bf11221e345838af310421ffc406882712de2c344b489c1088a268c372830b127125be448878d108e18cc31b8b090cee19ec2f984d90fe525a64b589b3136220bc3a688938cf61fca448c7eb09be1fc2443ca671c862c5c6398b0713d629a47558b151d5a2034586878f1d5e209c72a8af3088a1ff42e38a9701f224e44d189c1108e18fc5158849076638dc03888911356235444989ad110e18dc5848633136a261c51680470ffe0f3c4f48969161639b4558896f0e9a2f843678b0f02b20da40fa883100ca17f473b496f8fa220bc1b382aa927324e44b68e4e92d31e3c3a7868b191225bc4b4898b137a26dc7354ead9d5e2082721cc73160e3954579880b1cb22c2c405885b1d5a390a757c9eb14d23aac58a8c73160e395457987250e321cac5858b0d162211147568b17191225ac4b489b3137a26c4735c9831cd53ab6345880b10b621743c68633088a375c3258e509d570dcc41d883d07ba0f7c13884e502e601926bac80f1ae9391e72387ce9d5306c41f04ea78d162c2a752c2bf0e5a3932433c867000d21a6155805510d2235a650cca106953a8e4cd89089cf30d541a54e559caa2a5c7508e78920f26b44834ea18e5e3a7e2e188269d3b1d343a78b1506e620ea74dc72f1d3317244134e978e5e))) (q (q (ReplayFast.packedGroup 6 0x3fde1ff850308c93fd6315883c9fe71a0434384ff0a593fc62d68b1e9fdf211c3c78b429fdb24940214fd99dea18ac7ec4feb976e22727f4c08f011a1f527f3c093012e372c3414fe5875e3f8e3cb884898871df46214fe197fe2cb44ff8cf69fbf05bc3434fdd882211ca5ffcbff0d321da4015802d0da5370e7a989409767370c049809717661a1a7edc5430aed3f6677a8eaf070a38b27ebc62510793f5601b80330b153f4e30a86470d013f460218fcf80aa24a25ffcbff070e34227e6c1ab07c13f2e258852c9f931f541aa82a507b53f1e2db86110a8a3db25c0c5ab17013f1636f87f50b0d3f0e1af88309f830d747dfc757105d3ef61ae882e930326043ce4fbb87f23ee626a84329f6f0d5471f4fb58bea3e2c2bd4fb384660cba7cfcf9f08e53e8e299855c887b10f47d14fb18a8616942b94faf8d162d2a7d6c1c704653eae26a85f89f530aac3eb4fa78d9e1b4c39184309f4b110c37249198f32110c48c8c949f4714ec2c34fa192ee1d727cfccb312213e760788f34889b14c42c343f187e211327cdc3a110953e6652685f89f2f16f47b64f8d9f1a17ca7cac7610d993e4e1348744987330e46c54f918d4e20227c7c22f065d177625185dc9f1b065c2fc4f8b82d202b40734f898ed220fa7c3c22f0e893e161ae882f04ae0cba7c1c3b1075e2de27c0ca59001e004c00889909eff150c2bc4f7d9982212a0bfc17f014604f27bdc28504653de6306886f12993dde00889989eeb06ec12982329ee72dd4417409b813614f42c44f718d321b4a7b7c47d14c53db621685729ed714f405185889ed3109c2b94f67917604f27b2c0c702792eae29b8baa9ec72f0444e4c5d8c7e31727b0c63f19723252792c61b107220f42a28f2507913d7e40687069ebb2af43c78ab89eb720f441d877f17453d6620a84789eaf1c4c63e4f558d162fa27a9c68f0d1a219a7a8c5350a6e219a7a7c1d3048d3d362988b269e97227c4ae86b69e9304bc2fa4f4790ea23d27a2c0c70ac13d0e79a8a6c9e83105435d4f3f981e292279ec78f15cd3cee6d78a7499eb188467a4f3993ee1da44ff4f378d4e08ec3a24f358a621622799c53111413cc6009800f00793cbe04e813c9e531a5c3b08f289e5b1a643b686d29e571a5c794c7090d9d3c961c38c1f1796138c2fc8f250af538ee5ab878f16910f2641e8839079217d2683cef50c3e18846834e0b8c3620f441c82770a8a35cc71d8e0b0ed21df4032816b02ea17e42bd8f278a0a3312705c61b107a20e413b85451ae638ec705817500ca2f2c2fc8f25815a2932705c2770a8a186c6b985770af616f4271843300ca0fe47054f238d262dea790c76916a53c7e3c78b869e3b14d429b88629e3715044354f198ebe01544bc4f1794ee28ec5cd4f158a7e2502789c5a90ae53c462a0853f026e2dea4e2c903138a2912787cbf9108d3c364df88469e17142c2324f098d2e1c2c40686fc9e0f03842be4f0587620ebc5cd49c9901a2722781c9c11e030b344504eff82722e4a77ec5c1104518b677a862f0c5a341e5c68d0694e329c4009800f0022255277dc2cd12813be616389409def202c42e4ef5907220f41c38b8c9de7303c5224ef1928226fa777cbcb080e138c27088389ddb26fc5224eeb882e1572774c91f09453b9e11b87469dcb13fc284849c9dc7381c201859c9dc3091464c4edf81ca0e0417e4edd81f2163276dc29b053e077276cc20d0e0d3b561228eb10e893b4e75887429d73020c2828e9d8e9626cc1234e938a1214142034e07807e00ec2ce4d9983360432528ca4515a529265228a48949b065c0aa4a4999762b12514ca29169929161d6884a948300ac01482fe947b1a9c16c88089473151c3528808946b066c0874a318d421bf2516c2d91012074417d4a298e9e2ce2512c00900160b82510c0f91535287635286a7003528662bc81770ae5285616d85491011272e5d986191395284e132874494170fe421189cc9407362c416874f156d27ee030815493e700ac014830293a700fc01e8706939b1d0c4d9878a9397178430e89b300c9272638b8824937b12e420349b38e8609ac3a5401b9406006a4d6c9ef135926ae4f589aa9347278c4d1499b9416266a4ccca071331265e5078996932b27fc4ca499393ce264a4c8c9db1321263e4eb898e92fb27ec4be495b93ee256a4acc9df12b125564f98954810b274c042494b93a6252a4a3c9d1128d00e60138038805f272c01748fd803a23f24c5c28f1315011e0138046803f0224018801e810b2734042401380260212008c0110109003e00780848037291400d49ad9462006a4d5ca2d0035268e512801a9337293400d49999492006a4cbca5100352656520801a932728a400d4991943a006a4c7ca19003525f651e801a92b728e400d49599442006a4aaca350035252e50a801a928f284c00d407b80f6006a03cc079003500fe01f801a807b00f400d40398072006a017c02f003523f64e4801a80fb01f400d403b8076006a02ac8fd00a9001e47e800691bb23f446e407192aa01c2445c97d111521be4be886e90db25f4436486b933621aa461c99b118522b64cd88ac914f266c45348839336220a4a1c9ad1295247e4d6891e919f26b446748c1935a2302452c9ad114923364d588cc918f26ac46348a1934622824a0c9b313210fd64d983f4927b) (ReplayFast.packedGroup 6 0x20b2848c09d02753efe1b38fbea11f13247d4508d9aa2162a845c7210da9281e2a2857a93af1a2c6ac4027804e0022014c6091059009e014802706320c6c4eb8a07203f171c80f4283850638224edc693128123ee3ff8858801300244ed436b90de23ec1b550898cc217ca520c65710b900260048a40a10f0efc42e505d913e26724f9c36d0695277e3ca863f109d017626384c91a8100ae0b281611a7100764008807005500362d9859a801707847a84009803a0034005800900ba26644ef831b1346276c82e89f2803b0024006800b133600744ac82d713220174842c31b1331420e1da8b7896cb18fc5b2508183661a0434185c51ff9419640083bb1ae7192c42e401d803a35cc4cf8c37105e0d541ad9080805b369c417402b8b5e166a00ec00d0016002400e801b100a00b40159064a10327cc4ed507f84861d12356cc370d5a20b283ec557128141ee3cf8f568d5b305c4a086ad0ab941e60d983e2803b0034005800900ba266400e90778636264283ac1b307c935ce006800b0012017440d8998941f06740cb834e93ff19545e349ef8332048a00ec01d20ed277e006800b001201744e8c31f1331007683a89ff141e0074006800b001201744cc89f306aa0b5c4ef83831336274466b49eb857e08b24e8c00d001600244038c3711e620c471f85fd025e35cc2fa89eb0c02255200ec2d713be0034005800913e60d54161880713a2007431990770706266c52289c1137e32dc61b88f31f0a20c44178e3f0bfa057c2688d73110a27ac45a860112aa05fc3238f3513dd41de006800b001201744cc831f13c527fe83b8651100227fa83bc80120ee27fe4ff8858a0ef00a40138009146a41dc4eb81290ce2048a83bc00d0016002402e8321133141d616b89df10020e641d68a0f13fe216a45fcf1d117e0792839c68d0d1e218a838c229045a0a44160405d80ba20046384d059002201c3288d04a0b71e3c7244f399e72006a7f5c7f50ac12896346868f172527de4da882e93cf22f44818d2680bb0024005800d00ba266c4f788010586208c2dc85c313d6279c2988e591d7a38944fb897d144a006a79cc87d12f928963458feb1bc50176400800d0016002402e88230b8e263c41e905d20b5021631b8cba80bb27bc31289eb00120034005861512aa17f4400880500ba00ac41185c70b8619a44c789e7010a3ce44fb4085a0e218dc5078085144941c629884151a8e1572837c94120db24dc6a44f398d563ce47d349ff8f4227fa042c80110ba2f3c15083c3010a1edc4ff506b87762172834c74f0035419e20b840f172541963a6874f0da627da831c89f135d41863d98e9ca0bf14142fc505d801600241c1837305c1289651289f30706416e18e89e2a0b306d4338818f10b93f6e2d18fdaa0af1db43b58064a0ab038c17e505380c2017c3c450518b1637566ea86e2a09f111c2248b7aa09b0e241c58064999320ec41c86cf02f23322825c37b06fa38bc03284e310714126705861b107a20e41bd837d09c60192823c14b0bf141161fb846ca08714ac3435041936a37c435a503f95e20e6c56d503d90020d341a98269072d40ee1a6826906a540e60c5867ea06f31841a882991d5940d60fb86cea06320bc416836506c613247e84191832206d2816c4150a66360e7f586b4974b07dc3b6876b05f60bfc0ba806485931a3c16488a0972307845c8490f86ce1d6c41749078d1e0b244a0487d8e9e1a2c3c7902d1092360c48386df195e21f44b58d69004a13344af8c37130e2f9c4178fe90fa2059412f888d07a2236c15549078f1e40b442488470d161d3c01b8ba509ea40c44c389851be235a461b8be70d6a300c641882d07d2241c487844b0b0240d2483c4cd0372241c43384190a6e40d618688a0a06700dc81950318f1e40b442384f5174a00dc4248d8303121a2c3a78fe90f9e382449290310d6a2edc4db882d0992010a818c4f5098e010a816c78f0d161d3c4e089bf138637c46b48c371b822f9c35a8c03190620b44178fe90fa2097c0dc84cd04fe05945cc888d11ae23141558b8303c92e963c7868b0e9e40b442389c1138637c46e08ba50d6940b6222878f206218cc222878f0e9e40d43e7902d0a22300c4f68bb7134a26dc40d882d140a17f42d6867ca06b00dc3c7868b0e9e261c4c289831be230dc6078be70d6a300c416882f1092097c20981651b0640ce5cc9026a0631a2c3a78fe914d6261c4c28df1186e1ad46f1882d0812299c2fe8543205f168c2b9502d806e1e3c345874f0f9e1f4428a84710d6a25745db8c0f136e2124416882f1b06409c0b2825b1731360e3c7874f05120a046418d830fa134166828596a057064c08450298d421a8c4ca502789ea40960c48b78989f15dc2bc8179189d408e393804509353a764028e9c9f6310a47d850218022004c01d501f836604b280ec63b192933a62918ce89b4b10bc6d24f6f811e02247b7501b8c6e2c6a80cc5290d0d405e29985d6a02b0af43f7501383660f7a808c80d10452d963ca844116c93d961788f65066906fe0df81e6984330844d7500f82be3de2806c6911141402e3a787ce9f4322347d050098c0a181c7825007935e24042ea500591f226e2801c13902660342800c87911793ffe0d986809ffb13ec2964ffb84ee0e327fcc48307ee10ca44dc5450c2215da321c89b0c85)) (q (ReplayFast.packedGroup 6 0x45e63998a8508121a243a78ce30d6945de04b80950fe51cce3999166a2eb30dc5f7c60110591cce5f78a810e561cca6f6c5311bb11cce5f78a81012e025453e8ded0e661fca6f6c097012a1fc25f7c6ab125a200c02d917514b237b48b48bef14d215ec53e80dd0d4e1a944a54bef9bd22fbc544874f14f221f45468ded14ca24b4344807500e601dc8b78601172229c26f6c5c317652fbe8ba8a590f961aac49687fd00ea01cc02c805b17de20e441e87850e660de46f68a8d078a216a6f6d17514b224b441e837914ba2fbc530916114da37a453c8095012237b46da89c11ad23224641844503fa2994397822aa2eb29f434f9174906b361c41a51758d4e016417186ab20af07ec03a820f20ad45ce1fe8436a2e3054c2fc516f882a45b635a916b976e26dc416516987fa10ca8b3ca7d0d3229d28b2c95f126d458e1fe910ea2c316b45d94fe794da19447f34ef18a723bc485e515f8c0229a28aecc0f18b5456e2048ccf10591c163fe8704a2b304ac09680ab021d455e0718576a08b1274822849ea2ab1dac21287430a16101a8a9c2bf0fd544663879118a2a30e1c5c650d9902243627dccb731f71453e0bb8cfd002e03a28a6c2450e91450e17f82fb02ea450a8a5c2d705f645261ba837700c9451e16c869d228b0bfc17d86cf0da205d4271914384ee01925cec6a70e6a09d45ce8c98a2830f0412187b910c244fe3fe8744a27b090c1a582a10e893f8e1a885ef0e910a061408fe2a27720b4418875506be221289cc801069a0d4c0bc826900c93f165f58cb31f8944de15083cd01021f1289ac69d0da544ce272817900c93c6e29f8f1aa263059c0aa512f8c9e143a896c93d0baa405c42584f3030202740ad828d111622545bc88bb10d63d4c09d82d3128144a6894862b1c5a31bc895c37b107544a641e883906fa31ba893cb8d071620f2892c52b0b6e19f2891c20b0dfd34be3ac8d2ea2430ef442d511f857e1fca88ec6111fb5446e16d869f10020b644e982d71d3a13641fc83ff0dfa36dc88cc7150f15445e01280230d75445685982cf10d5417e2a2905f1a2d444e52a80110026003c4c749d7858a275a877c17501cd42762468cfc81630bfc0588d42a0af02540488222a0930aa45cd400980124122825c00920954136004904ca04300248104c438012310a7adc00920ad3abe0048eae8c5b00243164ba580122e92664c0091991313e0048c4e879300241e44f3180123d6a683c0091a0d33ce0048cf29e4b00247984ef580123c92771c0091de93b560048ed49dc30024770407b801201ea769c0091da5272e00489ca80f3002403c403b801200ea03ec00900f900f6004803c9c0f0024703403f801200fa4e9c00913a53ac60048ee29c5f0024717478380121e0a716c0091c5932660048c989c5300247584d43801238a268ac0091a29340e0048d0298df00246374c3b801230ea67bc00919ed34260048d08983f002460f4cf9801233e25d1c00917452f760048bdc80cb00240324b9f80122e7a5c6c00917192e860048ba097e31a2c44f4b91812e024c6a1483782f205b41a7462f900220145f842f5900e252c889874d0c5e43bc4ad8b9105ea16f44cc88370036206c4cf895f213a15ec6cf883c906f43bc4ad8b9105ea16f441b899885eb18bc41e8b9121de444c40385bb221e15ec0ba82f4a21f138c2194b918012444c4a58b91100e18bc2bb8175107943be8779112a21b18dc42350ff864e263a84ec0091002201401e803f0812123435a8703213920de00486ab0f9618bc8898807007a01ec01c894b107a09dc41b90f10c5a2e340fd89a3221e05d4886857b091a089a41bc277100e1e1471e84290ae615ec2df82f585ea039a317c0092226252c41b862f21fd444e3128838a223135425d510f84de0b02886c8070aee0bd4885c325132144260b58154a20f3354425510599aa2e1a881c267048d43ce00490f2a1ef43dc41f5101882a332a87fceaf132943f60b783e0a1f70e0c87b883aa1f305b40ab502589da409287bd0f1132943d634f88110e0d43ce3c6878f13a625f2878c0090ee2252c5c68009071638b441e4fd980123f62877c769132943b60e0820497232e344ca49e3882e103c5c843e98fee027c42388490dbe1b841f481c30512278a875c1b50d0543a634f879f0e01439e2958713093143962c584f50b1127262e189c8a1c7170c84b50e18e56209a86fc673092d4376395881ea1b71a7c3da907ea1b31ec442d47db8fb61a0a86bc4670b41435607b86391e69434e3038830a1a318f442550cf8c7e3252866c87d0035432e3008ccaa18f14e486350c9881a1a3435c50c78c6e1622862c5230fd1430e63b8518a18321fc00f50bf874e2e6a85ec637109542ee298858aa17317cc85bc50d0e8524e63448938a16b06ac33f50b385a214dc4a048d991962362858c47d08f213ac28c4feb88162e4a013c4151fd62192004c027001142be3008830a15b14cc300855ea157094c5c94f7f8b523dfa854c8c303cd429e27a86dea14b232c10250a385420f2a850c24307820d4a84fc6010c6e3df468d44418c7e11042c34d519aa2347a84ec68b12f9426e207886aa04f212c631864293c7219c8134027804e0c5c4f14d478a66348c31b8d469e731c5c79c50998ffa207a84bc729104d363e1aa8d8ea12b140c3835093899a) (ReplayFast.packedGroup 6 0x1cc540881b012e0254049899f133a30dc607882d10621d341aa87ef07c201de3c68dda80e7016454680570b8e2a142d78a6d00e612645448a11010e273c40d899f133a30dc607882d1062098c015888522ee382203acbb300b22a3402b85c7150a024453084991512206c04a8093133e267461b8c0f10623484425407389322a243048a7d105a26d44d7892f12021264544860900ae025c049807500e601dc5328a6d1b9616bc33f86330c8e29c429985d509861572532c05709322a24298892d14ca17145d94a7d89322a243048057099e2ecc2e385af150a29b453cc531199529761b28a598c1620c2496c60908221572048cd9300b22a341d1809300ae171c0488059151a24b404b867f0c6604ac078884b138226fc65b8f43127a30dc049892d012e015c2e3867f0c66016424c8a89079e01d403980770c8e0f2c5388601215e346c625901706aa296452e812f18c129d615390488d5b1d5c15487d080b3015c049809117663f9c2e385c50a622a1453286ad103629f44cf899d182e30dc49e8cb30abe02f402c8a79088a162c078812280b31264544805900ea01cc03b88110f622164319864b14e229562ea882d09421d343a146ad89322a2404b80930bfa457c341405794aa333c02b8a8d1766356c2988a5509322a2404b809300ea01cc03b892d0b861a0c5c88a650c66457c538906d0a62016460b8c370abe1574857882d08121054208840b06aa1d341318a751a521b343858a791a96111434982c31ab10fa6356841a80af356c2988a55012e0254049917b1502015c341863307d2211c3c687f10e56353c6b243e99ab6025c04980570d0618cc2988e8b14a9015e24c8a8914aa025404985fd125a2a1402b89bf186e0ca468e883080af15545d98d5b0afe24b42e5917b150214c424c8a891aca17f45088097012a021c4e7899f134a305c61b8bc10abe157441680570e9a29e43f987ef1b121e341f48940a2f729548bd8ccf86422a1202bc6d700b217f402b882d0aba1c34667517b89322a246ad8bb30a62025c04a8093125a170c3418a650c66358c53c880d22f6298441083e507c61c2c1aa839914ea212c3a78e86a2f70c7452a51798aa220228bbc7971d8d45d612d87d6a2d303dc3208588a2c3096c3e84c5d9966303c62e4bbb8aa62eea6adca6d1ab6458454251679976456e4e089bf125e30dc8ad855c999f10246674c8b991642b287bcda7215d415e8ba899e9e770d644174de989da13e43e74ddd83be2f9a6d7c4b90be5258e1928f808933377404b809317661a0c319849912c62a141908a550b5e17142dd8a6d14ca29a440d874d012602444cf899d12be305c6598f3501e2048c05e80271e75357e38588209a8b0c647c04963976616e453485ad14da171c52a85c314ca12643a68097012637743418633012a02446d78a75082a258c35a86bb0d16077c53c87190459258e29887339a8a257224ccddd1071016e20a873880b3357c53a8733150a016c5348bb31036267c4af849900b22a246ee86890b56258a6a8c2ff0156350a4b1ca65129721943a688388807100c233473b8b56119a24cc733150a29b440d899d19661264078805b14d214c42c4863300b22a246ee809701261a0a24cc733150a01645448ddd01260244190831f063629545308a5914fa048c1c186a70d4a035487b405b8e662a1402c8a891bba200c03a807300ee12641fe805b0aee29f4353894b01ae037452a83271f011ce640d8bc50d71016e02d8d5f0e761266039807500ee12645388733150a200c02c8a891bba15cc2bd8a7d0d3e29e440d899d19661a9c352894b01ae29542db85a314ca29b422285391a4d1ace3b18838893301645448ddd100615ec53e86a70d4a252c05685f90e7220e202ccd5f0e662a1402c8dcb1aa2258c53485fd0a6229e453a805b199645cc40d899f186e20b435984989aa31b5c34b805692c7258c02c4d3f82a60d4202ccd5f00b229f239dc5b722d112663998a85103626945e0899f12be1a2404b80950122317c69b8be915021d3424c405994ea1ccc542869f14f2206c4d28bc1133e305c4af86a50d4e252c40288030d12025c04a809100b21cec17f81df18be34dc35c8a810e9a10242bd8a6917d21266532872d093234fc3f6473b8e76200c03a807300ee02f405680dd0bea29a48568a7080b31a7c353805920ad1cee6f48733150a35445468d5f14ea18cc04b809514f221f440d8a81133e26744af8c37181e211c4258c950f1a29f43f78399100a1a245088087139e1d3439d882d105e1ad435b835502ca097c266834b1e0a29726f5c20f0445359640d8a849aa32ecc6b288291bd629e46a88a650e662a143a6881b133e30dc416915f0b6e29a26f5c05900b61a7c34b87889aa318cc3998a8500ea01cc03b864b1fce29c429c8d51103535966f591791aca2a043198733150a025c04a807500e601dc3288a6d10362674659864b14e21fbc29c87a71a3e29e26f5d1791aca2a048bb872d14c935963998a85100637ac2b98a691aca457e03a807300ee18043258a709bd718cc3998a8500ea01cc03b915f14ca1944536881b133a32cc3258a710a72347c6f54d659b4e29f434c8d64a2bf459c3998a8500ea01cc03b874f1036267c61b882d0c9616dc8af8a70a2db1d3c8b6517987fa016c6af8a75086645e4540872d22ed)))) (q (q (ReplayFast.packedGroup 6 0x15e02b9150973b015c5ce513380ae44ca89cc0572271450e02b9142a297015c8a5512780ae449a894c0572251451e02b91469fb3015c7ec400980ae0022825c0572095413602b904c9887015c6214fe180ae3f827adc0571eb53abe02b8eae8c5b015c3164bff80ae2ffa682c0571a092e9602b8ba49993015c6644c4f80ae313a1e4c05707913cc602b8f309c17015c7054cf380ae33ca77ac0571de93b8e02b8ee29dab015c76a4ee180ae3b82769c0571da5004602b8010801f015c007401380ae004a717c0571c5d1e0e02b87829c5b015c7164c9980ae3262714c0571c51367e02b8d9e9a2b015c68a4d0380ae340a637c05718dd30ee02b8c3a99ef015c67b4d0980ae342260fc057183d33e602b8cf89747015c5d1451780ae145a5eec05717b9011e02b804697a3015c5e8406580ae01925cfc057173d2e3602b8b8c9743015c5d0525384c60daa87cc3510696065487c5251966642f45af524f80ae3ac40078013002200fc380524d8ec61d1a925c0570c3a18640325249900e151c2a4924785fe07ac01d524581c605c40b99055100e15da921c27303f5490602b904d107648fe13a83009eef015c0098f769c27015c32f86611c2548f627184e50af5451602b81f7228948ee5ac83a315d548e6340868509ba14b28a4c057229148de0bc8392a46b09dc13a8302a467015c5c687448213165c2d085b3021148c625685f2a45f015c1be837b067601945d184b10bed48b6283922b8a9617ec47f85f3245305b48d94eb7833a3ada7cfcf9f0b15489e2bb857b0b6e10ca912c0570c46189c0324d6b9ad6299253ec78f14fa320a911c6190bf148863a487430536091a90fc0570022003c0098958a4331d0c90c8746a43b1ff44298742a437015c3d08ed30e8e216c90cc6a7242f0a64123521580ae187c310904d1d5d484e02b91271071341e02b8d06a42340449088ab89edb015c2168f6d0d9a1b4450c84e504ea0192908c0571b7e2b0c8708abd104e1c9455b887d15823f6455d520f8a060ffc25d520d803212d4124413180ae12c40328617028a17d2062c80d0e321bfa054cb9910ce031409880a897ef1c6c5fb520b85be0b744c852098f7a2182903c6810d0616ac29651b3832646ca902cab5096e2aea901c68b10c948060b781b4a3ff1c2437f51fd882a11ca8fdc1670d0547e60a58350a3ef08f43a251f588ae165a8f9c2bf1c9947c60c18336a3df06cc34250918bb617540c19090a3db1cb43f951eb877e0ef47c051e98a620b3482e51e7820e01e28f2c9b5125e35028f1c199017547863a685110fd1477e1d682cd062947760808078a3b706ac7c05131832602cc89851d98a5a19f28ebc82d198232ea8eac87d157919ce02b8673036238a43f751d39b6a330479d51d1841208a28e7c5ad0b2d47361d691cb928226fc42851c98132218a8e3c641109606142c751c580ae12e4258814b02a601945ce807aa3873cec4bfccc11f3513ce60789011096211c2ea828d09e625fa8e0c415195f111465751bf8a6234628dec2cd155546ee26b84bca373418c41651b78bf617cc0b68154a36b2b543a78acea36702cc0aa519780ae21748cb8858a3632af45588ab91bc62aba810c057001e40828d7c68b0d6946b608180ed025946ae29a81e1172946a633191a78f6e21628d2c7b910b5468e15087c2a343170c3978494a33f015c0088013001e266a236c46d233b126c24e84db086d466e1de9192a3330a4c115519783322f428cac045045945be022822a9e4b0a7c758c0571e49129e35284a68f831ff4758470580ae05a403247018e0a1c023dfc7bf01061f0288ac7f722294556345916e93c7008c4f1504f806e413a253c4a722a9021e1fe80869e2f27e478b4da58eea369275cc50d1d713ac64018eb09903204c6405025811e409276cc6a31db14536353914ca2c7202c6c850f58f6243d27d6c2571f593d3e14b8f4e8933140c24c46c38d86458a881c1cd220540ae059902aa0531a7c814519380ae0044007801312f9464602b8011001e004c4d14ceb99d6463e02b800f002600444e94c7b80ae31ea792c0111e4946361b9883ca317077c20486d4a31300540f88d42a30f0b7440451859026460e2a18808a303305c6a0517f998a17ca8bec01501cd45ee38e8820a2bf2e64812506d90162022824c0e305fd3f9e1ad882e9e8707dc17d4ef38e1620344124e4390163bf26e5c5311bf1368e0ea820e9b2731e424b4d898b7e15da6b2c5651ab702f41814d4f848a1d126a5c355005923fe2a588fe94db305c4af8a6c9a5300540764d218b7e038c7624d1d802a072c6a14ccf86c620ba5d9c68f03721ada144c79b10920a245324b9184be2e6a546c3551513369c4184a8592be1ad2540cef3135d29f66b5884e94db390c2ae4a699afa2122532c68b0dc129861aa8a1183be0bea505c7531109273e116822b039607ea24cc3ff08cd025e16b8808812b0a2c5bc40938a7218dc68f40918c0e18145cc4087884e282a039c7c70e89016600a815480af015c5348bb30b72368c542405780ae2ecc2e38a851036267c60b80730bfa016203ac84b030a162202cc09114c2015c5d985c7150a171402c8a8d1036267460785af0aaa025c04a80931dae18cc425839907c501ce02c8a8d00ae2ecc2e38a850b5e29b40488a6109322a2403a863f0c82) (q (ReplayFast.packedGroup 6 0x4cee12593250906123400c8409086e0e4497f806120be0054008815505421d0c2fc87ff1db2208c70681df26754d5e1668d82a64b006421a84310d3a1b2403084d520bf417c97fc19d032a17da82fc015002231ec0aa82990bf2201c0ee4bcf82d20552125c08125fe020c1e693250a8a4bfc0418081002a197c5c585f320be12a4283812f02aa017c0b4816b02ce092c41f8bcf26ab12342bb5353858e328a5e7c01908661a743648bcf07324d4c16182d926372d4498d899f11e62aec6518ad2a6a7077410b83e507894c9600c9325095213ec282930fa61e10c29a8c0bd269f2c3c66d8b4ea69b04a4095816f01d94d2e588853116414d262a58dbca64b4bfc0418081264a0f329a3cb0f0ac24d162988b1ea687307c41f5341959614c45645325a6824bfc0408019002a4cfc0aa806126494d0697f80830102006400a8437072201840aa83cd267f197c2fb53078c664c7a97fd2ff0e424bfc3959306a64f077c5a99327266f38346f8933ea64f27044255307a5fe0e6498393270c6614148a6931ea64f4cdc2a28019264e17ca99fc6b916714cf6706933b96721ce45a753078032197c983932789524c9a99bd2ff0e424cda99cc81b168d4cde00c92ff26331cb421a531590362cf2983c65f0f5a4c1a97fd3190e4a0b7498c93150a8a4cc482f833b107e4bfc20493370c6614148a6932d96a238345148b4d16a64cb47f75337a6324c542a280190be612a43978432a6631a8c5e95315a6324cc4391864926294cd62228afca6672d142228afea6634c6497f8019086e0e4421a84db09061c5c32493289c1b383459c532d93824c266f89308a6334bfc16e808126321a74364932d20be10bc1a3833b0296077403292f1265f0ae413c532d8c924c649889314a657122c33e5329a29a1efc2875315a6521b2434e92ff05ba0064218931509aa45342fb87bf068e1bc40ee53298032152c2f984a9264b1c9c218531980324c6482f9325095217bc993c4fb261e10ca992d3190a8a4bfc8a693210be54c8e6078fef16a54c863198399263f2d4c425931d938221d498dc81b169d4c663248019086a10dc24684db0cf94c4e32485f2a5ff4c4c392865f2626202c97f85450be6141c42c52ff8032197c21b8391086a136c983848d25fd4c5e2fb833b107d4c4e16e93130d3a1b2498b905f085e0d1c19d814b03ba019410b8278a62f4c4c32f872707760b7400c843109aa45342fb833b16c62d3a98ac6c90d3a0b7400c843109aa136c2fb850f068e11a437a81dca627197c63f87312623122c987c48d0cf94c364cf881b26170c6455253098d6a2ce263fc81118fd4c1e2f98545086e10d426d84830a1d4c165a7930395764c061928ae8a5ff4a9433e52fd8912136c21850f3a1e61e3c814897ca5f701ec03c807d1eee210c3e587c508de1e342a286111036267460788470c6617cc25891d8a5f320542ce52f78fa21f3c417882d0a2a059412d8f78a5eb13247bc50cda19a256a979c06509623b4a8fcd14923f14bc614e83caa5df064c059810ea5db2d243008b2a88e711142988473180222f2975c06100c60e526d7c5511b5d4ba61d483ab16f13fd60fb83029a133fd468452e78b3a166c2848402a5cb194c32792a780224a9a971c4db09c21a1a970c2bf0e2a08aa8d5cbe9175615948d5855ca5bf0e243bd883aa5bb151482f8cc50bf14b6e18d8b5ca5b31c843f452d79a8215742998b18a5ab019493e8e72a5a707ac8e852d189c249f2677c52b19dd4b3e3909144a59b201417f52cb8d2e1c3c37e52c98d3e1ec463e52c783da2f6a962c1f306054b0e93492c18b52455a7bfc0e31efd4afe34b870f0dfd3bfe0998efea57b0d6c7f392bba00a0cc295cc7af10b547d62d291f4a56f011c11152b58566088a959c4b90e854ac6230803ea55f004c4ca52a9a54a4aa2956c52d0d0d4aae14987eea553067428682a1254f003c0098996a54b14340ce82a100214a8e3da87b320414a864618888a53f12e4910529d8026003c00889ac8dd7493c8c786eb1006168294dcc4b06624a662fe8f48a52f1394032529582ee03a2949c22b045209b4160529180ca10bc2b9528f80c205bc296867ea51b1a8c350803aa51716ec9128576a51307e48a186d28263193409852878f4a4a1615a87eca5070b6c16c8996a50314c46ac4fdd87ba0f7c15c817300c9076e3a3874303b6091a02ec05d1fb94236298908d103539ce06f82fc8b3f39cc2cf527f8c02176a93ec38106fe019293cd2790be949ee2a28d1724f317cc0a584b100c949de401874b13663d3a93ac5510aa625f2939c321063e2a4a938caa106522ba20c8c687032219f25c9c33706660b4c16a835f06ba2e4a937c38310020bec41d8c9704ea13943c2526d83da1b42935c6271c5140260f582fa8ef320f441c877920993c2e37f8f0b0e0502464cf899d186e303c7f2809120121e5431d8846a0130ec47e090091c1244ea048c99d181e3f944cf8c371f82212c631863d1c122de4048913aa4d3150c2a48547135a201c18d832115662a640718b6894830efc520526784820042932c31b1565498e38386ff0e1a1192930c7bd10b5497e1b8836f00c949761be837b00c9496e4018bd70e8a2e8413b84d90f15376631b8dd8a4b311146ac525784720d2a92ac7a30f4a003a8a8c8030ffa2e026c4c0d71b11) (ReplayFast.packedGroup 6 0x154c2fa4fb9a62e4cbc21849fb9f72092c17989fb26e64cec1e6537ba20e3dda99dc24b05e627ec9b9864b243315142f985f51f764e149aa4fb984960bcc4fd93730a8a102415093591dce2dcc7dc86890d3e12c403d848d0922122c6c48577270a345c31992190e5e15142bb933b26860f1a99dc0dd05260a7415083990fde088c0ef933b267b2cf45ae8b5b26f62d1a99dd33b1382212c9cd533b9be21ae4986c3211539486606e85451b120a4c14c83bd10724e3c0ef872f24e62cf455f86b912be4c324fdc39125fe3b9c4fd938b0be63ae4286917300c648624fdc39113f6004c2fc843710064cbe03192209dcf0a8477392189e73265c31993ae85e70bcc392824b05e61b2479c938d267a0e6499d93ab276218cc9d48bdf2766154421285f9068e0cec0a5932f00c94ece4cc9107132d4ec65dd939127594ebe4258cd513314eb65dd8bdf0be54eae99d933d07954e36041829905264dfc66291710bf201ec19d814b084a4e329d4c00f0a0a45c29d3c99522e3154c8b8533b8c960f0499e8bbb17be4cea79cc8391e714e969cd8b5ca7472d0c3c78b4c9e730bcc3928f38a61f0b1c95e45b58b42165c2da902a9e734c3c99e83cd01063314125937f05e61b2479c88010bf24e1417f936f95764c6e18d8b4e9e73092c179930f26424cf41e6937f0d7e3ce298bc4d507f210c2987d317267a0bcc364824b07324c3c2a2842f25ba04bc9c2936f1002202c9d0931b273f0b1455d536f85e61afc125864b1e714c3e1de86bf26de4e7c42a85f3198a13541fc84fb261d4e8693e8300a73f4cf479c865f270d4c5e98b83c6a72b2b5c55f82c706614e3e06e80db071e4e3613c8064a62f192c98b536f8aa2154c4ca533d8102331497f5327858e0d5c198531784964c5c2a8855326fe01e41e253178bea17cc0ca8cc51ebf020c1e24f39901217d42f980b717bd0bce1258f390a8a4dcc17992dd02a62f7c2f98f5f076e4c5a7afcf390a8a0bcc12592dd02a62f7c2f986330676052c1a393730732102499e83cb21464bc4149807b07ee108c1fe806504f24dbc7af9326a6df07cc982533d87824cee9c692aea62f1924957517f8b4e381a5efccc507f201f2179c8391e724dcc2a2824b07324c5c9ca938f079a0a74149917f267a18cc20482f3091a107c03d8bdf26de2d4a179c4090c662d445a9936f273e15bc2dd86712676011c1f282f304454dbe5a8884b137e30dc4e08df126de4df41758abaa73f455c2bb804701ba0394111807b03e6108c03253938a8a4e4c2fb539da63a21229c7d3171e724dcc1e682a105264e3c8bf539b86362b0a9cad317078d4cf62dc933ca7274e142bb533da67a15da9c7d36325ba4e1444d53638cde1fba99ed38525b945fe79c8545010645fa99dc2fd05fe0d540ef8a2926fa26d46f888750d764c5298fc3f708c94c5e3258f3925ba06549c285450be613541fc933a9e734cf41c88f39263e092c98b92ff0c924e1a79cd31f267a0e4497f824b07324e3c9c993951e724d8c9ccc64900254d8e319840926c610d29cbc00f00353ce61c88bbb0be6154421a899b132e3ce44ad539584964cf498f872b27274e3c1c88399260e2eec2f993918aa226529c7c39125fe4e349c3531fa67a0e44125839905420a741db83c126fe17e42f9815306760d1403d883f263d4dd65b09337862e2bb298fc3fd1f321024319931f1ebe2d4c9ba884b05f627040ef9336a7130c7c56f533d84964cf41c892ff079a0e449c689fb27114e3632f85f3271715442a9807ca7134cfc9c349fb8026003c4fd8436a70f004c9c0c00f13294cf641c933ca6f305ac8d9533d80fe0e44125937f0bf24de42f98633073210249c0864b267a4d8e38b9362a67b01fc9bc849105260a742049387267a077c111538780fe1c6c9bc5385815a2f3a9c1cca311f21fea9c0c29305424db43f7537f8aa2154c03d537d945220ba5bacb751e754dee43e8b54a6f310d421c801713f54db624584db08714dae26d87eea0bf018403183929f33120c1fb84348497092c7cc93730022417c9bc936d26d54de634e86c926d14dae82f824b1f324dcc00883c125ba0cec41f8545198a17cc31982dd076e0e64204936b266240249bace0d0e562d445148b53109627044df8df1186e1ad4417937195ca0d8455b536ba0be3e642a2824b198a17cc9b9801107824c8282fc24b1f324dcc008829905424dac34e86c90e8a4dc466292dd20be04bc0b5883f0b724dd29bbc31915454dd663d801105321a740ee82a105b20b0c3a293748b231644232537587324c6a9b9c19d032a345a9b8c545002a15dc5e792dca6df28a435d882f159e0d6c55b536ba6d64db63539358a6d701fc7cc85450032005496e8155179e018499dd35508653e6612580191f324cec34e86c926be4da40088151033a17dc66284b1048a10c43a2870d0e3e1f1a9b4c2dd053a4d9e11f81dca6bf0f041e18010a6773e64125801908120e4421a848326761cbc9af53658c664d8e7068b531672212c4e08df10d6a4d865148b50a6bf067400883c1229a4c8299dd14d05ba4c5c2fb85f302a20d1c40187ff002231ec15083c103ba3b640ef933d0e522d4c59c8b5116864c9643e8b4c9f33006400a932510061afc21b839100c23e642f9532584964c94393933aa6bb2b5c9adc32715214d6615082990e89))) (q (q (ReplayFast.packedGroup 6 0x4edc9b285fd22563eaaa01c6490a1d4d961cc8ba300ca052c9b285faa76f1544a02880b28054e662708611086d4c8600889948e7f1c74394843286734ef439f86c90e3e15444e5938f07fa0fe412584e10c2e019499093b70e1e205c4048345067217ec9cc93fd85320a4c13c53b78c8e17ec1a3833b04f20a4c15c83caa64315441dd94050bf60cec1a282fb26091cfe38f93bd1396092c308873e93970ff41fc85510e924d645b983470bf606744e5473f8496185439f4965961e2c7c53c8b4e8e7f1c7c9de8551271e092c2708439091a4db49fe83fd07ee0fe42fe839908124d84990861700ca4edc4b2873f06862d245ab8b5f137e31b24b2d3b70aa217ec1a2833b068e50244b283b70026143c376880892cb0f2c149827903be4d8459c89650d75502640a8596a76f15442fd83450782004c9db850ea80f1ad44af89850fa22d32990d321280b0f0432f8012a7fb4ff4308824aa80717ec1a28808a8030c6c55b53ff847a1d229fec24b09c21cb421c53bd849618449de4d9596822d646ca8b5ea7f71c843968432a71f06749c753f9902a202416f82dd1c0d4fde815859ea7eb196c9a48bd11b654fce5608319154d3b3632f87b71d992a164cf8a8516714fc63d08744a693196c9a44d8985ae36229dec24b277a331a9f7c23913294fb69ac823d0e8a1d249f5c4b70f8d4fa60cc9020a7932aec68d8ae8a76b29e44d5471f84961c7c35f93b526b24f2400c8fdf1d72067400953e78bc21d0c28687c6a13b15ac84e53e58c224ef29f1cad71b162afa9f0cc4b15bd4f7e17d830305b603a27efc5511fbd4f6e4048a3d05b601e27efc01709723f7a9dac71f0e4a4ed49ed9320a7bb185c03253db8c964ed29eccb150a622c929ebc80105b20b6c70353b584964f2400b855127694f5693e82faa7a74f4c4188b5b15820c9c55353d3936a26bc43a8c0f103621245ae53d182ee05e418053c9849618449e4537381024dca9e7cabb1b162b4a9e6cacb01f22a429e5d27d1fe94f2638f824b277b1c9c67e52a995924d0466549b183ba01ea38fc24b0e3e4aa40ce85e11dce26c45b989cb8a1a004a4d8c71f04964aa42f08ee7033a4f2492589b109c21024219848b27960f3430d819d0bfa215c32f89cb001e467c34493bd12b54f2e0ce83cd033a215c80a83c4a7931384663917300323ae400952a984961844954537b967a2d1c345937a936308ec00886a713614f1e802832ea78b0d6c1ac8aaca7872b3c6258ae48e3f092c308871ea78349f417e52ab85424aaa9dfc73f16a14ef68b6801aa777004c9c0c01127014ed61fc8fde99af4dec66b8343a6c20d0a9c7c081032a33142fd537b967a2d6c8b68b548e3f092c30a871ea6e7020c1e6533b961629e459e496592ca2edc43c89a510362c4c6a08b228e3f092c2708439198e0e442fe839908121c7c99d9373260d3df67be8b52a6e71ca438b8faaa677092c954ccc70aa20e4400b8fdf85e617ea7d5cb5126c21cfe706873e93f72c545928a7916b51cfe416930913691c7e00b82f30aa2192c2fd4343986e20b45a842f382da06540aa424b8732092c17989fb0e7e1afc36493590e3e109c2a29373085a10bc6b08fab275201f49d5871d0e1614b43e38745047a0d0c0328cab103a3f7c2bb4fab9ac215149ac8bbb24f6345c03e823d06760d143a2827919561f8437687c69ac315146b0885710aa1d141a188089ac3151493d8d17047a0d143a2885319551c7e179873f0d7e4d644fd824b07323eac38f819d2752358439184211e71358638f819d13f60bcc39f86bf26b23eac1258399262e4ebc28680131ac24eaa38fcfab05e61cfc35f93590d9227ec12583991b5e2eec99d932f00fa265c25893171f4e1c3438f8f772326006c8bfc78f19a13eae39f86bf13f60bcc7d5885710aa4ebc3a285eb068632aa7d5c9fb07860eec179873f0d7e4d64364824b1b5e2eec99d807d134612c47d3831f1eed36268a483008e7f27ec9da85450e7e20fc1bd837d06763eac032473fa71e4ed49b989fb0e7e36249d482f304960e648bf841f12b601f44cb899b25521ca438b801b10fa464a954c99700fa18cc9bd517fa6e64ea4319854507323eec9d785f90f1a1434954834700261d244c993ab0d121ff434f919310a227046b48cad22fe4a729c7c64b0e7d36269da854513f60bcc12582a1076e0a649ac938f275e20140a984b11f760d446c491490e5e49cc9dcd337157d1cfe9da93730a8a27ec179824b1b5e2eec93d8d170be601ec4ad807d047a0cec7dd883f233e1cfc4cb93b90e8a1a7c8c9887d224a006a9dcc99700f601f41cc878d276233447bb473f85e627ec68b834524f608f42a285f327721ff439f8858a77315143a293b790a620229dac9fb05e6092c1cc839125fe45c499d938f275e215c28680130c6610d403e93b327631ca438b87c6a75f1d0c3a38803068e17e29c7c2a116e601ea99dc5f30bee200c1a3874893f727ec99d937305e61afc9ac938f07994eae0078f38a71f4cec9b982f313f61afc125842d085e192c2a293591a2e2dbc0aa805f02ce485c3a2938f0799358638e8d60a71f17cc25b87a1271b14b4341533b85e627ec35f935904964cec0ce8eb900263ee4391819d001e004c31983990c964eca99dc2f313f61afc1258daf26223ee25b7c55316de003a997c19500f2) (ReplayFast.packedGroup 6 0x3ce4170942900220a54a3e8ea900c93ce651e8f39250502de2a290b9270a44749e58577102e16ec4048047016e0b840ea942900220a541115379a8fe1514989852d26f2191c40b880928da5194a3ac0af001e15dc3389474a8cb1514170946503b20754a14829504f24adc032948181c24a2a9bcd3790b7619f2a3fc545277d42e625b90b8a8fb08dca3dc2b104f13ce64ac83ad1e7151e693389b0a8ef499c0ee50b7896e42da79ecf3d15d551d6a2c85ef02f6019411b82af04f151c68c8921f1f364a9a9bccd170d06059ca1c49d18e3e1c3c4e852f784de0e527dcc1ab0d0527464e890890e3e1afc125947314a210bc93e854526264efc2338fb9102e2024a388d1725ee02bc0078577056651d297bd4711a2e18cc2a293130aaa0d542e682e128521e349bc8a0515062b5c5808b5b16ba2d5442383ad1a2226fc4e18c3711e637047e092f7272a134480753798c664de2a3ac67107c54de640d899d181e211c9cd4fb98c8e168c9bc4a51a62e10c47dc87430e925164030801514a202043e354738e4e1c7aa38c16b1bc95176323937893a31c7c36486bf20be0e3c4e8870d1c8210c42a2945d28db200416c82db27b651b2a2ec54510121bb43a2826900ca039417f49d1a0be422438f86c90d7e2744a2e8430a8df0c7c578545d8a8a0e3c82f9313277e517416c82db28db01eca32545d8a8a2024a2e881701ba44729bcc54b0bea4de42cf49d18e3e122c246838f21121afc98886870c8e05c440b839304d21d242f58809147a0b6c4e853bfa62619349df85f4a62712dc989545d9362499c134945c93631d1479289b10f8d51a619781810279517e58e8d49153d47ee55193331a4d09763ea825d0f9d422612591fb0cc251848444f7b866a3dec1985089a3f6198438f945f010242242fa84d503161c9c9c6545f8cc20204125885d0ffe42242fa84d5198a1e84a1051fb8e3e1afc125945f0a8a10bc216864b1a2e17cca34946d171614b491191fb02a9488e007814924460192a36c64b28ae17caa35c361158951a6325945728cf1e8442f54659eee518e18f9190a8bf092c325945f28c31ffc42e545f8c9617cc98893169db7201c76d937ea1fb05d487e545d80f6091aa2dc0cb19b5515e66294350cbe217a9aed35d1555514e95081e4a83f336c0b18ccaa0bb417440d510ba31e3b644e950cd81f6413a81ccb27162e35345544f7da216268a4e5c0ab00751c7e38f8f7d10711c7e4e5871f100615142a98cc7086e10d49b6839100c2018c24687430e924884528864d283d29460aa92670a1a17da38fd3990e3e19349de85f5091a122c81c471f8e3e514ca2b8a51267a18cc20490cca8b31d0c14d874894a329444e55457a73217cc90c8390a8ab2e1c5675453a732192c9de85f30bea123424583910cfe062c90c50cd9036267c4ce90cd12be303c6ca9451a89e1e3c5228ad4a89f291456850cd933e26744af8c0f108e36527d7c00f219936565a08faf1b2943368cf919300224334953544d846e512403d544b99c624c2a24c20703b9511e18d8abc9263003c4985445a85201ea498d19f232600444ad89310035510e0f481dca8832b645c38b5ea77f01fc3e39420a62b01fc3e352238f7208dc3a24e818e9e3f9a6aec31f15c9294638d8e410d3e29447dd8433277a1d0c91180610f6a065c7d54cd790223a02528c69f1c82331c21b839100c61d247c692672441272e38f840926c2272c2a28553198e10dc21a936d07220184246871b1c1a507c319864b2629272e38f93610812272c2fe84e108661c6c9df49cb99ae357452889caa87f5044424543d83e60beaa1dc6471b7150e6341818b036950de43e8aea9abb335c21b84350722018438d85f30bf229346ae8647102d4c565a993a3108e27046f888750d6a4c52a17c5311b05335e204942f0bfa1384219871b1c1a335aa17d42f0c96272aa1ac507198950ce3248010a8633354522542f998e0e4419c542587462b1238fc71f284a200c2a28cc7086e10d41c880630e861d2491087a324ce1934988542d8356410aa15c35b066950a635392670e8950969cc9424a84f1a9c11d8748a84b1c7c9fd872d00c2018c26a8435277a17e4a118f8d149a005492a8747048e15dc15a9362a84305140a7942100c9508e2f9941d0bf1508679b807893a327444d1540fa70a0c028dec2c523791c7e38f940f0a8a154c6638437086a4db41c8848d00c22944a0fc5f720720552a0ec197270935be6078d6ea81f503c38f8a518c6629445a9541b969e4d1466d5419969e505e40d899d181e50569b2884a94a32d3c40d899d181e2942a09c3ad15b150461d68ad2a81f4e642f989cb072150362fb867f03164e4aa05c5a318e9501656783a115c94ef67dd843309c217ca9dbcad907422bba9b2cad307422ba238fc24b0e3e1ffc6b94f7d8c36331a38fc71f091a122c7be512b856e1fba7d5c00f02a93df632593990cf9272e2f992190102331238fcfbb0866138419cc64b0be5092e1cc824b09c21c7c19c93bd0aa20fe41fb83fd13964e3c7d586c90e3a1c2c9db87bf27ba3df400983cb06de19242fd850f068e144413c82a516a64e8c42489c31b821f545a64f7d8bfa0e649fe835506760dec2fd863316a23df44184fab8496184438f93bd139615449c783fd07f20ce412584e1081210e439487170aa2)) (q (ReplayFast.packedGroup 6 0x1afc3648963069609e416e82b916c226624b1c5f3096e17d40a89279047a1d147928bbb17920dbca2694431346258c7bb54c5840e0a8aa61c43d178553063f7878d1aed52f61b99304a8670d2c11f9432a9732d4ca58d3a3108d44ae3d7912aa95f523c40b54a58be617d426a814b00c9506e6078b53274f4e8ca5f8848a69f3c9c9d34e41816e092c98c8e4121b64d3c16e8245002205441a95419892202dc93c837b107d4d3e38780b703221c6c7dd934da2e23a0a995c31723214c660c8936e9b931a8ca5744918a8a1244a528725092320e4248498f84260a8a248c491131e151498c498f9b9215142488435091a3e641c8936d0aa6200c05b824b283652aca4687bf28e6500c7d7898f047e081c10e82a29b931514a5c84918e1e154c0c88e83016e1b24248848d0a8a4bf498b94730e423722994c3a315cd37262a29317016e152c23487ff0496263c324885d265112463648553032212446e48e83a0ee26626e4c545262e02dca39843109b650644c74bcd932a263e4038803269d12462a284910aa614bc0c88409179a26644d589910076336c065934d131d2f3640380b704964cac324864d0bda2f3400842c1848a0d4a0c8c0b704960b5c160819109c215c492591491d0636220c8c0b7058215146e482d70b72226c06e819120522f4a0c8c2c11b9216e444d80dd01ca092c6b98545211202dca588c9b297a3eec21993bd1f1a136c32481910e5652aa0c8c2d7002208fc1a5836d032152f616b84290e5245240329257295552c6364842f229537ce16b836d20a9372616085451be6123405b856f29824ef43198fbb1f1a45c432494b10c9652f44cc89971036392c4ca90291b9152c61608545016e37cc246856f29820b5c2d190891f7645c49de8b690c6652c2a60c6c9085e3622a5fc3a315d14c1e4ce8c0f25f732ec5744df3858202dc64d824b27de1c5412580b70582326c9f785450aee4c1c06e8df31f764ef47c6864b0c9252f44c9801b132e4bec4ca90290e8552f616b86a303d652be1049366a7df15142bb930701ba455c9f78df31f76011c9de8f8d291e18cc32494af296326644c9898f12fa26b407c8e38a95f07ac0088207056a088a6f9c5450aee037407282d7085237ca9f7d30701ba03942a282d70e6210a48a48065069608f411c94ab0c964eb2983c0dd01ca0b5c2178df3a29201949f7834a858302dc12582c109c2331c67e914918c2054ca5842c19be6123421a870f1be6123421a86c9016e092ca57917105ae0b042e38d428583092c05b94af1be6123421a84310d92018c35f92fd08121c84a4785cb08d245c465382d705fe02f409082c1132a51cc98387bf28064d3e008820726cd4c1e32585f30a5e4d3a160d14d28b200f416082229be737cc21a872f260d52ee9be8b50a60f37cc21a871b260d52e638d8434a897266403d807d00f2512a983cdf326324c1aa5bc28917354c1e05b824b295e51cc6f98c9b1f324db48b882d7283652ac8a681eb26c21efca018faf296a08fc103880306960a8c65385f306aa0a945a9930727462d44724923aa8e70544a3954b5a6ce081c7d75351817a336a6f9c0b7049652bc16b86bf0d924d4438e870b0e463e9c03184db05f6329c8b882d71ae6523ca468df3296a17e26f9d48f08d235cc3df9403194e0b5ca5b864d0bda0d4c6f981fd26ce4dfc12454b7994e35cca47917105ae17dca5ac3411be607f40ee89949be72d4c9d18ae915fa2d0c58f84451be54d463879350a6cf4d9c00853518e424d42a0dc64b0cf94bce3d092f2a6a302dc36486bf049652bc8b882d7081252c42188e6d00c2136c9a8941aa91b453403e94b2a837523433e864905fe02f4a0d94b38e8651643e35351816e092ca5786c905ae0bec35f84090c9617cc2fb852f06821d249a882fea9631b2416b842b229236241a58c610e0a4fbe11e93eea95f0b5c26a839122921b241a58c611b12054c382823d04722f7aa56c545284615daa55c07b00fa01e47d754999002526413982fca94f21f456740b7816e529c2dc889b29464e642a294ab1f76508aa55c72f016d52a62458190a6472d445a6937d264626baa53c0b72946529639784349be70e8c6f953938a5a020427f93929b03516485c8d80a9471c9405b54a1900e17e47c68de49ae7202c6b9497f92fe312aa4fc80727ad52766258cc11b69526e3c78db4a8831e34a20549990020bfaa4bcadf14f22b82a35c831278a51ac55553e585b21c7e16d8998816f02dc9f2871ea3cb4794625549590020bea05bc839016d524e7cd8f3d108d52466da8aac816f1c7c39080b6a833192433e50898b76455a05bc0b72112506438f548f8a96191c2f9548d8c8e17dc33e85af2871522e18d8abaa91302f418054198e1e5062a43c54b0916120c24686470cfe167c0d891b30be9506ea0d8b0ea9074e8ca418b4ea90b0c9c550548390362674607947fa6ca2122a3ac0b300752636600898ca8e719342fb546d8ffe3e32a32cad107422b9aa0ccb53169e4de69d1881b133a303ca1f4f4d83363d3288ed41916a53d360c985f69e733d3458b40b78e3e1c8405b4ea98c9a345ca10818b14a31f7c34140b78e3e1c3c05b49d18c9a17dc0c58682816f42244e8871f0d921afc125947314a210bc2a290b926f251fc05b8d170c8e205c40494750a8a191c40b88092172) (ReplayFast.packedGroup 6 0x52745765085969e2f7e18f94968907092c5ef8d7309053b3640385e72075120e5ef86bf067e06440eb84e1049610249b5848d0906122c210934927923b348a085fd0c2e01949ff85e9210a40ec16f9304a79317f44b253b584ca0f729b5cbdf0d7e0cfc0c881d709c217f41258409262e10c42a885fb02da01949ff8e6f12c92f7e3928bdea13b4e8c5a94f2785ae0bea703cb512792506c4d74bdf867e06440eb84e10bfa092c2048f2700ca052c0bc883722720d3440382dd05be17ec5ef84b9096e090c84e8e07260b01e49824f278e4e3c9a982cf7700224ed494e4f278496075c0c8833f09c24c5c21887210d7e4ffc3df855126d6054479393fb26093c9e1fb805f09c2497c79382b90026143c33c83e0a7f71b248a553b183e60bfa85ccd8905ae099c85c4b738f422dca9ccc03f0076167a9b5c5fb210a40ec16f8bdea69f0af492f82788e2f1c2c38b8438a69b1c743948438a66b09a43a45331a4be0d3a0c8c191049635cc0eb8615266a4cc40c881d70bc218cc27085fd273218441fe93230872516438b8b5329620d0c4df53358e4a0642998c19103ae138438e87290c2210e2905c11d07b537f62fe840912c9064619f819103ae17f4204864712c9177e9b08b511a4a2d3a19fc61103ad06460c883fd03ae1784a2c93228323075c12580b703220cfc27085e32272177c99884371bfa0b7c90553318bc6492c842903b05be2652842c2dd04720d4a19fc1d7049602dc0c894cd210a13842f191390bbe0d4c6fe823d2496331a0ebc1d70aa20fe441c833f0be54c267069308a65b196432e8012a64719243268012a63b14c45a193351bad4c1e16b836d26310cfe0eb83f907fa0cf4125833f1ae64c1c31984090e4a1c64996531986960a3c1ee4f278d92109492f8f2700c94c1e395833ea56f20041a5433f83ae0fe42a8833f0be54986140825b22bd495e884940ea23b2d3c66a94b09c4f2c4c2988b22931f270465b898e867f192c19f4a4d9022498219fc1d707f20cfc1fe833d0496293264dcc371c4e20ba526c01707f215442fc8a4d02ce3e3488486330c92004c88e82b307b50cfe0eb83f9067e326c1fe833d297a495a4c7c98f15f9495e41f833f8c960cfa21ac35504f10cfe0eb83f907fa0cf42a885f91f1a18cc21a833f16a64c7497d50b9a2920d2a19fc64900260ff42a8824b21720cfc1a0880904160acc37682a2a1731924009824b05660f72836c633260e206a793c23528f510d621a81d707f20ff419e86331e4e4cf466989c129713c9e0eb83f907fa0cf421a87bf0aa217e40a58f8d04961094324806500260abc248833f295e37f2720c3a315d926c65708adf1a9a2a4a4c7cb0f16862c7c4b1c5311a3d124611a898f04f110d60eb83f90aa217e47c683fd067a052c21a82d70c66092c3248013056a12441a59149169e2d4c26d94c08a0b13fc28687ee886b075c1fc85511f1a18cc324801303ae0fe41fe833d0aa217e40a5824b056a10d4248834b169e2d4c98294c109b6497a248c23505364dac0324435856a0cfc1ee9304867b15447c690b928b2004a0ebc9630922075c392872f2779075e41c80b70a0a124419e8f270bf20cfc0a58f8d12c606449a789b11016197c0088dfd20da07440eb8e41086a12346df4e8f8e7e2aea720c72f0866018c1cb8e4305664ada6fec6bf101137264058e1e936302dc24889630a0a0cf479385f9067e0d549a793310c6626c439293228e7f0c645504505867a124405b824b0a0a4eb4a5282dd24ad14167938f8d269e0b74a19433d92c6124405b824b1bfa0cf45dd85f30bea49e4a0c8bc902a20d041398ef709aa1cfc25b80b70a0a1a9c6e494788a0b135439f84b700f639043a286bf0a090cf641c824b136237f44b18d73049602dca6684911d1e0cf48b894c90a0b1a7ca55433d9d1e092c05b94cd12c612440c884d50a0a17bc6f783911f76497c24687170aee0cf40ba903d10113a3e12580b7299a258c24881910d7e1c2c39190b929924c5c19e84d50bde0d4c655925f047a207481e8175189d37f64b18491016e092c73a89b1107e37f45dd85f324f201ec03e823d194235cc720c7c727621c2c7dd4dfd8496258c6b989b1049602dc73a89630922390474791710bf252ac406869f1bfa1d22747c5ef1f760d3438b82df29553906392896293631cac4b1d3191c82124405b81910496258c74794cd27f6533c9a684092992135492e94cd298e26c4a2554cf9c823a3c9fd824b016e4c644b194cd0812533c8b888412895533e98c8e411d1e4fec12580b712c6533420485ef107e0d3416f944aa7f7092c05b931912c653340c893faa99b45342f782c0a69b4d346f7c8050bde37ba9fdd3fb09aa4d3273ac2dd1ce93a3e4b193191c8212440c880b704961afc36490b90e423a3ca6484d50c96531ea6485ef058242e419e8353047a090c03281751d06531c9d4433d85be0cf4039c07b00e53a3e747864b299752cc2f7834d210b0b7c8424e8f85ba091474781dca99317e41a0874885830b7416054c7833602ea4d8c66105be054c85093a892c74c647208491016e06441258bbb0be617d493c941909aa12dc11e896327f626c41a5920b85ba4216842920a936308f40a88bbb17920dbc13994c713621a9ca5554c782a245045b08f7692c7064498c80b7092249e411e8bbb0496))))) (q (q (q (ReplayFast.packedGroup 6 0x92a9e4c35b1a212d8e569835b1575283e36086c716c61dac7ad876d2792283a83bc3510e7a41da9e4c14b05ae45249e8835125f61cf43199076941f1b045b18f5b0eda1dac3908a0ea7570c5c5614c2187462bba507c14b0e9a4eac5a38b5516ba2d6c55f878f269a308492f92fb0c6641dc39e84b72662283c1db8f7698432d745768e4118422e0a9d5c14b16c2497c9a692fb0c6641dc39e84b709724cc41a88a0f07320edc16e93aaa0ef45c42fc88070aa20d441a6824520ed4bee93c85f7100e1cf41a84e8582e21a0a5e6c84b108e48ec3c7932896c74dbc39086c10d8e1b1435e8bcd194e2d3c16b874d28f61e1c03084d909ca137c5a88b5320da18cc97d89bf1d0a2d8a836d3c90bed2f369b787210d821b1c36286bd1cda51ec3c384d909ca137c5a78b530f7e41b45e6547b85ae4a260319288a8f34e8c424543986de09ac1a54bcda2e217dc2f981510aa2152c234850f179950ce4df8c3716a22aec5c18ae8a79319f42e294389c8339045ae53b3a496345a9d4d3a917752f1e32f8bc6a23b2c0c2228b249ee31eb43f746c18d82376e30a88389a7f185441f483785be34fa360c0b70e421b0434c911d1bb620dc6fe899705be154c0a993c9216e52cc2588f7126b206749534dfd8aa237f26edcddb216e52cc25885ef0972266416f93b31ee33dc4a07d14906994ece9ac819d1eed447634c82dd229a09144c484b1096e1d140f780650f8e052c9ac82c09bb7376c2a885531331376e6fe93c9133120de36086990e4202dc41b82d70da607e40f88ddb1bfa4d7431990b7296612c42f085ef229244f475b8c61275241de1cc93b29bb715442a99275291a006c40d84b10be21e3c4ce9149181e376c63048378d821a643908837216e52cc25c8f7107324d640ce801127553dc685b94b3097217bc2f585e109620b04a6394ca906f1b0434c8721106e15442a9948d096e17c47b8824505821d149ac87c69ee315442a99076906f02dc39086c11ee21a646fe93c9291a447425884b7048a07bc3a2927900ca1f1c9ac8836a7930b7c0a993fb177617ec9f69359096212dc03293c9001d447605b8dfd00fa01ec3e38745047a4d726fec4b9080e1d0c28594b29313453412281dd096e1d1414f87c68d832d4c3908989281e44743604cc399862122360c6c10d3a200c8a580631bfa4052a07c989016e07dc36953d3a49615ea6fec2d702a637f45dd539d88a6101a4c4c721273a44745a78805274640544c493faa73b1c849d1911d27a60e649ce511d8c6644729e9c0b727a61b4c0fa8807281e506e9a685f4a81f0b7c16e880702960194a078994a8331544a03c5f50be6052c2568064a7a72d3ca0393d303da50641a9834b02a6052c1aa806520ee1544a0d8b50a83309249bf880927f650642fa85fb09ae44e2a0cc24926fe5062a0dc4ad0be617f4544541982960194124807b281f12b49a685f2a80f02dc0fa86d2a7f7054c5dd903b26994f769a68492a7a702dc36944938d06124c34053c983324f227bbc00f1eed4f260bb80baa74314c46d54c1187321e34608536b8f1a3cda83fc7a520fd4d7693c934d8c264f72982c5af23dd4aa624c85a0a1af004c81090d6a45712dc3d18742a3cb18442b9517383f23622842c4b30025405634d869d132937f62fd84d722922f7e6308351053209225b9c86b11a127ee2d78ffe8e2f4054032449196b61236577832515810d0e1398396867f054c5c442af8cee0f920ebc1f9229502de12580b703ae138430887168323154400981510bf502de0c881d709c20abc19f80b7002e15441fc85fb02da05540c5861126da10e42468684867f0cfc15781d709c23fe412581910bfa10241c89173087210dc24685512812185c5b98064855f1c3c125c1d70c2a092a126cb0d14f22c72125c24b055e35cc1a1833f03ae13841268439086e154400b848d26da0e440c885fb0c2e27ea1a1c33f03ae138412682af269a10dc2a8936d22e60e447fc81910bfa092c20485fb0c2e054403293ff0f7e143c00982350f7e4d847068b5306864e8c5a1896b130a1b840fe82a3054a501c3e88b3a855f0cfc12681d709c210dc2a88017087212349b68391032217ec30b89fb0496075c270833f049a0abc737849096e74ffc4b242af83ae138419f824d086e15440c88617072217ec00b8439091a4db415789fb82aa062c3424491a2e60e4430b806527fe37f2157c1d709c20cfc1269173072210dc2a881910c2e01949ff85fb02a210e49b68ff904961cb499e87bf0a1e004c157849106ea497c5b0424d8e4a09323f0c3df04de0f8a364c81d24711afe0b685fa849b075c30a824c89070eb481f424d8906528c1fb83f90aa2005c19f819103ae13842fe824b0bf605b40aa8065010201fc0c5824d24561afc3648b9704d209941f0840913f62f7c5898ad715da479459146c98f86217a35fc48329460fe40c883f7049a48ac2a885fb002e075c0b6815503160cfc2fe824b08122dcc42f87e107c64212126c48329460fe42a881910bf6005c0eb816d02aa01fc04084e100ca0cfc21083f700321b2435f85fd0496102439094b3049a4c145a98b4f13f64e8c954949d292e0ae45468278a60b13840b68155031601948d985fd0b3e16842d78801229e2d4c9d1930505720f849d0835527a60eb49ae5305a9062d4a8a0cb5d15ae) (q (ReplayFast.packedGroup 6 0x13e43cd83370306190aa7ac1f30576093c31985cd1aaa09e411d82372a22154ca7a85fb096e003c9f0c17d29c2546c9f0881aaa372b446258ae6a9c306ac61453e1a9c24f8456454e1aa3626945e0868b29ca26746078289133e257c6018917182e20b43ac84151ede5384a718c62aa372b1c6258adca9eb0b6ca7a5511807200f41114b978c661b043968b970e9a1d9c714927b0296206c4cf895f186e4fec9018b3ea7f71d34416882f0bfa0d5497d520396922c0c9018b149823052c9a68e8525f52e5e3608b970c6602dc40d950f18222ada9a7c4b1229930464ce8c0f133e30dc59f951329ce4d3c9a68065177649e40a58c1112b54d3ea89823d27f64d3c2fe8bbb0bea4c4c4ad81512a354d3e68d883115ca0d549a7883703d2256aa87c6332a1d2e5e3608b970a8a18cca898611184a4c4c5dd927902960544a86951b1322544430885452a1a0aec05b94e706de0f940d980e7244d4fee40388030e8a1d243c685f110920e641a951e385be4fec8f1800eaa2b47e42588748aa271a9425c922b20fe06428fcc2d723f201925cbc0b70c661cb4a73951310362e5c9a680651b5e2eec93c814b12fa30464018c10972f2c3457d881b133a303c5a4841529ce08f415d8b972a2a2eec4be81e91e6e4d3c3c693291091545611e8b971036267c60b85fd0aba1fd4a8a5513816e539c319872d0d16543ca89934d00ca36bc5dd92790296200c297854b1036267c4d2899d12be305c61b8bc1181e300ca728c111322251c4cd89ab135a243c849828918ba535a608c245058230443a255138d16539c11e82bb172e544c5b0551b8d4e41fc0085513a4be544c4435519900617949ff5517803e132c23e5515951a544e13c883703be07a402d8992aa1f02dca73950d22920194a8781b11851539e29494e6aa1f543c10e914aaa1b0dd415d950caa230c944d1550f85ae53bc8a4950d00ca4d340a58daf06a2091414c932f0795543611e81f304f1542e826883ca0ef0b5c8a49076aa130b1445052b39dc2266435292b2aa0f054c16f93fb18920d4c32e8243001d3b8635382dd1dc154168a68e750962497aa81c2df27f554061d290bea4f7492c93d539d8d4a12e49ce5355a49615149e980e526a953fe9e98064a9fb0b5482754fb9a2e36bca638a0728422f3aa7cc4eb0dbd53de64a8f05109553d60568300a9e73c147e1c60b1f8553c693e83dea1072e6484147179c521c5aa77d14905ae53b61a6834b029653a2a75cc37212642fa126cb0d082e18241264ccf8eb6333a4dec6a5137953a611e8064a9cf1d94258861309cd424e61b895f0eb2424c8d754e5806e00d437154e38d16267c4af844b133a303c4d28bc10512300c61b8c17108a062453286df006a13d4a70d4d70c85537e30a86b29d8f1e6c76354dd8b8a47baa6dc4b109cd4cee61b8c17161628dc53989f529ae182499d84cf105929661b48a58a9b3267c4af8c9d23cb15142db91e4993b102464e824aa7df15142db86110ae6107c9f750bf94ba42faa6bc64116f22e642c0c60b005620c2225c4170eb21ad21f7c4f50b020fbc2254cef836633baa68c18b1bfb059c0da4deb8a5616ac33e4a0f8c224492360ca0f19ee37ac5ae8a0f28f62bc4a6886990ed21b043698dfd29ab0c9456154d19bd62d4aa63c0dd140d37f6a6a94d69bd7283ca3d8deb298e534434c87691bfa1b4ca6c8b4716aa2b5c3c7872703da07d4580899924422e8c2a984b11f124d0c0328aed02ea05ac6da8a070bea270458986330c8e32dc4b18b22a9b351ec50794d10ed21a6436994c703ee07b40fa9221174612c49a18b60a9af07e45d18f88a9ab09cc3b4869903e241342589220a923524455554d1a9a22d3aa69cb8715a953466f594c726f1533e1908a8ea99b02043268404a98f283c3608c4306fa18840a58deb0ed22d3c66a9479296218cc1cc89690be937ae50787731bb5283e6f58a0f16ba51eca378b530d324e940fb86d3174a1dac7ad880725064f2c25c8177284552f63058609110916662a586470b56166271dc5fb02da3d6a6f5ce3b168e1c845aa878f141e2b5c5ad8a83140a51ec1d68b87138226fc4e18d69186e23cc6e08e7d0e4e2c04a5e81f7169e1a64369874d1eb638cc3e881590a2a0a947e08f3b105e22341aa88db1fea0aac5d280df04f60b640238deaa97b2b5c5ad8b55150628145a78abf27c63f0434c8fe726a65294268874d02be08bc3a28749111a12dc46987c704f608ca5d2c1f70d322e943694e3b8e4e38eaa41c0df060545fe34886de9c7738ec507872128f617340fb93790d321b4c3a694bd29062d245ab941322fd520e0fb8f2d0d321b4c40d876b0e9a267c4ce8c37181e20b479d85fd2906201c5d25483970e514479e863329064f2aa5eca1f14b62b1c5688ad50f1e206c4d2899d1b822f046078cb30f9e212442391770a260ed46d68642890f1684243859a9c771c84a5e8a0f298e46f434c881b075a267460788491eba38eca65c99f186e21d41ad8fe729931d346f054c7941e530618d8aaa9b5b11146d68eaaa97b283c3909378a9730c6c5575275888a42326ddd2751b7625f29e9c54501ca4f4aa57c1490be9528e43889292945254e43689529bc323d44e0832f109208bc6f054a586b60b1c19754a388f211ec2638518a92f15143089088a9071c142fa547b8d8a) (ReplayFast.packedGroup 6 0x2bf455d8865121e43fa6b2cb0f05c6267c6b2860b133e257c2258633269a2eec4ce8c0f134a2f0461b8c170b9a29ec51f89fd16862bf4144805b10ca098444494e31186318c0f294d7036e2c7c4ca854b280d359661b883115fa0d5402d81df1ac9510e3e5944316a2093c70687cb2a36206c4cf89a5157630dc2b2891721fe3f9c569551b849e17340f9881b172f0b8c706899f172e2c3c4cf895f2a36219457e551b8c16267c4af844b133a303c4d28bc111e620ac53d89fd16862bf456988851112538c1448be9119a230c7ba81e505a60cba5cbcc37182e35545cb544396a2093c70685cd1c2e206c4cf89a512be30dc2b28917157643fc41786b7222e1ad40b282e5099a25042ab8a671ef143fe3ac8a7b13fa2bf458784150c160c9c5cc90b19102249c00f90b08acb257c60b8c3710622bf45878abb17d2105417785649c2f07cc031914a9acb305c5cbcafd161e10546b241c5838a38a43b387e50c661b043968b970a8a492c9d985f302d23eec5034b978c6629b69a6867d0d0606bc0b38e170b9507165cb86330d8229b494f81c521fe1514925951b276543fe5cb86c1038a2b3c59f8a6d016e18cc585881b133e267461b9443156e0b1c6c583270bfa2a74a738065035e1a042d78b1b0a62227c34490fea88707145cb8a6d253e18cc3609442aa3717cc2588065028a0524a20895aa88702dca73934d00ca3c64a57895a9e331cb40f582d9288206940a286810bea152ca2141c594da02dc5cb86330e5a1f2ca6581c51412292c5a48b03162a2b64345805b1036267c4ce895f2406098478c82e3058e07844ba889f1e3a13444b9875e9e33206c4cf895f1e32480a7b3c7f90a6e22fc0dc81bb14ca21143cd8337065e222c0ae8f669e332c545818b490d16016c1308a8714121f2c2e694e72a36019426881591e31532e2a28333a4964ecc2f984b10e0a281a0e2c81b172e29b439681c506651ce6487888486674a7c05b863329ce4d3403294af02b2267460789a51782267c31995210e721a9ca2081450bea152c19982c721ff0eb4a654333986e305c4af8ab9155e2ac452b89d914360ccc55947398c66264439c8f7d13f643faa90c99d181e26945e0899f186e17345648aab13ba287c52d8ad112b2243c849828928822214a71817d18c638220e2ca6d172e0712a20c6a724565104008536ba83e22326adc1df1ab54a7e00c86a5253d071617180b70c661cb4a73934d00ca36bc9b581c5295f154ca5741c58c664d346d780b729ce019439681c50e7254843ef867d0d0606bc2e555218d4e48ac16c81eb0e5a50a40d286812887172c06f82fe8e73267460789a51782267c61b8c1712be26ac4be802f1326251c47e89ad066710543459093051218fc39c91af04c2535a0e2c159269a36bc4ce8c0f133e23cc61b854b291e4c4c2fa8131025e05ac0b38c2928860e8479d8359199e36d43ac833306621e3414381c5046650a4469894711fa2232a21c9a3232251063d29428a6d705644ce8c0f134a2f044cf8c37182e257c31985cd158e2b244ee8a1f14b62b4420a868b21260a2439c91af04c2538c4468c63118a535c0f28acb036e152ca57895894db2e5c31986c114da2cfc5678a7313ea093c3e58ea91616206c4cf899d186e303c9b58ab71b163f9c52c86091f414dae7548acf0576017c0f994411b5e2dbc57295171b6a4dac4ad54418bfa35549e19255985241d4181952301d129b65cb86330d823aa45364fb7a8823cda754c54500c618446128daf1d524e149134a6d972e18cc53692551b4e3eda92ac24f0e5a1f2c5048a4b16922c0c58a8ad90d16016c40d899f133a257c607920324aa25d456084d1058e07843af889f27c33c744b9525595b236bc5b78aef2a2e36d49b5899a9f6f29b45cb881b28860aec02f86330e5a267c4ce895f11e65484a9285530bea17cc989812f2366053c7d5849924aa08dc3a286890ffa16849f091bd113e4d047db947d03be1ae42ab8e5ea7c30e3c13c821327c154963198daf0576017ca9295270d4e3cdc91587df0f4a1a0c0d58010aa4f264403c895912fa0b1c0aa868b113e14bc2fa5525871e54447be55219b5e0aec02f946b10620d54a8895210aa617d42f993132366053c24c800f24aa08dca3e8745237a077c34487fd113e16849a08d8b155e016c558551183d208ec13c54438c662dbca21881a96df07cc15d805f00c649f4a70907528fa0c0c5b780e8a887267460789a5178207cc3198daf0576545ca8886a704760b6479b94430f1a07f44248a6528c9545e0f985530bea4c4c056814f001e495411b92cd0e894f861e382a294db093c5cb872d0f9617f49f089751b4e54924baca0914962d245818b1515821a2c20a805b1036332c0f0899f134a14dc29a886b1e3a305c536891712ea21fc2b2875f0196545aa92c5fd057618cca35883106aa549435284b91fbe48aca2c83e10356004aa92c5fd28d60aeca9281ab0cf2548c3f795210f461e940085525857617f4a35883106aa0f92a91c1ab0cf249543f7552192b2362c4c853e19b4e4f82a8fc6a5097226caa8ed39927ae53d606a82fea7c317343968b97049e0b8ca8d81f305763554a7a82790d4a08dc91593e10025546e5048a4b150e2d245818b1515b21a2c20a805b103629e4665899f134a1fe44798bc1117e06e40dd8a65108a))) (q (q (ReplayFast.packedGroup 6 0xcfe5ad872d16020cfc49b89bf108e212c3c6839929de1d9495989632a0e2c8a19fd0ff0e5a2c043458919082a257c61b8be908961ad4130874d067e270465b89631646191c528433f9506291c502884710961e343cd8399217e4acc19f8aec89df0714360872d0f9622fc277897309ee50c456744f789de1a2c27b8a0914962c0c58a8ce315b22b0402d8261058e206c0f08975133e13444a093e10ebd13de34584f712321e745158a6713d22b245588ca1903625ee163835b133e267461b88e111e6424c6078d8b1f7a212c7c18f05119e058c0af82f103c23dea3cec68b1232105402d881b0046267c4d2899d12be305c61b9093122e2f0460788651ede5394425875b05d253cc55544f793ca289c5318ac715e62abc40d899f133a30dc8498c0f1f7a2964a7b44ef94ee27e457d8b37161a2d2455c881b133e26944ce895f182e30dc48b8c0f121e2964423884b051a25dc442897b0f3a13dc27791fc92ef34bc3fa892c92e71cb44b98af9167e2c2c40d899f133a30dc6078cb3108e212c3c683991dc2258c58d950712b61a9425c89b31da61d0c3a5814b04864cb49fd49738e5a1f2c3458ca11412292c5438b03162a338c560841500b6078c0f0897509a21d7c4b989771e3a4daa650c68b0e5a226440d899f134a267448b8bc1181e0a2464a884710963d14a72878d1942221c558832515bd32861cc895f1806424c61b8c170d16105402d88651ede09843a694eb05d22ab415f925f0fde32841f085230486476a174ca5903c2221478e889f05d215827a2caf3155e298c51389e5186e424c4878a59210522fe0e288bf1e8a206c4ce8c0f10960e647b393b69e8b22fc0e286c123563d1440d899d181e212c1cc8f6728c946ae40d899d181e212c1cc94051ecf22646ef4f459e8a22fc0e2872d113246ac032815919aa1a2c48c884710961e6c1cc8ddf1ece2b247cd8ade9ecf1a2c20a805b1036008c4cf89a512be424c48b8bc110ca3dbca72875b1e0a3d9a8d5ccd5049e1a2c48c884710961e6c1cc8d651ece3e6c56f8a2314be278440d899f186e424ca794f679592277450f8a5b158a206ca75899e9acb0aec6b24f45917e071478cc72d158e226466a8f9b10962b741cc8ddf857e49f41ee4d6586fe0f7245fc1c510362674607884b073253bc44cc765016e539a0e2c1c5169e07145ad86331132151445f8abf1bbe2b5c1638d6524964ecc6d785f3025e12c425b8065028a05247bb89990f4a0ad412094c528820e643a692bc9acb1b043198d649bbf2afc319927b0ece0aeca898f1906de4dd245fc8990a8a18cc39686c1117e492c6d785f3277a12c4a7f48bf8c66226445f86c11acb1d9c7544c938406299245fd0ff24f522660e28b5b0d822cf45a3868b0e5a2c045898415235622fc55f8899121e1d6c8204899940a291c5418ad7058e1a2c44c89b51be224bc4508d2f17d214dc29a81e110d6222430580cd1bbd226656b82c706b6105434588310c12226435c895d12ce227c472855905e122665418a59140a221446688b5058e0d6c20a868b148e173444c81e112563c7445088f51ef6060c7a2813c917f1cb43199255038a46ac31988bf172f4a7c05b934d1ac922fe0e291ab16b6093c1718ad70e5a2c043608b3d162610545a3868b1506291c50286330b9a2dbc4da89af1be224bc6b488f11a5e2fa445f855d1142182c1699452917f22fc29a81b90376299442284f91726060c7b34b6f83e60aec02f824f05c62b5c3968b01162610545418a05172e36bc5b78aed2a2e3cec52e89990eb222340db8f37118a1e340f28c931b6946ae0e28b1316b61cb43199231235649563f2876714da38a28d5d1ab14a3544c05b94e7269a019493c8bbb0296200c4cc82c1048a51040c78a510e8946aea898abf0e5a2c043608b3d082a2d1c3458a83148e281412782bb1e320dbc57692551a3626d46f8892f1a5e46aa92ad5130bfa2eec5e489991e6e51043ef81510d06063c81d52318c6643fca8787e52407304471450ff8ece543278cc23d106e54444cc4d65a9ce019478c94af1331226620a868b14b207844428f1d123a227c1658863087e226427884a4972f17f46aa8c4b24aa2bb20e2c6c1038a2ce40e28b51172e07143608d65103539862a285729acb151470686330e5a267c4af8c37193a39843a687e7105a17f46b2878909b217ca6b2c99f186e1d3441792031aca2d8a730c99f12be327439685cd21fe546c730899f186e2b4c55d8fbd28860afc9804e61a4964f4c0328a0701c6398415f92709f7b1d6c7de4e61a98e1514319872d1cc207ac9188994aa371cb44cf895f193a43fc2e6824f0576480ca21cb4315a62aec4cf8c371b160b1c1ad909313fa29ec4798555064a3de4574815f064e0cc4550839920f1480e0f98e6195fa2d0c4d28bc10a8a525c30880470ae6168c58f84451cc2321287fc5450c662d0c57e90ff24964ecc5dd85f3280e052c0a8899500ca134c2548011056a26945e086330fde19f43c685a3195a2c7a87fce171acb2aec15d832515d20dbc83a873e972f07143608b971671338e6719202972f1b040e2872d0b9a510c6b2881b16a238343e5899f134a2c3c4af8c37122e43fc4cf895f161e383457e805b10ca077c1308b969acb07143608e0d0e5a1f2c40d8b51133e26944af8c37122e2c3c6b290ff8aca) (ReplayFast.packedGroup 6 0x4d3469e81f302223542732c8011cca4f5a6a8cd5105f616646aa843b19122d5a78cca911526526c5514d3da69a17f4360800b0e6216ac69e899f133a257c61b8c0f193a3c6479b93a328fd3cde0f9854b273a4f5ca8e82fb228635547db4f1995222a4c6258aa69423002c360933d0e62284459d8b3f15ca1e3c76e8ea916353b7658585311036267c4d2899d1b82303c62e86ad108e21241d2933a94231a2c360800b267a1cc440d899f186e305c61c8ea912e63b74508835522920ddc292906d096252ea508c2d71e324d845088d369e332eec16b8daf201252aa76ec2d70bfa184c9a68d39229207cca444ea98a9616ac6b28e859a7a452a6cfc14b01d135960f981eb269a501c5dd94aa9a7b184c292867c98732c4443e8b1492e72c8443e8b2485d30284068400b80161cb458282e90c662d745a58647164e30e458b8973273530e649a8962951b0edc98344a587ca06b463742e9894a33e417449fb8b7e455a252c4a500160ba45ae861112e62b0c1938717155125cea4b8bc8894b25cc0058b17151a2b6c17486c116822d2c3458b5d0e5a2c1420a8c3915860b1c67189fb164e129476b4ce395860c9c5544c3980160ba461c927d11322d4a61cc2e9057e002c5ae907517930c84554497380162a3456d8b5f16ba17f44b98ac31872206a4b9c00b151a0ba4309934d24fa0af43969075008e25cc5a94a8d80160ba45468b531776367c6d7925f132e1d949a74a8d8bfa002c5af8b5d151a002c6718b5285d3002c17494df16a50e3e207855712820b54169886285d3002c5788b5d16be34f44da8d6506aa2f24174838f106220bc2fe874d016e281c0718d8f86522aa25e4cb531b1e2f243f2827724052f265a98daf1776265c12286a7179251043a281510fbe0d4c71cc18f0d05363e6c78b5e9acb34f44da800b16be2bc43608d6515b63cec3a68b5305d202dc75494ca85d31b040058b4116be2bc469e89b515b63cec3ad875906b223d45a5868b16ba293c5068a8b0b9a2c5c52e8885111222d4461872d160a105402d881b133e267460b8e3905d2079271cc00105a606ec1978335073e04f26b2c00b1a7a26d46b28b531b3f2eec6d78997048a0b7473a8351032a052c71494409acb2d7c57885fd16a6312c6718ada9a7b002c6698b5c99c7185c9a68e2919c608f4a8987a30f4a20dc953899702a2345616e835099c708f4a898f37106e265a650c7e51d0a31ba5cbc29906992dbe163889e94a309a43fe8b9e8ce70adc3d2867292f717cc69e85f692eb08d41a54973a69a0afc30b8e292a223d9c61481c51fbe548c01e494b8c363454359883918de367c0b592dd140d1c5e2dd8ffe8acb4c8c9c044a58a2211ca21ed25f07eb0edc1f0424b802a03a20e2c1f30445002e1258b4f0d82092c0e283f5167218cc3969129001630eca0b400b8c66383430a881b133e26944ce8bc1181e505457e8c9715a62aec5a182c71096257c60194e5192a29ec587800b1f050fd612586c116720fd412586c1038a185421e8545079110f67068b0f1036267c4af894a87eb092c165c72d15f9002e20a895f1282002c35c424ba9be07161258b4f0d821cb40e2824b05962ce45a18e0d15fa246458f84451c72206c4cf89a5133a257c48b8bc11966300c3af94c319090b2e12581c50e5a1b0416586c10e2d0cfe3ad8d3704be20ba165cb3916a20cfc5a18cd51c1a1734423884b192a1e343cd839914f628fc4fe8afd161e206c4cf895f0596219455d948f0e9a1d6ca758ae9057e377c26987ee867f2d445a18cd50bfa3834423884b192a1e6c1cc8a7b147e27f457e8b0f22aa206c3ad899f29d615945748d652699092e39683f5160207145a386c1167a1a2c48c8a83140a0cfc38b8b23088a092c56b843d1489092e39683f516022d1c360833f0e2e2c8c22286110a8a22640e28b3d0d1624645418a050496129421ec9c1196e35a4642843d09df2f0c2c644a58c22211c425878d073239842778e4087eb1b041fa81c50e5a0cfc57c8b3714e627d438b8b1b088a38e440d89a5133a2f046078cb3192a347c21e87f517861b8a1faccd507ea071442584a5067e1b04396881b0e2e513ca0989a51782245c4cf895f1132212c423878d0d16300ca72875f192a327445f897312f62b2c2228e39062632124b9ca45155522fe30885450ae6281c0728e2900ca53ec15d93628e2f1844a478fbb117d0fd6252833f038a1b0444c83f50e2d22fe3088545205d1c5e39685450c22092c73085a30b76206c4ce8cb30e2e1e7655c8327153d1c5e18d87168ebf023c0448a6b088a11ea38bcab3151e111476e424b84963eec8238e2887eb43fc1fa44a5838a1cb458184a51e3233545578ac715f6298c51389e5192a3282252c33f038a129439694b889ef497ca7644ef857e497c1f0867b03621c5a252d0ff11320fd692594ef23f201941a393d320ee092a19fc1c50d821cb42e684ef140a291c5418b47167a2c045ad8b130d16246419f8abf059624dc4df884710961e341fa8a4515ad0fd61cc8b131602258c59195070c8e495495942cb882a1a2c4af8c3717d2112c4878a5903c22214444891d1e3a12944a082cb10d610fc1fa433f96b62c4c19f8ad71dda2c4c3458ad70e5a2c0420a895f186e1ad43a684f7138232dc4b18b230c8e2dbc5cb44f790963e6c1cc8f6715d9)) (q (ReplayFast.packedGroup 6 0x173412682e59586078c61b882f105a0da417284cd20fa3de2126c6c100161cc432380ab16be2d045a58b5912be317c3458d950e9e293c5068a8b05c609341e78c49162e112c19fcc37105e20b412f860b06d60e3c442424d8d82002c398864701562d045af8b59186e1d3c5788f3b1d522b6a0c4c5b31efe062420f93d683133dfc4fd92d120a902ae00586c1267a093459d8b370f1e35dc12686c100161cc499e83d103122cdc59d833f156e0c1459f878f19aa2c6c40d88490732171402281b3025a04ac05586330b321514308842901c2019415c83db0bea497c0c993848b332adc4cf8c371f7e26946e0863f0c6603b499d8617050219fc28887d4867f0934360800b0e624cf41e8818916362cdc59d878f067e206c4ce8c0f10920e642cc93ef28a9166659b8b3b267a2c6c54e881b133a26945e08641161614c43c78c0f10920e6453989f528aa03e473e917706da3184846904f025e0b440608896867f525c0d985c5008a2c2c096812b103614c405e80f1134a267466d908d1b82303c204843b1092125c76e83990a4a085c93e83da83132cdc59d878f1aee0624a004305864e2a720c4c6471892335459b8b3b0f1e21241cc818928aa191c2a5836d1aca3184a818d9f060506264248189073216ac2bf8a3714e617340d9804502565154082917706da3184321859909d24082126c3d100161b0499e8731060a2d145a4874f124a2f3c19f881b15722d245a2874f13f229dc2e6899f133a30dc6078cb3105a20bc4878fe7108e3fbc42585fd06aa0594568878d0f2e1e541cc8ee11ece2a7c12685550b6e3de426094ed1cc20b7c20f8e829ecf06cc2e28045025a04ac1ed89cb05664c8c6d7433f8d82002c99e881b0d82002c1e883050e624cf45a48b450e9e24945e78b1d133e267461b8c0f196620b44178847109605943cb879507323d9c54f824d27de513a126cb1d13f228ec53b8b0d049a3cd40c280f31e2e2de47a9833e9ecf525c0d985c5008a2c347ce812a979f3dbc3238b49168a31245e7881a9c9717f44e1867f1b8214443e74bcf933e267461b8c0f105a211c7f7884b0bfa0e64a478391179d24965a48b45079e11bc2e68e4b10362c74320863f0e9e27e451d8a77133e26944ce8c371b82303c416882f02ca3d9c3cb8e0911aa252449285550c1a014c8474925963a18fc53b8a3b0c8227e43a789a51b822674607899f186e20b44178f670f2e38244928c17161a0934a6b804322e9392e725881a989310a46244e4b96922d143a789f9147629dc4cf89a5133a30dc6e08c0f105a20bc7258f669edf0c6c55c4f6782ca1f443e7884904b60a04264915e9c972d245a2874f133e30dc4178355105a17f44d28dc11bd216ac2a5857f0c6628ec53b85cd27461e5c98986430bea05f48c985991a570c8454f4599856606cc022812d07b60edc9c2430580161b0499e83050b32206c5ab878f1c95166600586c1267a1cc42cc800b0d824cf4695881a9e6f081c95a4d2b80160c145ab83d10d824cf44cf89a5133a2f046078c89190634ac18d8ac0929f01544a7860e9a5713d461c863316ae1e3c5438a090d1634ac4b98641088e3cda76ec5c51db93cde8598b7c9dbb06cc022812d092e037c28885250faa019415281c49a57152c5c38ad91aca329a182c00b0d824cf439883050b33166440d442988524792624c5b70c22151473293d523ca3594a4345998d165362182c00b0d824cf4398859910361a2c4cf899d12be303c6598c9d108e52c44258399179e30e443e868b12e64d2c79a830512812f3e3c6854b273a514477095072955166600586c1267a206c0058c3910fa29fc34583d10d824cf439885cd133e26944ce895f182e30dc8498bc1181e239c5a68c9d05122f3c2cc9446979f2674607899f186e1a2c424833f29c5166643e8a43140229fc345878d0f3216644b9833f29ad16663198a4314fe17342bf854b0b5639949ce864302fa061c2cc8a1d86422a8a2ccc5ab03660114678812d0206272c50e81eb0b322b545e791df189207f4a3b459997ae12dca5a448d848a07721e8c00b0d824cf439883d11aa234f42cc8d2b091935462db86110a8a525c44d857301ca52a21e8c00b0d820f44319933d103626746078bcc9a7b2ae41928ae68b332b941928ab687a30f442cc4d2b90fa2846575832515791666360800b16c24cf21e8c00b0d824cf4398846f14222d1459b8b49161a2b9c6e785fd0c120f44754859887a31d3c58689f9147629dc40d8b1d133e26944ce8531182e30dc6e08c0f18ba333c41790310f9e1f5c3cb83d129ae212a508c00b0d824cf43988a111a562cec59f8ae5159e1e3ca4e8edd0bfa166458d4d2b801630e43458a110d824cf43988d3d12e614c440d899f134a26744af8c17186e25045e08c0f18ba300c16194e51a56124c7a28d5120be149417d906d03be12c49b08d369aa33d1461c8d2b1aa23cdc0324f4582de05c417e4f3780be07cc0da91431a8602040c580170aa617dc9df84bc9aa314c42e28045035e06a433e80650a3e093c0f982fb05fe09bc05e82231a7215840fe8eb1099a320c13d8a7f16ae535c5244d2b8bfa4d3469c81f31a5534f60058a110d824cf439885991a7a206a2ccc5ab0a96124c33e84850b3244c42fa4d3d934a2f044cf8c3700161b0450887310a9616ac732868b0bfa) (ReplayFast.packedGroup 6 0x17f447c89b910610b2e0058fff1e920ce4706864b205e0eec42f878d16862c7c40d89a5178232b4165502f801640bc7a48339208f3834818cb0f163e206c8f48ad2a05f002c7ff85451e920ce459c8b43163e192c3088a0f0be62bf47dd881b134a2f046d8878d1422217c1dd8dee8ebf29dc3af8a62837b133412f816506d63de42ab81bc9fff0ce41724fef8022004c4ad4fd19fa22be27e9c01709790c463718311113d3f4659b8b0b12c62c6a5b7caf315ea2abc2988b6e9f6f2b445658ac72682347a7cecb0d160e36c45794f8f8102020c3d683c510bd3d9e18f8aee9e93192c2a58e6f102629947a393f5178e1ebc2d590d69e8f196c0cc81950bf639ce409848725510ce600583390fca38a47398f278c96185c78cc1b10d053aa630e8ea89e1b42844008e1e9deb0f04770807a9dbb4f144174ea98a8a17d40a28e03a43237be2a285f5270a15ea19cc3390016380c73982bf29be37bc7a3881a8d83018403186c09bdf1e84508864b18aa216442f91bd0ffa0e641de91eb0e8a487c8cf835b1f1d22fe45f8dee9ce70ce45b0433d8d4a12e419e4e0380161e8473983bb1c0539ce00587a11c060f043d0864b1132544c42c87fd0e8a08f49a683468e83200c0a98741106d380e325885e9bdf2e8c41c4d658d4e1d143a181d91c0534fe3a2880506a522fe02f87a10ffa48cc134883a8b331ff46f7885c8673002c2cc8545117e38a43b3861d13c64d547dd8338917f166405b88bf13c7017c9e948bf816e151400588bf00c612c430c89e3060922fe3d0806521fe22fa671c80105f932264008e7294cb196c6d946c1a5e61b040324a11877e198442f49bd8aa226f21a3c7ff10aa0d1c2fa49e38f424bcc03287fd09624ebc42d492987864d7c009800f13552496081803a8d831ff4258921a8b33002c3d0864b1132217c47d88590ffa200436093590e8a16641dd927d22060bea360c7e51c521d9c30b8a6d27ba059c2fa45998f42192c42c88010ffa23ec42f921d26b21d1425c83470b3217d21a3d421068e0f122ccd34d04d2099c17d40ab978237043c98a6504fe1f42005c6c100a2002c5ae80ab0e6218542cc8d3f192e338a2ccc05116a601445788b5d0b32535246ed18d1de90c9630d8545107a20e41bc904d09c61364182d423140d014602886c100161cc40558b3d16720e3c55b8305071e2adc69f832515c90f4657283291539014602883d1169d13ae34584ea8f3b2e343108ba1107913ae5f389e30d690f460558051124a3f649dc4051924a0144508879c80a31b04005873108de24941e8874d1d522aec5a6881b274626946b28dc11782013c02887d10f9e3224641827f09d6010c49488dd063e0aaa754c00b0d821cc4055892514220f443a68b8d02b23aa42378edd103635963c7899f134a257c6e08bc118062f9c8d78fe90f9e32240f184c71ac93b761938aa29d532a3c7ec8329155935962758fd087a30f4450889251aa3521455d43d1942224943ce80b70d82002c3988d6507a21b0400587310156249450880b71aca4d0c1e8881b133e267443a88f3181e20fc92e8f191aa21e3c19394909aa3354455e4e85a6b62aaa741c23d106d187e30f925d1075074e14b81d3041d38ce77c8f0c9b272e1c5654d8f82a601f2508c6c100161cc40558a111a7f011430a81b30b8a124c7e98d92942328445a789252606284649280ab0d82002c3988a11168e2d5455f8aed1b1e34fa6cac61f1071363e3c786150b8a363c3a68b8d174206bc56b86870a2238ca6c7c6150f1e1a2c05b83d123ca49745898ad7058e36d44e08d6911423224298843b28ba2c8a69fca1115da002c5aa8b470f1e1b043988045015618542e28d3f0e9a2e343b88d9515ae36d44e089c31be235a46e08d8e9b2b06bc0a592fb02f6192432680d31eee090c1a8880705ba17e425c807a9a7f34fc0554d3d84e609bc1114a11942224946ca86c100161cc45088e831aca249405580b707a2497469e881b0f1e26746078b8729812846492800b14213546575835507a2497456a8d5107420b1ca498331100618cc7a44e839aca2494055800b142220fc6cac74d1a7a1b0400587310b8a01146ca881a9b3f038444d4d958f1e267c4d2895f1b822f046c7c7cf0a22363a6c9c64d22b1363e345878f193a364a6b2c615015535461d08357058e3782492c92501560e3c5a74925815624941c18d3498930e0c5d181f30572071417d82d9041e0a741ee4bcf8706186c5d1862103e64f7a492c0ab0c2a1b04005881b133a303c2cc93a3124a0de4a3f4925a746383440d899d181e20fc3a68d3703be3c9ca3f4599871e02aa214c5c501be06bc76243d18a4a536a1c7d21524250b9618f8ae8849b26cc93d40ab80161b0499e881b001602ac5ac86c116822d7c3a78b4b0d16283454585cd133e257c6ca8c5f05ca02ac5af86c116822d2c0058b59133e257c62f8d950e9e1a2c5278a0d15161734171824d079e30dc417882d04be0594266833f1ef10936055824d164e2d7c3608b411696002c5ac899f12be317c0ef868b193a26746598c370e9e4cf43988af11e76354456d8b171e72363c2e28045071e18cc79a858701e210ec86f812a871f171474241bd986e20bc52e894106c622240de88c303c9093636080ab16822d2c345899f12be2d7c0058b5918be36543a78a0d1516)))) (q (q (ReplayFast.packedGroup 6 0xf5e0de8b3d05962d545ad874f15ae1cc40058b73171617d409782cd1d922bb46c68d17157e216442f8a1107ad345e0de8b3d05962d545ad874f15ae2d1c345873100163f9c95e89b5073237c47998c9d1a2e2c4a764c2cd06b23cec1cd92ba96e706f459e82cb16aa2d6c3a78ad7168e002c2fe882d26f626d44d78df111e2317c0ef8ec916e644c45d889cd24fa12e49f282faa2631ff442c4b7396b62cf45a38b551be2317c56b868b15da0d647be83ed948e2814166839b06620cbc45081bb1eea0fb40538b729d932d6c59e8b4705962d543a785fd105a26d4204868b0e62002c55f82c723ca2c4c7998ec91b1a4cda799cf3316453df615387931cad06f6165800b037a3df480ac6151946301c81787ff0aa634d442e9109202a468a817c6150791405628385f68967020400b84b302aa17ea6edc7691bb53e267c485f51fa709cc0b580649efb06f47e9947b0ed21a648238cf70da62e8c94f81f703da3e241c6816b0bea154c7be4fd3837a0b2c00587310c2a124c65187b70f72384c2fb8edb8e6a20e2651c61511f60f22536c22f205d041e2438a6d020e4082536d39d0076121a21acab70d162ae21ebc5f509264e141eb8ce288070b1c61b88f3279e4a6465141bd837a29b4a3d82cb2262301c20187fd0ffe20047e9948a880729b45a882cb14da44c460381bd28f6100c40188070aa6522c0fb91e924ae3b6c2fb85070f85100e0de947b059629b48988c070e4e100c4049015291607dc16c82db0da640c43e1846b05360a5403d8407095a1e1c02f8de5086a17d2818c50b0a0e101c03e501580160b2c5369131211e468c7374c07810201fc3e1440394da06f4393800b22624054201868928f6476c8184403a11e301c20185a0a26306f4536947b22621ff43ff8801291607dc8f486d30be613648a14fd383ee1b4c8f485f309b217d48fa8fd324ad47d60fb86d323d217cc2fa84a9270a1e1c13b8300a3d34a249a651db8c2237ba7afc0811ebd10d62fe8434a3573d6c39a861723d13a463db8e90a2bf4d3409885f294db002c0de869928f6411c9a68daf22be29b4403855323561ee48ed807903da1b4c7ad873523d305142fb51db86362e947c051ab94da466e3ff913190b2002a536c00b037a51ec8238727269a0b2c898915f0be612c42968a6d00c945d63638302a2bf1edc47d9312a26351ec199508f8a1648b220dc69108353aa62298108980f02cc60386bd8bf6135c2fa443583ea206c4cf8c371d5220c435e8434a0ef1d347ad8735105a05142fe85f69c7712e46d78e3b253d0cce2a28333208f07d4796502f825e0cda754c82d0e9a1b4c0fb93ce9cc750a4911807a9b1b204c73190771e8e0ef424390d694cb12dc4d941bd8596002c398902f037a2d2459f868b1b1a423c5324d8da2622cfa532c81b1d5226720dec00b05961cc4532915f1036423c817899f133a30dc0de8c03208e1ee45f881ab27ba124c15c85fd1b19300e15083bf17e106f62e681bd18052fc690f91930026004494e800f1356256c166853117e1457e04087b70a0e4d8440d899f186e20b42fe8493267e059c4bd4a6580160b2c398902f10be457c8ba8a65103545d66018a11233529964cf8c3712be267453285cd037a28441de8013243e00440079069126226ac4ad82cd105a155c5f8515f801621643fe88fb14ca0b2c398902f208e2e2c30990dea05f184461293110926062c817508f9026423c42e5131903626743458a651d5116962d29348a1bf12dc4e6508f8542152c7a3848717a248b48104c03968a2cdc5738ad10e9e369c79d4393973e09a41c941bd9aba267c4d28bc1186e257c0de44cda2b20cfe0c78199025506f63458c03211e53940de8f8b0e9e317c8d78f3b1fce133452f833f15bd06f661b908f15aa2b145c2868b186e257c56a8a5b236a317c41781bd235d42fe9e1908f905a20c48da874f06b22baa834c00f002241a44ad508383d60c0a7c5d34b1df52ec62588bb09a2f15142f984b11a2e36bc43088011c06281c2b994210e0a16fc13a93d51f1541fe1de83bf233d41f615c83daa0ef0ef47a390209d93152c40984571d913aa656c8b151d522c92836c81323e940be2a28611184a16dc2bad3850ae93ffe03084e512f53eae3d78f87877a217a7a4c3c32a0601e2786c5f50d06384e0c581671f550b2e39082ca917f12a403248578f421d8419c46bf8c22166668b8a07032a4e1219cc69926b21d1488186d285970ce4165800b0d7e384c5a785991c52052c786459984861ebc1e0907f0b321d1a35fc2cb00163ffc165800b06720f041e18f770f5a2f1c47d87fd169e12dc7a486bf1715093625b824c86730b2c005833910ae3e1c70992b9169e1d8c45f48578596002c19c902f1c26215c5a78299249a1784359502f80163e1e5a787a10ec622fc42c43398596002c19c902f077e0ef47bb8bc70ffa148c7938f86a05f192c7ff4f87969e3d26714922a86730b2c5ad8ad7168e2cf4345800b15da192c7a48b2306722c4c2988f871fff217c3d08b4e9f0f0d641cc82cd114223d44da8331189604bc5a785fd0f4223ec2fa43398016192c1658339169d3aa629882cd113d1b064098e62868f0d6461b88f31e760cbc3a68f8686731e8456b8b5b15da0d6442f88591d520e643fe8e290e8a1d0c9ac86c1045e12e41a382cd065e) (q (ReplayFast.packedGroup 6 0x372c59342f385e63f340aa521d8bf627340a785a704e209dc1ee82a10799169ea59874926e609a49da42af820e0abc2d3921ba8f6480a2d3c2af2436169a8d1c80b2345486e8b181068b4f041c1578f012436041c39785451e02169c7dd93bd016e17cc211878b0ae248d22d3c1070e5e169c2a28f0113c612cc90e94ab0d4e0b6451e81eb201220742b98619249649f48a1944d284e4fac1c9521da98e0b6c06e93b1249512ce4de84b308d5468e77b88591ebe468a90dc781243302dc9015215a8aa2d02901c5450c2247d62dc8572a3d300449cb4f45a4fa3d141ef51db8e461ff43ff8801103a4a249a685f3233719f48c4c4fb21af134c29642af820e1c941574f4785b246222d8c5c717a90abe15781070e5e36521c7cef7071e36cc7a391a90542435a243c5b1090e465c6de4999882a2c1228cc26d04de0c02157cf01020e17341578a09150e2d5c59f8b15164a146440588590f1a0f5c74b8b028a332cfc7808b57150e282408385cd16be1e3c1eb872f16050f5e29884151b6232bc4b587530ea20f5a157cf010a320abc8cd8b38855f041c4058d7310b2301c8d189990a02141c4118f5f24fa3c9c032897b05720aba8cdc5191e024c945a94519820e1464585919b1fde2b945f291c7863a2a728cdcb1b0a623c0459d810716821e3c3978af922631114a2a89c1196e35a42c5830b0dc90a0e3c78acf14e628dc4fa8ae5280a0d648e98db5293a38c43ab8755138226fc3058d6911e622143728283065d14660838f010d161cbc28c880b1ae62f9442c878d0f721edc60183c502fa3cb43a78d871ec22b2c83bd1c1158d3d863a78f6113ca289c5318af515ba1df41ac8e578552395a7b0c74f1bc610545db8caf136e3cec5704d878e9e2b2456f8f9d1b0e3cea796cad516424d2c9998aa31a4e3e2c49b4c03a10e300c0098011001e257400d89931bc626aa28cc1070e5e1a2c7808f891e5a2dd45908b59148629fc588934b15fe4ccc20a8f611f160b3449b896b137e360c2398db1238e1d6428c879b171d2dd63a7887d162e2c145ba8af09e5b3c047c481070e5e1a2c796874f10fa2c5c79c8b051efb10549ab4f2d8d162d64588934b15fe10547968d5b075a0b34827835510063df2827c06100c612c4309915f12f53e267c48ada9fdf202c77b8859077a0efc3db8fc5801e3fba6c6c74f1b192dd65ba8de29f13529c56a4f87a64a2ce27becd831142532263ccc0f289d169e40785a718f1279e16689e69e5b49f46adc41519220b0c44f895d12562fa46ad85609923105417e82fb017a077c64843d7982e0f5c6a04f018e56041a739c3ad15910f5e1eb85609b2b203c2d68c798a9631d42cb84990665266604080610c2612a44bd49538f6e2dca4a7c26d04e60f823bec2cd0d1614c444e87fb1b062f0420b840f0dbe1b8473e844904062f0c0548b788d7f151430d83c8871f204c6d9838f10b916963be8d9487db1afc42f43d782c6253a0decc071421041e0de8107169d0e3e84791a2866717cc91485fa84bb07d413c4107820e51ec0de825d0d321da4369904703da2e8c94f89992442154c2588f8884bb06f412e85510aa626642a58b23100e2d6c083869928f62d1c005872703da2c04369844506661e343db87b90e6e3ddc0ee907703fa26d46b486e48667466c12ec1bd020e51ec005825d1b5e2e2c2fa85f309620ccc3dc8f77029e05141f64333801609742f984b10bea2e2c6d7838f037a041c34c8f011eb605147c38f7684bb0e3c00581bd07ae1edc3dc8f77077e05f43c685fd15ae2d6c083947b05962d545a38a47140a210c2e6872706662c0458985a5164611ac2988445137a31e455f93e304ba0b1c4da89af0a2624bc4508fc50c8a2eac349869112a531e634c8ba510024f6a12ec53115ae2a0c5238a05157e4f8c16389b5136e24bc4508dc11a7224b45d586930d2209745ca45a59cde002a1ebc1bd020e0e3c00583d70b4a28447bb45a59f0e002a1ebc69914ca4d321c7c10728f606f400583d70f6e1ee47bb838f1b5e17d42f9814f028a12c41f6c99900ca07bc79643d7837a2bb45ad81070d322b5c005838f1b5e2e2c2fa85f3025e12c4764874d1e010e3e083947b208e4d32083c1bd169e0e3c1eb81bd00161edc3dc8f771a0e041c3ff9086820f0e3c00581bd07ae1edc3dc8f7702fa1e345a38b3d0d160b2c56b8b55150628145ad874f020e36bc2fa85f3029e05140c984b10e6a26647398065036e2c8c15c82cd2a220d5441789b5136e35a42d288a0820f06f459e82cb16aa2d6c3a78ad707ae002c3db87b91eee05f41c7878d168e1a2c3988a83140a17f4416937b136a26dc2048d691efa2afc1f68b13020e2c8c79980ab0dbe0b4ca7e4107902628f408343ed968e0b2c5aa874f0bfa20b44da8df118be077c6b4817d0d1618641f693d5058639f463c4f7d85962d543a7882d168e26d46f88c5f00160efc0be82c703c239bc63cc74f105a26d46b489b7168e1a2c5418a05164646e42d2c0ab0dbe14f482743ed801631e42d2438f837a2d3c1f6838f037a4ee21f6c1bd15da2d1c59e868b05962b5c5aa8b5b0e9e3cec1ac89b5135e3df46f888f118be0fb435a43d7837a0f5c5a74f01a842398c7bb43d787ae328c00543d7801623ec1eb4d8d9e76345e78089b49763200c2f28bb113992dce1de83bf1eed) (ReplayFast.packedGroup 6 0x80c8ef4495892a0b540838f6115a246d47c48acb101621643c691c1158e170c5688dfb1f113d8624a82d51f9e3d844fc8a3b14ee2d145738b1d15f61d3c29884151b963cec3058609136a37c44978f410d6a15843fb868d0d1e3cec4d788f106b20e6c764832f013a42aa7b0cfcf092a0b540838cb10d163cb443e89e7101635cc42c878d05423d840be83c49fa74d2c43e8f389f9f170c6c3c107104d30e6575831d1545125616a810715922c345858b1118722b7c345874f162e0d644058859105e1e344da89b71b0e37c46b48dc10b861ad436f87cf081210ec28884949f3b1fcc3f887670f910b5608388270b5a0b545688ac9159e4d0441385c3158e16b456585c71522011c222868b193b03e46939051126e07f44af8c9d04510b567ce82d491270afc115822d0396490c0fd83e504ea224a7cec107104e171c2e180471e013d8e3ff904e9e030afc115822d0396083c14f829d0fe219ec1f149e79e722c145938aa9088a279a0b4cf6302d10b5608388270b8e0b545dfd1c715c90b5608388270b8e33d416a8b6f95ce289618e8a9e85ab209c2e385ad0b861a2c78088210ffe20044058bbf0bea17f451282d5059a0c745708add0a622dba16aca9313aa285c52982d515313c064138e058b8e36ee6988d95955a34f618e8a8e9a630c5c18c8a929a2f202c4104cf595be0c7454b4ca19f0a403c1984c9d83be2fa2636cc3916150b56298868b189652744bf89b50f321e6c320892f114222542ae82d305aa426a624c53118073e6c5e7cef9137d2efe07482fd05fe417c7e941698a621a2c44e8bb7082a36c423986b50f1a4782074c0ad02d203a23fcc2c30ff22efc17e4a25944a2d7a5bac68b16df10542654a2595e22d0479c8c4b0d16345a4c6c4e509ba1fca4bdc38102ee338a245cab915622adc55991bf155d041e083848b0c2a34d42d288390ed2310c41ac16b02e210142fb84fb0d05179679885a52099122e083848b0c2a34d441c8ca104ee169c715838d0f0a05ac0b885f70d0612dc249852c8b4f34d430a8cf5183e2f2c26f89d112f5132e800855c8917041c243c6151a6a20e482684d909be27447ff438f83d233cc64b8bcf189249bc5d18823024248d2057c275246a02bc17d41e9a5be2e8c3bc4107820e07a490d8f0103d2041c30885b924060e3c7dd80b709c64e4ca0640af815e03a20f4c1e9161a121c55c81e9020e122c3928b36891707a45a48ad11e022d1453b8a3b13f2041c3a78fe7136a37c4497872f15f6365420a8f41163a1ad40f185311b9624b42b0860b018e2892243c1e91686041c39281e9020e1cbc2438d951639121e0f48b0d166e041c7808ad116921cbc57d8415168a1d3c16685311b96360c2fe86891b5e041c39781e91e02121c3ff881d209e4c4c8ec44879b762f8c00a82d903d6350a0f4c1070e4a07a2141c98d08f507a60f48283071f18448f2848b0d0630940c58e02855f3274901428383d2041c2a286112406380c7dd8f8c83d33c0408381e910160a0c2a584870a96041c405838e8507041c39781e9020e202c78085cd050628245438b57167e2c545818b251a760f5a141c2af03d2041c1418ab716723fbc18b8ae4850707a4083880b055e3c042d384cb0e9e0a0c5658ac9158e105469d8cae85070a0c558831715bd132e4058d3b0995169e0f4810710160abc78088590f1a132c3a785a7159641dc56445a79e020abc0f48107101621643c684cb0e9e3bdc1df83bd237a300c28385011e4e25ec2fe85a70bca2acc57a835b1a62378a2f2c68b0a6246fc4508e05155d169e5588f9d06b620d2265c68b15aa2c849a58aff157a36c41638f6285071d3c3458edd136a26bc6f88de316dd07a6083872f0506184c21c81e885070abc78081070b9a132c91491bd0b6a169c14145b58b6a2c2c57c8b411636359429891308b6b1a2c43e874f162e2c1479c84151b05169e5908b1116762bfc34584151e5a11cc0d985110d05132e407854b0bea17cc24c85b485073e242658b7516162be45a08b1b0a6211146b18b650c820a0a265cf8916422d645008a7f16224d2c59d8aff15d62af4345841507420b1c77c8d8318da11cc4df875b0996182c7e790c283d30abc78081070b9a17f40f49361237a1cbc6ca92291c1a20b48dc89af26963ce4607909d10fa5152259ca09150e2d5c59f8b03164a48541eb41e9a69a173478082af0bfa041c3978d950b4e0ae430b85e5096607a43fe86a71046171c33b804707ca0f8c69e921d853a083a2d3c5a71aca1a2c90a8f8916ea48ec636521596ae1e3c5af4d6596761e3c5a045a7a45a3e24a3589af181e48545c38b7516b10bce040931483d3185c083872f1b2a4d3478082b91aca200417984b70bd21b240d581b31f5e043407780bb295607a4a2642f38c2e184c9a685fb243a169c13b82f29acb4d3415c88091046171c33b804707ca0f8c13b8d3d26b2359410745e5a69a17f42e688030a5e201c2a9855117621794a55878d03d2509ca26874d04e209dc3e3937307ba48ac916ca09150e2d5c59f8b1516060f5c592522ba37a51ac8dc89af0d16303c90a4d6583b2073c6b281d50e92141c11182950f8d48a65048a8716ae2cfc58a8b0316be2c943c783d698db3e24a3589b5135e37c460791b1058e22849a58c6d1e7146c68d88ab6a44713943c54fcd960a))) (q (q (ReplayFast.packedGroup 6 0x2ff497480fb062a080c9a9813516f102565898b230a62250449b889d1782227c45788df125605a45808cef0a562a940658c4d1a460bc420b85fd0c16077c04a82bf0d0603cc11681a1008204521cec5c503521a020bfc6930d221a2c29888b90eae0aa47e089b5136e26bc65b8dc111e21b642c58587073a05fc3c791d2873b13e427687d282ff061c322895112ae22dc438817f073a4c9a36cc6d90d5922e61ab82c71172182494c8f6b11be0e8465f48b986ae0b1c2988d1b136a26bc4978cb711e22eac43588b911a23dec0bf813d030616227b5c357058e14c494c886f110a237c47188bb119a218c4788cb3136a3dec0bf8f6b21ca4a2294cc8851112218c46180c703ce0bc219cc7610f42217c3f48743067214ac98b528f85aa4cda944c357105e312c26882c72512060c1cf9326a51319144a88957173221c41ce8f84a5071e3c719527f8ea6078c5f34f61875a3d827a8c5331ea144ee7e0913a8dd720543754b9d85ba2e728d4c53324fd42763e5909ca25b204c8d44d0ba5be38b43bc4d099a12342c60f4f51804244b2054cf51015124c60098930a3c7054c8f14d618d323582608c05f1821457631f915ca4e30edc98c4bdf85ae2f7a7d7c0131f5d1bae81086eaa4b7091492d525582ee4a3a8e2c73d238949060319240973b09145ce503785ae40da0ffc69303fd41a60099068a35719348d550b980c642e2926c19d265d48ce16e93669ccb201c7324d9f8b76367a0c4c54303113bd63dc8ef4838b0ae40e2509d8dae4272918c2c7285548b62d1943a9fbf3f7c6d7522b85b240225c0c815170148a62bf92c2a41320449044bf7902a2fda76ac6a71da9120e19584829a630f3c69845b58c8e16d2651c64b1945398630d8e60a4370b8c9ba45918a121642906c65125c9453e041920ca26715c48a74da58d2e3692888c3f9222103de13b9132812b2ff45418a47140a077c0f081e31732221415f8863232a111c55286e30dbe162c07b809483ff1e4c0ff86e0a3c31e445bc4f318d16417241ac2d5169d121e04e8f7a85ab041c16a8f31106a341c30a84871a6a20e41e48e2b171a1ffc0b58171103e17dc34185c3096e14b27e7c6990ed23f3a8ecc8030aa22f6a8e3caa9063a2bc241ac2d50c2a121c69a883904ee169c715883507193cc616a94df05aa33e40f486151a6a20e47158c6f02e205ac34185230809386679887731d1a20e434d8ba304e609bc70c92fd0fe53a362d28773199127567468b0685ab041c60a82d48807451c0fb822d04520acc10742d585aa041c20189d51962208441387fd0ffe20042e191c724fa184c2f99317239f136436651c785f60bf40fc80e9283534b629e8d2ca28f07c48a351978dba0c524f3c1f7228a1b44210928293ab100c16a810719624fcc0838cb1238e465c0838cb113ce2754861caab06322a424eac1071962472429889d515722b0c5478f5d24222e1c2e189c1155e32dc6d449d5820e32c48e485cd21864ddc2988319153e294c4ea8ffea18732c486151c99ce22ac28cbc1070912465a8e3cab323470c6454c44898d321d847f784890d99465e55d810719621cfa7ffc78f075a21244df88f3186e27041ad8d110c1618247ff45c98b923b12244d0e1057e12243f950c39586319e18c8aa888070b54083840315de319c807c31d154e171c71dd00f1049319e2018aef062e2b02201c2d50806041c71d8c6715a538ee08382d5080638ec6338ae89c77041c16a840313ce430c8cb8c678d3238ec8a285c31002319a807c7fd201d465e58793451b6b2d4c9d18db523a627043a682cd11421a2481a50c3820e3a7e74f8cb1008e07dc8a3822d04520ad41074d8786462aa2201d0c31b0e0b542019197158a0c5c55551978b9a4f148cb8ae715d62b7c4f08a5f15c22ab45788f3d0a620eb45c38d11138226fc3058609186e23cc7ffcfbf1ffe3f9a8cbd1a3232e44c28d1c3171571465e34c91bd020e417c2988317157a276450d8a5715861e3c6da91d3293a27043a687550eae17f430588a10d9e36bc44286910d2607b48e4899088072b4c57490c31b0e2aec08390770b8e20943ff909d16a60e846da8403137d361e8618d8705a937f63418dfd0bed361e083880b103e170c6b988590542468c1e2869923561b3436793171b0d430e16a81071d3e430a898c3171565430e7f78cb1215741dc84dca9306322ab23bbc7ff0ffa17d42fd934d262e1ddc3664d319a6234f283bc31d1541417e18b8ab09c771a6471d500f90024512800c6990ec21b34367931703f207c49104fef8d321d847e7c6cd0d9e4c5c0fa81ed24413cfe98b86cc9c7707dc8a2903517b6201c3b68e3a9e5b51646c3d1030e91125679f89ae85ab125416a8b3f162a2d2456c81070b9a2c9468b8e9f160612cc16681698a621a2c0b449e7820e345a2dac54b101e16b42cd9197239d0b5616a8495901e16b4083882485ab0b54083849513ce2cdc74f8b3b159e0b342da8fef1671279e16a810713ce2b4456491b51f122b2c40588591d3e1e3483b49e793ce2c3416a84951f9e2bec5a28b1d0a62041c6588b431b0e17f46fc4d87820e2a7c18c8ab910421ffc400904f0bea03a49e049e785aa041c7e788270d16041c2e38f2d10fa345c4f34495892a361c2e38bbe9fff21bc44688bb11a63d8647582cd1c7e2284197817f1f5a) (ReplayFast.packedGroup 6 0xe364a88e9082ff1a2432586490c9a18cc0bf8957071a2d2c5a4835b1d4238cc5a284ed105e1d343a78b4329662f3c59b44ed98f226ba1c6c9570d120b8c29b838d1d4213b4359873f164a48545818963196e2704670473f86b61c9465893770e7e1e3c42389bf186e20bc3a68f3f29651ace34587f50d662c6a276ccf309da1c747f7873e89db011c1718892871b0b8c4ab85370d261a4434587f5164e293c5068a8b16be4a9c5a08b53071a19145828963126e305c49684ed197e1dac7ad852d03621a1c2e38c66997f19143449459179f4c5c5d348df8366171c8ac46458b861c8c413438da1c632fa0bfc64b0c9218cc171817f0c2a34d441c82771c560e340b8864511be2b9c1918a9f0b8e3a6c95648df8fea1a2c5e78f210a5a1a1c2e388df1eca1da47b18b4c9ecb1a2c3fa86b39676358c57c46458c8a1acc7064f219e421da474d873e9e433a6c6244bcf9e422d020bfc7f70c96192432686330b9a2f3c0bf89f914ee464c5a58ae7169209eca32897f2386212c304860b137e30dc4798f85294a3a3644688d31f5905fe2e686330c962f3c3fa86890c921a2c7508e9102fe524c74689c10e4a32dc7b28b251ed7258c5814f65a92626fc61b82e31dba1d34366931729662d3458f8f639ac62bf20bfcbcf164e293c5ac8a0d15162bc45af8b0512c605fc49b8c3714b93a4665f8e8d0e3a3fbc9b28b1f1c322bf2746d40516362be470cc84b1b0f2fe44b14cbf96822d4c38e8fee92a31d8465f4535812a192c3198535161a2c745688b4b0a623be44df8d871c3225445a44e19961a2c742988e191c6733cc18c8a9e9c332b441ad8b4b058e227c4d78ef9137e29dc4fc8a3b168a3f9c719883114b23efc42584d10f2a3c126c3cf9b15cd14d604a864b0c6614d456d8ac915960b8c6c38ac7088a46f49404d87a682438c56a878f108e1726a8489c08a6b025432586490c660b1c29a85c91a0e2c3c7508e188e531cbc41345c98c2a20e441e827705c638ac1c6817102ea1ca474685c90a5a1a1c2e38d8711bf3a4457045c99d1a237c2988ae10b923a461918a9891bf0b1c4a089bf0b92237c24193770f1e2142746cadf160e2c5c58883a10f1e21444e08d691d1a32b45794e8d8b9233d2394c615107a0b8c41c8277071a05c41638763161e1ca470ccb1f0a6222f44818de192c62bf2650c531117a250448189bf12c63282394c5c3208514d616380950c961924326863305c614d429b8729164a2d7c29888bd1282240c4df89631606438c90a8ce1a8262142394c2e30c9a192432586330a6a14dc3948de119c21c943978d87163537863198cb1104e19c42e180471b0e4a7415983e318f608aa6c3c2c70a623564222933325062c12670c2c71fa6227c4a089af137e362c52c8fe7121e18243a78a43140229fca7b8b588e530b8c29a8537058e33cc67091a30a6222f448189631b0e1c743948af89b0f438c29888bd1ab2240c2228fd109122bf2670c72b0d560b8c87180470db114de4578b170a6e31b43928cb1239114de29b8b0b0e3a122458745378a6e3384679c72b19613386355804711271cac36cc89321c114de15b87291c9a1e945874535858e17345e786d914d62c9c4f68a2f15c22c944bf83a106ae18243058f9b138226fc47188a1186e23cc29b85350ab23e1419782f1111206ec43548df9b0e2bc236cc531058e0b8c36c88bd113e250448189af137e258c76e94710e9a328465f88df062e2bc265fc7290a563382650cadd1f362c12624cae506462a7227cc2b509f12f3e1638adf14ce27a458b8b1506ae25fc1d091c31f3613444df8c3711e63282476c8ed08f92e56881874492af33dc6838e0c92a3341c5a1494f877a469248acd23155122be0078013115d237e5e794929173003c0098011132522be00889aa906b1a643b093588db32bbc5928c4916bd191638e8e1921323a32170c01700320b8227cc72b0fd513ae29d84471ab103ce28088fa812b0b540838b47251e02540798b5515ae17343458b3d1fc22d6c5a786930d221a245918b130a622a0c50284eb1ffe2d72275cad706b62c8c5898531148e2814171930b022206cc27c89b5122a32dc27586810d0617142888b01088a162c23d80fb10c64302275c617269a3d6c7488b73129e1b3a079c6890d162cf45a7833916ba1d8456b85cd1fc22d6c1ad82c701e6238c1d68de081e71a243458b3d169e0ce45ae876115ae17347f08b5b06b60b1c5918b1301e613ac5528cef1fdd13b62fe934d0abe2eac1278b9481e724ac49788f1136a03ca04ad28f05aa025459e8d0905aa025459e928f15ae0b1c5918b130a622d1c5ad835b113e1fec45089af11be23e42768b4f0d3219145ae882f0e9a03ca322c69915ae0b1c298889f135e0d6c171831909f22a922d3c2b903ea465227cc1b3105e4f8c3a685fd1d221a043418b730b8a14b47b1885c89db0b545898ad7058e2c8c29887fb11f2227c46f89af1142025459e8b47020e20d434c8761067203cc5ae44eb819631348c582f081e7270456b835b058e291c5418a0505c6173441793e314b2433c6f086091e0a3e0c1d8826104ae22dc7b24095a51e0b5456b8107012a169c6794095858e2c8c5898531168e291c5418a0516b60d6c44f87fb113a25044ae89af11de23e45e08937012a2d543a7844b24fe20cc3058b9909d6)) (q (ReplayFast.packedGroup 6 0x1e1a74fc69905ae07c42464e9980be07e45ee4e9181d22f7a4cbd171132d3a3634c876b09625164a598d8127ce129c2fd8153291938ee39291449c670b5c8a4914b05fa07e406f80649c571c8c74c4ddb8d320b5c0f8824513121db46dac76b23f1363636980b70d9d3556223917e9a37102423c4d078e3a2e0a67bc66119eb0f0c42e4ce18396083a2d2c5a524b90a9e15387d08c3f187c41c4c798786300a4abc95705be054c8504c0382a20b0403f866103223d224e2c3c1078646420c8c4b90321255e3dc82431dea1a9425c874a92530f0449449519096211c1cc878d1dc124663529178913312e41228078886b0b5432686490c961c748718827200219c43378435056e0f8c15087f0886b1f241e68950871b0b543268649071e192c319838d1f5e10d45868b1d16962cdc5a48b450a621d3ca2789c1137e32dc61b8d49105e2a7c1aa884d83660f9414983de886b0e3c21a884d112725cc58d484d89de14c475086b306ad179607e90cc886b2c9c79c8ea1086913be6368b16871b0b543268649071a464c29b8b42871b0b54325838d05aa192432684ef253a2c7c29bc2b70f4a19cc1f2927d11322242277c2d521c6192c3198531086a300c3458af9138a258a244ce290fdd10d65a08b050d16224a1c6d0e316162bcc58b8b070c66111434589e914ce29141ab8919138214ec65b8d6909de32121a3c2d50c9618cc55c8ab315622b0c1a3838d1eba211c4e08cb712c63a84557438d83d2122455d434785aa192c5618ab903d218cc55b8347157a21f45608d0715750d1e21a8ab1156614c467981c1151d07a616a864b068e2b44555934115922b1456d81e9071a18cc5658ad50f1e211c4e08cb712c62b1c3918d4919622a421c6c1e90e3a438c8008ad283d30b543258adb15922b445658633159e0e340f4861510722b5441e874d0f1e41341d191c109c6137c6e98ac7087646821c6cad1159e1a2c56d8a5b13ba2b2c50f8ad91f12438c56389631aae24dc65b8609123230dc4e08ccf2a02212a1a3c2d50c961924319838d0a6e17941a38ae716962d244bf91c30bfa1d344ab8b430d320cf4a5984b103ee3e9a1a3cce112ae0b54319884d0c96524c4df88f3186e1fdc324864d090631e41a38a6b13da2b84592929d18963cec1ac8a5d1f0a09ec3048e8d065d0d1e319864b2926270465b87f50c92258c67a8725068e403c5774347890618cca4989bf11e630dc4e08cb711d61fdc7c283470d261a444f08a2314be2bac67b80fb10c621ac89d86090c16222267bc7f519ed0d1e4798c370fee1fd4344863318963cec1ac83470bfa1d3419887c7067a52cc367812f0bd612c40fc81f100ca01ec06c82db017603c467bc58f0dba477a67acafd15d22d443918db499c30b54319884d18f2300c5708b2523861d3458f869919431c9481a4c7999ea171c3928e3a92af1c7474f484d85aa192c42686890e4a2f3c8a289e7008e20042d8484d85aa192c58b8b270c662d4c34c82cd0e4a279c6504537871a0b5432586330a6e2c3458e8ae7169614c44268b490c2a484c7068356909b2c3459b82d50c962d2c58e85310c9a19248c98a7713f228ec319897f238617f4304860b0e9a1d3c3ad8885168a2d0ca20833d00f6026483989568a6f0e3416a864b0c66213429b81e90c2a484c7068b5327462c7c29884831e06214229bc2d50c96192432686330a6e2c9c5708b2516364a748e189730e9a2c7c3d284f88a6f0b54325884d0c66173429885370fee1a2c5728b3f168229cc4fa835912fe470c1d08f9b0c12182c4e089bf186e23cc7c28885116a23347b04537909a14c416a864b0c6631e429b4cbfa86e2b9229bc53706ae2bc45af8d8d168131e642682d50c9618cc6018cf3238d213616a864b0c662b7c5838b1716160e8442681e91622374c2228af31d3633d2426c2d50c9a1924457864b162e2b7c3198b15161e31b48e187a50e9a13e21c6c2d50c961924326863313b2295c55c8ab1155a3e04561827b074231e43fb868b0d2610d455d8ddb071a2b0455e8f5d06b225fc8e1884d0eae182430589bf110a23cc4668fb298f30b543258ac3156618cc5588c038a620d5a4a9c85d12a6216238fc1f70e4e1b448a3914508421c7a5e7c1f7228e0a4611682290522083a5c1c6991f29255e5688f03289d254638e88210fd220043ba8f450f050e3e67b8d07071d224e16692588e7f0b6403d453796b22f347c589be89db305c61b89411aaa1fe21abcf0314890706166906e812b07048ef40518b9a02540bf8b13164628145418b4715ae14c432686490c963ddc5ae805106ae13b43458b3d169e3f845ad85351ffe2d5229ac2b70ec21e943f544ed8c962d740288b23168e192c5ae864d0c923ddc298863309da4a0c5aa44ed8a623be449b896316020adc72687a5169d0d5e0bf80950c962b5c5898b230a622d1c31984ed0d161a443498b3d169e376c5ae8aed07420d5c1638a47150628145ad91c312fe3e6c268860b138226fc4718c3711e63e1494c44ed96ba300c576417f812a18cc32686490c9614d43fb817f15962b445648adb243e1a2c3488693159e2b4c276848915aa1e3c42389c1196e258c3228ac689131c7424444ed959e2b4c6ed8ad915b62b2452d89dd143e2b141c68ad50f1e211c4e089bf11c630dc1b08b8314ba346c7df84d12531) (ReplayFast.packedGroup 6 0x51e41cc8fdc9763173430f89f709de12cc0e68b5300e632fc3ff85f51c0e03a45d8836d19c5381e0d985c70d0132fe03989f717c6173430f84ef096607345a98bb105ae329c1b681f305fa07ac7484bb1872e0c6455d49f780e639644fb934d0e4a0ae40fa8cb1173b011c11649f78ffe1ff42fa85f302964c5c4d1881d2335268e7e586cd09b201920e6c0730c3e07344d185cd09de12cc2fe8613269a497c74189f707720edc7d78b9d10061a9c65f4b9d873213bc9f690df0e9a1e346618bb093ef4d347418e751d9a32fa4d1c5cd0c3e073427784b300e62eec6d794ab05ba1a9c4d183b9076e3ebc25b948d0bee2f5c3a6833b0f1a14045d88683036603a41cb82fd11260c645578ab723822ae2449c8931639268e5dd8daf2956091435382dd0b9a13bc25984f72a0a326473a84df0e9a1e341aa836d0cfa2ec42e3839713ee37c44c4c31923610e5e54f8aa310fa2a720e6c0730d323a340778daf0862073425b852d0d0619f472c81b1103a3f2c03241cd9b5e2eec34c948d1f1617da077ce8d0d32185c9a68f5b047a4fb49ff85e9266101ce30f85cd01de01cc0e684ef09660e5c5a98f8716850e5e40087ff0ffa0e5c309934d047a262485183cb27da411c8e289cc931320043fe94ed227203dc2f48748872f2eec2f9931324f232fc0088b9d227a09cc4c441cd80e620043ff87fd01de187c0e68397002e054ca818bbb0bf60f2c309808309790e5e30f80ef00e61ff43ff8801039a34fc2f9931713460e5c00c87fd03e2476c5ed49a38c3e01cc07787fd0ffe20040e68d3f1346265269fc5fd0c264d340eb8e0693471ffc3fe93ad1a7d07360e683cb26b21db49ae41cd9d1a540ca7694ef039a1d04160814b1eb60d0c7d3474193220c5c4d141cd897236bc9a680f727fd01ce077861f0b9a01cc27784b30e824d845a981cd28f2270457e8b39082a4c223a0c5cd09de12cc3a08803100e15442a994ab048a3b8485183cb0e96496c2f88b969dc3154c2a8880305823b8473a85f10f1a0d54a46874d176220bc4d78c0f10920736994923b074607323a0c5cd09de12cc7c88cbf05be2eec40485fd0e823c848e74d0d8e9e455265fd4ab0d4a12e46d78613087227344de903108d52ec65a58b27160a47045a04469997e2b9a0e6c87d15c901ce07781cd269a2ec41e5807310064dfc0f7936880e70734309807301de2ec41e580831a1a17f430f8468976307349a685fd00e6187ca818ecd08d343344ca869b10120b5c70341cd80e603bc5dd91c7100607349c883cb26d207c41cbcae9062e2aea0e6d1c70aa211a44038bbb00e61efc077861f132a07340a585f1072e0d2c11c823f00ca004428e9402872f1544401835517620e5c1a18fd300c63e9a5d8c1f123b251ec89a874d16a62d445d8882e839b17dc81d8353262e08fc0e68011226a12a43c351c780e643349d68bbb132a1a6c69fd4190e4a3f2a039c69900e6185c9a68f5b2a324ffc11e93ed219a12dc2f484b91a7e540c03d87c680e71a645dd8daf00e6471c0a585f11eb652328e3c073100e3a346d784310d3203bc2fb86c925e20f2c121937f174f07b40ee46c98d320d4c1a4c73d174d01ce6d78bbb0d324c4c2fa9279219a32ac1a4876d00e503be30f85cd0102054407787fd0ffe20042fa85fb0bfa184c9a69139262e063c3648fcb09de12cc823936116a62ec44165047a7da08f407b83509f971b4413a86cc81df187c0a885cd208e13bc25980ef145238345a993a317624df441683550bfa2eeca3985f5299a12b4297880700f20d341a881cd07320bec42489c11be2228416291b0976326bc60793a6913305448e3947281df411c040807f0f8e187c0c891d51f9622645d886130c2e4d347c8823d295620dc8f1914901dd22660c8815117764bfc2fa924d1132201c92d83509f97187c8ea81910b9a411c27784b3010201fc3e385c71f9617f45d8934d1f2208f4a55883723c603548e7c355239d3f2e0c7808125fe3f2c33f51cf89de473c5708add15d6372c57251cf906226d46f88317236112ce2598b48a08f16c4411904724b2054404087252392184c9a681f523b2473a92cc1512a06042c0cf867728e617d4a669317095a201c26c807906a6073489a50479d1a06442189046a3ab06440a89503058201e2823c1910d321c945ed904703da4d345dd8078832301fc0408190a39f17ec9c784bd0d361b428e4c15128e617d4a6693171006473a8e3c67f09a6533230fc6151a6a187c8c6837d24ba137c5e586830cfa51cc2e381b4a3772d643a78b40a34b2ae45618ac123aa2ada8d0c06100be1e2a8c5c29f0e952e6e4fa8a3714e62e6a8c3c4e50f0d45fe01f803b0b4145e6107822a9eab2d247aa8b3ea19b1a748c34b97972e0d42310c62118dd428615a822a9f230b747c850998e4a2f3a837ceb12525403e2fd91bb0be9400624d83fd2339213ea5f884e9fdf40ac2fd4fe19afa2f327e9c277072d3f4627184389f671e7430f4f9b8d3236047c585f89f2b1a2c6484f65896e4e2c2fc4e8d9eca3a327c5c14b1eb53a3634c876b09623a349c594b29ecb1dac9a74f61901638927a4cbbb283226527a2c2d110d5213e9d1884e9e43054c40187411e4217ea65ac5311969300e4ab801126be300a79fc72f252513be2778b0c9e4312c48a44f038cc23d2277ac06100be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f2c8b846d997b20042364cd7d108d1ace284850d0df919ee41688310e9e4dc214bc29705361bfa33ac41515ea348c54a466d962e2454593461f847a1d9c3a245ef9d7a03ba2f6c47f0cfd179e04180810795178e11c83508b6b073463d8bd10dfd142e5cb91e28a07105457a438d807a00fc381437788be2dfa1a2c013002245fa16acf4115f907363818f250df9064628385030df9042e37f850b0e0503be1c6880b1d2e0e3432582d5101635cc1e183c101de2f1c65e935f270d03be1c6864b05aa187c077880b10b21e346b983c320d616d45f1810b0322141c2808dfd0c264d340f9914a83230f0c1e088b926be24a40098fc5001e464c8cf929d00361d3c8e0410b8c9621643c683770f6e4d84698819081df0e3432582d5101635cc08580ef178e1c741bb85c71bf5042e1c68be5039903be1c6864b05aa187c6b983c3101641ac42c85e30b8e0ddc3db85070a0237f49a6810b100e15449c585e719fa07bc11c913501de0d42085c5fb02a60d14085880886ef0f0c1e083768bc7202c5ea45e189fa1a122b2c72f22dd14de22289d689f310d427b44b38f1a29a221ac0630c2649e21c6cc7300e50d1e5ac8de3168107a61cb8aa680e73a84039417f972e20dc16e807a82171a6c34e807c81df3bd47e94073903201cc085817f05aa07a407786490c9a10d41c6921f0a6e2b4a085c073021633cc023872b068d0e3e29186490fe20af41ec934d0d050dde6a2911286931cac36c8cb1008d0d1e78090e0856b0d5411fce871095089e40087fd048632620c8cadf15ce2b8456e91c115c9042e039872b1962011c08586330c9219340c882b5104e08ac337829f0fe107ee13a81fa8323464494e88b9115e464c95383a31c31042e039872b1962011c085807f056a0644115822d25e2081c0f9950300f64d34a0c419180e6042c15a807f0e5632c4023834900e6042c3958cb1008e44a441082b50e5620040c884f91122075c0a580651fa625d20ebc7ff227217d20c8c07f01060a6c79283530696089c0a58342821701cc3958cb10322042c16b8e250ffe209c0eb83cb2a06350c0f981eb269a50644ad89ad1356264c4be83770d1614c464841d7810205442fa934d0cea0aec7ce410b80e61cac65880472252042c1e583470a4608fc30b934d057635fc13582751fa6089c6d1834a821701cc395808102a2042c0c781d70f920e3c25986830fd21fc4138934c896714a433a94cc871f054439591291132207c30b934d10020aec3f5826b1fa60d420ebc07302a2020439581d70ffe17d48af82bb1f3a0df633a882683af3894039410b82a202043958cb12252540c8ea810b0f92067c0d2903d103e19dc33d89d1299a13643f4419180e6064432686490e3a32c40238347056a075c1a4d2f10455075e03981910e3a32c4023864d0c920d1c15a8c8d0692052c410880106a60a5c115419180e61c740c881d70106148c1e5837d047e185c9a687831afe099413792b7104108fe34194d1036a17d40b8896883af01cc0c881d6846b2eec11f8235283201ea1bbd14906ee14a4875437d8e3a32c20ebc1d70e3a32c40238347056a32341a48617029610121a4c2b50e3a1e0c03284f903ea3c941134347a3220c7488941d79a0e1d8498b951319fa10c4294867d0b8e37f20c8c71d010201fc0a88777103e06448e487c90c2e19d43c187e88323341c0c891d5262e33f497f4073903201cc0bf81e901de075c1c6838f05632b3c5688adb15aa21f456c41d7903205fc07785a5039b011c84c40ef868e2aaa039c0730c9219340e683490cda184c30a934d05623ebc07785a503ae3a3a158c2b108790d2603986490c9a073431985cd231a0d247d784ef076e2a3425986c9112614c41be83971a9224dc4af898886fb32c40d985c722b208841f14349839a01cc1a48565151a0df22b2c64d0c9215922d2c72519610df63928cb11d1d0d260e680731cb23a3492f86990ffe20047cd93170bde0d241a841cd80e6193432486330b9a07342fe85e30c2a0df47d784ef09661b247f086b306aa0b5c5cb437d839a18549a680730c2e178469f83418d3208f47ad8748839b01cc31981cd0bda2d4c1a088930b4a213a1a0c0730bda1924235864d107a20e41be837924ba13648b88a3501da3a3c2e38be30ffa1ffc77785f906760d043df8995002253144138221025117b60e680730c9a192431985cd1f663ebc277824309661b2435982d70e821ff42f6914923f2452c13a8fe28bdb0b5c03184b12a2a1d2c3a690a31cf217b23a0c0730c6607347d985cd09de12cc36488930a622f344e08cb71a922f8c1cb46c996962c9c79c8b0516b22d0468f91651bc51ace2778bcd112627044df85311be230dc8d882c511421acc5738b37170a2d122d2c9c1196e16920e6c0730c6607345a9898f179916965878de1168507360e688010ffe1ff42d280730c9a18cc7468f9b262e17bc36483cb26b22e5c3a68355229217b49d58af08bdb2f344e089bf196e30dc4178b25162a3dac5a441cd80e619343198be3039a2c3c5a994b1138232dc5a68b1f0a623d8ca2f41cd9d1a073416b8ddb29de32ac9bf83ca8b4b169441e41cd839a32ac7c88f9b05be12e43a041cd8aa2154c2f685eb0e822f5c85182c080e7173430f8073039a27dc277936116a612cc5d885fd0c26497c41689af181e) (q (ReplayFast.packedGroup 6 0x2fc65f88d7099271e4c6494d43859a3cc2670cce1232934fe5a68dcf167134c609e8334917f052c45f4ba387760dcc42e883b100250e45d1918c9a4700dc01990bb145d341e704886301f6439267ec037006642345174cc5a6be4aba65fcb01082a2cf2643c0171d51300e1ac929a92fb1a5c8ff462180fe25f403d42939b420a4a1e4c8c103c90a4e3d782cb180623ec14987eb0c420f22601c7af10bd2ef634b9262972b11943834b8ba1ea4eea427c00f0022213a542cdcb15b91796298899f133a25046598693089a179479a49159e762b223bbc3dd07c6497c93e827702e20e5239fc0f707c11afe1668d588a2f1c6c6484155907a145c41c40b3816605543258a0e83170eec83284f682ab192c0598c250b6e0554056889a82ab1ddc3258c2501663f1c35f85450c222e2c6d7815522c61cfc20489150c96184405985b7184a062c34049159d62004401f90f52895055603f87b902aa01ec3538914938b03dc91f49ad967e321c5a449a3810212dc8db415580fe255c0aa4975a4362d8455f491580c2017c4e6878b09725112430c72724d91f8e18d94ce8eef02cc2a286110c9616dc2f9873f198a147c33e473fa3ca02ca362c2db05f9197e603819510c113ae1e0897487db1ff442e41ef88aa101a073c6a10d4601ea059c0e709d61e840f780b30c96458c2a28611184a413c5c58daf0fc621641f68f770ffa4ef43b08e628cb70ef43dc885e89d7192c073854503de413c3088b8b0a5a13ac03f8f0c89d7039c325854503de413c3088b8b0a5a458c05986bf16b630940978daf15ae3ddc3dc84eb0d32398c3a68f5b1d923c9c57644eb8a8a039c308864b1b5e07bc9de83ec83df02cc073916312ae13ac0a7cc791eed02ce32580e70166458c2a28611184a2e2c6d785f30962053c3d082cb0fc621643fe81ef0eee1d84731865a83df187c93d414f81ce192c3088daf184a02cc2a2865f03de1b14083814f0c221b142a280e70c9617cc2588daf171630946f789150f721cfa48ac54501ce18445c5864b0be612c42968f0c8e7f1a647318f5b0d96052439f92568d8b039c2a2864b0be612c493d94ef0eda35820f7c65f01ce192c3088daf184a02cc2a28915020e1b140a7d15f029e1db40f780788d8b192c48a80e70a8a18445c58c25270a226c2dd86c50f7226b2362c5450c9618442f98915184a4e1444d85bb0cbe1afc0738b8b096214b46d786c5134626b67c083272225268e40d899f186e1a642968e630e9a3d6c7938edd1d091b1634c8aa7233e398c7ad8f270d89265618d8f808cbf151407386111716192c2f984b10a5a197c03f8c791e1926465638acf1b622b2a32fc5450c96039c30885f309622e2c32f877729de0eec4a5c31f1389197e32585450c22245432f80e6922b039c32586111b5e15145c58c03063626423f1cdaf0be617d425881451c5250823bbc5450cbf36bc9de8dee8cb72e5436744eb8f6e12dc5eb89ac89ab15147da42958d2213aa11acae51d922b3a0decae716923b2456840e7a2c62d3c3bb85450c9618442f98c250166458c07382cb1f5606f411a87ad286a384c7868def0a521f8c0a283bf00ca0f841bf865e846b151430885f307da217c1c78cc4837b3eac1dd815302a2217c842865a81cf192c3bb85450c2217cc61280b3037a039c9c2948b1bde1354a1a927d19c62162073c5450c2217cc61283bb02a6419442f94570a0e1f0c2b9857b046a0a542dd834b06da039a3bbd16305ca2d3a360c2bb03e608b232fc94b0a8a17d442f87ad1c2637bc0a2857483df1a740f786ce8cb71eb499045df81c60c0a2ccc31f15cd15d61ef92f707c5145e71e8ffa8667412c41e424d950a206a059c5df0166093432d83330c22335c34f88110a8a2e2c2fa8599032a19842da43338166177c32d8cd7049a3f7c4088545277a1844a058c250b4606642ba424d8f621a7c32d8777049a2ef437540b38bbe196c40885452816309491680b30326118c2308517007e0ccc9af86c08bbf15142ef86110c9630945c58daf19ae06542328c7b21e9177e40885450c96177c32f8da10c221afc2f98697032233143668ef51345197e325865f1022151430885f31f76166442e46e98d421a8c03c45df8e1e177a362c31d15dd198636280b68bbf192c40885df0f4e21622efd1630cc2186c2fe85de8cc3192c32f85450be617d4330881113ee216442e86e9032a003c48a466180fe380a32fc811132a1a7c3d889570cbe093466b83c3231d197e408865f0cc2463a1bbc6a106ee004a4cac64b0eee15143088c250be62eec0a89029122b42144088995122a08243dd90949933069c1ed44bd84164afa199c333097a403c03091b29923082c3804c4981ba40a2133c2d71b120dd41338350988f0ffc5184bd988ca1bf25e3c5c117a926b62a2865f0f6e12dc12685fb0d4a363a4c8c9571e0626447c0815313592ec634c8f6c96ff035c2bc4a8d9f761d1c361cfbb0d861d2a51ac74d255500260048e60864b151430d8325107a0024877857a93ef197c63f49d1877a2932073d0fd01cd26b632f8c4693271ed4891498f88ca07324c4c19107fe07324bec551097246da4b4c7b50e9524a601f803d00f60e34380869f0f89245600c801108ca1ef476c489998922ada427ceb1007e43d44ca4837878229323bbc3c124111c463888dfe8e83) (ReplayFast.packedGroup 6 0x22be10582b30455224e10887028fc30b6c9e0479da2f21df6041807f056608ac63d83da8dbb0114762849d093606b426d864ba4fa4b14032462191262c9a2f2c1df1e5a1a2435c44eb8a021434342443581ca1704922812c880b14cc59a43c5907620e41a2c62920990d0e2cd810506890ce680880ee85971a645a9429385ae0bf48a580e504ea01920ebc1b904fe096410288d90555075640686970e16042c5de41bd83aa2004403880502161bfc3da87351f1a00420a7c175188504d630a88dc80b7016c57e4107962e26645a040b3997e2c4a054c0a9016617ba054c64b03ae04d408380a90c96075c4a58343016606f40a78051157e1ffc8278b730cb622bc7bb41078152192c0eb894b068602cc0de8d73029e014455f8ad7059a2d6c08388010ffe1ff45898b230a622d1c576839b228a2cf434587fb114223e44da8c02837b02a432581d712960d0c59180b31626254c42c885d15da1ee43d08f77078622fc56b810700a22d6c0de8abe846b0c7455241bd82fa0d645aa878d046a2cf472b81bc846b46ac34c9034837b2d1c5aa8a83148e281459e874f0ef9053e05481d712ae053a054c1d70c9602a409ac0830f6e1b7412388588153075c054864b12960d0c05981350cb606f43d082cb28ce216450883bb0ffa0ce45f841bd8c96196c1c78c7914820efc3ff904f115e511a09ac1d7015204d4325894b0526041c27580b316e21e8442c88fb10be1ff440083390316457c9a692f318f60f142fa829926b204bc0a4874d0c4206f40ee881b03be267c4af8be70469062e3b38a130fd504d60eb84eb1ecd02a60eb80b309d6192c4a5834303161f8405484050ffe413c32d84350bca1e34429879d026a22bc7b7881b19fa49943c689a51b823fa44ce8cb311ce2f044cf8c37182e05f462b8d071a5922be0d594f0826b004c007801123264a744a388fd005e14c4166881b133e26944ce8c3711e625045e088e719663f0469680290d221a4c46688631a0e01b41d581348f3b075c05984eb080a1794429864b1296062c1a180a90cb61ffc82788af035653c472f45e58fc210d432580b31296062c27583430152196c42f8a1107323f7c457800f0022464c94e894711fa00bc29882cd1036267c4ce8c371282239c69686910d26218c07d9197211910d632580b31296062c27583430152196c20287ff243e0efc21a44058166192c4a5818b09d60d0c3ce80a90fc2216442e894f0bca29043c683991fbe1014298921f001e00448c9881b128e23f401782cd133e26944ce889f186e23cc5e088e719661a443498fc11a5a00a44668d0710c601b409ac13504662e4a3f0c64b12960d0c3ce84eb15de41fc42e885f0ffe1ee48cf843583561f848af43438c96152c4098e6f06860d140cc819508691e76275818b079e192c4a580b3015110d663a88ff0bf616ac24c418b8c960a4c0c583bb28c210d2275c64b1ae613ac42e88bf0f3a3f648c8494b902237da3cec3cf0c9618546b984eb10ba1e741e288bf8c2a328c76d92fe8f3b1e7491788408f87147c74446dd896e1edc3258bd727164d742fd951f1b1d0e3e00991e881533d9c18f8ae1158a297c56f8a2313c22b9c29882cd1036267c4ce89a9186e25044738cb31f8234b401486910d26218c07d908d0152439436e433b8e1e40d2149c95718f2518a0ebcb4f0c96075c149833b211e36ca19dc1d70c960a4c4fb810709d20cec0598b0f163e2b4c5a182e5071e0b342988a7b147e27f45a6881b133e26744d48c371282239c6968fc100521a44349886301f6423405486dd8dba4ba418a438f8f5a0e3c42f429385264eec1728a41077e06ac508881118b21f0a35ec3191555179694e8a4115c110164578a4115bd075e149864b03ae10142a588131cde36cc1a28bd127ea141c47f85af1fdd10160eb82930c9602cc9dd831f15d20eec832885d10be540c3fe87ff0a0e10142f9836f0bfa0d2c4b28239081240c2202c64b080900a63aa802886770cec5a84405a69a17cc45f85f483af192c1e1815119ee075c3ff86bc867733146b982930c96101419d901513fe4eea19dc64b1ae621745d1894b0c9635cc42e86151946141c99f833b1a69101666286150526192c4fb85e5001e34d488485f717961012662c64b1ae6217430a819525fe2f2ca6645e58c9627dc6b9885d0c2a0a4c67b93a9198913ae3258ca31ae60a8442e42938c960d0c1498b4e868739bc1508db28527192c1498b4d1f560b92149c293068602cc3258da104f60b941de885f0f1a2c3c4fe8a3f14f62b4c58f8b43059a14c440d899f134a26742f28c3711e625045e088e719663f046968693119a341c11983ab23e10d0e5a7864b0782217c14d885d10020d2c3ff8e6f01660d0c92f836d0c2617cc269867d1dae17146a843438526192c1e0885f053621744008353069605ac1aa87af1052206c4cf8c37105e1d349b08d6109d60d0c0f8934d1e910a4e6be829316a1368640887bd10b10a4e3258ca305261ef480a4d7d8c960f0442e8b511ae71ffc325902e9ae30c7c5704d618ffa3632275c27309d535660d383e29a930ffc2324d459206162a532cb151622373c58549a38d2e1c2437e400d820a00321a2c00f0689091e25b87fd0ffe29943a589a3002a091a696cfc1297a44ea683c2cd1cfa35546968d0710c6080c1d480fb0629))) (q (q (ReplayFast.packedGroup 6 0x1c045bc870f061e256a005c8b911be3ddc8c9800b14e22e8649a8092801722e48c988df1eee210c0098011001e00e4758800b103626944ce8bc1181e32cc5d08c23071d2e868678445128e23f4017878f1af23aac6aa8641132d276e0098011001e00e4758822a88db2e84236499b909e4a9a46fc011001e004c67b8f8111be266c9dd90f10789237e41489db11be31f40098011001e00e483787250e3252aa67bc8df2655276e46f91911b7e171c889832313b53386392876906f63f3a4edcdbf0b8622e42e391130022004c00785b9135631cc94e80a914e214e440589db1f012e2e5c5919293b731cc94e80f90022003c0098c7d003600e462090992326256c3458445082a349c7cf89371276257c5e091af0f9a32b246fc9db1b7e276c41389db11be208a662d0c70c6e3c3a46fcc730022003c0098c7d0072203446f8cc511721c8c5ec8fae998b464c9538c73253a0044007801318fa006c6628ca312aa0c945bf94aa994714e46514cc5a32631cc94e8011001e004c63e801b135603bc2988cc493b733dc4ed92a70e3233824edcc73253a0044009800f0b7226ac29885c31172171c8898c7d0036251c47e802f015229c44279193088a349c49b8c1727763f648cf8601215a24b46a080c10816276a67bcd1718fa004c008800f254e3384406892899c331cc94e80110026003c2dc89ab0a62170c45c8c7d0036464c0778cc594e2328e31b8d62909f004c4274c7d98fa33cc8894c7d98fa0c748c84c878b72209a63eceb100260044007803918f31cac6114c75a5c64ab2623c6250aed302e3868700861f03ec1878dc298071db48fb4bf193362f667ec93ba932f03ec5e1899693b730dc60b8531105a20c43ab802b111244544ed886a932f1b9437187931e4525e626d84e10d051e762dd8f688db316cc022810502061e7401f403b820a040c36c803a8b2b20542ca819b0399242e7a888468ebb26c479e8bfa883b2004a0743e981ee05e435284e107f24cd4032433d8a8e109c2bd80f70da50b9e19e8996813f29bc0548a8a800730dc60b8533215e20b42ae826302c2133c442886f00aa22a448589790eba000c06782e7083a2502001c003013e0fa23aecc170a66157426784150eb92f46001809d2352405c278c4f109452e8e2718c1e96ff1984901489b8b72226a374d181126d039e62380e703222f62073c6a30dd2039c03e924e94272fe42264a118c6e1132505cf390152237247fc3510696065485148dd91ba23fc5834483a07e120ca1249fba15a15844fbcb03082a2cfa4d4c601198526663008b0e92db0e8c57148dd91fe394246cc53914412136577860115bd1f864168831098a057492947bf970e509442445e385ba178a28dd43d00c9125e2e0854916fd12163a88a0a88db20f43b88e2c888710fc2218b7a88332224a298ea3000a106222bcbe70fa22ecc12c945286f720ec41c837b1c591076839875c87fb3d3c8c5429d84e60f920c4c805100e101a080c5c50201045e40d8c0b190904260228ce104550406080804519e1040602285c5020211b4393872f12a612140c48103020a26641fe838311b200ec229854d08ae39940848ced05f61ff408b81f3043a01941ed841d053a237424b44578b8a0404242899907fa040c46c803b08a60e0c082804508ae21348104457810613fc1078497038a107403243fd8fc2146c14ec485020a040c080846d0e5e254c2e2899902ae01143df89a908ae0acc14e8223038a07ac032803b083a12bc22983fd080d115e81083cd08ae0db416b8351047a0914032803b083a25b24d4c1050206153401d81eb1e6e329c1e647bf877a44b4810451b8fc217142368101090a1c9c0c4810502061cb40228781135200ec28d81eb26da3e641c88f3720421efc33191ee8f7f1efc89749a98b8a26642428189020211b439789530e4e011400c84530a9a0ff446e8497083a49f403281f3038a4ff4107499981be25960d68ec491bb4db420384d309f612fa1fec4850a9a114c08285c5008a1ff440283fd190e125c27f8c7b038a149496a47e1890a041408185c5008a1f8428d8453092e14942e288dd1d8a06b432548dd81be045c45f451ba93e00ec0f58f372042115c24b851b27a91f862428105020604042e280450fc2045c0d688dd2042192c20e803b03d63cda46ec08311ba006420e820f12af071403248dda93e491a3f0c485031211b43938f99020a17140228ec501be22fc20e89cb03d63cdc810864f11b912162e284851a42038c92481a70af227ec08784e10fc112162e28045090a06cc8ac49538152002a242c46d0b8a01140d3819b1d8a037c4a9848523dd254e0cc88bf12a6272c20e8525092d254e0cc88bf03361c9c00c88dc91ff14cc2988b1891bb149424b8cc70cfd23660f582d90dbb0e0c17d446d8202171402286dd010204140d384031a42236400c846c91b3171436e81a71d8a037c0828101008a0204822829103e6149403246dd8b8a1b740d98ec48dbb04042e2804501c6035406f81170f3a272c36e849b08a6043a3cec01903d6451c66e8011021e115c8ce46dd9396107493e806505721e72080c5c5008a1c6c96988af0202408422c86dd093a126c07180d513961404210900118fa043a080c71b008a4b4c2e281010332069c03c8ec508aa037c24e849b09b622fe93e907d00c9) (ReplayFast.packedGroup 6 0x1b0c38187b304223c940d1817b032a0f6a376c62d172a1c3c38a92350d3e488c3c589d309c61ecc376857b00162854403854705fe07ac03c4b958e1e1c6c38a92350d3e020c3da820b1846488c3c584e30af61ffc2a385431729308e91a869f00ae1dbc7178ced19c6201c3838ff90af5274e3878715246a1a7c911878b2236138c17f857b03d61ffc2a4854713a5302e030904d19112fd60a285f897e31d9429487e897b3497c1dc83e097232c4c3008b308f531eac3d4800a971f1a0c340852b0b952e2e31b8b3294e3307c1ef430f9c6e14e431b90bd218e25641878b78898b23d44a289b506620cbc2ea8833038e0fcc26282571dfd283e5ad86c916b9276e1668aca805f1714022802e935714cc8dc499ba17a2fe486349978c6e32e485e46d988a61b624cac0450e4e07dc8a29147179e33ec40082db08420e324adc0a912b61d143a1921700c6483a4adc0a90ed61db490792170e950c16925830492b3211c146884a92ab233c43381391ef5251e3938c8e926314e46164929901623f6520894f1173002c32a91a6909f14cc6ec47c18ffe4224071949924491bae34c87690ce320e436684e1199118be41e862b1d5d186e271857289f3105454a44f796122c444ea878f1989131e0728b8c84d70de441e84c704d613d630d85ee898f0de441d883d09ca0b5c00a84c71d5e019481b80ad248109ae1bc883b107a139416b90f904d60194263c17705f911b619f83ca886f2a7454b8f7d15210e3e18e8a94830b0e2441d403f992a1e6427a86e480731c3c34b8702802711b41bd400b91be3ddc0059462801f07dc17f400b80260044007800b253a06141c78039254e4834409917f11f61e849dd40398022004c007800b253a00e49cc85a3135600fc45c88df1eee10dc8c98185071e0afc4a388fd1036267c4af8c1713b6254c3908a7112b614cc3458865082a25045f4831b04c21574a0f82cf0bfe514a01cc185071e0afc0098011001e00e475884c71f8a1c8411544c780164a743238a71108606141c7803f1172237c7bb80130022003c26385af0b4619c488989ab082a14cca2d8f811852354c62c44c791be3ddc0098011001e00e48108cf109ed10de0c2838f0022004c00780391d624b820c2c00b253a00fc45c88df1eee004c008800f0f9606148c98815086e210c40d90f3125226743878c0f12b630fc40a87cb11be3ddc0098011001e4e64375917f0b461f14297854b13563f6453884152196467a21bc1851336464a0c2c8df1eee002c94e80130022003c21b920d030910de005929d11be3ddc0098011001e35e43198185a73216bc27b403f91be3ddc0088013001e00fc01c90211d6216ac2cf87c10c6648345fb9193005e35e400d402f8a561cb424e400b91be3ddc00592a7030a00bc4ca441997ea14e468f84451b5618e44cb402f8022003c009801b015229c429c8eb111be3ddc4a3803911fa00bc17190fb233e206c4d2899d178232cc27c82a5086e08a4427919317ea106439388b91a3e11146d58639132e0c4634883108833464c8cf88df1eee004400780130036206c4d28dc1133e30dc4af894711fa256c83487311262373c62f882f0fae11bc26381650c02097c20c443791be3ddc40d899f12be0044009800f007e3ac40ef81f7086e256a27cc00f0026004487d919f11be3ddc40d899f12be00fc01c8eb11bce088c4ad81df086f317c5c54185a0423ac446f8f77002600440078039057e06147c08223086e13de1909112886f06cc83a82f90245061646f831b1eed002e0098011001e2fc4005846f1086237c7bb80110026003c01f80391d6220a440d899d181e13dc27c81850e361c044aa878d108e18cc320863f0c5e1f1415f852b21ce283c3f984e3086d18be0098011001e256c46f8f771036267460789a51b8200fc4a3802f1d6231f400d90691b9e1f3c3e884c900860a045c744f9807252ac15f872d045513de46f8f771036267460793bb09ee13e4867919289f3002c39388df1eee206c4ce8c0f09ee464c27c8a710c6e211c6bc878d23e60e3a27cd1930e4e237c7bb881b134a37044cf8c3708de210c0098011001e251c47e8fc71356276c15282bf0572006c3e3878f00521f5468087d1008601943ab892702b22e6227bc69900161c9c46f8f771036267460780110026003c01f8eb1030a302c317870312aa1e343ff8849108e2e1c1cc863309f22562005c0110026003c01f8eb11172002c0c289551846267c4d2899d12be30dc6e08c0f17b2467c27b86330c8218fc5c8870f0d2e1c04381878d0ffe20044248b870732256427c93ba972330dc60b895f0022004c007803f1d622e4463e93ba97230f3c46f8f7720d220bc0098011001e256c00d8dcf02ca251c017917716f238244a188d51722183402985151f512e4646f8f7720d220bc0098011001e256c00d8dcf02ca14c44968b9098fb1c548744b9180260044007895b128e23f4017801b20d245dc4178b911e8113de46f8f77181e003c008801312aa00fc4a388fd005e3ac4423884b0f1a0a341cc93bb20521c0488587150e1e200400d895b20d2291471b915d1b9e20bc4ac8b7902ca13dc4a184c10c1a2e6412f8f409847237c40d8f76830b18dc29c88df1eee0044009800f007e251c47e802f1d62206c4cf899d181e32cc62e90bd108e431c0c2878d051a)) (q (ReplayFast.packedGroup 6 0x267c60b90ad0b0d00f609180d500f6040406c830f1eb63f4434f82190f66084ca4a8707041200f425a818905f5086609180d5017a01ec08080d9061e3d6c7e8869f0e9a0d3c10994950dfa1c1c38c820b0412086401e856d00160cfc4de839907720efc2d788dd0a3617742c986c594ce28ac4f48b1116262c2456480911035164e46e851b0f8a206c66d86ed0c02161e7118b288a372d6c58a89f719b5084e13a81eb04261e2c03c87ff09b2101a1a7c12301aa01ec08080d9061e3d6c7e8869f0e9a1e3439a87b10f6a002c1a787ff1002101c17d81eb00f10d3e34f834f05f6201c0c493da869f069c06a81010d3e077c0f582f700f2202448c852f069e0f6c1cc85871962146a2c3c39903be1c6428dc51b0d850d3e10e889283470ee41a541938f661ed4005412383660364187864b09b20c0c0ef8f5b246a488c671807b02023f4434f874d0b0e0acc10e821104361bfc381810b024604b43c687b10e6e10ec00580f11e9a164c0cc8193069e407c46e86c30a36177473987c51036423467e81a28b0f1b142c342138dfa084c38347c596aa2cf45c88df91601161e1ed90830202161c17e46fba42e0a64379c3b900151b0e5ad8b03167e2c5440d8bc51e81161e03c83990d3e0b5ca508189242e4ac43a588dd0f1a1bbc3d88cb10b0e146c5998b5f0c6e2c9228dc5dd0a3621222c3c4a50b0e17765ae8b35162e041c8654587908e146e66189c119a62e42252cb5b1aee2d7a187c06100be0e0406f8ff50f1503661c180d9094a146c3b78b8d0ee206b460580df25aa0c0c84182d705b601e41f283df0566087410d89ef061d12961c182bf094915b610582171932002a28dc0d90706325c27282f502ee3fd471e42f580ca0ae483a40d98706036417a92351c5a325a17ac07b252a325a06cc2db19da0bec06c827505ea0192263c5530aa201e21c6c19d1c210c3e34f800b13124182149c697228901f671e80af0f0901ee03e813509ca325c03d40c58a72265a03dc07d026a138c272838d1b6e13643a6807b06aa0db4187820903d61a8c17f904903ba12fc3c08737018a131c3ff85450a861bfc38d804704460f5486c8292898f03145d794231012205414944bf8e2a0afc112438d81ba15242bd430f80f60db41aa807d026a138c6db84e509b201e4350854703de101c4e992b101c60be40238ebd061e1c544f5430f8e9a1e045d7942305272e5440d899f133a30dc6078cb3105e28245438a4b16ae2cfc5998b2516be504c4ef830e80f701f409a84e309b20bf417d80dd03d601e43508547080e0a4c379880880f301e403d429380fa1a842a38bd300fa151c09a84e31b6e415426c86a103de139417e80dd05f607ac20392b1008e22bc22f800b29c21e045d7817d08760f9c0ef84c10e9a202437d86f728da08ac3a582a522060ee4630812f05262f245ae429385262a0c5238b5516022a945988b2301f218dc29c90c7198a2d9449b879710e224f449185dc8527206c4d2899d1b82303c6598293071a12fc3e8910d165d12fe4228e9511b2161a149c99d181e0a4c58d90bd16510a4e69b87f505260e361908a98852732cc60790bd1442162a0d1ca6b13da30fc59241359dbe49f428d407d900a200416c82db00fa0e3414981350346109c27190530c96038c17b86c2834704d403e829310020b6c16c8805071a201c6db8781057e068c26c84e503de15ec07182f71739068e09a807d052636dc3c082bf20a6200416d82d9100a0e34403927d0c96019407186c1008e07bc6118988826b01f4149880105b60b64402838d100e30ec09a8db71c7a0bd43c2864b04ea038c0d142f589ca325a0d1c785057208b41128047041611540f786fd03221f1405484be826b109c2718e3d0f0a192c13a80e30d8501f638a871b0e1e01f42718135034638f432580e32266325a0d1c4c7034504d638d870f09c610cc38a87812232021c0d186f101c6011c0e2407d8e1e1c6c38a82db05b220044038805026a018c26c84e50af6038c17b8047192e1e04161818927b601ee03e807b00150b0e38787150f021bd437782230566446a09ac70f0e361c5416d82d705b249f416187811c7a1e1417a864b0572038c02381c50dea1bc40c4856d191204d425f4c89a6e60f722b6c801100e201405484bf1d262162161d27d0e321c6c38a82db05ae0b64400874d034603940718b8d00ca011c15c81c503fa082c37a803d137a062425a800b0ada290440385730b460b0a611c3e5031e1dda161c2d7058606ac1ed8399172a206c4ce8c0f11ce308c5178a6b13da2c945938c3f95962c840488b189847308c55480f90629308e85e8a2123be2b325cacb5d154a2cc456b8b230c6e14e47458a448adb17f42b681ab14820f6c1cc819d1b721bb440d8b5b16622b5c5918b5d150320b431b8a808ddb267c4ce8c37181e20b49288b248527068c17b82d91002201c0728b8d01c6037434f838d0d860a4c03282b9045a011c22a81ef0e6a1bf2361c4e3083e01940238cde8527200434f8993100e018c26c911b080e07bc37c80470451068e34f86ed0d86274c4008993034648f414949d385fa4f0407b84e30af51b0e3ff88070a92151c17f81eb07190a4e91a93cb27821e2c3cf911a83471bb491a869f0ed22e3402b876f1c5e33b41818ce321060a4c40382db05ea440c2bd841f07ee) (ReplayFast.packedGroup 6 0x2d1459d868b1d362bfc2e088231aea18b40048b21274649bc597875112610c4e18987c117c50c4e5ab8e4316b2084c5a28b3b0d163a6c57f85c1157a0b1477e87ff101e2c8422281b318ea2cbc31b85391de2250449b896b0b1e0c4c3e24c759bea1844901931318e9021e05b8087221d384e043910f0e8538461078f3e9c0701fc4f54dff8746427a6afc80d1abd040e081928c9bfb06742da4df79bea1cac64385ee9beb17bc2dc87410f02480c05b88269bdf17bc6f3c5b92021378e7b986ba9bc320146fa90289bb717048084dd9952e0c8c5584741864a17ba27ac46114610c9670584f50bde002441e85c124ba1d041924c7f9dee31fc6d083c3001537562d68b189b870c5c5754db39dc62cb26d1c7251aa1363e2348aee83d307a45544d7d8eae0d8c82d4d778d1640b26b9ca9b152a40b454e4d618cc61eb46d94d538f6e1ee40054d518d3a4b1a5fbc20917ed351616388bc9a6b11146ea8d1e86fb1cac1be46298c52307a681cb270a722cd23bcce73162d19c670689408a6f14e429b437d99620df43b186710ef220f4637838721551dee05d80788ce30df43bd87630ce2340a699c3bf07c134865688ac71a322b2268bcadb058e2b0a202c405162d34569cf88a086fb20e43148839107605e4032826f06fa1fca67bcb1d0c6e2caa3b9d01b165119c638e86710ffa2082338c7730e3a19c2678c4e504ea38a43c1878899db0adc66fc3bd07c5246627280f7123133260d985c50d0d070e349894103861b8a27cc4f9152d308e16c8c229973141c8884c9983420f4a644cfd91671310e34b81f7067608b413881f720e130fe16c82db00f10e263bf83890716310c71688388eff20ec41e877f1c59076632a81d89877171c7794c278ffa200471d4c2385ae0b6c91083f900f1123e3928bcf17aa1b44247804683b3195c005417f82fe2e5c0ec82df85be01e2605cd4511792ec600c86a31e1516f62de8bb08acf07b4368856710492f4e3d187a500152f160988f8c9777401c4164bb98f2253e43e74baf8d161a3c1024bad95462c845cec0f913351f7655a8aad15862acc55886370c02475a3ecc31715c51cde16b835083f71e843cf87610f4a1e8c0058b9d031e06543ee87d90e6e0f941e386ef06a2083c16b81fb04492e760c7819d172b03dc3ed4b6b900628963a285070e9126863d989a094431d143a584d9097517262e48cba8a9f153c2a68078909f0674005475d81c205e42bb4751858a2af2399d1af0ea2128a21bc1c30d1617fc301845720ce10dc35c4457a4fe1d4c22b443783860b14a2941858e321cac3928185068b484c1a2862e830b16e42e38b39086e38b43158389015e061221bce0d0afe16e407788dd0b8e20741358b6b0eba20e464b883d0e9a38f4826843720b2137c3418633161e105439986b48ebb2c3c706857f11ba20a46ad83830eba27c45378b2f165642741eb475d890638342bf8b95274628843ae884f14492e5656d8b4b16b20b3484e893096d715fc46e807d15ed288631b93a313e229bc5848b2f15ee2cac1eb8b2880fb2a541358ac7038218dc582831d15ba0f1464b8929070618a403e49ff95fe2c0c57c887d15f527be57f8e1b167527ae1a8834b032a0f2a4efc78f2219274e3758b52932f0f0c1e0800a931319940054919869a50e40b6806491b316e41a785771ed2224e06d807890eb36bc5dd80788f8b21f49998c848e07322c5f746fb8a6642b42ae892d019203047f546f98aa2309a377c2451a291bb63cd83af10911b163488f148d870efc1de800a8bbb1ffc4ff442d8a92151c03c8803085a21822cad14116b5164e005820d24ce1ed415145878ca642d22b6c6a108c2146ea04864f06ed10062198b6b00f10dde97c859528110d3e9129290831b063433f42c381ca189c2bb41cd8d660732149c70f052502c640380b084a7534c5ac41898312084e38c8cb0831300f493e84d906da03dc1aa807b020203641878f5b0e9a084ca5081888433445c4fa41898e9a062410c82c304a620bca1189b50a5e24bc43a8561103602ca161cb5b167e27dc28d881b0fea2ee210cc74d031202f41298b5b16062cfc40d899f12be0862129c74d031220bc4da8df110ea206c59e8b0104333d040ef82fe84270db493e84c106aa040417182130042062410c881b133e26944af8c3711e637044178a8714962d5c5818b3f166627dc56c88651e8214cca0f87f70d1a1a3ca29825304b20cbc19a87d10fae04dc09c828d0a262dea10ccb5b166214cc3e2421386aa040410981890a662cc40168b3284270b0c28d802d16250626589802d1629048e85686011a6500f609180d5007a48ac03c403d807a048c05e807b020203641878f5b1fa21a7c3a6846108020ffc109827505ee488c5d78219175a20343a581891f1a508c12183768313077c36188dd069e062444344a5833645621a7c8dd0d8617740c486c484331a7c37b8808842700f422f83ff0802118409180d9061e3d6c080807b0e9a5254109878d0f621ed437786f9001608a411281a702420ae4412878b2446137c7c68ecb11ba12942ee8847138226fc43a8c37105a206c5c84213a92a00f4091869f04261bfc10c82fa8587062428d421987fe117c00c869f01b20b5c3a589b31d3a1bec16182b32415084e01e83ff0032082c17d82d71d3906263e2881b19b6)))) (q (q (ReplayFast.packedGroup 6 0x11c4a980eb00f2036c2bd86cb052103ae3b6934d00a2151498980eb00163d6c07380111f8e367c4a98131039e0692098c0510a8a1a640988808834b011c66e40eba69a2f12028c0e70ed21d847ad805116aa511c18f832115d60c3c551405181d6039c054801112a61da43b0817f1eb61d3434c81a516b62d7456b8b4700a21e3c55f91d315da0c3c38f8047179d069607580e7015200444a9876902fe3d6c0ac876d0ed61a640de8ad1161a2d245a58b1d267227e453b8a3b133e267461b8c0f07f606920ded34d0e9a07540de8cfd145507560548adb16be206c4cf8c371e763f9c5788ac303ee4f2c4f386d123b24c5ca1141bd8f1e369c0de910515b106f63c781590e9a20bc0de89dd14b62b2440d8029134a26746bc8dc1181e1f3c3e89261109106f63a6882d0f1e3f040de84c917c21f3a0dec78f02b21d340ea8cd9037a07765f08fe883ab1e3c0ac874d13da29ac0decb99103626944ce8dc1181e1f3c7f28847204a21220d2cfe500523f0478b8f051c6905260a48078826303ac07380a90022205a075c76d269a3d6c3b587610a96191c98985f502ce481a05dc59b0e761682008c699017606f425b873d0e6a03ac0088131102a12f2098c011041a00645de8801174d03ae0de8735096e03ac05d80190eda4d347ad876b0ec21a640d2864d02621ffc2a58bbd039607545ed8cfb0dfa11fc240867e83ab1c349c641bd81761db49a6817f0d32523c0de81d50e963d3c0ee8649048e4afa0eec019002251b45de41d581761ecc8d58010837b09044b440eb81761db49a68f5b0d32151498980eb17ea075400840eb8eda4d342a293131eb6367c7e380bb00321a64098873d0e6a004410680eb0ae6278c26a85a30b222ef438088010d8e0772075c6990cc21b2c0de81dc81771db49a6817f1eb61a6407585451f8e367c989816f00f2052406d85f9184a281c7ed81310cc2263c6cc8801017505be2a284b9084e0c12075c0e70eda4d340bf8f5b0d3203ac03c85511b5e12e499186330c8e508c2fc83fd0f6a05ac0b3816f137a1984380416f82fe1db434c84b912d2485c054843b02de07c45ae8ad716262c8c5098a4483e30a3c8ba82971002365a0b7c17f0eda1a6425c8969242e02a43b4874d05c205bc1478d9682df07c45ad40eb8eda4d342a993131eb6052407385f90e6a1da40bf876b0e9a1a6488c8149269a154c2fa864d001602a4323863301d620048a28017192210ec232816f15820c6c5ad416f858205bc0f8844d27362d8465b88af138201145228e8483e32afc5ae81f115ad05be5648ab1162e1de40b742c195662c9c56581f1875a05be1ad823e81d712f400540e78eda4d347ad869901ce005400b8553029217d498988d90c8e1934077880d0e1627244c740e78eda4d3434c80e700f215446d784b926462364077880d0e160a5c4b440e78ed603ac07382d903e2450a075c76d269a05fc7ad876b0d321c140a2889b01de203438581bd101217c416087b324ee042a073c76d269a3d6c34c80eb0ffe15142a580ef0e1610d42fb84b70e6a039c6e28f0902de170c0e5801119f606942f644358c9a19242f582c191be0756933896881d71db49a68f5b0bf217d498981310e6a191c005816f01de367c075889a82df006410681d481d73d6c0b7876d269a4c4c3b5876101d63e5c2dc92ac82ff1db47ad814b092e05fc2f785452496367c44d88d901b643bc377417f892e02a49d284350c9a19247ad814b0eda4d3400582c109721dac0bf925f092e1da431984a709210b06160937f0bf10b0616092a517ad129e3a684b90e7a0b7c1a9835107320ad221acf5b029610d437781790bee12dc3b0876d27661dac0b886f90d323044340852d25fa218221acf5b02961be416f876d10ea10d403c80f702ee154c28544979eb6052c3b6876b2292129c377873d092e17ec37c855300f1125e7ad814b0ed6452437782d7172e3adc005938b092e3d944bd8caa894f1a646da9514892f1a6405490b70ed6179ca77443590ea4e2c25b85fb02da054c03284a700f10fee2988c5c85bf0b7416f431380161ecc67542db8fea20b42ab86b482e713941ef83dd02e609c403240b7992e139441d40938876108c203401b8b8e209c109801b01de2cbc6df8b59016e2c4474d8aff168a208c4078b21012618dc5a68937196e305c4e082db1dc617f439289ee85b72f345ac40b797ca084c00d80ef165e2c445ab8e9b15fe2d1408880b71aea2c8205bcb590c0229fc5218a01088a18dc5088cb5000624da043c6371b0e42f200dc01b157a370c77e8cb1101e2c8418982db08123a6c57f8213168a0fec59780b728f61d3459d8781010e10063c68cae87f7203c590801b157a0c4c7218b5905b60b141098b451d3614e41fd868b0e4a2cea1fdcaff168a203c59087fd185a1e349d187250f890c4e3168b4c85b71704189857314320b6c2e0872517aa1ff47e592970d990b6e00d82db15790c4e00d8abd0b821ffc5ea82db8626370a00dc5c11d36038c16d83fb0af2201c2a38b6900350fee74d82db01c617041fd880710020b648ab882500f21384200830307d22d32200c1f3043e10d403243fb81c61704824905516d207cc03c83fb08461d7403242db8b82005400b82db0a92125ca7a915703ee138420043138ea20c4a3e2cfbb1c251d467218b590426) (q (ReplayFast.packedGroup 6 0x22e45a98991135e42bc1aa8c28932328a460788470f1a3a923f5c6331452206450c874d0152254c326864916a6002c15b881b0fd635bc4ce443d836628a440c8a190e9a33bc40d899d181e27bc0548b5312a6264403182bd13ce1fac21e878d287d26464f780a916a6286440d899d1966303c4d28bc1133e27f4514934d0d061a0429485af00ca2c7c67e8b3902b214c41fd8075132127be57e89ef16592db6912871696d31c2c5144a1994322d3c3888a2896c3387c0ec8858943328641724ad3a2a23d5a498c815126128665148ad314321d340d582bf0fe614a418d83e524fa2aea569ca1914521d344f14a5b8a6610548654a198e2a28a250ac64f0ca6002a509ccc70cf927be30085331996105459c49e78fd635fc3e449e38f5243143d4800b056e1faa4dec8151352167225fc1eb097d040e40a89a925f2165c0828103039926a640a880316da153a01dc46108c6205401d49918eb629ec2f68b4280eb190403a498f83b2217a4a7c7ff23e911fe335857308fe4c7a498c5a308c6165a46cc1ab1a6522e68f7912b03b121d6442848503c61aea430cc950f32429a3ecc70f12a51de63cc8c048ea316ec2be473f8c7a0e9c425473d8366316239dc45715ae0c7c562845715ae0c6c1908aab02022a42216c42d1ed91c36912857c8d7b28f403c456789b6159a1e9c35507a5115e75e84568cc318fc62d445788ae191422b85a508ae2a4402390990d79115e22b91630cc2115c385c5b921c11c16407872b182519865688f8915b219845668e0b08ad198656d8ad11f122b6456a878f08ae1984382870b101e2b2c9e68cc48e17364422b46619b2216f631285b90ffe15cc41e8ba31071115e56880ef159a198456d870b159e2b2454886bd0b7a2a4456d8ac90a662b3c34589dd14b6287c56a8f890f1e2b6438687bf138226fc4e18df1125e35a445090b31b82320c73e84370abe1574064845720cd1c367ec8acf159214cc3458c73070649bc5658d5b1046170c03e45bd98e62b2c87185bd158d1c2e5688ac901de1c2c330c66110163a5a330c0ef159a2b3c5688ac70cc21c3456c8be515221cec2fe883915a6449c35e473b959214cc68c874d078a430a386cac90a662b3c8da86011a41198656780ef159a2b241be8ad90c022b1c20a880b0a662b4468c855d0e9a24ac5698cb3120232f43d0863310b617547db84a11dce1982385cacd159e2b6c74d8ac70b7a35d456545bd8c6e1a2c6ab8ded0c021e3c2de8ad88e0b2b446798ad517ca2b6c3c78cb10f7e35d474d8725138235a44c846f98a561b2e3968e1c8d8f05d45c646658a66175c2ea8bd1027601bc25146618cc6199490f465f97ba0e04a4145eda12652da2f5c3a71c690e963cb83a51091000e60b8003215916f61be8ad48b633f9c80294a48b2301ec81a451b8b56146a2b6c19b2545159e29684fd0c9e36e22abc4710ab9154e3458d3488af014c22b455190863f820f8c57f03e115263458bb885cf02a4173450b8152360227bc0dd11b113560cb865e83ab03740ea44a78032368a24bc0191aa112462a6856c80e702a403940ed8a8641b206ec54701d901e606e8078828f051c03c4141828201e20a6c14d00f1034e069807881af035c03c40d581aa01e20a9c15300f102e605c807881db152403c40ad815a01e204cc09900f1005e00b80ec82af005c0ab4015802a055a087c015021d123e4268ae289032d7c90a828f10910c463b4817116b60c447b343138a6617fc2088cca86231da43b0817116b60c447ad81b116ae2d241898b5f242a036c1cc874d103635e44d286331b821f3c3e88511054a1cfc34143139cde44b483f43118ed205c45ad831106422a9a188c76900222ccc5a4817116b61d847ad876b1ece0c4c24085c516ae206c5928b491606111429c8a87149628244d2899d178232cc1888418890303c424080f11cb91206673817705810c4e3b48b2516b60c4c2dd85c5162a49d458143139eb606bc3b48b250ec22d5c5ad801116660c4c2408b15103626746078cb313be3cd45af863323de1a0428f80f70d860f7a240c0e10c4e3332189cb250a722d6c58189351b5505c60088f5b0ed61da43b0874d02de05c4170848f06262d245998b15164a2d7c90a8637221a270465b89631d422c0a189c72519623a8418983fd962e2c3427b8b068627120418983fd16322a6438180cb15650ff61cc88dd07fa06c41ef925f075a430a189c48109220c4a240c8dd16962cd459386010901124618c8a99152a2a7c0438a9a86270c4c561448f82de1c946fd89291c0912065618b05155219b42228e0085c31c9460a417189021db47ad948102e205bc7ad876b0ec20b846dd44818e4a1ffc34c85490a8e159c03c43fd87fa18dc21ac7d915690ff65e689c1196e07c20b8c725085a16f20b3c17102ce1bba1e0c01b15450c8e05e90ac86272ad47ae89a915610c163008d4685c3189c2dc82c183623fca147cc2116bd091e00d8abd15460c8c575420d9016253c42c885d0f6e0efc46f41f1a8be162468f80f91529075631388d8839f202c0de83c3078222e20dec80b1dee216c3dc81d8834b285451c807882ff18dc1d18ae082df309c34c81f70b62123a098d2ed161903ae407801b175a2cba06dcb5f242a3342028c993062500463b6934d00a215140738f5b02fe00440b78fc71b3e) (ReplayFast.packedGroup 6 0xff25e3cc3706b642ba382cc3706b61c1458690af16551c16163887d0d16250446e8bc70e0a2cba5e3c53316221c1446e4ba38d3e2e8a109c21314ce0c6c541870b195e02f453f821314ce0c6c5418c3706b63f9c418874f0bfa2f1c5394ccd80fa2a2a5e3c31914a617045e38cbd8ffe15da657c21314ce0c6c541806b00d2019c02680490096238461b835b058e0bc40ef870b14fe0c6452985c11bb6390c78b8a8b10fa29cc7f3872517aa1d343fe86ce99571d3c60446af8e2a454a109cc371b161804537831b1506155407783190426294a0dfc6af037d325615b81b320ea0f8c07b92aa802318440548339162e32545ac8011168217f430a85c30b5a3f345af4c958c221c4638880ee859728e403c4011859602a400842cb859636340fa934c859702a41654c918ae215ac5a6401180222d4a604c81b18121f5a169c68f05a6227a63fc86f111222ec43583eb212131d6139817500c9125624a90be8d932b8436489b082ff211c0bf884898b71dcc54e8d4d1635313e577831d154d112e3ac916b08953136310877319ee18dc43e8b3292b321f43a792ed1059130e4168bbb135e24042eb874f105a26bc60789b5125e211c42589590f2a06045bc891f189a130c20784a2989b45b42b1809d1ea50c161e08b11165e0c145904c2599822fba610c637163d05fe0bf896c982b1494215849e98273b045834c11a206020c8884c0785be2022602cef31681100620486ab16a62c143fe880d0f8a10045a54bd983562f62546c4090d562c141218a8d0f1a1ed46578b4a97fb004c5a945078e8a1d2428384ba8d9318dc571443d8c0218dc3644333887a1f52004c00901dd055631285bd129e0ccc0aa4bf98c4a253c7eb83c509c641325fac26b08ad1ba6041931e889b1ba42264be595ea2c945838df916352f8603c82fc975b2efc5d64bcf925632cc8634bc58bd62fe48b44bbfa74620344108bad0e324e8a5dccaff168a2cbc5dc8b20977b03e48634bb98a7234d25d6c07d16a52e9e90a8b4897471e7c3a24b6f8106081c9194b69900e15ca5a6c33d03f2313c2bc82fd084e30fa19ec2ff067a0c0a514c327090f034400084869433128c2ea433d900a0cf461f49fd900a30fc4f7c4270da5279635188089377335c55d493383b233d40054929987e202241bc60122d917863288dbd0bc248e23f5c79323c11bee03292250cfa136c2b9463985424fa21c7c74f1e750836679801a818306ac005407d9b7e01f44058c4080fb16b42e3807d1532030418c8ab2839f1a2c20a81bd92663512060c5ad00fa06f44ed8b1d0b722c1c0548b190b862bd44218a0b101603045928389078a33fc3a68d768183276c58e860116ea396467f40b98c02312a03ec07d1016396203ec5ad037a115c42185b91416170c2e3807d15f22cdc54e8445059a349c49b8671063a24a4572407d8b5a16e42e385c3037a115c03e80b9041a1a2c4218a0b059a073c0608670841b210c505893703e218cc65e86fa81730df422b8843141602a457d8b0d153e04c420a82cd099602e47068937018332f431981f080fb16b40de8457108616e450585c30b8e202c054807d15f62c3454f8415059a02e449b8b6f063207c455c8633104208340c28e0d26c2360a05ccb0d182e19c496b8c4d0bfa04c49098ab880fb16b42dc8843141606f422b868b059a25040de8457015216b42dc85c70b86210c505838f059a07c4319868b01720e6440588e9122625ac3af8bfd0fd627945798af7152a18e407c8319117a302c18a8aaf10f2111c03e8b7d018227ea3f5cd3b1b610e3e34581cf926e06f422b88430b5a16e45058efa838747ec59041bd81720eec0e78ae90b8e41da05cc5b90b86171c40580a9037a27bc0e187eb10b620dc77b878d180e18cc0ec829b161e3a3c16b8353069605ac0ab801501722024344931c838726ec1c78a1908ae27bc0de88430b5a16e450585c30b8e02a40e186fb95fa36a455046698c021bea0e1c93b178224dc61b8c17147e29ec4fe8b2d15fa2c3c5508601088a070c37d835d0eae20ca1c7c1bd16a227bc4dd81bd0b72170c2e38ebb1dee1e3433488390e9a2c3c7478389192e2efc57491c1071d26ee4dd81bd168528660de8b4d13de06f42e185b9101602a41be8c3d16a22d0c5968afd161e18048bd8b3901da46fa4f7c1bd1fe120de6e488369377293441bc1d91ded1fae63f883703b110f64dd910c81db10f45a787eb15fa438c51440038c02000a006c8130cc603b4006800a85171b8c14586de8fd71fac5a7843d887a0b923f5c43d15d241dc3f58d75163d1fae3f58df716591fae29c87eb088a28a46798aa11a4e32dc4e089ef1ec22d4a4f7c43d297e42f221ec43d169e2da421e8b4f161e28640778b2d0c0226243f58a29167231cc8718b1f1aae2bf24c4c43d169e28644c48b5313de03bc596863716c731cc58f4989931227be21e8b69169d2626514843d169e18cc405906b01522cb450c8e0d161e18042998b3921c62bf420a855d125e26d485783551ab62d8a331c6631311264615f899093cf489489249918a5647b245cc6071ced1fae50c8b42887b10f4282c321154110f6514843d161e14145b68063057a1fac83a45058e9a28a40d982bf18b2141483a819d00164aac29487eba4fa522a21ec43d0c6606cc514874d0fd62cb44f7852b0b8a))) (q (q (ReplayFast.packedGroup 6 0x6046388b268303057c7128b4b160a044c58b80ef080a2cd40af8b4116b22d4c0b18b5f00260d145f18adb15862aa406581ce82bf044c0838b41162e2c14407880d164e282c5a580ef0d162cd40af872b16b22d4c0b18b5f00260d1468b8473185a1f3481641638c021d3c8df415f968220345a58113101e282c5938b1719621a2c58284451552011c64e413d8d9a1b3c21781ed03ea075403241138b72208c089870b16a604f45ac85b9160a1ff43ff880f101a2c9c6818b4b104e11143928b410d16058c5618d6d058a26bc61688bd0f1a240c3a187451a4e3eec55485730c4a48945af826904ca057a0b1c80d16962d04345870b16b22c144078b27088a044c68187ff027a16e41e28b5f0e9e060420082cd0ae62b6c70b9224827b379c582811316b231cc5938d0302c62b0c5a5813d0d161114355874d0b7206041668adb17fa385c911878b09c6253c4114181913e360c45e895d0812240c35b8d2703be2aa40719049100e15e20b1c13d16961a2c222874d0b72208c6b682c5135e360c45e84091206253c6938625244a03dc5548b5f04e2057e5c2907515e104f62dc8b4116a630140b8411382262d0409e80e716a504f6308813d0fb22d4a09ec1ed03ea13da089d2030a8a18442dc86ab1bee3eec98994ad1f1a523c46f8b27151a1d348a682e6814309bc05083fd25b502861fe80a1243503463088716814f16ec2d78e2681430c6c06880a111e630dc1ad883102260eb4a5281bb186e3f9c1ad883109a202841308023042622241fe8a47058e19b463380a71281044e479835b10520b1c171832b02b2057c19881b3073215d2053c0a1186e3f9c130835b106213441098023111a234c43788bb11e60b1c7bd80a7027a01b40c08d3281a30ff418d930a817f06cc83a85231afe1fc46cd8b9481432384163835b05e200840898213186e3f9c41884d102c602843558fa1063630dc1fe82c711e63e1413783ad16b9028647082c706b60bc461b883102c6008405f85590142034461b835b10623f9c268826f042623cc16388a3115222d4437890f04ae3e145a083350762174409e40bf91c20b1c1ad82f1186e20c40b18fe709a200841fe8213128206fc19380bf148e2cf48398738837f0b1c470835b05e20ff417181bf28022cf20dfcc3706b620c40b18fe709a2008410988f3058e243c483886f111a22ec45488d3090e3dec300871c822709bc1fe821311e6238461b835b058e3f9c4188fbf0e9a13443a783af0aaa1c142e68607037e0bc401080bd173221bc44688a911a6121c1938113148e2d745a78b3d0d32251c69d8b01164614e45b28f83133506fe38288f3186e0d6c7df88311fce13441098607004622344698cfb0ba2231416381bf12811c165c887048fb31a646c64705986e0ff47f3874d0e9e0d6c41883af0aaa13447df821311e623841638a0516622d3c59e86990fb21b3c0ef82f102c621bc44688a911a61c121d7cc3704260ff46988a0504de2c4c69688cd116a29645ae8a2906b620c47f388f311c20b1c67782f10ab2031c38e8941075e0cc2698ca29172330dc7f3874f1f7e0d6c41888f3172233bc0af923119f606ec85488d099df008c61b8fe70e9e0d6c41884d11f7e084c47982c710de223433688bb118a234c4a081e719f6029c0dd94688e3b30dc52c835b10623f9c47982c70ab2031c4a0813d03021c725c8cc3706b609bc4188fe709a23efc10988f311c20b1c17182f1064e00840b1886f111a22ec45488d3090e156406389410e3a4e6c1d7c3af07623eb4698471da94a4d4c38e8fac945330dc1ad83fd10623f9c2688fbf042623cc47082c70b9a42bc3038b9113d228ac437888d111222a44698c6714520bc2633cc3706b620c43038fe709a2084c47982c718ce33ba699cf75294933ee1ad82c7066248c41428f7499df19b44a0426f87fa486c1fe8cfb063602a459888f3186e0d6c41482c7065634cc5918539169e34d45a389410d121a2c59e8319154a09bc1cc83bd16e652940ec87b7045e33bc3a5874d0ed620cc2fe908084df0b8c0d983e307be4bac137839502f20acc0ec898f0d061a043db85c50a5934ce5a7865b8ca2196c6994d3b8bfa3f6c5c84d3590221ec467e4d33902644b4520800a9a432c443a78b0a99f730dc7f3874d19f60ff490d4d1f96161804594447f8cde11fa5bdca47140a2dea67ec85b10b20ef40ec4cfb87fa4c6c47987a10ce633be1cc83bd294a0764117913f10b119ce3d09467131e19cc6764cdd8d324fc265cc3f70a1d32be390915298cf174478d81bb24610ff603e83fc8cdb098495081be87fb004433683fd186e2d047f3874f0e162d62008c01107fa30dc1ad807d166a42bc58b40119bde19b41fe80a91682004461b832b01de15142dc85731fce52b43a78fbb212e2d62336c3fd19ba19b46af80a901de17046334a038d6637f2336c3fd19ba01f460b8b350b7216b42e38b170c0219b21fec3fd195e16e44798c3706b60b8c41388230ffa33ac1d68319294a0f041178a031fce4df42fe874d0e921d144a79219197133ae2dc8cdd8e4a209a657c70b07f91c76036813c8e0b0c6424340d1863203421fec5ef1d7a084c38283fd16522cac38e8bc786322a6a38ec9f1161232c46ba871d11ba3ffc59743fd8e0a2f1c58583fd0e3a32c473843fd90863964392880f1962) (ReplayFast.packedGroup 6 0xabc52380350642285a01ac2c7055e291c01a831f144500d651589a5122e045c51d899d1966348c26e8a270b8228dc47380348b8300c401b8f58858f0abc16342e1822e28ec34b8715055e291c18d8a1b03ee197a01ac2e1149e0abc52380350066477c18d8a1f1cda286a170c2af148e0b8418d8a1a8a4f116c38d89a91701137638d845b0b66040a170c4dd145e045c51d82e10e364b2451f42e1945613745178527015228cc2998031006e289c1708c188a4f02a45198117147617f43008a4b0ca239bc41c8da11902542c00584df1c7113760548a3314560abc523857f1a4624dc60b8321063e0c6c50b8a231436040451382e11a8217f43008c9714950b8608b8a3b081210546db8a36855f045c51d82af1392289a157c2af022e379c51d42af822e28ec6af8a37055e28bc5158031006e105423c891119661372157c5ad022e404451d4117822e1a2c1708a36822f53941708a3712e230041578a2f022e00c401b8c31144e30d47ac8a2a85c30abc51782e1022f291c08b8a4f10360abc5178813006a00cc01b89a5133a2f0447386e30dca1fdc3c6885b07320c5208bc1170a4e290a08bc6d7006a00dc18d831f1436288c08b811d83ee0afc3909147045a089423b8ff50ada4874023811d194911de39081f7057e08b48a3927d07021dd45ee86d50d364b3421580d5008d0c9618f8a46858f206c52342af864a28cc29c82af0dae00d40188033006e0b1c52385c10b1e24ec48b8bc1190a1b8c3728a370d121e3451f81710d9a102403e8a4f0f1e290c3f485110a5611dc513467b8c5a28fa163c2c7064b0c945238033006e1bac513867b211a28aa375c035006600dc40d89a5133a2f0465986e30fea36aa33dc325148e00d401b8fc7022f045c51b4527806a00dc3c78e5b0dc90c9615786d70649002607785b900110c9664380ee855f1b5c01a8037064a291c2938a370d1632144b5897112be240c26e8a2b0cf60abc519467b864a291c01b80350a4e28dc6428971120600cc29c858f0b8318dc03e81128a4f0c943928a4689bb15fc69143258dae20644a982c7946614e449a8fd4851f0b3c7a241db87d63ba20dccb1b1a4e2a720c4c245047a05340a184af00c9027e3b181b903b6027c0c4883a83b71d8c41d879f0ec61a7c3a18bcb183d06e61be8b3d0e421baa04fc37d0ec62c0441d81b9057e027a0dccc1f09ba3b8a04fc04906fa0dcc56b87cb183e33e4046862d162614cc3b18bed157e0b1c2608355168e10543458a05148e027c3f78b5d0f1a3be444f87fb12d6257447c87790dbe1b8435c843f0372078c77f89551f060cc20c4cc1f0ec6149c396911e813f0e1460f83730ec61e848958bcb03b5023e5d580fb179d0236597837d1661022e18e8a9a81130e8c1478a8515c901ae5c58b2480d319ec2478b851a3d019e2f7817e809b1b441fb8bda80971824775404983122a0c38e808d14de03bc0248a630e5e1702024c08d14de0624541871d01de480c204889b017a027c3af8a6b00ce01a4025806b0092013478b80890116023c2228475123622cc07c8114811b027c0888325150e019c034804b00d60124026871d1e2e1d7c5358189150601f45458637011a16e42e18a6714c6011c30084451aae32d453980cb2132295a2e0c189190e2a0a046c189150601f454585c103122a0c395808c8b8306244138a82813f1c740c48a8314a6027c0778a6f0b822a2c679808c8b83062403e8a82813f06245418ccd013e062454185c121c2023204fc189150617041928a8700ce01a4025806b0092013438e8f17013e209c87087250e710c960c48a830f5a29bc19287d88f5b06243d68a82811b29fc3af8a6b00ce01a4025806b0092013438e808d1e2d1f660c48a830e3a03bc53787ad86fa29fc3af8a6b00ce01a4025806b0092013438e8f1703122a0c03e8ea11516328c531475f831231cc5414739973621f453f471d83123af45414705902215d233cc5231b3619f22f2c62320311676396852b1c3a07647528991057e1eb400581ab11b203dc341457596c2387c3d689328adb1c9c0fb82fb100a339461f4559808a06cc72e9159033606645b682b91ab1051e0a3806489ef1ffc2dd928b080303841a7433388e60cca0c4c31b06420c7c52b8a5314be06cc0c482bf0e7a41d41cc835524fa0e0c1b68529150e077454584010d0618cc0ce823f146a0f32200c5fd09ca367453441dd8a5233b41df81d900161a0c2728f70831304040c48a8b1036269453d89171a6a196c3af418994fe01ac0348067009a012402581dd0f1e29ec53b8fd903121a7c543833b08022e6a243c2bf133e267461b8c0f1092211c1cc8c591bbe0f740d5835517a620bc4c48721191911ce82481eb01b90cce071904903e64a2a046c78f011a023c1994405883e15ca200c08d011e32aa1fec76117450f1620f8578875f1a7c23087070b2e15b42ce428185020aaa19ac2ff0af610242f242e7905e2f9c16d835f06ba0b4ca29426f987e04d2132c69f20f5095e0d5867904272f4c3f741d5857201920e7c5b70ffe31aa0dfc065244a31a20c0c1132749057e175882e82273a840af81bf16be044c3928181162e2c144138cb10b5a2aa45938e591abe309c5a580ef1586111459a80cb1a4e2ea485641bf8e4a274a0c0c405141616b419c415f8302057c620418182be)) (q (ReplayFast.packedGroup 6 0x202c08988010ffa2b8457a843505ce2c6a21acb1915c22c1c4f688dd082a1a2c21a837d164a180418b91550aba112c5ba8c1b0eb624bc16789b514ba21aa21ac68b15c20e8c58c8b0713da2374590878f109227044df89c31be224bc6b488a12166370496b843719050a3e4078009027a23744058113101a33cc00d85b90f1e0a3c57083a31092270421a862116361a2c58f88a10026276a21ac80f051e2b8440087fd05cf38ec898428f99e6006c40581130b721e3c004813d10021ff41738adf16122bcc1d184451c620a3c71d905e85cf33cc00d880b022616e43c7880f001204f446e880d05ce2b7457b8637221a26fc2d289ff15f21a2c2e48efb17ea2aba173ccf30036202c2dc8009101e0b9c2228cf30036202c089878f101e002409e88dd101a10d42de882907ae18dc5fd8a1087af27c41eb8b288b7b0c346b144359016044c00488010ffa38ec04384348b7333cc00d880f001204f446e880b0226203458e8b2b15f62b9c9948b65133642f407880fd1382271c497887b0b72169459b45b9961a2cac4fc85c7082a35042b08b43026217fc30180bd0c5e1f9c09383551931163e00189be878b142c1ab42e782260e8c4b68ae119462b72147cef1010e3a9a09ec5b921c204f20bfc3171569053e5a48b3f16662b0434585392a1104f64058113101a0a3c09e814f1b1e05fc147880b029e2034089813d1b1e1f0418e81e882ff0c5c8d241558ffe489430d8064829f04f42dc87ff188e2fe43128839107a1b1c0aa413d8b721ffc09e8c470c4a1dfc0a78838827b0a3c004880b0226203c40688010ffa1c9471d813d0e9a05c45d6943302fd0a3e675828f0b7a202c004880d101e044c18682e716850a3e2dc8827101600242de8113101e20343948725051e0c341738b45166e2cac3a7858f0f1a0bcc4238d7b078a270c2fe8dc10cfa1444805458f901a203c40586210a72044c004830d0ffa1f144a785fd244a2eec25089b2861b188431b8c4d165d0b9e4058113101a16e439485bd104e1c944ff880f0c42111400482e70f1e359459783c10d1614e407c899b17720c3460542e79016044c40685b90e5216f4413872513fe203c3108445108e270465b8d69195a1b943fa830b0b1d0a3e5a4806b174e44746e889ac806300c4147404980920b9a442c04916f519b6024866c90ef00c40248c7e90eb012497a4003806201240014871809221d2437c0310092409a3f5c03100921faa2f6c049006217b221bc031009210da242c0490909110e0188049088513160188049098919a601880490cd110660248031083121b6018804912151f8602487e090d70124a294869806201246834867809234b2431c04910d1216e0248ffe8fcf00c40248a7487af01241eb436b80920daa321c0490062190a3ecc031009254023e3c0490062528a3d6c04900622e4a3b1c03120e50246024803101211d7e024925289e700c402484f28e7300c478d473580624452395c03120491c7602490328e1700c478e46eb80623d4a371c0491ef1001e01880068cf700c4436465f8062219a313c03100923c422e0c03110d515c601888628ad700c40248b788ad300c402488948a1701240188e08898700c4024887088f700c4024888a80e300c4024807088f30124437405580920152219c04911110f860248b9886af012444240e780922f0a039c04916f90026407880d00e616e40048df716fe209a004c80f101a01cc90183570ffe1ff41f080e70012142c7508fba8013039c1f0880d101e0d5c3ff931300e616e4901800910162004271878b04ee10cc3e38735054253b4a56443387c2203400480e7101e01cc90187fd1d421f12073c80d101e01cc3fe80e716fe04f21f0c80f101a1c2c03943c58a1a199a1abc61100e50a8e3f382a2864f48947ed4325859a2b5a170cb5d15ae2d1c59e868b06ad014638d869f00a100d60d985b3006a410a163c1a7020a049a14ecd6105390abe492812683f30db493841418092315c0a04199803248820a0c02b24a5045e02480310c0214cc3a784c2822b30fc40385bf01c60f12068c74d09421d1a01bc6510d0100d629591ef192a2852019d0c7061242f2018c2af148e0b1c511803100660c840808a168063045c51d8031058e288c01a814100f6286a019c141143500c651382af148e0b1c5118035006200cc01b80d1055e291c51380350a86168c08a88770331045608a8035055e291c1928a4b0a86050450d82c71446045c51d85fd0c46489493e8de103f2373c51b41f983f232443694199806a00c401b8d1b0ae50506157831b148d045652182c71446289c1578a47006a00c4019803702820346517881b134a26744d38917196622c423d84790b16163428884090a7218cc5198611140e034434180bd142e068408a4141858e288c0a08035022e28ec40a85430b460b840d586530d0217942cd8db9244a189c082819908c20af41f0843323ce49f48be857885c3045c51d82c714461c544f1429d9f56002a0a0c11714761c2417080350d2e1b342138f2b1b4a0b1c51182af148e278c0d5829d00ca07b406e889302824a2c93e8a17064e286a0a0c893028205ea14ec2c7144606ac15e829c85c300d408b8a3b0d2e1c2436685690ae215ac1638a23006a0abc5238b4d14360c9c1708a16864b0b1c511867b00690b1e1578324806b) (ReplayFast.packedGroup 6 0x5be1ff84488243002439284a703ee2f541488047024230ec17f92cd060630fc65086d104ee10940b7878689170f84395429183ee1c9462182908903002472c447380122f8a224c45d296510de16b89f287173f645a741a982ee0e2c17e4125835247740924435974a10bc09a43c181f232dc18e90c715c50e26040807f08ce006410742a7854e128a1c2c0091b210b6616c89e486c301e42bb43058d3e1ecc3a541ef8d4207ba173c80708e50a9e48f856a853f038c0fb833c852b1ffc06e828f84122ec2138c50b1fd90836070817a816b066c05a41f9975a2d3a0e5c69b0d3a03520bfc1eb194d05c68a48b96829f0594371413d81da20b2098c793054d03ae192889e811f232c2b4405d924a166a009c5c10ad100467538b0c80133a844068013002234247ec8e0d101e002409e88dd1016044c400805d0bfa38b41c2883b0e9a09d413886dd09160b1445e887912062c3c83a8c5b1ae619d4065856280bb203400980111a123f64706837d175a203c004813d11ba202c0898839231a325c3a68457237a0eb48e5863318262aec70383191ae5004602e8013101e002409e880b0226023c6098b151562221c22b80111dd9023e075805d0026203c004813d1016044c0478b33156a04c43928cb1178d04c67508ab516520d2443e8304811f3a84075805d1016004c4078113101a1ff40478ab315822abc31b8601088a48446ab844d103a2adc20486cd02e22aea047c05d0026202c407880d011e04c43928cb1234504c61a48620811f202c089880d011e2c0c3008d47152a32c4679872513fd023e40581130c6e0b14075805d0012203c09e88dd088a258c4eb9281052a24dc349808f167e1c9465893f2811f305c62b893d0c6e180405090ad125a023c06680070cf6248c45d866481d701744058009027a044c407880d163a2cac5868b4902622ae46a38a9f0b8e32c43948cf30e4a2bec1828dcb166d017602e880b027a3a84407800911ba044c40688010ffa38ec0758b1d19ee2bec5a48131166e10546a0892b125e32cc4da81f112b20832075c7fd100238ec02e880b027a004c7508009101e2374089880d01d6438431089ff061a11144b18937196e257c60b89c1029e115c653836d03be05fc7aa414f875a1afc428868b1ac903ae3fe88011c760174405813d00263a84004880f11ba044c406881d0b8e011c075862113fe0c340f481f101f224dc49f8cb712be305c47789c1029e08a40ef8f5502fe0db422b83ad0382477c36d885082ff1ff44008e3b00120bf47ca80bd215a2ca20a7c013027a202c089880d100207f468e91df041e07e422b40eb857e31e411681cb243a083c6ef829f11210176405813d00263a84004880f11ba044c40688010ffa2c345838c1315e6111471d88871616115c34586be802704f4405811310021ff402e828f00262b7c07583171562438c71d8c6c81d7202c089813d0012004c5848adf07460b9c82f40138012004c571817f1016044c004881901d60234147878f101e04f446e880d071209ac1a284570f7e0b3433889be81d7202c089800915c60a3c02e88010ffa2ccc18b8ab521c62cbc43e8e3b1651004e02e813d0012202c089880f101a03ac1d1848315c2004c247814f155a351c54990e31c56363a009c3a300262ba2075c80b02260174407813d101a03ac570863706c20df479e8851138232dc74d89b086c3202c089880f01d62b8431b89e1051e0174004813d11ba20343fe8aef091e053c55682c521c6091c79e8d8f0aa235ec8e5872306d20d9c3a687550d261a4436686cf06ae15c421081ed0131053e02e880b0226203440087fd21c638ec6c740eb9016044c147805d0b8604f4004880f101a20043fe83c1029e438c71d83610c420c3407589df0c0221f44e0849523ae154465b874d26c20d5462d922b227a01147084361967e1a2c504811300d62c9446e8b5709022e9c53e8dd31de227044df89c3189e1cbc022843b088e11241688df1127a370424d8735086e175420489210e65053e1e0880b051e0174004880f101a10d41b08b25029e438c4e0848086c310d41e0828f00ba170c004880b0226203430083610f1e425c0754361822629a41b090e3234910d61e0805d21c6202c0898723101e002440687fd086a05c4366842b0842141c0e9898b0aca36ea2a9c57106ad10d65a88b1f213e2aea1e0c05d06fa0f04322843487830c741e0443585ce202c089828f00ba203c004813d11ba20343c78849138210d400991bd11423a6c3458898886b1e3c42489c111ba383468a42e786fa202c089880f001204f446e880d071209ac1a28457175a38341668c2123950a3e02e880b02262034994828f1d362a7a147c80f00122034405811316562e7458e405d901e00244058113101a0a3c02e8b1d16564ca45ce8a9e80bb0a3c4078009027a202c08982e70b4a01741d18435161227544cd44359016044c1d18009063a10d2130c41517d2098435a405d91ba1b244f08ae315ba2b7c5728937127618dc22284150d16154c4af8c17122e355c4eb86b50d72080402e860304c3098443545a5851e20043fe8e3b21361ff44008e3b05ce0a3c09e80091016044c1d185a527e6376418e8a8f213e2a6a2d2c7fd100238ec173828f001204f44058ce1161e044c1d18d95063210d654d808715290b9e4078009027a))))) (q (q (q (ReplayFast.packedGroup 6 0x267c3a7802712be3d021fcc3e121610f560458b31063e0c84571810115350f0634588610bd90e5e18f8ae2870b022c598831b15690df60af86b686c307dc0ad899482c305841b543498e4e1a6421642ef81160c7c59840278e9e257c61b8c1703be20bc0138355017a0bbc1818ab48673196c47e88010152022c5988843174a07dc21a82ff08122c24505935085bb0b74246429797ee116c2a785a084930a5c124432d83da1c3c8e8418d8336063218bc0dd06c10c3634b8591053e49ca17dc2bf07ba30a48a9818f0f510aa652681d884d730fc0d242478d3e025a10fcc37127a2952068c7fb117a228447c8905136a0cbc2ea8833045e03420f8c8131ac2387c005866319e9072e29185291bbe49f4614818f036231ec4ab41bd8a160d8c1ab40378b5e06cc01b419183ee40d48a286d10e9a138c4038c3f2796108421383f9017a03a40239133080617e424e8ebd037a064473441bd954e0c845ad41918e062cc40c2c3211535056e0e592cc82430ef41df800b07aa03dc7b840ef900233f2065c07111b5027606f81cb17b901a60c88d48803711cc00d8069013a022c34f80cb1bed027603e8113094e006c034869f177e032c0768bef135e303c886809d19fe404204ec07d0226006c034869f094e2efc2e68ea118e60482034c06900fa129c06588290aaa03bc04586010a66044c75089ff072e006c34489b5135e24bc4508901013a27ec10f892d0aba0b3416882cf01922cec0c28b3710ee2b941548d7c80d301f408984a701963a84414855501de022c29980690c02006c34484ed137e201400490af027a0d5435386a505fa02f407489cb13f624ac44f82cd08ae31841cc90bd0c4216b40ad40cb8196006c34c8b628197155400d869701de022c299807d0226129c34c8bbf1d4218dc88680cb1381006e0048e590035032e65b81f08037006c2aa80cb0bde06160348c73163614c40048be313ea0f3c171855500fa044c04587731a3e06144a289b51382405c2ea90af217a0cb43f04185996e316a065c00900d23a846398be3094e155403e8113030a022c46e8601037a26d4497809d25ae105457f80cb15e906f630090af17de0d543a78aa315fe2c8420a8d5b0c6e157434583851256435427941218c02155446e812117de1d3c57f8b21082a359c8864121936a26bc4978c0f25ae4434281401b8aaa006c2d681210672022a090cea1094e006c6ba85ad024220a403e81130a6606f44da89b7135e24bc6e08c0f048e2be45728b3b153a27ec49680c920222cdc6b2901d0e7e0e943568b9a848f3a84253807d022614cc3009011043f20a45da89fe837b180403484a70036048400490af217e0d5404b922b0a9d022661290bc803704842aa801b037a171c19c85c700fa129c414808920221882044c08b0c0200242e38069104a01f42538ea11052044c31b8495043e26fc04490bc843f0b5c3008c37127a42bc80b8355025e0bec5cb8c61043e11b20dec01b00fa048475088290aaa044c0c2808b11ba18045f286370112212c4cd89c101f224bc54e84f925ad06162aa85ee8037129c00d8c38824320a40348ea10aaa129c090415b90064b9a08bc017124901a60048be3090201f4089882900d23af41cb8319234901a603484811d420d22034c55500fa044c004806902b6208c2d681170e22022a0adccf300d3056c24088290aaa01f408982471b76171c6ba85ef00d226bc6079011061a2f320adcdbb09022adc03e855502b6091c3a78d750bde1f720adcaad19e634f208bcd95022e2a646ff8a92822f180418b8d4715c1032e31b8116813b0094010856280d702740ad813a80cf01ac00480cb030a36442398d3d00fa0d143a0837d175a044c1e784730012208c2d6806713822a841e08b1e830b032c17183cf08e636ea065c06b019609ac23980091b76208c1b9918d0cee38b415c83e4819701ac750849b01963424644806a81973f6400480cb104620846398185163d032e0048d911fb2115c5878fd908e62a847ec8afd0e82022c29986ab1fb2105475e8e0d1576032c0de449b89360d14574449b88e6426a035cea100d50e1649b8cb7182e27046a0855f081e21b20a6c14d069901ae75e849b09020e1458a8b3f00fa2d7c0048b4901de1a2c04585330b5a2c9488e806b1bae389490a45c3882a30747a045bd9c8a20c22a9c8cf0ad5033606380cd0aa516e679d8ec9136a174c45045a5981625ac1858c848ae30efc6ac4565a3fa1f3443245518a2a218a22ec45d1ca5141e0708964893b0e0c06c883e88b33a4c005420f81ba15da0e9c20f03a61e943a2426d88b2148424e422b845209b41154449844e263a1ebc7ef0a4614a45ec800a811b1e542b5408b811a1c642248ae31962022a046c8190a0e02344148385161212040048b2b0aa201f440f85c30b5a044c1eb8af68aa32cac24d872f15ee2064283808d10520e14584848100fa16b408983d796321e3c1eb44498a0e11242fe8db28a0f141c75e8b2a8a0f01f40898b3309022ca443e8b2f094f00247124283803e0a0a24dc0091045112600484491b222c22224c44908e62a6a224c00906322ad42248b3310423a5c41181851ba9112600484491d2e2bda224c00908923894597448f9ad62122224c44909022ca42d68dcb163111262408b29001243748088b2f1a1a2caa148cfd91659) (q (ReplayFast.packedGroup 6 0x14cc4fd430d8e1e0c32057c05f015d171e25385c6875f20541d746658c9e1c92318c8150e3d0d0602f83408b9b173433345f98b9a18c200ac5cd0029055e2e681568977173425d40278bf2009a2fac5f5004d054e0a980268293052401346198c32009a30ec61d004d17a62f48026828b0514013414b8296009a0a8c151004d17c62f88026895b12b4013465d8cba009a326c64d004d192632480268c8f191c01346178c2e009a30ac615004d184e30980268c23184401344b7896e009a32cc659004d12a62548026897312e401344b18962009a263c4c7004d152e2a580268a8b151401345bf8c02199206dc0db0bb902a605485dc82df1a940b745598b7e156227fc60117a111fe27f847e8583018416047338d32256a057c277015d1cc653285988a9b4e242cc41bf9aba08d2086c10d0c3d03362db81be8043008406641db899e076a1d7c54d075d068e0d18e028047008c435472f8b8a1f0a133c06304cd1176352845c8a0f16fc28342958a860a52136c71304d919b6011866c8e5301fc5b7400d8a860032392c543126102de1c180b682e703dc0b94723900a308a38fc69f1341169e39385a68a8f151c3ce47198d3e264a388c69f12d1051e12281468e0b2dc42ff46f98d462fda27ac81509e91bce66c861e8dbb31bc678433b8d2e0cea36dd2650b910b96172807c8d9f52e42e546c9a80208d2363ce5f0b311b0e21090228be717cc01345f78bee009a2fdc5fb004d121e34f8486801300249b7438b80120e2a075c00901d50c9600483248d7f002444240a78012029a170c00905c1165600485948d7300245c746ad8012283a059c00901651a160048cbe8cf7002438f467780123cca33ac00916e519ce0048e408ce3002476b466380124cf2322c009272918be0048d128c3f0024502461b80122bb22ffc00916a917760048b5a8b97002458045c980122c8a2d2c0090b9516660048b128a1f002455f44b580122a92228c009102d11260048b4687ff0024398423580122cf20bcc1eb2891043601289e914f227b2034c0690df902a65a48d43167d019e3d085c90bde019c2248c3d0152263c37c81788153002408640678012019c2f780a90e0a04362cc8b468153019c2f787a11ebe02a4573800900ce1e842f78f5f01520c7c5a340a981521a7c4a5819d03b231ec14c90f512d20ffc5104067801217bc3d08e150b921b5c086899702f214ac0338aed063a070455240678f4217242f7810d132e05e470a852b0dae0c7c03381c18e5a01142e2904482f33854054802702f20c7c5628ae515ba2b840dac2cd02cd05e600480a9004e0c945918b01167a059e29c84450d1625042d2411f801249cc11a8aec823700245918ad703822a92086c0090bde1e8470a85c9010219542ee85231f1e216440081790cfa1a0c086811b036a172c90080610af6489c7dd8cb882371e8432a885910021ff42f78f8f0bba06bc08d811f1daa38a476985c7096a1dea086c0810b8a04340da94d12402059c3bd84b508a2143a0bcc7a10bde19547c788590ffa187c4009129244a17fc0bc817705fa180e00489748bff1e84054863109ae3b4a2f7c0090ce61b0c29187a119fa215470a859d057e3154714876703623c643428121244a3b3c2e5453780122c8c5808abf0a6e2cf22e4c6990f421d843a180a925b2148c88885c9106a002c1e188568b931e843b085c90d321d0c05484490e421d8434c86cf18222e0a2d0c9250b4117263b08cdc829b0b7c0a645c78e8a051c3a1459183b2335a224c4490ae901f60048b4e80cf00249398aec803700245788f3d19a22bb2004c0091b22019c00d88290012208403e87191cb216422d6c0a9004d0b2e17b82ca816b502405a92f8806300c421945919c4a13ba281c50d0a0219fa279c4e50c3512ae31b8ab285bb1a9c16e445788ae2b5a089c11316b9129e3538d4e893b2494619449b8fea1ac466d44958d3627ba243c8150df912060508eec88e70db416b82fc853b204c14e86630f5e448214ec813210e0a72236c24516d510b628987910f9d09c61388c08880b440c7954403888a0f5628590c10f8d0c5e06e8405062d0bbe2618980804f009c1778ae2870b018c03085bb244a19fc269834f229a03720c4ceb32685051e121823d0312002c255914f028d075660f8a7107ba06c40ea4339876e1bca17cc2bf07b9022e3ac83e0804f009c045429190222744520829119f903be40880ef13a22904148c7bb0015022e1488b32804f0e140138b0905de2b8c0458b3106422a6c17ac0e30666201c945837f2589083e06e8c45062d07760f582f9041d06160d985bb0bca49f4614404983ba49f2013c38501162cc418f832115c62a6c0d98027165e1cf415f8c2908ee49f4594852903ba012459a402781162cc41908a9b070a0c7c571810115ee206c4cf895f030a2ca420a874f004e1aea0c2c7cb01162cc418f8ae306422a6c1c2882903ee056c0c28b2b1b6e0cec18784e324fa0bd20c2c18501162cc41c2831f15c6206c566899d181e3c7c59a833916590e5e7f2850b10cd012615f8185159a0e14171808b166227c440d899f133a257c60b8c37072e3a943f887ef15ee1c543a6897700922caa1cbc78d090d06161c2808b166206145948e6d072d06160458b31030a0e140458b31063e0f545718af703660db4614881b165e) (ReplayFast.packedGroup 6 0xc520a1c21b0c06143c18c84b50366008411881810bfe20342ee855107b601fc3a68ef5028626fc10685af142a147492a82c6841b17241088b87221a115c30b87c68287143c18c84b50c0606cc61b80a1105a115c2fe81430f8e08345f786c6842305640be861f0f1e1e5c3ca84490ad608444df8c3701423efc416845707c217f430287c684231c3c3c685c90d3219541d6884508ae050c4a8834d029a200451892bf08aa4c7c10886d08cab212c85e86330c2e05142fa817b033e131c08c832c8aa305f4162874d07320ce40ce845701420d6c7f3930f0b6226fc11f89b51092318c7f28f1f11c601f43c6847b0ad611247ad88bb119e13d40ac8f750b920bc431b8f2e8a3b0414280c5b3121108c6301838b0c06008433a8231057e1dd43bb42318c06008433a850f063208c425a440b8f7a12f2118c1b307c605cc159800b03b20e74341810989be14b2010c74d0c0613a441e81090b5a048418d82c5063212d41c585dd0caa06cc3bd85cb02162db436385330c02140442f83990776115c1ad8833136a26bc49788f106620cbc09c8137045e147498285c91a72157449688a10816071c01082310d7d147628e84fb0f0e1a643a545018caa1edc28091870d05042e15c827720e90426040860302121f8c0d9810b0436147e2dd805f01c20c9c9458127021e0372085c60302120c6c6848ac10fc606cc0c0883d288e27643a683cf0d8e00247ad815909fa206c24b899f1eba30dc387882d17de17f432484b7021617ca27ec0450e4e147c2e28ec51dca25ba24bc81b133e26944ce8c371b82303c41780290fa245dc12d88628213042410dcf5b0011042e24b84c68213180c2878319096a06cc41e85ff030202043a6806100be04241528d090f0e177434c85510b92042c8ac85bb0b8a029c36385cb0436112438787b309fa0cb418488270c6e431c10f89368437187c651885b0c2e192425b885482170a9402282210436085408584490f1e416c3e8835b1306115c60782dd13be209a085c6990f66042c38084f7009915463018d090bba143c18c84b503660b140c084e90b5e193c2a884490f1e1acc1cc83ad07660ed422b925f1cea209c2a7834f0d8e14cc5f78601136a46e449786930d222eac35f46b39092330c4e185fd1b8219fc28887d28aa31c3c23181028213143c18c84b50c0604241c3c3871cfd042630180610a1e0c6425a81b30302213c02f8159058a20f42ff861f0e9a0f3c3c385dd02121c9c88c85cb08921e3c42489c1137e270c4758d69186e37047df87d10f9e145443182030dca0c5421d844501e217242d7864f0b3d042630180610a1e0c6425a81b30302213c0ac861f01060f3c42b85c909fa042422485cb0f1e111442489c1137e270c6b48c371b821b947df87d10f9e080c2a844fd8b921a6402f850f063212d427e86490d66022427b859889fb1ecc2e486990a1e0c6425a84fd0b7617143638089107d13f63d985c90d32017c301850f063212d40d9808122b2011427e89bf217a20fe30b84b7107e0a3a27ec7b30c06143c18c84b5036630dc050882d08ae17f433f84fb09fa2f5c965882709ee022436348578b5e193c42b87b309e9215e0d984490f1e21247258cc290ab17dc0a58456909f0e641d683db24be115a41fc7ff0be520f63b08008907301940a585f4851f01a414789b3098e1f9c2f944f58e1e16bc27a8815257e08242a7805c906b16ec1a748278fce131c412c4b70c9217ca410d25f0b76208421780dd03da1b4a411d00305e10d3e1a780e1064d20861b78371069d207e2d78490903b205450a8665068516d6033800886e712c42f94189983e0e1c1b98c6f0c5214a49b992ab109e0622232c07f01060a842da8701102a119240cc2bf260a20542d785290b361a043928c1f1a1d12963018fd9001104ae09584a50d01205e3a7802c822f34a408b480f896e1d0a406c7690011202e71686868f5f1f8c3d7850e90070ce41a647fb82a617d23fbc0190d4211842a784068fcf184c30b80648fc306ac3d447dd8a46192434147c782a219341a688070be91f1628783190e420afc25a8d7f06721cf23e1c66909691f0693e852926091eee2cb85af0f5f0c6425a47a5825e17d23d0c20123bd1a7634e8e20884f1a6c21386cc8f3b1a5c3878ebe8f27150c78946598cba196400547918be65074013477f8d464fe2223c447081e11323a0c8110e321642154c8110552217236ac7270da904860908602843f1804299821e8e7f415c40d43ed9cea0532090c50f02420fb4275c73d0fc50fb609083ed1579048628787e3077a07648f581b309d6148c34181211d9d13ae8f583bd03b21dec0d98abd0e7e16bc27588fb0bc11cfe1f6873f0e810fb628783ed10351cfe2d68ab30a72143c39f81d90fc627641dd91eb237a1dec557881b20ba26743488cb317d610623bdc51f29b91d0655c8d3515751cfe1de873e87db0fb4249cfd915750fb61f68ab30cb62aea1f6cac1133a32cc4d28bc1133e30dc4ec85ad0e820fb442f878d13762ae46aa8419155e2aec6a981ab0ee60d544178831215e1d343a785fd15622adc2498c8e8ee706ac1ef474183b20ef4287873f856641e43f147358a66418c857472587ca05d4093471f835e185c33f44c595c22b7c298905c855b1fdc262428185020ab217dc71505f505be230816e8ccf))) (q (q (ReplayFast.packedGroup 6 0x15c2d7860303661fd42978021042205d42ff86c90d8e02cc299916d0c8e17f433f85f309f60422061c05702aa0604010821102ea143c36480c30c0506360ea800a818717fc0d985af02f6031c2ee8663018616642a18665031a08c20ead2670e2106363a6824f00c60ae413b83db109e0ce422b80a106b63a0498785b1137e08fc4da917718c6060c16485530465031e3b8818c8187172c2ff85dd0cc637e440a85fd0c02152c32385970cfe118c084409b81fa03ec35f40578c0605d40aa8181079e0084364850f0422172406185cb058a17fc30f874d00ae0ba40ea83b50c8238dc07e89c1138637c447188eb196e35a46e0831517660c643c782051192231c06388d50fae0aac0eb825b0d6e0bc404d86ea8633180c01086c902ea17fc10885cb02aa06041e7850f0186015c3a68db10f9e081406388c885d3144c3ca8d850cc1015e3a6879722ee270c6e087d1054a41d402b807c83ab180c0ba815503020f3c01086c90a1e08442e480c3058a17fc30f81110e9a142c2b588a311aa031c0ea83190a6214ec29e865f03c21adc4ae896712be303c47289850fae0a0412d804f05d20bc218cc89d11422edc6e089c10d6e1f5c0f1828083ab0444285887f003e15a4465856b0b92172c30f807d0dd62ebc3b780fb0c5a0754059839911da0c52063c60302ea008410885cb0a1e0b142ff861f0d921d3428a81b3021606342dd80a70d8e02cc6c1807d0dd62e3406381590b86078c1f040c38b960b142ff861f0e9a17743c0866310fa1a7c1608319181e239c6598e370cc245dc28585690ad6235446580c305d607840f1882f040a0a044da8e49065a228429d853d0d7d0cb63fa86eb01f60c544228588818717fc330850b11aa15ac2ee85cb0c3e1d340618de30d760d9c1b4895f05020f844c285150fad030e28589490bba172c3a6840901661a14209840d0186013c306832c8187142c30f835706d220bc4da8df111c61adc178868f0c3e142c35f80c306ad0cb63a685dd105a26d4471824f06ce488c17880bd0ea10c664ae89af121e20b441782eb0d763d04209814e8583177416285ff0c3e0a9c3028607058225744d7890f105e0d5c17583190d6e03ec3b1431987c233143cb87950ad60ed44cd42c1981e32cc01942a78c6e14e42ee85ff105a35ec8dc8bbb135e1e343cb87950d1a128460789cd1c6e1304153415582ea08442e585ff00421b2430185ad0582172418c85dd0f02468447e810b0522055422481630d8d05562dd81548633180c0ba838a858300840ba860310260e2c47e8780846313cc3c542118c060084108804503661714085817b0cb63f64911812a842305d401086030b8a05ec7ec82110cc505ee0d9817b0f01086e4af8c3706f905d60108603063604840ba84a5234a084626e80450366171472e9159067e066c34080f720fa488a0bdc10b0f0a137c40540d382961bbc0bd84c701a612e4013417582ea083618d81ad8926180a0c6ce2d10160b0426f806482eb0c6c4ec812115860084a2386c90e9a180c1e78ac102ea06342dd8dcf0d8e182c24b418d8c06008418d812115862b040d98175031a33544238849170e18cc1cc8aab0cfe137c3c5925f20f906363a685fd01ee488c661839920f905d6367881b288e0c6c0908ac30f2e2b044ec80210d921d3430183cf133e26944ce895f186e3704607882d105e059409387d70e9a0c6c0908ac3288e2b04010899f186e20bc1aa882d0bfa257c3ca878d0c061b240d991a50f021a7c8d085110286093c7e0825f00ca2aac7a084d909c61b1c3a58bd70b76090c06e857d16d219fc06b8eb708b1050e264851102ca17f44ce8c0f03662b0456189d9079e11e41b5894d075a2914048860d0c66083433f412784b6218c1408d2f0826235c34783c90d75038612d882e8043180c0a187e306360484561812702ea1d847ad876d1eba1c3c01080e10a0e0a54945402182860c6c0ba87691582180c3f18f5b035a1d3436380211036267c61b882f06aa0f7a010c74d0042050c0ba87610ed63d6c3b4831b02422b0c0938f5d031a511c3ca86030fc60e6419c8aab041b2b044ec8ac31036441c4cf899d0b5e30dc6078ab30c820e5a0c6c31b1582048430187e3035a511c4ec8ac3033e14b40c6881b07320ce48838aab0c66024438f419f808a3b14484832d13961154361418d86362b0430187e3035a14b440d899f186e20bc5f783550e3e0f6c32682b3001505d6a458142824f00240ba86c702861f8c01086030ec21dac7ad876d035a141c070852d0b76489428f818d024d05d60a1831b13b20484561874d0c060f3c00487611eb61da4a238159092e2b02096c5b3008a140428e812d0016045c0ba877c828720f440685dd046217fc0c0850f063212d4010874d0c0606cc0a1800b056608344df821107b60e640cf8f5b00f90846301874d0a1e203411885dd063212d40d980210286002c159820d137e17fc0c082770422115c1ca83ad033d084630183710435083661b80a1105e115c1aa83f4833f212c42486330f1a1e3c224870f09ea12f4457820b0b921ffc02287010c6e3fdc30b85f28287143c18c84b50c0606cc40685dd046217fc0c082c500421d340be855102860d5441789b5135e23ac60780090ed63d6c92f816b08ae0eb42d8884b1fca3c7c63186330ad2067c46580f121da) (ReplayFast.packedGroup 6 0x1b6c934881c8067180c3d7805706aa3b3c06286c703660c6c090803f02862aac0aa814120fa48941ed82b31586206c4ce8c0f196600cc3e3800b0afe16ec040850322b2088410a82950e0210ec7fb85091caa17ca0a0cac307320ce43328ab3220e18cc31b85450c2248142f940c58f5e180c0d981550636050c5558121041a2b0401f805706aa00841e794471036267c61b80c50db616bc0a0874f15761b2486d80c30e1e0ce4005849107d905065f7882d0a96191c2fe94090be619fc23190d6818b2b0c40d899f186e00a460b8aab06aa2764015814106d6125c5f7824f0f1a2aec3f3869f01a603143a14155807e015c1aa87af0c0606cc0d683de82870554a2381590d8e015c18d820d15820d7c1ae8121158627643d78603079e05d4304882b1036125c4d287970f2a370443181430fad06b602284dd033f1714266417b836617140cf417582aa511c0ac86c700ae0c6c1068ac106be0d740908ac3075a00fc4ec87af1036441c4cf899d1b9e18cc61b8c0f0d9200a4424917707c21e3408b84f50db50566166831b02422b0c1d6803f00ae0d5401087af0c0633544248a450f1a2aec319869f02b22acc66990bd11ea151430885f514da1d120acc5bb0a86137440a866509ea50242cd816908c2041449282b32a22499c91287471f761e4a087d07510820ae4716403f863604845618ab902aa511c7ae803f0d92206c4d2899d1782303c0878c82807f0c6c0908ac302aa3d7455c87af0c0605d401f806502b2141c367881b134a26745e08c0f196621246d686db24d220d20acc31b02f62b043018175007e01940ac812115860554a238f5d1572015c4ec83cf0d8e206c4cf89a5133a30dc6e08c0f00523c7c3af916106d505ee0048bff0c0500fe0048699063604845618155288e3d7455c805706aa276440d89a5133a2f046078e7d1e3e3b1c423884915560e6418383b51cea1b84372803f0ad21a4421d85c10132109425784070a9e12ac26341758636048456181551eba015c1aa80210c060ae40fa8279001208f48828aaa82ab015c1aa87af1d9e180a087c30710910316258806480af0c6c3018021021e1e340629153288e015c55d862d1582055440b86c8818b015c18d812115861ebc30181750e5a1c543678ab9036616ec275817b0732111488380c50c661844340417b80ae1ebc36d85a924d2043c18d817515761cb430182bf02aa1e3401081b30fde41d42f285230eba019413487471f761e4c30884bb0d4a2e7a0bac1550d92015c18d8603288e2aec3168817158105ae0c1856b10de04e42e986eb114105a650a834282ab043c18d812115860554390870f1eb9055602b810f0636048456180210f5e109c34e80dd01ae05547ae879d25150556010810f0f1a454c301410f80ae1ebc2dd86030366206c4ce8c0f134a370418d8121158600845c38aab06f62b044238849021e18cc1cc867f09d61444a238abb0faa402c15286c907b60e1492f410f82422b0c91282b90bfa48946888a6915560e641b783da80af0c6c02b81ad1581015e18d81211586015ca2386c713b22a24304860b021e2acc298881b133e267462e8c37181e20bc8bb8e370eae0f12087c6c7151218042fe87af0c0606cc2d786470cfe144440d810f0d8e2a243058609063604845618057288e276430183cf133e26944ce8c371b82303c41791770e9e1d5c36488630e1e3d743ea410f8d8e2a2430586010c1217f43d78603063606cc0908ac31052015ca2389d91036267c4ce8c37181e20bc55d91770eae0f8408b86db0b5e152c323810f0cfe17cc2588ffc822f303c1fd8e370ad5043e0d985c51d8a397409084dd022e04b427e91a480af1ebc30182bf00ae41d2068c7a51c7d015e363831b13b2048456187af0c0613ac0d9839903122b046d3882f215e20c42fe84d10c161f7419c91bd1556206c883899f133a23cc6078e3f065e3e144248c6303060a1c1e240218f5e180c3a68057057e05d4010831b1582352c83a40418d6a1aec347825f004500863d7805702f61ebc30180210d92015c28782c503ae0afc0aa81750e7a41d408582050d8e043c2d785c9014e03dc1aa8399036617742e5861f20a60dc40b585ef03f6115c0c080a111d2244c49b81d10d0614443f289cf02d2010422484750d3e10ec38086fd03fa1ffc8ef85f50b0a1804068855d125e0ab20e8c6330cde258c3f887150891043e15f907501ee042c39e81b302aa05d43a690190d021a1c032878924be067429187e50e4a17bc1e68c7b044a490c0e88019021e119432384490a661a2c6c14205836616ec2f28b6d00ca067428f41d78f5e008402b8603057e055420480b3036641d42dd810b0bca03dc783806483ab2054081803b0b3505ee714807c82eb0afc1c38c6e82bf019c03e4155808a1cb44e782750459031e4af80c6821327044df8df1018f30dc0af86ba8187193c2318631281208242a7405780ae00841088603018606cc2d780c702f5030e06187f500ae05540c08021042205d42ff850f0d921d3430185dd0f02198c10d89bf036616bc0ea86650212075c204820501ee488c272861120fa0ae442783391096115c2e9930e840b19942d781b30b0e19fc2be800b0c660acc105884b075e0e642c980d683af1fd435a916d176e17f44db85871d0220bc005845706aa0acc19c83da83ab)) (q (ReplayFast.packedGroup 6 0x4244dc88b90cda228447e85391c1d035e22b80a112d60d6c2d682c50c3e39f406b88c303ce042491893531ef60a1418383ab119e3e942b5410988ae0d6c2d688f511f2238c4dc82f11b1642bc05e85fd0b3223f42dd8cbc81af0d6c46884331ef6401445c40cb9cfa1b8436f82030885030e09b813302720f8421987eb1cfa1704348843f0dbd01c601985ff0b9611242ee850f08ae02844c2835b000216b4162861f0f5e04447f3842d136a01c42d8930f01860a1c13e8e48818704e409b88e306b615ac2b488a501961a4c0dd8735104501c6019850f08ae17747f389af11e226d42ff80a1130a172c224842d00d208d44b5835b000216b4162861f00421ebc30183cf060e0ea41d5807d0a1615a434c88d500e248c409c80c30f1a1d0c24c80cb036e1a4c39a81c901d616640ef8539092a1724707849c81971ce480685c0818739f422186e480e308bc3a2878d1c9209441554069806617742878457014226144b580010b5a172c2ff861f0e9e3f9c4da89af1be201a42248c930a921a2c5f391af01d6078420685410c4e1afc1d5930e80d30004301804f9a6a0022000c0330bba17fc28782c50c3e00843d78603030206cc000878d03f21e3c3cb87950892013c364874f00d201c4065857f0b5e030c06b8457075a02841ad8e81261e26fc11f816b1369035e2d784a721b6153c0b440cb80e2177434f85ff0e9e1d0c2e48ff705821c1c06284b1042e1d1422b884f045e16c2038c5dd0bfe1d3c34f88150e8a1724117807080d3177434f85ff0e9e1d0c0278745045e01a440a85c900e30b04062807080d31a7c38c80690dfe082402e40c78b5e05a2038c457075a16c2027c69f0e1e1d0c0389317009e1e7491240718d3e1b32027c5bb052a15dc3ce8400800300042fe87af0c0606cc0c080330bba172c2ff850f0042013c03883671f7e1d5c4d78e47181e14444238b870c66115c33f85bb0d8e180409040718bfa1ebc30181b3030200cc2ee850f058a187c01083cf00e227044df89c311d602846e084570196031c3e787d500fa1d5415288630d32034c0a083b304fe180418a859901e216ec2a3882109ee339c1ed8c0701ae11b419c40cb80661774287818100e226fc05084570bfa1ebc30181b3004214440a186010b3216ec2a3867f05be01f434c8141104244f427b8eb7142a301c2e680dd0a06129a038c5fd0f5e180c0d980330bba187c0109177108e21245c386330732115c06580710a22028c33f83e10b76182c36340718c660e64065861f02220f3c0638070819717f40d984c10c12181492f859920fa13dc2a38545219a1fea063c60701a601f2038c8630e3a0f843ea88810505013e00087af0c0606cc0c080330bba172c2ff850f058a187c01083cf0d92198c3a7804f1c8e1f3c17682eb06ce0da44c38985130637046f880c70436303c7a090c908261fd434788471092053c21985cf0612223c2e0404f8bba1d3c2fe85cb0c3e14442898515009e01c41b4835b07c2115c05189c1021232dc059868508e201f42dd887521b619fc72a8a150b91028e8bb88470e562122038c82f1c9226bc607917710920a041da80ca809f17743a783671f7e078c4d78de3181e02cc42385bb1d9500060c080330bba172c2ff850f058a187c3d78603079e028c289851500021b243a7882d198626d44db83b3076a37c44718dc100e2142c3e888db0556013c127836704b221c41788409016602f42dd870c800300cc2ff8181029a145428985dd0a1e0b1430f80210f5e180c0aa88470d5a27044df807d06ce0da46b4893d000210cc02a8e7d0d8a248c39c8a1882ab00cc2ff8181029a145428985110a1e17749e484570f5e180c0d9861f004218cc31b863d0b9216bc33f800902824894363800102b205544b58bc1186e270c7df88b922ee122c4244159860e080c6618a690ad61d5c1b483e082ab14cc3198515058a1b9421d85570b3e24ac49780f1181e239c4da831522ee3efc45c871c80031aac224870f00010536019850f0bba4f2422b81438f5e180c010812181a60022051c0330a1e17740c087af0c0617fc01080a2800311242ee93c908ae0b1430f80d321b601bc09088470d5a35ec4e089bf06ce0da43aa893d08f2015445d800080df07b410482dc8003248c224812100ba172429c85d50bae22841f984a30d2a01bc000813a80bb16bc50a805c824318cc31b85c90b5e01762a7881f102a0172051d3c908ae06cc30f8111079e21cc03e874f046a034c0a080a3024226fc4e18c371b823f244184121a2ee211c31e863b0241028e439807d0e9e08d434c93c908ae1d5c3aa82c50c3e0f3c1cc8339109229a427489c1137e270c1b488eb1ad224f46e083e108f210cc02a87d5115622ec491886304fe01b418a8a25048a050c3a187b3089207fc36287390b82128c05185da828712848a78099027603fc2ed85830bb1050615c836f047a0972069c6990366050419c80d306de41f2069c1b30fce050c258925f01a601920a1d459229a002c263864d0be5050625b8341229a209a090c8730eae1d54038856b11b60f8415583690b7a1f52062d0db0d3e129c3a184b7097212c419c800b24be0532046c7970119015e213869d01ae0aba01fc69f0f66203a019c31b02862aac01f805706aa04843d7860303663b3c06286c70b7605041ed82b30066) (ReplayFast.packedGroup 6 0x191c2cb414388b6121a0a0c5990b9214c40a140f188b616ac29386f90e36194c50a8491137a145c16f94750536428c1a9401586f20b5c7168615138a005407880d50281039e07386e482d31a2c6d884450ac90576326800a82b305242fa4155882a440423e941f0a2a183a0a7c6eb011905362a585f2828745a425a4141849603a481b413f898e1fea062c4b9018904b640a94090b3611843bf892482571a942578742801300240a88bd2824315ec7dd802682130c7425a40ff902a0b6200ac2390bc6068c00a40f1803240dc0ab807f1d5a068a06ec20f00c9035e2a192c081a7115c19291cc8197116c3d58516818b107c0f740bf896e17ca053c1b107b21222050c6130fce49f415e876704ae0f9204fc223044a1cb40234073987e402403c406d900a1a9c3528be080af3cb43c88302807f201c80480dc806b12c43a4403383ee27f421a4021804e17cc0cb8de4802f18044d5400d86da00fc86d83390016054463040098296030c76a81528003005c00680330b92000428782c500421ebc30189911d9e00242fe87e70c2e184413982690d8e14c401a84cb0d1201f43a48b9f262e18bc8458234806b102484580b2801300cc30180010f5e3b3c0d980170b5a1cf40c485dd0a1e00d492f8457014225ac49b8913004226442e58181001a17243e5811100121abc65784490d921114642868b05160c2c3bc83d50c821632004c0330c0600043d78ecf0366005c2d6873d03121774287803524be115c05089bf26e60e64010899103021e341508851001618cc0ca86810e2e1a0c2fb80a70fbe4c5c00486890c5e1b3411a40098f1a00cc30180010f5e3b3c0d980170b5a1cf40c485dd0a1e00d492f8457014225ac01089910b9600342e482c500ae11243cf800880af1114605830b0dcd00d630992eb0fba0ce200bc0330c06000400b85dd013e002200bc033002e115c30187af00020afc01a84490e2a1cf405f8338806b00cc00b84570c06008400087c50066003430180210002057c0c089910b9218dc29b4017806600342e4850f0002057c0c086370901003600085b5001a180c00082bf0066143c01087af0302002404f85dd006a11240d98ecf0e7a16bc1aa80170d92015c3f785290a46497c03680c30c8e152c23386810f761f9c30b8a5080db172c345850f08ae02844b5877911d20e642bf82c50c3e044406280d311ea23dc47c8df1114224144dc8d2f0a661664039806d0f36032a039c53f0afe044406b807302fa18f400582990e8e12847dd85d90bfa1e4a039c0730ad2477c45680fe81af04dc09985d10ad620cc3ad83e081a7143c22b80a112d61de4474861f0c8a529409b822f01961d1c3cd84bb0ad20f9c456807301fe477a062c54102724e0a02bc5af0e7a3b3c15f8bd30f4618e432983b9058e167c98292eb18ea0e243ef8224802f16bc39e81b3006a0afc3908caf00ae14d405f8bd30c722854163859f0e4a005c23340c389721a943a1407187661e6c101848e80af1c8402b40378d46373201ac715057e06cc767873d22a602fc3d486390ca62062006c603000200d43d7400180661ebc301800100e20314089800d0b5a01140d985c51d8a00dc095915902ee17e432b852523dd00de2e281b31d8a030c01b400d8066031408980010f5e180c0d98559001a0acc66f40c5818a0022061c1770185031606985fd018a18cc3d780010c0606cc2e2868081a70314319803300e217742ff88430002143c30f87af0c06034c36486630e9e137441685c9135e18dc31f86410366171472e8c0f1d8a03c49779177017a15ac2b488cb01ae166430885450be9035e45b882d136a23ac471892f135e0b1429891b90ac61bac5d786b1112e477c178815d027d034e0628071000200cc01087af0c061c9c34c8c8f0d8e05ec35585dd0bfe11bc287861f08921e3c9e4845701ae1a643938c8f0b4e01140d985c5182a034c03289df09fa04b42e440d7858a27044df8d69186e3efc52c802910620d5c21982ed121a3a8c08483ef0fea1c2c10086e6818b00cc03885dd0bfe210c000850f058a187c01087af0c06031426e85b30cc611241a4878f0d8e211c4e089bf125e30dc0508fbf14b200a41ab88b5123a035a084c92f1142106c2b140d788ae24f406985330c021b142df855e818b1ebc00080450c0606cc2e28e5d22b2066c06285fd0739031600087af0b8a011430181b322b200cc03885dd0bfe210c2878021018a1d3c11a817b06921a6422482f30d8e1e3c9e4884708ae26fc10f80d2818b00cc2e480710bba17fc000850f058a00843d78603105a35ec4d7878d0f1e303c2248a4502f61a7c22b86c9054e0312061c5b3008a46b428040718c061ebc0108001021e18a46648525183d0006252800080d300fc2589221004e17cc0cb818c809f08f49ff83390bd24cc2000c001006617742ff80210f5e180c02783bb00d21b243a78009036623f41f183df0ffa0a941aa80710f1a3922034c001009e180c01087af00120eec34c8069018606cc0ec83e307be087492f89790da5030e34c80711aa6069c34c8069077607641ef925f12f21b32038c0690776263a034c2430f721d12027c0010c06013c0198069046a17742878457014225ac00085ad0b9617fc162861f00421ebc301844900e201f43aa87570d32030c06b878d0e8a08bc91888f511f2)))) (q (q (ReplayFast.packedGroup 6 0x3d3c881819b0dd21c0202bc2e301da2ce45878afd12ee015a1cac0ed19350e4e1c78b0a87172b1c5648a5b159d0e26606821881af205434f9182801700042a185a305860374332881501ae15cc02385670b0e002c10592b483eb2bcc58b81f5160d0c068da8300870f17f42a586470bea17cc8c486830cfa16bca68430185c620b4417816515aa2b1c5648acf0052015e20a80408043000461f84b900ae0e04010428181d2192a11dc0010a961a7c40a8928829318cc34041458002030c61f874309621d140a28065050208ec0568300828b030c0a294290291062e3cf87150d3e1d0c3a28ff718fa062c7a741cd89ba07321c2c06302690e0e38d845b0df2153c28d41ff8b6e07fa1bec00106f617d42f980e9028a12c4325437b8002131c0f580b080d3151434f80630c3201a2041c0010d2e3a6203fc08300fe1732118c0010a5617141b080450d82127c271823084db0abc3008914824b000429587130b8a011401792d304da11541bd80d502490dee3d4928500150de60d5864d0d710dde75287e11851032e29380cb14290dce000807b13210da61e78ac906d21d5c39f40f3836619442d785e1260a03cc91c4011859a00421b8cc5100010dbe50081ad16210da64ee8ad5159200a40b04367800214ac39685c5005e0114365849f07ee1b040ec89e714250d6e9678000867b06b454b404980020afc0d9873d00923b3a11bc18500010566323854b0afe1efc5248c630f1a1e6c06187450e86190c25884b702fa002c93382370fce056403240618fd621a200ec6470a961e442fd861701d246cc00e40598c26018402c4057800212e402b40598d320cf425880591eb652ca02cc0810c9201642fb4353800207dc36a4195832a27a219ec0630d323d6c258922083334c5c0cc8430806700040fb833d01ca3d6c01940e18f1e038208ac11506650c5e00085b7062d0cd600085450c3212c43c88334815f000432381011bd6264405787e6869b000407682bf039602847dc821282c30b8c85781612159084e3a6821301d9037600081f303d6489406e41dd80020afc0c285a30a86377c17c8c590a52188c27981dd035633a43f78f25013d0d2630c8fb083a7000403681d31002525409a84b11e59074e000806d057e202451e8c3f03a612e479685df013d0b8e1718000868b0dbc7354341857215c483a8d531f25013e32386990686018c1a0876d097212dc19c804e8687152c32387e7061620e2196c3e101190c6e27885be81c31d5c07087d0809f0dbc0278e75027d0c663c7917701450c560bd882500150c3e32083b110950c2e2a5837281470f8443180a2861308341af90d285531e9c40882a914062162183d10d1b250bc625a82ed973a1722175cc25108d004e09c801285d32b445658ba1158d0b7e10590a085bb1c241fe87610a6a10120e0c52b03810b6600485fb097212dc16f88028593187430c8064858f020c3d183d68563060c2ea4015802a0ac2054c01501510b1600a8ba683d300540f440db802a036a160c0151b1d0af600a8594856f00544ff42b3802a0c3a157c01510990ab600a8666855700544fb42a7802a4f6214dc0150c410a5e00a8776852b0054398428d802a3d52145c015246d0a1600a84ee850700544b94281802a0e4a13fc0150cc509f600a941284f300548294277802a282213ac0150bb909ce00a8aee84d30054553425d802a2c5212cc01516ad095e00a8b4884a300545af424b802a2c0a11cc015164908c600a8788844b00543c54223802a2cfa110c0150f01087600a8ad881171d6c045421b8d4e1ca2101c99124d6080a10bc009069a2e5c19c8659096e17ea10ac75b105e097c35b42118c7a0ed4425420d986e3ef434588610bda08161d690d0821f168c30886470e2e449408742038b6e3a94a168bd28403204438d805107861d02051c0a30fa907fe2a1866508b60dda0f7c79f03dd07ee25c874a83f31c543a680ed0f3e454a0faccb3181e14e485e910d00ea110414682ee83df14ac38987e883db15ac0468c772015079e132807c83af1824225410d8c0204340d64009829638a400441ad835a206a02ec8150f3e1c5438c803700b906b6001899e8353191c2a5859a834717cc25c813e831312e43fb41778f3e1a7c389852b1c9a2fc40c582b700ca1f9c0d88f190fba05720b9c01516a1042e19c8773001500560c48014816f08d42cc80b3285d00560d18fd900fa068c00080b717da06b400a8065021602ba00ac1a3002a000464b8bed02e60ef41df800b07760e0c4bd81a902ee20147fa90831c7a3ae46a98858839b1a7c0eb871b08b6205432e81cc83c7150c6248ec283c33c7c69541d78a961be434f8815052e014481591e703a312e42fd40bf817e17d40a8800a82871c6c0a141c98ad22ecc852410f8a9617cc2fa849927ed02d623080b4818b151406240d98dd61ad200ac1a31fb22d4c00081c901b2206c4ce8c0f002a5044a3c40d98002068c1c18321154203640874015834600548c6418d8a663ad200ac62b03463f6400a818c839300040d6c1a30c4a325a008c0111281068e0d18602834f40ac4e5826717bd068e1a282e483371e7c0cd406b8a66305c035419b902a25f20cbcc3f01aa0bfa035c93d0abe01ac80b419598ae27b20c6c37910750626685800083034514000417b82a219342fa41758a96) (q (ReplayFast.packedGroup 6 0xefc0f08a1c80b7001402d4015822200140ea8015015a02c440d899f134a267460b8c371782239c659819501ee2d2c56d8b2714162c5c5828b590b024e8449688671f820f8407e806081ef001440d899f182e06544ce8cb3181e26945e08c3701ee048c5a28b1d161a219c7f28e370cc2142a091c005103626945e0899d181e32cc07b89170dda3c7c57f825326962c843cc8075080503de0028ad115aa2b2c563878f1b5a2122058c005002a018c5a9800526f1018e00085af03ee056c0d980b100c61dac36984db09c21094391867f032e285412081788163000493e80b1100e3d0a058c00103ee49f47a19483292a30fc7ad8065117e05bca3e838d0799007600081f70c8e152c02c927d27963d0ca4a8a2d05320072056c00103ee0404393856d014e3d1c0588e6703220d5493e869b259a10ac05680bd06a61d3426c80f70246009a00ac00103aa001400a805d050a04040ee805b036a061a02dc05b04a1061e40d899f12be327c61b8fc303d2061c1a341e985c6206c4cf8c3712be2d1459b8029082a1d3c0d7c0410059061e171881b035e26746078b87148a0eb44cf8c371f86239c4af86ed1aca21bc3459093030e1e8413041dd856e2c120eac00503762f2402e803326f106ee17a8000836b0b8c298881b134a2f044cf8c37182e257c4ce8581036a2d2c5a08b5918be1a2c025821505a6008a0dac95f193e303c61b83fb061e0e5c5a283bd167506be30085330122440459d41898002209425b86170c260a042fd416996962d04582816916b1037e00080e305ce036e000807b0d3e01a409a864b0c3a0082065c00100f60314034826e813b373c50e40838872062411d405d864207a202dc25704fa036a002c001000a032c08f848328de047438a805b01060a4c19d8db703ee200461f874d0f060fdc04e8303035e4b2c1aa828b047e18cc3ed405b8002032c002848328de017408f811d0e2a06d4092832100b6206c883899f0c6630dc1ca818b0d3e1d34714882f01be0d543cf8ce3051d06d600083330b76038c1739089100230fc94585790bfa4b141fb8355096628c202ec001023e1c5408e88150b5e207c02e8c3f05260e544df8a490f7e18cc3c6819d83aa00dc2a7412580021c5421481251c5208c20aec633047d032e00080cb000a1c5415f81851792029c0ae804703961fc43f987a9018201ec27281ab0b4a40620aec001073a07e41bb89911d4a0dcc1aa927d09ca1e343d4882f02ba0de20c2c001057e1c5408081850e7a3b3c93e8529112226343d4819d0ce105766608306819700040028715073a0afc05780cb008e072c16f822d0fe21fcc50a879f0f5209e436e8fb88153000410484be80b7001436b87cb1036267c4ce8c17032a000c0fa40058002016c241946f000a0564054831f158a2b9c572868b059a13120acc001023e052619982e701c616ec61f9089251615e496283e905c90016000811d023e16bc002872103ee056c81a8e99013a0c0c5ee874d06aa0a2c0d78149047d001618f8001023e04740ae85af06421f2c56289e115ce2b9456f868b10360b340d6800520ba267c4ce802f0e5a257c61b8c0f0db20b6c57481a90e9a1ff40ac415d800216bc19982e7053e038c9148f7f100230fc19383f70b2e0aec96286330ca619ac10982b4823b0c7c13940a999520b9203fc6330e3d001656e82e31036267460789a51782267c4798c37182e257c5628ae515be1a2c5f489771f7a3f0c1e08261075a00140dd910703061eb202dc05b00fe029e190826880ff000402d821d023a061405782a7015101de324815c80b7000402d811d00ee029c5e48d2b261a06d44c8807f0e9a08320dac2e91036267c4d2899d12be30dc5e08c0f193e0c2203fc2bf0a563a9439685b7040603044c686790cfa01fc3e440a7800201dc08e805b0f96044408081850e7a0e640538b4b15b62c9c5a081b51609029e883810d0c6e2c1a03bc001023a0afc0ee8bc9067a029c295872d00ee206a060c00124fa377c614937305420302053c001023a077419e82bf008e206c0e5899f12be30dc417835518520be40d59373079a31ec150809f014e077c70686b716710cf600082bf0e9a264402381cb069a193410941dd8002047415f805b0202061439e8ecf07320d541c0927d0c2614a433886330c9a0f3410992ab1c5208fc5a94077933e267461b8c0f105e0d543f8807707b9016e3e5805b015e037473385330c02332c01283210679037600080af057e150c2d182c301ba077404f9373243a31ec00c81ab0bca09ba057c0010b5e06cc39e8ecf078a06741e6927d0a52325480c405b8002047432383c5021e02bc023834d0002011c0e5811d057e206c4cf8c37105a20bc2fe83550d060be40d59373079a31ec150809f014e077c7068b0f00b62ce21e2c0010f823b3a1e1c00101422092106c81b133e26944ce895f186e2f046078c9f105a2fbc3038ac91616083458643bf86422a421decfbd07810a662a584b9093216820b6c5fb0be605b47694297800230fc25c8805057e3a740fd874305321d9414b43b58a421e8c3f643b3852600021d8c0010e1e06421d7cd3502e509b6136882c8207040c0fb804c875700047ad83810d2e1c3c01e819087530e644259038873b00043848697067606440fb847729061e0a0cdc70901061e7c1fe8f291706) (ReplayFast.packedGroup 6 0x8c12c822304ee0db41e782511036267c4d2899d12be305c6e089171782303c0b980390a660c4c156941f017a0c0c0ef828d1e82432436b8753090a45dc1f080a3121a045c3ca87cd089e47f201cc00104a20404125822300720ffc12b82c5007a36c41414049800200141b6804900bf0eec8094057982e30dc0b040498002008c08080051be6221c1e7811100920dbc3008533000a0cac40d8dcf1996267c4fa8af90822305c61b81610eae2fba024c001004604040028df3110e206c4cf895f182e30dc024813d26fa182c02b40498002040401180051be6206c4ce8cb3181e26945e089171b82267c61b8c1712be221c1e7811100720ffc0ee8c9f007a0a6c298816918ba160403a892d03d2111476383d501c20c6201ec00106da0b5c2d786470686017c1a2823d03e60ae496283b906a2525411681191cf500e6000836d007a0032011c0011da20012008c0010a960db416b8216800b004408f8011023a0004011829f03ee00e400080050b5a1804544881b06aa267c1818c17064500e6008938880470444008811d00720244011800101c60b9c19985bb00924a2c2bb8579187e0fa496240918022001403382e48093004417240398022047400285ad00721c140df874f0092369c1364049822a000201cc3670009008e008881b133e30dc00285ad06de0e2c85f82af01720e4a00dcccb004a06b2008c001000a16b400d8011014e399c2998601004607dc40d8ccb133e102461b84ed127220b2011c0050b5a0044053801b1cce1804986809d000a004498685ad014e006c73386010a66019c148859d01da34ac68c832115290046000801b000a00440fb815b004600e400081b303ee04040b983110da60d0498b819928b207644bc4023800a0044011803981de0eca011c00100460404002801b002207dc0ad80f3022216b41b7881b133e305c61b836900721024369874d056620b47ad89988073206c4ce8cb3134a2f044cf818d0072432c60b8195161a2c1c16686c5083100e65798af50c0229e2008c0010046040400285ad00220874111824b059a03cc11c8167075e095a008c005052200040808023003600142d6838b01e6206c0c6899f182e30dc00882ad215e180405e83551a7e338c47e40238092001200dc00100360a7c019850480370014148801b037634ac05383bf143a4c34345809100720b8c3a780050b5a0c841668a990a72227c7a591b9135e17f430386051f820c5c0db80228123000400285430b46194468282c3070a1bea00dc00500ce38340dd80a7261a03b400d4039800a16b419082cd152a059c54c401b80020afc0168d37002a0d540ef880710020be404f8a2d24390056000802d14c234da002c015023e000400a848328de047400d80ad000a07dc1b082930d2e1c3c19d8db7009a201c400874d262e4b2c01c878d04161efc66189bf0bfa30dc13680770be500160568015023a04440588005063e0242002c015023a51bc24180050e0a06fc40d91070e9e267c4d2899d12be30dc6e08c0f071237a418f873b15c2010c56f40b19036005408e80050e0a006c26e81bf0e9e02b44cf8c37217e09b41c340ad800200540a4401b802a120c002831f003501863098649095217da021c30f072d007e3d984b7136500561e78005002a018400f8bc9014e399c1df8a1d01624c3440d80ad0e9e373c4cf89a5133a11bc016860b0c12257c6e08c0f06ba08647f2886307c21f4460489270f2a010a058c697076102b61718a1d1cce029c986881b0e9e373c4cf802d0c1618244af8041064213e200fc00100c200541e78005022204040d980b1015a024440d821d04a209f4111825d04b2092c1538239134a267488383fb122e303c31b8641170e45dc04685691286220c00f8154815b00040028101002a01840d980b1015a09dc10e825104fa088c12e82ab04b2092c166881b220e267c4ce88f3181e05cc8bb8c63010614cc10283132202507c28585cf06ae0cdc12a8e3e81630004080869707661c3c19d8db703ee013440083ab0566138c9659137117d024617180051036267c4af8c17186e0c040488b271682282c58b8b05020e2d642c0874f125a06ba048c2e31036267c60b8195133a303c4d2891711e630dc4af80b11f823f9404880b500523f0c1f083ad148a045c4378af51636060c20a874f008238fa05ac2e3103602444ce8c0f1fca267c61b8fc112be0a545798b0b0e9e00b41af812710ea3022058caff16762c4420a89771f7a3f0c1fc40ad8002040403080150b5e02b434b870f020502b600082e30202018400280ad15b62d0458b810716b21d3c40d802d1b9e267c1af860912be0102056c001000a040403080151036267c4af8c17186e0c0405683890122020c587937d1f86015a056c00100c20404002881b133e257c61b8301182e044400a8a011622000c7e1808300ae4df2041c6470002040404186130615018600082e3002a0f3c002855500f60c340dd8bc9014e4c341df8a1d0e9e018440d899f134a26746e7802d12be370460785fd06aa0d7c1ae91171fca378401f80910dc621d426087d7026a049c0108afc801700040dd85430b46002c912862306fe50f405a826e80c300040dd80a7000a287400a830d261a1d3c6d3805b800220b441785fd06aa0c5c841801900e50056002805b002a2f2440d899d181e))) (q (q (ReplayFast.packedGroup 6 0x186002802b0036005444383cf0162008c1bd831500ee1f9c0c483390689008e40d899f186e1804011882c8013001400d809f06f6002416c80ef0c660ea202ec171042a2ce202bcc29057e042c0d88e29058d00ae1db824303c9008e2998601000a0cac40d8a891996267c1318025099e015a00ac049004600ac706800501620052011c005016204d404f81f700e6108c01f810700461a9451c84af080e11442d681bf02ae02040e7846a804700140118049102602c48c285ad013e05fc14e8107037e01b435484d502ad008e011801b00b9005600a8b388047008c024c01b24e5008e015801b000a07540ef80231c1a34dc98640318b460832015c0ed003600ac3a780311636206c4ce8c0f196601241e88b1b0b5a14e4002801b0162027c09a81bf077607dc0f2803f00da01cc0dc8147012501263a78b370f9603b400291bb13be35e42a286330c220c540d18091043500c601587cb01da006c018805c805703b400d802b00ce2a8c018881b133a32cc024832915d501262d68b210a72006c00280b1013e0674083803f019a070a018c005003602c42a1918510261a941018327185640ac0ca402b8056006c50e402b81da006c018802b023d00c600d8023023d00ae076800502fe07540fb8451042d008e2a180050162027c09a81f700e6108c22e833905f1006e018801b004604b4118873f2711006e086800501620ecc02485ad004604b400d81bd28de0184379881b0a6200b44cf899d182e30dc6078cb307f600ac014807502b601842988023103626746598c0f00ea267c61b8029005a305c01583fb12be00141958ae502e201048bb825b082a09c2030c061004635c20dec04900464e22096c10d000a02c41d980230472006e00d80230e09043608680050162076412081e1000a02c40ec80610046006c2d6812d05360a1437981bd28dd078600280b1021a08ea0dec0230036206c4cf8c37005204340168c17005626746598c0f0a6211a41fd807502b70e940de412d800a02c408680610046006c5ac8aeb14022d14590881b005a267c4d2899d06aa0d8c1b28bc1181e083c2f583c116750436086874d00c2001405881eb013a08140f0815b029a1b4c05e8409084a4c5c40d80d5133e453460b9346821b008c00d800501620764690812d0b5a08e40308111021904b600d802323760c7c234406180c2001409680b10477352c1074061800a04b43a6823b00c202c404e820f040a07840ad814d06aa1b4c212931701aa453487b8b0e847708ec30981e08477191c2d7805f0cfa134c0f0412d847604b411882419a4a008c300854c847708c4096801b004604441b782398e9e3572096c5af000a191c2a5812d0046006c2d6831f058251ba118c00501620762090c1950592151409042238162151440440ad89fe02b20d3d14d01a900060d3800083c7078c000404185c6010201fc03f00010036006800081430284000400f801e0002036c06d000103fe07f800080e701cc000421d84d600020d2c1a50001085e1658000842732a4000420f9e8600020adc15b000108361078000840b0d8400041cb83960002101c6bd000107de239800083eb091c00041f396ce00020f8cdc7000105fe0bf800083d70a7c00041e9a58a00020f2c43700010786719800083bb09bc00041d9866600020eacca7000107161738000837f30bc000407980f2000206ac0d5000106de61f8000836b378400041b3a92a00020d7c737000101ee03d8000835b0cec0004135826a00020cece170001040608080008333107400041978db2000204bc09700010656133800083231b04000418d8ff200020c3c67b000105e674f800082e710a4000417185c60daa0b7cce3000105a60e2800082cf2e94000416197be00020aad3d10001053617f800082934f2c0004127a1120002092cd890001048e9698000823b49f400041199e8e000208bd149000104568a58000820f3b7c0004103947a000207ece6d000103de630800081e736dc00040e581ca0002071c0e3000103be5c4800081c30bdc00040cf85c6079205cc303000102d617e800081630b5c00040ad85c6033a051c3750001027e1b68000813b07dc000409183d6000200dc01b00ce05cc00d8067000a02440f885ad0f9604440868b0e812300042ba87ff05ae038c844928b138a42e428c899710a6314a030c0010b5e038c7bf8543069e10bc8b9401b8002001416b801b000207dc0ad835a809300043088545211100f63a681ef01d9006e00d80318046047200dc00100621f2c088800505ae0ccc0248001000a0b5c19987cb0222206c4ce8c0f007a0184300801a80c3000438a800505ae0ccc0118adf074632ec85e88490c662c1c3c685af102a0672024ca0d035a2c5a01ec0230222206c4cf895f193e000c9c4401b8a66006a018c005006200e40b94031807a0004002803901da0b5c199881b133e257c61b8219027a2c3c59c82e30c1200b40b2804105b60b54207855b0936097c018905c8073000416b90ff001200e43f384c7004e0c542588170807b001401e80ed0091017e323814c80930494706872d008a1714295849f0812093201ec0010e5a0114360842900ca04941a1800900c2070201cc0010012091437786a722921d9401a40238002001416b836d1e860004002836d00be00040028df3110e0404024824b0556) (ReplayFast.packedGroup 6 0xa8a035c05f00d601bc023801500421c5415f81cb03221fc43f383790f5101be000802102ee01f2035c05f030a008202fc00100fa00842a58647102a1a7c3cf816d097206dc404404f8002079c01040278072066a00ac00102be000402f84b502260054013867300d60bb2013c001004e01ba011c0010ce61514089802302a6013a011c0550a8a0d5408b823f0c66008c09f4015802a01ba035c00100d601be000805f096a01bc18e861a80df008438a82bf00f6454c3f98529018101ae01088150a8607d403e405f8002019c03e40218002057c010402f80aa0d641cf813706610086000807d0426015402b80010042186c037823500e2172408980730c6e166430080610892355c2e5852b00be0cac345872d005e10f488682eb06aa0d8c1b289c1137e1d343ac84790cee24f494388bb202e04bc05280f7027605f41e5402f8002015411a802100e2172408980730c6e01bc2cc86010a72017c195861b08921a2c3c687990f3600bc25a8bc5088e11ec26188bb124601ac0eb89bf094642f45dd875b00e900be02a800100e2172408980730c6e112411a806f0b3218046ab85cb0e5a008430d806100be02c40e0802f008a05cc2e2867301021cbc1fb8e291daa32ec8ac83b501aa271c0d082a5016a21ec1e9407580ae01541d386010a661f642b589b5135e022c49789010192158c0ed85d480e301c4010811e80e701cc02f40718002017c05880210c36112408981d900e601d431e863b00e201dc03e4071800201542cc82350d16172c05980710ad215ac461809120822fba048c05700aa1d6c0458a5d06ca26d439a8df1059e033c5f44077816207642d7852b0e5a00bc0228173093e065c2298e290722069c094407580ae0154000859902221f2c2c78cba80e70004013405f8042047c000805500ae01bc2cc81130042186c22b83a106b2112411a868b00be1724298832501d60b8433b89af0c8218fc47a89c11e76297419787bf01160a1c2b5405f8002015403785990042186c22b806106b2112411a868b022615fc2d783250e6a152c323807300e201d402f85fd057a312c3cc89af0c8623c40c18e3e80bf000402a86470a9616bc22b861b104a017c2fa8499097204bc0ba859f124a3b243fe810501221d345e9814480eb000402a861b08ae0d64524897f137e17f447980d080e714ac396802f008a127c1fb8391198e17ca037c02102b101b608f806781c607140ec85bb024e4a2c0db857907d207a2010c021002b000400a807c8043000401080670b321124089806f0b9218dc036406f80aa00042cc85330c0208d4089832500da18cc0378ea5132237ac27280c080df00042cc8b750b9501b6000805500ae14cc11a868b064a22844a2860108ae034c80b878d0f321e6c09981371d4a15ac2e5808b2059019e0008021022603742e486370a7208dc22482350d16046a010c001004e000403e8001064a00842cc8449046a1a2c08987cb0142019c2e486770a6227040758941122224dc4b5806d096a0de407c8bd318163a9422285ca80db000429881110202172c2228441051238dc1ea4067814202bc2a5864700be0f0c2fa830b06fa12e48159385023a05bc05d402180020084013c03900f90086000807d0002043c08984510c2215140818027100a0a5c010876501810186000807c80bb000402a8057046a3f0c7de8356804f00042a28457046a04d430c84b10eca009c0e98335025e0d544ae88f11c7d015e000861e80ab000413a404f81622e5c07b8c650be9012622881f0800b204c2a780968003000402480fd000900fe058809d035a01bc3b58f5b098e045c0a5815503e22e5c008403581620eca018c6990162013c1a180a3047a23fc601402b8162131c0bc8245040e00ac07e811713d500ae34c876b0069006e08b80b10035008e30c84ad0be5006e07b834b029653a2000c01b0002029a00fc0a3047a26cc2f481ae801b1a7c01580b10046003418a89190fce007c19c40158056027c02b40018036047c00082910029008e04f84c7048a1bbc73a85f1060a0ce2000c0010091002634f80b101220824246400180360054000881b133e30dc00283cf110e008c1bd8505000a00ac006874d105a17f418a4001807e0024000801b103626746598aa1163e2ef45a94009802a006c002811f0a8602c404f817f026a06d405a80790846118420384d70061000600a803f00020024110800500921514058809f02fe04d40fb81b50c320834039856f095a139c203847f0be500062a280050036205402e80ff04462fcc1a486a1022e000201fc005002a006c939802d8d3e02c404f817f026a01ec0fb803f034a188c10680730ade12bc09586f7080d009603d800c802302fc0138c6509620662004c04900aa002400d801501da00b440d899f186e04f40b2895f0432001404f83cf06561c5444380a9004618240b8824f02c203a40a8815302de1ea43508a3104921bfc22f8c7b03c9002602a881b133a32cc6078005110e0094008800880ab015400a405d8a862054058822303c603fc350815302410156002809f00f60bea012c5330c020014195881b00462a24665899f06ca0d8c0128c17186e24f4856882d099e015423c8923117642441f5831a802b012400a8005079e221c0308e0d01da0014195881b005a267c4af8c37193e04f4305860900b9)) (q (ReplayFast.packedGroup 6 0x37c44758cb7013616248ef86410391006602a800108ae003c2a280190c36470c7648633025e18442fa4019800a151406f807b01b6011c03480e5026a077403280e101860ae40b486f10459005e02a80050002044c00781cd0b92005c33980190012131c01085990056330c42485fd1382068c65b86330c9a35340c9801b096900ae0008113002e19cc00c878d023e006e00280010012131c30d871b0226011401589af181e32ec31985c50346184c3f3801b04560cfc978402b80aa00140228009098e1c6c007882d0bfa05ec18a8051044e082c8cc402780aa015c00a89b51382297466780291c6e0cb2010c005018a01e40a98023032a0b2200cc01500aa00040028003002e186c38d8235001e1a7c22b8325071e0d648e989af0f1a23c418e832f096a08bc02281730e9607ec5cf8745024612c406a81e90449005e002800d000200140038055039a172408084b501f211bc11a845701960c942cc8531002e2e1c4e089bf125e32dc4508c3721ca162c1f8890d0096017200bc015000217242cc8531096a03e411a87970f2a004c4758cb71142477c0a0808f175d004e00a805500ae26d44e08042801f005402a800500021d343a781ad0469001e36b800580c2015400080170b5a003c058800500421664300882d136a24bc0038fa30812059a007c0150002015402b8449004e172c002800f0c3600842cc8601105a26dc6e08131085a26bc478853308ae0c9401980eb1d9200bc0e386910025005e00a8055000200140108599000e003c30d8449022619cc00b878f1986474c00c860108ae00c42638048800b01540008057000e01f434c874d0892009c2e580210b3202743698409262e00ac2d686010e921d0c117878d0066453400285c9088a3e8c226892b0c6a2fac6598e4f1aaa039a019c00100aa003c30d8457064a0d641cd93c7189500ae000801500ae0154003874d00fa1a6404e86d308121d543ab8449004e172c0108599001e186c08986730f1e21244e089bf125e35a461b893d1cfa29741ab8433123a1c2c453802b0c0219a405685628057000c0008021004e001c3a6807d0d32027436993170e8652cc179850d004e008498b8007013a00cc2f985f7100e00ac9c2814c80670054000844902261e3c00785fd09c2045415e4027800201f402a8001000e1a6401085990e4e0dc40f9874d0812108400b85ad0c0200f200bc01500aa0004003869900421664007861b0892044c339878f1986474c3008457005600c42288c06800f000c02b800100aa0054224823504fe1d3c34585ad00421664300801722da20b416882cf081e105c4da89b7135e001c6b48dc10156240449185490d7e128c02a86010a660ac48d44021800201f4007806c803b000402a8015046a16640598836801f000403e801d0042000402a80330b3216b4300809d11fa20040d9800f06aa02f464588308043000c00a80550002112411a868b0e9e00742d6865b0b9214e401085cb07fe058c2228599037612d402380f91a4e414449b81fd12be37741144021802a0154000874f0b5a23f401085990c02005c4168325136a027c497818c804320040e78134803b000403e80030002007422480210b9609fc00a800300aa015c00081130f1e03f401984570b323c7c1d686011382021c688892f1ad217241ae8e7d00c61f0a00ec00100fa000c02a801500ae000422480210b96044c3c7827f01fa00cc22b8599064a3c7c4e089bf196e35a461b8e7d0052219c7e18fc10e1610cc4a086910b8200742e480fb1d55007602a8057002a0004001827f01fa044c01080330b320c9422484571e3e26fc3c789c11ad239f461b88670e1601640a48fc100523f0c21989410d2217042a5801d0c8e046407481d101310086000807d0006000413f86990002061a00ac003000217fa001c02100061a5c38482a90002015401a861b000600843848697002a166408980390b9214c401386010c6e459a013c00100fa00ec0108027000500ee000807d000600843b081ee8073000402a80350226008400187090d2e00542cc8815009e19cc02f85330c02456c424878d134602740264035800201f40018021006a0b72001c00102be000402a805700d6186c01c80150b321f2c089867300761724042899b137e03e4001403b80aa000403586730226186c00a859900721804010806f23ae20b46618633136a1e34569892f007501be02a80010042205403586730226186c00a85990072180436b87cb0e9a01f434f879f04ca01bc059863b0c7a3e8c495892f181e26d44248c4b10620bbc22b835504f6129c2e3854f01ee179c063811e80df000402a85991976087c4df406b80aa000403580150b3200e43008071016601bc7d14071800201f4010879f1d4901be49789b510660d540108715057e3b3c61480470356072c3d487f080d701540fc8020807b2ddc7d1403b81663e8a01cc03900d6047a01cc0010b5a01ac30d803b007a19cc030800100aa16b42e4811300421b5c3e5803908ae0c941ac806f0e9a3b2479d91c323a6060c4d7863f05de23c4143832e80df00e40c58020807b0154000806b004200f403e800100aa00842e2852b0c3616b4089803903de115c714807f238500ee000806b004220542a585af02ea06a42318461020a00ec49280c70dea01f401087a90b5a00e4a149267078e) (ReplayFast.packedGroup 5 0x61000a1a7c00188110f62000438780f30816340496580370b220fdc3998201043a10c2000c055002a000411a80030b5a001c2cc85330c02002c002800100061ec4408871b02860144004861b0e820c740c784b5008a067a004c0051a6a000a003c001000a000c69a80670212186a001c003000a000402a800f000e1c3c0d6809d12c20eac7ad8009007e049405e80e50e061662004c00300aa00040028007035a0eac339861b013a1c3c089800f0d3e115c004800d0b32474c044878d0b92121c1c1804c801b000c0008005000e06b41d5861b03d60422004c003000a000402a8007035a0eac30d845706b20c94339870f0226003c34f882f23a626bc3c688f1065e08bc0fd81b70301001e000801500ae0154089800f046a001c00685990a6618045f789b5136e26bc6f8892f1b82303c4809177042200242e580b31e8200740f685630d1e230448f80d9019e014c27f400980aa00040028113000e003c006859917de26bc60780090022186c04280f10b91004602a80050002003c5f789b5196e1a7c08084b50706172431b8d4c801b00140008113000e002405880d70b92019c01684b50ce62e72004c001002a015c02a8007046a044c007845700121664299860117de26d44d78c0f11e20c941d68a8122ee2e1c52282d30422318c046816b119e38fc19b835d0465002e6fc85ca80130014001800108ae001c11a8113001e0c941d6800d0c360024033800b05e1003602a801500ae474c76491c3026e04e40a785b880130004002871b000e044c34f800903fe1722004c055001e42f44df8c3700b5001e002800100aa08d4089800f002e172c00380110b3202cc00686730012330c00d8848801300140008009098e1a7c3c680130b92191c1a1801f0345004e0028001002a01540048235001a186c263800f1b96009c2fe86090c1637c40d1804102b90046000800500aa001c00484c70226003c0fa80250ce6004c3c681930f6a330c0a885fd0021004e0028007004a0024263800f0d3e18440118315048607ea003c0150002015400b8113001e115c19280190b3202cc01087970f2a001c009861b23863b240c186428043000402a83ad046a003c6618b870037182430589c1137e37c461b8041105d004e0028001002a01542e582350b3202cc00787970f2a001c2e48647010612d40098df1125e3d0435a81df0fea37e42b085fd017a0c2c08e80b88027000400a805500ae0eb411a800f11ea26d44e0802900ba3f0c7de882f072e2914466804101ea060c4ae833711ce02541194007802a000400387950f2e166411a800f0a6202dc009868d0d1e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h44 h52 h53 h58 h59 h61 h64 h84 h91 h112 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u92 := (R u28 Z1375 28)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2938 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z913 27),Z3931,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1681 65),Z2335⟩,⟨⟨(R u71 Z312 71),Z3352,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1118 7),Z4008,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1827,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z501,Z3620,Z501,Z501⟩,⟨(R Z1320 u122 122),Z4110,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1994 71),Z2643⟩,⟨⟨(R u7 Z700 7),Z3825,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1519,Z2181,Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3100 u92 92) u122 122) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z996 84),Z3952,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1722,Z2365⟩,⟨⟨(R u1 Z377 1),Z3410,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1156 71),(R Z4027 u53 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,(R u121 Z2528 121)⟩,⟨⟨Z568,Z3665,Z568,Z568⟩,⟨(R u28 (R u27 Z1385 27) 28),Z4128,(R u28 (R u27 Z1385 27) 28),(R u28 (R u27 Z1385 27) 28)⟩,Z2043,(R u84 Z2686 84)⟩,⟨⟨Z739,Z3860,Z739,Z739⟩,Z1538,Z2222,Z2834⟩⟩,⟨⟨⟨Z141,(R (R Z3210 u122 122) u128 128),Z141,Z141⟩,⟨Z1043,(R Z3970 u53 53),Z1043,Z1043⟩,Z1751,Z2401⟩,⟨⟨Z425,Z3489,Z425,Z425⟩,⟨Z1213,Z4061,Z1213,Z1213⟩,Z1905,Z2571⟩,⟨⟨Z607,Z3733,Z607,Z607⟩,⟨Z1462,Z4152,Z1462,Z1462⟩,(R u57 Z2083 57),Z2745⟩,⟨⟨(R u1 Z804 1),Z3883,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1575,Z2265,Z2854⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3263 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1076 6),Z3990,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1786,Z2424⟩,⟨⟨Z460,Z3564,Z460,Z460⟩,⟨(R Z1263 u91 91),Z4092,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1949 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3778,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1494,(R (R Z2141 u44 44) u58 58),Z2780⟩,⟨⟨Z854,Z3913,Z854,Z854⟩,(R Z1637 u128 128),Z2304,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z928 84),Z3935,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1693,Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3375,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),Z4012,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1836,Z2488⟩,⟨⟨(R Z521 u91 91),Z3635,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u28 (R u27 Z1328 27) 28),Z4114,(R u28 (R u27 Z1328 27) 28),(R u28 (R u27 Z1328 27) 28)⟩,(R u71 Z2002 71),Z2674⟩,⟨⟨(R u7 Z706 7),Z3829,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1525,(R (R Z2193 u44 44) u59 59),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R u84 Z1001 84) u92 92),Z3956,(R (R u84 Z1001 84) u92 92),(R (R u84 Z1001 84) u92 92)⟩,Z1730,(R u112 Z2369 112)⟩,⟨⟨Z391,Z3417,Z391,Z391⟩,⟨Z1178,Z4031,Z1178,Z1178⟩,Z1880,Z2537⟩,⟨⟨(R Z577 u92 92),Z3696,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨(R u28 Z1394 28),Z4133,(R u28 Z1394 28),(R u28 Z1394 28)⟩,(R u112 Z2051 112),Z2690⟩,⟨⟨(R u112 Z772 112),Z3864,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u27 Z1545 27),Z2253,Z2838⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1053 u69 69),Z3974,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1763,(R u112 Z2410 112)⟩,⟨⟨Z434,Z3500,Z434,Z434⟩,⟨(R u57 Z1225 57),Z4079,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),Z2583⟩,⟨⟨Z613,Z3742,Z613,Z613⟩,⟨Z1471,Z4156,Z1471,Z1471⟩,(R u121 Z2100 121),(R Z2751 u125 125)⟩,⟨⟨Z814,Z3896,Z814,Z814⟩,(R Z1583 u91 91),Z2269,Z2858⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3320,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1091 70),Z3994,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1796,(R u112 Z2462 112)⟩,⟨⟨Z469,Z3574,Z469,Z469⟩,⟨Z1277,(R Z4097 u53 53),Z1277,Z1277⟩,Z1958,Z2621⟩,⟨⟨(R u70 Z664 70),Z3784,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1500,Z2148,Z2784⟩,⟨⟨(R u84 Z872 84),Z3917,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u1 Z1644 1),Z2311,(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z3036 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z978 84),Z3940,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1704,(R u112 Z2356 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3382,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),Z4018,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1841,(R u57 Z2502 57)⟩,⟨⟨Z527,Z3652,Z527,Z527⟩,⟨(R u27 Z1336 27),Z4119,(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z2011,Z2678⟩,⟨⟨(R u71 Z721 71),Z3835,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1530,Z2201,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1006,Z3960,Z1006,Z1006⟩,Z1741,Z2380⟩,⟨⟨(R u65 Z403 65),Z3437,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1191,Z4052,Z1191,Z1191⟩,Z1886,Z2551⟩,⟨⟨Z586,Z3712,Z586,Z586⟩,⟨(R Z1451 u61 61),Z4137,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2067 57),Z2694⟩,⟨⟨(R u112 Z781 112),Z3874,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1550,Z2257,Z2843⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3237 u59 59) u61 61),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1060 6),Z3978,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1773,(R u112 Z2414 112)⟩,⟨⟨Z443,Z3521,Z443,Z443⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4084,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1925 6),(R Z2591 u122 122)⟩,⟨⟨Z622,Z3752,Z622,Z622⟩,⟨(R Z1479 u125 125),(R Z4160 u53 53),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2107 121),Z2765⟩,⟨⟨(R u65 Z828 65),Z3901,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1589,Z2283,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3328,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),Z3998,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1800,(R u112 Z2468 112)⟩,⟨⟨Z474,Z3589,Z474,Z474⟩,⟨(R Z1294 u58 58),Z4101,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1973 7),Z2627⟩,⟨⟨(R u70 Z673 70),Z3791,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1510,Z2161,Z2788⟩,⟨⟨Z880,Z3921,Z880,Z880⟩,(R u1 Z1656 1),Z2320,(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z987 84),Z3944,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1715,Z2360⟩,⟨⟨Z368,Z3388,Z368,Z368⟩,⟨(R u71 Z1150 71),Z4022,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1848,(R u121 Z2519 121)⟩,⟨⟨Z555,Z3658,Z555,Z555⟩,⟨(R u28 (R u27 Z1378 27) 28),Z4123,(R u28 (R u27 Z1378 27) 28),(R u28 (R u27 Z1378 27) 28)⟩,(R Z2035 u48 48),(R u84 Z2682 84)⟩,⟨⟨(R u71 Z729 71),Z3841,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2218,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1035,Z3966,Z1035,Z1035⟩,Z1745,Z2395⟩,⟨⟨(R u65 Z412 65),Z3445,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u84 Z1200 84),Z4057,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1895,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z599,Z3719,Z599,Z599⟩,⟨Z1455,(R Z4148 u53 53),Z1455,Z1455⟩,(R u57 Z2076 57),Z2732⟩,⟨⟨(R u1 Z795 1),Z3879,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1563,(R u112 Z2261 112),Z2847⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3258 u125 125) u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),Z3984,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,Z2419⟩,⟨⟨Z453,Z3547,Z453,Z453⟩,⟨(R u121 Z1251 121),Z4088,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1941 70),Z2606⟩,⟨⟨Z633,Z3763,Z633,Z633⟩,⟨Z1485,Z4164,Z1485,Z1485⟩,Z2124,Z2770⟩,⟨⟨(R u65 Z835 65),Z3907,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1621,(R Z2300 u61 61),Z2886⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3337,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,Z4004,Z1105,Z1105⟩,(R (R Z1823 u44 44) u52 52),(R u112 Z2476 112)⟩,⟨⟨(R u27 Z484 27),Z3596,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1312,Z4106,Z1312,Z1312⟩,(R u7 Z1978 7),Z2639⟩,⟨⟨(R u70 Z679 70),Z3817,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1514,(R Z2167 u122 122),Z2793⟩,⟨⟨Z889,Z3927,Z889,Z889⟩,(R u65 Z1673 65),(R Z2327 u125 125),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2942 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z916 27),Z3932,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1682 65),Z2336⟩,⟨⟨(R u71 Z313 71),Z3353,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4009,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z504,Z3621,Z504,Z504⟩,⟨(R (R Z1321 u92 92) u122 122),Z4111,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u71 Z1997 71),Z2644⟩,⟨⟨(R u7 Z701 7),Z3826,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1520,Z2183,Z2801⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3101 u92 92) u122 122) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R u84 Z998 84) u92 92),Z3953,(R (R u84 Z998 84) u92 92),(R (R u84 Z998 84) u92 92)⟩,Z1724,(R u112 Z2366 112)⟩,⟨⟨(R u1 Z379 1),Z3412,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1158,Z4028,Z1158,Z1158⟩,(R (R Z1875 u5 5) u53 53),(R u121 Z2529 121)⟩,⟨⟨(R Z574 u92 92),Z3670,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R u28 Z1387 28),Z4129,(R u28 Z1387 28),(R u28 Z1387 28)⟩,(R u112 Z2045 112),Z2687⟩,⟨⟨Z768,Z3861,Z768,Z768⟩,(R u27 Z1541 27),(R u112 Z2250 112),Z2835⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3211,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1045,Z3971,Z1045,Z1045⟩,Z1752,(R Z2404 u48 48)⟩,⟨⟨Z427,Z3491,Z427,Z427⟩,⟨Z1216,Z4062,Z1216,Z1216⟩,(R u6 Z1912 6),Z2573⟩,⟨⟨Z609,Z3735,Z609,Z609⟩,⟨Z1465,(R Z4153 u53 53),Z1465,Z1465⟩,(R u121 Z2093 121),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3884,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1576,(R u112 Z2266 112),Z2855⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3317,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1077 6),Z3991,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1789,Z2425⟩,⟨⟨Z463,Z3566,Z463,Z463⟩,⟨Z1269,Z4093,Z1269,Z1269⟩,(R u70 Z1950 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3780,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1496,(R Z2142 u58 58),Z2781⟩,⟨⟨Z863,Z3914,Z863,Z863⟩,(R (R Z1638 u92 92) u128 128),Z2306,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3026 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z931 84),Z3936,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1695,Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3376,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z4013,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1837,(R u57 Z2490 57)⟩,⟨⟨(R Z524 u91 91),Z3641,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u28 (R u27 Z1330 27) 28),Z4116,(R u28 (R u27 Z1330 27) 28),(R u28 (R u27 Z1330 27) 28)⟩,(R u71 Z2003 71),Z2675⟩,⟨⟨(R u71 Z714 71),Z3830,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1526,(R (R Z2194 u44 44) u59 59),Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3178,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R u84 Z1002 84) u92 92),Z3957,(R (R u84 Z1002 84) u92 92),(R (R u84 Z1002 84) u92 92)⟩,Z1731,(R u112 Z2371 112)⟩,⟨⟨(R u65 Z396 65),Z3424,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1184 u20 20),Z4049,(R Z1184 u20 20),(R Z1184 u20 20)⟩,Z1881,Z2541⟩,⟨⟨(R Z578 u92 92),Z3707,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨Z1428,Z4134,Z1428,Z1428⟩,(R u112 Z2054 112),(R u84 Z2691 84)⟩,⟨⟨(R u112 Z775 112),Z3866,(R u112 Z775 112),(R u112 Z775 112)⟩,(R u27 Z1546 27),(R u112 Z2254 112),Z2839⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1054 u69 69),Z3975,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1768,(R u112 Z2411 112)⟩,⟨⟨Z437,Z3501,Z437,Z437⟩,⟨(R u57 Z1226 57),Z4080,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1921 6),Z2586⟩,⟨⟨Z616,Z3743,Z616,Z616⟩,⟨(R Z1476 u125 125),Z4157,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2102 121),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1585 u91 91),Z2273,Z2859⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3321,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1093 70),Z3995,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1797,(R u112 Z2463 112)⟩,⟨⟨Z471,Z3575,Z471,Z471⟩,⟨(R u28 Z1280 28),Z4098,(R u28 Z1280 28),(R u28 Z1280 28)⟩,(R u7 Z1965 7),Z2623⟩,⟨⟨(R u70 Z667 70),Z3786,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1502,Z2154,Z2785⟩,⟨⟨(R u84 Z873 84),Z3918,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u1 Z1647 1),Z2313,(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z3037 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z981 84),Z3941,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1705,(R u112 Z2357 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3384,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),Z4019,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1842,(R u57 Z2503 57)⟩,⟨⟨(R u28 Z530 28),Z3653,(R u28 Z530 28),(R u28 Z530 28)⟩,⟨(R u27 Z1339 27),Z4120,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2017,Z2679⟩,⟨⟨(R u71 Z723 71),Z3837,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1531,Z2205,Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3961,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1742,Z2382⟩,⟨⟨(R u65 Z405 65),Z3439,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u84 Z1194 84),Z4053,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1889,Z2560⟩,⟨⟨Z590,Z3713,Z590,Z590⟩,⟨(R Z1452 u61 61),Z4138,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2070 57),Z2727⟩,⟨⟨(R u112 Z784 112),Z3875,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u27 Z1552 27),Z2258,Z2844⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3255,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),Z3979,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1774,(R u112 Z2415 112)⟩,⟨⟨Z448,Z3524,Z448,Z448⟩,⟨(R u57 Z1234 57),(R Z4085 u53 53),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1935 70),(R Z2592 u122 122)⟩,⟨⟨Z625,Z3754,Z625,Z625⟩,⟨(R Z1480 u125 125),(R Z4161 u53 53),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2109 121),Z2766⟩,⟨⟨(R u65 Z830 65),Z3902,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1611 u64 64),Z2289,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3331,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z4001,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1820 u44 44) u52 52),(R u112 Z2470 112)⟩,⟨⟨Z478,Z3591,Z478,Z478⟩,⟨Z1300,Z4102,Z1300,Z1300⟩,(R u7 Z1974 7),Z2628⟩,⟨⟨(R u70 Z674 70),Z3810,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1511,(R Z2164 u122 122),Z2790⟩,⟨⟨(R u84 Z882 84),Z3922,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u1 Z1659 1),(R Z2323 u125 125),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z989 84),Z3947,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1716,Z2361⟩,⟨⟨(R u1 Z370 1),Z3390,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),Z4023,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1849,(R u121 Z2522 121)⟩,⟨⟨Z560,Z3660,Z560,Z560⟩,⟨(R u28 (R u27 Z1379 27) 28),Z4125,(R u28 (R u27 Z1379 27) 28),(R u28 (R u27 Z1379 27) 28)⟩,Z2038,(R u84 Z2683 84)⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1535 27),Z2219,Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1037,Z3967,Z1037,Z1037⟩,Z1746,Z2396⟩,⟨⟨Z417,Z3446,Z417,Z417⟩,⟨(R u84 Z1202 84),(R Z4058 u53 53),(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R Z1900 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3721,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1457,Z4149,Z1457,Z1457⟩,(R u57 Z2078 57),Z2733⟩,⟨⟨(R u1 Z798 1),Z3880,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1564,(R u112 Z2262 112),Z2849⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3259 u125 125) u128 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1071 6),Z3987,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1780,Z2420⟩,⟨⟨Z454,Z3550,Z454,Z454⟩,⟨(R u121 Z1252 121),Z4089,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1944 70),Z2607⟩,⟨⟨(R u6 Z638 6),Z3774,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1488,Z4165,Z1488,Z1488⟩,Z2135,Z2771⟩,⟨⟨(R u65 Z837 65),Z3908,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1634 u92 92),(R Z2301 u61 61),Z2888⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3339,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1110,(R Z4005 u53 53),Z1110,Z1110⟩,(R (R Z1824 u44 44) u52 52),(R u112 Z2479 112)⟩,⟨⟨(R u27 Z490 27),Z3602,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R (R Z1317 u92 92) u122 122),Z4107,(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,(R u71 Z1988 71),Z2640⟩,⟨⟨Z682,Z3818,Z682,Z682⟩,Z1516,(R Z2168 u122 122),Z2794⟩,⟨⟨Z896,Z3928,Z896,Z896⟩,(R u65 Z1675 65),(R Z2328 u125 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2943 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z921 u20 20),Z3933,(R Z921 u20 20),(R Z921 u20 20)⟩,(R u65 Z1684 65),Z2337⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3372,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z4010,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1831,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z507,Z3623,Z507,Z507⟩,⟨(R u28 (R u27 Z1325 27) 28),Z4112,(R u28 (R u27 Z1325 27) 28),(R u28 (R u27 Z1325 27) 28)⟩,(R u71 Z1999 71),Z2645⟩,⟨⟨(R u7 Z703 7),Z3827,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1522,Z2188,Z2802⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3102 u92 92) u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R u84 Z999 84) u92 92),Z3954,(R (R u84 Z999 84) u92 92),(R (R u84 Z999 84) u92 92)⟩,Z1725,(R u112 Z2367 112)⟩,⟨⟨(R u1 Z385 1),Z3413,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1163,Z4029,Z1163,Z1163⟩,(R (R Z1876 u5 5) u53 53),(R u121 Z2531 121)⟩,⟨⟨Z575,Z3689,Z575,Z575⟩,⟨(R u28 Z1388 28),Z4130,(R u28 Z1388 28),(R u28 Z1388 28)⟩,(R u112 Z2048 112),(R u84 Z2688 84)⟩,⟨⟨(R u112 Z769 112),Z3862,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1543,Z2251,Z2836⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3231,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1048,Z3972,Z1048,Z1048⟩,Z1754,(R Z2406 u48 48)⟩,⟨⟨Z428,Z3495,Z428,Z428⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4077,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1915 6),Z2579⟩,⟨⟨Z610,Z3737,Z610,Z610⟩,⟨Z1466,Z4154,Z1466,Z1466⟩,(R u121 Z2096 121),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z809 1),Z3885,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1581 u91 91),(R u112 Z2267 112),Z2856⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3318,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1086 70),Z3992,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1794,Z2427⟩,⟨⟨Z466,Z3570,Z466,Z466⟩,⟨Z1274,Z4095,Z1274,Z1274⟩,(R u70 Z1951 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3782,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1497,(R (R Z2143 u44 44) u58 58),Z2782⟩,⟨⟨(R Z866 u20 20),Z3915,(R Z866 u20 20),(R Z866 u20 20)⟩,(R (R Z1639 u92 92) u128 128),Z2307,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3027 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z3937,Z937,Z937⟩,Z1696,(R Z2351 u48 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3378,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),Z4014,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1839,(R u57 Z2496 57)⟩,⟨⟨(R Z525 u91 91),Z3642,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u27 Z1333 27),Z4117,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z2004 71),Z2676⟩,⟨⟨(R u71 Z717 71),Z3831,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1528,(R (R Z2195 u44 44) u59 59),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R u84 Z1003 84) u92 92),Z3958,(R (R u84 Z1003 84) u92 92),(R (R u84 Z1003 84) u92 92)⟩,Z1733,Z2372⟩,⟨⟨(R u65 Z399 65),Z3425,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1189 u20 20),Z4050,(R Z1189 u20 20),(R Z1189 u20 20)⟩,Z1883,Z2547⟩,⟨⟨(R Z579 u92 92),Z3708,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨Z1431,(R Z4135 u53 53),Z1431,Z1431⟩,Z2060,(R u84 Z2692 84)⟩,⟨⟨Z777,Z3868,Z777,Z777⟩,(R u27 Z1547 27),(R u112 Z2255 112),Z2840⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3235 u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1056 u69 69),Z3976,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1769,(R u112 Z2412 112)⟩,⟨⟨Z440,Z3517,Z440,Z440⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4081,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1923 6),(R Z2588 u122 122)⟩,⟨⟨Z618,Z3746,Z618,Z618⟩,⟨(R Z1477 u125 125),(R Z4158 u53 53),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2104 121),Z2753⟩,⟨⟨(R u65 Z824 65),Z3898,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1586 u91 91),Z2276,Z2862⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3323,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),Z3996,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,(R u112 Z2465 112)⟩,⟨⟨Z472,Z3578,Z472,Z472⟩,⟨(R u28 Z1281 28),Z4099,(R u28 Z1281 28),(R u28 Z1281 28)⟩,(R u7 Z1967 7),Z2625⟩,⟨⟨(R u70 Z668 70),Z3787,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1508,Z2156,Z2786⟩,⟨⟨(R u84 Z875 84),Z3919,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u1 Z1649 1),Z2315,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3039 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z983 84),Z3942,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1707,(R u112 Z2358 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3385,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),Z4020,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1846,(R Z2511 u53 53)⟩,⟨⟨(R Z549 u44 44),Z3654,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4121,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2023,(R u84 Z2680 84)⟩,⟨⟨(R u71 Z726 71),Z3839,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1532,Z2214,Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z3962,Z1032,Z1032⟩,Z1743,Z2393⟩,⟨⟨(R u65 Z408 65),Z3441,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u84 Z1196 84),Z4054,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1890,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z592,Z3716,Z592,Z592⟩,⟨(R Z1453 u61 61),Z4139,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2072 57),Z2729⟩,⟨⟨Z786,Z3876,Z786,Z786⟩,(R u27 Z1553 27),Z2259,Z2845⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3256,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1065 6),Z3980,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1775,(R u112 Z2416 112)⟩,⟨⟨Z450,Z3545,Z450,Z450⟩,⟨(R u57 Z1235 57),Z4086,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1938 70),(R Z2593 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3756,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1481,Z4162,Z1481,Z1481⟩,Z2117,Z2767⟩,⟨⟨(R u65 Z832 65),Z3903,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1615,(R Z2297 u61 61),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3333,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),Z4002,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1821 u44 44),(R u112 Z2472 112)⟩,⟨⟨(R u27 Z480 27),Z3593,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1301,Z4103,Z1301,Z1301⟩,(R u7 Z1976 7),Z2630⟩,⟨⟨(R u70 Z676 70),Z3813,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,Z2165,Z2791⟩,⟨⟨(R u84 Z884 84),Z3925,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1661,(R Z2325 u125 125),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3086,Z35,Z35⟩,⟨(R u84 Z990 84),Z3948,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1720,Z2362⟩,⟨⟨(R u1 Z373 1),Z3401,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),Z4025,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1850,(R u121 Z2523 121)⟩,⟨⟨Z564,Z3661,Z564,Z564⟩,⟨(R u28 (R u27 Z1381 27) 28),Z4126,(R u28 (R u27 Z1381 27) 28),(R u28 (R u27 Z1381 27) 28)⟩,(R u112 Z2039 112),Z2684⟩,⟨⟨(R u71 Z732 71),Z3858,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1536,Z2220,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1039,Z3968,Z1039,Z1039⟩,Z1748,Z2398⟩,⟨⟨Z421,Z3477,Z421,Z421⟩,⟨Z1204,Z4059,Z1204,Z1204⟩,(R Z1901 u69 69),Z2568⟩,⟨⟨(R Z602 u5 5),Z3722,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1459,Z4150,Z1459,Z1459⟩,(R u57 Z2080 57),Z2736⟩,⟨⟨(R u1 Z800 1),Z3881,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1569,Z2263,Z2850⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3260 u125 125) u128 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1073 6),Z3988,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1783,Z2421⟩,⟨⟨Z457,Z3551,Z457,Z457⟩,⟨(R u121 Z1260 121),Z4090,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1946 70),Z2610⟩,⟨⟨(R u6 Z641 6),Z3775,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1490,Z4166,Z1490,Z1490⟩,(R (R Z2138 u44 44) u58 58),(R Z2776 u53 53)⟩,⟨⟨Z840,Z3911,Z840,Z840⟩,(R (R Z1635 u92 92) u128 128),(R Z2302 u61 61),Z2889⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3341,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1113 7),(R Z4006 u53 53),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1825 u44 44) u52 52),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u27 Z493 27),Z3613,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R (R Z1318 u92 92) u122 122),(R Z4108 u53 53),(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,(R u71 Z1991 71),Z2641⟩,⟨⟨Z686,Z3823,Z686,Z686⟩,Z1517,(R Z2169 u122 122),Z2796⟩,⟨⟨Z898,(R Z3929 u53 53),Z898,Z898⟩,(R u65 Z1676 65),Z2329,(R u121 Z2936 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2944 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z925 84),Z3934,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1687,Z2339⟩,⟨⟨Z315,Z3373,Z315,Z315⟩,⟨(R u7 Z1126 7),Z4011,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1833,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z513,Z3633,Z513,Z513⟩,⟨(R u28 (R u27 Z1327 27) 28),Z4113,(R u28 (R u27 Z1327 27) 28),(R u28 (R u27 Z1327 27) 28)⟩,(R u71 Z2000 71),Z2646⟩,⟨⟨(R u7 Z704 7),Z3828,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1523,(R (R Z2191 u44 44) u59 59),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z1000 84),Z3955,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1727,(R u112 Z2368 112)⟩,⟨⟨(R u1 Z386 1),Z3415,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1172,Z4030,Z1172,Z1172⟩,Z1879,(R u121 Z2532 121)⟩,⟨⟨(R Z576 u92 92),Z3690,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨(R u28 Z1391 28),Z4131,(R u28 Z1391 28),(R u28 Z1391 28)⟩,Z2049,(R u84 Z2689 84)⟩,⟨⟨Z771,Z3863,Z771,Z771⟩,Z1544,Z2252,Z2837⟩⟩,⟨⟨⟨Z189,(R (R (R Z3232 u59 59) u61 61) u64 64),Z189,Z189⟩,⟨(R Z1051 u69 69),Z3973,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,(R u112 Z2409 112)⟩,⟨⟨Z431,Z3498,Z431,Z431⟩,⟨(R u57 Z1223 57),Z4078,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),Z2580⟩,⟨⟨Z612,Z3739,Z612,Z612⟩,⟨Z1468,Z4155,Z1468,Z1468⟩,(R u121 Z2098 121),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z811 1),Z3886,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1582 u91 91),(R u112 Z2268 112),Z2857⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3319,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1089 70),Z3993,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1795,Z2434⟩,⟨⟨Z468,Z3572,Z468,Z468⟩,⟨Z1275,Z4096,Z1275,Z1275⟩,Z1952,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3783,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1499,Z2145,Z2783⟩,⟨⟨(R Z868 u20 20),Z3916,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1640,Z2309,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3028 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z950 u91 91),Z3938,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1701,(R Z2353 u48 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3380,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z4016,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1840,(R u57 Z2497 57)⟩,⟨⟨(R Z526 u91 91),Z3644,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u27 Z1334 27),(R Z4118 u53 53),(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z2005,(R u84 Z2677 84)⟩,⟨⟨(R u71 Z720 71),Z3833,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1529,(R Z2196 u59 59),Z2811⟩⟩,⟨⟨⟨Z88,(R (R (R Z3180 u58 58) u61 61) u64 64),Z88,Z88⟩,⟨Z1004,Z3959,Z1004,Z1004⟩,Z1736,Z2374⟩,⟨⟨(R u65 Z402 65),Z3432,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u84 Z1190 84),Z4051,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1884,Z2548⟩,⟨⟨Z580,Z3710,Z580,Z580⟩,⟨(R Z1450 u61 61),Z4136,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2064,(R u84 Z2693 84)⟩,⟨⟨(R u112 Z778 112),Z3873,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1549,(R u112 Z2256 112),Z2841⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3236 u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,Z3977,Z1057,Z1057⟩,Z1772,(R u112 Z2413 112)⟩,⟨⟨Z442,Z3519,Z442,Z442⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4083,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1924 6),(R Z2589 u122 122)⟩,⟨⟨Z619,Z3749,Z619,Z619⟩,⟨(R Z1478 u125 125),(R Z4159 u53 53),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2106 121),Z2764⟩,⟨⟨(R u65 Z826 65),Z3900,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1587,Z2280,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3327,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1097 70),Z3997,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1799,(R u112 Z2466 112)⟩,⟨⟨Z473,Z3579,Z473,Z473⟩,⟨Z1286,Z4100,Z1286,Z1286⟩,(R u7 Z1968 7),Z2626⟩,⟨⟨(R u70 Z670 70),Z3789,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1509,Z2158,Z2787⟩,⟨⟨Z878,Z3920,Z878,Z878⟩,(R u1 Z1655 1),Z2317,(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3050 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z984 84),Z3943,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1710,(R u112 Z2359 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3386,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z4021,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1847,(R u121 Z2516 121)⟩,⟨⟨Z554,Z3656,Z554,Z554⟩,⟨(R u28 (R u27 Z1376 27) 28),Z4122,(R u28 (R u27 Z1376 27) 28),(R u28 (R u27 Z1376 27) 28)⟩,(R Z2033 u48 48),Z2681⟩,⟨⟨(R u71 Z727 71),Z3840,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1533,Z2217,Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3204,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1034,Z3965,Z1034,Z1034⟩,Z1744,Z2394⟩,⟨⟨(R u65 Z411 65),Z3443,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1198,Z4056,Z1198,Z1198⟩,Z1892,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z596,Z3718,Z596,Z596⟩,⟨(R Z1454 u61 61),Z4147,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2074 57),Z2730⟩,⟨⟨Z792,Z3877,Z792,Z792⟩,Z1562,(R u112 Z2260 112),Z2846⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3257,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1067 6),Z3983,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1777,(R u112 Z2418 112)⟩,⟨⟨Z451,Z3546,Z451,Z451⟩,⟨(R u121 Z1249 121),Z4087,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1940 70),Z2594⟩,⟨⟨(R Z628 u69 69),Z3757,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1482,Z4163,Z1482,Z1482⟩,Z2122,Z2768⟩,⟨⟨(R u65 Z834 65),Z3904,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1616,(R Z2299 u61 61),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3335,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),Z4003,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1822 u52 52),(R u112 Z2474 112)⟩,⟨⟨Z481,Z3595,Z481,Z481⟩,⟨Z1303,Z4104,Z1303,Z1303⟩,(R u7 Z1977 7),Z2637⟩,⟨⟨(R u70 Z677 70),Z3816,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,(R Z2166 u122 122),Z2792⟩,⟨⟨(R u84 Z886 84),Z3926,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u65 Z1670 65),(R Z2326 u125 125),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3099 u122 122) u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z993 84),Z3951,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1721,Z2363⟩,⟨⟨(R u1 Z376 1),Z3407,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1155 71),Z4026,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1851,(R u121 Z2525 121)⟩,⟨⟨Z566,Z3663,Z566,Z566⟩,⟨(R u28 (R u27 Z1382 27) 28),(R Z4127 u53 53),(R u28 (R u27 Z1382 27) 28),(R u28 (R u27 Z1382 27) 28)⟩,(R u112 Z2042 112),Z2685⟩,⟨⟨Z735,Z3859,Z735,Z735⟩,Z1537,Z2221,Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z3969 u53 53),Z1041,Z1041⟩,Z1749,Z2399⟩,⟨⟨Z424,Z3488,Z424,Z424⟩,⟨(R u84 Z1207 84),Z4060,(R u84 Z1207 84),(R u84 Z1207 84)⟩,(R Z1902 u69 69),Z2570⟩,⟨⟨(R Z604 u5 5),Z3724,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1460,Z4151,Z1460,Z1460⟩,(R u57 Z2081 57),Z2738⟩,⟨⟨(R u1 Z802 1),Z3882,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1570,Z2264,Z2853⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3261 u125 125) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1074 6),Z3989,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,Z2422⟩,⟨⟨Z459,Z3563,Z459,Z459⟩,⟨(R u121 Z1261 121),Z4091,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1947 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3776,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1491,Z4167,Z1491,Z1491⟩,(R (R Z2140 u44 44) u58 58),(R Z2777 u53 53)⟩,⟨⟨Z845,Z3912,Z845,Z845⟩,(R (R Z1636 u92 92) u128 128),Z2303,Z2891⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3351,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z4007,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1826,(R u112 Z2483 112)⟩,⟨⟨Z496,Z3619,Z496,Z496⟩,⟨(R (R Z1319 u92 92) u122 122),Z4109,(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,(R u71 Z1993 71),Z2642⟩,⟨⟨(R u7 Z697 7),Z3824,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1518,Z2170,Z2797⟩,⟨⟨Z911,(R Z3930 u53 53),Z911,Z911⟩,(R u65 Z1679 65),Z2334,(R u121 Z2937 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
