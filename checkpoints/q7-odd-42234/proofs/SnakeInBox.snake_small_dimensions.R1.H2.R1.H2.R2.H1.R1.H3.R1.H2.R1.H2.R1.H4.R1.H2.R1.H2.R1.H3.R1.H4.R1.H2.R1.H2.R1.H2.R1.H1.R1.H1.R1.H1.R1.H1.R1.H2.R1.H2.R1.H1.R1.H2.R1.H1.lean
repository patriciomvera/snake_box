import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 17314627618) (lf 16711622837) (lf 999920078253867162) (lf 3244301)) (node (lf 12684861589) (lf 175926021652528) (lf 15772475619) (lf 3424597)) (node (lf 10920724719606218145828) (lf 128107668906183) (lf 131407546245291) (lf 98967321215016)) (node (lf 12819226795) (lf 16040714439) (lf 25233924152) (lf 138555109113976))) (node (node (lf 1695903) (lf 105015911276699) (lf 8389369885) (lf 3244315)) (node (lf 11476967587) (lf 8338874188302428700867) (lf 130307766132933) (lf 3514795)) (node (lf 58826892337187) (lf 129206509478091) (lf 68726792478797) (lf 136351522422836)) (node (lf 3557187619) (lf 14698586323) (lf 208915598639164) (lf 3557187619))) (node (node (lf 117110136283283) (lf 8389107757) (lf 778319) (lf 3375413)) (node (lf 10773348923201055662114) (lf 117111747322053) (lf 131407277777063) (lf 3309935)) (node (lf 1053944579064422562) (lf 7315529805) (lf 1135037413527748780) (lf 138551887888456)) (node (lf 11363446580124630417428) (lf 121510330785941) (lf 210015244501054) (lf 11363446580124630417428))) (node (node (lf 120407194820755) (lf 1564735) (lf 23623073872) (lf 3490115)) (node (lf 56627600613411) (lf 12027736546106405347394) (lf 136904835899593) (lf 3187075)) (node (lf 12684992677) (lf 5436465223) (lf 140203773452463) (lf 1867876)) (node (lf 12752191666) (lf 1794139) (lf 3187075) (lf 12752191666)))) (node (node (node (lf 13020446866) (lf 1531963) (lf 1810525) (lf 3162383)) (node (lf 12819095707) (lf 5033746499) (lf 15772442787) (lf 3408215)) (node (lf 128104447402149) (lf 7969930299079227113608) (lf 131407411962059) (lf 126455112319016)) (node (lf 16040583343) (lf 5436465225) (lf 25233924152) (lf 16040583343))) (node (node (lf 12013707411) (lf 855787295844155546) (lf 139103053766869) (lf 3211559)) (node (lf 15235080355) (lf 55531042021443) (lf 1062977070778040516) (lf 3424613)) (node (lf 129204361732267) (lf 120410416439491) (lf 13429788191944845393964) (lf 116560715481146)) (node (lf 12550840499) (lf 14698569875) (lf 141304224653533) (lf 12550840499))) (node (node (lf 172041) (lf 103916399665325) (lf 8523604059) (lf 3506485)) (node (lf 125905692565667) (lf 954875284611965122) (lf 131407143297191) (lf 3391859)) (node (lf 7315267629) (lf 14027432139) (lf 69826438324303) (lf 126458065109076)) (node (lf 103916265447589) (lf 121510330671253) (lf 141304358756543) (lf 103916265447589))) (node (node (lf 981871590655615122) (lf 69823216705583) (lf 6778806339) (lf 3227975)) (node (lf 96218610196643) (lf 127007486173379) (lf 1117020816129425608) (lf 3416479)) (node (lf 1433647) (lf 6375989323) (lf 1144045712696787118) (lf 128658296356966)) (node (lf 1515577) (lf 12765570287405265141786) (lf 3260675) (lf 1515577)))) (node (node (node (lf 1638537) (lf 11584834534455804051482) (lf 6241869853) (lf 3326223)) (node (lf 1319070) (lf 13624713411) (lf 1603340847750594596) (lf 3359067)) (node (lf 101716705222793) (lf 8560262142083443753096) (lf 1071986469458690218) (lf 138549740404776)) (node (lf 3288703017) (lf 14027440328) (lf 136904835801273) (lf 3288703017))) (node (node (lf 945853788618653843) (lf 4094124085) (lf 139103053717709) (lf 3424553)) (node (lf 24741763391523) (lf 55531042086981) (lf 1062977070777794724) (lf 3359079)) (node (lf 102816082649251) (lf 981897982156300482) (lf 139104127639757) (lf 1523770)) (node (lf 1466531) (lf 51132995510293) (lf 140754468831420) (lf 1466531))) (node (node (lf 155035032059931) (lf 139100906021021) (lf 140202699612319) (lf 3522875)) (node (lf 125906229469349) (lf 1026937276964864197) (lf 1071984270166769830) (lf 3252619)) (node (lf 90673421238059478307651620) (lf 14027432133) (lf 13503516619794991923246) (lf 138552693194836)) (node (lf 846777897163571364) (lf 990909030104334484) (lf 140754602934462) (lf 846777897163571364))) (node (node (lf 4093878293) (lf 140200551866543) (lf 6913024035) (lf 3457353)) (node (lf 127005338443943) (lf 126457663250626) (lf 1117020816129196200) (lf 3539325)) (node (lf 4228243495) (lf 14027448523) (lf 679987) (lf 139653412798566)) (node (lf 3825639465) (lf 121510733439179) (lf 3449251) (lf 3825639465)))) (node (node (node (lf 1679533) (lf 105016045559963) (lf 6241820749) (lf 3424537)) (node (lf 6644080675) (lf 14161600707) (lf 128108474425541) (lf 3375457)) (node (lf 8560118005452542083208) (lf 12175256455500821782594) (lf 1941613) (lf 125356405981236)) (node (lf 11879694504) (lf 6107603027) (lf 136904768684216) (lf 11879694504))) (node (node (lf 46732801187861) (lf 68723570860085) (lf 1135028616360984732) (lf 3457325)) (node (lf 29140078370853) (lf 125907571876035) (lf 1612345298024710182) (lf 3359083)) (node (lf 837765199746654370) (lf 5167996997) (lf 1135037413930598604) (lf 125357748158536)) (node (lf 1482805) (lf 1531274456545656852) (lf 2089087) (lf 1482805))) (node (node (lf 102814874558611) (lf 1135011022429913260) (lf 139652943691934) (lf 3473729)) (node (lf 1026919682362613922) (lf 56630151028807) (lf 128108608659625) (lf 3449251)) (node (lf 15906218155) (lf 15906480325) (lf 131407411994799) (lf 138553095848026)) (node (lf 846777897163456660) (lf 136903762026697) (lf 17249059068) (lf 846777897163456660))) (node (node (lf 12684861595) (lf 1144019321196232862) (lf 15504023779) (lf 3178833)) (node (lf 15503515811) (lf 1477220814650114056) (lf 13355938164705535475786) (lf 3441023)) (node (lf 11879702695) (lf 13893198023) (lf 1728691) (lf 139653681234026)) (node (lf 8120639529) (lf 122610245066907) (lf 3383707) (lf 8120639529))))) (node (node (node (node (lf 1335443) (lf 16711622825) (lf 999920078253801626) (lf 3260685)) (node (lf 14832345237) (lf 175925887434800) (lf 15504007363) (lf 3473749)) (node (lf 10920724715757726105608) (lf 128107132035269) (lf 130307900334283) (lf 109962437656616)) (node (lf 16040452267) (lf 16040845519) (lf 25233924152) (lf 139654620758136))) (node (node (lf 1695919) (lf 105015911211163) (lf 68725718556749) (lf 3277083)) (node (lf 15235063971) (lf 1613893) (lf 130307766132901) (lf 3342691)) (node (lf 58827831877675) (lf 120410282221763) (lf 68726792478765) (lf 138550545711156)) (node (lf 3959840803) (lf 14295916739) (lf 1711436585126035516) (lf 3959840803))) (node (node (lf 117110136348821) (lf 8389107741) (lf 1040479) (lf 3391797)) (node (lf 99517145063587) (lf 125907840344261) (lf 128108608413863) (lf 3342703)) (node (lf 1417261) (lf 6241755205) (lf 1957999) (lf 139651399532616)) (node (lf 11363464594523139899412) (lf 121510599237829) (lf 1720444884026638398) (lf 11363464594523139899412))) (node (node (lf 120409073901723) (lf 4228341807) (lf 1859683) (lf 3178821)) (node (lf 56628003282983) (lf 113812943986883) (lf 136904835899561) (lf 3219847)) (node (lf 15906218149) (lf 6376005711) (lf 1144045712696983758) (lf 136354743648356)) (node (lf 12349489318) (lf 12765570287955625001034) (lf 3195139) (lf 12349489318)))) (node (node (node (lf 4899282953) (lf 33539064487963) (lf 6241869909) (lf 3211535)) (node (lf 14966579355) (lf 6644359235) (lf 8634112179769926238370) (lf 3424599)) (node (lf 101716168335497) (lf 8560226109437932765320) (lf 131407411962027) (lf 128654135607336)) (node (lf 8781505959783715651750) (lf 5436448841) (lf 141303956185305) (lf 8781505959783715651750))) (node (node (lf 14161191059) (lf 846779546229620890) (lf 121510733455517) (lf 3227943)) (node (lf 15235113123) (lf 46734412161093) (lf 1062977070778040484) (lf 3457381)) (node (lf 102815948431523) (lf 129206509461699) (lf 139104127639781) (lf 125356808634426)) (node (lf 12148170915) (lf 981901281160872082) (lf 141304224653501) (lf 12148170915))) (node (node (lf 153935386148872) (lf 103916399665309) (lf 69825364451407) (lf 3522869)) (node (lf 125906229436579) (lf 1026932878649893058) (lf 1071984270166999238) (lf 3424627)) (node (lf 4094009381) (lf 13758980293) (lf 69826438324271) (lf 128657088397396)) (node (lf 103916265447573) (lf 990910679573217476) (lf 140203773386943) (lf 103916265447573))) (node (node (lf 981886983818403986) (lf 12819325103) (lf 6778806307) (lf 3342663)) (node (lf 11342766243) (lf 113263121064130) (lf 1117020816129425576) (lf 3441021)) (node (lf 4228259887) (lf 6375989319) (lf 1144045712428351662) (lf 1884262)) (node (lf 3825639465) (lf 122610379350227) (lf 3326211) (lf 3825639465)))) (node (node (node (lf 147339658756124) (lf 11584825526706189451290) (lf 68725718605909) (lf 3178773)) (node (lf 1319068) (lf 14161584323) (lf 1603336999258325028) (lf 3391835)) (node (lf 128105521225897) (lf 1663051) (lf 1071986469458493610) (lf 102266661453876)) (node (lf 1369121227842879528) (lf 14027423944) (lf 140754200363224) (lf 1369121227842879528))) (node (node (lf 1220629) (lf 4094124077) (lf 139103053717661) (lf 3457321)) (node (lf 29139809902627) (lf 11953868503918762827842) (lf 1892455) (lf 3408231)) (node (lf 129204361715875) (lf 1053955576194228418) (lf 139104127639725) (lf 136351925076026)) (node (lf 1466515) (lf 1531274456545771588) (lf 140754468700348) (lf 1466515))) (node (node (lf 155037179543579) (lf 139100905971885) (lf 139652943790286) (lf 3350935)) (node (lf 125906229502117) (lf 1630279) (lf 1071983720075411622) (lf 3375481)) (node (lf 11879686315) (lf 14832771277) (lf 13503584176538449985582) (lf 139652204838996)) (node (lf 846777897163571348) (lf 990910679573102740) (lf 1153061708313116862) (lf 846777897163571348))) (node (node (lf 6241361941) (lf 140200551866527) (lf 7181459523) (lf 3162443)) (node (lf 15503532199) (lf 1646665) (lf 1117020815994978472) (lf 3359103)) (node (lf 7449468967) (lf 14027448519) (lf 203416228479026) (lf 1917034)) (node (lf 66524279119913) (lf 121510733439131) (lf 3482023) (lf 66524279119913)))) (node (node (node (lf 13691617436) (lf 103916399648923) (lf 8389369941) (lf 3490073)) (node (lf 3422871587) (lf 15235342531) (lf 128108474425509) (lf 3408225)) (node (lf 8560118009301034123400) (lf 12175328513094859710530) (lf 68726792478821) (lf 126455917625396)) (node (lf 11879678120) (lf 5704933443) (lf 2072701) (lf 11879678120))) (node (node (lf 1243039680132513813) (lf 4094074925) (lf 1826911) (lf 3244337)) (node (lf 55528357437477) (lf 117111747289283) (lf 1612349146650951718) (lf 3391851)) (node (lf 1053937981860438178) (lf 6241755211) (lf 1135037413930598572) (lf 128656283091016)) (node (lf 33538661834789) (lf 119311307530437) (lf 69826438225983) (lf 33538661834789))) (node (node (lf 120407060603027) (lf 1135011022429913244) (lf 193520355475536) (lf 3522881)) (node (lf 1026919682631049378) (lf 6912811079) (lf 136904835915977) (lf 3473785)) (node (lf 11879686309) (lf 15906611405) (lf 140203773485263) (lf 139652607492186)) (node (lf 12416606375) (lf 14564360392) (lf 17249059064) (lf 12416606375))) (node (node (lf 14832345243) (lf 4228358201) (lf 15772459235) (lf 3342673)) (node (lf 15503581351) (lf 1477224663142154248) (lf 13355938164705535475754) (lf 3473791)) (node (lf 12819243183) (lf 14966972619) (lf 15168323762) (lf 2031736)) (node (lf 991289) (lf 122610245001371) (lf 3211529) (lf 991289))))) (node (node (node (node (lf 1597587) (lf 136901614280873) (lf 990912328639266970) (lf 3293453)) (node (lf 14832607389) (lf 4765294659) (lf 15504007331) (lf 3490133)) (node (lf 10920724719606218145800) (lf 128107668906181) (lf 130307900334251) (lf 116559507521576)) (node (lf 12819226791) (lf 8781650092566125297862) (lf 25233924152) (lf 139654889193596))) (node (node (lf 13825851550) (lf 855787295844221098) (lf 68725718556701) (lf 3522851)) (node (lf 11476983971) (lf 55530236715075) (lf 128108474179749) (lf 3375461)) (node (lf 58827831861283) (lf 129206375243971) (lf 68726792429645) (lf 139650057355316)) (node (lf 1378133375302656034) (lf 14295916691) (lf 1711436585126035516) (lf 1378133375302656034))) (node (node (lf 98966516703378) (lf 68723570810925) (lf 8523604047) (lf 3424565)) (node (lf 125905424130211) (lf 125908377215173) (lf 131407143526567) (lf 3482023)) (node (lf 3288703013) (lf 7315497029) (lf 69826438324327) (lf 119860995244116)) (node (lf 11363464596172608667668) (lf 121510599237781) (lf 141304358887647) (lf 11363464596172608667668))) (node (node (lf 120409073868947) (lf 8523341883) (lf 6913040483) (lf 3342661)) (node (lf 1324083581899038754) (lf 127007083520195) (lf 128108474212521) (lf 3375485)) (node (lf 15906349229) (lf 7449747535) (lf 1144045712696983726) (lf 138553766936676)) (node (lf 12752191654) (lf 12765570287955625000986) (lf 3219847) (lf 12752191654)))) (node (node (node (lf 145140367032329) (lf 34638576115755) (lf 6241869901) (lf 3244303)) (node (lf 14966841503) (lf 97322144410151951708749891) (lf 1876069) (lf 3473751)) (node (lf 128105521160359) (lf 8560262138234951729288) (lf 129207851638955) (lf 1376296)) (node (lf 1450033) (lf 1513254010252525640) (lf 141303956185273) (lf 1450033))) (node (node (lf 12013756563) (lf 855786745484361882) (lf 139103053766861) (lf 3309863)) (node (lf 8338730055520019054755) (lf 55530505183301) (lf 1044961022799544484) (lf 3506533)) (node (lf 129204227498147) (lf 129207314800843) (lf 130307900350669) (lf 126456320278586)) (node (lf 12148170899) (lf 1744981) (lf 141304224522429) (lf 12148170899))) (node (node (lf 1269787) (lf 139100906021045) (lf 8523604047) (lf 3391803)) (node (lf 99517413531813) (lf 1026937276696404162) (lf 1071984270166999206) (lf 3506547)) (node (lf 7315234853) (lf 14832738507) (lf 69826438291535) (lf 1736788)) (node (lf 101716973625493) (lf 990910679573217428) (lf 140754603065566) (lf 101716973625493))) (node (node (lf 1286173) (lf 12819325087) (lf 7181492323) (lf 3375433)) (node (lf 127004935774371) (lf 126457260597442) (lf 1049465172316979368) (lf 3473789)) (node (lf 7449485359) (lf 7449731143) (lf 811091) (lf 136354877866086)) (node (lf 466997) (lf 122610379350219) (lf 3350935) (lf 466997)))) (node (node (node (lf 1417373) (lf 105016045559987) (lf 68725718605901) (lf 3277077)) (node (lf 1335331) (lf 15235326147) (lf 1603340847750348836) (lf 3440987)) (node (lf 6789194545579406164104) (lf 58829979623499) (lf 1062978719843958954) (lf 116560312827956)) (node (lf 97318524526761) (lf 1728595) (lf 140754200363192) (lf 97318524526761))) (node (node (lf 3557007381) (lf 8389107771) (lf 995415378645057692) (lf 3506473)) (node (lf 55528088969251) (lf 11953940561512800755778) (lf 1612349146651181126) (lf 3424615)) (node (lf 129205167055019) (lf 1053962173263995074) (lf 139104127590605) (lf 138550948364346)) (node (lf 12550824099) (lf 1531274456545771540) (lf 1153060608667254972) (lf 12550824099))) (node (node (lf 102815008792731) (lf 139100905971869) (lf 122610177917086) (lf 3408193)) (node (lf 810742502202319010) (lf 4899528771) (lf 136904835916005) (lf 3408249)) (node (lf 11611234469) (lf 15906513101) (lf 140203773485287) (lf 126458467762266)) (node (lf 828761849185206420) (lf 6376022087) (lf 140203706269886) (lf 828761849185206420))) (node (node (lf 6241624093) (lf 17114325167) (lf 7181459491) (lf 3195211)) (node (lf 11745419427) (lf 44535120453701) (lf 1925227) (lf 3383707)) (node (lf 7449600047) (lf 14966989007) (lf 1859795) (lf 136355146301546)) (node (lf 8120639541) (lf 121510733373595) (lf 3514795) (lf 8120639541)))) (node (node (node (lf 18120032302) (lf 103916399583387) (lf 6241820701) (lf 3162395)) (node (lf 87650737709102135901454371) (lf 14161633475) (lf 130307497681093) (lf 3440993)) (node (lf 8560118009301034107016) (lf 12175328519692063703115) (lf 59930565189709) (lf 128654940913716)) (node (lf 1466419) (lf 745555) (lf 208915598770268) (lf 1466419))) (node (node (lf 99516339626131) (lf 4094074909) (lf 778331) (lf 3309873)) (node (lf 55528894308389) (lf 125907840311491) (lf 131407277777123) (lf 3342701)) (node (lf 1053944579064430763) (lf 7315497035) (lf 1067481769849749676) (lf 1638472)) (node (lf 11363464596172608782372) (lf 119311307530389) (lf 210015244632158) (lf 11363464596172608782372))) (node (node (lf 120409073885339) (lf 1135011022429847708) (lf 23623090268) (lf 3547567)) (node (lf 1026919682631073957) (lf 6912794691) (lf 136904835915945) (lf 3506553)) (node (lf 12685025453) (lf 8707854109071898132676) (lf 140203773485231) (lf 126459138850916)) (node (lf 12819308711) (lf 16644776148) (lf 17249042680) (lf 12819308711))) (node (node (lf 12684894365) (lf 1441185969646010416) (lf 15369789635) (lf 3375445)) (node (lf 1035923583082487970) (lf 119310502125765) (lf 13355938164155175485482) (lf 3506559)) (node (lf 16040468655) (lf 16040714443) (lf 2039929) (lf 2064508)) (node (lf 8120639529) (lf 120410684874907) (lf 3178765) (lf 8120639529))))) (node (node (node (node (lf 1597603) (lf 136351858458792) (lf 999919527894007962) (lf 3326221)) (node (lf 8117414157133615939732) (lf 5033730115) (lf 15772442819) (lf 3359063)) (node (lf 10920724719606218129416) (lf 8560262142083443769540) (lf 130307900137643) (lf 125355600674856)) (node (lf 16040452263) (lf 1712209) (lf 25233924152) (lf 16040452263))) (node (node (lf 10403094675) (lf 855787295844221082) (lf 121510733455565) (lf 3178789)) (node (lf 12013854883) (lf 46734412128323) (lf 130307497435301) (lf 3391845)) (node (lf 102816082665643) (lf 129207314784459) (lf 68726792429613) (lf 109963645616186)) (node (lf 1482931) (lf 14698569923) (lf 1711436585126035516) (lf 1482931))) (node (node (lf 116558702747794) (lf 68723570810909) (lf 6376087631) (lf 3473717)) (node (lf 99517413499043) (lf 125908377247941) (lf 127008828350631) (lf 3359091)) (node (lf 4094042157) (lf 7315628109) (lf 61030076833839) (lf 125358553464916)) (node (lf 103915996995733) (lf 119311307415701) (lf 141304358887615) (lf 103915996995733))) (node (node (lf 837756402579759250) (lf 8523341871) (lf 7181475939) (lf 3211591)) (node (lf 1324114368627269666) (lf 127007486189767) (lf 136904835670185) (lf 3391869)) (node (lf 8707709976289488486564) (lf 5302214727) (lf 1076488969238724782) (lf 139653278580836)) (node (lf 12752142502) (lf 12765561280206010400794) (lf 3227907) (lf 12752142502)))) (node (node (node (lf 1376393) (lf 11584834534455804051498) (lf 8389369947) (lf 3293455)) (node (lf 999903581619609754) (lf 13356277955) (lf 1603340847750594628) (lf 3539287)) (node (lf 128105521160357) (lf 8560262142083443769480) (lf 1071986469458690250) (lf 136350717116456)) (node (lf 3288719401) (lf 14027440332) (lf 141303956054201) (lf 3288719401))) (node (node (lf 14161240211) (lf 1548349) (lf 139103053766813) (lf 3375401)) (node (lf 1351717) (lf 55531042054213) (lf 1062975421309026468) (lf 3539301)) (node (lf 129205167038635) (lf 129207314768067) (lf 130307900350637) (lf 128655343566906)) (node (lf 1532083) (lf 46734814781461) (lf 140754468831452) (lf 1532083))) (node (node (lf 50031738724379) (lf 139100906021037) (lf 140202699612367) (lf 3440955)) (node (lf 125905692598437) (lf 1026937276964839618) (lf 1044962122311188646) (lf 3539315)) (node (lf 7315365933) (lf 15906480331) (lf 69826438291503) (lf 136353669906516)) (node (lf 103915996881045) (lf 972894631594852500) (lf 140754603065534) (lf 103915996881045))) (node (node (lf 6241361947) (lf 17114325179) (lf 6913024067) (lf 3424585)) (node (lf 11745435815) (lf 126457663258823) (lf 9150634525732254580904) (lf 3506557)) (node (lf 7449468971) (lf 7449862223) (lf 811059) (lf 138553901154406)) (node (lf 8120639541) (lf 122610379350171) (lf 3416479) (lf 8120639541)))) (node (node (node (lf 1679517) (lf 105016045559979) (lf 68725718605853) (lf 3375385)) (node (lf 2617548835) (lf 13624729795) (lf 130307766132963) (lf 3318163)) (node (lf 8560118009301034123428) (lf 58829979607107) (lf 1071985919098699946) (lf 119858847760436)) (node (lf 11879694508) (lf 696403) (lf 140754200232120) (lf 11879694508))) (node (node (lf 5704687637) (lf 33539064504365) (lf 1135028616763637916) (lf 3391789)) (node (lf 55528894275619) (lf 117111478853827) (lf 1612349146651181094) (lf 3457383)) (node (lf 129205167022243) (lf 1679437) (lf 139104127590573) (lf 139650460008506)) (node (lf 12550824083) (lf 1531270608053633044) (lf 139104060407996) (lf 12550824083))) (node (node (lf 120407194837147) (lf 851282596235411612) (lf 139652943790238) (lf 3440961)) (node (lf 1026915284316102818) (lf 5302198343) (lf 128108608659657) (lf 3424633)) (node (lf 12684992683) (lf 14832738501) (lf 131407411994831) (lf 1785946)) (node (lf 846776247694688404) (lf 188022797254726) (lf 141304359002361) (lf 846776247694688404))) (node (node (lf 10537361557) (lf 17114325151) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 127005338427555) (lf 44535120453641) (lf 61030211084363) (lf 3408255)) (node (lf 11879702699) (lf 16040730831) (lf 1859763) (lf 138554169589866)) (node (lf 466985) (lf 122610245066955) (lf 3547567) (lf 466985)))) (node (node (node (lf 1433759) (lf 105015911276715) (lf 8389369933) (lf 3195163)) (node (lf 11208532131) (lf 15235375299) (lf 125909316706469) (lf 3490145)) (node (lf 1400875) (lf 120410416455883) (lf 59930565189677) (lf 1474612)) (node (lf 3959857203) (lf 680003) (lf 208915598770236) (lf 3959857203))) (node (node (lf 117108525670547) (lf 8389107765) (lf 8523604059) (lf 3277107)) (node (lf 55528894341157) (lf 125908377182403) (lf 128108608643239) (lf 3285391)) (node (lf 1053944578930204834) (lf 6241787981) (lf 1135037413930401964) (lf 136352864600136)) (node (lf 11363464596172608782356) (lf 121510330785989) (lf 210015244632126) (lf 11363464596172608782356))) (node (node (lf 102815008776339) (lf 1135011022027194524) (lf 23623090256) (lf 3391811)) (node (lf 1368103) (lf 6912860231) (lf 128108608430249) (lf 3539321)) (node (lf 15906250925) (lf 1695823) (lf 140203773452495) (lf 128658162139236)) (node (lf 104465954128038) (lf 16644776136) (lf 3162371) (lf 104465954128038))) (node (node (lf 14832378013) (lf 175926021685304) (lf 15369789603) (lf 3391829)) (node (lf 1384489) (lf 128106595147973) (lf 131407546245323) (lf 3539327)) (node (lf 11745452199) (lf 14966972615) (lf 3080313) (lf 2080894)) (node (lf 12416622761) (lf 999920078253867210) (lf 3195149) (lf 12416622761))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ca4acc49b0af5255e15189298afe22441d9481d887e24a2342c685103a06fa4aac2650b7d219616d886492a7000c00383aa8c1b183400e495185b6253e1eb868d0d6f1b1435b84b4929b10244a5c57f0daf1b5c36c869d112525264a486d90d3a251a4a4c6d70afd251e21f845c90b7216c22e469f8d421a7a477c00500ca23ba4a2c1af0af51ae635c84fa905f20bc2d34943916a16824a0c93b08b924fe11c85a0927b09bc2e7493b91121a62418c8310b0924e644685a0926f22342de4935909a1baa499c45d0b4224c6416869a925f01040eb492d923615ea495c0bd0ff124a644a85bc924f146424749258df21ad636c86b4924702f40de88150ff5248601b88bb9176161248fc4810a1d247627083da9237000c002848a92331a2437486c88f830e5c16d82af07ae1f041d9491785360a541854915834e244e23c857a922310ec204890f83f617c62c1845d0be21b5a486c0bd0389242e01b88eb0cff19fc2f7c5ef0d361172484c02f00d1241e0d3857a920b106c2ce4903872e0eca480c43d08b523fe10188aa91fb09842e048fb8406078a47cc22f0b6d182610285948bc31784304801c8f2715cc3c9858491ef03e440048f581f2134a479c0f9099d1a9e2c186d50bde1a9c24848f188ce1242477c333080d23b6132882a91d70e5c1da48e984ca09fa473c8030389225e44b84908cb7122c2bd45f78bee196a433c545096916961cb841b076a219c2d247958f2a1aa2472c20111b9238e2a284b683fb07f42c448e1834e075a152c2a505aa0be246fc39f0f5d23760d381d091b700cc46a48d98a36167a46bc4670a3a0ac424748d5834e0752469c5d70b5d182e305801c9073052c0a282828c5300dc41c45e581ca18a42f1c5e50bc523462a188cf81be12da466c26f03cd232e0f7819f046206f2464c4430b79231e01b81c4918b03cc0f345fd8bfa004a461c397118300dc1da48bf85b60f5a45ec51b0b3922ee36e85f5076922e611f85a0916f167445ac6e70bde22ce36a857e91630abc24786ab076522be091812507ca0f8c18ac04f062e0c543d546738dc219ca12dc29106960b3a12cc25b002a0962456c3a1080122ae079811a91530d541a884a8914f03dc26748a581ee1332451c7e1066122861ab82c8913f0d5c167489d88f212b23dcc42f0f71226e17384ca913307bc2c248978fb215fa44ac6f9109615fa338c6c50ce1224e21e845c9123206c36a468782c2006a2fcc5f90d0e0f5a447c59d111b204437246f38bf21bcc4304805900a0f5a345c6d90d15222e3e083d691131bd434348878d621a92442c46d0c230b6c25a436588f615ea1b1c36306c917b600e85ed0c21220e11c821091030e7421e83e490ff0194203487d84c220da43dc67f0dd21a6a43cc571076d21de2a685bc90eb08042cc487380ca08b2318c6d90c6121c640886a490df061413c486d90421fea435c2c5095121a63ca864490cf1e54340486588ca12d2431c46509711f360d787cc90c3110c2e0485f8abe173242ec45d0b7a216e408869890b3061401245f18be21a7242bc2010b2d2156321865490a7037c4004851888a117c1b2c3650b79190e3748642909f1ba4353461b8d42186a426c581109717c436b461d8dc21872424c6d70db2195a40cc4e71031211e2e0836f0b7d21160d482268c3f1b8c30f484387ae0db42de4841849a089a41fc203107b06bc0f0483b839e12ba41cc397076d20de0d3820103c118ce11a85a08be717cc319483585760f2a419c537003520c62d0882f8daa20b637486e6905710fc2e048298daa160a413c32f080d192e2fb864a904b069c411c1ff03c517d62fa868490430edc355c6ab0d8a1a0a40fc685103b1a84324481b8dd219fa40cc2050b31205e24988158f96191a409c6d310231bd4379480f8d621b4a406c80d0de518ae368862a901b17e43698584901713542c948098a5616c2403c2df07ae0dbc25a48058d161b6437c46698da219a2223c39d088e0b7c1eb48038b0a1f5e3eb86429003069c10081e28fff067c11c81bc8d631bd435847fd86ae006a3fdc2af09251fe623284908fef021421b834d06b614523f0c34d0fc11fd625684ab06b20b223f9c3810fd11fc62b0838100491fbe09b85168fdb03b426e84ce8fd7119c28d84f88d731b9437a86b88fd3062401247e788ce13f23f2c34f02b2006a3f1c13104591f861a785ae8fbf15e410d84008fbb049c11447db88fe15ea3ecc6a70faf1ba436a47d58d8a1ada3ccc79900011f4e0de80af095d1f4604282268f9f019420047cd84de089a3e5c5f30d551f063e086868f5302dc3d447c984de174a3e3c26f0ba91f160d782268f8712042bd45e38bc600023e0c5f90cf91efe25784a909c603523dec037037d1eee06f81e68f53000405f87a88f7310b400d47b784a21e823dac5110a2e05943d9c34f00351ec62eb85d08c17182c2ffc0130bca17fa3d7c5e10bbe00023d6c487065e14523d5c0010f53004c2ef86e10bf919e633c86088f4f06bc11247a58bae173a33cc6e10cf11e8e13782248f4314cc298801a8f3f0cb422783fe8f1f15dc3c7479d847e167a171c2e30f370ca41504799803a178c371860a8f2f182c00e47958be21baa3c9c6c70dea1b4a3c8c2950522143a3c7c0f3099d1e3606181d48f1707ec2c1478981a212b23c3c0770035) (q (ReplayFast.packedGroup 6 0x11344214a57883625ba511ca230dd50d8e222836294ab17f415487ae94a716cc2d885370f7129461b683d68d7b1af4460839b8736178a527c47b09552936052813890ab08c442a4a4b8d0a23aa524c1b103660022523c04d080129160b6817302010a9e2f0860d0f2e17f435e85e707360a9c1d94a439096193a1b1c36308b5215601b89cb10aa06fa520c489025a144251fc41d007223aa51ec3970c49014e0298212947711ec29784ae947306cc0184495817a1252426c9f9109926562d985af132a10024cbc7a10b6125ee21485b30b5e05941d0899712f614ac29a801b00f2020420283d1146f0dec2ef497b885216cc2d781650742265c4bd808100361f84202802713c125ee0b283a108520f341e883d906b20b2c00d829112f51af620e84190bfd04160cf8104875f07042b683af092514a629480130d790bd617a845a92bf257c2c04a358bfa0e2e206838b08b508de1518107895a12a40b180d4820b08dc073c0b90379025e0838105012e039a451c52b114622be4c685ae914714dc23d85b102c2055c25785110a2a0afc1be88a28bf317e436946958c9e1a54457820e9467102c518c85b13ed28be23d852b0b5e16c42548357145b021421a4a2b85b61cf2514c5f70dfd063e0c7860a944f0e041754a2588f213542654a2390962262510c3a3057e0a8250fc65d116528764fb86ff0bee286e1328a198462272a119c57703c1054605d82330322048c0a84a1784ca08c450ac8610dfe284e2fb89ca94230f64507c4db0b25188632883e50c420f8a506c0e301c21e62505c60f14131b4c44c42b5856a281e00086648ae715cc32586a293fb27f4028462187ae281c32e80510342179c31041518a3e0542503c46508d619aa502c1b101f9280e32e86f69403102428c85ae8cd70d9c17080010cd527fe20c82b1076527f630f879693f7102c22e49f983f207bc38049f784ca1702351c2310d4527d6221843d0eb527ce0948512933b04dc4ce49f1858e12ba4f7c183030e02b24f6c0f709a527ae011837b13d3145c348813893cf0dfc1bd82a093cb0dd41c849e386fe0bc2471c46d11c5277e4ef87790a361d9a4f0c08b00cd277e3bc89d90ecd27763b489db8a36123a4ecc467091d275e3b9851b0ec125a623d86cb12d127561c1856b003e11624e9c48908af06ac2bd445388ae008422949d18746121c2bd49cf8906132a4c8c1ab0af6028c0e8497983a607640d580d692d30e8423d82bf065e0f442878691080a14b43c346f58dd210dc1e546e9879e020c1e546e3835a0e942bd46cb884e1b2a36cc29105761b32364c003035a1b22368c4cd09a60c0427946cf90d2167a366c50f0d221502330c0a10cc11b2e1f6842b0d22006a364c0410d8f07540e9816101ad1b161d0832f064e0fb416583ca8d7f0f6426d85988d47067c0f580bd03791a8619782a08d2f0f64349c4e10b311a4628781590a2d19d60fb82828cc3055406a465381761fe20bbc177139d004e32980128003194c000401d8d2e00722f5c6bf0bd517a635f85e88bcf1b442f3465f8dc619d2312c6d90c49197637486c8851b1ba414646038dd2180a328c6e90d251936374864c8c1f1bd4307463f8dea1a4204ec65d013918e632e86508c0f1a8430341518d8a05422b9c6cf0ae518de36685728c4b1b2c2b9460f8d8e15ca23bc6a308ed0a3632f828c8c0f198414641a58c7e06920a8c63902a1180e31b8150813b189404e401d8c1e0072009c6070025180630080128bd7180c00940018bd600022f4c5e90001179e2f380008fdf12243f7488788ca221a496c02d125924860fa892091df0ea447748a789ae2642420c1b112d11fb60d488408dc312144534627890a1fb22efc34b12f10306232846f08e2000406085df0dc2189a4e7c153032d27360d7899a939707b413f49c9810a10e44e3c01904bd271619683fe93870cb428a49c1865a143a4dfc32d0902155c28746e7865a0e122c1c6e70b0526f628384048c8b1b643224805873a20124ddc1b7044d1aee37486ba93730b0c25846e78dce1b524dbc08b044d26d609782249367056409d42478842091c2d0460580261a5c30249b188920e741eb4745881e1d124d7c0a7014a08924d6c40f0b3926ae446859e8dcf1ba4373859e9353055411249a78aaa175233cc38d0cf200724d2c1370449268e271859493430e743a2499f858612a24cec22d044a01e43da453b8a56144229cc539003214ea496c02f1259266e07981de9333005c00a853c932f0e8421485b3115a26561ff816500f2264e3f0801a932311e417384ce931f1a74210845c91e712144794909835e15ec112822b04da24224c6c4330862006a4c5c44108be0d841eb4989802e006412b4987811a09e24c2c1d503a2260e0408046930308d439748b188ca22c2364c6c90ae525fe137896a902b02f440a892a92fb1004201829d06651da623284670ed125ee03c8404902b20540de497985220cca443c4b5110e123a48cc57312320f5a4bbc5dd0b9925d60cf81bc92e70ecc355849292e3175c2e645ef8bde1b9a4b7c63312db00dc37785f511d525ae0d781e692d303e40f346818db21a024b3c5550b991aa636c86a88df71a2c1eb46198db2186235bc6b70df519be36c866e92cb143411649638366019a4b0c7d50d19257e40985bc92bb24942de495b916a) (ReplayFast.packedGroup 6 0x15fa5e4c465096d2f1e06e80ac968307b45a04bc5834e2b125dccbb901ad2f0e28d846711b212445e0c22f015e07425dfc09f01ad2ef608e811b013e036a36cc2bf0db110961cb89288847090c21285a08557108c15583b2940b078450281e4977709bc41b4bb9813e2002528c3a70af50dbe1b78a509087222440888428f9f0ea43e74bb784ce153c2df4bb5846a167a5d9c04703ad2ec619783fe957f0a4c2bd487983ea2afc01b8878975f0a6c1784bad83ce04340f04bab8afe1f642494ba987be0f3a5d3c06504552e9628d8490974710542ce447787be0f2a1c6c47707192e8637586b509692e7e221895c973b0a541674b9b80ca10125ccc2db110d2e5e14a82ca94070a545b645e9873a280c41541a58bd2069252dc3a314b52e5617584ca9727080c2ca4b91849a06a41124aa58f222a9259ac1e3166a07825c7c005008d2e3609b851495e307540e8808115e12e2e0d481d117130924125801a970f06ac23f81d503a212ac256808106b22bc60b2801a9563110c2de83d706da0b822b6c6b111122ac41eb854d0ada0e7c5784ab18d6222245584b8587b62e0e007830a97030d6c042801a86c710fc2bf86d30dba207449488110d3e0ac415785c106c6116c0ba867893fb093c2d8406f87d20f8c03789fc908f1e8412a85b282db16fc423816d0f2d2dfe26684cb05ca03e40044b7d8082010c0344ae987422ba44564b7b80722ddc5bcc87b11d52dde20e845c96eb15e40f14ae586222b941864b7381020112549c1d50056261247cc1fb0b121b7c2fb88f904fd1af61428a92801b00dc49a8b5100961af42fd800c96e3021403d822896df01141e84b6d86b20b2a5b5c4490b792da61a5833096cf05740cb4b6580f2019a5b1c15502712d8603d806896bf020c0234b5d8902134a5adc1d303ae081406b4b598886116a3d4c2b105521ea2303c80705ba0c7430340bb817602d43d54aff872e0edc05e8935055207040e2856f15fe12442f3814f0c0124d605b81a10381224644883b6903f00dc40f4869926a16723ffc8690ffd1a9e24085590d4d2d5e2aa85ce96ab149c410c2410b3d207e1578821103d2d4e006804a96a308ec05f81c4969f0b6c5a6c39d087a0f5a5a5c40911712d260c880bb02012056118819f10292c7e07e8187163d207e05e881f0ade1fea5a3c5450b7d2d16369881111912d0e13781e09683106c5a0496d883625b445c4b41962a15c4460493188ba24c445c4b3f8836240a561c4dd15852cf61ff8b3b8706143a59cc55b089e175259bc18703cd2cd60c280fc9667061c07e4b3181f6079a532c47b14c92cbe12681d6965b104c2d040e78476039a595c271044905160a2827c965308f458c4b27883622e2592c13504592c8e1b584b4964320b445c4b1f82fe144258ec13504e208b258dc13b04552c662c28849909209fa226c44d05ae0f5a58bc4dd0b312c5611f803708362c4e0df86450dd622e2588c18304592c3e01b8a4a903f02f440f4b0d88121682585c5490bc12c261a1859c960f10a4582c3a107a10c661438318960707d455f4b0184fe2bfe03a807111d51a9e09a851083e707cc05e84670d4d2bf6046808b0451207e15787fb038215b440f46858d0a0ee2367c6cf037d2bee375859e95f3076c2664af7861a2a0c1884af589820792579c4cd09a6136c1754af1941a12e2577c2750b9d2bb61588a5495d711b44a74ae986f61012478c0bf11e12b9e297852d003525864b084b895cb0a641b982f095c70b7416f879895c3094c12a801a8ffb16c42d7825304aa1ff256fc5b10b5e12ac042868695bb093c128898d00360d642d74adb92f610a42d985af049e09441ac801a95b30e5c01b8685076d2b5e14782f095ab089c0ab822c95a72114115818113652b4606884aa959f08fc0f580bd159b1aa43228491159715bc0de446b88d606843124ac9848a149c2cf4ac788d6068432e4ac58402077a561c0f3040604624f4c57713d1112e22585bc9583113443b4abf806e200a2fcc3970bf12af649f86398c721bc231bc5f50c6d1ef60f687bc957711243ab4ab982ca095a55bc2ff051e0b2a40fc81f076d20ce29a88328cf711b432e4477802619ea000c00108ed2ad64fc858095671bfc2fb8aae956312d42b683d6955f07dc5314aad8a46167a555caa10e3d2aa60fb828081c311c407084b6954f0a44552c34b05952a8e53583d09543285c3bf4a9f823e013410942d585aa2a4a54ec07308b92a6e535840095330e8421483cc952f12ac25784e1059121a6434893e952b21a40df46b7874227d216cc54d05b21adc43b4a93873e0f5a548c40f127d21560f68854951f0e7432e4a8d872e0f5a545c1b303c12a261178210950f143c542c5a907fd287621f8a1c95070dcc1c74a8193c2101253fc3d9020929be53783fe84d3178c1344a7d895e29ee330851494f30ea40d9857a94ef1dd4233876294eb06c4539c4890af50cee1f2833b07d129c600582f894df022c202433f88be0cfc22e4a6d81f6134a535c077004e0112534c7a10b6d299e29585b694cb14ac2574855833e2152134c2690f2d194e293865294c7099411a827e8e8b106c3a24a61911a170217dc38905ae0bea52fc4410f2d200e40181be94bb15dc2664975858a12c2082c2c5079502ce4ba810501661eaa52dc2bf0795296637986e49087))) (q (q (ReplayFast.packedGroup 6 0x33ec67e83950af533f63be874d0ef633e620d892890e32e342b183848987129423f826f036a001c16484c306962e34201856304461304056407184de01c4574821919f20cb42db826105461df44eb877f088621c20f9c7730e1a1d843bd81f30e3d33e60388ae9043216dc1d0826f05462e341ff877d04c210ec4eb887099db12142bd48718efe1dcc3b084670b8221c4247407184de001c12d82cd05fe33e42ba8ced08760e0c0388cfb8bb616ba038c77d0e9a098447a807099e703ac0564ced854609bc12d800719f215d45c681b5080633b41118563098233cc0564cf987fe101410c8cef19ef16dc3be8cf588761d3413080718efe1dac3b080710b8133ce05787730ec21dec678c467175533be2428bf88987129423f81b5000e0b241a5835108060e1411182ed098602b2676c3ff07420b3c166835105fe0e12675c251003531165c48c44901f2f244078580976306dc1164547874e2ec2071c0e30a8e12da597c1a9165d33a61d08ae90bbe1012673c3d10066200a672c4290742294c2d7852b106601e40408ae9080a177c1e84ce38aee0752670c47909b203143fa4cdf89a6134423c84f299bb11e426c84cc809f013c3d54cdb84b60c2a64cc4791931336623c84d70209335e04581af045a26dc0ab813a99ab18740284cd382fe079a31ec63d0325334607781e6999f0f3c3748044999b03bc0f24ccb89be0b943c74c7d8abe31f23f4c383011a1fa2664c32f18b5266e0d381ff133517c60d381ff0be1291e2ee85d0832f10245234119823604640ad8196998f005406b4cc581f609d40ef4cc381a62bc42574cbf872e2462585c54b161517c607981e284f7110c20d8cbf0b4217c4221827b1983216c4304cbf8836110c2f74cbb9976100265ec3a1115a32ee1ff805d064e006a65cc23f0cae09fa65bc1fb163132d6101800e936b093c4da4cb389ce0f64101859899632dd40758008995f16c42d7843115c132b605681d102ae04f2655c275189132a606284ac92bb15144ae88e2994f030c0e84a27899a289c2674ca5801e0c22099c1330049328e2bc80c704a6075a3c9c46d0f253286052813d004627bc26984cd09ae0baa64fc5610b9d282e2368a0a993703e407584f093e3326c129825513e1326e2bc81d719360f0441985b6993b08ac0448068993715e402181d69933135c44d43bf8aea12bc16383bf192f16dc64ac2511927093c00d4c918b6616bc12888328a7715d429d49f18aea006c41989f0991f093c4c646b988ce236428d86b8991b15d42af85d506fe134a0a2c14b0289322e034801b0112093c644c12b0449321e4098954990b173c2e8818319070e0c0124b61845608940448b6099030e5c3c94c7f817e1fe40a781bc98fb0b9c2684c7b8856109c00d4a0b833e282a5d2c467174931e657085b118ef058c0eb4c75889e31ce228802481cf178c2ff81a101cd31c62e78c6f93ba079a636c57506b20d6c1e84ad181a22b44256835915e12036406882a98d7021412e4c6982ca058c0ec4c67883622f2632c4db1705318e3d08510936f02344db4c618b8624945e44c5f884e101262ec1cb03c1316e28a850f030604e262cc95313a5315e2ad8c5584ee0092629c50f0a2612240c0813898a310b42178c4f95c2265a423c8470b5d313604181d2820b0b1408284a9095a1ba41ad8c4b82c6006a195c007065604ea624c5610ba90d8e205839906c5311e26b84cc988b01741154c43811a02242004c4184ee30fe13a802487cf01441f34c3d823e059a61dc083006101c620d84430f820e5c37c86f70dfa1a04345882d0d3e240c47583d70b3a16845ac82b100e20b7c293838c822304440074c3980c230de4208008986b1bac3408902986701840184c31902230be2a288c8985b0dfc22c4c2b81f61332614c9371179309e0b08224910f15144434c25976a223644689f693b7119c4ed4c23865e0baa5ccc2af173122c61cb88b098430d341994c1f880e0ffc03d8066983b005421c4c1998321d2260dc465091d30665a0871a86e30d2420383ff00f60d4c21c434986e20d241c74c1784b6101c1ff807b06ae10e233fc67f1181305607781de9827020412f4c11840608b405280fc981f09d42ae85ce981b06242b34c0b861a0c3c1a882ce93bb061c01248f189ea27722b2c51f11e1158e2b180230ac918861ce8620981316e455546d9852a1b6240ac1eb10292c560f68b1481cf07ac073466b851219aa4f5c38313d5219e236886693db12144f64b8d89122e32526c55516b91e8e0d787a2944311f45104a0382fe293224ec49d14052d8e0508b62980f0c341b983109137226c0124c05883620c2601c2a30961300623782dd09692ffe16283d097fb03f44004bfb8006032c4c24bf9836a15ea5fbc81b12050a7614e833097eb106c1cb892097e706bc13781de97e3000c0224bef834e26140018b3497db00cc4754beb883621a25f4c2390d9d2f9e0ff81d0916f102445b4be58472167a0a3c14b028e04025f1c1af06c92f8605080d697bf09342db4bdd806607625edc1370a212bee11f8acf15f52f661008594832709fc141816b03252f5e2bf86d5105a24125eac00317a9281e50382b297ab027c4c24bd3845e1f325e8c54f0b7e05c45e44bcf87a60f341d182ca979b00140224bcb8292053c1414461868e0d042304b45968a) (ReplayFast.packedGroup 6 0x35a46c98d99990636526cbc4db0ad5365628785130aea088c2024d9383121e440044d6987fe100c2ba82230a292a964928aa5093234dc0388d69011a36464f580249b1f02340124d69924a2a9424c8d3700e2151c6b38009138b0ea44e280249acf0224629c00907521002552caa500e224946298d4b04f201c44928c531a962a941d0879f0049349e1d083ff08022a9c6988d26954b01c44928c531a960e840118189187e2a9418283cd1a6222b413a845898a7096c6948c3f004a35641ff89eb07062e7400c8c52987f06244f98c52924b30fc49284991ace0e846b48ce89b1706bc6b2857a9acf01c461f8d67124935ee3e78d7507fd359e6b38d7b04d6362c15c8d8d80120dee012837b1735362e24c81af14a236046b64d89835e29425cdc3a91735359e3e78d751acd24be0d6892e9b0f15fc39f4d858b42106c3a64d83833e2c0a6c0c34b05220b2269ec7330f06285c39049259af634f413c802308b224926bfc041007e09640b3801a924b35ec69e82790046177c0388d608e7f1e0c3ba873f0eda2d1c16d892510cd34f669e8d7d889e31026bdc0210bbe34a2108c19f046208426bccaab0e6d35de0cf8231160534f661f849900e235642bd840107fe00b46ba4c3f9a7a30fc0388ce900ca08841d0857b052a00226bac291001135ce6a8827899f31f642e086f90d52212c67c4d6f87be0f326afc2ff1a6930fe69e8d4b187e09e46a88d5e95672acc4fb4d5f9a7a0e8401185df07fd34d614782ea987f34f467480891a6a113c61f4d5b860a0f7a69acd3d19d2022469883a107fe0d2c1488d349a7b356c12d8d5f00e235bc1d38d3c9ae303640b34d6f84b635b66ab84051ad701940044d5f9ab601c46af81af1ad60e9c14a857a9ad70b3426d848b1aae25126b4c2210af5357e137825b04c20a8c6af87cf1acf0ffc6b2c3a70011356e0388d5b04b634a413c825b004a358e2278d619ab20ffa6afc43b0fb2170437c86f7109620b42bf874f0ec61dd463387809abb2d942db4d5b80e2356a698c0271a61356e6ac8275003e008c12d845907fd35661d38d57875200226aac9d70b3d354e00f8d51804611626a7c8951a7535364ef87849a870c0c1a882d09a73005c00c825c98330bfc14782cc80e334e40388c191a9634ca69cc0711832352c012818110b2350c23f84a51a71352e04680891159352617589ec9a8f275c3be4d458b3e1cac11c87189a87350c2448d369a87007c60c83a1000e000c67480671a62005c69acd27059530660388007183234d423f84a51a7e350c0128063011a100c2ef8327026e0b2428884d70ad5350e0da81851a8304c40564d3f84e209cc0124d35983201c412d8d35011a34ca69ec5b70432101269ac40300c634ce13580249833001c0018c190aea1264167825b002e2a041ff4c1980e234cc1518d35094a135c2708c190bbe34dc012808d1a6e00940448401072a15e4620856b0a22029413081e30bb607a42d78bf51a761be442585890ef534ee67b85c09a6f06240c085109833306469b808d004a21640c08d39836202b269bc40300ae009442c8181015a15e41ff4d3580e2001c167825b1a52005c00180670806310422c4d33800e0b34164847f094a005c1a58c19983234a6046808908053066001802510b2019c0c084050af202b2038c071183234a418280210742000c57483cd1a6301dc0334d29983234a41d08d2f88fe06c42bd4d2d95561cc2695caab0e6934a601080711832001c00182cb002e019c5744d27860a0f32692c19f1105344e26980a70af5306603880230042001c689847f094a306418f837d06f62a5c6928278912322442bf4d2584c225dc2db8ae11a3f347c3a64d2390aa1c82690c46d096d347e39888550e3d34761cb874c9a371d2c23687489a331d34314871e983301c40118021183209e268bc3970e51345609e80ac9833344c252847f00e2008c0108007000609842278d0f07fe01340338579002e005403b80790b6e2a5c16481d705fe0c0c26b84e5070a150c2ad813d015a037c3be877b156a1b5432686d50db6206c3ea8c19096e15bc236898104221cba689c071004600840038003059e096c00b80671a1e09e2688c41b0e8d343e22784029a0f16340f14cff8ed2124c478871d017a1c2a67cc57f0eea1d8c4ed87808fb31e0c3c2857f0fb2277a67ac75f0a8a1d725fac7830f0a33e43a944c38ede1db43a48bf50e3501c60da84c307421f6c0da807109860e846768ae9043216dc02e822304de0a8c683837b171a343427382c1003633fc67a4d0d910e1df2685c205194d342610281d0910f275c3bf876b0ee61d8451588869a0f01c426183a115d2086402e8223000e000c1ff831f0596006c18284e7079a33d406380449a0b110c3c24cf788861dfa67ac0230332059a261c07104de33d423f84e109862fe41ca8cf68e7712ec16d873a99ef10ec27084d519ed340e3bf876b0ee628ac2a28aea9a031dfc3b5895d0ee533de130877f0b821be434583d7145728ac3b54cf580e209bc0da800704c20b3c12d82cd00320d445c682ff09b6139c438843b19ee15d467a877d17be16dc06e8217015a037c3bf876b0ee61d842a28c608ed31da43af846d0eb933de202821919ed33fe051857a80e306d4038847f094a33fc57482c50446326c0564cff80e211fc13781b50546)) (q (ReplayFast.packedGroup 6 0x13a40388e0905fe0c0c3738e4308a2392463d83ed004a392e2ae89f29c93379c71e8e3f09d20c1417f83030dce382422880711c860b041e68e49003601c4012855d0253065409480ef0315392601f80250aba384e70980089c87114444f82cf04b6005c20289631c6138266f38e3d1c7e390c2748c1705820c147048409079231ec6df8e47819a36f2315c62b01c938261ff832d079a349c7048e45803e15aa721c071148d390603080089c7f137c4df84811c6e2a9c1658df10a1e317c2ac808b004938f66f3807109e613ac17f8e371c7a38e671c89a69c7b13ac2408d2d1c4238ee37180089c7312044df8b5708a21714526851102fe009271bc481137e227c167825b00321454537813318b5379e1518e331bcd38d63b48e239a8e388a719c3a11c33351c70c4e3199a20092717c72f17ca1c726a2cd470afe1b54427882d0efa123c6a24e2d8ac203c42694e2b8baa38741ff4e279a8e0a8c70cc77b1bc215fc36a884f0efa34446fbc9d90ee5379e0388e191c4e379c6748e1f01160c1416584e9002e37da714c0cd03a1389e3a6877d083636a2712c5dd0b9d388e3bd8da90afe1b54427877d091e3442710c1ab19d9387e6f38ce909de0f3270ec37d0bbd386e0ab81d69c3310246d44e179bce33a41e684511a6137de4b18df69c2b005c69c8bb29aa3144c6a88138842708e41094e13891204cc2884e11891204b428a4e0f84ca2c62703c05700c2381c00d4e0d80c2079c05280089c170ffc27784049c1310043c380271c0f29040044e059a62075a701cb1f03cd380612d802519a6144a6ffc20703c137f62bc81e692bb110c4ae4dfb9bda21826fccce9153213be0458d30821337dc27781ff1b7a04240f24df78af612fc0f34df587fe379c12d4df384ca1caa6f8caa705960d5c1ff4def84ca1cd26f6c2650e5d37ae2bc80f503cd37a6214889e9bcf0ffc6938c058042177a552cc050e95270e09f818b097e15ea43fcdab0b4222f44c0421f8ed61cf44428772842b1dac2a2877280e3270c6ed821f138601c41ab8aa510fe126425284d509c62a5c1d08c7b042a375243fcaa500e20d5c10f89c3156e0b3c16583a118f60c0c26d812f1bce3754244887f1b2f0cb4699c26d1a6521fe28981891b2e0e0c43f80089bcf09c413986e700492a960388357043e270c5528499094a2a5c1d08944842b09c40cc82150af52a960388357043e270c20482a3059e0b2c21484db04de2a920bdc18102f6059a58dc26b035e2c6a6f2c40700f610e26f1c409054637863a684250ef536be1388dae9bbf0a544a24ddd825e14526edc2951b11087e130821f0ef6353c3bf4da1811a36826ecc4990af5375e2bb84891b651b9e227855b0dcd35a60d48d689bab34dc0978dd38a221454196856a9ba31ee41278dcf8bb6294a6e6cd1d19f9087e13789c2842b087c10a81669b8f0fb428783830ad536de1ab82a3081234f40d38dc10bb6371a49fc2351b6e24fa6e5c733127e1c826e4c3a11b391fa61d387e89b8f314421c4dc58af6274c6b9c1ad00111fa6002832f0fd1270e6e28d73138537166be89c29b4b240c3a849c380e2270c00283a71b491c3e1008bee8d0b1d3c399870f0e4200dc0f8819f0d09370e21287509b83020c04281d69b7f352c3bd4dbd83fe235251cc22f196d270e51c89c31b770e846dcc4991b3928e64e184a5093228e40384d3d9a7a2aac6dac7291a2e24a26c8c0ad001136363948753142e1c526a5c77d1a4715fc36a8c83905a30fe38f893f0e6128e61ab8a97147210bc3dc8409054636741d4804704c20e5461f874f0e6600246518d22987f24a43a64a3986ae2a5c20482a30ef60984524857b072a24a465b8729046a1d424e1c0711b1a352c04683ed187e270c6418790938736340388d4b07da30fc0468d9118f6270c1e483ef07d628e26d7c44f004936461ab889f173a001c6c84d4b9b1a01c46d18d4b07420f2463d82b71b5e36e46dd8a411b6a09e26ddc18904f1270e09680250912270a6dcca75011228e651c80089b5f01c46c68da306060d5c55b8dae9b6f18e41074db59a6e30fc004857707ea00c26d9c031001136be13b82751b5e36c62ad80249b5f1b9c0124dab8c661caa6d1c35705a20e8455382cb000a1fa26c6c0711b1a0f0c6d18429081236a42ec88571a59368e6be8d8d074201c46d180051b4b0a443f44da39b1a0e840388c7b08520d5c16582751b46369427384db1b5536b649680669b570664524857b091602a405580a302ce200412c4da98ef622ce4598da79a8e24926d2cd9d12ee157c1be891b0fd1368e6d080248fd31fa42034da1804202242ef84069b3b29242bd4d8d80e2096c44f8005074e1fa46c684069b33008c13c4d8d9afa35ce0468d729a9b15fc481874e954b1df46a382611549352e12d889f000a1fa41d38406954b1da42ce86eb0dca1aa44088d4d091e33d42df4925905a16743be47e980f60224033407180e2249455287e9093234dc6cc82bf1a9636341d088ad04420d926ccc9250fd2126469b8aa500e23674046837b1b32367e15c80089b3336740468aa5124a1fa424c8d371b0236626b4cb8903ad1fa66b48d4b154a36746cf837b124a01c43f48d95856e00223f4caa70fd236526cfc26b15493676552892500e2366e2a38d938f9e00226b4caa5124a01c412d8d291736) (ReplayFast.packedGroup 6 0x1c1c113822d133a08bc08f877b042a15fc36a8aa50d7611b427e48a18af2291c1fb83f9171a089c73b822c8e0f15e470e83fd078f04dc1164109902e01c40d4870702120d5c1e48c7b171226a46b4410991421c1c1d08d85060a205c1e38e01035201c40844e01894a0b1c6b44d858e0e0e841e6804300e2205c6c28915008238044cd84f29c0306a47004d85902e1c1c1d08071079a010c02081a91c4606a41638d849c4713a4700c2c11b0b2e2400d822502560022383c817035201c43838357113e2e24252884503ae3704032804681d300940748d408e0f205c0388e6d17362f7c1518d85059e0b3400b870709b600245c68e01045e1da46a38761091e1f2c3768d550ef938060d4822501422eca5f5c41b0e951d9603184511c011c1e6c282cd102e01c47368b9b17be0a8c71a84df00122e346a387070ef6388c2bf84670daa206c72a47078ec61d943a3870703f22faa478c8f10f2a2362552c7750e1607e45524e359b0a205c5ef80711cda2e6c1518009171a38d273dc48b0152079a73ccbd10c15361603888371b0939de10e81311c02343c6394e759ab20d926a0cd41004939ce012813101ea02b2738cb8d001139be2878e3d0ad5361640b80711cda2e6c5ef8e6f094a06a41648017176608bc3bd857f0daa20b46c2877c9cdf12941618b891ad2211402e80469cdb06a41a5825b1712129411288451ad201943c3812b1ae939ae5248b349cd304e42894e678742382c1e64dc981f6077a6ddc5771669205e25e88171a59228603888368d0b1a1424c8dbb11420e842148ce50b6e0b1c2bd858b15c20f340408029008922866dd868509c2129424c8071152e228400b80190b6e20dc12b4dbb9b763722730c3a11c1633a42ef8e15804234c262fc58d03c1205e03888370d0912f6342807118be205c26a84db154e0b2c166801706ae0e844e18e0b0af60f3425e8e6698bf1a142eb897b0b5e16c41ab889f0f72058424c8a96902f01c43428e151cc2205c1d08aa7059637c400b835718be11442278e0b13c200941e6892d0aba399e2c585ce902f1a140388e61102d39963ae87090d461c6a40bc4e7106e0a8c398876b0ec21c3440b871e9cc7069c10088d50af6028c3634e619b76385603886850546372444f82cf059a096c2738ca11c2a1c463a68e610eca1dbc388872308ca25ce05e839712e5398661a8c3e9c2b34e400b89c30032398400c857b0752385406b809f1589205e23280bd102e1a8a730c5751c16075c0518b5a9b930a8c34284e1093222846c084a5152e005c4e1857b075238541ca8ca11b920ecc3a64dc98d021bac61f877c99431d34505c41b0ef9270e2bc840514de258a342c9c31942372421488a109ca135c21787b90812129424c82a314161ccc72d872104621a12505c42f0f7210a42048db51cb63674204839507520fc449480090e921c547088a0b0e95396e1298e5a911b22343194e5f9cba1df26b9c1ab1ae5213642686ea9cbb18cc3984e5b834e241c1d48bb29943328467d8dc885f3012417c4e598e5e1ddc557870a8e4f09943934e538806394c0334e578daa1b4c40d88110b7a39542a2876f167e1d2272ac777167e1d2a552caa50eed39462e08e511bd9394e1d483fe9ca315147274de78752379a604cc090e6137264e184991b920a8c6e6473f8e66099439f4e3f8e6a106c3944bf59c7e2fd2727c2650e59392622187829c7f0e5c3a94b3d865a2cf26c8c1331b212cee1968b3a9c6f07bc3924e099a9e09943984be7834e2f9a6facb73079937a603c89629b2314444ee8d909b5b27740f24d5b8802101422785de994336b46fa85b700e20ea46508d5b16ca37a4700c5d51c3a100a6adc9c3093201c459c8d5b0a1e0fdc2ea4ca1938637d41d08579093201c42288ca1134e38042db807109ca0b0c570801f040e28126fac0711bea11445234e019b02392428a4ca188a2007c01084a50932177c1ff857907420ea42ea80090ace135c26082c9015a006465040e781ce1e5a6fac0711b5a0ea45238de9889e379e0048deb004936e62bc89ef1ab136b66dc89c29aa338f401249c39bce37a42d785db1aa2379c4e185750742096c6d685151bd215e40388e4e9123224403989289b5b379c6f489c3075235440048cfb003e008403884510baa21042b34d5b93ba37f26a8cde71bd216bc2ed8de713860e8412d8de907520b3c00b8067080616bc60c857900e2113c2e28a9b175a13aa54dc02513da00224e1cde71bd216bc2ed8de71bd2270c537825b154e0c1454c80210bbe0c9c2db8ae108a22a6a4e1c9c31bce37a40388d5b09d213ac1828d510b6e0b0454c85af1a4e2b8404085db04ae17140ab8e4d18c535466f482cf04b6005c1ff840512c6354422780250aba38026adc9c31bce37a403889bf1c6e38fc2798d2705fe38e422c49c39bce37a46fa89c309d20c146fc82cf04b6005c6d684049387270c6f38de919f5270e6f38de91bea01c422785df080a382c4e18d5b1531270e6af82cf059a009400b801909be15844b1819b13da270a6f3c0711bce38242ba83a1059e096c00c851518b602946fe4e4f88a2392670684029c7b143c0c185149c13382471e8e489c9b15dc5d64e4988761dec2bf86d310221dfc721c9f70e61354644f82cf04b6005c00c840514de278400189d51aa138f66f38e3d1c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x205c1ab83eb0e160b3c6ec8711836e0bfa385c3ef18f6130e12d8c1915a9096e0da812b0459043e0878005074e0a4414a84c304b60ffa382c8371a59130e2db840514de15ec10d8b6484b7043c148829504b61cfc1d38007000a01c415184c30e16356c2288e0b13c22d9400a8d931b5a0adc27384db01ae23843b48d470ec2123c357864b0e2238fc5058e650e0a205438a4dad9ab6278400b8451089e0b4470b858b0b2236b42e74d93874e0a5415182bf1b23241c3be88870dd61a0468c488799423972385c4c3021e0a4414a825b0e7e01c46a982a30e1636443be8d5d09ce13744434d5d9b22001c0028d9309b635726c9c2a30efa351c1688d2d002e00640d380d7176608bc2cf86eb0d521a0472a89d90ec1364600384e309aa357607e8bc51a591c2e14883a7000a0afc15b870a92f30e0c2b4470b854610145378e0b1c3e27845b28591002a1c2c3bf8979181133e60d4857a8e17137468644959a8e1be43548761092a276438e449593b212543854a81802e2a0239fc10f05220e9c39f83fe93b7276c39987810eea1d8c221851b1849276e2bf86d50da6213c4088dfb13b6110c67c4d5196ca38124edcdf313b637ba39fc10f05220e9c00284c30e7e10145378d5c8e7f043c14a8291074e01c4537825b0e7e113c01285dd193e354427482b71c4d354615182bf1b991cfe087829109860a5412d873f054610ec3be8d470efe1dec2bf86d50da6213c41688110b3e17044c089d91be51cfe1d382b90e7e1dfc48a8c088e7f10ec3bf873f112a33f672885bc992715845364c898b6e0aec6494c5f9c5a13ca59ec22f02cd2c865c48224954b350c3bf49df872e22fa261cddb021d096e1d38a6f167a3542087c10f102e042455284c30f9e0ffc3838df11912096a261caa513be130c087881700e228dc5cd84050436317c2d7858d0af62c840044c5f902e2a9408789df146e101410d805d173604246ec8c5f138e0b3a62fcc5f19130c146fa4c5f938e0b2a590c0a903bd2a964ef810f102e01c45528d7b18be06d46444aa5954a06d411280ab1289277e087881713be2c843e783ff080232ec3ef806302c20cb400484891b212c8603888171c0235b403888171c02043c4b28c190af5277e40b8071134a364c0388817134a33f46b644c393be043c40b80710986380470c8b2112ca35b270cc071102e277c2618e011ada277c0388817098633f4700cb8d07f60f1a4b2c57707f625926c2c57703cd26960da89a496432c841a58d5796420fec1e38c19045a04bc00d80811b6535067378cfd87f6089c60cc1b700112c8620287a7843a14521e3c1b5078d130e4ef810f102e01c43e783ff080232ec196812f09861e9c17f82248f4f1f7c0318e3089871e9c26184ea8f4f277c40b810f197604bc03887a70fbe0d924efc817021e01c408484c318322c8467e8d41146e101402e84e919f610ec0da82a30efa277c6aa822f044a04ac00d82c11c31277e37586e50d5220444ef8d43842a16f26a0c3ff0802096c02e84e9060a000c02283cc99fb205c0878d5b00c62c840da8c19098601c42758e2b089e38c264dc7750f0223c43b14c8d85aa1e6262fc3ff08020d2c02e801a90e306d464d88709833205c087849917f22c8640b810f1af62a9651b8d6c93df018c11649a9836e15ea261c10f0986205c47ac4811289234e1bf88a1890a23d2261c10f102e130c674806519de00223b2c37f0706134a261c765021e205c08482a3059e0b3412d8c190032137c5cd8a6f07fe03742618cfb1c31130e22788a10aee130a450c009090a35042608a9a90f3093c2db4871825602b23b2c817021e1c1e24c8944898715ec17fc1b50011043e40b83a107521c1c12d8e71021e15e403887650742043c17f84c30e0e0b3c00c8109059a139c06e80171832096c6a183a90af2205c038800904be089c03188708987043c1d08707059a139c1678019002e0bfc40b810900e2234c06e83a90af215d426180088e0f0e8408783a9102e13846c08e71021e15e403887070ecb317c2d747078aea043c1d084a5152e0d4400c801705fe13841768d81102e04240388d570eca0e542bc85750e0e10ec68148718af215d411389af07f221c46a04765894a15e42ba84c38986163412f89af17e513f6236876a898717442e7844f13de159a17fc4d509b60b32087c81707420bfc12d83a91ce213f467d857907520bfc261881709fa002427585b70742096c2ba80711cee1d94056810f17e51d9607584ea89870bfc27e84c319f513f617f83a104b60ea440b82a31ce238ca261c10907420b3c00c82cd09be037460c825b0752205c0388e390986002217fc10905fe13f443c871e898715e42ba8765098626bc6468d4090f30e843bd857f0daa1df43a68a0b164113f61d48009102e16dc1d084d71b0212940388b8d19f6130e2bc85751cee08b405683f90982175210fc6db0faa087a17fc3a105fe0e541518cfc81d315e42ba80e885ff0ea400482ff094a0e846c08817171a16dc11781090af215d403882a319f639dc11680ad07f2037c2ea85430ef615fc36a86db10361f5438f87731a4221e43a442ff8742205c1618c97094a1264084881700e20bfc18184e5075200242bc82a311422fd426184fd171a1dec383857f0876395a383c40310e2018c73944fd85462fd42bc831307fa) (ReplayFast.packedGroup 6 0x276c59d83f71a6e363a1fbcb3b1cde0cbc1fd83f707da0c9c1e38d571a81276e438847b13b60e9c1d48e71065a0ff46ac8137078e144469b856a940b09845d649db80e221c4502847b13b62b647388aad064e0cb409b80c90a2232ec00d856b1a6e2dc256cc1b700ca1cfc3e784071baa0c9c61d801a955b01c44ed8008940b11ec25749db865e0a8428783811cdd21c63bf88710ef5266e63d83d090e315fc369881119ee350a426c47f102f11f400447d98b7e1be44258d868f630e9c20083ff00ba0c8c00d479188120c4c1ff473f80ca1f3c56a8227080e31ec042834d08711cee1d08c7b16dd0b8e17180088e0b15e41164685984e0352122c245155918e656a8c7a897b0ca400443eb86520092181c01918390b3e6e08bb2822b211411581810275043e0b0825e80e3042408a83eb00e2043c2e885d50b1a2bd2087c115021e01c4382410f82120454087835718520e8426a84db156d04560878409054604542148de0822b01c41f58a470229054e1d3802500c6101a08ac10f022a10a46f1411582120fac087840900e204540a98817074e0b3c3c88543182e0adc279899b0e7d0b3e15189db0fb1054e08783eb00e2054c1d08c7b0606054c1d0810907d6043c08a8c7b0812101c03282cf052a12962428008859f37746d4415382a604561f5810f00e204541d08c7b057e205c167830387ea3642167c115057e205c1d08638822b042426b8499021e0d5c20482a305920e9c6c489151a7904261f58071094a0c0c3d8830300e21c1408a810f06ae042416783a7173a2512252c1150212054e0878357059e0e9c1f58c1682130fac038830302a61ec40878153022a042434283eb074e0c0c2178291080e0d5c271800500ce007c0cc800700421ee4252849900e20a8c737814102ce08bc570871f1bb228140ce81e915b236320a9c1090d0a0a440a94303821e04546f14109894a126408a83eb021e0d5c03883030212138454b85d11b020e9c2eb8de4821301c408781090f721c1c1f58d9107ea12f2383c57907e62b5225ec4bd057218e61f5840700ca0bfc6ec44bd821e126408a83571b120b22181c4a50932045408783570606362454b4303821e3744084c3eb021e0d5c03881090036017404282270af206d40db8d75080d0426087830305720424272811508120a8c60c877b109a10aa181c115021e0d5c00a840905460b2400283030ef6306438f8a230857168411f871e860712940238d688427348439d4153822a043c1ab83eb074e379208ac3eb021e102403883a108560f2463d842910e20c0c2e885d50b1a150c3838bf5097a00141488295056e101c2bd84ed009a019c0ce8021003e159c3d68011023e055c0a9815503b2045406f877d04261dac5e48c830d65084e38c872b1b5618e41094bf590e20fac08783570e0e0c0c03885d10b1a31ec1d08ab7056e2fd403282ff03c12ade5cb894486070fac0878707085210ac1d082a30606205c0028291052a0adc2038067004239bc686430387d6043c1ab8707156e10a463d83a100e20a8c6d285631a1a364418182b700ca0fd40318009070a06d40958025044a03d40ae818a9b4b31ec6d2812f0f59370e2b182ed070a0092590cd69035205545904dad88da12e2438c10f08521024038887109d20adc40b8da91b4b31ec2618577091235ac56a4871821e31ec1d083eb00e2126425282c5057e205c4388d6b1b21130e6ee83f509851cfe39f8e490afe1b54369882d102230fc46487849b23101c12d8ad5036e35d2383c3a10e0d30a626a84db05a12bae0ab85148e171c343be87610e621bb638f80bd03e21ffa1f5c70b021e10ec1ab840900e20a8c61483eb0f7210a42eb87fd0b62173c12781570a8612f43d68dad0dda0b44273876912e71c343a6876112e61c7a376c4e10dd921ee43d89028ddb1dcc3b58d1d14562baa1f5cc2908a2113c038870b021e0fbc1f6835708120a8c6e18439010a0fac5ce82d109b6009471e87610ed2351c24786ad0f9617d437687c51cba36921f5c10f1b860fac15184991bb206bc6c84dc39852113c6af84510e16043c1ab8dcd1b86136c5cb8c930049370e6148dcd021e31ec228844f00e20fbc1f6840905462fd40128e4b1a8e1da472f86eb0d52357624787608e0f0afc38388169853043c1f783eb00e230a43dc8dc3052a2fd44838d2c98531c2c087835700e2376c6a98c29059e2e741688439000e139c26d80151b8e04ec5b88d5c9853043c6ed870b07d60f2463d8dc3185213746ef8e631a5930a60878c7b1bb610ec20489d51bea1df43bf8773042a30a43b04dc3821e0fbc0388dc29beb043c1f687910a2604bc40b4ddb8e16043c1f683eb06ae01c424c84d509c613844ea8d530a1e37341648ddf1ab9373608783ef00e20afc63d8dc38986205a6dbc157031536b62278451193e0092385c10f0e16378a3eec24f0fb91e0e0d38bb28e171e0c385810f08120afc6c9c4291b5135361f78c7b17eb06bc56a47838e160a5408783ed05461e443d68b3b1c7a150c01284510f062fd45b18db697eb114421d8409025e1ee45fa85bd0df21a044258d4c9833370c3c047838e16043c1f682951c7a2cec01284510f22150c3d6843b081231ec214812f13a2069c39fc73f0f021c8c3c281ef12bd1cfe61f86eb0dca212c408857f0b7a1e0a385c10f00e2)) (q (ReplayFast.packedGroup 6 0x33c51d4e7f92ee039273ec5770936074273bc59d0a3212bc0688c3e9ce70e4c17686e69ce30cb43484df5947612bc6fa8166916f22dc3be4e6f8ba2062462a4e6d865a1b3245bc5dd01ca17442e68189116e15fc36a8c57105a146a45bc0e50bba17442e6818918aa0e842ad837d1a8e22dc1ff4de7874e379a732c5670ba9395e00b835b1ca5395613980090e7f0ea439f4e51954622b2724c0d318f611da71cc07904b938d61a684069c6722b458280891a6137d623f81409b4706dc31c4d27865a37d25f5cda31a4d1eae0d187aa8e732fac39c463987de18e2713c00506652fae3ae89df0e8d21fe5da872a8a3721fc71f8d1117d6146c5da4ce7846207bc0cf8ce69c4709c44ce800899f7349c622c3a1080234c41e84c1b8a2215dc116499b802a266a5aac04100611a861d386a096a701743e646078c0e1eba072c0e50efd257e21483a10b6616bc1268ae106b20d3c1fbce0b160903961fb876101ca1dea490c7a1085e17ee3db85b281cb03943b5416d879a05b46e7426994d60f32072c3f709d6039407f846512bd05b65358ce881cb0fdc2758b55188a05b428c87a10e3e119407288990daa1b6c3698897109e1f544088889016e042460d85fb07422c14535808119ee22b457484050d7a32ec22c850715fa1cc41348d3a8bf7146444b87a100da1ea43a640e58f7214cc3b480ff01c90e6e0fa840908521d2401b8921126a0e6c2fd8b5282db2d5467d8c4516aa10a42ed8e1702d938660978aac9c2f10b464a85b081cb08543b5871f0ee607bc0724e05885a16ba1d7c2310e6105b63b5871f0e9a1cc423281ef0afe09940cf86d50da61b7c1d7865d102217dc05b839b02da09f2622ce050ef526f602e89bd188938165aa83f709d603fc2ed8c510ed2257a086c547002e2c2412a81d103ae043401e80770012100c24485070159380618f832305e1257e10a876b0ee607ec072c0e512bd314662888469beb1a445f04cf3891204dc6794b5596aa1dfa6e6cdcd18f532c61d383a9196137b609b80ac96ab0fdc3bd8b550ec12f0e20f859c96ab1dac3be857f17862d526f2c5fd016e237a6f1c1b50455377e0c082269bb7067c3074dd9824e08926eacce916090ebe4278643075e19726e9c003008d26a648d89a884fb08c40f7827c9ba327dc3894dcf87420f2a3cac5650f2a2b2251eca3d0dd5373612480cd035207426e3c0cd17cd2f962ce8be51c7d2f760578bdc9993001c2438cc89b870e8423b4da5890e0cbc3484d91836e00c2622c1a9188a006a679c1b519e5116e51188b886c3116c2ff83610f2d33ae0318cbd95aa2e724cec489036a267239fc1b70e7d0f563758cb904ce0f5265dc54d05be12d25f0cc7b19792d562bf81fb121e1b544af8421083e20b42a6854f16aa182a5e1c6d50db61b4c41689270faa20445aa8bd108891fe660d87a90ff116fe2df89b519d52c2657085b68b7f089c112805d161105c652285bf02d605c408046a1890e1a82222c4450f2e17fc21082430b412c26097801a924f20b442785251612306a433c7b91975203e193835c82130a8c4938108884705545f043d58846182a1b5c2b10a4a123a072c5450b02203c36a86db0da61f544088867168e0dac133801d0c5a03941ea809b0cb91e4645e85790f2122f6427882d17851e4635d882d117a1e443f54d8f8ed6238c3b94d8781962cd2661c01919851f5e44c87d71195355e0208b0487ef0fdc3bf4ba79aae363a3ecc5810daa190c465873087ef2a943ec8ba70a5611ec25783f71b0d363e06987b914cd361e6e78c091aaf0584295847b01962b841938c5a974f2e9c3bd4d0d8f7216da5d3c8951a1a069c10a83f70fb233f45fa843b1c9e37b42368d570a3220cc29a84a3085e095457881d703d201dc201858906262e9c36a4d579a1a1f646e78ae1085a33ea6a7c6d509fb1aec3b984fd09f1350642588990e3d34f64aa87129a1b0fdc6044aa387422a8a1fbc7d907ee20cc1288dce9a0b110c67e47d98fb21dfa641c40700f62b9a3ecc77b0fb2320c2bf4c87834e12bc23f8b3499071b4c4088c8713ee16ec69d47d98fb21cc260cc4a30a5a2bc258fcb1f183203d46e94c29833e1c7a613cb9d18f62a8a4cdc3a10086266a60cc0a5163d2a962508108924b1acc44247d987ee128c3ec852d15ce06bc60c8519124a1dec3be805d0a322a9411788b5916a167a492c1af00ba021411382610ef624946a78e36983301740d48b891b822a961158507173610142bc83a7045604dc00449258812160449286d48fb30fdc25184970a321f6460c8017069e0d6c3bd8b9b0352309c1d083ff0afe10ec36988111549309e5d9822f0efe15fc36a86d3105a20442cf8c1d9a0a350a60cc53f171235a400a8159155a011c1d0890697eb08542df4ba78d7613e23ecc3f70a322e9c272877f17ea14fc00b834f06b60d5412f87d9183210ec6a186f7105a1df43ce871e983306bc20183ff00c60e9c1118cd11b852fd60ac81650fb306bc112877f04c208543ec4ba78efe08543bd89f919ee257a5cecc7b11592dc61998b9a86f70dec3e744bd897a358a5b7c2db0e8108861108329080d2cee1938b9b1ce1130e23d81611baa130c53343f787ee374467d4af58432079a56cc1b5045a062c0318024955b06dc5d349db97be034c3dc4871835e08aa1fbc87108f6) (ReplayFast.packedGroup 6 0x2b12184c3a10852265213ec5351c0906360d381e6821b151c720840081571dec184810d01562a940c68575094639dc6ac871b0f7209f444180cb1b72159a38dc537019212ba251c18d074215e42ba830901ca04340558aa50b9a09f438d88b709e2295429a85ab0946100c4be834906f2320a52ac5790aea16dc25780cb03922cd245bc3a9074e30f238dc7b90b52034c257427d831a0e8408688b70afd063618480e5021a02ac0c68e770e36265420083ff0b8e0df44ee827d14aa069c2514a559bd2079a13ec10d031a39dc18480ab04fa2a9454f8ab5116f1b4c39887ab8ed634743b988b70e3d1c6e184842d0f7204340c68e7701561c6c48381a701a6094c23e81d7140a34c4203471b861204340558aa5031a39dc54f827d0f7214dc4fc8ab50daa190c52a857b095e067405787310e36232c38e471b91961c6c23687aa94ab09f4184810d01562a940c68e77153e295455a427d81ca0c24086818d1cee150c13e899508020ffc2e3831306fa38c42bf8de90b6e14646a7427d861204340558aa5031a39dc3dc842d0a6e033c257857708fa28142038d311b7a09f2502c37d066509f60268a0504f9128e2db883309462ca241dc83b0b6d256641985b7095e058412b418d92b20c240c680e501560ffc552828107362a7c1f58a490fb615ec24b85b7004a2cd418f81e915c2162452ac6d308c629524acc0e5031a10044ac80aa965301dc0eb4959809a0a042ea8d3104c209f4327c0d11b7909f66a087310c9e084438f418d861203940558aa5031a1ee429b842f05020e6c2e68025033216b40998df5149225620c6c7b90a6e2a9406784af0b9a17542d6826102f637d40c681131cfa3504398865704fa1c7a54fc429188902ae275810d0612039405583a9074215e42ba8b29176639dc54f8d5901863a0a5d9c39507520e9c5d98c3d873600240ff85790aea030c0758cac97671cc438f857f0da61da46ed4b298f7210bc54f80cd04a62eca055c10d015639dc2758309165210041ff837d181a159c6688de90f5a258a594c4eb021a0c2421487b912062a7e2bf86d30ed229563988d1d1bb61c7a481c2531b8d02ae086830901ca02ac2008281125a2d9403387ad933216da055c30901ca02ac2d485cc815703941cd80aa8f57320438a439b84ea1752055c0e501560ca6012828184ee1752055c309085e02ac099c021000a0ca403384068157043418480e50b9a16b43dc8a490af6122c05580a302ce06342bf86df0bee07ec2ea826105010436184810d09d614ac23d80e5154a12bc5d386610a2a1eb44e084f1069204cc1d08ca4841f299c200814582c201e400d413386120434275847b0a562a942578ba70cc21eb46ce410d86120434552852b08f63a0425787b9199203440628a6704ae01e4629410d81ca0c240868133028a15e42ad820f0f4213fc201805700f238c42e385b2841f16bc2e38bac828b0ea41d381398f720fc42998e11001104ce08681330a8e0ffc2848d9c82670c240998e8918a104ce072810d0ab604cc62085d08267043418480e50b8e1ee429984291c9a15ec0ce81390266345c2bf86d50c9a06741188a49065e1eb454f840682731c4c0f787aa82670c242bf86dd0c361b6c3ea86d50c8603942e387b90a6601c42a184e901fe39342bd81b1036604cc3dc853300e20bcc52486a105a612d41cd875c82671c6c00484b505a61a82086c0e5061233ec10785750af20e9c1d485d5120604cc09c87a10012030c086413996120c9c2874133920615fc36a884f04c215d413a8277026614643d0806d187a2ca4036857f0dbe17dc36a881b109e0e5409c856f0346067c38c87150922123c4ff814514a904e61ca865d0272345e38c84650e3530f6395872d0e521fe43894b2983d232c209cc23104fd04ce2db8511138204cc0ab8138920715d43dc83f10d21083e0728309041e314474485d50f3e09dc42c88248f571cac396872908ca3202107c0e5061215fc36f85f70daa33ec2e685d5041e1e7c620420f84c21934321881b08121ee42d485ad02862ca40fd8143041e1c6438d871508ca0e5c4818b01190227fc15487aa841f067c465823104fa02bc107818d18792ca640d872b0e521c4c6da8d1713fe2b1c0f78b2914a93a263dc85ad1b8d381e118871e99f70e84214840119f6151c1ff8057064e1e847034883875215e41be8d590806032c6a84197833e20b43268c3f032e220a741cd511b72100c1be85669cff0e041be82a1001139de010801f0acd39be6a086eb17692ea62038e111c8127062ad89c0916f11b46ed43099cfe039418485dd1cdd0c2618484f11cfe22dc552802106ee0e046418aa5188a2cf62bf86d5105a1df42048e5c86133a0c73f83091752159c0be8183003e22dc5528c45081231ec3be80cf0afe1b544168e770b42125c59e4ba997523a0e2bf86d5105a221c3be4ba99cfe0df401088b709ca2a941d084071a622ea2652c2f119070f7465243099d1222dc74184e51cfe03942ae855b154a009423d8277190615e41d383a905e200241ee800f06120e3c29684af013e079a641c47b0af629242a3830319053a2645b8aa514753a1e2048e50947728ec1d0847b1b3928ee1d08c830a5e28ec742c1550f593a0e07288b7154a13c473f855d0ab60bbc350802504ee29245d64c83865e151c6418cc89d03))) (q (q (ReplayFast.packedGroup 6 0x100249fc80f015608040d3870f08020ffc2bd8077053e122c05181d4901f0dac69642c982de16dc03c825682df0d3c29e40ab815605bc0a285a90b5a1ee4216806d101e034c25584b10aea15dc23e8d0903a2075c164800f0b1e01dc20383490bbe0de4187480f815605bc0a285ad085e08040d3870f0af6074c48d8046815710241b5877f042a203c55580aa901f34f4221885a8e5b099468f416f86d605140368bd902de16bc4ca85b30af205944c4825700f235e44be8021004609e40f38aab01be1cb44ae872e82df10240b7436b828a01b42eb8595040205142eb81c3028a175c2e8897104ee1fcc0368595196a080c2c98c0d07b60ddc185836b127e292a1b5c97106fa0dac217880e96eb19043de4b158ea61c943c28a570e6d2c3e1a784a8958b03445f34a9581962e1a53dc3570951298e6c08a7a828b05143be4a3d8bb22f62456cd81110f38f45b18514847317645c94145847201b40a2874d110e1bac3408ca111861c7a0a2c201034e2fec0a2870f115a11ec48348ad8802101c181834d087231ac29f808303a615dc0d68d750951207e23e84a880ff01fc04741f183e2207a11cc77d0472080411c81a70e1e22b40a2840706060d346358c4d087125be3408b4084731d3411c856f162a345a11cc74d047230a43984239883608e20a2c07703a6075469c8144915b069c200857b00ee338c0e98e63019a38e2387c1a707520e9c5ba8a55130901de0138077008d08e651e8c3e82df2aac6bc816f01571ca4221890a80db02ac0368239074225ec214858b079a22b41e5807700e21e84730423980da02ac11c870f12de292e2eb827d14a617444b889950b5e0e9c2958833140a303403c8d0e92df02ac387823900da175c2f284e3127f102443649258bee2862436c70d0e621c7c70381eb033e2c3a387c23900da02ac2eb85d10e1e098468f48658ab63102407c89f074e04ca3ffc3db0b2d1d1e00283a9140a101a387c23900da02ac2eb85d112e23144606837d06d610b43768ae117ce01b405582390bae31444b885d1181a0df41b586ed0e1d0dae2eb85d10b5e26641b546ed885a1ee457081630b6108e60558239163e34b22f2ca5304fa2b8211cc23901561794273874d0ec21c7c3b584650e62067c67b8a2b197d17962f2876a8c6f18dc1d945e584721bb22b9c4650ae508e611c876a8b4b1be435a8853096d11be4078b08847308e4055820509ce1d8423280ab00da1d3439e81a71a3a21b441b8ae104aa10b41b5832715890dae6948e528167058c63480b303a108e6055823905571cc43bf821512aa1be435a88531b1d08e6055806d18a21634084c1a7110615d41d483a70b4a00242988b9f15e101b6036876a816700a4023406d8efa02ac0848aa501661d1c27084e300da28ec39880ab0e3e08e40cf83a10e1a1cf43b981eb0556162c1e583cf081200cc54a8c3e855717442e682610a86065c49240b38efa02ac036810909c2138c059871e838717442e68c0f18ad02ce398874d1a3a1c3439e8ca11c0e30fc0cf81eb0dd6189452586810c8a11bc01c82ab016505be555871282131df43b080ab00da0dac08483d909ce1cc4386871f017a0e840f5881502de1ffa084c1090ef905be204851900e20f2a084c7470ec21194036871f14561cf439880ab06d613b407f816f10ca1acc427882d02123a1c61f416f8472067c23283a10a8617342ea858b04c209dc5f583cb079e10240198c3f127e1bac0b786450d6a18940e184b9073e02dc2f247478efa1cc4036871f0efe099469d86ff0bee07b4531436b815601b41b546ed8ec211943988d1d0e1a1c7c2b9c19f0ae50dae1b5877d0ec2139c398870d19421bb21b5c77d06d61d1c39587191a2225ba458c74d0ec222c439e4c838042391242ac7350ea21e143918def10a9314e1ad8540961f2c3c3a6445788fe115a251c6a102660bba036c06d015608040d384a3154a138c4cd8497198609746c381d08ca7069c24dc2011669125e24d8497190d128e0d380ab00da0e84251857b0ca614e4038899b186a122c61ec0a9100130d60998c41106d194e0d383a113a6220c4e884e71be2194c2c583cf17bb010400446538ca61742251cbdd0efa128c3b04bdd834e08041d089d3110627442738df100122cfe6ab804118f6033446a406d815601b458fc4e3034e08045fd8b34958b347467b8d028947128c3bf46538b9a156c13b89dd1001169658f880080db1df43b080ab00da351c3b4851b0dd61aa424880af0402069c46a81d1006608bc2d2874c80db02ac03684e70ec20dae3a6873d19420abc61a8e5c80db2f74055806d0ece1d1c6888201034e220c2ba83a9074e36ac00486eb0d0223ac01988d503a6027c0638d39158a15044e08c4080db02ac10088830e9a0e9c1d481a708ca1c3465080091cba025437586a90d02194c1b58b3f11d60aa401987af11aa074c2fe80c71a7201b400d48db815e236a5eec0ab187a139c5d98bdc987b1d842dc874d14161cf467b87c097bb1d84251c20109461dca5d9c88304020ea41d3800917de2e7e04f8b7496530e84441492383d6067c491467d855e21b40ce860f0d4a19f43fd8bdd076d21b615781d303a200cc057886c94ab027c00448b787b6215a441c20113a61e460d38b348c232e7c30844a38a8a069c3c886b30dee238c5a380df04c2) (ReplayFast.packedGroup 6 0x351c10a84430b7a1bdc41689050ef9106620c800d0afa02ac12682010e1e264220cc00d0afa02ac20c88b10bb21aba20cc57d0156003435284191161170e10a85c2916306a424d44198afa02ac12681a9040a34240e980cd08311ef613688368d4b0ad42be80ab001a1a943de8ccd0f7d20fe60d80248f7f2c745f580248f7b175c62846a58afa02ac00686a50aea121c24486ad0bb21abc5d946b18846035c0b08aac8d5f081450087fe8d5b09343568e1900111ab63dc8bdf0a6226f2352c00d0d4a000c3568bb30afa02ac0d4820513091ab600686a501862eca352c57d015600340d48a7913060022325c4511ca9169e00b80150a7d0ad62be80ab001a2eec15a44c388f606a40658dec883301dc08a42b58afa02ac00682b50bb2215c48e8bd8856b09f412681a904022c7c54a81d113b620cc02e8ad284fb11ec29589db095e01c425540e787ea08a2006c76b0e9a00344b6871e801b15f4055800d01ce1df42a1827d0efe085423d852b056a143c2888d81025e04dc3df42b58a5611ec13e84e1101e12a415c82c30986325468641eb95aa04ea073c71f001a07ac07386eb0e9a15f40558b2704fa1df20f5c0e70df207ac464872483d71d3407381eb0df21bac4648b270f0907ae07386f90afa02ac3bf8cf7185e170c0f5877281cf1c7c3a683970d161a042d380e70d6a00342468d1919ee1c3446188bf0d7a038420c82b48b4f1c7c2be80ab001a1d3413e896f0ef9039e2be80ab0d6a039c23185a68c17114413985d08b4f233c30c427d8bae294c13e8c94828b0ea44a240e7840632c44a2400d8e3e1d843a680e70b4e15f4055800d0e1a1dfc3b581450df230bc3b981eb10c117d619f860a83d709840d789b50b7e260c3dc8531167505160f583970d521a0432289ff006e2bfa006c0e70e9a33dc5bd876b001a195c34e86f901ce33dc3b5877f028a15f405585f50b8615344e5833f0476182a006c0ff072e1a2c45f800c8c3306bc47d45f584c220fa073c7610e3e169c2be80ab0bae261c490851901cd0ac648d8a78801b1a0430c86450019039e3a687690bae1dac3b980e7081216cc11782b117261c340f580bd12561abc32588c68563175c3de873d08762e642a1897081cf0e5c458870d12561a9435686af0d6222242fa864b083a1c341cb897305620aa440380e301cd22c65c988b0930f385c2d745a78e3e169c4c3877c8b4f169c3be4beb84e6335a2d3c5a70ec12c765f581b700ca2c722d3c74d0afa169c0554c1b803e11440a98e548b4f282c11f896f0dd6319c2d387730a32333469f8cd7004a157409a8beb00ca306a66bc01f08a2018c39f83c70012054e197815297d7157409a8beb090e0cbc28b4ccd889e2ce4196855b0fde35646b184070606314c1118512930f1dfc4c3874c98230c0c6294c0b840607825d3c1af03c230440f34a5183c2079c10180fc93bf17042de82610a8626724c3c443083624c24c1c48714a1242e2958ba713722a9425740ab81561dea376c3ed0f7216a47254607890e2ebc60540ab8156181c37687130f8202ac227845113bd1bb6303874d01561bb46a98987106e1c7a376c90b0bae1c7c66685e518a2069c1008bef0e1e1bb42bd8e630b66246c4c14ccd8bae3382500c20509ce1652485c0ab08a2113c485872313bf277c012490b815610ec48549df84ea20da485c41b0bdd20565c982030c67172466680248bdf17bc31947c19aa6261c41b472f81be2f12396ca790011181e303877a8c8311943b0460f80b6021a303c6070c1e1dac32081b90e5a1dfa320c451089e11b423284630e9a1f042eb86410e561cbc40a80248c83175c32048158a56157469b85ce8f831d344858a570ef9183e30787308c8306e47038ce10c8220523dec7610e7a0abc4ef87c119ae1a22307c60f0e9919060cf81b910da1ef420486410b5e14ac3d5481583721d84386886d14022052670c2030ffe2e4e2738b9299af213c500848e99870d541c74cbf804a06c46208deb0af5242e3948e3f0876242a307c231033e183a5bac55d0049183e1cb860f16e9107601c841d076912661d08cbe80d7000c03544978932125a63fc42918fd31e65248c7898af023462b4c0d890e3032451cce5114500360f6800c997f387c1e54cad802a396a4dec9bd003532961d08e48991701946c8406b991601aa643c48d19fd2a8e2148aa2892f11e424b41158352045263fcdf9170131e60448e0c98d312146894c57803e335a626c01918f12dee20e8b7a95a706a456942e39ab20b8a590c0191641311e1e48e60985302346b34c0d8aea375a5fdc00719c1038e23680e29203102c4804be9833e2fa2517c8a3145d2fae2ae8e228fd31fa42a34b9f811a36ba5c3c1ab1a152e1623c8c468e3711fc38d4b818852373a5b4c5751b71293e1bf82ea8657008c195431986720c6210dc21b1bd1292e1488b68915b05945c0480f8a56293a303c0ab0ef502de1cb89ff18fe02dc3d480130bfa19dc303436b83422b8a0a2c2670a9e170a084c47b0a5612a445684aa8157203c0a280ab18a20dac10081a70e1e0424744840107fe01dc1938ae103a51cb63968730937311ec2958ba7095524fe2ba83a70fe902ae49f80ab028a01b44078201034e1c3c2cc840107fe241c03b834911aa074c068849f15c238045c249958b5626e4570495d80ee)) (q (ReplayFast.packedGroup 6 0x189c23c8481090a120c2bb857508c6039c343802306ea0e0c00484d100ca0dec0f58409113e03cc0ee86b10b2a17642d683f28d0f1fcc42c868709a11fce3f9802509a200240bf88728fe725e40c1887300111f7e00f8009036e07aa3d3c9390b791e6e1bf838309951d9668e83d68c4f1d94073800d128a15e41d383f90c4e1e6c00f808d045a0f1c052856915e51e6e0128131045a1abc0c484db1a9107ae0f5822c82f305f40bc84cc8ecb039c0068765128a03e46ac47118d720022383c71f0e9a34740f8c7610e1a07c439e470580120cbc36646b980ca1ae43e746a7939225f40a2c017138d039e00686a7004605142ba8483090a120400480650f9e101c1a680e70d070c0c21c813b010a2ab2073c6a7028a15d4006848509060024032840706f20df41a484790f9e227c1a68409090215dc231802301ce1ee464a8aad136605544c383f3097e341a1f9c4d103ba03cc01881d118ca00cc3a683970e9a0ed434187cb0e7a1c7c3b087fb076702f438642239a8e1dfc3be8a590b3905161f981450d4e039c00680f9021e09f426e84d509b6088c1ca87051a8e1d343be876114161674375868107660abc39e47058aae1fba111c1b519f20ffc203830304462f1a1f9c0e7028a00340da857b0d4e03e413e810f0e0a08641f98d070b651c1620181b5085a1ee464a8221825608aa0a2c0e70d4e35640a2857b0442002235cce3511dd1abe45888590fe61332353cd3301cd1a1e0c485688c4f05146c540938126023a1fec2e718c90b46174879a821f0df41bc88a081cf003407385770906121400480650e7e1f3c56a87b881cf043c011802101ce003416884db05ce226c1bb83fd0d0e1cfc35380070c4e227c63246a79ab2305c171468797f60ff2168c10f01ce00341fe82d10e7e1d8434382e900121c4467683f3044e08b44e480a517891a1e07382d1001a1a1c3be873f0046008435383a707d6305c15046a78e2200242bd83f3044e08b4117811f014a134c2a186b90ee50b460068023004210b43dc82d10e0e15ec0da81b70e2239fc17483eb12dd1a1e4df86af18210ff608783fd004600841d383eb07fd156607c827c87fb1f3c61b800c821f00343d3873f14c61e9c39f80e7001a043c608855909b60ff40c382e50e2200242bd80f707e62c442b4455981ce1e9c0878c110e7e15643438d8905d51a1e0068d890e2200242bd891d07e61f8c2b44559801a0ff65fc83918d4e0092087c7a70e7e176400685590722136c2ca818705ca1c44004857b01ee15a45b48705024e017411281c9021d061e26784cb030e15a21c8c39105d60a5c1d383fe87230e443d380e70ab214e439f8d89001a1c4400482cd0af624742b48705024e2da402e83fd044a0d7434345598e7e00345fc8547001226742ac80248f4f00343d384810fbe10b44778a628fbf00343e78a628f4f2fec43380e7001a1f3c3d388cf09b61f7c2bc83a7001203dc2b4812716d208941278b9101b903de26680f7014a27bc01248cf801a1e9c3e7886701ce0e444a28579074e0bac1668009123a15a4382812716d20ff44908b91119d24762698a9b014a27ba357c42d192a1ee421787a1025e1aba433c9cd00191f7e2bd83ff0802247438847a78fbe15e42df8531064e16dc3d384028fbf15ec43387df0a6616da4e6c2031399298e242893f8906002248ec29700c622c626789dd0995039e00684d508f2039c2ec873f123a09f445880f918a1247600680e70bb222c439f84d508f230845bf801f17f215a2458c00d07b6202a15ec47905d62c3c3fa40e7801a135423c80e70042008c13e87b1057a0b9c64c837711622fec63287cf0586314464a89ae916311e448e80ed1ac10af623c8bfb05791ec61be837909950af63e783ff074e295449f427d899a0e0426740e7801a135423c82bd19621ec413e80e68f63135423c87b10f72305438382b90e2215ea3d8c34b00ba20cc25487b10b6d039e458852b101e298c2d6866101ce1452658c479123a298c1a5806300ba009441980e909522cec6bd4a638a56299c25487b18586325215ec00d09aa11e43d88cb1057a09f45314cb1801a11e45fdc7b90e0e251215ec4790f9e0d2c02e8833095612a415e8d35161f2954267434b880625f41a58b0e94c714ac4078a6309511ec600684d508f22fec48e87cf00121ec429b82bc9257080c49546a58d4a074a633c32306b903a600f80231ab203140744c519b3e0b8a439c1b710e526ae4d585c08e0b049c3828400824f1f3c09881270f6200225d9c1af128a205c23e806517662e6a610c73f1bce205a60dc47b025e2b9c28a4619835e080c30c885903c12ece1998ad517651ece60a87b30951205e59d881712893056256816309512fe65f580630e7e0f1c0044beb803e00840a94bb3802e097a5ccc017002a15025bdc35b0a7d2cee23f8bf8963f377c1154a73836a29ca1a8c30f061a0d441c749db9002216441b46498d3e19224dec13b0451261610189a292e7101c610840092df0ffc1c2842d072524ae0d7826b182924862db835d19290af625485b7057a325248ec42f0f7220cc06784aa920b058406e48cf82c60372461c16504bd22c649089868d5f039c6ee46a5884601dc115457d865a3564202441981a2342215ac87d10c1003600682b50afa2eec05542b58d4a0ad420c874d0efe) (ReplayFast.packedGroup 6 0xe8401a869301b22e041e583cf199e109c53581b30282113c2288025032f09d45984141800a0e844b980230282066429c8d7e82fb080401a826f035e05f42c788590c161b3a0bec3a117020f2c66786390e7d057e1d080350d2600440be847909aa245453c80090b2a0afc083863302bd05f61d08035107a1a4c0be8aa7188e065c1e183ff14de358c3738d350b2a22c42e48232832f166454c87fa82fb00d441e801102fa065c22784510dce16542e485c5004a03ec52e8dc88dcf1144227858b0d9f0094251c275193d065e1d080350d2632ac25185950bae14e408c8199032e266c3648c350011065e12c850d127105f601a83a10b32065c0be844f08a2276c6674693836233b2286c1411ae104660798118894700d42c5835190b209a662a85d0832f00d41d085990dd205f466781a7186a33b4004417d836629e425f81e2806b05f42eb83a1006a0f6465986930d9e065c441850d0b1a32d4134835109461e7a1a8cad706a109a62868cb502fa163401a869319660e84367888314ea03641ec8ccf04d20c3400289e28a1b05f42eb80350d260e8465986cf110629d40cb83d90b3214342e48795056e01c40048a790a061b9a3caca8b199d1a4e1ec869309c20b1465a8c0710311b3e01a8cb307b205f42eb83a10f2a080436782b711de311c25183cc91df09bc4a281af1cf51e560be85d70a7200d41ec859900e21b3e158803507b20e843678cce8a1b01b43e3894517e602a4599403582fa175c01a877c893f24740044035893e00d423d8a79074229d40be850d0b8a25a4004450d82fa0e8423d8a7914ea175c0cb891b1475127e1d0803502fa175c0cb849f0406163c100850d0d8a1b9e2518e668a1b05f42eb8201074229d410180d90b1e065c1348df10a8e128e204870a84d309a41d0817d0bae065c12c83cf199e29ac53c84070a12140c28685d502ce09d40cc449f806a0e8453a817d0bae127c22785c50c660bbc25186d91cd5128e3508e6a893f05f41d085d7006a065c24f859914ea1e543738883127200542518e6a8dcf05f41d085d7032e127c2cc879514ea1b9c0d38b3f107f27440044795874237c41e185468dcf05f41d085d7032e24e400c80150726128c17686e7188229240f0449f89da18cc036419784de2c745398b39107d00d60be85d7074200d43ca8d2f032e069c100890708fa002402088d503a6034c24f899b04b9065e1d080351a5e05f43ca819711de162c2c7863311e229e4083891b857e0022478c17d006a065c3ca88ef0b1e18cc1d08d2f1b7523be38f823f074223c411f83a10b322a940f688ee832f05f41d080351a5e1e54008806d1236163c0cb893902be36ec60a4197806a1e5448d871f07420f0c71582610e62065c32a8a1882bf24e4067811d02be12c249cc3a1184d246e036871f047e0e842cc88f183d2080c47782a3188e0f342048c3f0dd619bc39e8a2b14e21c32477c3cb079e10240198b1310cf067c398479582fa175c1d0826f035e205c032873f0f9a113c31c8bb319d2355a01ac17d0bae1b3c38f8795040600d441ec26f107900d60be85d70d9e1c7c6a3823f0e62067c0f680348c67113c22886328f2b351c3b0879d0dd62b3c38646cf8742069c100857b123620040548009053e2cd40778295133631d461a8dcd07fd18961478df0855b0e84227855b065a349c20384871ad500d63b4873d0ec21dcc3ca88f111b21b3c15686eb006a2b346f2862484d30e845ce8c7b04d120661d083d914fe0b140828427175e0e3c183456787b22062184c93b08bd05f60be8c0f0612174459c8c728613303c13b8d7d1b6217320bec17d089e1744137817d089e0c241d085cd06fa0ffc203804d08121744130806d17b21cc43be871f157a34920bec17d0ace31cc2e64189893a01c20becaef074223bc2bd801f031227740be818310ce233c0d78cbf106e0794004825903d2080c398891d1a8e14e43be80d9176a1c7c0b386eb17d21d8463d86a90066321c1518b04923b0afc0838591199d08a65b9822891df007c0c489dd1b09233e1d0842912be16cc56d8b7307a1219e4338a78913f0e846ad8b0490cf15dc6384859889e217a3fdc53900e11a9e2ab8e6c8d070bac458464b81e623ea1bac7b1052e22c2174c5190952351a125c40707fe01ec0994093801a039c174802108a209cc031860b134e175c1ba81b5044e1a9c125809286eb018c1398451003e008432581eb074e06a420086a7060626f2174c0e7001a06bc137868705d20014032868310e6089c2278c85004a175c6628b1d04020dd2343c26f10810ba6073826f035e00341748687089e0094662858d193d0ba6073800d05d2113c0128561001203ec24184cc8fe7001c01282eb0ac227b207bc485036a009469f856101ed1ac62b0800905ca273a343c00d09aa1a0c49f8683001a039c313802501ce00342af8d5900120b444b88c168d070034073862700060ea403287cf004a101c2af832d063e25c4341462784e23122174c0e7001a24fc00482230d5e312401242238abe0ba426540e7801a039c3138483090a12041118063011a1f7a1bdc0fb09a10dd60a289c916e1088e006862706ea298c0738d5306f6189c2bb800d090211e45318065090a039c6a981eb04c2102425f82230f72093c55689b31a0e261a1f9c7e117350dd60738c2d001a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c0af806d0f921b1410780250932050401a83a112ee069c53a89d11b8a00242848061080d1f9623d8c148f930e8421489b90a8e37c423b42ad8ab60cb43f782ac841f12640a0815f07421e7c196824b084e39ca0e1c4990d96083c01a85dd03860502107c15f093201b40a083a1085210041ff820f064e015c086806100361e840648aa70f67011458246cb828212645f086cb0f66156c3df47b3806a050424c8be10d9617743e446cb885214cc43c46c5806a057c24c8141163a01b42ae801f12ee083e1d08429153e151c6f882c7041e203a319c5dd181d126601a84990282189e22784510bba303c012449982820bbc214803509320c9c1ef8b8115321b1423d8a670942020417f449988520f7c73342ef963a31d20a0c141006a1dea0a9c3a108520ffc200805d05de1f1c1378b911c3a2a8a0a0c14102a610a459e43ed925e002212dc0d31805050601a81530852177413781410ba108461088a431131032623f80c90955054e1d0814107fe00d412d81531c3a25da12dc03504b6370c62383df15310bfe419801b0b6e0584255425b828200d412d83a108020ffc3e7805d00c60fac17f82ef07da08642bd85b7093a11da1f6c225192a0c7c01242ef843a1f942db425b806a0e840a083ff0046177c23b4131836a00940988d3f0449050601a8499081210a40a0877b0afe1b544168e5e828312641f78c7b089e050469f825a8283057c22782ef028212641f68a2108a2189c0124499806a0e8424c8141006a0e8459d8dc3146e0afc6b64141806a18cc0a0845102be00d40a982a319d21b3c365470593322ae2365c7690d951b3e4968b650f5a27820a0c0350c6600d40af8b9f028215dc63a815305460a542458131044a08bc367877d193615fc374c6d5105a3552367c15f173e05042bb8c7502a60a542458131044a02a45cb801908a2113c56e85c515b238c40cd4141806a057c5cf8769028217140a982a30d961afe56e85b2828300d40af87690b9e050415186bf0d97351c312877a8d7f173c0a08ce900ba28dc5cd82a3006a057c1d0857b05fe322428c877b0ed218962bf86d50313213c6ae4141806a177401a814082bf062435f86250d0606240af8625134e1fa42aa848107421e7c71982eb0942132a312c18907421f0c2aa8481089e1144365862512d20bac54d84a100522c1235fc18902be0e8435f89a70fd237c44d38e330d0715542e680350d051afe22784510fe6062424085550d9631d40af803507421b3c17586bf000a0cbc54087048d9f317c45841898fd61b3c23c83a10af61ba40c485a707fe31ec60a82bf1491169e23c87b10bbe12a42d387b28fd71b3c23c86e9031200d41d0842907fe370c3d885de8f2b175413a80f3004a0de426846e982be00d41d086cf08f215ec37484090852069c6df46e98d9e12841d084790af606240af8401005a31145828057122a0112250c4a100e11b3e01a86ce8dcf15844bb46d99a8e20b435d877d1aaa26043f5887e831300d40c486250d9f1b3c319c4091b25076e2b080f1099a076c2684625889e11443f984790c660afc31246cf806a057c1d0849982a6311c6b74189889e1144012803503121024214815f1b5211e4227856109320bac53644999b520afc3bd8da90efa15fc36a882d0b3a30fc28c8ca5095d06262278451004a057c01a818908f20f7c24c41898ac2113c228803507421b642bd818905d61b3c54d41898742062236cc15f0db200d422783a109e614e4716807105d60a5c1fb421184221cd236cc44f08a21fcc0af8035074215ec35f8e2d09e6062400486cf805200b444f46bf8742293c14782971c162c1a35cc041093d0b4624182d10049189e1388da30011057e31383a102be1a4623c894483130afc23b415f889e057c01a84f30d22357c0c48e2d18e91a46228844f004a00d41d08271193e11dc341c4290bb9057e0af86268447120c11146278c4e1f1c13781af0abe33ac012463388a2113c01a8479182a12b44588ca501aa31d43f880f119b9057e228844f004a158407d815f0999054e01a8dc282830f7c5c04035828200d426d83a10d7e054c240855515f21f0a0a9c03502821afc26d81530c66157c63e81dd0ba918ce0a98141006a0e8426d86bf0c660adc4b9868300c232ac012468387b20e8426d86930d05054e0a0803507b2136c2c985d702a6113c1ec83a109b61afc66c8633188e0f342048cb310ea1c2a319c3d907420f2c213838f196a0c420a9c14107b200d426d83a119de054c31986910abe1f1a348c3a10d721a0e6ca83a10796109c004838f05ca0c1a319c153074200d4677814107b2136c2c9844f08a2172401286b1036e019431c8ce90795054e01a83a10f8629cc58e81b7055a002463a81528c4b113c22886828c1703c4268449f835235a4124815504550d4614b89ce83b7120c175417d890615ea0afc4d10906293a0a0c03507421a4c0a084810aaa1f0c53c894500120cbc4f48691181e31ec2eb86d907ed05061d080350d26057c1018201028211e453c849e8283057c01a83a102822a9c0be81db089e114469a8351084e399c012858f09450d465cb8c9318e9076e55386251be2120c1258c410af617440ed858d099d05f655383a1006a1a4c4a28483172e109c6b641418402080c01a817d0282163c42c84a318e600d425183508283) (q (ReplayFast.packedGroup 6 0x10a420482e30a860bbc16986a1060329d400442ef85de15fc3b187810eda372c2328ba085df1b6c3ea876b0c8212d2171c035026210a401489768593019c0988429055b0ab43df424b80420cb460f421180ce10a4107c03502a715744bb41318052019c1d085470262355c4e9800882633944014c0350052189c0334129802e00543668541065e384a088c4e5195100a6228844f00ce050401a83a108522e0458382ef1c160cbc19381110052266c3d08b08805300a423d89590102299a014c7ef06921b1453a80290af6142428185b70b5e020412b85c902520092014c029001104463e18555005200240128a9b06021b2a033c0350ef605040a982c50262044403382110582083c15187691a8e1892108c141058a0b0410783a1034e0b242bd420f988e0e84214840107fe3014107415380ce044409880350742054c1258977034e15ec1648211056239dc2138c1f053e2812164c03512ee0e84373855f090613144b981e701120092125c1410742092c03683a108ae0b2463d80d3182a12c423e88ad07d90b261d0840102563112125c4f908f2115c39d8e3a842300d40a98111026231147198e770bba174a0a9c067022204c41d0842908022a7c09583a10852355c531890680cf00d43bd814102a60b140888131006a0e84033821112ee0ac473b8e1d183d0846033814102a60adc098803507421b9c4bb855f004a25cc6d08c3880cf05040a982c5022204c41d0842908020ffc2ef82c900420054033892d02a60e84098842907fe38740a08111188e2a6418282fd08020134162803509a238ac13080f313f2161439886d50c9a07cc28c871f0b6e067c5444153806a1dec098814102a639442138c7b0222060c0368c1508fe11f40048035085210244bb8747009a291c1308d2304221c8a0c1c4d708f230520a9c03502a61dea0afc379052e25ca0a9c15308520d9a0a9c1311ca104ae73b815e824f0c8c0044111826204440c18141058a266c1a1842910662f7a088c1830262050408882b70582054c0938c7b0792127c6b48065018f031c004412782820b0415b80350742198c1ff4111830606a40a081530a72049c63d84270496044417180650d7104460d4824907d604ac063802502ce2e2c6b4819902220f140898c0685c7060c0d4812718f609241f5824b006a054c09885c5028200941718009053625dc1bb8dc70d890fae1388dd8824f054c01a8131030606a41d083ff0802018c2e580190492049c1f58663940a25da093c1271655172e1d0840107fe2c1401a8787063e34fc52341538262054a2e2c1a9006a0e842bd8485090617144bb855f0e2117162148d5700110d0e1d081af04de15ec39f884c849709cc0318ad48307060c2148131006a08a61378a4683070e84098840100ba0ffc3e787b31c3a1f1a098c0350ef604c41d0818307de08a4483857716aa2132114c183085210246a5818304de35320c1c14102620b141d081831aae213448341838262050416283a1068604c463a824b006a17740a082c504e208a40c185ce89f3135c2d3424b874204c40a082c504960d0e38f8ce70e61092e228844f004a05040988ce50b920b14114817f049606dc0f3424b826205041628b0514d62dcc3e6422990e608a2098c03502621dea107cb09133214f44b187fa831306dc669413188a2113c0128141041e17141258451089e0e842b0818906860adc1608a37026210141b3c409116504c64968009035615ec0518d51171204c21a1c20f02821714125857f0daa0d0c2048da68687062401a8141041e1714125857f0daa11442e58543089e0e8458283431c160c4c36c4343835212620c4c20f0ac205042e285cb0a86062412582f3075a0f846a683428313083c0c185610282171412585cb0a860bcc1d683e1031221cc1a14189841e15843b481410b8a092c2e5854308a2113c17983ad07c20d9c15182b700120d0c0da81890daa38c455a41899a8e06221b3c20f0ac205042e2824b0a860bcc1d683e10dc20d0e3b488b30afe351436a86db06861f543b584b5050a0acc331867309f20d9c18c44f98d7620b46a384f91c5e1df2370c20f0306172c114cb0514d608a2125c42912be16bc2d9824b02ca14f2107c911041d1b2e53188a4841f1144227802508a2113c0a080350d96083c0d68d5700820b04674805b00361b843fdcb0915c231da107c6cb08a2113c01a820f034e1b8613a8498841f083c228814118fe1fec15b8ce9060a0bf400486e10d9d1fee1d086cb12be17241078b051c16069c0f3857b01ea0a7c00447ef852e278a3f5c27519a11cee17282a08d97083c365873b19d200b401a827503c23344103473b806a0014001844f07422c14705802906660d3c39d865b0f931774251473b931216da365c20f08a205041d086cb05460adc6238ce900120f344f08b6505fa266463485b70ed23512365c035160a1ecc04089990b6e09d471246c589d62e0a107c451089e083c01244998bba31c2107c20f04e200d4712420f841e09c40a08bdf0b6e3254127825105821cec0db8cd310e5083e13885391332083c0d48cd31721083e1388451089e0504107824b066632545cd81310011092e1d082c1069e2a8c202420f800a0adc39d8aa30fb9070e52083a100460cb412580090a2627a40208b631c35057e04485d48283070c01a81410932) (ReplayFast.packedGroup 6 0x68c427881b02a217dc0c0855f0baa098458085fd0f5e0aa449489d90812146447c418183fa1b7c2fb86dd0d3e1b4c44486db02a21b5435d881b02d207e42338c8118aa17542a1898b03022c040c78aa88303098c10687970fce197c2ff8319112105a64ff86ab11ad054e23c8a79028203a448a83a70012069c23c802901f2032c0568cad0279051e2208a8c828301c407487c704de06bc2af802500c621040f540ed890a03b413e41258a062a12074c071026200a409280e9015615fc369801f004601c439887ab073609d40a040e984e2007c01180e900e20e6a0a0c1a718dd04a61a48cda824b01c4655409188ce2462043c4d508f222c2038cc7500e2021c014800d01222d5c2eb84810aba2c74228844f01f629b426684d509b616341758a79198a0cbc6d281291c7a314c4e1409180520034240855d08a2113c0c281810d5e293428b84db1845021e038863300e200a40928123028211ec244848700122c740558577181e1bb422784510fd613ac398815f07ba0244007860713ca054c23787a10b56016c01e80868283048c092814700e205040148b1d0156057e38f8e071b05051e0388b1d0e61050613a81a7028229e44c180f5001104963bd857f024a048a0a0cdfd120d049603886d3111212042ae843b151a0b4c536412380521d32029c2350daa1b4c425882d0c9a22244c78bb50a4614842fe80530cba0f5c0d1812280a718742b888df024a014a091c2dd0f5d044e2fc858481e309c40d78b3080e301c4089802901260034228844f0e9a1dcc3b0873108ce03c409187730ec2119c38f88150e1a02f4351864709461f2c2eb8d47092103c639e80f10e1a048c70389230e3d044e014800d0ac2044a091c201034e3312089c4d508f230aa078c4dd03b501c63bd877301e201c4014816908a2113c21d874d1a3a1dac2bf846d0daa1b6c36986dd0dbe17cc3ea88890d3e17dc4038b77034e09d40f0811303ce1fac0f4873101be1c342fa8123028e2f2c0c888390c05044e13881a918e2079c2ee817f172103c603881a7032d01c63bd8071005210ec3a687730e3e1dac44c86d50da6222454680f102d20daa078c0291a3a19ea038c77b01e215840388029022603ec5c241138afe1b4c68e87730e3e1d8439880f788ce376a078c07101ee03c43bd40f784e2057c228844f09ae03dc35881b7122503c6014856100e205a421d857f0daa1b4c36e884f1036190c444869f0e9a34743b9871f0ec21d944ff841d03de15941698361022603c43864113817a2bfc1d88cf081e3137c3054071805201c407880ab0e621c7c118819f16061d32078c029087603c4204877b0afe378436986dd11121a7c39e82f50ec903c63e4844f08a21fcc6ac856100e2044c07885c9030a04fc26c847914a6337c2bd821b05d60a5c202413f8b661c142d741138ac2113c22887f303b6044c23c84cb1a6a041a089c44f08a21fcc6ac856100e2044c2bd848305d60dea089c44f08a21fcc6ac856101f60502078c44f08a21fcc2b0807101e2128426c847912b2005409f819b01f6062a078c44f08a21fcc6ac856100e213cc0788141022603c42bd8a63090616dc4c48333080a016c12b81951b6d044e27980f10ac2044c0c58159027d044e2798113198905062bb84d305d60a5c002840513862d943d6407188a2113c138807101d327744b5407184e2057c22785cf0bba062403880e90282001403281b710e62e6c1998d5b069e26a425887eb0cc1050613885cf0bba06240af8141128906263dc83ef0fb9057e2bc83f90fc635620a0c0e904e2173c2ee89e5005210ec2bb884d0ef615fc36a86d30dba213c444869f0e3e1ce43b5874d16ee050464a85ab02a6248463383fb0fc600220a9c295059905062db85190ff103a60388271089e03a4002887305d605fc26840e980e2298c615407184e23894228844f00e21fcc0da84e909e203a43ed407184e227940a08071192e0d7463383fb001206245d8414184e2173c2d5814100ca26ea0a0c2710b9e16ac6ac8b53106613a45318944825b17fc1318a5e821703cc63e406782be101a01ac13b0f4500c613a80f50362079a014c06702820e8401482c5058200d4018810b035a010409682ad02a606cc6198025138a156c0e18c7a8367050401482c1006a042c0338031025a083a0a9c1530a8104b600183a1085204340964031806a050401482c100ce0e842278451021606b402080250aba00c41fd805b003627cc0a9c16502c624ba096c04108522c2457080910c1e1e8201ac1b3025a042c03380350742054c177897682a700d40d9812d02a6019a0d9c12d0216000c03383a1085204344e281318aba0e6a096c10b089e11440128275036600d46ff810b089e114401281b30fd5042e033802902820adc1d083008053019c0a08035005204c463d84270d0608440858005035a0104096806d0fca06ac0ea824b0ab6070a125c38f05e21b120eac0411c8d06ae4568c76825b0e84645410b82820844033802902621a0c2138c7b006a0e84164806d04960e3c0968307078a042a096cbaf120d042e3f286a106161b1400480cd091206ac09681d5021602b2164c429055a019a108c2e300ce00a409883a105920844177c55b004a0184203850914f10b26033802902621a0c63d82c900da1f9409883a100ce00a416480350d06))) (q (q (ReplayFast.packedGroup 6 0x214243818e832b22b40428487095e063e1ab829115d6006a0c6c3690635062e00a8436831300cc2f886c6830b0d4425287b1172906061cb89a082d308d42d1415f95aa304c11341518df21ad425a876a828f06d411041418822117209cc7450eb2102c3a8412d881619fa093c8ad195d049646d83b682471ec4199410d85ca0ae4185410b803620cc4cf410988ca225a076c45500521162074c35b0869039601480e481c711e426b84a8815732cc006875312021d6a043c1a903a62e2c0218c4a80ff1ea41db407188f62b9c25780d30196316c1a6801a80cf3a14664406181a612aa029c26f0ba100a6014807101d2014c00680610aaa019c512812d0052003417380ec80cf00a4029809301d201c40068061015612044d3812d04ee0cb44df8e570d4d01860148053001a018426a847901d2038c53c8b7f0abe021c033827700fd021e23c84d511361fc404340e380c2014c07180ed8052003423c84d5044609f43fa8a7914a9038e0148053001a018426a80e9004a019c1d383a90579019e0148053001a02ac03084d50b4e11e403883ff080e0c0c5bd805714f6006a030c06700e2018413b85d0816f1374304406180a600a400680b70b8e018403fc8411ab1018605b85c700c202ac0298067005200340388c1706e2008403f80e3187225ca071c2e50c96319203fca4919960b94632406180a6019c0108029001a02dc2e380610af20e9c1d4800905d603e4479858d03bd018605b85c700a6019c01080ab0052024c00680e900e2305c03f8409080229bc03080c1852e0baa03fc029015601c460b805300ce0084049800d01d2038c0308973080e1004191807f0871018629c806100ae20dc4208a6304b2002415081270036030426e878f0c95038e02980290156024c00684c9178a0794101870a816f019c038828080cf019c0298029001a03a4038885f0049019e05b80ab00a600a400680e900e2171c03384db113600942ba810b182e0dc41fe40678052014c074800d00ce15d42bc83a70752009400480f91a0e09f2033c02900a6003407480ab00e2305c1688371016e171c03388a101c60094524838500120c7c1fa8c3b0871038e29c8029012610041ff8d31004a002418f805b0036038c73182590181038e014800d09ba03b2060c1990a19019e0148053012602ac00680e900e2305c16882eb00ce0de45248d31183e0ffc001830318d62d6c0608053005200340f184c714f103061018706816f014c014800d01d201c42ea855f004902ae03880530bae174413b802900a6003403885d710be038a036c06312e5014e3bd805300e201b4055855b12ed02ae03880e900da3154523406d80a601b4055847b0a562702055c07101d2014c055806d021a156c2ea802902120304398857f0daa206c36988890db61f54321884f0dba01c4074810d09ea0f843b587610e3e11940f7819f147e02dc465410d8ab60cb42ea85cd0fd22924010810d0aea04943cf84070a2616b46988b6303ad0436196855b004239c428b8a790f722d8c6a88d0e81831ca42bf86df0bee098406041098052014c036855b00e202ac19685d50b9a1fa45248261004203a424089bf0a2e2a1c2d48b630752343c6a88d1e8183286438a406d80a601c4055802901d204b40368141018211ec295810909520b0c56f85c7005204b423d890b00da203c057810d0a56042425482c3054610942048a6705fe009402b807d011d043639487d70e2903060748c5500a601c4074857f02461b6c3ea80ab0282150c2e8815f0182038c0a3872b021a04e419384ff0e5a29d41f88b091aee1c6209cc151080e100c1d48138828f29242a187bb1791038e0748024818315fc3698889028e1b6c3ea8c01072e1b54321812d074e151c24380e30f720b4c0a18907096a12ec2328d17141a1cac06088ca82bf01c4074812d0ed504362ba84890a1204940868ba90f71054602b8c790f4214520a0c07101d20ca2096cc55134d038e2a386a10812255a055c05301d201c4055826f16722fe401240ab80a603a4038826f035e2ce44da85bf004a1ee419380630805014e07180710052014c09682290155014e2bf805302be05040a8415f81c61df20a8c6d5105a106c72e412d81c60542076c5d504ee03b43ca8d6280a7038c0a0802907c21d443a5872902a21d2468d895b083e10840fd82350b0a160c0298523025a2c620a8c0e900e2177442f82688283038c0388228822f032c6ac40e38ef61dcc0a0876b005201c4074846d030a057c39881890302098403680290e9a038c0b4811700060ea46b18401063e016c4198b08822f069c014884d097a032c54a8cad03ba3452071c0290e9a1cc4036835f00421d8415880e30e1a07fc08b85cd06fa1c3c60f40e38afe1b541cb846d0cba068c36f85f70db61f5440d81f902a22c0407182a6822f07fc74484bd018603ac5f38b67022d062638f87ab141106060388731005205042bf86db0da61f540c087aa82bf01c40a0876b005203a43e3826f0a86057c38f88990db61f540d7826f0f7634820c2c07101d2315473241818baa23440c641698bca10243dc85a904b610920afc24d17221fb402e8065031a1e0c052815382aa04ea0a3c2df028d0506038802901d20f840a0874d0ef61cc43b98d1d02be054c2f887610e1a119c0fc81fd19021b5436d86df02d2) (ReplayFast.packedGroup 6 0x1bda022c4290742019402d8b071c1605442db834f02ba29ac08e804482bb016c032842902a216dc1d08b071c160d3c29e816311c9054602d8b8108520e840328b071c1625ec2c585ab014e12c40a88d571612071c191857b187a00220a8c4290742382c5358045131204765748e26814f02040b081cf04ad016e032897b0852311c6748a990b16163c1ec801102a20b1c053805b0b562b8403c825705fe05840ae80c90aee047459a405b885233a415f83a10b6e20cc02d8d2f001105460328c4715320f642148ce907422a9c53783ff0d9e10a41d08065188e2a641ec8aa707fe25ec53780ed00520ac42c7858b04661e6a053c42907420afc1638479144e0bfc2bd80a700b60022032c77304ee096421483a100521dfc1b5876108ce05b42c583d900ca33dc0228b0719d22a9c03183ff1aa603b44bc837f036e085451581511a850dae1d08065102d05b6214816c80cb10a40018064808b01145b987ac836f33bc4e7800882db0e840b64065874200a403281b70f9e2ba46a98459188607aa13bc02904ee024c2d98c9507e6233a1b3c5d706cd0da6648898d0a6e27f21b3c1af04de014c2e783831cee31c21b0c1ed03ee1c0218cc55b16e903a609f80e906310d7e2408b570aaa259c04680ed11a627aa16dc2db12c222fa18cc5b113120c621aec703117e1c221a9c40b0c6d0a862e7808d0b99026e238865d013612e2107c255054106561078194869b254c22b4343811a03b218fc31f065310f43ab431f805233da18dc4e30c110c662d78a2d0b610c1e23f80d480e30884295884710121ff40428070807b00f400440618a6e0182181c2d316990bee1c180ec85cb254c59a410d821a0b941c783771449065623d852b101216bc042801b02c2065454b420f8a6216bc3f08357041d042e270810a85eb001c2428a2685e3292c1be851085df17642cb403b8076012a175cb51126a071411e8aec85cf000c4798b7f070215a211cc4df04710b8e2ec859485bf15d4288837d0a290b4611f88c6859b09ac59242c984021c3c48a80411cc61f044ae42b180423662156c5f100190a9e1308cc0842302cc10842a1933216c214cc03f00110a5e1008a9501a21e42148c3a7104d0a0609b8de284fb0e941d180090aea0446162811081af058c06b42758af22a4a138c3df07a509a602b840484b71d5c38f877d087a103c498424b88922012114cc7b07ed05de2de81750b810456272886a815711ec29585af09520d5c56f4087931a0f046514041849a06a40438177049609a40208259010e000c2eb81a9049a02ac03b802b007a08ac08a822900361e845ef834d06a615ec231850b13ea114c0c087bd1002276c06f838505a625841eb424b808212cc04381a9049a092c58f800308322ff2125c24d0352021c0138222822b06a4126822b022a0054114c01902b210d45ef40ab84b2021c00181a9049a2d6c00c8015086a1fea020c0ab0452021c13481a9049a0e94020892f03a6034c2c7898d079908a612681a9010e02ac001820103a2074c069807700560d9408a40ab84d2175c12c89f5010e06a4126824b04c202ac3ad839d02ee1d4c205822908b909660438005000609a42eb80e7074209dc3e78b9b1aae1ab451b424b810e000c0d4824d0fda009c5908b5a815727d405581a902ef0104111411b873a0f92055c1a901561d5410085f10d4a0742055c82b0dfa1a7c4fd874c810f09a42eb81a9049a09c45ef80870126046c10081d103a600cc0238077002e266411588450a0a140409b850708460984004826d0c32251414c880108a60e140798387072605dc3a9875b0156102c5bc41778eae1d3441586fd0d3e240208dc11b04e22f7c29b852b049a06a4043809300ee045400383ab0fb5046e12681a90445021e1388bdf04d2093408d88330a6a010c0438b2f0b1e129c1e9411b849609c45ef81a9049a09d408d817704b2006c29e8043026e2d6a12cc26906b20d545c08259001e096c2c6831082ef09a45ef81770a7a0d645c0825904b6163443a41778f4214c40218bce823709a40bb81a9049a163c2c583d903a2021c00880a1084614c409d817f023509d6134827117be175c0d4824d172208ac13080890402074c0438b7d0a620d3c1ac83a107fe2e0421d8d5308b2162c4bc837f132215ec0048801139e118c06f877f042a170c37c86b5096e1daa125c27117be093400c824a84e309a42eb81a9049a16a413b8b6104e226340aa820103a109c616780a102aa002413a808304e2074c23e858d157e12a213ac009008e006c0e98b5b06ae163440f4269849a16cc13a8269005209de21480e684eb09342d885b306b608840d4800304e2265c00d8ad3004e3132138c01501062d6a134c24d0b6216cc1ad822103522d840ac898d00360b3c04180a116b5096e0d4824d03a2074c3648423008632745c84259835209341028b871c52074c0438041008614c45698069003e022409d8b908497080404342298d3a1a041da8033044708040e94221835209342d885b3101220cc29b807b1b82032c08a421b944e0a64267421184a616c2107c52b08f629f2106c39d089201bc1eb8289063507f600a812f18c507be1cf84730cb9076e337868b05f632320eac75308361e120e1c1a715a106ce1cc840b087e19fa074c99901d1066e130872e832f20bc2bf418f915a)) (q (ReplayFast.packedGroup 6 0x57c17f40578052015c20488b90dde1a7c67b845c80af06e4535857701260e8401483cd07a20f6414a8d6b08fe33b453a805685ff15dc04983a105fe2ba420283d1181a177a17fc23f081231ec45c8ad50de20984509415f847e06e42cd8a6b02be0984136826b1396009432a8ae9105a2c3217aca6b02bd0bbe17780290372166c12d42ef95421cc2111c1a704450b4626981e70abe3152129c2d101a7263412980d285a307541688833008609541e884a711c10b4617782d1107608de23f823685df07541e882d1858e2c22069c98d01a623844c680d3086620cc1e484af0e3608da167c4490f4d0b36017865a857b1c7c15e82c9873a1d5a15ec70d0ae61daa156c57b0d8e09d40158cc7171d06560388194841712044a28059171a043c69988408337069c45e86b30dee238c0cd8b46829f12e40b984b4823b10f420786d50dba20b434f85a1029e19441ce811d0cba0f942fe820b19a90a5e1bf837907fd0a4607d8d8514d9070e2c3881316d5057643b854d1645020e2ec8a0e80cf020c0c38067095502ce26a80b3034e08040e1810b152a003c00b8255021a05720c3c481030d0a3e0d382778d2615ec2418bdc84b3274c5ee40d5813e035212bc2c519860e3c43584b100320c1a11cc1c30c9e2a5411bc47d17b908ce2078229887a25045a7412781ce049c423421194de03b20ecc39900a20f920eac9f1019601620e7c9271cf104ae02c857a81cb022c095406580ca03920e3c1ed05a106de02f87de835b0e8438741978aaa247a034cccb149101661d1806880130164004405f80be0022017c02f001100ae015800880d30e940044027804e0022002c00500d1000e0018068830b058416f41318046007c076813082b7056c041852b04b505b6371883e82b7069c296820118320a5c57840838a5e020c0be816d030a056c006418582fa05b426a80290a5628f20b6c52b0efa05f429580830a5e14643bd857f0daa20b42ce815b176a38fa0adc47b0742056c371816c82fb11ec0c283a10a5e020c0be418794f20c020c2c52b0106061c0c287810e661c8452b874e830b00a429580831a5611ec28c852b0106061426a8197036e38fc39487130b3a00dc375868111820ee41ca81ac836f00a455541ad8d2608da0cbc52b005206140cb83db0a5600a411c8184832f176440541878a5614640c3872317ae1c520c3c0290a56020c42a85190a56020c5118be4830b14ac0418519030a1df47378730830b020c297847b0ef600341d0817d82b634bc396416d88ae00220aec03d03a5056e1d0832f057e08a2041c08302ba024a0a8c1af0599020e0a8816102ba020c390896d0e9d020e0ae8161005214ac0a8808308762b9c28c816d02b626ac0ea819682b70174117828102fa10ec02e80290a32056c71b857d0b821024447417d80ba08bc140851902b615f4204886882db2b9c02e826102da08bc3e2416d82c2146445a415d81062b9c02e852f02b90586295877c82bb0e8463d840515d2141c0d783430459056e02e81af059a00944db826d010a08b4283826917363592041cae700ba020c1e38281010a365c201408395ce01741488d9b0012020c1d48c8a82a32b9c02e852d17120a040d48e7482670e5c4214129804a155c44d41238aee078c0548b34823b01d422e411781ce093c3db88ae81cf16cc219899681b71dcc016846706a61d5a063c08d0d5d019601f84ec808f0f64177403f807e011c273802900af1da43bf82150e7a18443b54047840600b401482e2807f00b401484dd007e1764304403f807e011602383d90022137410180f3158622ac17a815b01b500fe01682ad007e00a407388550a361bac3728d8d10221a045a084431ba100fe01480e7162900b601f80450f720194129802d019a081468481d9035a2d7a016c03f008a1ee4032825300ae0034063802c8193094c2c8858b0421031e0d3857b097e2002016c00f007e01143dc802d00ca094c02b800d0052039c0d3857b1cc621d43e0880100ee0f6c2638129080d00b6022842d085e1ee401f800d0052039c26a84790a6e12a40648d590af6031c6ac8029005a0a3c0998186805b35640918009005a101a063c79b030e0a3c52440b389aa018202bc579074e0ea406382ce808b00fc0228065000a000c01480e7005220dc4008c2910dd011e1018b16808b00fc0068a63008a00a4073804709aa015c41989c305fe16dc255857b022e262202bc03f001a011c26a8a63008a02cc2ac803f008a011c00680b309aa298c08e834b00ae1abc420411d808a00fc0068a63008e02cc00384d5057a00a46a982e6816713545318d5914de0ffc3cd80ec808f00a401f80e71a5a011401f800d0052039c0a88047138602cc0ae811c82a3005c4cc8b08823b00241d3817c816700fc00680290591011601f800d0052039c05985b7023a011400b83231312011c0048d7302a20576102878c82a300a401f800d023a011405985b701ce0b244c4411d816616bc2c6803f001a01945848323001235cc3878cec816700fc0068029069e011426a853d133205942d9858d0166019601f802900b7039c6964045808a0d442528122808b0df42b48a05003e298c1ba403f80520e84214806512f6016c5c08b070b160f64705831302a216dc28c8045106614dc021803f127210ec6a98979030a1dfc10a8d4309fa) (ReplayFast.packedGroup 6 0x90c292860482fb138c11c40b78bb202da094c757165a1d32071c0e3142e00a43bf40c78f36031a085c2bf07763672071c82d15221d5a05cc417106102c615b8bcd079d025e0f68724811f12a460a853e81070f341e7818f059501f62bb819d0fa5019e2fd85ae80c33564042808104d20cbc6d9405b800e122405c40498092136c51e4049807a016c3a6877f001a1d5c3be8413111a1cc40d480610092003410082e5110501863bf876b0ec216f437c86b510a62f2202dc77f001a2aea01ec061007a1dfc02d80491a5a024c3be80b10e3d016e030803d09c211ec02d800d012605f403380e31ab223cc17e808280b7018401e877f00b61cc46958d8d142e1c5c20984491119016e01e847b00c213844a281af12a6016c083851902b62b9c15182b900120544094826d045a089c280822f00fa289404782d3087606040c8810b0e461c5c20980968217060408541918ea2167c37d86ea8217222c314405b88f612ac02d84a880c300f42708a3c80b7198416182b9017100f63bf84e1007a016c085804900c204363a6840b0ead042e23d880f0a56198425482f10a2901864fa885c80b7016c01ec4e1008200f44dc802c807b00f42bb847908fe126a01ec4e100c2042c12a810d095a0ae40d381d7069a00f2086c4e100c2042c00b800f0196064408686528323138403080cb0216095401e822282d311ec407852b110e12a452582c30572008c5b180b8824b10cc4c6824f035e04bc4e8809d121208ac16f8489004e0f3a090c201034e23dc15640e99652003206dc089000503260d4816d026e1ed414040b98a2214541be833081631d343ab823f08260b3a04ecd330449025e5468bf70d11015e5ee81d2807f01243bf80290eae150c01f877300ae1df4207843d073a117434d882d0ca20f8c1f284f7009a05a42d18bd30e61015e2eb8bd90bae164c3d2826112e2165415080290eae1c7c076837f04de0774101873109a21dac02b83d904521cf202bc74d081621b2024c0570efa00b43ab843f00920a9c02480570efa00b43ab8215013a1c7c50e8731087e150c22e869d0d361a2c32881af073a26c41f282d31082013414881ea8093015c3be802d0eae085404e871f143a1cc40f6843f0ee615242a584b308221034058815f0b8217f400e8261047618b44e6870d032202e433a86570c6219140e28049012d02c637c868b0d52015c3be802d0eae1034208809d0e3e015c3be802d0eae1dcc2a4854b042a150c4d882d30bc228942fe85650ec1027602b877d005a1d5c10a803f019210fc3b985490a96010443a873107b223b4518873d0df21bfc208840d0d160b542f087970be220042f185fd0e1a037c23a8121034602c404e40c980ae1df401687570e9a03240208731081610fc51840c98e3e015c3be802d0eae06cc3a640578b72015c38f859b007e28f202bc59b0372096c02b82ee8123120c2428bdc807f02443b9821509b61cf401f802d0eae10fc26e870d03ee002c2a4854b01d203241d685e10c26049431a85f30c62186c34f865901b605041c58675007608ec2fe412581221dcc2a58549007e00b43ab821509ba1c3426d873d001607dc00e862d087e03a426a87610966025c06d81db016a11ac08188530e3d036e34e86f901b503a601f802d0591036e21f819102be050451a40c981221d3406d803f01921c7c02087310ade085426a876109b61cf415784dd0e1a080433e822f03ee03a432a88e881d3213c40d81250925036e048874d042a13543b084db007e1cf415780da8193024410a84dd09aa136c0f8874c81231dfc2a1803f0bae25c421d802d019226145c984dd0ed2024407480df03a31cf43b582110ead03a60d388fa81231d842a187a504de25c4398843b005a1c7c0cf87730eae28ac1ce8090819300fc2a187a504de1cc4130802d019203a40e8820f0e3e1cf43b5875704532d3c492868e841f13543b041d192e2175c1508aef004a0dfc100885707b60744276819b114201620e8c49703aa241a074c4e10ec1032601f85430f4a09bc39885d7005a123407484db057a080442b820f07b203245dc8bee81d312344b885d705422bbc012837f0f4a09bc3988261087600b427688a101d201640cd813f08121dcc386871f0eae381c351819f073a191434a40e98bae00b41ed885701d100fe11480290efe074411484d504921cc401f809284930744114802909aa1df46a38cf7184908a60e884d51a8e1df43ab89ad081e1bbc34f831f08b908461ce82da83a3074439e877d042a1dfc0148757081e08a43b541d189b608543bf877d00521d5c20784e70e1a13843b987611a8e167457d81f70dd61bc438f86a90bee069c1008ba5015e0744117887d04fd066e1478e62807f061c01f802d0efa1dcc014877f07421d8402b871f0402398c147819b0ed5061e1d08a75030e06bc17f8983085231ec6b5877d025e08ac02b82490e3d061e014877f0e62061c2048cf71461061e1d08a75030e121c2a3832f13d608420c3c3a1149215ec0c385031cce382c1ec8b0518da0b2a0c3c3a1030e00a43bf8307060232cc4418c08860f0e8453a80290efe0f445ee8c0886030e840c38a7500522a9c1658df1003227546a98e6885ff06bc4c183a1128a29d46cd8d6b02a210145748025185225920afc5e11616112a02bc09307422514049857700ae)))) (q (q (q (ReplayFast.packedGroup 6 0x32a005c2290efa01043bf81af1a861bdc37f86bb0bee036c1178251001608b413089cb0e3d002e005809281b71da404981af00d616dc4cc80da82b708a43be87570efe024c0d780df01f202a4052857b072a1adc0ad8d0113be0ddc37b87b70ca2269414081dd009a0fa418985170a861dac11d876082b708a404981af0efa02a42bd8453014a027c07c806b000e32440ad82c3077e158c17685ab0a6a02741c983350709056e04981af02b611ec095813706ed08a63ab877f1576103c22e869b0d3220b440888b910c221f438f41b5905a26b2023c201008d04b60da856a812705cc049818100821d5c3a6871f063e04b210dca2b043506d613581b48437092c41541df849e2d9c5de40678bae019c1b341738efa088c3a6411f8dfa1a7c3bf840b128d002e3b48173005a0d9c4fa877f1a861bdc35d806d035e01040e8823d01b632543ab80a5042e077c2c7833f07a60b0400540db807e00b40d785b70a32036c08f84fb0ee5036e06d822483a3001c1d1812b052a2f341e8406d805a0d9c4fa877f02e6350c37b865108a6158c0d78041081216b4219843100d60164095848b05360a7c0e88b1f00da0e141c983d9016107463ab804d023505ce01681af02e62634219806b049e04ac2d8848b02b208ac114800482e700b41b38757035e01042d786bf13320dd4005c77f07c21d8455d871f0e7a09243b582d9145606440e8839d12a2002c3448173158e0c1a105c21b04150dee204804100ce16bc2d986bf0a32266411781af06ea0f844fa803f0efe1d8438f839d16d607b468186f9159a01141d9437587b2284419f83d286a7175c029433f97e22f3411ec48b0255083e11b820e834726340d141bf867e11742fe8073047a06fa195c4230f450c860d381e317aa2cd2107c3d1041e0b1c2538b08862312245ed42bd8696091e2f08247131e0cfc2fe4247888a11845e141f18aea034c16381f0826304c415e406b886601aa0e7c5870da6204456086db0faa1b544168ac9048e073a13fc079000506c60d8827e861b022c1a942bd81fa23320d1c05903460dd2067c4e5019d01565ee8206801304d40978055004a0c841958008855b016441a82bc84af11940ae81ce836b06bc59b40d58ee200a43aa40cb836a37b2034c47901aa032c034857a830710ec49c89f481ab135c23c82c501aa069c0d8810681ab11e42bd80cb8af20dec06a84d704fa032c007818307b2081a0c1c2c509ae11e4156830c81ab135c13e82c50306227406580d5077a229c007825706210dee0f182c50306135c44e80f301f2035402c891481970b1402c80cb11390dde28a851119060df44ee411188fe04421bac05907960f34160829900350af602c82bc86bf1194431814f060d031e24080c686af069c3e140c185ea0f3406083ce819f033c4ba40c186ae10dc03d87d080b704dc4d2814500b501463d880c080971124408863f1086012c1f2861f00a1036e06d822a856b17bc3984223856a088c014859b046a096a15ac31f083624ca111c77f075a166c1118c090126096a111c41b056a1be437b8681105a16841178bed04450ad615a877e85c300fc49b8060854b05fc07e41f789da0d7c09f4103979a2db205dc2e1055211a4247404b82ee1e5a005c44303ee002c2b686990c5e185c336833f00960a9454e8a0d0176040a1b9c17708be0cfc33c42c387b20b0a1b8c09f01f90dae137899c86a7007c13981ea868715dc1a94235846a0d0a1a9c47d1ad632f2194c0290651051e2b781a1140e124a035c431131a10a464a806b028d0d462ba83cc869b09942f4434b84822f2c2c1420b835e0104240820b025614cc07c8137178d017e02f888286872eec398430d982a12a4188830d115214fa186c4a906220c342968a82820b13841ec81048667198434240c792ce031c5ab4309861222fa0cac8a303290c96011801f01d90c1e315860c86031dbc559870885fb10ec20189f485e319a430642ef90ca0b22172c1b103c50b7e091857a85b732d4082c2c5061a0c441b98baf15ca0412167cc410b8e17241c242cb8ace28aa164cc8304f10b0e1628a7f09c22b9413e800e8243139421988330241021e0438058831700640c542bd97ba0f3215cc4810571066e0cd88f700b10ae62ab851682f308446ce411988f223fc0bc811882f705ec6ec42af94361cc2156c3d3079e263438d8058854f120c39d421180b203e410842a1812a2f72148c0d109ca25d2053c0a7095d0a3e6e8872484ff03e40f1408d84fa2ffa036c1af00da009200bc08d002e0e845f5832f090e29bc63d812f1bba059457e408d802e001c031801f035e01b613681ea80c3275c2ce401780c6005c5ce81af04da2b5200bc017035e0e84046863900c229ba00bc3a1035e0084036808d0c7229bc199801700c608b40db80a519d226dc1e88bf103960792134c78111b21d8a030c063044e2b5419383c700c2006a11dc1e303c2037c11d42558a4614842fe42498c821daa0caca2f09c6065211dc26118c108e64eb89ac824325d4067898c80bf08042bc857502422cd202ac137025e017c02a8325003508a6010809c843706bc32542118aea086a107c0d307a20b1c57088e083e308dc1e841db81a22372004c009003506ce071882883470adc1e5403d8bae00f20c8c9b10ead063e0c78417082a18120c7c5a10b3a) (ReplayFast.packedGroup 6 0xf84100874d07b2215c02f85d70efa351c20782350b461bac37286a90c7e1d84248848f015e0a8c46a88e5008634e412e86f502860e5402c831f07ca0f8c04a82870672013a02fc025007e01243b4800b0efe10fc2d28e42804b017c1008049004a01b43ff85d702e501b60068757012600343ab877f087e002c42d8e4280bf069c100800b00920094006805d030201b402f8b930bae1dfc4fa8e430df21a04412883701de0ac41648279011201ec2bd8c0d006604341da874c8127102c3a6407b8aea09d40668a0306ee14c414e851680bf003462c805e80db002c270816880bb1df409c805c804b012400580250ace080403687910aea0b9404f80a501ea235447280430f6a0bbc41b406d804a159c0248882804b0124012806d024e175c005877f0886390c37c868b040a05f409385d70efe0b2c0c3819080db009402481a700da07541b2406d840213b444187910b320ef4172809f11a90096035802480cb00a4032875680bb0c7c02e402580f6002c39880490efe01b418d8025030e1d5a03dc06b0bb101b6024877f00161cc4074875711da1df43ab80490efe002c398831f0dfe17dc37c868b073a2abc1ae406b80521d5c033c77d00cb0c7c207805d80160ad202dc757087e002c3988a330e99012602d817300b6012426a847910ea02cc1ed404980b601243ab831f0e9a102c22e8201034e23dc34e8681031223aa024c029040201240d6805c8093016c10080b7009217643ff405d86ae00b202dc8f70be2016448a819a80831dac39e80290eae2d3c34687d5073a002c39882330efa175c386871f0ae61d840ca8773007e2212012c2650435005e0508152801706bc049800b00520e843bf801713a20bfc53a842718f635ac0978ad5045609841178b8902cd005e0058093035e00b402d8201002e0bd40128ad518f63752012c00b005a1df40d78093074215ec032805b0402005c18f80290efe01740f380a91ad6074420482e0802f016c100800b005a1df40328041035e024c1d080290efe005c130826b004a019c02e8a6b063e01ac1e681d1160a0a5c2c88d6b054623cc24a85c280cf00b43be80290efe2ba4204831f00cd019602d8201001600b43be81af01260e842bd80290efe005c23f847d1ad60194130826b0de6009438f86e516962ba2032c47d08fe35ac0f583250685016e049800b035e0e842bd804100b611e4091405b801600b43be831f035e024c1d0857b00521dfc00b805b090a120c6b5806504c209ac0128ae900d71024033ca6100c101960d78dc903d5016e020800b035e024c1d082de8083002c0168029012632cc10182e309c61374032400b835e002c1378c0b008100d600a807900690106005826f012606bc020805b00ce175c3d28353131a045c1c1830d049e0fac01240678126016c02c8041001609bc0c58067106e02c2033c26f035e1e8c0f3817f01fa1f0c09d405b8082002c1378093035e01ac0c5805b00ce01b405887cd01ca01ec00140b1810a097a036cbbb0015016e4d28489026e1fda020c00b04de010403680b1134a0f1c03c88371186016a058c093001606bc03680590f8604c2036c06d0016024c0d7812b00b20104137883703c20bd406083d10b1e0a5402985cf036e0bea036c00b04de06bc03381e7006226bc5d3807901ca000a033c6870015010613780930bae1e941a98067022e0bec4208c568017024c0d782290efa0104005812b01b601b410584830162036453580dd0b6e08ac11381591635037606d82290efa0104049806d008a02c400581af0256120c3ab820b007e1dfc06c803306c22dac37c8645045e1d8438f890d0e19036604981af025601641a883d11b660f6435f849d0b1e16dc10c81e0816308a43be80db012601b4105803f08121dfc3ab843f10b62daa036c0db001608a43be87570efe024c0d789f500da045c05884090b5a263409789b50456098402688610dee194408d40b1812608a43be81af0016036c03689d1016204ac02c80d914d216dc14c849d07a1036604980d904521df400580db016206bc03681170b16163c0088b35008224ac0ef406d812606bc0958041091601b40e882510f59036606d82290efa024c0d7800b02560164096809301b2080c2cb82290efa002c06d80b1035e04ac3bf80dd086216a45cb812481bb024c0d789d11256016402083cd053205ea06cc2290efa002c06d809300b201043bf81af01b2056c4e880dd131a0f34535829902a205ee5348a51045e09840b3ca150e3d056e04981af02560164096c48b052a01b41e540b1812606bc0958059008232cc1ec80d90346005406e80b1091503761278533025e059c0bd819881b7024c0d7800b025611e406d869707b2138416d40db812606bc005812b08f201641b2875713ea0e74681400b84521df404981af000e01ac005847f0fb60e5435b80db0586340c09b8185025a14ea06dc06909aa05e2005c15b012608a43be80070eae1dfc005820b090a33bc01f86b701b605e42de82e50dfa163434f837b08b9036e04982290efa002c67784850416136c173826b1bd5002e0ad800b04060b92005c77f0eae10fc0ad82290efa1dfc0ee80db0476002a065c4890195036e37b86bb012606bc03580410b6e036c299848901ba032a11dc1af15e907764ef8d428017056c114877d0082002c2448281120a)) (q (ReplayFast.packedGroup 6 0xf3208cc1a7194e2f7202bc5770912121c02b4111826a1574288409b8902155c04d850e821b0e745b5817715620dbc178408f811e013a067c0450b65023e086808f0242023406782c509ca12b40578789006609f438f85850daa190c0e0819d0af504360fd84e5058a033c3c4811e819f023c090827d041e043404781210222023423e8299106616dc11784e5058a12c4057827d041e00cc02788e70e3d023e034827d02360464067808d0efe29ac04785770246013c3bf82150b0a1b4c4088d4308762dac059412383d2047c2bf86d303c220441308bf4823f07b401a408f80d2046c067808d14d6046413e877f09ca0b1408a82e9011e0d3c17e8d430efa1bdc416859d081e0302067c11b023201a4162804f023e033c2bf877f0da620440c18d42823f102402785190f161dfc36a86d3105a20442ce8c1c8237139413e82c505221e242bb823707a206ac5bd4119807a046c1ce8118823701a43b54119809e043438f80050ee6219c3c9410d809e07d438f410b873a1e4a083c0050e69041605880b281fb05dc0af400b9492002c59a40fb992216c404e8c94818b01b44a2409f80b20efc04f80c5008e078a07ac341068e0d1443d8b5881df02dc27780c081d328dc2ef8e15016503960f58325016503760cf834c807700f418f804f03f61e2c48786d30dba102c444861b0d3e1dcc3b0831f073a2d3428f851d028217ac22f898b0c2a0e3417b803a81b72a3c01e40d9850a2d3200cc0190ff500261888008802b005460d400387c2000a066c3e112a5031e1f08330818310143ab40b787fe1d5a059c4010ead02c66b58756815310bc3ab406380c61d5a052c4290ead02861918756813b10b43ab409b865a1d5a049c32f0ead0226193875680f735643ab406d87421d5a035c41303b101560d7809c8017002c02a4067801609c2032c00b14ed017e00586c480bb002c0f9405b801611da028c00b0da1011e0058206808b002c2ed403f80160f7a01ac00b0e4100be00584f08053002c2794023801613aa010c6d5023a06d200bc2dd002e300200fc0510995005e0a78552800b005c13781af0052008400f81e7006205fc07d8225045a0b3403c80048043005c13781af0052079c01080f301d607ac07282cd006a0012010c1af04de079c010857b015203f4262803e8043002c0d7826f03c207a40f380df002e00a43ab802101fa1da405289af008a08b4117808b0f8e150c01187750eda09a437586b5096d008e3b485870daa1b6c41687d5096e08e43b7402184de210402c826f035e07840f4801700521d5c6a3877d0e9a013c2098868802f09bc0d781e7004226bc3d187cd02fe26cc00b802301fa11e42bd84af052600ba011c00b035e09bc0f38021135e1e8c0bf89b3002e07840f4877d01e607fc5d684b1007e1dec2a18047058a0192010c1af04de079c01080a502fe08740f54021835e09bc0f081e70042059429f835900462104079805f00ba2272011c00b005206bc137822d01ca011403c8005004e00bc01081650a7e0d645bd822f03c207a43be83d100b50086010802300bf06bc13781e7098200fa011c00b035e09bc0108bad045a079c01480e5008a03f40118498804306bc137822d00f208bc0f081e903ce1df401080f303fe097c01f854300be033c032c00b0ef6087c2c2405f80520192010c1af04de08b40f3802100be03944ee80ed0f8d016e02d877a80cb016c027405f835e09bc0f0884108f20174255402184de06bc01480210046011407e855f08f21e6c3e3405d83920cca02dc5870daa20b4094404f80161dea024c47d052612ba023c5850daa20b4014874508550116112827f0459002628880090a1d010600585dc807f002c712402d801617745ab40258bda1b0a008c0290eae19441f183e5121e002c39983150ee9003606985b28017002c3ab80290049002e005809300161d34005800d07c2060418f867e801b003438f400b801a1c7c01f802d002232cc07f800d00161cc4703873d063e28ac020877f00521d5c12d839d169e175c18486890d1a26141c487d50ec2026c1af404184ca285201fc02d0ed6004665980110406003426e8119008900b6006871f063e00fc016870c807f002c398877f13ee28a4157402d801a003c016800b0e6200a43ab8041073a04143b585730ec100b6012800d005200b450885d704b500b601684d5001a002c03585d703ee102418f803e805b00b42eb806a805b003410880290eae002c063859300d61a4c21e802d027e102401fc00d0e3e002c39887610e1a1a8c324845c805b11e40858106804b00340058d2c801b0094024800d00160aaa006c0290eae019c012802d007e012400680290eae08142eb89a30b2e0f6c3b58769063e0e74165894e807b00a43ab402d805a1df40328049004a0034016877f00160c7c67e86f90d6a1bfc2fb8e590e620c042a28853042500b6024876b004a00b43ab80470bae00f4129805e808f00f40d38201001a01245ec84ed092e07542bd403d804a00b400688b70bae016c3bf400d8092011c270804f04022f6434b800d007a0172027c04709c2012410285671402076c068800d132a0172023c04700921daa023c049008e1d5c02783ad04020c84111877d0eae002c5c985d713ea1dfc08f8e42808f00940248029001a00b4023404f809200943b4800b0e62) (ReplayFast.packedGroup 6 0x7c38f85850daa1b4c3218889007a1cc43518b4d0e1a0b4c0798a4c8047007c00681fb00221c7c01e80350075001e0038a49090a00f45a682d30062008a01dc5850daa190c36f85f70dba1a7c369872b0ebe10f41ce819f1196376c0f780990f5e20e40df4035801a07ec00f80110e3e1614369803d073a1cc407b8772803f007c02c85790022003413781e703c203ac023402381f20b4200fc04f001a07ec2c286d31112004401e831f0e3e007c36e869f0daa008c3b0803d073a0f5c42782f304120eb456380350ed6119416e8a1f0c421ebc20685fd017e051a01ac761158e194417980f111ea12cc01e877308ce287c0ce857b0cd6121413783e9009a07aa00fc04f0ec200440fd801f004f161c3698889028200f200fc00d002207ec2c386d50da6222400f86dd0d3e194438f803d01e206bc47a894504de121424181eb009a009c1ce8b4d00462204563833b07d2102414483d10f5e0a8c2fe8773017e33c2011c4111125007e19480118efe007c006801100da008c01a8a1d0e61008e35b8aab004500460068011006a007c50b8730802300340fd801f00220bcc2c286d50da62044444803b00a220ac5b58df302ea16ec32889f7169a0e741b78ac700b62b8c086403b83f6161400f86d31022110c00886dd0d3e00ec36d87d50b8237cc02f8e4f08ca0bcc65d837280bf1f0c5248093023d00ee1798dfb088616f42a48372803f1dfc104801f0d6e013c011c06d00b202541ca81fb0b0a1b54369865110222224421817713621e5c02d85e2803f1dfc027801f001a07ec00882f30b0a1b4c408882b16d6008c2c286d31112204436a8651041200ec0ba85bb11122044328839d1362210c306866900b62ac42598cf5158e2b8a02dc28900dd00ee0ba85bb0e3a30bc2a4839d021a0c5c037401f802207ec00f85850da620440d788fd00460294006803b192a094416083d114d62fc4072403b814a033a011c045022d007e052800d019e093c64a82c1030500460068d2d009e00440fd85850da6204400f4011808a1dfc006803f00220294218805b0046039c04180330076013a02dc0110862263401f8045001a3254090815900b62adc1e7405b94d621c2008c03f008a00341e683cb002216ba011c02300b5004600887a10102039a02dc77f006a1cc403280dc80a31124147403b83f61614369888910221b54321839d1056112442187271be60b540bb828f126a1e62011c57f0da620440a88139012d007e03680590efe20ac224826110820772008c9990205003e05983d0801b04ac027800d15c2003c01e801f0b12008c36e86df0bee1a7c369888905e60cdc117828302d60042011c04f1472003200fc00d001e00f45708431014e08bc027812b007e162415686d31112008c0148761196e098401d85310912007c0a0403b834e06e401d813b05463174033402383fe0492007c00f001a0934027812b02a100461ce843d131619e422f400f801a2b8400782c108620934117804f025601b41e881cb01de02240508bdd012a38842c286db0da621243ea881104c2341439b877901aa098c0f28ae301be36b2007c00d15c210c419b824d045e013c095803f055a02540078585004613d4369888910221b54328884900a22dac008836d1361008e369888910220254424802300a31cdc3a18263087a2d3416a82d70f31008e13088411a09003e218806d001e04bc1e6401184ce09943cb865f0419003e03680e907990036008812700b601444c68431010e034c2d481a71b8e1f0c007800d0af6008c0968155015a028c02f83c3061d028e5d78379014502b61c783490147156c28940518022013c2db8a6914ce14642988043001a069c0eb81d313a202bc0ff842301ae0424244803d0aaa04d200cc10f05710046006803d009e253400682530022069c0e981ff03ae02bc0dc803b009e16cc2db801901ae14f45df80a306b20f4c0288769029d014602885c710810046129805b02a600342db851904a6016c027812b026202b43b485890daa213c060800f00461d84247801105460ef457240118a32013c0068253026202b43b4812b0b121b54427848f0546069c2bd8023001e1b4c444803d00b6004429e835506060c2a008c58900461b7434f86d311121b54179814302520a843b4884f091e00f41d680d9007a0e7421e801081b3103420880130cca03641594129801e245c1c3831f08bd03062db81a70b6607fc4818119025214f40b7829b03c20d5416740ad834e0244483805901f2078c0e680ad02b204f41928caa801b033c4c6800d034e011462640b3818228dc059400d80b600340678153931a10c404383c9078a371c00781a715ee09dc01141518b121b4c40881390efd03a603680ef01d20f2a0a7c8970ec1016e02d80a5081204ac027813f8dae1622084c76b02121d8202dc0cf0b6e013c09582530b121b4c444803d00b604fc0a0ca2b169904fe02c80070aea069c0bc80f9104600a202dc1a70af6127402d413b8b121b544278df682731124721400d808a003209ac517021e031a053cae1049a075429a82c703e2029c1e8413192fe1e8c13789af02fe26ca097c08901dd007e0cb8555003d04b64e8825903ad0496218803f024a0ab2095c1fb009d04a60d3857b00b2049607582e4824712bc05788e6824316bc64785b0823f0adc153411b807e))) (q (q (ReplayFast.packedGroup 6 0x2201cc1c9001100de0ff8008806700240618cf2805f002445a8bc1112d00460fd80108057241c0044025804a1dfa00fc6e90b0d00460148011007a103c09f40118efe16043698811002100560dc8009809e1c7c014802b003e00540fd800900b61dfa00ac1fb00120054034802b03f60054259873d0b0a116c36a86d3082e20b4019800c805700ac01e823f03f620c42c386d5105a1e741a386430da6212c3bf874d02660142015c01503f6002402e8048802b013c0148015005e00f438f801f80561d3200ac02f0e3e07ec004803d002a019401d8037113208c40cf839d10061b5436d801f0cba190c338847b02c22b2c05784af05460b1401c804b05f10196017871f03f6002402dc015009306cc3984015835e0004137803d13a2010402c836b134a0f1c2ad804900f2031c00a405180b60f52017c04f03f6161401486d5105a1c7c032877f005207ec2c286d310221c7c43082610daa20b400480671192110c10a8e4303ba11ec22d879d035e016419980510812146425583d1079a0c1401740678efe00a40fd80090b0a1b4c408886104c2110c72181dd08b606bc02c80510812023408d4065964e1d3202fc18d00d5017623c80c480832f8c0004015802a006a00fc03d008200ec1ce846d003d016e0a681c680670914019800584aa2e8c2fe400180020012016c0010059014600082f4809b00045cc404b80022dba024c0010289011e0008ca0808b00046a3404180021dda01fc001008100ee000876e807300043a0403780021cd2004c76100121dac000877d007200f42c386d5105a119401b811d135900e6004876b00021c7c3be81cf0efd00de292841f10d100762c386d310221b6c3ea86d508ca213c41680370dbe17dc232815d17a2095c00e82430c7900de293859f02961242018c2430171007e0008030801300a400f871f0b0e1b5441680e30f3a000428c89d7090215543988511001200b410b87cc80631b4c6ed8106803f1dfc000801f0e3e1df411f85871096383c65c80310e6100d604d8390803f1d84000871f0efa1c342c380bd047e2bec36a86db0da620c42938525105a190c2f98811111200d456581bd02e218045d5801f088a1af2018c26100610036408839d08922dac4218177001900d60398075038900ce4088023111220441ce882b16d611340ba800c8057104c22d402980021df2013c8f500f6269409b80191a65001e05b8093000d0096224874d03862034089817506da0032000c001009d002e32780d1009200aa000c001007a252c000803d0816009a000c04f008a002c00080250a8607ec2c386d310221dfc0e189550069009629585af1012021423d85110a1e055c4c940018efe2d14019877f00521c7c000874d001613d40fd87610ed615342a783630b0e009436a4033801601143bf8847006610244a44029801601143bf8001090200a403880ab09ae136455580370a86207401ac0350e6100de29585110a1e19846c08a648067211c054809d189d00a644a802911921dfa014c54300021d3400584f50efe166c18f8d1d0afe00a436d86d30dba03d42f988890d3e2a345bb81fb05a614a45ae814d0292037c07981010e1900a62a1874d0ec21204259857f0daa1b6c36986dd109e206c2f988890d3e27fc546836f16ee0b4c5ae84cb01be03cc386802903f20bcc5a485ff0cce02ea005c04f001622543bf8011863e390a005c209008a1dfc01380110732002c6488221081200e2005c02700220e643bf8209008a00cc204800b006e00e60fd85850e3e22ec3698039009500de12685b0801700cc4cc835b001500460228011006b324407d80a91065004602280330152027464a85b10017000428c80110036058c000800a8067009c022803517be16d4117876103f6161438f86d510360e5c51f8032806b000428c8011049a033a019c03700fe239a018c1af1189009e000874c804b1e5c32f860d08ca0e5c4278ac70cba2b8c00f82a9051a123c19e831c8047112407e4011809e1dcc3a6876100ba1c7c23380ff03f6161464086d50dbe206c32185f70c5200dc15482eb16a2007c0dd863b0325002e126800b165d003601285508017374c03b8ad2800f01ec0824001809e003438f81fb0002002c00382c50022299405787d88023000400681fb002200f438f800b000e01a43b987310ed6067c08540078022001c0fd8026800f0034008871f000e008c00084790af6002c006871f03f6161436a86431b3a0afc1d7807c80470044006871f000e000423c8537131a008c6ce400b801a004438f81fb00020da401982c500d2002c295847b022200c453281150b8e0dc44b5400b8002003401a800b0af2027a005c03500020044019808f007a25340008069058a00342db83d104a22fc45e6800a806b000400883690b5604c2018c47b0a560c440fe8059131a00c2019c73d03f6004401985850da6222401e8b4f0ed500ce0088001001a1c7c348800780b222643698889000d00c623d852b0b6e08bc64a82c707a200cc0914023807e296a00fc1a10bcd0046000877f008a0da47044001809e1d84000800d03f600442c386d5003e008c232876a803f007c39840238e3e067c06d4001801a07ec00f80110e3e00f4259802309ea00c4395819f0b0a0e7436a86d30c86197444488cb01322d34145800080630044011800d03f6) (ReplayFast.packedGroup 4 0x1a00bc007002b004401d848100d604dc07c81b10032032c01c8054801f07ec434840900da00ac3498069090602c4007400d9022008c006400780360044000801b007a13d4003801380261d32003c0110036001c2bf86d5105a00542cf822f065600ec13789a500b201ca00ac761000e006c0fd857f0daa1b4c44486db0faa17cc41684f5002200f42dc82090e1a149c3b58465031e1b041ce8447143e005c00a80e1016a29142a9401b8afe1b4c40886d5109620b436e869f0dbe17dc0fd877f069621441238bb70ed5001e00e80110002007401e84f5000e004e1cc8413002208242bf894312521b541218241105a19442ce8345002617ac33b862307ce0a1c02f40078e9a001c008803b006e2d0a003c007004200dc3b48011007615fc01786d30eba1d9c618875e800f00840fd8869116a1024117840f002201b401d80370066019c0248057000e010c03789b700360aec4f380ec8043007401e876b0ec2149423280210afd007607f876b0ec21dfc0fd801c806b00ec2408555062201aa005c519006a0112004c00b001101ce096800880af015c0044071958a0022037c119001101ae0b6800880d3024400440679b8e002200ac01503490196064800880b7130c004405197120022025c9150011010e02180088093074c004403b8352)) (q (ReplayFast.packedGroup 3 0x161c36988110daa20b43b98023000a095441040078efe000c003800d04f61d32006c05d0021002e001800709ea12cc0058025002a001a005c011009601ec07c805a800f1dfc3b585870da6204436e86df0bee1a7c36a882d10962edc56082bc800700a4008800b0002000c005803d09ea004a001c0110016001c000803d0076120401a855500d601344ce806504e6000a005c00d0afe1b54416800b008e0182005c00d09ea004c0068011000e002c45a822f004d002e00880070016018c13687c5045e011c4a1400d801e005c4eb8007096607ec2c38869003e1b4c20b8415048217f4006877e801f005c00889d7001e) (ReplayFast.packedGroup 2 0x4f000a004400080050022000c137802c800700440028001000e001401e80030022010406680090a5a0144038897f054a1e8a004c04104de11ec01d80091c05001e002801100020014008800308f600fc01d826f00a624f4035831901160f1a002c02903f6002c003877f0062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h11 h12 h32 h43 h44 h48 h52 h56 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u16 := (R u48 (R u32 (R u12 Z758 12) 32) 48)
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R u91 Z1405 91),(R Z2325 u125 125),Z3375⟩,⟨(R u70 Z676 70),(R (R u32 (R Z1612 u16 16) 32) u64 64),(R u121 Z2525 121),Z3710⟩,⟨(R Z973 u52 52),Z1833,Z2730,Z4032⟩,⟨(R u71 Z1150 71),(R u71 Z2003 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4165⟩⟩,⟨⟨(R u71 Z312 71),Z1466,(R u48 Z2345 48),Z3445⟩,⟨(R u65 Z824 65),Z1687,Z2579,Z3763⟩,⟨Z1011,Z1881,Z2761,Z4060⟩,⟨(R u57 Z1225 57),(R u121 Z2096 121),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u57 Z1225 57)⟩⟩,⟨⟨Z457,(R u32 Z1496 32),(R u48 (R u43 Z2387 43) 48),Z3563⟩,⟨(R Z868 u2 2),Z1730,Z2627,Z3824⟩,⟨(R Z1056 u69 69),(R u6 Z1921 6),(R Z2805 u120 120),Z4111⟩,⟨(R Z1293 u58 58),Z2150,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z1293 u58 58)⟩⟩,⟨⟨Z619,Z1534,(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3629⟩,⟨Z902,(R Z1769 u3 3),Z2687,Z3866⟩,⟨(R u70 Z1100 70),(R u7 Z1965 7),Z2850,(R (R Z4149 u56 56) u120 120)⟩,⟨(R (R u91 (R Z1371 u75 75) 91) u123 123),Z2276,Z3318,(R (R u91 (R Z1371 u75 75) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1428,Z2329,Z3382⟩,⟨(R u71 Z726 71),(R u1 Z1653 1),(R u121 Z2532 121),Z3718⟩,⟨Z981,Z1847,Z2738,Z4042⟩,⟨(R u71 Z1156 71),(R u48 Z2016 48),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u71 Z1156 71)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1478 u125 125),Z2361,Z3500⟩,⟨(R u65 Z834 65),Z1701,(R Z2588 u122 122),Z3778⟩,⟨Z1034,Z1889,(R Z2777 u56 56),Z4079⟩,⟨(R u121 Z1249 121),(R u121 Z2109 121),Z3198,(R u121 Z1249 121)⟩⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z1512,(R u43 Z2394 43),Z3569⟩,⟨Z878,(R Z1741 u66 66),Z2639,Z3835⟩,⟨(R u6 Z1073 6),(R u70 Z1935 70),Z2820,Z4117⟩,⟨Z1306,Z2161,Z3247,Z1306⟩⟩,⟨⟨(R Z628 u69 69),Z1549,(R u57 Z2496 57),Z3645⟩,⟨Z925,Z1784,(R Z2694 u120 120),Z3875⟩,⟨Z1110,(R u7 Z1973 7),(R Z2856 u120 120),Z4153⟩,⟨Z1375,(R Z2302 u61 61),Z3323,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R Z1451 u61 61),(R u48 Z2333 48),Z3390⟩,⟨(R (R (R (R Z790 u72 72) u76 76) u96 96) u112 112),(R u65 Z1673 65),(R (R Z2563 u52 52) u58 58),Z3733⟩,⟨Z994,Z1851,(R Z2748 u125 125),Z4046⟩,⟨(R u32 Z1174 32),(R (R (R Z2062 u72 72) u112 112) u120 120),Z3098,(R u32 Z1174 32)⟩⟩,⟨⟨(R Z417 u75 75),(R u32 Z1482 32),Z2372,Z3510⟩,⟨Z846,Z1710,(R Z2593 u122 122),Z3784⟩,⟨Z1041,(R Z1900 u69 69),Z2787,(R (R Z4086 u56 56) u120 120)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z2135,(R (R Z3206 u122 122) u125 125),(R u121 (R u91 Z1257 91) 121)⟩⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z1517,Z2424,Z3596⟩,⟨Z886,(R Z1745 u66 66),(R Z2645 u123 123),Z3854⟩,⟨Z1079,(R u70 Z1944 70),(R Z2829 u56 56),Z4121⟩,⟨(R Z1317 u122 122),(R Z2168 u122 122),(R (R Z3260 u123 123) u125 125),(R Z1317 u122 122)⟩⟩,⟨⟨(R u6 Z650 6),Z1575,(R u57 Z2503 57),Z3656⟩,⟨Z931,(R (R Z1798 u67 67) u107 107),(R Z2698 u120 120),Z3879⟩,⟨(R u7 Z1127 7),(R u71 Z1988 71),(R u57 Z2928 57),Z4157⟩,⟨(R u12 Z1389 12),Z2307,Z3333,(R u12 Z1389 12)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1457,(R u48 Z2340 48),Z3434⟩,⟨(R u1 Z802 1),(R u65 Z1681 65),Z2570,Z3758⟩,⟨Z1001,(R Z1874 u5 5),Z2753,Z4056⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),(R u57 Z2070 57),(R (R Z3102 u122 122) u123 123),(R (R (R Z1214 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z440,Z1488,(R Z2381 u112 112),Z3531⟩,⟨Z856,Z1722,(R (R Z2618 u52 52) u59 59),Z3801⟩,⟨(R Z1051 u69 69),(R u6 Z1912 6),(R Z2800 u120 120),Z4106⟩,⟨Z1269,(R (R Z2143 u44 44) u58 58),Z3211,Z1269⟩⟩,⟨⟨Z612,(R Z1529 u96 96),(R (R Z2433 u107 107) u112 112),Z3617⟩,⟨(R Z895 u66 66),Z1752,Z2677,Z3861⟩,⟨(R u70 Z1093 70),(R u70 Z1950 70),Z2845,Z4138⟩,⟨(R Z1321 u122 122),Z2263,(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z1321 u122 122)⟩⟩,⟨⟨(R u70 Z667 70),(R Z1584 u96 96),(R u121 Z2516 121),Z3689⟩,⟨(R u91 Z939 91),(R (R Z1823 u44 44) u52 52),(R Z2721 u61 61),Z3883⟩,⟨(R u71 Z1142 71),(R u71 Z1997 71),(R u121 Z2944 121),Z4161⟩,⟨(R u32 Z1393 32),Z2315,Z3341,(R u32 Z1393 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u91 Z1410 91),(R Z2326 u125 125),Z3376⟩,⟨(R u70 Z677 70),(R (R u32 (R Z1613 u16 16) 32) u64 64),(R u121 Z2528 121),Z3712⟩,⟨(R Z975 u52 52),Z1837,Z2732,Z4036⟩,⟨(R u71 Z1152 71),(R u71 Z2004 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4166⟩⟩,⟨⟨(R u71 Z313 71),Z1468,Z2346,Z3446⟩,⟨(R u65 Z828 65),Z1693,Z2580,Z3774⟩,⟨Z1013,Z1883,Z2762,Z4061⟩,⟨(R u57 Z1234 57),(R u121 Z2098 121),(R (R Z3182 u61 61) u64 64),(R u57 Z1234 57)⟩⟩,⟨⟨Z466,(R u32 Z1497 32),(R u48 (R u43 Z2388 43) 48),Z3564⟩,⟨Z873,Z1731,Z2630,Z3825⟩,⟨Z1057,(R u6 Z1923 6),Z2806,Z4112⟩,⟨(R Z1294 u58 58),Z2154,(R (R Z3236 u59 59) u64 64),(R Z1294 u58 58)⟩⟩,⟨⟨Z622,(R u32 Z1536 32),Z2488,Z3632⟩,⟨Z905,Z1773,Z2688,Z3868⟩,⟨(R u70 Z1102 70),(R u7 Z1967 7),(R Z2853 u120 120),Z4150⟩,⟨(R (R u91 (R Z1372 u75 75) 91) u123 123),(R Z2297 u61 61),Z3319,(R (R u91 (R Z1372 u75 75) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z1434,(R u48 Z2330 48),Z3384⟩,⟨(R u71 Z727 71),(R u1 Z1656 1),Z2537,Z3719⟩,⟨Z985,Z1848,Z2739,Z4043⟩,⟨Z1158,(R u48 Z2022 48),Z3095,Z1158⟩⟩,⟨⟨(R u65 Z403 65),(R Z1479 u125 125),Z2362,Z3501⟩,⟨(R u65 Z837 65),Z1704,(R Z2589 u122 122),Z3780⟩,⟨Z1035,Z1890,Z2784,Z4083⟩,⟨(R u121 Z1251 121),(R Z2112 u107 107),Z3199,(R u121 Z1251 121)⟩⟩,⟨⟨(R (R (R u12 Z553 12) u16 16) u44 44),Z1513,Z2396,Z3570⟩,⟨Z880,(R Z1742 u66 66),(R Z2641 u123 123),Z3837⟩,⟨(R u6 Z1074 6),(R u70 Z1938 70),Z2821,Z4118⟩,⟨Z1307,(R Z2164 u122 122),Z3257,Z1307⟩⟩,⟨⟨(R Z631 u69 69),(R u91 Z1571 91),(R u57 Z2497 57),Z3651⟩,⟨(R u91 Z926 91),(R (R Z1794 u67 67) u107 107),(R Z2695 u120 120),Z3876⟩,⟨(R u7 Z1118 7),(R u7 Z1976 7),(R Z2857 u120 120),(R (R Z4154 u56 56) u120 120)⟩,⟨(R u32 Z1386 32),Z2303,Z3327,(R u32 Z1386 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1453 u61 61),Z2335,Z3412⟩,⟨(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112),(R u65 Z1675 65),(R (R Z2565 u52 52) u58 58),Z3735⟩,⟨Z995,Z1852,(R Z2750 u125 125),Z4049⟩,⟨(R (R Z1186 u8 8) u56 56),(R (R (R Z2063 u72 72) u112 112) u120 120),(R (R Z3099 u122 122) u123 123),(R (R Z1186 u8 8) u56 56)⟩⟩,⟨⟨Z421,(R u32 Z1483 32),Z2374,Z3512⟩,⟨Z847,(R Z1715 u2 2),Z2594,Z3786⟩,⟨Z1043,(R Z1901 u69 69),Z2788,Z4087⟩,⟨(R u121 (R u91 Z1258 91) 121),(R (R Z2138 u44 44) u58 58),(R (R Z3207 u122 122) u125 125),(R u121 (R u91 Z1258 91) 121)⟩⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z1525,(R (R Z2429 u107 107) u112 112),Z3613⟩,⟨Z889,Z1746,(R Z2646 u123 123),Z3858⟩,⟨(R u70 Z1086 70),(R u70 Z1946 70),(R Z2830 u56 56),Z4122⟩,⟨(R Z1318 u122 122),(R Z2169 u122 122),(R Z3261 u125 125),(R Z1318 u122 122)⟩⟩,⟨⟨(R u6 Z651 6),Z1576,(R u57 Z2505 57),Z3661⟩,⟨(R u91 Z933 91),Z1799,(R Z2699 u120 120),Z3880⟩,⟨(R u7 Z1129 7),(R u71 Z1991 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z4158 u56 56) u120 120)⟩,⟨Z1390,Z2309,Z3335,Z1390⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1460,(R u48 Z2341 48),Z3437⟩,⟨(R u1 Z806 1),(R u65 Z1682 65),Z2571,Z3759⟩,⟨Z1002,(R Z1875 u5 5),Z2758,Z4057⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),(R u57 Z2072 57),Z3158,(R (R (R Z1215 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R (R Z446 u2 2) u9 9),(R u32 Z1492 32),Z2382,Z3547⟩,⟨Z858,Z1724,(R (R Z2619 u52 52) u59 59),Z3803⟩,⟨(R Z1053 u69 69),(R u6 Z1914 6),(R Z2801 u120 120),Z4108⟩,⟨Z1274,Z2145,Z3231,Z1274⟩⟩,⟨⟨Z613,(R Z1530 u96 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3619⟩,⟨(R Z896 u66 66),(R u43 Z1754 43),Z2681,Z3862⟩,⟨(R u70 Z1095 70),(R u70 Z1951 70),Z2846,Z4139⟩,⟨(R u91 Z1350 91),(R (R (R Z2271 u76 76) u107 107) u112 112),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u91 Z1350 91)⟩⟩,⟨⟨(R u70 Z668 70),(R u32 Z1588 32),(R u121 Z2519 121),Z3696⟩,⟨(R u91 Z942 91),(R (R Z1824 u44 44) u52 52),(R Z2722 u61 61),Z3884⟩,⟨(R u71 Z1144 71),(R u71 Z1999 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u32 (R u12 Z1394 12) 32),Z2317,Z3352,(R u32 (R u12 Z1394 12) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1416,(R Z2327 u125 125),Z3378⟩,⟨(R u70 Z679 70),(R u1 Z1644 1),(R u121 Z2529 121),Z3713⟩,⟨(R Z976 u52 52),Z1839,Z2733,Z4037⟩,⟨(R u71 Z1153 71),Z2005,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4167⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1476 u125 125),Z2348,Z3486⟩,⟨(R u65 Z830 65),Z1696,Z2583,Z3775⟩,⟨Z1022,Z1884,Z2770,Z4062⟩,⟨(R (R Z1237 u9 9) u27 27),(R u121 Z2100 121),(R (R Z3183 u58 58) u61 61),(R (R Z1237 u9 9) u27 27)⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1499,(R u48 Z2390 48),Z3566⟩,⟨Z875,Z1733,Z2633,Z3830⟩,⟨(R u6 Z1069 6),(R u6 Z1924 6),Z2817,Z4114⟩,⟨(R Z1295 u58 58),Z2156,Z3245,(R Z1295 u58 58)⟩⟩,⟨⟨Z625,(R u32 Z1538 32),(R u57 Z2490 57),Z3641⟩,⟨(R (R Z919 u3 3) u27 27),Z1775,Z2689,Z3873⟩,⟨(R u70 Z1103 70),(R u7 Z1968 7),(R Z2854 u120 120),Z4151⟩,⟨(R (R u91 (R Z1373 u75 75) 91) u123 123),(R Z2299 u61 61),Z3320,(R (R u91 (R Z1373 u75 75) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1439,(R u48 Z2331 48),Z3385⟩,⟨(R u71 Z732 71),Z1661,Z2541,Z3721⟩,⟨Z986,Z1849,Z2745,(R (R Z4044 u56 56) u120 120)⟩,⟨Z1163,(R (R Z2034 u8 8) u56 56),Z3096,Z1163⟩⟩,⟨⟨(R u65 Z411 65),(R Z1480 u125 125),Z2363,Z3505⟩,⟨Z840,Z1705,(R Z2591 u122 122),Z3782⟩,⟨Z1037,Z1892,Z2785,Z4084⟩,⟨(R u121 Z1252 121),Z2117,Z3200,(R u121 Z1252 121)⟩⟩,⟨⟨Z580,Z1514,(R u43 Z2399 43),Z3591⟩,⟨Z882,(R Z1743 u66 66),(R Z2642 u123 123),Z3840⟩,⟨(R u6 Z1076 6),(R u70 Z1940 70),Z2823,(R (R Z4119 u56 56) u120 120)⟩,⟨Z1309,(R Z2166 u122 122),(R (R Z3258 u123 123) u125 125),Z1309⟩⟩,⟨⟨Z633,(R u91 Z1572 91),(R u57 Z2499 57),Z3652⟩,⟨Z928,(R (R Z1796 u67 67) u107 107),(R Z2696 u120 120),Z3877⟩,⟨(R u7 Z1120 7),(R u7 Z1977 7),(R u57 Z2926 57),Z4155⟩,⟨(R u32 (R u12 Z1387 12) 32),Z2304,Z3328,(R u32 (R u12 Z1387 12) 32)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1455,Z2337,Z3417⟩,⟨Z792,(R u65 Z1676 65),(R (R Z2567 u52 52) u58 58),Z3737⟩,⟨Z998,Z1860,(R Z2751 u125 125),Z4052⟩,⟨Z1190,Z2064,(R (R Z3100 u122 122) u123 123),Z1190⟩⟩,⟨⟨(R u12 Z433 12),(R u32 Z1485 32),(R Z2377 u112 112),Z3514⟩,⟨Z849,(R Z1716 u2 2),(R (R Z2615 u52 52) u59 59),Z3787⟩,⟨Z1045,(R Z1903 u69 69),Z2796,Z4088⟩,⟨(R u121 Z1260 121),(R (R Z2140 u44 44) u58 58),(R Z3208 u125 125),(R u121 Z1260 121)⟩⟩,⟨⟨Z609,Z1526,(R (R Z2430 u107 107) u112 112),Z3615⟩,⟨(R Z892 u66 66),(R u43 Z1748 43),Z2675,Z3859⟩,⟨(R u70 Z1089 70),(R u70 Z1947 70),Z2843,Z4134⟩,⟨(R Z1319 u122 122),(R u43 Z2181 43),(R (R Z3263 u123 123) u125 125),(R Z1319 u122 122)⟩⟩,⟨⟨(R u6 Z653 6),(R u91 Z1578 91),(R u57 Z2506 57),Z3663⟩,⟨(R u91 Z935 91),Z1800,Z2700,Z3881⟩,⟨(R u7 Z1130 7),(R u71 Z1993 71),(R u121 Z2942 121),Z4159⟩,⟨(R u12 Z1391 12),Z2311,Z3337,(R u12 Z1391 12)⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z1462,(R u48 Z2342 48),Z3441⟩,⟨Z814,(R u65 Z1684 65),Z2573,Z3760⟩,⟨Z1003,(R Z1876 u5 5),Z2759,Z4058⟩,⟨Z1216,(R u57 (R u43 Z2076 43) 57),(R (R (R Z3179 u58 58) u61 61) u64 64),Z1216⟩⟩,⟨⟨Z453,(R u32 Z1493 32),(R u48 (R u43 Z2383 43) 48),Z3550⟩,⟨Z860,Z1725,Z2621,Z3817⟩,⟨(R Z1054 u69 69),(R u6 Z1915 6),(R Z2802 u120 120),(R (R Z4109 u56 56) u120 120)⟩,⟨(R Z1291 u58 58),Z2147,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z1291 u58 58)⟩⟩,⟨⟨Z616,(R Z1531 u96 96),(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3620⟩,⟨(R Z897 u66 66),(R u43 Z1760 43),Z2682,Z3863⟩,⟨(R u70 Z1097 70),Z1952,Z2847,Z4147⟩,⟨(R u91 Z1353 91),(R (R (R Z2272 u76 76) u107 107) u112 112),(R (R (R Z3316 u96 96) u112 112) u120 120),(R u91 Z1353 91)⟩⟩,⟨⟨(R u70 Z673 70),(R (R u32 Z1609 32) u64 64),(R u121 Z2522 121),Z3707⟩,⟨(R Z947 u67 67),Z1827,(R Z2726 u61 61),Z3885⟩,⟨(R u71 Z1146 71),(R u71 Z2000 71),Z3052,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u12 Z1395 12),Z2320,Z3372,(R u12 Z1395 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z1427 u76 76) u96 96),(R Z2328 u125 125),Z3380⟩,⟨Z682,(R u1 Z1647 1),(R u121 Z2531 121),Z3716⟩,⟨(R Z977 u52 52),Z1846,Z2736,Z4041⟩,⟨(R u71 Z1155 71),Z2011,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R u71 Z1155 71)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1477 u125 125),Z2360,Z3488⟩,⟨(R u65 Z832 65),Z1698,Z2586,Z3776⟩,⟨Z1032,Z1886,Z2771,Z4078⟩,⟨(R u121 (R u91 Z1246 91) 121),(R u121 Z2107 121),(R (R Z3184 u58 58) u64 64),(R u121 (R u91 Z1246 91) 121)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1500,(R u43 Z2393 43),Z3568⟩,⟨Z876,Z1736,Z2636,Z3833⟩,⟨(R u6 Z1071 6),(R u6 Z1925 6),Z2819,Z4116⟩,⟨Z1301,Z2158,Z3246,Z1301⟩⟩,⟨⟨(R Z627 u69 69),(R u32 Z1543 32),(R u57 Z2493 57),Z3644⟩,⟨(R (R Z924 u3 3) u27 27),Z1778,Z2693,Z3874⟩,⟨Z1105,(R u7 Z1971 7),(R Z2855 u120 120),Z4152⟩,⟨(R (R u91 (R Z1374 u75 75) 91) u123 123),(R Z2301 u61 61),Z3321,(R (R u91 (R Z1374 u75 75) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R Z1450 u61 61),(R u48 Z2332 48),Z3388⟩,⟨(R Z735 u75 75),(R u65 Z1670 65),(R (R Z2562 u52 52) u58 58),Z3724⟩,⟨Z992,Z1850,(R Z2747 u125 125),Z4045⟩,⟨(R u32 Z1168 32),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3097,(R u32 Z1168 32)⟩⟩,⟨⟨(R u65 Z412 65),Z1481,Z2365,Z3508⟩,⟨Z845,Z1707,(R Z2592 u122 122),Z3783⟩,⟨Z1039,Z1895,Z2786,Z4085⟩,⟨(R u121 (R u91 Z1255 91) 121),Z2126,(R (R Z3205 u122 122) u125 125),(R u121 (R u91 Z1255 91) 121)⟩⟩,⟨⟨Z590,Z1516,Z2422,Z3593⟩,⟨Z884,(R Z1744 u66 66),(R Z2644 u123 123),Z3841⟩,⟨(R u6 Z1077 6),(R u70 Z1941 70),Z2824,Z4120⟩,⟨Z1312,(R Z2167 u122 122),(R (R Z3259 u123 123) u125 125),Z1312⟩⟩,⟨⟨(R u6 Z642 6),(R u91 Z1573 91),(R u57 Z2502 57),Z3654⟩,⟨(R u91 Z929 91),(R (R Z1797 u67 67) u107 107),Z2697,Z3878⟩,⟨(R u7 Z1126 7),(R u7 Z1978 7),(R u57 Z2927 57),Z4156⟩,⟨(R u32 Z1388 32),Z2306,Z3331,(R u32 Z1388 32)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1456,Z2339,Z3432⟩,⟨(R u1 Z795 1),(R u65 Z1679 65),Z2568,Z3756⟩,⟨Z999,Z1869,(R Z2752 u125 125),Z4054⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R u57 (R u43 Z2067 43) 57),(R (R Z3101 u122 122) u123 123),(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u12 Z437 12),Z1486,(R Z2379 u112 112),Z3528⟩,⟨Z854,Z1721,(R (R Z2616 u52 52) u59 59),Z3789⟩,⟨Z1048,Z1905,Z2797,Z4089⟩,⟨(R u121 Z1261 121),(R (R Z2141 u44 44) u58 58),(R (R Z3209 u122 122) u125 125),(R u121 Z1261 121)⟩⟩,⟨⟨Z610,(R Z1528 u96 96),(R (R Z2431 u107 107) u112 112),Z3616⟩,⟨(R Z894 u66 66),(R u43 Z1751 43),Z2676,Z3860⟩,⟨(R u70 Z1091 70),(R u70 Z1949 70),Z2844,(R (R Z4136 u56 56) u120 120)⟩,⟨(R Z1320 u122 122),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3291,(R Z1320 u122 122)⟩⟩,⟨⟨(R u70 Z664 70),(R u91 Z1579 91),Z2511,Z3670⟩,⟨Z937,Z1806,Z2703,Z3882⟩,⟨(R u71 Z1139 71),(R u71 Z1994 71),(R u121 Z2943 121),Z4160⟩,⟨(R u32 (R u12 Z1392 12) 32),Z2313,Z3339,(R u32 (R u12 Z1392 12) 32)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1465,(R u48 Z2343 48),Z3443⟩,⟨(R u65 Z821 65),(R u65 Z1685 65),Z2577,Z3762⟩,⟨Z1004,Z1880,Z2760,(R (R Z4059 u56 56) u120 120)⟩,⟨(R u57 Z1223 57),(R u57 (R u43 Z2078 43) 57),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u57 Z1223 57)⟩⟩,⟨⟨Z454,(R u32 Z1494 32),(R u48 Z2385 48),Z3559⟩,⟨Z863,Z1727,Z2624,Z3823⟩,⟨(R Z1055 u69 69),(R u6 Z1920 6),(R Z2803 u120 120),Z4110⟩,⟨(R Z1292 u58 58),Z2148,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z1292 u58 58)⟩⟩,⟨⟨Z618,(R Z1533 u96 96),(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64),Z3623⟩,⟨Z898,(R u43 Z1763 43),Z2683,Z3864⟩,⟨(R u70 Z1099 70),Z1958,Z2849,Z4148⟩,⟨(R (R u91 Z1370 91) u123 123),(R (R (R Z2274 u76 76) u107 107) u112 112),Z3317,(R (R u91 Z1370 91) u123 123)⟩⟩,⟨⟨(R u70 Z674 70),(R (R u32 (R Z1610 u16 16) 32) u64 64),(R u121 Z2523 121),Z3708⟩,⟨Z951,Z1828,Z2729,Z3886⟩,⟨(R u71 Z1148 71),(R u71 Z2002 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u91 Z1403 91),(R Z2323 u125 125),Z3373,(R u91 Z1403 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
