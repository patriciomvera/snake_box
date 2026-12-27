import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2476952 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408193) (lf 286725) (lf 286725)) (lf 125906229436579) (lf 8412670172896167501956) (lf 15638012073)) (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (lf 15906218155) (lf 6376005711) (lf 1957999)) (node (node (lf 2080563219) (lf 12080701492) (lf 2080563219) (lf 2080563219)) (lf 101716973625493) (lf 120960574849172) (lf 1144052860663447770)) (node (node (lf 2214846491) (lf 125355600674856) (lf 2214846491) (lf 2214846491)) (lf 8523358271) (lf 1576329145188204574) (lf 3260687))) (node (node (node (lf 73733) (lf 3342667) (lf 73733) (lf 73733)) (lf 11745435815) (lf 12101424440460528091144) (lf 13355938164705535279146)) (node (node (lf 1319057) (lf 3539325) (lf 1319057) (lf 1319057)) (lf 4228243495) (lf 16040845519) (lf 16040943791)) (node (node (lf 10330573015638421454856) (lf 16644104312) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 101716973658265) (lf 52233044189211) (lf 1720444884563640414)) (node (node (lf 12819095703) (lf 109964048269376) (lf 12819095703) (lf 12819095703)) (lf 1441187619047702576) (lf 14967087265) (lf 3195163))) (node (node (node (lf 40134926082057) (lf 3277151) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289445) (lf 12175256455500821782594) (lf 59930565189709)) (node (node (lf 12013723795) (lf 10201636888) (lf 12013723795) (lf 12013723795)) (lf 35737416605737) (lf 5704933395) (lf 132507192107217)) (node (node (lf 6107127827) (lf 14228267092) (lf 6107127827) (lf 6107127827)) (lf 172627486654490) (lf 9224371956382669815962) (lf 2072825)) (node (node (lf 12953329817) (lf 139651399532616) (lf 12953329817) (lf 12953329817)) (lf 13356277955) (lf 59930162274341) (lf 3309863))) (node (node (node (lf 1679505) (lf 3211631) (lf 1679505) (lf 1679505)) (lf 129204361715875) (lf 6241787981) (lf 139104127639781)) (node (node (lf 86321931657363) (lf 15704563818) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827363070096) (lf 51132995624981) (lf 991351)) (node (node (lf 6241394717) (lf 98966247473176) (lf 6241394717) (lf 6241394717)) (lf 68723570810925) (lf 139103053766869) (lf 3416479)) (node (node (lf 1351717) (lf 136354743648356) (lf 1351717) (lf 1351717)) (lf 97926681079912863791333380) (lf 15637995687) (lf 3391797)))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 13490512067) (lf 136905372803241)) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (lf 12684992677) (lf 6375989319) (lf 69826572574799)) (node (node (lf 10671562903) (lf 13422878792) (lf 10671562903) (lf 10671562903)) (lf 828761849185206420) (lf 14966907031) (lf 208915598770236)) (node (node (lf 2080595991) (lf 138549740404776) (lf 2080595991) (lf 2080595991)) (lf 516127) (lf 1827023) (lf 3522835))) (node (node (node (lf 1122437) (lf 3342673) (lf 1122437) (lf 1122437)) (lf 26940786663461) (lf 114912455614661) (lf 131407411765419)) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 62127843434569) (lf 17114718383)) (node (node (lf 101715631349911) (lf 17046757502) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184553) (lf 52232909905995) (lf 14093884494345342271550)) (node (node (lf 1318945) (lf 128655746220096) (lf 1318945) (lf 1318945)) (lf 12953559225) (lf 1810593) (lf 3522847))) (node (node (node (lf 7379382255801213173892) (lf 3309923) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560081976655523119240) (lf 129206375243971) (lf 68727060930661)) (node (node (lf 15944596496403) (lf 12080685108) (lf 15944596496403) (lf 15944596496403)) (lf 91882494582086001678942224) (lf 14698586323) (lf 16175177937)) (node (node (lf 120407060603027) (lf 15302008932) (lf 120407060603027) (lf 120407060603027)) (lf 4362575901) (lf 51133398294557) (lf 2040049)) (node (node (lf 2885984291) (lf 131955623329876) (lf 2885984291) (lf 2885984291)) (lf 14161633475) (lf 1603340847750348836) (lf 3457321))) (node (node (node (lf 1679517) (lf 3375473) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 14027432139) (lf 139104127639725)) (node (node (lf 117108525670547) (lf 16644087928) (lf 117108525670547) (lf 117108525670547)) (lf 33538661720085) (lf 12544200349672429731908) (lf 25233924214)) (node (node (lf 85837127663781805736280084) (lf 119856968712216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472885) (lf 14832804045) (lf 3547567)) (node (node (lf 29140078370853) (lf 136355146301546) (lf 29140078370853) (lf 29140078370853)) (lf 125907571876035) (lf 15570878630) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 1646791) (lf 1925227)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 14027448519) (lf 13503521126143666798638)) (node (node (lf 18143619768341) (lf 14630838362) (lf 18143619768341) (lf 18143619768341)) (lf 170432221659174) (lf 14899789974) (lf 16980599021)) (node (node (lf 6375858207) (lf 116560312827956) (lf 6375858207) (lf 6375858207)) (lf 8523341871) (lf 14967070927) (lf 3227927))) (node (node (node (lf 73735) (lf 3473749) (lf 73735) (lf 73735)) (lf 1333091880732508168) (lf 8560226109437932765320) (lf 1126029664986939562)) (node (node (lf 5570224147) (lf 57349) (lf 5570224147) (lf 5570224147)) (lf 16040452267) (lf 14027448525) (lf 62129856946225)) (node (node (lf 828746454143238280) (lf 11275477032) (lf 828746454143238280) (lf 828746454143238280)) (lf 1116998273120764072) (lf 12765570287955625000986) (lf 17114833137)) (node (node (lf 10625612834976808796176) (lf 139650862661696) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 7121298999747529801888) (lf 6778806307) (lf 3178789))) (node (node (node (lf 630801) (lf 3457381) (lf 630801) (lf 630801)) (lf 1400875) (lf 129207314768067) (lf 68727060930605)) (node (node (lf 46732801122323) (lf 13422862408) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 1728707) (lf 974931)) (node (node (lf 119857371898002) (lf 16107315312) (lf 119857371898002) (lf 119857371898002)) (lf 8389107765) (lf 68725718556701) (lf 3162371)) (node (node (lf 6644129827) (lf 125358956118106) (lf 6644129827) (lf 6644129827)) (lf 55530236715075) (lf 130307497435301) (lf 3195179))) (node (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (lf 4094042157) (lf 14027432133) (lf 139104127590605)) (node (node (lf 117110136316053) (lf 17046741118) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136010772) (lf 12544200349672429617172) (lf 16712016057)) (node (node (lf 14832345243) (lf 136349643374616) (lf 14832345243) (lf 14832345243)) (lf 864795044384964764) (lf 16980353181) (lf 3195149)) (node (node (lf 88253503491431971867082756) (lf 138554572243056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 117111747322053) (lf 16712016101) (lf 3473719)))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (lf 3154452519) (lf 48933703852101) (lf 59930564976683)) (node (node (lf 270353) (lf 3416479) (lf 270353) (lf 270353)) (lf 7449485359) (lf 14966972619) (lf 16175194319)) (node (node (lf 48930482233365) (lf 15704580202) (lf 48930482233365) (lf 48930482233365)) (lf 1396180759831953430) (lf 66526426865689) (lf 16980484285)) (node (node (lf 12819112095) (lf 131953475846196) (lf 12819112095) (lf 12819112095)) (lf 139650863194270) (lf 17114587343) (lf 3424537))) (node (node (node (lf 1122439) (lf 3195229) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 1663051) (lf 68727060930667)) (node (node (lf 10403094675) (lf 1187845) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 8855378520966094717072) (lf 13577312605488510795824)) (node (node (lf 1946378259) (lf 12886089792) (lf 1946378259) (lf 1946378259)) (lf 172627486801962) (lf 8191345281055680184474) (lf 2089201)) (node (node (lf 12953329823) (lf 128656283091016) (lf 12953329823) (lf 12953329823)) (lf 6644342851) (lf 1876069) (lf 3326245))) (node (node (node (lf 630829) (lf 3391851) (lf 630829) (lf 630829)) (lf 10994736874783114616866) (lf 1679437) (lf 110016824868412175078228012)) (node (node (lf 46732801187861) (lf 14630821978) (lf 46732801187861) (lf 46732801187861)) (lf 7084346957107568115856) (lf 1744981) (lf 2056371)) (node (node (lf 4093878299) (lf 16912621692) (lf 4093878299) (lf 4093878299)) (lf 35738221977629) (lf 14832853197) (lf 3227907)) (node (node (lf 11476983971) (lf 138553095848026) (lf 11476983971) (lf 11476983971)) (lf 55530505183301) (lf 129757741613220) (lf 3178801))) (node (node (node (lf 385055) (lf 3424627) (lf 385055) (lf 385055)) (lf 7315365933) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 7822230220957683957892) (lf 10201653272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996995733) (lf 990909030104334484) (lf 16980599003)) (node (node (lf 14832345237) (lf 105564391079976) (lf 14832345237) (lf 14832345237)) (lf 4362592303) (lf 1826911) (lf 3326221)) (node (node (lf 99517145063587) (lf 139654889193596) (lf 99517145063587) (lf 99517145063587)) (lf 7822338331541218279556) (lf 16175145161) (lf 3440955))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 548869) (lf 548869)) (lf 99517413531813) (lf 1630279) (lf 136904835899593)) (node (node (lf 1433745) (lf 3375481) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 7449747535) (lf 69826572574827)) (node (node (lf 10256524826167014998022) (lf 12885426183) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103915996881045) (lf 14967005383) (lf 2072701)) (node (node (lf 2214846487) (lf 128654135607336) (lf 2214846487) (lf 2214846487)) (lf 69823350956079) (lf 1827035) (lf 3293455))) (node (node (node (lf 172037) (lf 3178833) (lf 172037) (lf 172037)) (lf 11745419427) (lf 12101460469257547055112) (lf 138004750246123)) (node (node (lf 1450129) (lf 3359103) (lf 1450129) (lf 1450129)) (lf 7449468967) (lf 8781650092566125297862) (lf 140203773485263)) (node (node (lf 10330573015638421438472) (lf 16912449543) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 136901614280873) (lf 51133398278219) (lf 1720444884563640382)) (node (node (lf 14966579351) (lf 116561118134336) (lf 14966579351) (lf 14966579351)) (lf 1441187619047702560) (lf 1827025) (lf 3244315))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447385737) (lf 12175328513094859710530) (lf 59930565189677)) (node (node (lf 12013756563) (lf 11274616837) (lf 12013756563) (lf 12013756563)) (lf 62125695672361) (lf 6107586627) (lf 16175194345)) (node (node (lf 10404368998033204142098) (lf 14630469649) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 1810525) (lf 2072817)) (node (node (lf 7084274890716363292816) (lf 119860995244116) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 13624713411) (lf 1603340847750594628) (lf 3375401))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (lf 95669055742114) (lf 6241755205) (lf 130307900350669)) (node (node (lf 99516071190675) (lf 16107044869) (lf 99516071190675) (lf 99516071190675)) (lf 12148170915) (lf 46734814781461) (lf 1040503)) (node (node (lf 4093878293) (lf 105563317338136) (lf 4093878293) (lf 4093878293)) (lf 68723570810909) (lf 121510733455517) (lf 3449251)) (node (node (lf 29139809902627) (lf 138553766936676) (lf 29139809902627) (lf 29139809902627)) (lf 97926681115943859833552900) (lf 16040648871) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3457347) (lf 1204357) (lf 1204357)) (lf 6641602578041397330052) (lf 13490512067) (lf 132506789159081)) (node (node (lf 1695879) (lf 3473785) (lf 1695879) (lf 1695879)) (lf 15906218149) (lf 7449731143) (lf 69826572574767)) (node (node (lf 10671546515) (lf 14227767303) (lf 10671546515) (lf 10671546515)) (lf 846776247694688404) (lf 14899888326) (lf 208915598639164)) (node (node (lf 4228112411) (lf 139649252048936) (lf 4228112411) (lf 4228112411)) (lf 1040447) (lf 2089183) (lf 3227925))) (node (node (node (lf 1220741) (lf 3375445) (lf 1220741) (lf 1220741)) (lf 26940786647049) (lf 128106595147973) (lf 1126030764565946570)) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 62127843418185) (lf 9372026984762365821102)) (node (node (lf 101715094462601) (lf 10200743953) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184537) (lf 52232909905947) (lf 14093884494345342271550)) (node (node (lf 35736342749209) (lf 131954281152576) (lf 35736342749209) (lf 35736342749209)) (lf 12953559201) (lf 122060556337312) (lf 3178785))) (node (node (node (lf 7379454313395251101828) (lf 3375461) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118005452542083208) (lf 129207314784459) (lf 62129722662989)) (node (node (lf 29138736029715) (lf 12885426181) (lf 29138736029715) (lf 29138736029715)) (lf 91882494649641645491191824) (lf 14295916739) (lf 16175177905)) (node (node (lf 120407194820755) (lf 15704342545) (lf 120407194820755) (lf 120407194820755)) (lf 8389140541) (lf 68725718605901) (lf 2040001)) (node (node (lf 6644080675) (lf 136353669906516) (lf 6644080675) (lf 6644080675)) (lf 945866985711370435) (lf 130307766132933) (lf 3506473))) (node (node (node (lf 1679533) (lf 3408241) (lf 1679533) (lf 1679533)) (lf 4094009387) (lf 13758980293) (lf 139104396091621)) (node (node (lf 117110136283283) (lf 16912449541) (lf 117110136283283) (lf 117110136283283)) (lf 169328817643556) (lf 12544200349672429731860) (lf 206716307161176)) (node (node (lf 10805813403) (lf 125354526933016) (lf 10805813403) (lf 10805813403)) (lf 139101174472861) (lf 16980353237) (lf 3383707)) (node (node (lf 55528357437477) (lf 138554169589866) (lf 55528357437477) (lf 55528357437477)) (lf 117111747289283) (lf 130857454583974) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (lf 8412526040113757855876) (lf 1630403) (lf 61030211084331)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 14966989007) (lf 13503584176538449985582)) (node (node (lf 48929945346069) (lf 15301640199) (lf 48929945346069) (lf 48929945346069)) (lf 170432221659158) (lf 122059885166742) (lf 16980599005)) (node (node (lf 86441664369572614550798358) (lf 119858847760436) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341855) (lf 17114587355) (lf 3277079))) (node (node (node (lf 188423) (lf 3490133) (lf 188423) (lf 188423)) (lf 1333091880732491784) (lf 1044945627757707400) (lf 1126030764498567338)) (node (node (lf 5570256915) (lf 1105925) (lf 5570256915) (lf 5570256915)) (lf 12819226791) (lf 132505178595529) (lf 62129856716849)) (node (node (lf 828750302635278472) (lf 12080021521) (lf 828750302635278472) (lf 828750302635278472)) (lf 1116998273120764056) (lf 12765561280206010400794) (lf 2089213)) (node (node (lf 106113677910173) (lf 116561655005256) (lf 106113677910173) (lf 106113677910173)) (lf 1597507) (lf 7181459523) (lf 3195173))) (node (node (node (lf 237573) (lf 3506533) (lf 237573) (lf 237573)) (lf 7181017131) (lf 981897982156300482) (lf 68726792429645)) (node (node (lf 29139004497941) (lf 14227767301) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 1728659) (lf 811091)) (node (node (lf 1286173) (lf 16643981329) (lf 1286173) (lf 1286173)) (lf 8389107757) (lf 12839352759550854397980) (lf 3187075)) (node (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 55530505150531) (lf 129757943210180) (lf 3244331))) (node (node (node (lf 647185) (lf 3539313) (lf 647185) (lf 647185)) (lf 7315267629) (lf 15906513101) (lf 139104127590573)) (node (node (lf 117110136348821) (lf 1187847) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136010772) (lf 121510330785941) (lf 16712007864)) (node (node (lf 10805813397) (lf 138548666662936) (lf 10805813397) (lf 10805813397)) (lf 1135012671898615964) (lf 139103053717709) (lf 3244301)) (node (node (lf 88255274378863047984037892) (lf 139654083887216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125907840344261) (lf 15638241481) (lf 3522871)))) (node (node (node (node (lf 1597603) (lf 3490121) (lf 1597603) (lf 1597603)) (lf 10846892702916925472774) (lf 44535120437257) (lf 61030076801067)) (node (node (lf 401425) (lf 3441021) (lf 401425) (lf 401425)) (lf 3154468903) (lf 16040714443) (lf 16175194287)) (node (node (lf 10330320810210796666888) (lf 16107044871) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115288703145) (lf 66526426767385) (lf 1139548160517701820)) (node (node (lf 10671579287) (lf 136351522422836) (lf 10671579287) (lf 10671579287)) (lf 139650795946142) (lf 17114587295) (lf 3473689))) (node (node (node (lf 1237127) (lf 3277149) (lf 1237127) (lf 1237127)) (lf 128104984289447) (lf 58829979623499) (lf 62129722712141)) (node (node (lf 12013707411) (lf 1089553) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 1728595) (lf 1657386792661942320)) (node (node (lf 50029725442067) (lf 13422362641) (lf 50029725442067) (lf 50029725442067)) (lf 172627486801946) (lf 9224371956933029675162) (lf 17114734785)) (node (node (lf 106113677893785) (lf 131954818023496) (lf 106113677893785) (lf 106113677893785)) (lf 6644359235) (lf 59930162520133) (lf 3162407))) (node (node (node (lf 9887797121271134814212) (lf 3457387) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 96218878664867) (lf 5167996997) (lf 132507057873125)) (node (node (lf 83417800140907063963435012) (lf 15301640197) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8855234388183685070992) (lf 51133264076883) (lf 1728691)) (node (node (lf 6241361947) (lf 17046683665) (lf 6241361947) (lf 6241361947)) (lf 68723839311925) (lf 16980353243) (lf 3285391)) (node (node (lf 12013854883) (lf 139652607492186) (lf 12013854883) (lf 12013854883)) (lf 55531042054213) (lf 1062977070777794724) (lf 3211569))) (node (node (node (lf 647199) (lf 3473779) (lf 647199) (lf 647199)) (lf 11879686315) (lf 8707854109071898132676) (lf 9298240007368015970476)) (node (node (lf 1237015) (lf 11274616839) (lf 1237015) (lf 1237015)) (lf 99517816152213) (lf 120960574963860) (lf 17114816747)) (node (node (lf 14832607389) (lf 109962437656616) (lf 14832607389) (lf 14832607389)) (lf 4362592287) (lf 69825364451407) (lf 3162383)) (node (lf 125905424130211) (lf 8412634141899923931268) (lf 16175145129) (lf 3522875))))) (node (node (node (node (node (lf 286739) (lf 3473729) (lf 286739) (lf 286739)) (lf 125905692598437) (lf 43435608825923) (lf 136904835899561)) (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (lf 12685025453) (lf 6375989323) (lf 62129856929871)) (node (node (lf 87421443301523) (lf 12886007872) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163571364) (lf 14967005335) (lf 68726792364093)) (node (node (lf 4228128799) (lf 131952670539816) (lf 4228128799) (lf 4228128799)) (lf 69823350956063) (lf 17114587355) (lf 3326223))) (node (node (node (lf 303109) (lf 3211601) (lf 303109) (lf 303109)) (lf 783718705347707014) (lf 12101460473106039095304) (lf 131407546245323)) (node (node (lf 1712273) (lf 3383707) (lf 1712273) (lf 1712273)) (lf 7449600047) (lf 1712209) (lf 140203773485231)) (node (node (lf 88520954929301) (lf 16912539772) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 51133398278171) (lf 1720444884563509310)) (node (node (lf 14966841503) (lf 119859653066816) (lf 14966841503) (lf 14966841503)) (lf 1441187619047604256) (lf 1826977) (lf 3277083))) (node (node (node (lf 110512261243017) (lf 3342687) (lf 110512261243017) (lf 110512261243017)) (lf 6789194545579406164104) (lf 120410416455883) (lf 68726792478797)) (node (node (lf 7748434236364146507923) (lf 11275378728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446957) (lf 6107586579) (lf 16175194321)) (node (node (lf 87421711769747) (lf 14630920282) (lf 87421711769747) (lf 87421711769747)) (lf 4362575925) (lf 51133398294605) (lf 16980517057)) (node (node (lf 1335331) (lf 125358553464916) (lf 1335331) (lf 1335331)) (lf 14161584323) (lf 1603340847750594596) (lf 3408169))) (node (node (node (lf 1417349) (lf 3309935) (lf 1417349) (lf 1417349)) (lf 1417261) (lf 7315497029) (lf 130307900350637)) (node (node (lf 117108257235091) (lf 16107217008) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 51133264076869) (lf 2039929)) (node (node (lf 6241361941) (lf 109961363914776) (lf 6241361941) (lf 6241361941)) (lf 106115557138605) (lf 139103053766861) (lf 3482023)) (node (node (lf 55528088969251) (lf 139653278580836) (lf 55528088969251) (lf 55528088969251)) (lf 112713432342723) (lf 15973810374) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 13893181639) (lf 136904835670185)) (node (node (lf 1433759) (lf 3506553) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 7449862223) (lf 69826438324303)) (node (node (lf 711652314142883974) (lf 14228185172) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163456660) (lf 14899888278) (lf 1711436585126035516)) (node (node (lf 6375596059) (lf 105565196386356) (lf 6375596059) (lf 6375596059)) (lf 8523341871) (lf 1826975) (lf 3277077))) (node (node (node (lf 1351813) (lf 3391829) (lf 1351813) (lf 1351813)) (lf 10920688686960707141640) (lf 1044949476249747652) (lf 1126030764565946538)) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 12396576851988690042896) (lf 1974385)) (node (node (lf 720660063086346376) (lf 10201735192) (lf 720660063086346376) (lf 720660063086346376)) (lf 136901614182553) (lf 50033349713947) (lf 1148555359906676926)) (node (node (lf 35736342732825) (lf 136352327729216) (lf 35736342732825) (lf 35736342732825)) (lf 12953526449) (lf 7181475939) (lf 3211553))) (node (node (node (lf 237585) (lf 3391845) (lf 237585) (lf 237585)) (lf 8560118009301034123400) (lf 129206509461699) (lf 62129722662957)) (node (node (lf 46730922074131) (lf 12885991488) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 14295916691) (lf 8892402629997261095088)) (node (node (lf 86871888846994) (lf 15704662122) (lf 86871888846994) (lf 86871888846994)) (lf 4094074925) (lf 68725718605853) (lf 1974465)) (node (node (lf 2886000675) (lf 138552693194836) (lf 2886000675) (lf 2886000675)) (lf 1613893) (lf 130307766132901) (lf 3522857))) (node (node (node (lf 918828892453732484) (lf 3441009) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234859) (lf 14832738507) (lf 132507057823949)) (node (node (lf 99516339658901) (lf 16912523388) (lf 99516339658901) (lf 99516339658901)) (lf 169328817643540) (lf 12544182333624451366932) (lf 206716307161176)) (node (node (lf 10537361557) (lf 128653061865496) (lf 10537361557) (lf 10537361557)) (lf 139100905971885) (lf 14832803997) (lf 3178761)) (node (node (lf 55528894308389) (lf 139653681234026) (lf 55528894308389) (lf 55528894308389)) (lf 125907840311491) (lf 15973531814) (lf 3408183)))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 1695943) (lf 59930565173323)) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 16040730831) (lf 16175194347)) (node (node (lf 18143619768329) (lf 15301927012) (lf 18143619768329) (lf 18143619768329)) (lf 170432221462550) (lf 66526426865737) (lf 16980598973)) (node (node (lf 10805829787) (lf 125356405981236) (lf 10805829787) (lf 10805829787)) (lf 105565935485086) (lf 14967070879) (lf 3375385))) (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (lf 97318121824421) (lf 1044949476249747592) (lf 1941613)) (node (node (lf 10109185061857406386195) (lf 1089543) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 16040452263) (lf 14027432137) (lf 1657386792662171728)) (node (node (lf 828750302635262088) (lf 12080783412) (lf 828750302635262088) (lf 828750302635262088)) (lf 1116998273120665752) (lf 12765570287405265141786) (lf 17114833089)) (node (node (lf 106113677910169) (lf 119860189937736) (lf 106113677910169) (lf 106113677910169)) (lf 4765294659) (lf 7181459491) (lf 3227941))) (node (node (node (lf 630789) (lf 3539301) (lf 630789) (lf 630789)) (lf 7181033515) (lf 1053955576194228418) (lf 68726792429613)) (node (node (lf 46731190542357) (lf 14228168788) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 14698569923) (lf 203417570787410)) (node (node (lf 2214830107) (lf 16644186232) (lf 2214830107) (lf 2214830107)) (lf 8389107741) (lf 12839492372788972978204) (lf 3195139)) (node (node (lf 11476967587) (lf 131956025983066) (lf 11476967587) (lf 11476967587)) (lf 55531042021443) (lf 129757943210148) (lf 3260715))) (node (node (node (lf 253959) (lf 3359091) (lf 253959) (lf 253959)) (lf 4094009381) (lf 14832738501) (lf 9298240007368016167116)) (node (node (lf 6641530511650192507012) (lf 1187975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973740181) (lf 121510330671253) (lf 17114833147)) (node (node (lf 12684894365) (lf 139648178307096) (lf 12684894365) (lf 12684894365)) (lf 1564735) (lf 139103053717661) (lf 3260685)) (node (node (lf 88255274414894044026257412) (lf 138555109113976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 125908377215173) (lf 15638241449) (lf 3359035)))) (node (node (node (node (lf 873787397950718084) (lf 3162443) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218610196643) (lf 12101460473106039095364) (lf 13355938164705535475786)) (node (node (lf 663569) (lf 3473789) (lf 663569) (lf 663569)) (lf 4228243499) (lf 14966972615) (lf 17114718443)) (node (node (lf 10330573015638421454868) (lf 16107233392) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106115288703129) (lf 1794139) (lf 2089087)) (node (node (lf 12819095707) (lf 138550545711156) (lf 12819095707) (lf 12819095707)) (lf 1581121) (lf 14967087313) (lf 3490073))) (node (node (node (lf 1368199) (lf 3342685) (lf 1368199) (lf 1368199)) (lf 128105521160359) (lf 58829979639883) (lf 62129722712109)) (node (node (lf 14161191059) (lf 1187973) (lf 14161191059) (lf 14161191059)) (lf 62125695688745) (lf 6107603027) (lf 1657386792527724592)) (node (node (lf 6107144219) (lf 13422960712) (lf 6107144219) (lf 6107144219)) (lf 1414164371881672730) (lf 9224371956933029609626) (lf 2089153)) (node (node (lf 10805813401) (lf 136352864600136) (lf 10805813401) (lf 10805813401)) (lf 5570650179) (lf 59930162520101) (lf 3211559))) (node (node (node (lf 1286289) (lf 3309933) (lf 1286289) (lf 1286289)) (lf 129204361732267) (lf 6241755211) (lf 132507057873101)) (node (node (lf 83418980732527781374738436) (lf 15301910628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855301943827497320592) (lf 48933972369477) (lf 16778936498)) (node (node (lf 2214830101) (lf 17046839422) (lf 2214830101) (lf 2214830101)) (lf 68723839311917) (lf 14832853149) (lf 3293443)) (node (node (lf 12013887651) (lf 128658162139236) (lf 12013887651) (lf 12013887651)) (lf 55531042086981) (lf 16040927431) (lf 3260721))) (node (node (node (lf 647215) (lf 3506547) (lf 647215) (lf 647215)) (lf 11611234469) (lf 5436465227) (lf 9298226494919463764140)) (node (node (lf 1677910035) (lf 11275395112) (lf 1677910035) (lf 1677910035)) (lf 103916265447589) (lf 117112082825364) (lf 17114816731)) (node (node (lf 8117414157133615939732) (lf 116559507521576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523358271) (lf 69825364451359) (lf 3211535)) (node (lf 99517413499043) (lf 8412670170696942895236) (lf 16712016073) (lf 3350935))))) (node (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (lf 125906229469349) (lf 1468216364241534982) (lf 128108474212521)) (node (node (lf 1302663) (lf 3424633) (lf 1302663) (lf 1302663)) (lf 15906250925) (lf 7449731147) (lf 62129856929839)) (node (node (lf 10268893331) (lf 13422362631) (lf 10268893331) (lf 10268893331)) (lf 846777897163571348) (lf 14161600663) (lf 208915598770268)) (node (node (lf 6375612447) (lf 136350717116456) (lf 6375612447) (lf 6375612447)) (lf 516143) (lf 14967070879) (lf 3391763))) (node (node (node (lf 565253) (lf 3260753) (lf 565253) (lf 565253)) (lf 1384489) (lf 12101460473106039078920) (lf 138004616011947)) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 62127843434573) (lf 17114718415)) (node (node (lf 101715094462613) (lf 17046683655) (lf 101715094462613) (lf 101715094462613)) (lf 106115288604825) (lf 51133398212635) (lf 1720444884026638398)) (node (node (lf 8191210140627843104918) (lf 125357211287616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441187618913386528) (lf 1810641) (lf 3490077))) (node (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123428) (lf 129206509478091) (lf 68726792478765)) (node (node (lf 1220629) (lf 12080021509) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 1745107) (lf 132507057856689)) (node (node (lf 120407194837147) (lf 15301640209) (lf 120407194837147) (lf 120407194837147)) (lf 4362575917) (lf 68725718605909) (lf 2072769)) (node (node (lf 2617548835) (lf 128657088397396) (lf 2617548835) (lf 2617548835)) (lf 13624729795) (lf 1603336999258325028) (lf 3424553))) (node (node (node (lf 1417373) (lf 3342703) (lf 1417373) (lf 1417373)) (lf 3288703019) (lf 7315628109) (lf 139104127639757)) (node (node (lf 99516339626131) (lf 16643981317) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 51133264076821) (lf 206716307161176)) (node (node (lf 6241624093) (lf 116558433779736) (lf 6241624093) (lf 6241624093)) (lf 106115557138589) (lf 139103053766813) (lf 3514795)) (node (node (lf 55528894275619) (lf 131957099724906) (lf 55528894275619) (lf 55528894275619)) (lf 117111478853827) (lf 15973810342) (lf 3506485)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (lf 8412526037914533249156) (lf 13893181639) (lf 9150666052578913616040)) (node (node (lf 1695903) (lf 3539321) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 14027448523) (lf 69826438324271)) (node (node (lf 1253401) (lf 14630469639) (lf 1253401) (lf 1253401)) (lf 170428463366166) (lf 14094483606) (lf 1711436585126035516)) (node (node (lf 6375596055) (lf 109963242962996) (lf 6375596055) (lf 6375596055)) (lf 8523341855) (lf 17114587343) (lf 3211543))) (node (node (node (lf 1613957) (lf 3424597) (lf 1613957) (lf 1613957)) (lf 1333088032240467976) (lf 936859236700815496) (lf 1071986469458493610)) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 12396716465226540220432) (lf 62129856946257)) (node (node (lf 828750302635278484) (lf 11274616849) (lf 828750302635278484) (lf 828750302635278484)) (lf 864792845361676440) (lf 12765570287955625001034) (lf 17114833145)) (node (node (lf 10625473221738958618640) (lf 138551351017536) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12953526433) (lf 6778806339) (lf 3277089))) (node (node (node (lf 368657) (lf 3424613) (lf 368657) (lf 368657)) (lf 8560118009301034107016) (lf 129207314800843) (lf 68727060930637)) (node (node (lf 46731190509587) (lf 13422362629) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783081) (lf 1794259) (lf 974947)) (node (node (lf 119857237680274) (lf 16107044881) (lf 119857237680274) (lf 119857237680274)) (lf 4094074909) (lf 68725718556749) (lf 1144052860462170304)) (node (node (lf 6644097059) (lf 139652204838996) (lf 6644097059) (lf 6644097059)) (lf 46734143692867) (lf 128108474179749) (lf 3162411))) (node (node (node (lf 253969) (lf 3457393) (lf 253969) (lf 253969)) (lf 3288703013) (lf 15906480331) (lf 132507057823917)) (node (node (lf 117108525703317) (lf 17046683653) (lf 117108525703317) (lf 117108525703317)) (lf 169328347742228) (lf 12544200348022960848916) (lf 25233924184)) (node (node (lf 12684861595) (lf 131951596797976) (lf 12684861595) (lf 12684861595)) (lf 139100905971869) (lf 16980353229) (lf 3178765)) (node (node (lf 55528894341157) (lf 136355548954736) (lf 55528894341157) (lf 55528894341157)) (lf 125908377182403) (lf 16175145189) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (lf 2751782947) (lf 1646665) (lf 59930565173291)) (node (node (lf 139273) (lf 3391869) (lf 139273) (lf 139273)) (lf 4228259887) (lf 13893198023) (lf 17114734831)) (node (node (lf 48930482233367) (lf 15704342535) (lf 48930482233367) (lf 48930482233367)) (lf 1396180759831953430) (lf 48933972287513) (lf 16980484317)) (node (node (lf 10805829783) (lf 128654940913716) (lf 10805829783) (lf 10805829783)) (lf 139650863194286) (lf 140202699612367) (lf 3408153))) (node (node (node (lf 581639) (lf 3391835) (lf 581639) (lf 581639)) (lf 101716168335525) (lf 1044949476249731208) (lf 62129722712165)) (node (node (lf 10134659219) (lf 139269) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 16174948553) (lf 1657386792662171696)) (node (node (lf 1269787) (lf 12885426193) (lf 1269787) (lf 1269787)) (lf 4228358187) (lf 9224371956933029675210) (lf 2089209)) (node (node (lf 10805829785) (lf 125357748158536) (lf 10805829785) (lf 10805829785)) (lf 5570601027) (lf 13060772240729089523746) (lf 3309861))) (node (node (node (lf 368669) (lf 3359083) (lf 368669) (lf 368669)) (lf 7181000739) (lf 1053962173398221003) (lf 110016382146554406048989228)) (node (node (lf 46732801155093) (lf 14630469637) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607913) (lf 14698569875) (lf 2056403)) (node (node (lf 1946378261) (lf 16912449553) (lf 1946378261) (lf 1946378261)) (lf 35738221977645) (lf 14832853205) (lf 3219847)) (node (node (lf 12013838499) (lf 136354072559706) (lf 12013838499) (lf 12013838499)) (lf 46734412161093) (lf 127558718357668) (lf 3309867))) (node (node (node (lf 647175) (lf 3391859) (lf 647175) (lf 647175)) (lf 7315234853) (lf 15906480325) (lf 9298240007368016167084)) (node (node (lf 7822122132367603810436) (lf 10200743943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996995749) (lf 120960574963908) (lf 16980599019)) (node (node (lf 12684861589) (lf 98967321215016) (lf 12684861589) (lf 12684861589)) (lf 532543) (lf 9298154428528259072156) (lf 3293453)) (node (node (lf 95119098552483) (lf 139654620758136) (lf 95119098552483) (lf 95119098552483)) (lf 125908377247941) (lf 16712081641) (lf 3391803)))) (node (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (lf 11342766243) (lf 99135164195684672269221896) (lf 13355938164705535475754)) (node (node (lf 1187977) (lf 3506557) (lf 1187977) (lf 1187977)) (lf 7449468971) (lf 16040714439) (lf 16040943823)) (node (node (lf 10330573011789929414664) (lf 16643981319) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 136902151184565) (lf 52233044189259) (lf 69826438225983)) (node (node (lf 14966579355) (lf 139650057355316) (lf 14966579355) (lf 14966579355)) (lf 35738221944865) (lf 1827037) (lf 3162395))) (node (node (node (lf 1630343) (lf 3162463) (lf 1630343) (lf 1630343)) (lf 128104447402121) (lf 58829979607107) (lf 68726792478821)) (node (node (lf 10403111059) (lf 10200743941) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 5704933443) (lf 16175194349)) (node (node (lf 6107160603) (lf 14227767313) (lf 6107160603) (lf 6107160603)) (lf 172627352436762) (lf 9224362949183415074970) (lf 16980582641)) (node (node (lf 12953329821) (lf 138551887888456) (lf 12953329821) (lf 12953329821)) (lf 97322144410151951708749891) (lf 55531981545509) (lf 3227943))) (node (node (node (lf 1417361) (lf 3342701) (lf 1417361) (lf 1417361)) (lf 129204227498147) (lf 5436448837) (lf 132507057873069)) (node (node (lf 83418980840616371454885892) (lf 15704342533) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8855301943827497287824) (lf 51132995625029) (lf 8523817079)) (node (node (lf 4093911069) (lf 92369177608216) (lf 4093911069) (lf 4093911069)) (lf 68723839311901) (lf 121510733455565) (lf 3350935)) (node (node (lf 801734203301724323) (lf 131956697071716) (lf 801734203301724323) (lf 801734203301724323)) (lf 97926090784102505085681668) (lf 16040927399) (lf 3375413))) (node (node (node (lf 9961593105864873607174) (lf 3539315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992683) (lf 5436465223) (lf 9298240007367613317292)) (node (node (lf 2080579607) (lf 12080021511) (lf 2080579607) (lf 2080579607)) (lf 103916265447573) (lf 990909030104334484) (lf 16846250203)) (node (node (lf 1302559) (lf 119858042454056) (lf 1302559) (lf 1302559)) (lf 4362592287) (lf 1576312102422429726) (lf 3244303)) (node (lf 125905692565667) (lf 8412670172895966150788) (lf 16712016041) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p2476952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a8c53d88e3042a1b0c2fc88cf08462bce20185ec95cb15ac1fa850095bf2a043774ac3842a0c42540ca7111091e1656187670dc21e1437588850ec220b4459c0fb15be000c45f80fb01e2131c09784fb0b4214323c2cac30ece03ec45988c30f0a234c56e88d7150223ac3a1874711c62a8c465478580061e1445f48b38ece000c45f80fb117222cc00f88ad11a614544678045026616940db850d0a2227f420681f90126093c154824a958b08542f34ac38ece000c45f831d11960c8446186e11546238c07d88ad11a62b743a188d7150223aa551c02500420b1c3748a5d04652a0625e8767004e008c2a384ef105a295e3b088b7910a1ba2456c003117e03ec07884c709f6167c286483f94e213c2413c7070fd7299444a479d91321f123b3c8e70f3a1bcc39b874b11de1d9c465479d800622fc3ce88c7004a008c195832d1196230c17787e10ec220043a087490e6e23ac47188ef06b61f1e163838107411f0e37187ab87021c923cec79d15e51e1607d88b91166007c0788a550f091e7600188bf064a1bcc3b38ac48f0b012c09847678dc60e0400188bf01f622e445980250042007c2ff88c30bee238c16382330f861f1c3b587631146200c56183a5009606a4099475b804a008c17780558fc21d8444286ee80a712043ce400381f62a8c45688e7000623bc37086eb110a1d844168b088007008401188ad11ce2a8c37080fb01fe1e143b3812300aa014c45b8027000622c43758883110a222c3b587610eca228c416881907161c8c392848d03621eac3d787530eb61dec407883f104e2b94203857f095e292c20f8a568f0b2ac44428761105a1e1458488ee8f0b2ac44428761105a220c3b588a30fd61b841c08a8111a6292c3c24ae5916e22c45724b0b87161c923c2c6e1116e22c41c08a310e4a0c44246857f054621143afc07f0ebe1e12584ca7d15bf2b7c4694b0786a20cea582cac70e412b762678adc96070b8c36e48ad95e62b141be88ad15e52a9637f86dc915b2b1455180fb115a234c3a0874911d6238c56f86e315492c061638232954b0d2c5524aff887214ca56fc02700462b7a456caa301f6131c51d850f0af2100c20888cf004e008437188ad0e492bf63b28afb9032108a57cc66d00d92bde07d8a5495732bdc4474aa395462ae44734af7845e1f363b487cc95eb196c3664aa395462bce3a588ca959f22243e34ac794ca212a551c11701f60ddc5678ac715e6231c3a0874911d62a8c4714af3804a008454288c30e92238c16383a510061d8c3e3823295e30fd42e94aef93fe1f8a576c9ff105d2bae56c87c495d310442f24ab981f62ae2567cacf11dd2b9e159809295cb1a24345807e95c72b84400479d89061c823b3c79d0ece22343754ae191321f8256fc4ed149612ec46b8add8b06143256dc40308452b3e53e8ace95b322644264ad794261f0a56ac12315a72234528c8470f3922b652888ac95a310442874acf91a6145c4678acd8b162b02565c8a915931d8c3f78310958f1b8437188e7158b1cdc4774ac38e4a15e4560c4110a212afe1f884f6957b1fac45287fe95771d8c4434ab98a32146c52b479f91221e7a55bc8871112200a55ac763110e1ba2559c60d14d92ac637086ea955f0dd41884aad8e4a12343914aab8dc60e041884aa98dae14323bec07f02861df43d0c8930f41299e3758a670e492a8e012802306b60bcc3ef87e115461f8a553c7c907421d944024aa5905620b44178aa38ed61d843b188a31002226c39183a10d621c22550c3f700d92a7e1a5870a953b1d943e44a9b8b0614ea54cc3eb09ed2a5e339806c952b1c2c549c8851523226444b4a8f8be21792546c7610fc22962545ca650fbd28ae51588a29497009c0118a4a951316342864a878be21bca542c5ff14d92a0e50987de9503131c3928a7f8af2143253ec4c70b16143253dc025004208bc3768a5d94ba1f2253cc6810bcd2146264885094ef221437548518aae14ea3f4c7690fd120ce3b38832906313b44288871106129d641988470fcd29ce40a8a71913220b2537c4030bd129b619186f294d7288c3f24a698ad613da533c88314cb22944514a63910e22244364a618b26144a52fc81914bb21c444547bf91021efa52dc3390feb1dac3fa4a59804a008c1774a5791a6233c52ac4111491294e40d87ca94a3108c40dc7671035293e40c876511161bba526c4110bd120464408810949712f42764a49898e143a513ca270fc1291e20885fd0bd129163d287d590c61f52521c35105d529061ed85c6947f0d940364a3d897a1b5251dc4c70a1928e645188a90ed61d8c3ef87ff0fde0bb41d18111062528de2eb85d508ee19bc0364a358bae175423b83f8945b127c5164a338b5a18dc30f4a318dbe1c8a517c5ad0c7e187242bc8a510ad28b615b8092945722943e14a29909a289e44c8884940b28140044a2583c21762511c76510a128863b0882d09d5285e00481ef142d15962b2806c943f18b4319828d08de01b23b8c77d0eaf016c3ab87708ea31d440044a1d88a218c250dc0d101b228660048a1780b61d44448876e942b220c509c8a50fd52846334866700d9283e22785970a6d2836371838b0e45282e3248a0986b61c22503c4110a15281603f875511261df2501c77d00fd280638389ff8ec6226a4fec4d109a600724fdc21f0bd1) (ReplayFast.packedGroup 6 0x1c1a5d6c2c70d792bd618085d695db0294051869515e9213e32483db105f1c1c57684e88f93222441747999112213a38bc8890f31017602e855b0e2d1dae1c583128e2f167c3e4895500ba133c28680fb0a1625642a187490e6e1d2c4ae89390dc60e045a489350e2e1dac391471792a2133c341894d08261bfc38b4b4997562cc240bc889102d1f265a4895d0dbe1f244a8805d099e167c5d689410e9a1434285893901f610441c0893d0a2a28545584bad8aae01725d5c89b17272d9c18947f390121fca5bac0fb0a252d263e4873912a123d64fe8b8e917b030c0a647ef8032104c08685128f9315dc4ac805d0b3e150c37086e9099e142c20988851132225c5c7894d0dfe1c5c59b89348e2f22f447a8b490db91c4e19383b08aef156c02ec59f00ba01843e485770e861ccc3a087470e261c5c4a8895d12aa24e436f837d0fde2a3439147ef810a01843f7845307922ea25aec4f502591f262b587c896732a343924afd971a1432498c86f1009228e07d8a3a8fdf1a045ae47c9898e167c03089590f92252445e88f50a861fbc4aa87490e6e1d2c51d895112ba24e428586490e0e225444b88a51132228c40086e316de104c1fd84fd06fa0d2c05b87230742007434082c7126217fc57dc21f0bcd1fbe3e4894912b2150c37087ee93fb2a4c37747ef8dd22804442895111321d3444b8a9f12711f262a187c912b227f43f7895d0e6e1cf45ba89548fdf1f2402e80610aee25644fe859f0a861fbc4aa871d098e2564285850d0806104449e8b39126a2bf42f785f50e9e2bec4984b7f956a226a57ec95912aa2bf43a68b7592721ba44428899112e2a7a57ec9550e3a028c04f874f15f624c418d8b7495f7131c57d84c70142027c5c984fd026a1ba41e6892d1116146c0208afc95f70c743748b93125a222c27e851b008221c41e68afa8fdf1d2c51d87ef12712df62f885e68fdf03ec1be8a9f1136225444488a50fde228c39186810be2179c5b9c215062d27f65bf87370dc22552443c51b0ddd1f263e4888712a217bc5b9488793fa221c49e85f3014a027c5be49fd8e82255436f873312b9221e399874112aa1c5c38987c9128a167c2a1895d0ad61d1c4a08939097a14543738ba3110e0f3444488a9173a22f447a808500c21a0c4a6862d0bb218ac0ea845313fa2ea6209850a974f02fc2864ba591561aec437c87110dd1f263e4874112a91f2638b874312a21a044a280a5013e150c399895d0dbe15ac4a084bd0e8e24e43e483cd174a2e8c5be893c974b17cc49e8ba38a2a20b63738a8109d11f262e985d90be617d40f0893d1262145416386e7110a222c44c8871105a21bc3e484e90d76106c1194ba1898e142a5cfc2070bea175a5cec37d0e452e6e31b8806973317d42e9477f8efe01fa5cbcb8f15261b9a5cac5ef0ba52da65b483129727020447a80f101d604325c8c4c7140d2e3e31c8706971b03ec1894b8b8142027c1928b828f3b1e7444b4b898c6a1752500c6e90c9228025c3c1ed11421fa41754b858d6a21a645188a510d11dae451876b112a2a7a5b8cb710dd12e0e078813497031fac3854b3996721ba25afcb5f11292dfe371895c8ec71d8c44386ee96fb104421a4b7b81d60c2a5bcc33101e20cd25bbc3cd085d2dd6103824e96e7029405187170d992dc6441876b11462c2a5b7c0a5013e2db620885fd08692dae06b82ee95970e0456587c296d322a45b3c8890fdd2d960f682eb14d629025b1c6df0dd12cce59986ec96c31b7c2bc8a7b94f62d7e3b588a30f552d76341862b12992d6e06384ee96b30b1c1184b57858e1ada541ca8306252d56341872096a7135c0a64b05960a1712426c6eb0ec322143b0884d0b89201e2d685c48ed31da440349ff93fe213a5a8c3d90b852d3e1bb8312969b18fc3844b4b88260f2a50aca1506252d2617182e5003919062d6864107ba170a5a3c3110fde1d8c4548722968b16b431b85c28eab224c3aa47718ee201fa5a1c0d305d92d061a283a2967f0d141754b3d8c6e2cd259dc37706211dbe3b7805a940328044434b39910a1d8444b8b3786a21c2a59ac3db0b851d4e1a887088ea31d4c3a84b33911a20cc2754b3186b61c2a432c0d705d910fe2e18a01109d10ee03f86910f06210c432425384a6095c298852f027a050421f843b14311c9e1be8726903b224440e4b2f878611ac1ff4b2d899214ea595c70b16532254593c76b11462832592c0c102192c8e23984710ba52c8611185e8963f1a6c11185e6915b10544564b1d88ea0fe258dc47507fd2c6602081228acb159c2b24b1786d20c1a58ac40f0bc92c4e36f86e695bf2b7c2764b118bf2179a587c0f1025d2c361f485d696130b4c127481990e22062566c58914af103428847e194ae1f82456c6990bc91b0e36188c7115a1d6c3b348b38c6a174a456c7670d86231c45988d30a2a233c456876701f61b7c56688ee91671b0c46388b311592a8e3908a8d91461dac53dc8830dd122ce3b380fb0dbe29f447748ad8ece1ba454688848f0b08542f646c38f0a22b44698a7b004e008c3b386ef110a1d8441684ed0da21b0c4594a7b8ece03ec28a88cf15ba235c37084bd004e008c37488850ec220b4277854711d61d1c3a188cb11c62a8c30088c28ecb169409946c38ece1ba444587651032000c45f802700420c7419088cb1186)) (q (ReplayFast.packedGroup 6 0xee44044c6b95761fe23c8c31317ca1e440814c6989d2319e1e685d898cb316c12c4c6387b61722522c143148a0962630c9df0d06277262fc9a90d0626aa62ec3db09e1316e25f8c598b661e1a571cae305d9315e1a78c5581b20bb2629c015002200f2628c65b1895313e33285d8989b01042134c4b8bde1752624c4130bd9311e0f687e105d531160f685c898870bb406384fa8efb0a7c3be4c4189322eca61fcc3906753066264856109f5121e25e86eb110a220c53887fb14ca13a4298852f0e4a1c8409f845b090e306261ec6950bc930ee3418a0c98731e9c45744e385de1b4c27185c6986f12fc2608750986b17c44d348a38af2228a619cc2d101230c62628758985f121c3b843b5876a101a616c5b309862022615c34505d930a617581e10ba9309e2eb85d30516082a1a6c987183e27ba0f4c34d03d20baa612c3cd03c2175a611c37d134930863b488ae983f0b1c1d04c1d89960fbc1e54c1b871e30661c68770982f050450c4945815e14d242bc945002a0044009809284a71ea442b82530c3d1e463c8877e982b2444609c809114d30461ee84e8981f0d1443f4c0d8926127421a4c0b86ee30261a583a0980f03cc1b38306980b01041194c0387ee1762600c2b1056a077a5ffc2230bd92ef60488499161718cc43d8262925317e42f24925807e00ec287492192de2eb44af491d93da18fc4f249198b5a170a480c90113ce18fc4ef4915805a2ef2488c6e31615243626586dc92130fc4217490587ce10ba025c09f0095240631c864913b923f600d81dd08a618ca47cc4fd02f213da44cc2e5099a1b721f5c3c307d62262476cb370e0e19244ca48e186a219244488aef0e112366016802b0619229601f803d0bd92266315887b0cfd21e60ea8878912718b42ea81dd10f122460f68a4291130c241838289041922062fe86f290ff07b4175487d86ee0e8243dc62b050218ca43cc27d04151fbe26887ee803b239400e487791aa21e243ac8cd10ed21c6476887490c723a4438484991e2218a423c8e11091210e4688846907323244214837918220e241ac8dd106d1ff64628834812723643fe4039805200e2025c0290095011e0148046809300a40244043812e00c40214015802a024a009c013012500460088092803b247400e4879921a007243bc905003921d6492801c90e3248400e486392520072424c9190039211e484801c9087240400e483991f2007241bc915003920d647e801c8ffb244400e408981120072043c087003900fe01f801c807b00f400e403980720072045c08b003900ee01d801c80b71ff402d47b98ffa1ee203fc84300fd002642180088eeb218c3ba475d90c61d723eec8630fb91d6644087588f6b22043da479191021e423c5c8810f15207e44988389017224c40f47d191261f423d9c8930f651f3e44887ce8f7722443dd478791121e1a404c89910ed02d644c80b48ff7226441b47f791321fda3c1c8a50f051ea64528834832720240c9477990121de23d3c8090ff505a64238168877f21c41df46d590fe1b523c4c87d0da91e1e43c86d48f0721d436a478190f61b522dbc8490b6d0efe40583be83271ea40c941698f4e05a205ac78701691de63c480b480ff1e0c03f47758f0201fa02dc77900b51dce3b9805a8ebb1dd402d40098eba00223acc75900112b2e3718aca8fdf00543f741038066040a165c09b05950b2604d82c8836302640d841af813206ba06ec02301b9037e01180de83eb00940fa41f1804a07c20f9c02503e5086e01a821a880f00dc20343e1804e0f821efc02707bd0f8e01383e2895b02742564a0f8dfe283a021c021008512be04e84ae81b7008c06d4bfd8df61b72592c6030de52bb62f78aec963b00bc58e4b1b805e2c6a25cc03b16490ff601783fc809700e402542db814a12e207ac02b01e903de01580f681f300ac07c40a381460b6a16cc0a305b10b7e05182de85c3028c17041c38142070a023c039008d012601c8048945b00fc516410d80760432112c03d04490fe601783f885bb028c16e4213805a084a50ec6ff14390ffe01783fe87f700bc1fd4401805e1002108c02d04210836016820c841f00b4107420b805a082a5d9c46b17652cbe0178b2e97f718143794bf9808a04ca5fbc44f0a6d2fd620a85ec97e721a43914bf1889e1a7c315485b90e2216a5f7c41108592f9e5f386ea97db011409a4a6f842a29ba5f5c2eb0fc722243f14859913221625f4c6630c5611ac2e94be7912e221232fc65d0cbe01b2251c41509451dee3bd807e97cb0a94151831081a7034c1b182ec97c70594176477780b6210c3bb4be18da6170a5efc6390e112dd65ba83148eab1d540044bdd852e0a541884bdb818e0bb25ecc5430e352f5e20185e497ab21a435b48979132225c3844bd388e610ba5e8c4090a152f3e35b8709179b2a444354bcb87e6174a57cc6350d7919de3378af88ceb19d40358676901f22444074bc98dfe18b25e3c38b06750e6603480670cf10e5e1cc808d072d2e165c28a0c978b15d42b9806c8ae315bc2b8806c978701a4035837097830c24182817701ed2efe1a589a8946b28d45dec02f0bad21de43b86d4977713a45dcca7308452b9e01e8ae6976f00ac01784fc976b131c27d4a3d87b628f42e18a2310f51dee448877a97670f0c22a4bb1805600bc27f4baf8c7e) (ReplayFast.packedGroup 6 0x1ea42974d398f4e228269bc141027a0372529ca53084134d64f78cb399622442623c4fb0a8632ca0abc157188e1d044c44d3390661e2266ac2bf0741311e0ab8cd50e961d04491895713e226bc1be8345188d322628b8c889a2b10ac681c3c107f533c6264855709f533560ab8cd50e8227c460789ae99ab1d2c0ab4b9b83da2e6a546ca7509d9055e0ab8989125e23ec4c3898519e225e41be8345151a1c9458c8723155a1a0434189830dee33544c086610c5a094419c8c6b0dd133561a286e9110a2b843fb8b3f06720cec0f381ef031a3352678c1570e8e2622674c58d0b12314a563cb45158e2d52623cc4719ed1e065118780990300c401a891303da08ba5b8c09d1a052c661c68ae58d161c8a54bc671152d14d663981ed128d12262b58bb4859708cc117829505950d3629a852f028204f42a28a1882af2b942448b1902ae2dc448f8953135a0df41a64b718af21ba44428883111e29c45708a1314ca1da40f48a59071633dc5568723126e240c4d0868b16e2268c28a8c5719021dd450188410afe12f43ab83d7199b15142744b71898e2bf20abc9ef1236238c4a789ab06fa0d14374888511062b843fb8a6503d22cfc176833b06722ab439181e3031a02ac0ab829f00fe1dd450187550fae1e9412c8c2d02852c6658c8c0f16e226b2607c37d19ee30843924b1993de29ec4d54489873a1d1c491895713ea27c467489bf110a222c441888d15c21fdc43788191426299452881e9181e12241c583130622283410b8aad031e0a8c341807f0f221f5c0578ccc891307a447589571246010428d8b43091233c4391868b1a2a273406b8b19030e1dd468cc7af036134560208579098e2e84286840301f6109409084ab030e3462244c05309121092678c71f183612ac35a84651899303e674888314ca2442572cd351a6e1d3c1c58ae50fd22b8444788011a652b96572838b181e1c8c45488af15761da46994c0f8d021a0c56186e9181d2b0e4418a131585303e4d689e9181e33c44f0434d869a0d14623c80310021ffc3f187f714ca07a4175833b1a2a0ce2572c9ef1236253c4d5837d068a2b9437488851106223c57087f714ca1da4176833b06722ab439183a302ba063414f8ce095cb27bc4d58345188e277c374888515c20bb443280c715ca272269bc74719d2220c5098a6507161c8c3408ac388222b0c2f64d3587161c9445488af15761da467487471a671ba41a6c9ad068a0d325d2c68b057a2e92698c353180b194438447b38f66010460280fd084607d41e887549a5f0a6415182309a5b0d4c3844ba5974a1c8a678c6f70cc217cc678862c9a5713dc694c3c308d60fea693c57917212bc62f98af09a4b180c1fa85d69a4717c42ea4c6783c2319a690c4bd09d1347e2d987589a3b0fd468dc4c709ed346667d8a0299b31bdc66c4ce199c206ba68bcbc90be233c2688c7a50fae1bfc50e8631089634440f082f101a213840a1878700f232b60e88cac996f150c2908bb50676031c65b4cbb8eee1f5c1a88cba9a2b2ab439181e3031a0a7c669ca030d06334a689ca910fd934462ea85d90c060fe2577caef166d343e59b8cff95de0bb265dca43197633fa686c5f70de5342e3f182ec9a132a4463c4d078586194435b4d05804600941784d0381361aea67aca3b176a02dc67a4d0184a21a0434582590fae1ddc5e4894a99ff0cfc0f18258997f031c65f4cfd8bfa2ba267dcb4303d21d5a67cc37d19ef0d1460f4cf589922ed427b8cdf01ea0f04596853900d21bfc24b845499c7338c29b4cf38cb6174a678c8790ba933be3e7825899db17bc33585d499d727a42d689e099d31ba44fa4ce7895618ec35a4af3842a2bca672c0410845338e0cf853e99c31dd43d74cdf82da02e407a4cdd8fee20021dac425076a109a66dc5f315d11df6176833b067203440c6877c99b3198438d4be3869e2f8a66bc4670ead33565018cd38fa20962668c4030849333e20184251275333612c8340999719842ec4b43869e2d0a664c251179132c665888a896670d4c384826d067124d65b1899a890f2ccc44280d51522121c1a9870a907324d40088015002620e2449c8930db9331e44288830fee299419d85210e4932ce6598b36998b0624057814299870d4417680c719832cdc65fc543176932f665582ec9977062c64d4cb986a22cdc384846714b632d40ad8165067632de17687e30ff132d62a9875d107532ce44d8cb195762d8a657c0130ff92a0e00988628ecf1d9c5418a58995b185c12c4cab818e2ed2654c0230042000c08f4ca7818e2ed44854ca5899213ea651c427127532861fa84f6993f0bac0f481e3143132761f784f6993707a4176875d01561e940a14c9786a2326455688a9114e1f8c54887f718ae07a459b833b0a9e325c3cf876e99330d443ba877b0f4a326459b87090a9e15443b78a5b83d209b452d87de9933226c44a87e30fea325c19d461b8c36096264bcc5705da03440a14c95898203442754c9384b20cfa648c5ad132d323e4cb86831331323607d8b68991703540914c8987b6108a643c5f915d132162d885af0ea921163af88450afd320e3c88c81831e0c4a63fc4bf09821d5263ec413146931ee0ec826298f31fb44538c7786261c9453fc0fb14fd31d61bb89b098e7025c04d823298e304dc29d4c6f87b613a43698a4098db))) (q (q (ReplayFast.packedGroup 6 0x150c2a380930b0614ec607850c9ab3245446e8d3f11aa23441ed86d9001e00340058227188a18d4324863f11ca211c34a862d0bce0ab41124d5791a235543f1889b0fca288c48a88dd1a7e23541ed88bb116a003c006801f0016035c06880d911821bcc195832d119a1ff41ad8a9f188a2d942a786550b5e16c450c4d55922a237469f88d5001e00340058d5501ae2304379832b065a23343fe835b10fd3556007800d00160bb41ad8d538e9621d26a8c2c710f9353e0f682c71a9b2fac40183a09a97192400e4d498c1a1bca6a3c3dd07aa28626a2c6350c92176446e4d438f0622526a0c4990a7d34fe36d8bb6900f07bc4034d3d8cca198c0364d3781e20c1a69ac06900ce19f268bc36d06de01b2688c7f30da9341625b84349a031ad453186e899a7081c2ea4cb9858e1aea65bc35b03da2faa5d5c38117562822655cb5715b221aa651c35f035a0e9a64dc86916ad1e063c085c2992f16c43c34a1783ce285a635c3610caa1c22632c5b1101129d61a8854705da29d42754c0f833604325d2c19114052e4e18982a10629032e06582ec954313ec27e817b154128fe6038a3e96171b645854b7f8ad60fc468d4b398026005401d4a5b8d2a179a513c02b005e1402461c3f7172922de04e80971945224e2bd87208fc3078462547a7897a14c2376c0b701e90a7e3f082ec82af15ac2ab89d880f7055c03b8985071623ec497835100f60a7c4c386ed0e4a2c643918aad0d021a0c4c1889311f6230c49783510e121e9c31a864912fe345c4c046ed89b2230c49783511152229c3f18a910fee2cdc3848d3106720cec2a3854f0aa218d4324863904a225fc3ae8777130234444c1429f80f62ce45bf88fb118624bc1a88b371a62153c2a88757053e1f8c55d857f85da139c375429f8ff222a419d8b19155a063450141d18a32035c3768a2705d901ee47d88c3125e0d444be829f130e074403d88a716321c8c55686810d06260c2bf8893913622543f187f506720cec0c6807f0fae290c3b3c1c904d209622bfc8fb118624bc1a887090f4e18d4324897f1302132437f85f1112507464be88c3125e0d4439288a9114e1f8c54887f7166e1c2469883390676150c0ad864f0c9232d43bb85250f6e1e1c0e881f319560bc214fc8fb118624bc14f872500f622da14fc3511152229c3f18a910fee2cdc3848d3106720cec327864902b61ddc65a87b70a4a1e1c0e881f305d501f60e581f280ef055c5d28c0f053e0e2c03b407b86a22a443fb8b370e1234c43d3833b0c9e056c65a407798d6296c3b3835100ee319452d8b370aa234c43b3854f0eba21041a8854700ee2e4c2bf407780f601dc03e857b192d296e3b38c6b14b51d9e372876698d723841a889470be21d2c49b8cf9100620043f18a911867290c3848b8983c22e2252dc35114b630cc632c89b112a1f8c5b387f514ca290c0f4833906762c6439181e3031a1a0c12c87d700fe00cc1894c3386a22cdc65c87a7196e242a52dc57b155a1fac65c429f981e0e2c4a788e3123630cc1a88a5b113622543f187f514ca290c17681e906720cec3918aad03c603440c6829f0efe01fc3ac87d718c9296e1a88b370e12153c2a88a5b0eee1d5c42e8c6b0cae22443ef87f514ca0ce419d8723155a320e0c6829f140531ae62c87e318b60bb40688c9e98b31fe44548c6a986727244a788e312360d44619889b112a1f8c3fa8a6514860bb40f4833906761c8c55681e3018e02ac0c6829f0efe01fc3ac8cf10fae275412c852b18b130ce4e4894f11c60d4459b8cb71971303e1a88c33181e0e2c39288a9114e22ac54887f710de2cdc3848d3106720cec3278639190632663a5893699071f8c1a882ed1486078c0ad8d05159e1d743bb87570f1a1f5c412825900f201f434582bd0536326c2a38d370d76311e1188041095930fe32486bc98670d4448d88e3129e0e2c39288a9114e2a443fb8b370e122ccc19c833b02b6119c3bb885d0ee61f8c1a8889114860bb432b81e30156185c3ac8c3318b632d25d2c157174a0e2c6238c8312a6247c4738351187e15ec2be87a7113622543f187f514ca290c0f4833916321c8c0f18cd28f4f15f42bd8351166e34c4290854b0a9a0cec3ab87a7140622bc58c4c3f988e320c4a9891f11ce0d444eb8c3f113622543f18c9905da272c65dc0c719e130fe6238c8312a6247c4738351166e1c2465c864f0aa232643ef8c3f172706340c7833b17261fe261fc351192e326c61f8b1899330d443fa8a6506762c64556818d1931324e32486b499070d4437488851116220c5488ae10fee21bc5328b370e1234c468282eb16322f8c31a864f0c72078c641833906761c8c663818d193634044a14c8397c60d44682871f16e21dbc65d87cf0a42324a635c3390c261c8a623c94f11c6246c1a8838b188e1f7c3f487f514ca228419c833b0e462cdc14f818d0a42325c65c4c4793de0e2c1a8894f12360bb40638c47139232c41a882ed01a221943918aad18d62cdc44d8b67190531ae62b835105da139c2a386eb18d61df2623c4c7188d2e960ab83511a6a0e2c39288a9114e2b3c3f18abb15221fdc59b87091a620ce419d864f0c72056c1a88d0514860bb437481e312a61d5c3b7875d104a1f3c3c6825900f201f415e8ba50536326c25682310a8e010469b4c1b8a96153460d4d3b912a) (ReplayFast.packedGroup 6 0x7e007800d0016007c4018abb118a007c4008a91062603ec2bf88c9005e00ac007800d001600b4185834309ce235456e80930e8221c4014c5470e15007e00f88e511d1007e3728313062203ec2bf88c90226233401788bb116a00ac014800f001a007c005802d06120c2c1a183a3074206a448a8bdd025a1bbc41b8335110a04441138a710fee1fec27388d51a1221c46be84bb099e13ac276809310120cec19c81cf077214842938267069935f627388d5005e003c006800b15ba024c25e8d7d11e2360637a86dc9a13002c007800d191a2b740494c8d897a151c27548e58afe232408988cd005e00ac007800d001600b43fec30906160c8c1a187fd07420b1c3a488e486af0d5c1758bb184de0e82513c5fb0bcd23063da81f28aff36044788bb10afe1b8439b88e88aff044c466800b001a003c646887106b634244608d8111e2361407d831316921fb43f9854315c2223c51388d50e6e15fc4314d8586b600ac014800f001a002c0968a7d15ba06a446a80930746151c6c1c80115222cc26c0c113119a002c006800f191a21c41ad8d09118222ec45a802b00521b8c1c08d81062603ec09681a90746200c3ff87e314ca0bb43918aad072602a43c84d8186b622ec45a801f0fda2d9c5488ae1100622a45048b3105d631541d187250e462ab413b846702c20a640c38770991b34244608113119a00ac014873311e21b8c1c08d810af216943e18c8d0259360608988cd0e6623c41c086e31a122304005800f001a0b9c01580290e82218c3748883111e284c3b4831301f604b409881a906620e941138bdd0a1a12ec6be4d7f8a2a1baa6bec6e3117622d44428883101229945098aad06220e4c3bf81cf1af71efc10d4d798ed22d026bbc35b070222a445787e316ce1da417583111aeb08a462ac35b07410d661ac8c5496830ddc5a04d718d061c8a6b3c4c709f1342608988cd001e00340058d6710c634242a183451ae135ce3928aad108935c6370802b001e003400581d1176a21da684c00b001a003c08988cd1ace218c3708d0911aa0d140e84d6f86b60742684c113119a0ddc007800d0016359c43186e1022623340158d6f11e2131c24488711a122cc26b7c00f001a002c6b388630dc2044c466873310e22d246b6c0fb14f92ec60898bb09acf139c46a80d7022623346b3834505da2b8439b88f11ad71b8c1c08c789acf139c46a8d67001e003400584cf012635a62a38d3e9acf044c466800b001a003c3a088711acb0d6c06b82ed0fc6226c5984c5d8a2e317267fccff0e11358e346877a87271b8c1c98313031e1c926b0c653188a118c3834bb786c23012595c6e3072629ae07f831291a3202453b477d899213fa089c113001e0034005874710e1139e2638bb6875307b428b82ef14d62342089c73d02260ea446441898a9e1c1a089c8f107161b8c45d88b5001e003400f800b06a21d2c431877d02260bb43ef87e314ca284c3fa889b14622444556831317ca0cec5998b370e12063c3bd846702b61dba089c35107161b8c45d88b509ce2cdc595889b112a2d9c53287f506262ab419d80a9022606243c844e7801e0034005854309ce289c43b477d86a20e2c37188bb116a007c5f386eb110a220c5488ae10fee299459b8b33146224445568cc717c6119c3be8cb49abf17fc3794d5d8a32355625e8d54875300bc015802d06120ea41854d5581ae29d246cc2ab0145057e1d2815f0741018e5938882805f3554007800d0016018c43186e111b2220c509802f062603ec6adc6db0a1935161a383a0805f0e2c4788d45005d3556007800d0016018c43185790dc223644418a650b1623c4392858b1aa9019615f8be50d6d00be007800d001621c4007800d0016018c431802f11362aec37088d8805f00bc007800d00161c241a5887500ca1cf44784d5993fa1c1a6aac38b11e1351639a8bb186ee2332032c00f001a002c03188630dc235644428a91005e1c1c36d8543176223542a7870902ce220c5098a650fee019400e88bb116a007c1c58b3312222c6455683130eae063c501402f801e00340058065003a00bc0168d4480cb003c006800b00ca1d0c4384c8383de0d5c17540658db6003c006800b00ca35746ad888f0ed2220c53288850fee2a443a688cd0e7223c46aa88bb116a007c1be834b173a2a7c5998aad06760ce41d181610a9e1d5c6414d5d9ab6220c532874d119a1ce44788d550f55356e39c88f11ab3003c006800b00c62d8c4314d5787222f945184d55801e0034005806310c61b7c39c88f09aa727f45984915835203ec0158029022e04b446048dd910629945ce45bb95221c1c53888090b7613a246cc00f001a002c03188c58dd2218a44bc1ed0ec31d843744065976e21da031c00f001a002c6a988c51192225c46c806500c60e743a08372912f1bc446288c9063e23341bb86db001e0034005891511ba1cdc3a0874911e221c400e86e30696192444b8c78918b003c006800b118a34fe3a08870951b16bc2d887509483092c12782a905b9288e0f688d187b6290417786d31519231646288d111ba003c006800b0e961d24466801d0c92282444d85ff196e1ff2468c5f1118b00bc01488c5082210ca462c91511ba34fc46a88d107b635543f287e7144620cc6ab8d59118a1bcc69f88d50db21b6c007800d00160cb441b851709e2)) (q (ReplayFast.packedGroup 6 0xd444324a798c0a257253bc0f106420c22530c20706360c124aec32d0de5256610a8a7892ab0cb46af495181e20c2a4a6c4cf14c125261ad8cb71283226c38440a194e22b6405040f9802e03e249ec88314260c5249cc5b1038e1712496cae50d2521362d686371099241634b8b1091e710442fc8c3c8e531a04506457780320532052c01901e902865f084e8813f1b3c5b2409597021c8a042c8dd0dd1020e6588a308103074c10640618c9a1dba02fc68317e62d5a02ec081127a01745b7895480bb017c4a8874d1272017405080a50b5637745b0895c80bf02544a08081127a017405080a50b563774042895d1b8a131c65085770dc215e404f808300be018435686e90cfe220c2088a65120a2d543908453129a1a043178c7b0bd9045e0b083a2810302044aa872900ba029405085ab0af21b8408b88a90f5637744ae411781022ad44aa40818aee2564394834b00ba02544a080a501421cdc2d5895d0af20df468d84c7079a1b8c48888a9115e1f8c5b388170ed2020418983a301f6045c08a8adb0a1d02060428083010202544a0892d171620e402e8cbc91730d6c176472980ba029405089390e7a1d2c4ae89550b5615e465946eb8a9a152c3ab43eb87de0faa297c77b1a62306c6d1448780822d6204ac095014a02840418081010a12f402e86ea812b14bc5768ddf127237744ae84870aee256405280a1013e020c04080850e961d344aa895100ba16ac6e2857910ae151c39484eb018e025409a47298dbe29c453b452f95da377c49c857712b237744ae8487014a02840418081010a1d2c3a6895512a21b7c02e85150b56371449e857910ae151c25e809516ee20ac3e48a6511361c846ea868119b6252204ac6df11e6025404180811172021418e8b63107222144418a910ff6299450983930e162edc29787210e520d8c6174b77814a028404f81350266031c2848b7709dd2bb62bb89591bba257405280a10a9e2bb4383889514ca01742d58de98af22442576c57712b2193c329864512a22524576894c9bcf0d7c6f2c5510e15378e3b483a69bc3153c1eb84e89bbf37744ae837d1bba257437180a11bba257402e80a50b5615e439288a71522028402e80a50b5615dc4ac8083010202142c188571b0f151c54f42bf857e361a6eec0a5014201746edc58b0b55376634583911461375e100830a960301045804487925a15dc4ac80a50142020c040808500ba121c4aa85ab0e6e1d2c2bc858312ba24e442b8547097a375c4a48dd90a2e2dbc49e4dd9897a151c2f887c3116722a445387c9152213a438383cd1165375e2bb89590e9225445b7893d0a2e213a6eac57712b201740418081010a1d346e2895110ae370e3248db88dd7370c42b4487925a146402e857712b223cc05280a1012a020c04088b9010a16ac2bc858b0b06257442b86df0a8e12f424386ea9ba727f43844dd186961c226e7c6db09a603dc1854dc186ba0e826dbc481091a1ad22bbc0a5014215dc3a0873312aa36dc6e04dcd8d062e726e5c4510a6d37263b188a89b8f17b42f2823d0c1d37063a3893912ba0df46e04dc5814a02846e1c5830b5537064ae8cb10dbe1c926dfc309016e2f026dec273074136ee31f85c49ab319246ac443f8c9210fa417c639105d36e62a387069b6f15e42d54db5913a1c1a394c3910d161ca26d9c0f109f536462fa8d9086d70dac5084db18c6e18726d7c769074136b60bc8b1d1b57006407b4da986ee337643e8cdd06713696184830502ee36926d3c2e306120c142ea85d702ee11dc6d2c28d00d92b963af8866852f0a5c5724da38e0e1c2c32783550edd36861918325008d30c623c817b00d9130e2618c309b3f0aa43664d9d897a14544684d9b8bf6366611085e696a3194c5a84d978e462ab429382991405365659d89ae9b270b9417188a5161611bc1e183c70bca17b41128b9f1b2317ec33f400f8a2a003a6c7c027004a17226c6c05b10be195a6c5c5bd05d528a63748a29168936261c58a0d06221a043c24d41899235045964837925a004c00a8011106d02f618480bd1781361e1628770947f1a74574400b801628fa68bc00b1a2d33a60058ce89673002c59c4a9780162a5a69ec00b1a792a860058aa098a7002c629408980160222043c00b010d00ee005803a8117002c045403d801600f2492c00b124900fe005803e978b002c5e24677801619da2b8c00b0ae1197e005865e9783002c5e045658016159251bc00b146d01b6005806c943f002c50f4a11801628426c2c47707f535f62358452922b002c48a4d098d0217b2452c00b11492e9613e826296e71b641834aef89022e92540c69d0bd9286603186e8942f002c34088a4922b1b6c49248f187ba0f5450b48e983d6079450c48e583ce0bba46aca8109d9233606b883091932bbc521402b808200ac62648c58caa0d74384483187b620c45114193827e0dec0c948bb87b6339245ac3d10b5e171a3fec4c70db915fe29b84a10c55149e0c281870e49139e163835b179d0ee616383a1052b1c24089ca911001024e0dc85aa805b0a84016402f838e0baa016c295074100ae211847f095d007e1e78a18801f0f6c59a86d309d9003607d8b728017002c37088e90dc61cdc478400b822623341bb857f1192044c466802f0056003c006800b005a007c5b387f31006223c37487fd11d1) (ReplayFast.packedGroup 6 0x111600d8ecd0b2e11142f983f88dcf235437345978122023c2cb839a9d9f10ac28545978dfa165c26785369d9b02440478b2f002e006c1ff8069029a0e6c37e85970a7934de18e8d369d97266c3708999132e28a44ca4ec988e20fe2763c461196937fe3718dfe9b9704d45fd804a87131bfc26a8dca870f0e1c1c48a029d8b081c18d830c9d8716342c48e77802639da760c4c91a822ecc29f4ebf9ca60c2a65dc9f70dc20d0c374888515c232ec1764e5180da39347284ebd83f237ba75dc4751c993a8634e8ea09d1b0f347464eb98dba0b8c172803e9d6f087c73d4eb58bca17b42fa82249d67151c4174eb183a61752757c5f51d5b07ec51a4eab879a2e7a754c2e505c63a1a753c20306193a96285850d082a042459c4ea3898e36ca750c6fb0e593a7e2fa85e6982f04f460b4e9d898e03c427e4e5b8822396a74dc4150a153a6615982249ccf166c7334e97972229542cd859916713a5653884e89d2717cc70b4cab973618dc6554e9194fa2642747cd3906753a362a184f69d170b3c1224a278d2e289a744c0d714ea26ba743c413007d3a16624803a9d07146428a89649d030d6c1d14e7f910e25d273ecbe10bd139ee2fa85e89cf31464377888515c22ad273bc011002a21225d8cbb1058208ca645c1ad191539d6350869f167139ce34c869b167139c63da87729cdf2a741184e6d88a2386a6d7cdaf114139ae1638bce9cd3104c20a8011007d05d60ba81c29bf718e46fd4e678b321eca638ca9f0676150c6384e65808e10d2731ce6302f2387407b4e639cba03dc730c06d07ee13da72ec06902e6397272fc37300d205d40bd8e5d85b616aa5e0cbc101ee019c1064ad380821bbc569811e9573010455c86ee81470a0c0514e5b8c0217aa72cce1d09f5395e10083089c271a9c3548b388f63134428742d18b0e384a14dc2d10d9909a60e3829b04d21ec272ac1db03ae0922729c2e505c621226b1c68f1ac5394607683069c9f151c2994e4d86ce0d940364cd786b600b41d082eb06ae08a43d8c21b0f6207ca139c35b1006226c4548c550746282459882731b2e058466b4e4b8dae18cc43d8c1a9c9307ec2eb4e4786723916128862c9b7b07e418246eb8402176236fc34b06fa2a7c6e883a30742152c2a68dbd0eae365a297c6df110a220c5488a6516321bac29786890af6314a297c38f0a5d1bae4418a65163222145488d310e4a2ab42be877b14061bac6d14e3386ee38ca721c2610025390636d81fd06da0c2a601ce4106da0dbc6014e418db61b5c1858e4109e62a5c38d4e418db603cc1854c0380da2a5c6014b79860a2de4185443b8dbe28c4556843a9b7b09e46de4bb184ea2ec21b5c2171555017602e836a986301746184da180ba36826d2c05d1b49369e02e8da69a2f017468b4ce980ba33a254bc05d152d34f602e8d3c95430174550401380ba004a008c05d0021005602e8014978b01745e2467780ba19da2b8c05d0ae1197e02e865e8acb01742b24a3780ba28da023c05d008d012602e8048945b0174516406d80ba01b250fc05d143d284602e8a109c7f01742b1855f00d9002e078800a9b7716b46dd4e3d85160c2a541c05d002a2a0a71dc05d178a19ea71cc47708f213fa71bc05d040e334c2eb84771b4938d64f98381135538ce3708cef0dd1002e02e8d370612002c144817b06e538c6146828b061938be0898dd09c5b1b845588e2b86ee33ba657c05d002a32ba714cbcd0d69389e0b88dd49c4b388c28684c709a603da711c0b7021938862f485e51c3f0ad41124e1d80ba15a42b6806c9c3718c431582b104c5386615782629c2f01741fa8ca10ba6175c47c8479051601b270ac497078e114a709c05d089601b42ae81470a751de62ff85e682731d5c3aa80cf02721de2526c601149937560cd8dd48d931b242d54e1182e6070a707c5ef0bcd383628a83db083930362f985e6881b103428547bb8c0230323d8c7bb0f61382e1ae82c50741382625583d9083933be44787691106284c44287f715220d2c54f8dd11a620c4419d833908ce056c31c876f005a07346774e078b5a2342702c10b010d380e4048c789c03229c5064dff87160c626fec105010d37ee43786b69bf31c1c3f587c29bef09ec16c4bb980822ee26fac6cf087d37ce5ce87eb1ba137c644d87990b8537be10f824a9bdb2d7c6e84deb8446077a6efc46d08a9350e6a187069bbb06841ca4dd5817e053259cc05d00222ce26e7c1090a19371602e8013002a00444384db1886610d423883fe9b3701141274be1856a1ece02e8be08007000c3d94077844e01da53ac4bd14e901ee38e807a9b13131c6e74d778dc635da659c6df1afd2eae3718baa91fb1b6447e48078c86201a3d9c0330f650d3625e834c995b1b8c6c440778e3a01da63dc649179d23a601288e891e30094478407b85ce01ea629c6df0e41230e2d68db08cdb19b44614bbd89422ef259ec5ad167930be34d8d9a95df02745774bf18dfe2fc2136c26d1959306e1568c7a974b07545d24c0f817e303a43ac05d0026004400a8874962b2c545f9c05d0022005400988a495cf01745734be18026314a02ac05505d52e2e1c583109703005c1008bc096ef0d6c1754b6f878a131c1fc4b658d0217925b0c1d30bd103d600b80f4962327f43a94aed86a233fa572c34b1aa12b6e19286f2956b)))) (q (q (q (ReplayFast.packedGroup 6 0x17f479143fd9e2a030c2fe83fc9e2b17c40614eff811e3292249c2db011e124c77f4ec183da232263dc2c718f5030e0618f150be6155c58e4b5f96be2a7a5f8cb2f1e152ef654f87eb1739218e159870a8f8f0b9443142638e161c1c5df8639153e26aa061cf150bea17bc0618bbd04c61be438d85f306861d1c7a583f71d82345c09b8bf10f8e27a44f7838b06761a0c79e4f4b9e1e32ee26785830a6d2ef678a80c304c617bc2fa8bbd130e27bc3a389f70df21c6c1a189ad058e32ea5decf150bea17bc06182630be61be438d83430e8e2ef41fb8d170f8e2fc265dcd511b521ffc1288a650e522f223e3c6e11e761ba444787690dc201ec4c687c712ed2fc665d899e977b2fc45de4f49973a26322cac37d134105860b083a684c716541318f151e963d22626ca5f18993d2e2c18eff1766125c5d04f498be60fe40348f0f099e160c7a3c5390a6e37545544f3f8c721ada79dc07b13312e9e03d8996817f02fc01d459584c6023c5d985950a7228660cd8adc8b9f27e44d88f071ba1098e78a85ef0dfe030c78a85cf0be62fc479f84c907ee3cec36e85f517e21d3c26486ff14322e9c4418a6514263d1c5f9826309f53d1e35085dd195a39da50ccf1316f62c0c7298eb91e6a218c3408a189e773c540618bf10be63cfc1fb874f17e20b6c79d4f4597c62cda2bfc6ff0afd3d0e0778e588aff113c2bf4f419c86077a79fc6ff177b3c3c5de84cf19c53cf661c8a0c9e77161c0494f318672062c0a14de3858e378c4474ecf867e0cec14e825881873b3c06185931d413c7e52c88c69d9f3b3c26480c30dfa3c7a677c93f11a627244d18f3119dd3b3e2678ece977b3c3c5de8f2f00253b3e37e85930a6e3b3c7874f399ce207c279bc37713551b9e373816510593b7e76f89809e6b2fcc5ff88a49e6702dc01d4f3186ee268a78dc31b0611098e37f8f2f08963c6c5e4825d04c53cbe31582b10c613cb610e81de9e5707dc0ef414b8296021a794c6490ea53c562678f149e3f164c78f4f218d5208842f64f1f8e5a3c8429b4f159e2a3c7c23a860107f53c7e78f86011e453c9e10183049e4b160c5d04f2387f611c46948f229e3f18041fe4f159e2a3c7a791c58303293c8624d8bb295471b845514f1f8b063b3c3074f1d86a20cfa78dce4317913c6612f863084c701b413180e901113c5e0cf8ca49e2b160c2fc8eed1a520fec29c80691baa2b720cac5390b56065477f4f0586fa269a77ecd2907f611d429b4ef986fa26ba778c37d13513bbe0f6899c9ddb155c58d4ee7855e1c2c5d78bbe9dc726a431c89aa9da7068459c414d89aa053267ac6dd16060b94043414d8dfe0064228814c97ef157403640c38b06030a597c2e305ca2492061c0c3129b13541e0850a82e32b9c2f640c3818605c22c8ce4d1d89030e2ab80c282e305c406185f316390ace1a8834b13190abe54f89a682e30abc0d280c302e2132423a8d150b222b9c2878b39056e0aca215ce4d060d0ace68a85ec855f030c0b884c908ea3454285414d829a15020b8c0c3163633d40b881a51dde0acc15b85ec82e3030c67a8b1b09aa142a0a6c171033a0532061cb2f08560fbc1578ee30186160c37f8edb07362fdc01d894c8857030c37f8edb055e10ac0d284cf1dd910ae06186ff1db60abc1c48bbd08563b4c5fb8ee1807614425fbc6ff09ae2fdc0084ed3833a021c26b853a977b3c3c78283f8965f0abc0618b2f1dc61bfc7698bbd055e030c5978ee31df9253601f894c9da7132477c853a977b3b840614b2f8dfe2cbc7698ee71e2a3bc45de85369e2b2cbc37f801507fe3c160358e1a9dcf0adc3154cd7805e335a76acf131da92dee72682e516f52e9e78986e91e19030e15780c3174e3c141cd82b3056e17b42848adc974f3c141cd809117663b9c15982b70a7217b45d38e869e271b8437189f69e2327e403d899c991f323c4cf4f0f88d60f0c1fc4f0d93ee01ec4cd40c3855e133c0614f0b9c9a0c2a784cca9117d3c1e4f6863913e5030e2c286fd01853c160478bb31da53c0e1a2833a9adf273c4d8899f12ea35bc4fb439581220e52061c6dd0a7614dc0618bb30786022a780ce870a1d3bfe29c8ca519e12f9e370863f17cd3bf62648eec9df72bb44cc4ee3811e3b8a77ccca509f53bde1ad8d4e9deb0c841834ef380220072778c4d509ae022a777c59100293bb62c8801500222492775c9e513da2d144f94ca581723292774c0bf181e329409a4ee789aa135c0444ee592021c2276ec9b90a2a271a766c06900d60dca67ac42b07820ff2222c1fd051d0abe2228ecd1dc6004c15782b715ce3b742e78bc919e93b8e0d2819d165a14e437f8bb29dbb3b74770c6ff1db53b7e16389a699eb132400b8ed119ea3b0276ec2b71dba10ac5ff4edd888a2ecc046801b002e0fec034814d0b0614e276cc90113c627ac31b89f094531b844f289ed145227ca766c4451d9a17cc76c4edb856e0abc3164ed9888a3b342158b2f1da6004c15b8bfe9daf37444d84ed58dd227da766c01b07fa0fe42e7806908d63b34769c1a5033a14e629c86d70a793b360098ae71d9a0abc768c6d903bd3b3600b801315ce0534157853f0db6077a6a0c08f01220e6a67ac4fb194b05b40a64445811e0244222839a91ab33d45d04445888a023c00b86fd1a8205340b68ca48b2f278c4f88b4513d5) (ReplayFast.packedGroup 6 0x34a43194abd86262af474050278d423662812ca35184e082c03583f89ea73d4c0614bc197822222811c6a10c6540861928880a03f2c7c009449d893a12842f24f5388ee3d4a80ec2ab0552179a80dc9cf13e627b44f28b3d13810ac615682b10bcd32ae65589e2a007400c4e45015a02a27e280cc9bb0d0626e280bcc6113c940564d783811ff5404e6bb8722a02326c460f898a945b40045738a2d0bcd403e15b86aa9ed71a0c31b85ad0c3b18747b58722a01b00f401f85e89fd700540098feaa017273c4e0899f131625d446689e4a01317a42f282b50d55401e2ff82210bd13f1e2058fc6a00b27244e790038d06271a800c5e917c217927ffc49b092e17927fec5e7093e17a27fdc9f913c627c44d7898900be27aa092c1250b551fae39287eb0e113d5677883811ea93fe6024824e9fef3fcc2e9846f00d93fd629383a29fe7175c14585d29fe308241854fef80d2019c33f477191be245c4a587709fdb236c48989470ee119ee23c867a9fd700fc01d85129fd326745b589728c1318244ae4fe78c7e265a7f2ca9118f1377e2a08ddf0a7532ae4f5899d135e27c465589888acf18dc5ab45658ace159454b82050ba93f8e23b84009fc30cac5924fdf80d2019c33d4fdd80ce082451b4fdb8bb2030c2ea4fd98c1a25723e3c2070c0e175c6d38e3707d21f1a7ebccc5178d3f560e68dfe9fa7279433089ec9fa321944ba48438022005400988429b370b4c1028d9a9f9f1dbc3a880d105d93f363d28cc49f970dec7814fc981b213aa766c6e31d99368e6988da280bf18dc02f4ba989a22ea2569c51b15a5393e25e8e4e8aff11442bf40038a36000a09ccc7f027131e63718c789d9b0e0476648d18dc22342671c71d19c5211e37088469b3b1b846ce4d978136365a7a3c4cf1e8d3ba60cd8ee8853f1b8414f46e78dc21b9a680c6e11a012ae628d8ab88ec31b843b04e5d82f239726e5cb251b9501de173807697471b845d1482d8dc220b241ac0151069233628b88cc9d5f006c7574fc7803638826bfc6e11afd2136370884c912f1b8444b41d18dc20742500c6e114013e0636d8f80907b131c41e424585a609120a6c14d07111036263840c9c7711e471d476b8dc61daa374c6e10dd13b0e2c58ec29caf0b8c72b4dad89ea36b26bec3c31af930c61468c309b370c9c6cd4fc58132026c1d34fc38cc21752767c0ab1d9d3ede33085d31f6e175261cc37d173a30e47814fc18f3e050a6d3c2011b4d3efe0f082ea9f7b0df40b74fbb8f9a21ca7dcc20114693ede7878f2f9e5e2e943184fb5872a1cb27d9c32d164905be1a5816e9f63065c0e148e1938a26444e488e112f93b361398d0b96ce2d3a0b7c0d702db342c13940f781720c1c1848ecd02dd02e605c816d01ed34ce4bb8b571319124e69984e8832b124c0ca4faf9e7627ca7d6c4790cfd3eae50689e49de7004c7794fa9891e3e9e23482da97030b8c5c04fa59e6622227d1c3db138114f6141828506150b4637f806900d6112c2ac82d10a7938a671487069f1300447c44fa183a600f24ffc9ff12313e7e00c810c9f3b2b74713c5371c4e15025e6c34b16ae2f343864ebb81b23aea747c34b1ba20ddc7474f9b934626345b58962872b023c1ca416f851205bc0364a4587420e8c1498181148937062318dc09f3326ac1a289989f2f127c24d83cb01150b465fb82d10a6d3e5631481de943b09f450e4373943e09fc1b94f9391b6251c4ef8e33134d06660cc81a102653e461578d4b8e0e1c2c324834b135520d600880131a9620d27c7c31b03f20c32215c31b08553e3616983b0965b37444d544f9994a13e23becb2d0efa06746524f8b9db618b45d285d899930d2c54887f71ba20ce431a8cc89f13004c00a88349f0f37444d34f8585661c22121c321026a090c1864f83820e00ea75dc0d111e12cbe0c181ae907b3a7441e83e7165d20f674e8db31d7634da10ec21d1d15155602d883d0aa93e065e88b2e815b02b406e4b53986e1e0a29ec53716a614f2271cad915c2138c404483f907e2212122c31b040609127bfc7ab1319122e24584831c193df65a886d31bc13dee0db8ca49ebb13247ae4f7986a2265a696c6551a5939b637f801b1cd9111612f84449eef026404d83a4995f00446574f759a2e1c6a6e0c4670b85045e4478769110a2a441af81170e150b061608dc09bcb0d8c6f24f7387ba194c2e14f7183da36ea7b7c409007d37ee6fd88aa9d073a0c4b3851b13653db65ce89a29ed7216c4554f698aa2153c3b74e6b869639aa7b3c0ed061928965708a910ea6290c31a8a24895f1d7c41484ae830f063c0c34f6586a20ce20c3c187024112be211842508be12ba7b1c4c90aae36ca7a5cf4b13ed3d861c98790904f209c3914f5f88120f2a1d5c3ab0b55394618e8e50950700445414bf78ab22fda7aec55709ed3d6e68a8ba09eb326b41ad899a9eaf0e2c63a4b97932e2cc44d44847803a2e5c4234f558c7e269a770c03f1dc13d4e2f885fd08013b064c289f113be3b044cc4f5185620ab42f64f4f863e0c124a6c4a10d5515fe37f857e8187030c2c1894c9e9b119c3844ce38e4a338c5aa8e349e970e044d64f3d8f86269a671c7c3135115fe26a8ce30afe3cbc00a4f238446004a777ceef13113c564f8868313f13bb61ad8bde87fb269c31f89a88187030c1fe8f151dda)) (q (ReplayFast.packedGroup 6 0xfbc3dc8d749f0f3e1c7ae494197d62502823c6fb0c552f061a490469113222405b8bc0a0e72d9c3b55071869626c2837c0af0f21247648e89f8a0db27444ec863f13a541ae64684ed20d326fc1ed89e2a0cb03cc5da505f935e151c4d1505b9eae0c42386c34b0e193fae50688a916ce37fa571c34515c53e9e3e1838116d13e8e0868f9d8346142a7c6c9b1133e22e44fc4f8b8ffe29944018b6711472444451876a99c71b8c671487f898e143c28581a310fd2b8e5718b409edf068c7114e859c6a0c4a50dcf2700d921fe711810d09f600642b983fa8ec7273c43f876313ed018632580608ec714543b1487f90fe3a1420b84f9139e27943e4879912b6249c47789f30e8227e47be86490b86172436985b10b5e07bc50d84ec9d0b1e6443f87411d0a27e243fc87f1db71d2c4d84e85939e145c4ba841709f227944f98649188a25544c5487f868a273c4f287e31d0a182443f898a9d0b1f8c7e84e6d94be01b2729c1e105e537763f18865139d360e36d84d11f420c126afca8d0b66195a5fccc650cae2fb62da880882db0d6c0b64bcb96ae1eee4348a0c8f633ffc22a443188160fa4218424d80da2a5c5e5421d8db60f2a082c105064e01140988bf901c606d412687b1043a14442048ee08f6309340828a56849b01143dd810517f206d402283270262038c10e8f6f008a0c9c0828bf9036a08743d8824c843b07e410e8012849b011419381050262038c01e8a4c834312d42178b1b0b55041619380450c0209340828b39081e10d424a8ae8820b180419380451d7a04140d081b5010e2fb420580ed086a10cc2388e4d1f1a01b2126c221059e093263ace4d1d4e01b247ec5f30ba505ee079806711fa05ec18582011c3a140427d83ef099a21220bdc0f302f62ed247ec6db1ca60fbc47c47e7897a276a368c1071d090ca628681091fd506a66af811d8652360c63a89b10646267c4e7832d12ea0d1443287df0fea23f478181370da2133c3f38a511066284c06b858315ba3a6c50380fb1382416c28b821509d613b408e8543079a13e40d485391d3e16ac2e986bf1f4d360e191899f139e0cb44ba80d7065226c44ed874113f20d6c2a38d0e91fb267c4d88975139e0d14432905f0fbd07760ee86d911fa18b423786329aeb1b6c64e4c7186b60b1c6c183a095cf0d6c1c08b3104e622843f18b670ed20bac6ba8aaa943b2d9c139482995da266a3dccd3d0bb208241008e1b08da01b237eca1d1cd9060e0c2818306251b2e454858595761ba20f8c4ad03e21ee441444f9939e3e8c4f24497a096272a0a6c737092e31c40a6873d092e16147508ddd15b905360a687330e7a26b44fa873913de125c27c83770d4a33244008ae5130e161437e872d011a2b9c148834b1396247c47386110d963a7c76d860113c2412c31a8e8f0e12133c09b889b112a14ec3cc87c90fea150c2e485c30672072c36985af0ece13bc3eb80ab00113bce10485d4829b125c0a68c71889e161437e84cf1f390b4600a8ef2829b1ce439e8733029a31c44f8414d892e1cf483285851d42053426782d109f2281c1fc869d0dfa41a44d189a11afe2214548906b0c6a19247c589a6a0d71614750814d0dfa3e1438385430a7606745738eb9150141a683285851d420dd434e8cc920cf221437450658b0a133c50387330e7a1b8427c89af139a26fc6bf888320bf284c82f50638bea334a7dac89d10de226c3cc8b57130e17d430089e1167a26f26eac55d17ee081451b4a198c8a191c3b944979baa125c267873d0b0a3ed450c8fea8313193c0c45061858e086467083a4958b2b141884497899e161437e84970a1531c637084cf135631c43f6905f969e03ec56e4c719e6e2a443fb8c709bab133c04885850dfa2ea46ea8adc98e3161437e8c7113554176469893f134638cc4e4505b86ee0c3a82cc66f0d99415e2f785e4944f087c5134feb80223faa7b4cd311ed2368a82ac1d90449381e3708e06908f0054423505382860cfa162c2c50c7a1ada828cad916790b0e31e82c30d6d412682489a8a09f087c7fe504d87b62b7a825c9bd07b62782638c34b18e141264d08b3d134d35167bb82bf1a8a1d5a823c3470ead41162f89000908f004400986ad108d410e2ff9026a0830d140e8502f8c0240ba81fc9bb166a277a81ec1a10e591b2e0468091145a3a82153c6cb054e18b224bc4970a8140ee4998535125d40b6324899c9c93222c3744e3d986238f26efc6071c9102ee05d8914892f125c1e38dde89f340b427c4bf9864e2fe281cc9f106a2266281bc9eb0b5a278a81ac99713322f7c4ce4ff18412313a77ecd310226382a507c177141d0b5616a8203049d297e0ff85d4941f2a5c036871b05121752428ce4d1fe11df61908e368b27297c21344f9a06a164c27c85571d42132437e8a0f0a761df40ce8f87145913e681a85931d42053426486fd1dfa155c56e8851034213e27dac5930dfa3ed281ac59309921bf456e8f25082a104c6ea4ff79ffe2ecc2e98fdf1fed3e1e2e580c2909b27c44f5884d13c528be76c8a9110b240d47728bbf145e3e1a81ac9f113d6230c4f14713836a1c4a819c9e913c218fc4fa503184423a7a816c5931721389e81689f09bab389c22a8ddf00d23752817c2210bd53ed63538fb4a05b26bc4c489e3133a0b1c0f683451a9940ae1ad8d0ea053) (ReplayFast.packedGroup 6 0x696265839a81170c6c6038e4d1435005618d82e305ca005480681b3011606941f784771a6a31d407882fb04690696045801503660b94171900d0db60c6c5cf867505ae069423784791ebe13fc07882fb1ff10696045801503662e7c33a8d3505ca0b8c806831b18ea01b407882d50092102c35f85e4811700540d982e505c6403436d831b0e8a06945cf8399011619e463a828b01e219e4169824f048e0124110840b1ebe17947ff86ab029a115a0d2c31b07de11dc1cc867918ea0a2c0788234802b1b6418d85fb0c0217d40d284771a2a199c00a839918ea03c443f405d910a220c56c8a6512223baa00ac01500b9199e30085f508ee0fec2fd86751b220fac02e85df01e2012412241a5834a022e23786668113022c04480108ccf0b94171842b8db624541cdce87079506962fa85fb034a1d1c33a41a59c9a180417282e30636017407980f100da012416982450442178401e821d089a069400842418db613da0d2c1b9076206945d041b380ba0bec17186db01e6284407880eb0636403411a81b300da0b4c127804908163d7c31285e4846b11dc1f3806d00922c220d9d0270db601ac2378d9307963d7c2f18049049501761208235204e017471c81b2846b1b6c26684cb1e3607e480641b3863638c42c8842b0cfe1a546c9405d84820c6c71886f70cc2284402e8bc5162e0c347c786db05ca24545d284ff07ce0f0481485e90d3e08d45f081b302fa06760ce83b084830c6c71886671616229439a8a1100ba2f14186817d04820ec40ce839a914b199c2fa85fb063638c47d6867f114a11dc34f862309fe004444c86db09963c6c0fc80868ccf17d42fd831b1c621a8411086671f5a344c33f46679c62199c5e28b170db617b468a84fe961717ec2fa8d3f0636004434f88a500ba2c5c7c782e5122a113458548a58bea17ec18d8e311f5a19fc6c984771e3613fc0fc84cd0996229269fc31b1c6206cc5088c751f5a344e23b8d66995f11a43154ca1a0b6344c6e84c698a861c1a1d4c0d707512fce4e7854713b52f764e5854713ad1a6e34d869900212d162088f211d2d24a6207892888c311845d64af5803601ac23b8e1a94ff37244884a6b8dae373a43bc6d709ee13ec1f880f300d90f7e1ef89af0dea21dc4d843df8dd21c0c53589a114fe26ac36b86e1126e232c4428af515b22a444d88d31029a1bec4d289a904c630b42a1854720be15342a5805b101a32841ef8b45134d29ae53f89ab0dae1b8449b8903119621dc4d8814d0dea1bec4d289af13521fcc31c86e9110a222c548886f1a62098c7c2854320be15342a58db30eae258c59c86850d0e29aa59cc6b50d6e12a45ee8a6b870e29ac5014af5871629fc4d586e1126e240c465888314ca35c44d486f70dfe26bc29789a495171a042f48215168d2a0e2c2889a8d2f1a5c6434a7f90ee1ce44d847f38fe6223c37448778dae1ba44418a65142621dc4884a6f97860fea43bca7f0ed5182e022860a90e3074c1124857897a350a005c6d90dae36cc74e84750015211e60d86328efb0c8430382070efa369c2eb82e507d24032421c6fb029a210c316862b1c3201ac70a48438df6053433186651c2a386431947b3806600d418a45a78e420a9439244f3953a20645ac8a6f08450b463018b2507ea368421b85a715ea140201fca0d15160baa01cc6b1074d00765e284f31c8100560798a108027390c31640118022004c00a88431cee00743998870803b00544218e770022004c01f8bf3003a053442b87b315020b4454180391672211c2a3887697e7210c73b869717e5291e0c4875690870e2c1688a8300722ac44418a650dc2210c3914a17871628c2257c041095d24965388c6890ef29f443b487583ce130c404427b84f60922421c68117e520e6508871a8c1712dc305843485a3004c00a8011007e2ce4288858b05a21d2c43a43c58dc601ea168c3c51aea210c73b80110026005450b803f167214442bc872711521f2416885f11f110b4600a801100262494267885709760b4443b803907b635a42744835906a2c9201cc011002600541688038906f0e040b642d1898e249201cc013002a004443b8d5f00721d2416840398072357c3d9883910ea0cac41b8517148e210a41cc0150022004c6af8ee11d8600e42bc8dc51086145c41b8325065a20e465787c31aee34fa6e2cd5f1aeb1ecc52348358de2168c21a40398d5a005400880131abe249426788571dc200e459c874b1d861d042d288750dc6285c6e281330702151c41b88270a2e20d459288429abf0054009801115063b842bc8ec3142e2a8a484c4b512112d762b584fa8b4316845ae43c580260054008803f0f6617a215ac4111b62006c1e285e50bd2281c15a8ce8820f03cc244403b8212041c80f803a8a1314240d19000992b127480081a30a1d028e05183b098630b8c25c8e871f392fe62088b6d19fa12548044a959c5e302a30aca8f1c3e17a22ddcad1190e04247394465952a1ba21f0c4cb07de13fc61885d882c7250c0a6895a800f2a4453884bd00521c1c274827902c611943b7875d00b61e34406885f0c2a001c06d8bf91abe2022003c0070b760f8230aca71097a13a423287fb07b60f3c32b8bf901b602ac40486151c9d2fe653884e908ca32545fc87508f4f001c0558e4f0f4e121422147b9898e226458186dd124a))) (q (q (ReplayFast.packedGroup 6 0x304c3e14bbd89a613440434ba5882a12745d0484989ee32741fb8d3d1cda21225c0c11d1a912dee2cd801096371a0410a8778962f11a427d8c9d161703a40434b098bae175423b8da4803f12f428b8c8d09d2378406a80cd003d2c165e48e150c5d09ee26684cb010e0fd46ef41f783ee09ec79547bb88160f9c21646c193ea27dc5de89ac8b9b00441118e430d420ae2049c58d0125172e1118c010bcd13562098a1a885f143c284850a836702dc0d9866d0bde3f74036820d0503131c05b41b3816e06cc2fa84c70342083436c846900d608241408c4f07de10bc0758b7b09a910be043825f085d11a670e8e6085030a0405b81b30be6131c0d086d90bea01ac10485d907de11a45f884d5866a0c22234c06b0db202dc26380eb09ea021c21781d904b611a420a82db093f004424cc58d155211e60cb85aa88d3142c2f6858b12990a0605b81b3098e068436c85cb0b9a10ac27b8f5d01d638ec23c8281085e021c74383cb0a16126422b442f83be17847d1850e836702dc2638e9303421b6410683ff1a7a10ac07581b30b1629f42858e87082a080473185d700d613d416d85ab032e1cf40e1442b89f638f471d43ff8baa174c10483f700d90836079856d09f506ce05b81a10db23a4c0d980870402369c2eb83f7041a17942f38415043e088c00882db066a16345f881b905fb13d42d5420d98022534355849f0a1506ce00d83ef09a9068636e8175913206ca05bc42b047e02dc26884d3010e05d40d085f304023adc66d85d5008e1a0431a8435094a1b0468088a4834310ac11f80b702ea134c26882fd0342144456685790b1a3cd4340820c834310ac11f80b702ea1344269808708d217e445282fd0c02011c26786d70a0a1eec0ec81d30bbe043405e808f032e0cd40d0874707fe114c2178633094a3b6468089150a32401248ac9750d0625b23ddc0b70a0a10ac11f817509a2134c04384690bf20bf430084cf0db61b5c2f687bb021922964b7851913911eee3408047047e023c04681970d5606841ff8453085e12943dd87470dd2220c5328fab0476340432489730a3227323ddc3350dd236fc44588831e5e21bc53286350d6a08ea17ec23f085602dc26884d3010e11a430080470bf205d436b858b1582229454085ed0d02384c39e819703421ccc1ff8ed9085e129448a8d0112dd05d626984d1010e133c36b89cb13ae0bf456081750d2e27bc3dd89e108d2229454085ed13d21a0431b873d135a1ccc4fa8fb51b7122962ef903d02191eee5c08eb70e7a0cd20bac4cf13ae272c26984d1010e27dc0ba85f304022e0475b8cdb0baa0cd43408f130c6a1d1c4fa87138a8e0e2c413417589a61344043817508d336c42f4821f008d05d64f089f705fa2b0407d84cf13ae272c26984d1010e17e430089ef02ea17b40e980bd066a1dac3a387ed13ea2a446e141758dae17e43008987008e27bc4fb82fd15821344340846913ea1d1c4d682c702ea10bc25287bb0d7505d61ff8b1b08ee068438d819702e911a64f084cf13ae272c26886490a8e36e4714889b113a12943cc886f085e2d5c1e683ff163626b42e48069075607846c442fd89a6134404386db0af216242c6858b002240044448f3513ee17e44f086810d4230044f789e903c218dc2d68f13160902de215850f0a16068c2c1858b016e0432106c6e911062994106851918a6273a106caa312e902de11f8b090c0210ac285850f0346006445282e5002e222407d80b713c2272c4eb820d13ee27bc4fa86491b7241cc44d420d9f4a1d1c19a40b7847e2c24300842b0a1e142c0d18019016e229438982e5002e1ba444288831522299417e850f008e142c0d18019016e0b9400b88890616083403583ff0b4610ba17ec0470a16143c0d188890af20d0c7d2833505fa2fc41b48365161639d42f682251836024431784691afa10ba585c9111dca27e2584c42b1437325428549158a3241744e648a58bf2211a389c42b0a1e08fc28581a30e2622262f988468e271c4c215850f0a16068c11f88890c02211a444c2e5002e0cd44444713802e10ac287850b034608fc3898047108e17cc452891508ee2f4a48ac0b705ca3c2a452c28b0419211e24e90008e270b9400b831b0e8e1c4c33a85f51c6d1c4e215850f0a16068c73a85ed044233a20d9cc31036502f636d80bc889b1a744238a808857104411fce8312e2272c28b89bc847728344f941a58dfe32ea0cccd8f11b500f618d842b01c600f404382e31b7900f6209842b01c6005408287470cce34f47f1831b03321a7c11c85ed043e00f4226821d0609066618d81a50bca17b4110823f0476066400841a58856005408287470cce34f47f186230c4a1a84008831b034a0c1436d821d19e9069607181f905f6069404346bf8d3e19e6350801088570c6c3a3866718ea11bc69e8015020a3f8c18d842b05ca0c1a11cc5e5047217b2215c31b1f1e10ac183466780d2019c1b380ed1d8a19fa26ace870bca3e5c804423b844208ec38980108737179c7fe86aa83671b6c1718f00834b134436e408989ae1354043401586360054045847708de11e40d981a506d20c140fc808887331a0c4f741a5802a022c23b847903662e7c18d81a5043e07e40ef82350cea189c3fe42358bf60b5c12341b381d6133427f41a5802a022c23b846f01130694043c0870111) (ReplayFast.packedGroup 6 0x133c2c18a070a760b6c0b585aa98f701ec4b04c018cca2fdc0d240e981d2267a5d3c3431ca52c56008869f16292e1e369870709be170a226c87b08992ca675b8eb495cf005483143eb9a520fac6c2862a943b28741884a1f83da27fa0ecc1d915ce1cdc50f4ae78bfa028250fc1d9143e2a140258b290e822b9a594c3251b6616a45c14ae7943e2b6c2f889f103b227cc4e4874b135638d4545854713aa160c28585dd069631e45488cc91dc92a2e4f889df1fca352a50fc9f30422255479d49ff84e60d6c5f546ab966232fc41b450793e6135e1088f3a83b30764192832b0e6e08444f98e35012a134e2fe841115162ba20eccbbd09a61b6c36b84bb11022a1c4ef84d70212141c35585ed03a6076404a8d83061205dc50f89e70b5a1cdc3a58211042a38d460046ab81f61a04709874b13e608444d58e350e46342c45444d7910226ec26389c9150e277c1ed895500961bcc09985a50a2210542ee81b713be131c4e484cf13aa1a943a089e71db227c44ff8db884231b8c4f9410b931a0e044cf401980322a144aa85830aae235200cc955003102866df8ae880331d243a586ab09ae006400b87411db22a142ff814d0b06281c56e81a91d3601240858f57072e004411082b1203a0ae41248681042201ac03384551e8e150c57389e3139a25cc4df906918f2145c0504ae79eae1fbe37188268d570534355801b0bfe3a1c18190070fde17a2355c5ff029a021c827821f0bce1aac046810d15b90b9617182e4949b4074124430388261792144c17705120c0c1b84a218dc63e9a470c0110212144204ac2dd12aa1d0404a48c9842a416a04ac2dd0e96043c26384cf012a26344c98977133a1d244cc82c70e6e26442a3898d11fe24cc4cf886307021b8c44a88a114ca1da43e18aad0e460e940af857d0d16338204ac2dd021e131c26788c911f625e44be892f12fe26242a387490e6e0d6c4c2898b0052343c371838111362254068809516ce29943448f6091931d2446483c5098e133c2688737139e276c4d889f90a8e0d6c3bc8b3113ca226c2f88a35119b1f8c7df48c9898e133c4ea89ab11c6246c4a789c913e21cdc2a389f30dc62b9a3bcca0b06b62e1a282c6051d590b763a5803f807e140c2c688470bfe17dc01f85890b1a0044282850309a613448228f350d42233201fc737098e133c2698bbd0db6293447087490e821bcc197821f0ef2047434082dd0d5600fc2e542dd977a2384379832f043e1de434084c70e6e047436d804903ee1d043a484cf20860b74124803f83c23d5c6e6803f12e6267450683450dc628e201fc03f11922ca42a38a209653235c487894313261b8c0b7403f93220d6c01f4a219652218a470c737098e2ef40e284cf0bee17c42ff8dc50e8228842838f571b9a389c470854710c63b0444d88a10f922b3c3f1876920763c7c7058ba711f6257c00f897a974f36bc4a4c2c70c922a52466c74109761cdc263900b099e3b646d88daf0dc640544a48c7b119a36224a4cc5f1292323a510c5ff09761cdc26385f1201617dc2698a4d099e2ef436b8a210bda07645f08f571b9a36c463d86e318c23ebc02f8ba6944337143408f571b9a389c4708a210a8e0d6c3718094949b023c5264c7ba0163b646d88c7b119a32aa63dc997131a26646de8994919b31ec4d189631342233461a4c7b86b63b94273889b196e277a510c999056625dc63d89948f2f322c2a48a210f2d23264b489610a8e23226e6c9a312c6268428b89a312c6263474489a48d4b2ef436b8e4317c11a8e35186a50021293620a810d0a21253610f8a4c8fdf2534355808f0fdd2536733894c85cb0b947438e2090ff142c287887f0346388c27e4dc593a226d44bf899312d20ea44e14dc3932612f44c840c5818a021a648cc9113291f9e3f389ce9b7f17f42088a07094210ba6dec6e300bd36be30787371b5e1d044f14daf934e277c1638add13a227946de89c50a8e269c78282af069636ba6dec9a7058e28ec2bc8f0506960e843ff8a651e7936c64c2897b1302257c4be897f1312260c1ed85171d652a962678aa49b43262c6c9c9851b9a260a2cac9bb137216546b848398dee20e257cc86f15f136461908f669b130e044c64b2586462c926becc0f1fee2fdc29c4a418646081c831824f050e081c5204d7788263ae26bac01b1f710fb62e983ed00d928ae5158b009ad31bdc7db4d4385c6344e172808681cf039c0434b7b8ce63bca214c4291d91163e2c78b7a98330c8c5fd4aa7864a2a1a507c2c706960df45538b009093104430a40e9898e16e430880e90c6a3f4c33289f906a21d4c44d87e317b63962074c0e905ce174c1fb884913f21bdc68985611832283c66c48498baa07842638d4312ea23242a184fb01de03944244d4386a217540f080e91316131c70b89c105d61f9454e8d3f8e921d2c4f98b01136103a62638d3f0ba617541fb83ef03c208140fd806d010e03a427d85430aea23244fc4d3f8b72184431a8fd30cca27e43a9889b0fc627e41a882ed018e34ee70e8bb49a27174c2ea8f2f10f234466be849b0c59037e09081230152037a64ac01b002e3e842ef85d498a72ef436e4c4f9a761c1a618c5b10435291e401889b1c16379c52343d38eaa0f4c3ab4c019a220c425fac62d093618c25f8c69f17e92f8626884cf0c5a18cc237845297a7)) (q (ReplayFast.packedGroup 6 0x150c2cd857918be133c56e86ff07122a9458180c08ecb03ec56e81310b362d6a2d2c5ff009617fc3a081d90e6e1d9476f89e318162a544018d0d16ce16923b2c765058e262465586e3113622545b38a650b4a36823b2cf57021e28b41a583491246255c3718ffb0b4a2d9c40188a9074a2ab458c852719c11696555876b042a03ec5f88765026616940db85110bba1a92516c3a1100620043ff8b6715221fdc5328cab1246255c371876b178e0e4c5168a0c856f1d0415b4a2d955a41ba15bc2b70e9617fc09481d90e6e3d5c5ea87ef136227944cf8ef713151fbe1e2822a856f04a404a87370e961d044ae81d91eae2f5415982b71f0a19244f283c513290ade4508a910ed231e48084129812a076439b8a790be21d2c3a08a1b099a105449a82b70252150c2cf8e1d0a1a03ec0848f830022297c111863516fa3d5c3408a6b145a008c5e689b10fde26ba5e6cbcd131624bc47d8ecd13112f367ab8c7119ee3e2c4fc4a6b931a25dc5e6899c82531d0439b86f3099a025450d84150e9629e45da8129018e03bc072858d08d2004452f82230c6a2df43408a2d131a25dc5e5899e945b3d5c57689f9135e26247c58cf6856f17c43798a79099a025450d8415126a35b43a0874b0e6e409451a81ff03a6075c1708b7d0dba0adc24c8a2d0cf7173438041298a1a04a42d542b7946a075c36e81ff0b3e2c742868a6b0ba60adc2e6867a9adb160c56e8129024e16ac6788bf7163a3fca3b2c7650a19357e2a68772856f0adc7694cab8c92374249acb2305b524765488ad91ba241244d1401f8a8e007a476c96901ae270a115c9951332192448e8f850e96266448e89950c921c241aa88ed1a5a24cc47f88c7133624d41158e63132614bc5b1422b92ee263c5b184d90c9224cc47f88c7110a222c2978ad910de20644c98cb51e4a118c25584030b921af41158420926b266c3708999132a1924384835511da34b449988ff118e26442a78db90eae264c731898f1afe220c6558a6514261a2c34483931405247644d8abb126a22843b4899912ee2b943a5898c89af1c7426b40078a8e001a206c589081924061c28ff48187030c7ae43fd8e060ff47a3903287fb3cf43818901123a0ff4381814d20da1b84374888511062a445098ee70a8e2d3c6b68f0092033cf41fe8f551202045c37449018d963d9c79e8f5514621a041fe87030f861b845568f611202357c78d857d0a4e063c8368abd190e3bac77c85150a363c047b18ee09abf3cf47aa8a310d020ff43e1857912020a443478d5f190e3be26afc6e5082e373c76e8d5f098e3a6a7b3cab11106284c6ab8f3d1562220c50986e11eaa2ab47b083931e35373e28a851b1e023b842c684c71b9d3d86329864513b93d1e3a489009a1b34344804f3d8e9a240279dca650e513cd64418a130ed53cb64fd850f0a16042442349fb93f62ef201dc413082a00ea78dcf1113ba19543b84f118c8e18fc7f64f01938e18fc4e24ef9937218fc4db4eeb9fce2652770c96d0c7e25aa768c4c70b123a6a764c76f00c207bc2e44ec588ea0fea760c52703613ade5588a931bc9355e3708d569d6715f41c287249d5b0d6c0144d2583c23492280c3010412174470e85009d2f17541ff820904022f42744c0410be22c045ac81e1042a17545be86350d02209a743c37f03560e92742cf5d1c3a1c040fe825f1da13a0e16882b49cef2c0c0434e7388e21242736cd430db913ce0208a9d09e630945804af384622bcc2114e638822133c2c1850a85bf097c1478ed105520b7a730cf2f1fb5138e0f384e318c9394e24682990ef539066a1830a96db19340f58c62886712f446842b59566011c5b685fd082210cc15a85a31741300e601820101d538fe2c6810915810e0e34583830e4538ee3748a931415001e5388007191938e606882ee89c71b4c2714e2f8f82086a1e9cc850b8a170c0f383d2944303ec2bc86e30e3a1d1c7ab872511522aec3748a211359389e69e83fe9c3f1b5c2ea83ff041203cc27d85751c7e1c0270cc89b112a2d9c5328a0d12b237fa69cc7531a723d926efc01519a5373636b8dc58822286a6dfcb5d0ad603bc0a78a9708d2297c07246278db207ec10f85d50c4e077a6d8c1a31ce905160a280c489230b6c24885891741134e37184d28f2f03543cb4bd38dc62f4a0b7c21102dd20de3718836968f1b8c5a34b1781d62c5a685c2111d0930563718c14993b14546d84bd181d6342a226c69d0899141600d85048557006c75641a9829a06a2153c2ab054d24362688bd089ab0b8c48644cd89a21352265c69d208d053e2658c9c81d7132c0a7408781d6021a0a2c145010d0386070808681cb039404340e381c6021a060c0c1010d053e2668086814f029c0434017802e053a0a8c01702a1043600b810c9b7b262455c89be8b37417c4d245998a22143c2cd85990d4936c625e854507ae20b26d7cae118f136267f489cc9b0707644b74d4b81ae145c6464d139df227e20b7c8e31236253c4f889f303b226644b78e35135605bc4e44d0b8ada2c5a486c20103bd226644c890d010d32fe69f8974996f1bfc5528b031a252f564fc86e31e212c568138b14857b2c6415e8bd49957222c441886f14ca1ad458c872115de1c8a0a4c149010d039e6d380e7060d30060fd8f2c82d7196c3328bf70dfe34f43318c01089e) (q (ReplayFast.packedGroup 6 0x5a656b8b588277030c34186f30e96317c26c874113d61a24345813b06463bc44c186e3058e05a440087ff1522299429986b10cea1c5e1ae8c048d63054c1af87091dca18d41ff46759296237c50a8cb48a67193c5df870882d32efc1d0413b81861a0c379874b18be1c7448a874113d61a243458c8f06b604ec4508769007205a4064854b0a6615343b885a986fa382a299c38503563a020b4ccf1018e2bb201cc6b10c9e194401c8ca303561dc209dc6830e8227ac1ad80c30d02282477286350d5e2a3c57888c308062df42ea9019079a08dc0f089831602010452940c993aa1a0c4e940c38e8217c406480190be203240a69017027619d476c85fd0d0626ec0b4891907b6030c4e4416990a6206c064813b0d06133c2ff89850bfa26ec6c180410be2053480b86750186160c28590030806322209dc5f10192053480b8ed90cea17f42ff89e713d627b40619003027616944b6413b93720f6c4c180410a2e133c2c1850b0806108c40a874b123903263a585f10bfe17f439b85331e2a032462f89b0819317c439b90170bfa17fc29985ad1db216a448d88e3129e360c4dd898513aa27cc108868f0d1a1c5c44d8895113e1e645328dbb12322d44759830103ca07ac1e8877f0ede1d641af854d035a04ec06481688e2f36e403489c88b5317c439b85fd0bfe14cc34185a88a671cdc80b8ed913ce27ac4c189d3135227b4344868b1956279c39b89ed1372226c44e88950f3221bc53287a9175a12ac38b85c30b9207ac29986cf0a9a285675987708a6716bc369894b11be245c6fa8eb30ee21d7c5018821190a110c09d85328e2f26e41ed8069138d106602082c70b5a10fc5d783d907b6226c44e88a10f321c5c43787691b762eb465181eb08321d743ab878d140606ac06f4019829a00643a0874b0b511346268850b0a1e16347cf48f987b62462461c5f10ba5224e6a18aa4843b2a946a182e508a2104c7a9821c91031a0c46144e58b12004226dc4e509b61e02180ceb30ef6358c449416d8e6e26ac4a788e31236360c10889f306fa3ef4139816d13922d9c68581111f162d0216fc4c705be0c040a78f3309f50b7e263850d0a1e22041fa83ef07ee01242cf84fb161601b454482de9103131c286859f09ed0c06263830109fa23e40528f3286030fbc1fa8e1d0b3e0c045d047ef87c2082455084fd060e0fbc6a143e186120f8418640dd81ba001476747658d1215ec5514731856237dc36646df95c2290a1f0c3e11a8515d65e2836d0aea2f1454b82090dbe0c2c6a183ef0bb11b7e5e282090aea2a5c27a85d88cf72b4408488890a15121e07d8b4e81071d24094400d83fe266c370898d1266231c47f8487001a267437488851106223c5488a650ed2020c36f899e810726340ff899b090e19ec006899d0dd2221454886e105662d3c01480fb1d210036399898d03fe266c398899912ee19ec24386e112c224cc47f899f0216020c1b586810d161a243b286ef1116220c4478a9d14ca1da43928eb30af201fc3db800d131e01045808bb116b207d410a85b90c1e179a006c411158200342f647659336146c28c898f13222e445108a548e6319ec24381ff1336011c4b089770e62267c04187650a36263c20885f91a091d9637086810eca26544c6899f06d6042c3568933118e23fc377888314ca2ab4759905b05461dfc21d84c31c0d1d964648e0e8cf707fc3f9899a890f264c0ff899b029a042c4b089930dc2398c56e898f01f6285444341ff865e263444082dd0e6e267c08581ff0d02121c4c98749191e267c63c874119922672243c32f12c2121c3a48998890f22043568487150e01a2243c51d1102263c4c88dc30a2e2a1c4ca8741133a151c42740838e3a042c04141ff865e1c7408586e30e92266439188ab10de2a1c4ca8d330e8240b20fbc1ff009217c454385d5065e0a1c72a821f03ed0c060248e0505bf17c45438e69203a0cbc110825d840a092207ac25d0c5d01a626385a505be01a42cf85690ada28ec5d086ed1a0613f2034c2df0e821d2c26385a50e6e346c5da80c706020f041fd806901ea3ccc51d8a890af239a424390431db219ec67188a9114e1f8c5488f85133a30ac4d7467b93f22bb44cf448785be1d0439b874b090e0b844cf44878e821cdc3f78bd4860316945da84c70a163dbc28742e193f226c44f289f30ef2262a16fc4c70b4a0b7c285850f0b1a167c7118bb485bf0b8437984c7099a10546a182df1a362ed41fd8301010e11c42e5849f0db90b7e2668d4314da1bcc3a084c70e96169439b85430aae167c2b48e1d14760fec07d84fd05fe0c0404386dd1eae3a14380821505be18d42d4867b1516121c4b98e191ba119ee4d78e191f21121e37183171c321fc43868a9d137e121c4c445a98eca27ca170c4c705c213f427b8741098e1cdc20985e11a86021c74286dc85c31d043a584c70b4a1cdc68a83c100d615a423884771a862ed406180870b5216242c686dd0bfe0b841cb867a8b53131c106874b14763ec42d545a5856e0c9456d85a5098e36cc74e80f10b52167c2b48dcb1eb5169615b8aa7056e1d0456d874b03b21cdc2ff85a50ecb27e44d889e51292262a2d2c2b715b617fc0258741064a1d2c0ec85a5134e26844d789a30c920f6c51687990f922d9c2e1876b0da61d92516c9af113622a43838911141a) (ReplayFast.packedGroup 6 0x27da386c14d1cf2273a2b2c14d0aca020c76a8885152205344cf85430ab62cdc4fc45658aae17d42b28d9b17ed15960a685f50aca27e453c89f7139e150c4e085150e1a27cc47a8bf713da081438bc16b1fb51c362fa8dd48dfb345c18580c7107e2ac2378cb9114aa068c08646b1879a23f233acab10cc7298c35e45fd8a86359a2e5c5b10f05169e5158b9c8a67039427e42df80360b7a15ac4e70569116e3248707112a299444d87c90e421c942d386890316280c405853308b60f542214533887e13bc0558c848a03274c2a389c689cf180c0948047010610442f48a8f106a144410a868101f63faa094c1290c0633f4208849f9c7e1a7c73e449b9a2218c20a2ce05028902862fe84c7014110667e38d4287370b640358b04865b03c43f742a985520ec2041c08305c31d244f941a58c6a1c3a041c74b13621ab4061808313ca1d044fc82e11316069400d832d133e0e6c20c86350cc617c41fc803909ce10ae3408b7c88330e6c19681a500361ab4061808313ca0b842f888c30baa2c7478783f910f2074c797862f16463ff4350849e87371ab4061808306560cb60d2808313ca0cb41008d22834b1ab4061808313ca0694196841907361bfc7ed80890dfa39b220cc0eb02f63a5c23486f104121fbc2ec83ef010d0e6e4ed808313ca1d040d289f9139e1f9c2a385f1139e0cb4356808313ca0b844e0898b0ba617541e681e10b4a25d465f85171d2a1f12196c74b13621ab4061808313ca1d044fc82e11382262c31a8d3d02d617c4553817b13b625d44e785170a8e13cc6da41a593161d2c4d882c70d5a030c04189e50e8227e4170899f06b6069431a8d3d0cca17c45e89025184e2f3c1e08b64834b1ab417085a5010627943a089f9133e262c17089c112ea06942ec81e11a7e28943e241a592ea1ab4061874113f21d2c4d8899f06b60b844e0832d139e3c3c06b851714ea343c4ed854303490cb635680c301060cae4f285f101d1020e04186490b720cac35682e10b4a0b8427c89cf1382262c4ba80410a2e1d2c4d882c71ba239ac44d8681159e205c579432b85c21ab417ec5b900d10b8617e832b0e921d043a582e08657267c15ad02105690bf64c5874913e61d2c4d882c70e8227e417e899f065618d454a432b8bfa1754100884885fb17f43a089f90e9626c41ad898b0e9227cc1638f57152a2e246a642df8c5a18c424d845283b71b8c80941298c062a1c2088bf9201204ac24e8a5681871d044f689f313f218e40ed80c3113a21bc44d87e3003204a41958069056e01243a582df05fa262a16fc5f105be087c0fd8a4d07350cae3a58f8d018e2ed42cf8b90825327b44f989f903b6267c06188a10ed2226c3cc812913820cac19689e514f23f844c58ae513610cb64f98b9b1fb2262a195c9f9133e25d43a589b106b63772094c32b13b6273c4cf87c9082e1d8c0948d4b12e90cae4e7899f0fc6398c4e083510ec604a47e843258c1a2e020edc01913da030c44e886f03b6262c3a089f313f218e43a582fd93e62d5c4d841db98320c8c061889b0f3227b44f989e51a92270459e8069139d04ee27483cd1185030e04187030e96173a041c74113f100e62eb81d3184d00663a580c30de61cdc04180c30d020c0c01c8019098e2ba403485e7174a24d409d8a3b05fa2ed470e81db05be03042158e9683b7076c52f842b03ed0bf67998e2303a6065c17e85d68277167c7618bb50442088c043832e8033030c3408ae9018600e43a0813b010625d408e898b139e27e478389b11382145c00c84f3113a374200cc13b0072030c1958741010625d408e898b1382273c4fc8f071362256c47789270d0a1a1c80b82e10832151c00c89da81071d04192832d0d0233f401c8737133e020c170432b80721cdc4f6411395ca044c38642d1977a17942f384151e4504ee01c873713e500e601c81150e8227c208ac115200600e438e813b191e279c6c180d70e061c7410890391df62ad41c587e318b104ee01c89e70d0204ec5be82150e96317c38e8e3504220c44650834b16ce316209dca850e3a405c08a90030072076415a901907b6360c28b89e70b5a1c0c76c80c30d02261402085c310a6206c5eb8422822b04ec01c81d90e3a030c3408115191e1bcc18184c71d06350c1068069151e1b7474b8469082a14042158ff3126a13d4043849902db172c0084115873a05b401cc0c30d061d044f580390de62554195898305a2317c3bc86e3022a3182168c71d01862b6c647411580721d2c62f86830e8227ac4a588df122e1c743408aa716fa323c10a8ef1143900e63418039022a2a144c141158d061d2c62f871d122a0454801874113d6252c46f89170d121a2c77882d116ce14cc4008a911bce062459587170ee114ce341874b18be1d0457289ea85a30b1c4018a471d0e280a01cc11520061a0c38e89150e8227ac344868b191e3de401c813b8e96317a01cc0d710ca2bb4570880100710456341871d122a1d044f5894b11be245c3a58c5f027604546478b9711421da43718381106e2d240888e80822b030c341874b18be1bcc1918983058e1b8c778813b0e3a24543a089eb0d02179c10a82d11db21c1c44d88a1159e2d9c3b48b59062e04541d242d18d06030c37986e30646260c3a58ef10276317c38e89150e8227ac1688e97203218d4744879d0e0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc36f81e100fa27cc056898b1122279406581530cee312a069c51b189a1bba065c4d700f201f44fb86e1015a2b841a882ed0dbe262c0f181e91122249c01280b302522a443a9870b08ce1d746c6883b067e154c068818a815b01e426b807d13ee089c06e8ae115223d1203ec0cb1522135c03e875306a21c2c23386df04ee009405981290fee247c4d6837d1eca2c1c0e4815b0eee1d743b7885d107602b40698809186e1822069c4d700f23c4a056c2770b7a185c32b407d8dbe0094548875306a21c2c2338277025201f406580d30eba1e3431a84d7016627bc087807915c206943ea8f1305da202427080ac81a72b845f1407d8dbe0094059807909ae04a45708a9106a21d3410889ef123625bc03b87530e1601f40e880d304ee119c65a41a583c207b462589e081972b8454883510e16032c5f180dd8dc204a436f802515220d44385875308ce1f5440484bb04ee2b8417684e1196a01f4424890a81971b7c548875304ee0d4438584670dc2009405981290fee2b84448838b160e0bb45f18d8d0196138406e407d8dbe2a443a9827706a21c2c2338025025201f46af418b8046153c27088750ee503762928cb481972a443a987f710120e2c30b8f6481672a441a8870b0166150c5708cbc8167135c03c818b13ee1b8c548812909ae062c47380790d5a272c7b487cf0f3e37944fb80cb06a21c2c3a987f715c201dc05982f109c2034406e8809034a0cea0c5c0cb152201e435687530c922edc1a88bdf0e161fdc37086df071a273c03b80b302b63c7414e81c911821f4a059c02515221d4c32483510e16119c5db8bdf02521fdc3ae87770faa1e943db87d7101207cc14e80b303150e3636f80250dc22a441a88bdf02521fdc5708f690f3e1f3c14e80dd05d9062e0e48f3081bb2a446f283510e161d4c3fb84e101a220240a1818b01b906961c6838f04da414a06ecf65160e1c9c13640cb95220d4426b80790d5a1c2c3a98467176e04a4570851d005215345ee89cf11a6242c3b986e100ee0bac03eca9106a21c2c2a6875308ce04a43fb883511e901e609487f715c22a441a88703029a1ce439e87530e16119c44f86e114b2290c1768be304ee1d743bb87a50fae01f42cd80cb17be0a740558079028600a467786e880f301e41bd87671ec9032e4ea8029139101f65708a910e721cf444f8a5906a21c2c5f181290ea6119c521827700b6217c3b986e109b232d403e891b13560cfc3f7865680fb2a441a8873d0e162b8444f8be3025229643a98467148609dc26c8cb50eee1f5c3db875d0f1a0bb406381e10dc21fdc5ef864901ba0a7429280cb1012146c08c807d034a378c374429d86a20cec78e829d0ecd032e548875315c2227c521827706a21c2c5f187f714b2119c094875d0f1a1ddc3eb82ed09b22f7c06e8649196a1edc02d880d0dc21494404807d0396032c60b83e3006217f2065c35115c22a4439e889f0ea6290c13b870b17c61fdc52c846702521d743c687770fae0bb426c8bdf01ba032c1dd87b700fa2ac444588190c92031c0f086e1076e339471681a5934e06944d043bb95221d4c5708a4304ee0d443858be308ce04a452c87770f6e01f401b83bb193d227e548835109ae1c2c0a68ae105da031c44f48f58faa202244fc543176a2f7219fc12915220d443a9870b0a9a0cfc50c48759a3e2022424ca9106a21c2c2a18ae118850cfe23381290fee0d4419f883510110cfe2da8647067d20fe48f88e714090cfe3fb8c2d0c2e0cfa41ac5250986072478e433f982e0cfa3f7c6e115c20d4459f8d8b10e9135e39b84d68fab09dc738807c89af135c0ec8a9113ca1d4c32482e0835306a40ec8a9106a21cdc4ed8029139d06a60ec814d010617fc0d481d90fde2b841a884c9188507660ec8ae11522330a393c0790285135e1a88a910ea618d457085f1185107663a584d715c22a441a882e713461c9c176889101ae25e40ec89628e4f2b845488351134e30d461944d78e92135a304ca9116621fdc1be8b0702b6282423388090a4a154a26bca9116621fdc1be8b0702b628242338f65166604a4570835105da008c05587770ede1edc3eb879f0c121c9c50582eb0392135c0f94727939221946c144d79662056c1be82e7044e135c7768cf70ece1ffc03c868b14ca050c29087268c132b8454883511662150c65e412995c20d445ed812887eb161440142b78c9219d2094ca910252330449f412995222cdc57082e70a8e250c0a683f512a61f5406b892b0c12251c3a48129056d18265708a9105ce0764448892e83b318243a581d90c923e123eac35105d901f62de807c87eb2a442a381630ea61b84038806f009a1fdc570835107160bb47b28b0701a213840a188090f4a1f5413641a587ea359c2a181a50bb117f61a882ed018e21940658891168633ec64f87ad1216244c5588075006600dc445888d103229440908423120e0fd40d885fd16610ede1db8c6c8fdf155c0a680830bfe06a23ceca830e0d1c361a584648acb05342ab89cf0aca26c42ad879d13ee1c344cf8543029a27e46a987e7899e160c503851513811e760a680830c0a2fdc6ea82050e2e030a2b2c5650e1b150c0a68bf70ab6155c2ae820913f2273c7ed863502d619dc06189f70e0e226c55d8d7f1cc627022b2c14d0aca25d44cf814d0ab6155c4fc870d0e96) (ReplayFast.packedGroup 6 0x6cc2f980ed16f609320cec12702a624ec0638039033a03c449f8e631c7e250c2a380bd19b617cc34d8277129d06763728097013224ac05b8a550dd203ec4468a510235054e28a851b0339049e01c812712ae0c2c1a1836903c624da093c04f00e60144038804d00de1dc4374888515220c2c1a18b4d0e122f7c4a386351896253a05ec3fd0f3900e611380bd0072054c3a58953012e02741408ab1111621bc40c812708061094208893a85fb026c04e86810d2a1aec4a74127987a1794093894e8503254c140893b0096145428d893f12560bd618e81c117050a0614084cd0822131c5c88dcd19ea211a140c0b70822127c5744153817a0a044a98153128e09dc4a7865b05e3312c170c1e1056d09de04d809d056e1ba40f0888b15f217520a9c28112a609dc4ab809b013a1ba4445886f02a630fc4a7415381360a044a98097017a054a140c27712ae1d244a789370502084e1a58fc4807309dc4ab809b00e601c40378051009a02740278213129e00e47f686490d7a09dc4ab8933025221aa116c6630dd100e6109894f007224cc13b8957017a026c04e85d50c6a01e443586bc842700e41098c51128d084e499827712ae084c10a822d02521f12116c1ed0136025c1164213817a296a01cc933017a089c039807100de0144026804f03c221e401c8fed041e084c0e9806b05160b844a78695160a17aa170c27712ae02f404d809d0c920adc17889528073078413b89571266026c04c8039126e0d6c15b83a712a6135c400411d8cb60b846794039844e21e449980bd023a00e4679894e807324cc1138879023a078413b8957017a026c04e82b712a6230c01c863505e3179c34086b909ae21aa08ec1e10ba209dc4ab80bd05c20adc4a9822705e205341e2811c85e3126c37d83c501050b8634a8bc90c5e11ac70a8c3c856f1ba452e8c7284ef09dc14ec74112a50a0605e809b012e200c4028acf10de0a0213bc277129e02f404d80970dd2222c4378a9d05032dc44ac823084ef1cfc4a980bd0136025c0a9c6e911162a74118821514b502f6027805100de01c4039804d02a63fb404d8099013a02f44a985f7129e1d044ab86490e961cdc49b80830d7a21cc3b481e987020e920eecc3f12ad049e3408b70817b1ba44458a9d009e0144037807100e601340a98fed0dca089c04d8097207608c4639821503c202f40938ab11116220c40c8a65142607a44a7860f04ee0c2c1a181dc84ef350c2058a81195a256a0f4c097013a1a542fc8ccf0bd9077604d809d03c624dc1b482b712ad049e372812706160c241a181dd03c624dc18e828083c71ba455b8fc483bb1b8436e8bfd0dfe1bdc4ad894312ae0e2c5b18cc708c906e61f384fc817b026c04b8231042a054c113903b017a049e36d8d43082617b42858db10a1d02f60638c7303c2026c04b8231042a054c113903b009e0144037807100e601347f68099024e0d0c17f80bd156222144468ad914e22944091892b01e224fc0dc85c109da12ec25e86dd0dfe250a0dcc09b013a003c49d85f90cea253a05ec1b9154a2fc44a181dd177a05ec26380bd03be24ec71f8e4283bb1b8436e8bfd0dee256c1c5895716c6331c3ce412798e6078404d8097046208540a982272076013c028806f00e201cc0268fed060a07740f18bf1024e03c4495851b127629547b78b90824f1b9449f80b70a2a049c49d8ad11c7e3d045de41e3818e025c04c809d15622214445888d15b229c44378a51024624ac078831d127e24dc007893b0bf22eb44a741dd818e025c04c86350b8206e4558888511162234538881914a222dc09185f91256253c0788649127e255c27886f717b106e63728bf1037224fc05b85151276104471f86790bd906e626380f10dba24ac37b851b12ae24ec32488f3129d0696078893e833b24fc078892a82a7054c2f985ef129e17c44a9809b012e0674558888b10de2a7411882151a122dc20cec93b12a6026c04b817b0a16143c2c5858d12b639d45b185ed1116085473741538bc2177411385f3009624ec2f785f10806254c0a9818b0a2a146c0bd893f12561b742098bf1033a07740eb8716833b03947c1853309f616846ad418b812e0274527842482f71454263893e82a7253c4a9809b012e027437d895b16c6222c4378a9d10321af463984210c6a319a08ec11d02a615fc04189f701d2224c4cf415b9a86022a0a9c74d0aca27942a1808302b627da08ec08313ee05ac4f2811d0a86054c0adc9f31ab2155c3f389ce82a7157432f411d8e9a1bfc08e84cf15350476267816b0e061bfc08e867f089632ea08ec11d00ce0a2c1b2815302b605ec2bb8ebe82f7067c1c48ebe82b71bfc17a86dc82a70a1c1b28e31194a06e40ce411d810627dc4cf80e980f2419a06ec0dd0a9a152c3bb40dd8e161c1c1af86530eed030e0368e1d157d020e06180dd064a020a06ec0a10187020c06180dd0c0a047454340dd8e820b8407480dd133d03a6542808281bb030c4e089f913ca1d8c44d8a0b1db5032e2e985d507ee07ec1028bd100d9030e3a589b10e8227e43a480c313e6020c06e8a6d133e032c50580e913c9032e04180dd14da267c3a589b10e8227e43a480cb11361f8c5bb81e10baa1d2403440dd8bfe020a065c2fd13ca1d240618d3d02f60caa056c1fb040a2c5a03ec6770cde3d0a03ccae100f2)) (q (ReplayFast.packedGroup 6 0x8545c5895a82f7048c01c892f044208543708aaf0246399c3964097824608543708039125e088410f809712761ba44418a13062a03ec0c5817b19d214320c5c1a5129e025c49d8039125e1ba4445886f16e21a042fa8bd70315025e01c892f03d2418c499809701322bc449f82351256146455880d715a908d601c892f0246087c116cbbd082219ea0f4c635034a253c04d809d045906960d2873912b506963a681a5126d07761c58b46834b048c10a86e103d20e04564880282a71b8459d41299d622ef2091c039125e026c039807100de0144026809d009e054c09185fb0bea253c7f686e9111621bc3a381dc824709dc26381231256054c01c892f0dd222140d289471b7e377c4ab812912650696374888b1032048c4958039125e3cb42018277098e069449d8097013a10841e685e7046a29a44ab4235911621bc4428ad9007224bc0a9812312560c9c039807100de0144026804f0d020bf41098771129e36ec0f0823484ef069449d8039125e025c04e82948247069449d8039125e025c04c809d0a36048c0d2893b0a361b8404b8099098e221c441888d14ca294409080fb14fa09dc1c5895a82a709ec49b4123927e2ac40a9888b111a251c40c8a511cf6048c20180d7083e3aac499427b834a24ec01c892f012e027413d8295927e14540a98ab1128e222c73d881919a109ee26383770dc2026c04c83a510061ffc5b38a65171a09de53e850d12b615e439241e9813602640f441e38aea13fc1fb83ef1a2e39020d2c1e3129e06943408212849b09ec74942138dd2298c5b8420f8c6e34020f1c039125e24144ad874d126e078c3408e5a83c71b841c08f7718421c8a0d2c0391cb624ba0b1c607040e0c145868d4282a7025c04e83db0b262ac205ec0bd024f29dc0fc80ea817b03c453b82031cb101f61ad8fc4807301cc038806f00a2013402780390ee202f4499807d126e078c4a981270e7e255c1ad81631f8a054c4668802824f078c4a98039129e01f449b80bd1266049c0d2887283c701f449b80bd12661ba444781a58ed20d147e2407d817a24cc03e804f00e60144038804d00de00e43b882270e96254c0d2894f04263fb40f1895704ee075c1074213834a253c05e89330e96254c109866b01d2255a109c1a5129e1d2c1788952834b1d2c4a9804f00e60144038804d00de00e43b8824d0e8e255a05ec039017a254c3a4894f0032326404d809906ee2dc449883a4817b026c04c80bd052a24da05ec213063a013c039805100e2013403780390ee202f44ab82e107161cd44ad40bd8dc2084c01c804f00e60144038804d00de1dc412682b70dd2253c0f0888515b22a4417f8c4b1fda3c4405e85ad0b862d34404834309be069418642ff8dd222145488ad90dc201cc038806f00a2013402786350f3a1c241a1830d01e203b449f86771fda16b45c384db11a10b8637087350e8a256c4a786831ae221a45b8429586ee0fd41d2428187ce13da109c07d1a86046e20984d080fb01f40f080390426254c140894f0032046c639428184261d244a9421385c201f208dcfbb16e101f6027807300a201c4026806f00721dc408d89330426255c0f1807d128d078e0f68f7115d631ca03ec04f00e60144038804d00de00e43b881e312a6084c4ab824d129e17bc62585d703c6254c72483cd009e01cc0288071009a01bc01c877103c6254c08d89330426255c126894f0136025c54e88190462085403e893b120a256c5b18129110901f604b809d01a6109c495851502f601f449f424d8136027431c822c8427078c4a9811b1266093413b894f009e01cc0288071009a01bc01c8771042617cc49d828111062994399895b0d06285a140cab116c605ec6c0895a849b09344a78277809e01cc0288071009a01bc6768fed03da0ada126c04f00e60144038804d00de00e43b88277042701cc038806f00a201340278fed0a6a2bac5cd41e383c6255c39f894f0072046c499804f00e60144038804d00de1dc4093886d0f322e6c4a385f10bae1754338873f044e084c39784e684272dbc38886dc83c7046c499804f00e60144038804d00de00e43b881531932058e1ad82951f89054e039807100de014402686351a463c4208dc11b12a6054c3a5803912ae1d244a7812710e61da4109893682a7046c4a980390e7e054c4a78937024e21cc3b483771eed054e1b48f4e824f1ab400c8b708237013c028806f00e201cc026824d1fda00e40b18957024e046c3b88ab117ce2214446888f068629c45288769060a031c04b809903c6048c49b892b1eee03c449f8c8d02a509360b18957024e031c08d804f00e60144038804d00de00e43b88097013209345588277111a253c5288a37024603b4495424d813602742f7894f0c7219d20f1c09701320c745588ad51255058e09380c70236013c039805100e2013403780390ee2025c04c81e31fda16b4558888d111e29443b48123125603c449f824d060a0c7449b8f77070210cc0b1424d86860da47e2893683c7031c04b80990dde222c446881914a2048c49580ed152e17642ea83cd0be622da0cec31d0611054e1c0816282371b94027807300a201c4026806f00721dc404b8099024e031c0a9893b033a255c0f18fed0b5a1ba4442888d14a2093449580b715ee046a126c15312761b84078893f1cc6250c25e880883c7) (ReplayFast.packedGroup 6 0x287a270c0310072287226dc039006227fa26bc03100721aaa268c0391781018601c8060898700e40188b38803f00c401c801e895f00e4018892c893f00c401c8d46893700c401c883688eb00c401c84ae88db00e479c445b8062351221dc03900624182219c0391ed110b601c8a18884f00c401c8fce857f00c401c82be884b00c45a94421807200c475d441f807215521fac039006221121f2c039006210ea1c3c03900620e1a1f1c0310072305a139c039006209ca1ddc03115190ede01880391ac50e3601c8e32871300e4018852e86d300e47154139806200e409c4253806200e4129434d8062130a19fc0391b450cae0188d96864b00c401c88e8863f00c401c88f0862f00c45774309806200e41a642ff806231fa17ec031186d0bd60188c8485e300e465a42e1806200e43c840098062002215cc0310ea90ade0188758855300c43a8429d806200e45014295806200e43bf427b807200c43bd4231806200e43af422f806200e43ba407f806200e403f421380721d720f4c0390eed016e01c805a837300e43b941b580721d5a0d2c0390edd06761458da482f70ff438341698bf237320acc6c7057104be70e8876813b180458a409997e219e2048c73d00df398c71f874d0e8e20f40378e4d096a024456083ab01f611d402880991e6a1ba2048ce630822222404c86e90103220c5328a13195901be7318747082238fc3a6883d00de15e42c4888900220264208831d020a070455186810bda2ffc74c82a880df104471f831d0e9a07040828f810a162b040378bbd060a07f404085ed0122236473a809c80df3e040374123836a042409740b181c63e0c09740a3807200c43fb86e1141a24441c5876b1aae0e4c246879100fe02c405787d710122f1c1a0826b0c3502460488d410145027680783b08133276c4fc8097939e27cc4f280758a8e2802038c33906820564662406f83820c741828307041208040718e51177a0f9420484b5079611b42d54037807200c42a384bd0c92313c383889514ca1ea45aa845b0a6100d66a186db01e206e2019c5890b1a0042018c033034a00dc47d817b11162a7404b890300e200d40188c8111fe08bc0f0809900ea01bc36d88f701e2067204cc91302d2248c04b89030c921d3448d407582f6222c54e803711f6320447f8885152205a4491807100de23dc6348db280df00dc47d817b11162a740188035045e07840388c8111fe00cc04b8903021e011c2088a55172224242c68e4d1c4612e41854037806618040918dc5006701bc48f8033123600dc4418a1300de247c37087b2806f2d8c1098926806700cc47f806f123e05a407489228067241c04c8097120601c400a88fb009600cc17a88f6806700e4037891f012e00d40188075006622c401b851b15a61bbc55c888b111a2a7440c8a5104621094090826f0956057404e4099920e07a404c892700e201bc48f81691246131c13d88ff041a2d8c442888b1522206414e854314022e3c4898917052a1b643dc429d80e201bc48f8031006e13dc6d983cd11ee146c211429580e2083404b890300de00dc831846911f608241b285d91a6e0f3447b81b319c9026604b809884f701bc48f8169124609de11a8b6283d307a448d423580f22212109c0970e76240a073cd4301cd07a604b874d12050696038818b898e3a4a0b4c0970e8e240a04bc09702d105ee03786e9123d05a6037891f0dc200cc5a74123898e01c208fc58d0d3501c6037891f00e21ba204ec75d1a31026e2a78a9e80e300d44418a1300e2249c0198dfe80e3242c037891f0dc200d40198071120e24f46bf407180de247c03888fb0d2e246c37480350062222c54e8b5901331cf4481409780de1fcc48f4071921601bc48f8031006e162c03e89070a2a01c42fa891307b6108c40c888b1afd01c6037891f1216162c03e89070a2a01c447f8031006e025c5de8eaf144e087c489891b0bce0f6c34e8423122e414440a40978b1601f44838099012e23da04cc04f0d52366204bc06f123e145437080310066035c08f879514261eca03ec4110c0227ec503407180e2104430089fb0b16281a039c60108223cb2038c90b00e6053448784bd00de247c0188037120e14540388bba80e7053448785470e66248a038c3cd07b62e7c489406f80de244c39b87490e821d2c493891b1246240c324807300e223ea039c033150a2eac47f406f80de1d04491406f80de243c03988ff0e6e249c37187b30fda2a44570807d0e96240a03ecb311d5a22e42a18ca680e701cc39b892680e72a1c19188fb0e92246c18f890300e300d401880330dc60e040b4831680df00d4019814d124e01c40378fea80e31d04491814d124e1b8c47f87b309ae1fb2037c5f10d020c0c2678749196e0062028c5f308222ba42f4842d0bae074c24a8bbd085d013e2c78ea4809b153c6084039809e01444ab8039125e01344a985ff14da24cc037893f0e9624dc7c5807c80df013c0268953007224bc37185ff14da24cc02889570e3a0264037854712862b7407d874b1eae2af449b406f809a254c01c892f0bfe29b4499805112ae1d2c4aa89371aca24aa028c04d0539013e02689530e6e256a026c04d034a253a026c04f00a201bc0388073009a025c7f686e91106284c445886f0136027410986bd0d0218dc324894b12ae1bdc0bd86e10246))) (q (q (ReplayFast.packedGroup 6 0x17c40b58add0b0635f204ac9630a2e268200cc74b0e92006439b84d901063d5c0d487ed114e1b8c1888a0d163601ea00cc0190e06136439b8995131a1d240b78649012a07fc39b80830dc637cc58d8ca0812b0ad40e540198e061d2439b84d905621d2c0b78bfb056a141430285a5012a00642708083099a286c11b8c7d0d02178c0f083c50132381454443c58a8e13641e2889514ca226c3f186e30e460e047cd43c5971e2e5a158c2b50e961d242d282b080331d2400c42378be23a7c547823718f9006626c874b05660ad40b587370106006470084d90e062a440d49034856b0ad473184e0856b1cdc3a58749056a151c4318737078a1d2427380830e961b8c7ab889514ca1c942bc807c878b1d243a58737010615141e28e6309c21cdc15a82b3005222545328737010637a403e45459cc6138439b82b50566020c0148a9104562634306841106fa27ec63c42b595660ad2296c73715661d2415a44f3804e008c277416382c62e7c1f98e4c82d705ac3358f0f1185134e58c8532814b0294537403f8e8200fa191cb9d187222a4453878710b212f42968881138d07de39b80830a16143c2bc80fb16d21caa01fc03f0e6e27e4269874b1a25076e0ed81ae807f00fc0e5c7490b4900fe4b9874b135e1cdc68989bf064627344fc81cb20d2278c475803f133a1d2454289f1131213cc27081938a2e12f402087970dc613d42a281f70afa3acc0d580ff032622ba2a2c6e30af61a242548c150b4e16f45c244f58d1608645a341f7897a0a7413d829500c2204451e85af05ea101c06681f689e71cdc4fc86e303960c8c3a4821d202900fe39b89730e96344c4d789f90dc60c8c4e680d7007e14743a4834513e228e41c18ae3035614ca01fc1cb137e0c8c4e6897301ae0b9c3a587371a26145c4fc906909c212f401f84ed14e231e2197c3bb0b8d0c8e3a481cb040b028403441db845e1eba0e5c7490e6e076c4e689f1039626fc4fc88eb0b4a25cc28b85f1099a1d2c51a89af03c208144c48041058e13cc58087f1100a22ac3e5881b064635d46898e21014e1b8c1b58e87155a100c1c1829d08460f3c15c4323839617c43a584cd146a078410282b1865e2a1a102c737039627e47578c191a2636245de8dae83ef145c5dc84ec83b71d2c2f881db039616941028a3b021a023c0cb89350b5638747f98a5f03ee13d454282e51c79081637980490b12163400882b1203a088c26a832f1caa30020edc1cb0b4a1bcc02481db0b3e16242c68bb5029e2c5c0088087203a0cbc10286570491076e5d08a3b01f627c439b89f91a261b8c2668e051e6639a45da82b10ad215b45b48d710e4627ac3408d3d1609072e30181cb098e385a0e5c7370e961d244d786030de616e44fc88eb139a139c1138fb30646344c4ce86e31cc6076c33c84bd0a92151433887ff0fbe0d5c7f481b90f6a07cc0e281cb177a380a33cc6030de61d2439b84e7064626744fc89cd1f6625cc06b874b135e076c25e867110561f7c2778c251fd119c64fc86e31a262994391868115d10ab6156905485c70b8c6eb466b82d61bfc730456581a203642b246639ba23a3c44d852b0f0d15ce0048e2e8ac338343578b3485bf15cc5e285610dee097c16f44b3881e12cc21a44e189c219ac33189d10c9219c233ac34b077119ae335897f0e9626941638a950ce31d044ec42bd8d160af21dcc649077114be371852e8cdf1a2414e466b8cd625544b4466b8cc6274439b80830e921d043a589d513b226943248a851326308c1ad86e3175628e407f83830a65198e331874b1349198e0ed87370105135e26b8aa7009113863a489d4858308543408e0e83b7076c1ce87410582276446b86810be22a9c2f38993042a308c16ec6e309c1076e16082dd12fe1d044ec839d154e264c61181da85830b744bf874913aa0b1c4b4874113b21c741ce88d70be2198c4e184e7136a010428b84f30f36201444e88ab1916062461186e31d0e0b04556838301b9198e54385f105ba25fc3a489d5058e1d044ec839d18460cbc37186631c4e15b4832466393aa274c00c8dfb1ae10b761ce866305ba264c53c80490e92135e3028a4085bb18144ae82dd0e82276446b88ed09350b763318a790e82276416e8a8513250b76371839d1846235c17382dd1fca135a331c74113b20e7446b8fd9164a264c61186e30936136c69288ec8cb706dc6fe812c823b17bc08e44e589ca389232ccc1b0bbe18ba0e1c1c31bb61d3a284cc87172229542fc86990a11195e5d2821f044233a40088e051475194e40e81a48c3707a442e8658803b0074075460986423a9a303c08709f517f610a8b3a865b03c41968e5701d517de17286dc824f1b6c09343e181e20c8410383e0863303ec18c42878a1a3974376425d850e0972179c26905e517ae0339059050628da2eec51b1d3a25ca2d0c6eb01d5166e07d876a85130a242ec44b99efe267a247c0ef02f911560d184b8875f0d04135833a832b155c0ca8455091e023c2d583af1c2106562ab8194873300641cc459382ce0bc21ccc39913d1051636c86d7028915fe3238645034915de7c1850c8acb0aa40d240dd84f6069201cc03901b9155601c883e806300e47634007806200e4003453580723b22299c031007235ca180c03100720c021e9c03900620f4a298c0390062394a297c0390062) (ReplayFast.packedGroup 6 0xe9c05989a5004225fc04d80c902c20552064c4e113ae02cc4d2809b0dd2223c3b4888314ca0b1c37089db1846134c29383a48043050c26c835b00fa26d406489d9004227445cf85f520c611dc26683f88043026c27089d7028635fc4428ad90041032627089d702860d6c03e89b50a2a03244e883db02de150c2b8856f1746080c25d86fd030b3aa4285416f8286026c27089d7016626946bf888515b22cf44e986f7110629943fb86e10e66276c0b7871b18460d0c3d58b9d09a606343408e45067905be39989db0286026c27089d7016626946bf888515b22cf44e9888314262994370863514221c6463181e1070636440b740c9813613844eb814306b601f44da8d7f1106299435682070bea1ccc7e189db019228320abc3930a65026e4ea84e113ae02cc4d2814302ae2ac44418a13110a1fdc54886e111ae1d0c4ec8de701360d2c1bb8b4f16660cec0c281a5015e3f020abc37f028613844eb8515136a02cc4d28317110629941c08a310d02321a0aac73313b1050e0aa89d50286276c39982d713b1055627089d70dd22214548874313b202cc4d288d706962a7c1bb84a6828702cc4d284e113ae270c37088d70702121437482b5110a220c44789d902ae1fdc5328a130ed235c44e986f70286264c2738a1110723dd41a1845907460e845e38aad0726055415f44e78286264c05989a5090a0ad44ec8107138512164ea84850e86276226bc2e301d63962242c4e113ae02cc4d2838111ae12141a586e9094f22142538a910fee2cca253c885022e2a447a682f0890b13844eb80b30e1a2692140c0eb050208da16bc0b305ae26921e2c5a30d99050e059814313490e9e0a1899286b7162c2bc89db0166269427089d70dc229ea16ec35b19ae0b721bfc73913b502ce1e283a709c2275c1bf88d70e7a02cc4ed44838c3e18842d9845d090a194c220448188e632ba23cc3931aae14ca059c0b309c22d8c4eb4461846a2ac21bfc37f078b1d344ea437f89c2275c1d3873d13b62d8c4418a1314ca221454886e111ae0e2c3b5837f155a0e4c07d831d03822c3c10e89c28363060c0d843c38022105475a41638636058a1d3c74713b10e165c88a551ede2ed21bfca1314ca13844eb86e11aae05ba05ec0f1017a1b6c72c83650c110dd60758a99046d00861ed86490042172210ecb1904390d7e07f827a845335ec14a41f392720c420c0c9390435050e1ce8317110a01e44ec814318461ccc4ed4143868a13844eb8317111e1da41d1888515c20bb40ae822919ee0e841ab8b3f0fee235c19c8f03039206040558293148a050c3d187a50f6a084c11781f3094e1a14107435d85320fd2114c34509c2275c370835f06ee0c5c4428883111e06145708a130ed22cfc1768b3b169e0d5c1d0802d045202a4088835c86bf13844eb86e91af2223a164c7d905910d7608182c90fba1e4a18bc4e10dd2275a04dc4e113ae27f404d42e98b7e1e0a010c64909c2275c56c8a91170e29c40f084d911ae14546f0870907b6003c59a834304ea13a437380c705d216c42d7899308da0c941868021019a269418e896885af053415ac4e113ae235c1c64161869613844eb88d7058e11943748021110a222c44784d9152221bc3b48d3103fe058417842b1929a10445de8512822b0c6c08a42a583f617d46f742a18d2a1b32125c1a308f108de075860683bb350c44c41a98a9e06d20c2c88f0ed2220c509837f03060e8a010c6e9058e223c3b48c09058e1ba4447876902c2222c43781ff153a00840d48d0719722d5c0da87050f5a0e9c0c281af03ba209418b84810542311a0eec2c70dd2223c3b4888b10de05840d48f3f0a022a8c5f9837503b905861af816083531ba4445886f03fe0b1c54e802106fe06a20ffc64f08c100860108025046506a615283750dd2221454881a9138607fc10ec27b086507fe344868517e6077428041a98dd2222c4378885152206a45d686510c720694280827b0eca2fcc0eec58b1d4106a635784830e1209ec1ae81a4816722140598389132505be4b4838b02332cac2994115840e334c71b85d70c6a11dc36d86d91a8616441f483ef1b560f0c1e080b9009236b4125824f0a7e1d1c2f2821505ae3f7c340869d0e9604540ee89f8822b07745f9879d13ed02664418a1314ca22145c58217014502564cb80d712d900663a587490032136439b8083012a138456e8a85043a045404c88a91419026607d873720e6020a04ac019056a1d242d280990e6e020c0d4889b113a22843e48acf10de1da404a896b150a277c4d389b70a8e12f4279898100822c045ac81c70b52007a04ac547097a1d2415a8119134226ac04a884e82330ad43a480190e6e020c25e8547150a13cc0b78965137625ec32482c716ae2eb4651868b0d1204641ee84ad1046209413d81b5070a382a08cc2c70a8e12f427984e909de10fc06681190d9e0bd41d28317006d05be2a384bd0e920f6c0b784e90a2e25ba0d4c5470e9202647c8416f87b6151c25e874900321cdc041884f0c9237d428b8db9087e22fc44d889d112a2a143cc87c910de29944af84ef12420e0c7598b6d16ae12ac241827b053a069406782f4827702a4189409980320ad42f884d90e061d2426b8d750c2a31f41048aa70e6e020c5de809909c212f42a38f5718f229c45488d871b72025431a813a8133)) (q (ReplayFast.packedGroup 6 0xfe212ac0f703fe0cc41bb8743090a09342dc807910021ce412683310666099c1fc82730fc60b720b4c58304a903de303863501ee312c0b44255826e14ea0b4c33106ee04f4102832b0c6a181416f824d0c7a18ec399826707f235c445488af16ce316c3b4906306620ddc199833d058e0dac0b440f786620ddc09e820506560ccc103833d01ee181416f824d0c7a18ec163873304ce0fe41cc8d71168e22a4457821716ce316c3b481698ed621f40af83a509a206943d682a901fa2cba07bc207040209546a18bbd01ee09240b486dc81ef081c3a18255040203dc39c86dd1f061474179c5830a1909562f785a881ef105c31a82070bde04f42d48743066a03dc5ca8f0f163a1ce436e851d0b06140209ec6350c0e0bcc09e85ef1896195c7ee8201010e34ea09ec32b0c6a181c33c82f30e860934198866b049207fc204867b04ce02841bb813d0fc22dda09ec6450c8e0ccc31a87e50fbe1fd419d8339027e04f430b861904ae09542bf842d07c609ec1a684050ca60efa33dc3330c6a1b8c1c087e109b50bce33c8607065618d430282df049a1ccc2b5826707f210ac6b888a90fc62d9c0a7867b07ee0bcc6018f751a2e083411b8d431c3e01b4100830506260e9c11e80fb1e56143412d803285e7181c33c8605049a0cac399826705be0fe42158d7111521f8c1988b67115e1da445387f70b7207fc55584c716ba031c1a28cf905e60ce233dcd6709ee031c36b8c030bb21c6c5d381fe8cf31d343028747049919c603c88a70fda228a335c18b0c0f12143a18606860f0c1c18582070669195e1f785d28ca70f345ca45c1899e1b721acc0d706b22dac47281a50b820bf427646278a6e3c5c010462198822ecc77f853a8c2b0bb40ff460f86720d04268813f053918362a3870c8c1327245ef89c68c0f0cac16f863703d116962d289728c0b0cac31c82de86d31ce44cc873d131a07fc37088c70e661ba41b4899c8c070ff46e8416b82d614fc74f821f108505ae813816a8bff121c53e45f181f6042418a8e130f09178e2f9841116c2314a2eec13b056d17463708a668b8f131c43f45bf897a41aa0f1cc0303c514fe8188b288a3b147438040178a3a005a0a8c51d02a1115e28e845688a7147422940218a7e008229bc537004114ee29d80208297052c0104149829200822afc55f0041158e2b18020828f051c01045878b0e00822c1c583004115762ae80208ab7156c01045598ab200822abc5570041113e227802088a31144010444b88960082044c0890041133e26780208993132401045bd8df200822d9c6ff004116a600d84131c4113d61c884f487a7363c1e945a78a8e1e9a041c035010516966de824c8343131c0d045a3909a09322b2cf9303d1127e5148266838f14540e341e38aea078a236c5dd0499008e0118564804f009c24f4025804a11b2259c5f9096515563718b8a8a8b17d4313444d8df611322a0c699125114e636b8be088d711ac57a452d863631d2218c5f30861149e3ad83328a2f1994779450f914a0b7a282cedd065510a61e0842887bf0f7c19845018a7200820e1c5410041006600c81c289d700642aa44e7803233aa270c0190d8102de00c80b6847f006411f41b3803206ca269c0191051125e00c8496894f00648254485803240ca22ac0190f8d10ae00c8f4a881300647ac43f980323c4a1dcc0191add0e9e00c8b78873f0064786437f80323b2a1adc0191b8d0cd600c8334867b00644c343338032239a198c01913590cae00c89e8862f006419942e180320cc216fc01913dd093600c89f4849300644de42058032272a0ffc019133507de00c897083d300644f041db8032183a0ecc0eb010e08dc76284fc839702ec36e41c787b620b20cac4bd105905ae2c78ea0829b08c443340d58a3213a427580d5093d046e3748266819700643a740ad9a5618ba00cc74b003102860a680208107350c7c0840908aa2922034c50b08aa143a01fc8031152057c1d28aad1d66076a00cc03f003201a40508083150a2642041c0a1007e006403488d31346020c4aa8966810700fc39b808303b220043f6834b06fa0e8c3b581110935028601f801900d2268c4be80a113221cdc04181d9100233e43a489c8814301a401f801912fa268c1a5873701060df446982e70a5a26cc0e5896700821d244e483b9058e3bf450789c50742200c4008805159e2a444378b59153e2f7c0ff81c7138e07d40b587b7004215340f440698e9200fc39b808301422a14034860514f23d5c2638f8b18f207644c68c0b05760934024811b0196195c12e82491c3a02b2034c0a10e6e020c2ff8f570dc6131c034841115d21a040fb40a181420b7c01040a1840a02847c386f31eba0fdc2ab814f19e213242d2858311aa32dc0ca42df8142081401f87030e6e020c28e84c70b4a1b8c03d82df0be2046c50d800d0e023ae216fc749098e01a42d282df041a17c471342df8e6e020c01f807b056625dc4c7898d18f6266402082c706fa0e8440187ff159e29945ac8b9d042a10aa16bc0790fd905165858144856b128424a85aa84cf020c4fb41e389fe078c1fb85d11ee905be1be832b073e06d41338338800b1b8455680a3000a0b820b0c6d30b7e2b7a0aac22f1081050e038876a8193104465640b38c8e0d4c6e9409b8cc20b7c1008f7507ee332a010c0b3134a) (q (ReplayFast.packedGroup 6 0x220c5328aad13520e0c391888f0ed2284c44288df07260a740b4800507ae026e268809a82d31b8455683830a660a7425e8c9d0dce116a031c01d02d206ac03182ed1382099c4e78d7f111621bc67389b1111e1da44418a13110a2b844778f5705f206b44c542f98dc22cec1638cb91aa208641d284a909a2060c14e41ad84ce1b840d681e1040e2cfc4cf42ed80c627041338169035600744e78d7f111e1da44418a131116206454e86810d0a1a1c13386e113623d5c59d8b4f042a17b474f840313160b1c6a88cf7042e0e940af8347030610ec001829c855716f42ad871a80c71b8c0b481ab0d0600740318331173a0df445488ab0fc62d9c43780f716ae0cf40d681e1040e2cfc0ff42118b7a10e40bb41ad8bea0aac63e900880c7018c365859480c71a0c00e81ad1346018c6bf41ad8d0606b446e8d7e835b1b2c7b641ab803a0b7c10889f3135626ec4e481070a2a06ac6e48722835726ec347868d05be00744e4851515622214445888310322994509868113560b7c1888393195a085400284031d3e11d46c94169803a05a40d580f704ce081425381e907322464593884a83571b84374888515b2406c4418a65110a2b642ca86831ae23c1459e8f6c82d3007416f821113e626ac47189bb1392041c4ef8d7f0a2a17441ed85ad110a220c56c87f714ca05a43208b9d0c86184c34781ab097a0c0437381a4835714cc0c6834082ef160c2ad84cf0a6d05a681f89c882bb13e451441558fee391a092c34f02ba0bb2077c13f1f9503961bc8cd4801300242db40a582aa160203bc4510d310176224862a805f263c28d8960803b1ccc3a1801d014a0fe42b58d1b1a3a0f3403b849f005e3d5c0d6805c80ef15ac5da8d1b07ce03940778b7f00da1bdc508825f0c622fd42298583172100be2b58177003b1d0c05283f9003a15ac09283310856099c0ff802f0dee131c5da8d1b01de20e45088371178609fc0d5814f0c5a2fd4318868108a605a461c402f85be0ccc19583991ae22d1c45488a7115e1f8c3b4805d185a0d1461c8077005e00b411ec1410ae50496052856b003a131c5da8d1b01de049437b883914222f0c1b8827f0356053c3188bf508a60b6c2c185ab1ef614ea0d5cd290c6104962b58bb5018e007411e80a50ad63d5c00e8d1b079a2ed406383f903560fdc36584c7122215e476882db024a14320d5c37f0dd20a7c44183451f3229946b889a8814b02941fc801d05f20cc4215826703ee07fc1a28a3903550be6052801d0912031c2c288a9047a06ae693891082ef347468d83cd14521b2c6938ce2814b1d0c1fc856b003a05dc2158267098e12240d584f7014a053c1fb83c105f21bdc66c866109321aaa17cc1ff03ee0cc451c82f8878300740ff83450661029626384f7079a007405281ad83d20b7c195839909ce3dac56385290c2d05de2b581ad07821bdc263848909ee0ffc66c8661029e0fdc0bb806d093309fc318840597ea114a1ffc4c709ee0074052c3ff02ee02921ffc4c709ee1bdc1ff43c1803a122406386cb05f208f64cf823d13610be62638ce31da215e4143423d868a0a7a0d6c01d035713242de856b0912160c66f853a820f0df44f9409b87420e8c0d581ac80bb132404d84fa803b0074263848905f21c5436e403588a618ca00ec05d020e03c401a8951047a2f1400e81fd09fa0f9c7c18a54847b3a8c083c05d0ad60e1204dc5bd0992189c31084f680bb15ac02e810710710176399809b1d46131c244874301e613dc1e6823d080a171c1e083fb08e21264712857900ba1ba2202cea3047a131c27b83ff8e3636141e085c6847b131c27b848901e61d0c0a78469152e0ffc1fb8d4304121c6c1d38305092208f424c840509c90a2607886ae84470dd4036409b813615ac37b848901e620e468b84c716060dd204dc09b0e66099a04dc32b01360cc437183810e860b7c6b888a90f3215ac07b832b03d2078e26384f7079a246204dc57503c6099c11186f719b2026c1ba8d1683c715d437a81e301e62a5c7ba871b07ee0a22111c32b0e860b7c19886e3070235c44548b67044615d4601848901e613dc54b83f71eea2e3455442238aea300c2448033029e101411180868d5f0fc46b341ad835a0afa355c06d178a13ec0bb871a82e3403c0b8469987ce3d7a227c44f0a6d097607990630bea2e7c1fb83ef00da021c10f825c8cff17cc2088e208cf716cc79786270619176618286db0db2350c2ec862707d23c3a010c6d9004214dc0cf88bc8cf3151c42b466f8b661144315461980f23802242c4850896386c0108537033e1862123d0270bce087c2bb41fb83f6087c1234577806615da335c5790aef2ef426685768ca71a2c33744858d3e121231ec18d053a14cc0a0852b05ea1e1a194c033065100962e185c90b6209d4012463b8b1210545f8850b043e2ef230cc0111c86408a30bc8091c0115fe03c81fe893b1aa4818447388e60b6a027c4c7009d0aae20a8ffd093a27ec10a83190a2502261558088890b113c315442d88d203bc69d4427889614da202c087041a135412d8468879716342d543bf90020e82154c01b08262ef41e542558ab21574036413d828e140207bc679027a0814195833306620ddc07b81ff068a095430282df049a18f431d82a90e66099c1cc8d71168e22a43f18c5b18ae00bc21342a98e66) (ReplayFast.packedGroup 6 0x1444285803f177a14e4087808f0219007605f801d1361032626785830a1502fe00280170dd2220c50986e1169e2cec07d821501532b0404f86a10065027e20885ec803b01740024017800a007404d83310656099c16f839903d2139c00b81ff0dc60df47b583230421005e00e80050136099c19884e703d20e6410282df065603dc20b82e7002e1b8c133405f899e281a00bc37d173a3dac02f88a9114e22ac3cc885910de190400b85c4813701744e7809b136227944f989ed14521ba410783cd111612944378bef0ace18044c5409b93e627b44d884170d021a14031898b13ca27cc4f685ad0c6e23bc3708a290dd21d841ee888b110621bc0f2809b1759018e2088062813712b4212882280c740bc019807c80bb1ba44418a651426032200bca330d6a0b1423e81c903e100160318017003a001416f8267066235a42fa833d058e01741fc839e80bb198402e8f0f02e61bdc318825106fa0d0c66e405d8cc21bdc66586eb1fe2026a00bc00504ce0cc41be800503d2007410284a705be099c124833100c61bdc00b81ff068a017405f809f044e02a411f863b07f2055436d8bbd038a087c0ab87df05d607840ef825f0ae2051c38d4155868a0ca46b586a102a9051e1a28bc305b6051c128827f067201b43fc87f7037a2d9c4538d6b0b56140c65641478c6218b422986a107920ca204fc1ff068a0e7c04f833c817f1bdc2ad84cf0b0614ec09b8f030fee35aa02ec0050662005c0ff834504ce07a400e8205094e0b7c124833300c618d43348a111a9e15c419e805d015208fc31d81bd08e60fe42d58a3d0af200cc2d885af15960a440ab85730fbe034430a405d80c600140ff83310cd215c450883450dee133c0bb85830a76113c2288397026e051c0a48f030b9a1fdc15d83be802f018c37b801d010a017411f80bf02e6345c1b7856f030a0e5c00b41858b121a7c22384b1094505ce04286f70e3615c42b7859f02a21b745de801b1e32097c20241518db6061205fc0850cd228442b8836f01da06f40be81730096076c2d4812d0336054405f41739dea090c2668d4280bb00140f4801d040a129c16f824900c605cc0428267003a081419883330dee0fe40c9871b06860db402e833d058e21f40ca8f3b0ffd017625e82270359005e02e86a10066004419481b702122ef400b81a680bb01742408d430dba1a940db83ca835b06543408b47141a22a445787c916ce1e1c3b484ed0b6216bc072813b0ae50656316825118360ce42f687f90fee100c40b8801114e10741d086b30e45064e25e86f70a8615c42748493105616c42d78a650f521c8c55683831d661a04275887b02822bfa0b9c063010a007400282050dee19a45088fe30ae20dbc31a84bd04ce07a425382df04920cc419983f902e6076c19e82c7179613d40c9803f0d022d9c2fe85e682e705cc6a184130552189411c85ed06b6085418680c709da29c43f68aaa82e71b745de821f03f22fc40ef830b08e6390c0b983ca810b1bdc2ad84cf02ee160c0428b030a7611440a48a10815307fc25e826706660fe4054878117a61b543c4878709261934325857d0af61fa441988a90a920d6415f8383007d02a625e85b10b5e06545328a1302ae2ab41c18eb3062620c405484ea832b16bc2d884bd10561ffc3ef84ed06020d5c011415794ca284c55683831d6608a455540059eae0012030cd430dd6314a002c06300c2007400289f31362055c4e789c11afe223c3b48515032a0d0c60f898b0bea35a20cac66119b20aac2a1819482af018c030800513e627041e68ccb03c200744e783d70cc216e46bf888f0ed2222c54e886f136223bc30887031732262c1638c1f0466057c1a3841b0c361af2030cf5700c1021637b855b02ee112c7ba4061800a007427c89e5139e27cc4e089b1010a35fc44787691106284c445886f110a29c428a88ef0dc22cec0ab8301097a0be482686e70b96234409d85af077615cc030806482af1b846bf888314262d3c07d8107899e0bca042c063000a00744f289cf13e627046bf88831426222c40c888515b226c4477861109161a043708b3b169e2f9410a8693095e17b4430810108060bd42b0400580c600144d080851eae198400e89a3134235fc4418a650dee041c5184085934e3d5c00e89a3135635fc4418a1314ca22143fb8a7114621a2c3708725155a00744d183db0a2a232c0428301097a15f40e386e704f614841d781a4810b1b840ab400586fa1b84031801d000a021433086f7020f1a04315862d1e1e332c13e81d5013715c466c8c5317320bdc1054005800a1b840424005820e1b8400e81ad05da26dc6bf888314ca284c00283710f550016083801d035a0bb44db86531afe223c3b488831426299444288db0d161a24370834f000a327404d42ed8dd2220c53282ed11062994509839286e3063c3b540a39952028a1a7c3f50f550c0625e83dd19990bb6344868b052a1efc34086e10dd222144418a130a6612f40d541ad938a26cc46986890dd222144458883111e20645328a130ed232b41c984030ca6001428d8e09013506ae1888809158a30c411381da82d30bd43294107803a018c30881070dc226ec4e485151562220c5328aad173a284c2e8876b02d2063c0a641698dc22f920a6c14d0d21018e00e806313da26e44f38505138e3bc419586e11626))))) (q (q (q (ReplayFast.packedGroup 6 0x2d9c3e48799097a0ccc64b804d0f7a1cf4198877900ca086c59d40d187062404029404d85fe03640d481b507a60f740684027800a009c453886b0fda008c13381e9049a003c16f8649040a07fc199804d11361e643e4813507f20e4c58c80d900a606d41e9854f07ba1304068c0d109dd04d61b081ef17d5014e14e865300a6324a026c0051e520932013c005004615fc1264023804600144e680e91321008e0118995000a03a44f14023804e003c09a83690046001405084bd0dc226bc37488831426065428c851512e626fc2c584110be22b02011c00500461ba428a88851522013471d8a011342417c02f404d93560794756805e804f1cf4002804d004e04d44f189b713ca145411a8b12826b003c013804d0dd2221403c8005137e27c44fc8515026a06f2013c005009a003c01389e313be279406c8b63000a278c46d86e1110a220c5488a6514262edc0c48dd9072606d47f686530e4215ec02f4027809a003c0b0851900be064c2a38a0111c6077c01389848327001437089f912e601cc03d4161809a003c02f8023026b0014558888514e2292c4f889f9038e29fa026c005001e26744ca899f13321924026898f0a2a2c4c1ed8d59110a153c2a88ad915221c240128227045501360028995133a003c4cc8a010a8e017a011cab1110a29c45708a9118d6013478f8ab1110a1b842718022809b1b4c2d885af009a064a06cc3630aa20364687411f86c207bc4a04023956222145488c6b15b23adc7b981a505fa234200ec6e1026a2ac2007c739000a007410281ff049a003c1fc80230bf63cb40dd803b01ee139c0b0402383d20cf43a6800504ce0934199842b0a5e0cc200ec739000a00744c889cf04ee273200ec005001e007408f80230a2a02740dd89bf136e233c4bd80278dc207b4374888515b22a4457084e318d637946b08e39034a009c1974023823e0074370800f013a06ec558888500f200145708a7115b2278c4df906909c6008a0ddc6950bf6091a011c00513123bbc5118c4518de22d4175846704f2008a08fc00f023e00144ce899f118e1b84007810f0d5a2ac44428883000e284c094c59b020d007600286e1001e00740948515013a26fc4db850507fa16b444b897b0bf63cb401d81618cf2041a094c01d041604a20abc6e11562055c09ac007110904a600289eb000a278c47586e102510076007801d023f14544c7809d9c7e17e42dd869b05a10076558888515b22a440dd400f8e7200140078333049a07fc10281f704ce035c24d874d0661003e00281d5001e273400e88f300a308fc230401d800a27344e2801d07fa225c4be809d00a208fa04ec00504162732007c00503aa003c4f18e7912d5003e00788f3047e075404e811f12ca08d46bf411f81ae055c558888514e22a445708c6b1bca23945b58161026a130417e831f034a153c278409d800a23cc34a897320d226fc06b83a91afe262444285fb204e2bec5388c3d060600cc5de85bf09e239a40a585b30139003e00281d5001e278c4b583fd0a322c42007c1d50dc207241fe800f047e1464208896d019216b433c400f83920ff40ab8ab11ba622141b18ad914e22a446dc8583099e281c08f800e8393001447589eb206e25cc06b8135097612f42c18a07137e35fc4428ad914e22b84320880718ba072443241d5800a1ab44ce8995133e26444b0851915622214445888315b229c45488819142606ec34a88f3131e3df40ea85fb14b608542aa41d5931e0f6c4b08519118e25dc0ea80d30056100c23f8823104a17b44078215080e2ae425f81eb0dce06d20ddc005133a0ff40dd8db9131e017e2c1805e84170ff458841bb800a26544ce83fd19222cd2094c5ad1562221456c8ae109c604a440441358a322342076c31d037603b409a414987de052204ac0950c0210442c38846838f1ba44418a1314ca0e4c3708b19110a2b845388ad90af60c0405f84bd038d070e26786dd00d2350a04ec5430a750256267894d056202746078e0508a2070a007c9dd1372025400741f1899e11445a54069882601a203bc4c900ed07964e485151375077e4e4850f0a2a01cc4dd40b5897a050407e80cd016907564b089771176263a0e4c167083d071e468829d04f60bd429a82e91c7106f63708ab1035b220c5328b1914260e4c1c58532834f3b442638b91050d00163a3800482070ae43c7829d02062e4a0cac19511a1066e34e84110be216620cacab1110a2b8453886e10602320c63285af0327008c0b082ee800b1ccc0024185872a3a6400d845280c31a7426590630c5a0ab45408c0d078e3c3c030417781ca354411e833a82e71a5470740db9572036a08fcad9023e16b437084e305fa202208fc641023d055e29388c682ab0fe42158722828f400c7b641298c82201c62b82fd0349047e40381a4817f12f42a48fc88153355c1f240058e860012047cab1010b220c5328a13141a0b04188405180fa047c031401d938e16b44e24017897a381a002c017000a007433086f719b617cc20880510d3e3f0c26680c907e6114c797401d802e001466d85f3082217a450d9009177a04a40478acd021a19cc54b8571037a0ad200bc01d0662001400b842b04ce0fe40428723168e22a410a8b67090e02a2042c41104ce0fe416f86810d16027c0318215055a0e7c19e8acb16760214163857916ce) (ReplayFast.packedGroup 6 0x100c21180a7046a0f3c2da810281f30144002820f04161b840d686e881c3014404cc6e91106082c37081ba80cb0e3c175405181f20194028407d80fa10442c6888880a30264070805f047e2ac44418a130dc22994028899f02322582028c09901c2017c02840d38c9e12ac3ce846301a5026607c809900cb03a44638065133d04a62fa80731d5e15da04cc10f00b21b8426780c9020e104c20a8f830652047c37480e9133e02644bb411f864e17d416781fa821b39cc2d540f9800a26644f980f9021a25bc6ae86711391043600289f30a0e043c00280f9133201cc33881e502ae272207cc00513321b840f340e18b0600142ab81a7176903462f9822d19b6104459086a70b1e2382060c197021902ee3b281c701b9023632886b704e21c22017c4cf084d003612b82b6800b1ce41fc80d1005e1d3405d8005001a17bc2c6805505de08fc0948ab11106299450987291192179a02ac4b7082201f4732400d8b1a02342f7809d036e04242bb85111d5e31f402581d3025a383c07c817903dd001606885ef115a1a6c0089001203e336c16885e7185e407410a804b05c20304006823f000a18d41768b1104560844820821a800b003411f80d10bde1b3421485db03c20bb400282b300a903062f78303007604c428680e10cee0f1205dc5ef115a062c26384cd017602342c683290a1a012418b81971c0a0a9408f80c103ae0b7436e40c18bde312c14f86c8817717bc4568011203e30bc08f80bb05ba314a05dc5ef115a407c34d84cd098e02ec0608d3b176a14342ce85ea85df08140fb823f046635540ff42ed840a08cc0fb823f1aa90a7e2b68a3682530ee4105402f805e099c11981ff00f21fb4094402f805e082c4cf8079110a03442f7805f03da39fc4e0402f853e03442f7805f03da25840178ab11106299450981198716355c08c429f8e9a03442f784cf03da0bb410d822b068a074414f8211018e155c27d42ed81a217bc0f684cf0b06017c230823f099a041c3368557181e14ec28085b30f6107b626781ec8593133c02f823f03db286c01d810683cf01e445387ed071618641c98be50a65047e08e887918a1034639c83f90e72003e02c8267001e07b402c81e903fe0cc4119840905be19244a081e71416225453288a10ed2227443780d1023e1f441c1837d1a7235c412c41ed801e016411984090662099c0ff81e906661ab40f641ef8d8a16aa0f6c07906fa2004453872518aa1c8c26d89010a620a640f681ef0591050e1c98142801f016413382ed00b203dc00784c700b207fc11982ef0ea50bb600784c700b207a417682df04ce07fc1198f2905df06a444a42ed85da003c02c81ff03d2131c1198351128207b409a833c85db01640f482330c921d3416f42eb8afa1c92174c3b704f60e443914005800a169216ec0050a390b6e002846c858300147f74019800a006215fc00507d50aee0028d888017001400542b5800a1382158c0050ccd0aae002905e8553001481b42a7800a168a148c0051fed0a1e0028a2e84ff00147ef427d800a0dca13bc0050b2d097e0028ed8849b00142e74247800a397a121c0051b2908f60028d348473001447540cb800a032a11ac00513d508ce002824c845700144d74229800a267210dc00512e5084600289cc841f00144f8420b800a27e20f9c005137d07ae002867c83bf00144f141c9800a262202cc05906d21ba44428079039107565408f21042a163c5ba41c9800a1ba44418a1300b21b84007873d0bfe26ba0dec58b172101660028027037a01620e3c64f0a961e720dec6e911061b8400781bb898e06a65098a65071631da0cac4c71da21044217419387020b720b0c6950c5a17e425b86cd054e37da0a1c38b0aaa2ab40f98228826b17ec2668695187a409c57d8e690066381428640d98bf612dc3dd894d026a018a02cc0e913f1014e2fc84b7086d009e002800f09b226744638995133e0164113814300a6280432486e9110a2a44013870880a7280432486e9110a2a4438481670eca152c06c8a010a961ba44418a651bb2284c445886f110a1fec56c86490dc209d41388dbb0ec21adc36985af0726014c14a880b05ea1efc2218c3106220c5438f894482872664007874d021626344cf86e10dd2220c5328a130f86131c2bc8afc826b2954702869a81b31ba44418a1314ca221456c86e1036a1ef41c585551aae07cc10d4059932a003c26c80d9000a267450086e9110a2a443248709118e267c0328027910629946ec8a13111621bc3fb8ad90dc2059c32480270b5a16c41c980530f421f4440f855300b209641c5814281b303643748883133e04d4002899d132a1ba44428a910e121e744418a1314ca2b64463800f09b2009c2d680a8826b00145098a65132a267431f80a987160e4c05440d9800a26644ca86e9110629944428a9115b2267c463899d0dc2003c06c898d021600344628eb3098e3b445568117013a0ca44c7829107ca09ec2d68b51034903663a6899880471b8428d8041004501961c486e8809b12dc2fc8730804f059c2e28dc104ea0bc2011c88d14a2220c53281b503721eb43c58ec101bd003e002802303d2093400782df0c92081401380a10a8e1c1c44d879903fe0134367843f0b8a1084269404d800a008c12681e903fe003c16f8649040a009c05085470e0e226c09a889d10de)) (q (ReplayFast.packedGroup 6 0x25c01a80a10be6062c0228053082203442f481b3042a2ac444288831522284c1318153055500d600280a10be61a7437d851717d230342f28c1b081e102c01a4097800a025c03785f300a601142088cdb20121254250890d1a86017c16e86dd18a627ec6d3833514ae04ac21a4097800a01bc2f980530822336c2f486a10d7e025c20c8871161238fc19a4097800a336c35f84110be6418c5cf89fb0c460fa467a40958ed627ca037c09b012e0ff403780a1008a014c3ce85470556234c04a409b837a01ba04bc06f00a6020204ac38d1391024631a87050c9218b479b82510671020637d869d01421044031809f089a0ab42c5862d1d4211bc0c2406f80de014c022809b000a01bc02f82dd01061ff2037c06f008a104402f80810dd101ce2d98073012901be0298f570dc22e4452a81a30d7e2b0c37440538e7a001402f806f0c6a01140488097016e2ac4442888d152229443838f090a8e014a04bc005012201bc31a811a80df0014022806f012e048c05b8ab1110a22345388a9114a23c2402f8053097a151c0bd86b109d104a63418b551ae20cdc2414123812e062c1fe806f02370014378811b0501025e002806f00be048c05b8ab1024a00140228411010217cc2ea82010cfd0206040809680eb01d44e741258c0210444a68bbd1435048e02f806f0246011c06140f587121b0c3b540c3800a10445c884c714aa103448480330b1a08340618f9f08a61a8407a4123800a180409186db1a860834061840b0d32179403c836505a618a41474123800a180418d808b180e15a41f884b506ea01e423d821f1f2a2bea03bc0050b66132403b8e6c823f13242d9806b0abe1212037c06f0009039e2a380d991a6014e4e7838913910136324838913c9011639c80050e9a12dc0298045009a18d404e80b7008e0cd45588dd3110a0d0c47980e701b2017a073c0050bf219dc21880e6809b00142fc80450832014c3a6804d013a02dc19a8ab1110a017c16e80d91b4e314a06cca9107fa03e477340cd9fba0012026c4b70bf21a541508c3d009a40741cd4045800a014c3a685f9019a18d44798045016e2ac44428a9101b21c1a022c005096e1df4190804505aa10dc23b81ea819b0014029874d20c623cc1fe80cd016e2ac44428a911dce036607c805e819b001425b85f9064201143058ebd0966102c08f80e30cb5014e002874d096e17e40c587bb1a86036409180cd047a0494023833500a60fc40ce81ea824b0014092828b051a2542092c0051c3a0a2403640cd8e9a0364091818b07fa17e47ab80cd008e104468240cd800a12dc2fc87bb1a861b8409286cd0d3606dc09480cd0237150c3ce40cd800a03342d581fd0af2046c4a84129800a06dc70e82890b5601b42bc819f091e046e1a187090fd6226c55d811a824b001407884b70bf21eec6a1853d1c3a0b6458f80cc8247001425b85f90f76350c091812502c20a84097828505060e9a092c0050d2a12dc2fc87bb0cba197c1068a5b0a82114c7254123800a13242d9820d0cbe058208fc69b0536004208cc2550b0e04f200cc00514fa131c106846900d6124408c82630a86092c00c4119800a1bec3dc41118dd22a4c772410f8e1a26aa00ec8e3003a2722085c00501e2002c7518e9d0246150c0bd86a3057d03565488a710a8e12f45f6801f0c8e0352081c79d01f33744155400b800a0c7400540ef800a070418e813281d30014228867a81cb11446a140e1800a155c26481bf06ce03cc0be84ff05c6052206ec0050bb20c3206bc00f03ea0b2a06ac3530e1d03361408004817f15441aa870a81770e2c3708a65142611e2053c55d0cbd01f628c86e1097a151c64685cb019a035203cc005040607e470e822280b312341ae404f86aa1192021c00501e23a8c2b1855f0a59009e2d9802e801f0b9c002c059004e003c13380a1000a0b7c021833103fe08cc03c8377100233dc19e849d009e08142a3902b01ae01ee09481f6809f009c021833103fe08cc03c8801000a0b7c1bb8cf7067a01640c58027001e099c24e85f5008629f4768804f099a004418b8049054a381202cc027001e099c0508233000a0b7c0f4864900860cc4747814103fe282c44d87e311421da45a081250812039444a87f501de0ddc6418b670f3233fc3bc83d30f5a1ef40d7818102220c3a007c71d000a009c16f8043066207fc19982330dc610ac007849b04e616e43f18b67032620043ff8a9114ca28245988bb707062ab41c9864f02ca0372013c0590dd2220c4478a650ed2009c4bb805906d2267c00289990086263411486e109723d24159871f183d009e02c800500860da401385f50dc226644cf898d0dd2220c5328383111e1da411488c7021628c408b8e0b155a1c9434090310a7e2bec734817f01760fd202cc0e90086001410780590dd2223c3b48883142622143fb8ae1045616e4370837704860d146a88b3f04d20ce2021c73d07f2010a028c64f095638a2021c00f000a010c13381ff073e08cc30c82330d023a7c10a82d70aa9010e39e80510416001411486e100f601441148005041e082c02c82390dc201f40f986e9110a222c4418a7115c220645328a1307262c6407082110a2a03e43b280bf1b3a327414e827b036a1db4021821b057609d40e84043842201f40f985f5044e08e40878129099a3cb4021811f204e) (ReplayFast.packedGroup 6 0x262c4e089cf0866062410981b50f5e06c4071808912e902ee05d89ec812b08fc044c1c10b06046c2d58fa90a01008600285f5011229841488020812303d403e86350e120d4c383816700461d3402286e103ca2ac44418a651426025201ec0051a7a0d9c2fa803d022901f6011874d008a1b84374888514e2024406c8547097a1e7427980dd0c2218e404b801d80fa007206ec005001e011400390630dd2221454880bf0a8e1e74014827914e212f42798883142629943fd86e101d2193c19f8389103a06e44c589c10f1614545d18c8d124a0f3c3c185a703c2036e06d82b681231d343748883142629944428a9100461b8404887090e0e059c07a8353012a03744778c3b11bd037600286e10e9a008c022800720c61ba44418a651426221454880910e0e1c240b380f5073a222c4378353012a150c1a1888d14a22a74005898b138227b44e7854f0a2a10cc10981b50f5e06c407180dd12e9038e02084c3024234bc342835e81bb00142c1831d01ca03745b98ba90402038a04ac9f311c6279c4e4823b012a24442a7868d031e0ba40d240918e9a1ba444180f50121036e0e780da81eb16cc072c005099e35dc06440e1800a16cc26785830b82039429b40d582ce220c532888510b204a204bc1e50c72141203ec9bb13ce03544e44061800a1bec03040238e7a008c003808d00fa025c06fc2dd01a706840024097800a001c31a879d0a86419469e40238e7a001c03e8023000a0b7404681a08047008c00380970f3a150c069404f8362037a011c73d000a003c003808d036601143a68ae7156222345288f0900fa13641ce80e100f23c1c1c489bb13ce26144b786470046153402740e1800a023404b83ef07ee350c0698e1d1b5a2142069cbb5017300141fb8e4d07de350c079808700da080422283ad0609025e00285a11fe2387427b408d800a0c74196407d800a01143a6800715ce136405084c90aae03846d986e903662214441888d15222944784807d0c6a34f43ce870902ce023423b80b8811b13242ab84f680fb001426485571b66001c0d980450e9a2b9c05086e9111a294478488851522220c07084d909f601f404680970dd61e7438483f702ce02e603682650b2600c405c8d01122a02ec4c580d3138102e605080bb13e5025e3a680a10dd2220c2ab807d012302ec783408d800a155c0a7808680fb001426485b30c4e114473b40798c9e19144f340758d3a1bec05c40699a86314a026c56309f500e62f780cd023a306c0b94007809a00e400383fd0dd21e74442854315b22a443848bbf1ba2078c4d3404d8072001c022806880731cf401c4043898a0c9201cc00707fa0114370803902221ba43ce8167110a222c4418ad9152221bc5328199008609345df804d165a1a0c5aa84d9050e023435a851f0061010e00383fd00721e74374804301ce00e40038043008a1ba444180bb02b9010e02184c909b200e4003804502221ba44428ad906a60ff40cc879d0a8600442c981db099a13dc22c83fa8073001c022874d007201a6833804d87fa2b645488709177e0d2c4d089a711f2268a01cc00700721d3400383fd0dd222145488dd1001626c2021c00700730ff43ce80050a86001c16e8045098e2c0c75181d900d21ff2005c6e90176220a003c0390df61a74003800b008a1ba44428a911f22150c02187f70aca024408186fb057e09043fe40398016032c003c00b0e72010c01c8007136218344e740078086002c02286e9110a2a4401c8103111e1da44418a6514e21ab430886e1009a0abc54f8d2d119626844d1807d0a2a001a026c0650a8e0aac3828f6d06fa1eac1d0848d0532053201cc00500161ce434a86ad0086184437084c71eae025c37488851106223c54887f714ca284c3b4820d0cbe02e41ef804d11de27944c58dd10696195401c83110fae0ce4016821704b101365068911155a3acc2bc814d0a1a0a8c18c400b8e7a1d3403a8005009a1d3402281db05ca1ba44418a1314ca222c40c80430c22131c36e800b01d2286c201807913ca27044c589751402146c7468ce480f301e4374404d8e9a013439e80758dd2220c5098a6500861844074807900ea279203cc883142603d2026c0050636131c022874d0dd22214548804d0df61ff40858174809b01143a686e91106284c53280430c2203a4008854314021e7446d804c80230014263820d00f23b4418d8ea309ee012473980930022088474540e9815227ca05cc005098e2c0c31681dd055a312204bc4c70269010e04b80430142032a037c0051a86114407483670041010e04b80450dd2222c40c88851522220c2d984cf008618d43838543025602e42c1806f0a7502e600286350e0e150c095870906860b0426785b3007a160c29d802f017214b2095c0050b663a8c0e14043800a133c04b80450b66010c0ed85f680df00142c1804b099e028408d80b7181e144c20180bb00dd046e002831d03823ba40774043808a010c08d8123800a133c2d98e6c823716cc0f8846b0801010e00284cf0b66010c08f86dd013701a40ad40978e9a1ba44418a1314ca1a5435685b3014218442678583013618d432f855d0a7604dc7478096813700142d9866f1cd9025e05489b080df27044c584f919ca25d2029c005099e1a542d985fb185e2bec61e83031cd2350c702814b03960312022c00500de))) (q (q (ReplayFast.packedGroup 6 0x1400e84c7002238742b4836501363c9a00ec0bd0009006600280f1024e005e0028015023e022c296856300dd002e20081f10245001e0418004800700142fa81148003005c2dc80030142000411c86e1003207cc005820f00521bbc4458883111e21bc5098769003a07240038211193a1cf4115824306ee0b1c6a8821905f20e940af834709a2060c14e86850952186c5d64007800200640f98003002e00a4377888314261b8439e8006803b0014000801903e6002c001801700521bbc4418a1301421b842fa9063173e081c23b83cd16de0074015821118fa12f456f85e9018e08542c8824280570014831801500d100a600281b30a2a084426382db14fa3b442c58329085a0fbc7c181510412096c6f54019800a005c00180a1000208e4370803501a2062c2f9841119b61a5c11a821b036608442f48681041e2ac425e8215110a222c4418bed0ff630b405a886f14260ae4121831102c638841c381c9192a10f416186351b6e0c2200bc0010006002c374888515b2005c00c81f31106284c05086e10e7a08ac1218377169e03ec01484bd14fa0842014c1df041e1ba44418a130dc208ac5a780fb042a223c3b4888b103222143fb80a1047220242e582a90b5e05dc5408349068e100c53e8e09042206e42ee904c803b00140ea8ea917f9006600281f30a2a146c108821b05b603c4751858b079a34a469d815104ee38f426540178002077c005820f0dd2223c3b488831426222c437888515b2000c05086e10032005c0e4873d045602041bb8c1f058e08d412f82a704ee0d2435e8e07185a117c0214017814218045a28a3f0422005c11a4019800a2b6400c819b055209dc40483cd09ba3a741084019800a06f405b400b8e72000a003c5ff0455000e000820b000e083c0058019071600741058cb116c6003c3708aad163201941188813045e1ebc3c68a310d020a740f9888b110622344478abb153a20645098a510ed215543b58cad042a100c74f81c90096085c014822b058e00fc60f8347000500a6002800f01f608e4370839d01de086c0d9804101fa33941da82b90d660f3c0018057009d007610584cf003a22a45b3876b01f60bca00ec20b0dc235c407a823480330004003820f0016082c11c86e103be2d8c44288830fee29945098b19071630ec4888a0d0aaa1dac1c98aad0d0208bc03f82950f4a1f043eb8019035614ac1a681cd0681006603881cd04b209ac02b8fd68017000402e820a800f001c2f7800b0072006416e807d000a19b42f784c7115a1b746bb8457183a350a00cc001000e002c0f9820b0dc20e2c00c8211010a32ca00cc38b0bde0334370866d099201b42b1804d011d002e00385ef0002082c370874d0456104466d85e90d0208545ce88a916ce090a003c6ad0002082c0ef801d03e61ba44418a651426001c108851500320004005820a804701040c38d2f0a650076000820b0bf2017c2848211097a23cc04e82a900aa15e460a4019897a381c0544007813200060008007008a008c050802900321ba44428a91011218d4030801c80332a0c01580290046000400380450e0e150c0028ea3003100ae00280290046028400080070dc218d4831807500f23b8c1bb86e906961c3408b88851106223c54887f714261da4599833906762d3c18885250d8600b43c181a50f9e09b2014c73900470004011802b0dd22214548809101b200a4838802300561ba4442809101b2151c000810f14e212f42798388812300ac374888314ca222c4378885152200043708091165a1c1c3848ed70a8603845df86831ae22d5479f81911b6e0a5c1fa4091800a001c011802b0dd2223c3b4888314ca22143fb8a9100021b8431a906301ea098c12680790e0a051c05f8ee306fa364c1d083a3183e238c0b7408981f21c1a015c045000e008c2f7803900560b7403ec0051aea2ef46bb8a1a8057001c02280230bde01f4164808903da374c558888515221c1c0b3888d14a2222c40c8a9d008a001c01c8001177e220c35685b90dc23c246e880b3134225e44b189a30082153c0da81b90fb620943da802b01ae137c2da8782811300142f780cd20c62e7c10386771e1e28d408c869b060501f60028007008a008c2f78d7500720004370863505922ac444288830fee29945098f5700fa23bc4f689cf136202cc1a5864506260cec0448a91017d02261098fcc80fb00145ca90630bde28c43408e211c1e10a46cf822480d300148318b9f07c209fc23b83ef009201b46a1825d051a0c1a011c07d000a001c2f780cd0cda01b4079802315060014384834309ad008e00280070bde008c01c82dd0c6a312c32b820100d1008e011807d8002032a026c0051b6606ca011c0050992001c2f780cd0cda01b4079804c80031cf4000401d800a003c05087fb152229c4370863500f2025c83180230e1609e41aa801d0c7226e446f8983138e0cfc0dc84bd191a249440e878b101220b42d381e1079e036a00ec6e111c60072011c5470e0a1822000c74d00461ba44428a9100fa18d438380e7008a1d34011807d0c6a1c1c2a1800701ea09fc38483430042012c04a86e9110a220c4468a65142629440448001014623ba044c6e9111a29444418a1311162a7443780450e9a008c03e86350e0e150c00380f504fe1c241a1802100960254048835302ce0e7437080bb01aa) (ReplayFast.packedGroup 6 0x1afc05886d10892196200ac0270002002c19e8249009608142a380070122174c71083cd080600a40fb808919ca29cc69040118002009c1028547004e002c00385f30146336c6e685e30d02175431a8826801f001c046802501a601ac02280b50cca1b6405c806e800f008c0138001000e07a4005833d0e7a2524198400780020254013802304ce07a4324800b067a18440038205001e092424b8011097a151c6dc80531bea226c44a85af0b6200dc15e87990f921fd42bd857d16da318c277827b00fe13ac05580cf034a1f5c02887670e3e0d02008c00f002616cc00581db099e026c36e400f8046000404a802704ce001c10281e90c92017c6dc88950f52299444d800b067a0fe41c58911141a0af455685790c7a1a045038e4f013e10e47254007804e008c000826703d2002c19e800f0046000401380130016001c0ed826703d2192426385a901360fe476881a90176212c44a87070a8613dc1e68e730b92024c0f0816c800f008c013800104ce07a4005833d000e003e198837d0ce9001e03b800b098e001c5038a55003a1b742c68047070a02a4711807d0185002e005869d001e17d40b5400f804e008c000801303d2002c34e86fb014201640078205097a151c383889b0f321f240088249092e213c63184ef011e0784063873d0c7600e42c5804d04fa019c123401180161a74031400f80161bec2c580cb0ff9002e00980270002002c045803d06620fe402085f504ce01640078df30d0217940928c7c801f002c0458d3d00ba17d41f784c7012e1b748138545028a188c1e1400b8002008c04a8027001607a413380590c22003c10284bd1b72226c44a8a650fea0fe41c58b19141a24442e58065155a194c31e87d1178e0d041a98258801f004c000800b03d2099c02c83f9002a0cc401f800f002100560138023012a37cc7478ded027e05040b48662801f18040ca400b80460004013807304ce01641fc8015040a125c007868b0d12002c1988ded1d1e06341fa400f8002009c1c581e900b2089c4138a0d0a9e154445488a70f322a440078708801700040118027007e09240f48205092e16cc02c868b0d12160c00581f7047e005c3cc87c918c6170c0f086d3109e13b42a180c7005e01a402640178002008c0138095071607a402c82270c221fe444d88a90312035c05f8d2d0e12087448887cf001e03fc0c6884b0682284c7ea8258802b009c011800103d201641138015066232ac6f9889b112a1a2c3cc8b6714ca050a00ac4c9007e006400a80170092047c02b8085016601b402a866f05a601c42ef824e80b3008c01380010c6a192404581e880a70004013802303d2081424b8547087d00a601a80288077000401f80788047004c00082de80271ce400080270e9a099c00985ef015a08140298091177a0fe4215803b097a151c011808911661c8c3408e0f20ae0c0c63e808100820ab408e82dc80470004056874d07f200ec00985ef00a6024413383310cd6008a01dc0010e9a0cc407a803a80a7004c2f784b7013a10440928e6480271ce401380010e9a10ac1fc826700a602b410280130a8e0164383882711361a0464387c9092e348202cc02700021d340298331015a081400985470c0e23cc24b8d210f92226c54f40538e72009c000874d08560fe413380ad011e0cc410280130a8e07a404e849700a637e438388270af615f444d879916ce016448c832a80b31ab43088be50299014e000802707f21d3413380ad0662004c0f4863f004615ec2be8001004e0fe43a68331015a081400985470d5a0ad454f814d11362d9c5f240238002009c102854716bd004e00080ad0026023c0fb80a10e9a0cc413381e9040a017c12483f90856014c19e8059065603dc47c884b10a621545328a510f9a055401187c280b3133c2d980a708260332029c0010e9a02841fc833100a600ee07b8001004e02841338e8f152a37b46f9818d00b1004e000874d066207a4056809d099e125c0648107082a104c084803b1f060ca42f0801301ee139c06c40138d3602842d980131c860e5c0ac40a78b661a5426785830a2617b460782ad0a76029c31640cd812e1b72056c0ad0bde033401240ad8e720004133874d0002009c198837d0696131c2848c7915221fdc6e88603153e0ce431a86950a86094405640dd804e0d2c1bd813f0675036e01380950a9e15440da40d9804e37c46e840d78002009c04a81e9017e34b40d2409580020cca013c001046500962638095004d00160768004801f003c01240d58dd60012065c151000902f675180048177076400240b7846e001205acff1000902ce0ad8004816302c400240a9825e0012051c4190009026e1728004810f021c002409989aa001204bcd43000902561068004812335d4002408f816e001200ac0150009022e8318004811306cc002408581160012041c2b10009020675c800480fb38f4002407988aa0012038c245000901be785800480d33934002405d973e001202bc0f30009015617d8004809f0c14002404d861a0012022c2090009010e10080048083081c002403f8636001201cc321000900d618e8004805b0014726806d04120c1436d86d902a235dc2c480331ea20b341d8828f1a7a05c2014c0050382145c6d380ed016234f41f64027898e11a200ec83d0009002e2c18005020a002c2ac80268023)) (q (ReplayFast.packedGroup 5 0x9c00780010006004c006800b0a86151c10284c7017a162c53e814f09ee02dc060810c801b000400780030012008c013800b031608142a384bd0be6034466d841101121aa42f4882f079a017443885d68017000400780050006139c00580530e7a005c198400b800a009c0078023000e00240058095000207a400a82050a8e05ec44d87991b76003444e886f1e7e09bc42d8a330526139c21f83d51c52117c4508895097a105c1298db704ae12b40528825031e04e2006c005004600040038027001e02540048019040a07a42a3817b11361e64273843f07aa190444a87f50d0e1a14008833101ba3a3c1bb8295028200343074019800200441988015002f00140078095000e009c00080030492139c0f484c70b16142c06c8413079a0f641e880bb09ee071470e826507c63a3a00ac1bd0005004639e8002801f0284001400b8e3a000e00280130002001c013826707320fe4001800b0e260812005c00500260004003802304ce0e64005818b00560cf4007833119360552007c00b011a001406f80028017004c0008005000e009c004802309ce07a400183f904ce0e6461d838b1826209c2918f6a8007004c0028007004e00041fc82670732000c6f983308007004c0028001004e008c0038009012a002c1fc8267073230ec1c588a9114e209c5b38a910a8634c45ef834306aa003c10280db18b6153c21981b9103a000c19e805f04922e1415e84a908820a7430e85b5056e04043b54003800a004c01d80030116020c010400f80260014013800100120254011800704ce0e641c58c3b114e2a445ef83551a620fe441384d900622e12005c005004e025400380230002002400984e703d20fe4133839918760e2c4538c13104e3dac54883bd08ba3b94696835500b62084220847d1709002600280010655001e002802700260004302400580460004013800b067a003c19882c7152a001c002800b0c6a0022007c73d0009002603a8060800b008c01380950002001c005833d04ce0fe41c5800506620d2c1638ae509ea36a440188010ffe09445b38a910fee29941b58b4f15562f1c556839301f6085409b80af043a0264275820501d60ecc04b808701890016000826707f203d400782050716004412484bd002e1e1c004800b0096001c0028d3d002900260008027012a0e2c00b8b670f92151c25e80070b72002c19e861101123234274855502760f3c10b8008802f008c0138095113622a4556806504390056000801301ea099c00783f90716004400a800b0096001c0e0803501de001408486bf005a005c00d804301aa025c0278b1d1e1e11c41d5862f04c200ca00bc06b0212) (q (ReplayFast.packedGroup 2 0x400a800d0492002c5c7889b113a1f24437885b00260014102801700220cc45ab82c5067a007c24e807a802f002400385b504ae187a009c027000e008c0008015001a002c340800500220cc4089833d0bea01041818a34800b00140038003002600040118027002a0034005802b067a044c39e8330802b) (ReplayFast.packedGroup 0 0x380230012009c00780950006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476952 : (runProg 6 (evenMask 217) (s2476952,get4 s2476952 0) p2476952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h29 h52 h58 h61 h64 h91 h107 h108 h112 h113 h115 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u27 Z1229 27) 29) 57)
  have good : Claims4 f s2476952 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R u1 Z6 1),(R u1 Z6 1)⟩,Z880,Z1745,(R u115 Z2683 115)⟩,⟨⟨(R u71 Z301 71),Z3854,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1093 70),(R u7 Z1967 7),Z2806⟩,⟨⟨(R u27 Z486 27),Z3948,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1309,(R (R Z2169 u108 108) u122 122),(R Z3155 u93 93)⟩,⟨⟨(R u7 Z688 7),Z4041,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1541 27),(R (R Z2407 u43 43) u48 48),Z3386⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3670,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u115 Z931 115),(R Z1822 u52 52),(R Z2724 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3879,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1127 7),(R u71 Z2004 71),(R u115 Z2845 115)⟩,⟨⟨(R Z552 u28 28),Z3974,(R Z552 u28 28),(R Z552 u28 28)⟩,Z1415,Z2280,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4090,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1609 u28 28) u64 64),(R u112 Z2465 112),Z3443⟩⟩,⟨⟨⟨Z161,Z3754,Z161,Z161⟩,Z990,(R Z1874 u5 5),Z2759⟩,⟨⟨(R u65 Z408 65),Z3904,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1174,(R u57 Z2074 57),Z2888⟩,⟨⟨(R u29 Z599 29),Z3994,(R u29 Z599 29),(R u29 Z599 29)⟩,(R (R u29 (R Z1454 u25 25) 29) u61 61),Z2328,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R u112 Z784 112),Z4112,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u65 Z1670 65),Z2560,Z3505⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3820,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1043,(R u6 Z1920 6),Z2784⟩,⟨⟨Z448,Z3930,Z448,Z448⟩,Z1215,Z2124,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u6 Z648 6),Z4016,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1499,Z2361,Z3331⟩,⟨⟨Z845,Z4150,Z845,Z845⟩,Z1716,(R u115 Z2630 115),Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z889,(R u107 Z1774 107),Z2691⟩,⟨⟨(R u71 Z309 71),Z3861,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1100 70),(R u7 Z1976 7),Z2814⟩,⟨⟨(R u107 Z507 107),Z3956,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1319 u122 122),(R u107 Z2214 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4046,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u29 (R u27 Z1546 27) 29),(R u112 (R u107 Z2413 107) 112),Z3410⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3696,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z952,Z1826,Z2742⟩,⟨⟨(R u1 Z370 1),Z3883,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1142 71),Z2017,(R u115 Z2850 115)⟩,⟨⟨Z559,Z3978,Z559,Z559⟩,Z1419,Z2287,(R Z3236 u64 64)⟩,⟨⟨Z739,Z4097,Z739,Z739⟩,(R u128 Z1626 128),(R u128 (R u112 Z2477 112) 128),Z3467⟩⟩,⟨⟨⟨Z189,Z3773,Z189,Z189⟩,Z1000,Z1884,Z2764⟩,⟨⟨Z422,Z3908,Z422,Z422⟩,Z1186,(R u121 Z2096 121),(R u128 Z2899 128)⟩,⟨⟨Z613,Z4002,Z613,Z613⟩,(R u29 Z1484 29),Z2336,(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨(R u1 Z798 1),Z4119,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1684 65),(R (R Z2567 u52 52) u58 58),Z3512⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3826,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),(R u70 Z1935 70),Z2788⟩,⟨⟨Z454,Z3934,Z454,Z454⟩,Z1286,(R Z2138 u58 58),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z656,Z4023,Z656,Z656⟩,Z1520,(R u112 Z2366 112),Z3339⟩,⟨⟨Z856,Z4159,Z856,Z856⟩,Z1722,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,Z896,(R u115 (R u107 Z1780 107) 115),Z2700⟩,⟨⟨(R u71 Z313 71),Z3866,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,(R u71 Z1991 71),(R Z2829 u51 51)⟩,⟨⟨Z528,Z3962,Z528,Z528⟩,(R (R u27 (R Z1344 u25 25) 27) u28 28),(R (R (R u107 Z2221 107) u108 108) u123 123),(R u128 Z3186 128)⟩,⟨⟨(R u7 Z706 7),Z4052,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1552 27),(R u107 Z2419 107),Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z976 u28 28) u52 52),Z1848,(R Z2751 u113 113)⟩,⟨⟨(R u1 Z383 1),Z3895,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1152 71),(R u112 Z2039 112),Z2863⟩,⟨⟨(R Z577 u108 108),Z3982,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1423 u91 91),(R Z2299 u61 61),(R u128 Z3292 128)⟩,⟨⟨(R Z763 u48 48),Z4101,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1634,(R u57 Z2497 57),Z3488⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3780,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1004,Z1895,Z2768⟩,⟨⟨Z431,Z3916,Z431,Z431⟩,Z1196,(R u121 (R u107 Z2104 107) 121),(R u57 Z2921 57)⟩,⟨⟨(R (R Z632 u69 69) u93 93),Z4008,(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,(R u29 Z1488 29),Z2348,Z3317⟩,⟨⟨(R u1 Z811 1),Z4133,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1696,Z2586,Z3519⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3830,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1071 6),(R u70 Z1944 70),Z2796⟩,⟨⟨Z463,Z3938,Z463,Z463⟩,(R (R Z1294 u25 25) u58 58),(R Z2143 u58 58),(R u128 Z3096 128)⟩,⟨⟨(R u70 Z668 70),Z4029,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1528 u93 93),(R u112 Z2371 112),Z3373⟩,⟨⟨Z866,Z4163,Z866,Z866⟩,Z1730,(R u115 Z2675 115),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z903 27),Z1810,Z2710⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3875,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1120 7),(R u71 Z1999 71),(R u115 Z2838 115)⟩,⟨⟨Z540,Z3970,Z540,Z540⟩,(R u27 (R Z1348 u25 25) 27),Z2239,(R u128 Z3199 128)⟩,⟨⟨(R u71 Z720 71),Z4059,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1583 u91 91) u93 93),(R u107 Z2425 107),Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3743,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z981,Z1852,Z2755⟩,⟨⟨(R u65 Z399 65),Z3900,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,Z2060,(R Z2883 u64 64)⟩,⟨⟨(R u29 Z586 29),Z3990,(R u29 Z586 29),(R u29 Z586 29)⟩,(R (R u29 (R Z1450 u25 25) 29) u61 61),Z2324,(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨(R u112 Z775 112),Z4108,(R u112 Z775 112),(R u112 Z775 112)⟩,(R u1 Z1650 1),Z2541,Z3496⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3803,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1027 u5 5),Z1905,Z2778⟩,⟨⟨Z440,Z3922,Z440,Z440⟩,Z1210,Z2117,(R u121 Z2941 121)⟩,⟨⟨(R u6 Z641 6),Z4012,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1493,(R u112 Z2357 112),Z3321⟩,⟨⟨(R u65 Z830 65),Z4138,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1705,(R (R Z2592 u113 113) u122 122),Z3545⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3837,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1077 6),(R u70 Z1951 70),Z2802⟩,⟨⟨Z472,Z3944,Z472,Z472⟩,Z1301,(R Z2165 u108 108),(R u121 Z3137 121)⟩,⟨⟨(R u70 Z677 70),Z4035,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u29 Z1536 29),Z2382,Z3380⟩,⟨⟨Z873,Z4167,Z873,Z873⟩,Z1741,(R u115 Z2679 115),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R u1 Z7 1),(R u1 Z7 1)⟩,Z882,Z1746,Z2687⟩,⟨⟨(R u71 Z302 71),Z3858,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1095 70),(R u7 Z1968 7),Z2808⟩,⟨⟨(R Z496 u43 43),Z3953,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1312,(R u107 Z2207 107),Z3158⟩,⟨⟨(R u7 Z691 7),Z4043,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1543,(R u112 (R u107 Z2409 107) 112),Z3388⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3689,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u115 Z937 115),(R Z1823 u52 52),Z2728⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3880,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1129 7),Z2005,Z2846⟩,⟨⟨(R Z553 u28 28),Z3975,(R Z553 u28 28),(R Z553 u28 28)⟩,Z1416,Z2281,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4091,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1610 u28 28) u64 64),(R u128 (R u112 Z2469 112) 128),Z3445⟩⟩,⟨⟨⟨Z162,Z3756,Z162,Z162⟩,Z993,(R Z1875 u5 5),Z2760⟩,⟨⟨(R u65 Z411 65),Z3905,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1176,(R u57 Z2081 57),(R u128 Z2890 128)⟩,⟨⟨(R Z602 u5 5),Z3997,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1481,Z2329,(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨Z786,Z4114,Z786,Z786⟩,(R u65 Z1673 65),(R (R Z2562 u52 52) u58 58),Z3508⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3823,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1051 u69 69) u93 93),(R u6 Z1923 6),Z2785⟩,⟨⟨Z450,Z3931,Z450,Z450⟩,(R u121 Z1251 121),Z2126,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u6 Z650 6),Z4019,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1500,Z2362,Z3333⟩,⟨⟨Z847,Z4151,Z847,Z847⟩,Z1718,(R u115 Z2639 115),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3627,(R u65 Z21 65),(R u65 Z21 65)⟩,Z892,(R u115 Z1775 115),Z2692⟩,⟨⟨(R u71 Z310 71),Z3862,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1102 70),(R u7 Z1977 7),Z2815⟩,⟨⟨(R u107 Z513 107),Z3957,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1320 u122 122),(R (R (R u107 Z2217 107) u108 108) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4047,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u29 (R u27 Z1547 27) 29),(R u112 (R u107 Z2414 107) 112),Z3415⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3707,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z963,Z1828,(R Z2747 u113 113)⟩,⟨⟨(R u1 Z373 1),Z3884,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),Z2023,Z2856⟩,⟨⟨Z561,Z3979,Z561,Z561⟩,Z1420,Z2289,(R Z3237 u61 61)⟩,⟨⟨Z745,Z4098,Z745,Z745⟩,(R u128 Z1629 128),(R u112 (R Z2483 u108 108) 112),Z3469⟩⟩,⟨⟨⟨Z190,Z3775,Z190,Z190⟩,Z1001,Z1886,Z2765⟩,⟨⟨Z424,Z3913,Z424,Z424⟩,Z1187,(R u121 Z2098 121),(R u128 Z2900 128)⟩,⟨⟨Z619,Z4005,Z619,Z619⟩,(R u29 Z1485 29),Z2337,(R u128 (R u112 Z3309 112) 128)⟩,⟨⟨(R u1 Z802 1),Z4120,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1687 u113 113),Z2579,Z3514⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3827,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1065 6),(R u70 Z1938 70),Z2790⟩,⟨⟨Z457,Z3935,Z457,Z457⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R Z2140 u58 58),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4025,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1523,(R u112 Z2367 112),Z3341⟩,⟨⟨Z858,Z4160,Z858,Z858⟩,Z1724,(R (R u115 Z2645 115) u123 123),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,(R u115 (R u107 Z1786 107) 115),Z2704⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3868,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1113 7),(R u71 Z1993 71),(R Z2832 u51 51)⟩,⟨⟨Z531,Z3965,Z531,Z531⟩,(R (R u27 (R Z1345 u25 25) 27) u28 28),(R (R u107 Z2222 107) u123 123),(R u128 Z3187 128)⟩,⟨⟨Z709,Z4054,Z709,Z709⟩,(R u27 Z1553 27),(R u107 Z2420 107),Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z977 u28 28) u52 52),(R Z1849 u108 108),(R Z2752 u113 113)⟩,⟨⟨(R u1 Z386 1),Z3896,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1153 71),Z2043,Z2869⟩,⟨⟨(R Z578 u108 108),Z3983,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1424 u91 91),(R Z2301 u61 61),(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨Z768,Z4102,Z768,Z768⟩,Z1640,(R u57 Z2505 57),Z3489⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3782,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u29 Z1013 29),(R Z1900 u69 69),Z2770⟩,⟨⟨Z433,Z3917,Z433,Z433⟩,Z1200,(R u121 (R u107 Z2106 107) 121),(R u57 Z2926 57)⟩,⟨⟨Z633,Z4009,Z633,Z633⟩,(R u29 Z1490 29),(R Z2351 u48 48),Z3318⟩,⟨⟨(R u65 Z821 65),Z4135,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1699,(R (R Z2588 u113 113) u122 122),Z3521⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3832,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1073 6),(R u70 Z1947 70),Z2797⟩,⟨⟨Z466,Z3940,Z466,Z466⟩,(R (R Z1295 u28 28) u58 58),Z2150,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),Z4030,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1531 u93 93),Z2372,Z3375⟩,⟨⟨Z868,Z4164,Z868,Z868⟩,Z1731,(R u115 Z2676 115),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3658,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z921 u51 51),Z1812,Z2713⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3876,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1122 7),(R u71 Z2000 71),(R u115 Z2839 115)⟩,⟨⟨(R Z548 u28 28),Z3971,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1412,Z2243,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z723 71),Z4060,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1586 u91 91) u93 93),(R u107 Z2427 107),Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3746,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z984,Z1860,Z2756⟩,⟨⟨(R u65 Z402 65),Z3901,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1163,Z2064,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z587,Z3991,Z587,Z587⟩,(R (R u29 (R Z1451 u25 25) 29) u61 61),Z2325,(R u128 Z3299 128)⟩,⟨⟨Z777,Z4109,Z777,Z777⟩,(R u1 Z1656 1),Z2547,Z3498⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3806,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1031,(R u6 Z1912 6),Z2780⟩,⟨⟨Z442,Z3925,Z442,Z442⟩,Z1212,Z2118,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z642 6),Z4013,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1494,(R u112 Z2358 112),Z3324⟩,⟨⟨(R u65 Z832 65),Z4139,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1707,(R Z2593 u122 122),Z3546⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3839,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),Z1952,Z2803⟩,⟨⟨Z474,Z3945,Z474,Z474⟩,Z1303,(R (R Z2166 u108 108) u122 122),(R u121 Z3142 121)⟩,⟨⟨(R u70 Z679 70),Z4036,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u29 Z1537 29),Z2396,Z3382⟩,⟨Z875,Z1742,(R u115 Z2680 115),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R u1 Z15 1),(R u1 Z15 1)⟩,Z884,Z1747,Z2688⟩,⟨⟨(R u71 Z303 71),Z3859,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1097 70),(R u7 Z1973 7),Z2809⟩,⟨⟨Z501,Z3954,Z501,Z501⟩,(R Z1317 u122 122),(R u107 Z2209 107),Z3178⟩,⟨⟨(R u7 Z694 7),Z4044,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1544,(R u112 Z2411 112),Z3390⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3690,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z945 u91 91),(R Z1824 u52 52),Z2729⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3881,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1130 7),Z2011,Z2847⟩,⟨⟨Z554,Z3976,Z554,Z554⟩,Z1417,Z2283,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4093,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1612 u28 28) u64 64),(R u128 (R u112 Z2471 112) 128),Z3446⟩⟩,⟨⟨⟨Z187,Z3757,Z187,Z187⟩,Z998,Z1880,Z2761⟩,⟨⟨Z417,Z3906,Z417,Z417⟩,Z1178,(R u57 Z2083 57),(R u128 Z2893 128)⟩,⟨⟨Z607,Z3998,Z607,Z607⟩,(R u29 Z1482 29),Z2334,(R u128 Z3305 128)⟩,⟨⟨Z792,Z4116,Z792,Z792⟩,(R u65 Z1675 65),(R (R Z2563 u52 52) u58 58),Z3509⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3824,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1057,(R u6 Z1924 6),Z2786⟩,⟨⟨Z451,Z3932,Z451,Z451⟩,(R u121 Z1252 121),Z2128,Z3052⟩,⟨⟨(R u6 Z651 6),Z4020,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1518,Z2363,Z3335⟩,⟨⟨Z849,Z4152,Z849,Z849⟩,Z1720,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,(R u107 Z1777 107),Z2693⟩,⟨⟨(R u71 Z311 71),Z3863,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),(R u7 Z1978 7),Z2820⟩,⟨⟨(R Z521 u91 91),Z3958,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1321 u122 122),(R (R (R u107 Z2219 107) u108 108) u123 123),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4050,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u29 Z1549 29),(R u112 (R u107 Z2415 107) 112),Z3417⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3708,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z974 u52 52),(R Z1846 u108 108),(R Z2748 u113 113)⟩,⟨⟨(R u1 Z377 1),Z3885,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R Z2033 u48 48),Z2859⟩,⟨⟨(R Z575 u108 108),Z3980,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1421,Z2294,(R Z3263 u123 123)⟩,⟨⟨Z751,Z4099,Z751,Z751⟩,(R u128 Z1631 128),(R u57 Z2493 57),Z3470⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3776,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1002,Z1890,Z2766⟩,⟨⟨Z425,Z3914,Z425,Z425⟩,Z1191,(R u121 Z2100 121),Z2908⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4006,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R u29 Z1486 29),Z2339,(R u128 (R u112 Z3310 112) 128)⟩,⟨⟨(R u1 Z804 1),Z4121,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1693,Z2580,Z3515⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3828,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1067 6),(R u70 Z1940 70),Z2791⟩,⟨⟨Z459,Z3936,Z459,Z459⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R Z2141 u58 58),(R (R (R Z3076 u28 28) u52 52) u58 58)⟩,⟨⟨(R u70 Z664 70),Z4027,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1525,(R u112 Z2368 112),Z3351⟩,⟨⟨Z860,Z4161,Z860,Z860⟩,Z1725,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,Z898,(R u115 (R u107 Z1789 107) 115),Z2706⟩,⟨⟨Z315,Z3873,Z315,Z315⟩,(R u7 Z1116 7),(R u71 Z1994 71),(R u115 Z2833 115)⟩,⟨⟨Z532,Z3966,Z532,Z532⟩,(R (R u27 (R Z1346 u25 25) 27) u28 28),Z2237,(R u128 Z3188 128)⟩,⟨⟨(R u71 Z714 71),Z4056,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1581 u91 91) u93 93),(R u107 Z2421 107),Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z978,(R Z1850 u108 108),Z2753⟩,⟨⟨(R Z391 u25 25),Z3897,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u71 Z1155 71),(R u112 Z2048 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z579 u108 108),Z3984,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1426 u91 91),(R Z2302 u61 61),(R u128 Z3294 128)⟩,⟨⟨Z771,Z4104,Z771,Z771⟩,(R u1 Z1644 1),(R u57 Z2506 57),Z3491⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3783,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u29 Z1019 29),(R Z1901 u69 69),Z2771⟩,⟨⟨Z434,Z3918,Z434,Z434⟩,Z1202,(R u121 Z2107 121),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u61 61)⟩,⟨⟨(R u6 Z635 6),Z4010,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u29 Z1491 29),(R Z2353 u48 48),Z3319⟩,⟨⟨(R u65 Z824 65),Z4136,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1701,(R (R Z2589 u113 113) u122 122),Z3522⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3833,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1074 6),(R u70 Z1949 70),Z2800⟩,⟨⟨Z468,Z3942,Z468,Z468⟩,Z1298,Z2161,(R u121 Z3132 121)⟩,⟨⟨(R u70 Z673 70),Z4031,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1534,Z2374,Z3376⟩,⟨⟨Z870,Z4165,Z870,Z870⟩,Z1733,(R u115 Z2677 115),Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3661,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z925,(R Z1820 u52 52),(R Z2721 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3877,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1124 7),(R u71 Z2002 71),(R u115 Z2843 115)⟩,⟨⟨(R Z550 u28 28),Z3972,(R Z550 u28 28),(R Z550 u28 28)⟩,Z1413,Z2276,Z3211⟩,⟨⟨(R u71 Z726 71),Z4061,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1587,(R u112 Z2463 112),Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3749,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z986,Z1866,Z2757⟩,⟨⟨(R u65 Z403 65),Z3902,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1170,(R u57 Z2070 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u29 Z590 29),Z3992,(R u29 Z590 29),(R u29 Z590 29)⟩,(R (R u29 Z1452 29) u61 61),Z2326,(R u128 (R u112 Z3300 112) 128)⟩,⟨⟨(R u112 Z778 112),Z4110,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u1 Z1658 1),Z2548,Z3500⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3816,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1034,(R u6 Z1914 6),Z2782⟩,⟨⟨Z443,Z3926,Z443,Z443⟩,Z1213,Z2119,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R u6 Z644 6),Z4014,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1496,(R u112 Z2359 112),Z3325⟩,⟨⟨(R u65 Z835 65),Z4148,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1710,(R u115 Z2626 115),Z3548⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3840,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1089 70),(R u7 Z1962 7),Z2804⟩,⟨⟨(R u27 Z477 27),Z3946,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1306,(R (R Z2167 u108 108) u122 122),(R u121 Z3143 121)⟩,⟨⟨Z682,Z4037,Z682,Z682⟩,(R u29 Z1538 29),Z2398,Z3384⟩,⟨Z876,Z1743,(R u115 Z2681 115),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,Z886,(R (R Z1772 u43 43) u51 51),Z2689⟩,⟨⟨(R u71 Z308 71),Z3860,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1099 70),(R u7 Z1974 7),Z2810⟩,⟨⟨(R u107 Z504 107),Z3955,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1318 u122 122),(R u107 Z2211 107),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4045,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u29 (R u27 Z1545 27) 29),(R u112 Z2412 112),Z3403⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3692,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z951,(R Z1825 u52 52),Z2735⟩,⟨⟨Z368,Z3882,Z368,Z368⟩,(R u71 Z1139 71),Z2014,(R u115 Z2849 115)⟩,⟨⟨Z556,Z3977,Z556,Z556⟩,Z1418,Z2285,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z735,Z4095,Z735,Z735⟩,(R (R Z1613 u28 28) u64 64),(R u128 (R u112 Z2475 112) 128),Z3456⟩⟩,⟨⟨⟨Z188,Z3763,Z188,Z188⟩,Z999,Z1881,Z2762⟩,⟨⟨Z421,Z3907,Z421,Z421⟩,Z1181,(R u121 (R u107 Z2093 107) 121),Z2898⟩,⟨⟨Z610,Z4001,Z610,Z610⟩,(R u29 Z1483 29),Z2335,(R u128 (R u112 Z3306 112) 128)⟩,⟨⟨(R u1 Z795 1),Z4118,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1679 65),(R (R Z2565 u52 52) u58 58),Z3510⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3825,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1060 6),(R u6 Z1925 6),Z2787⟩,⟨⟨Z453,Z3933,Z453,Z453⟩,Z1269,Z2130,(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4021,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1519,Z2365,Z3337⟩,⟨⟨Z854,Z4158,Z854,Z854⟩,Z1721,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,Z895,(R u115 Z1778 115),Z2699⟩,⟨⟨(R u71 Z312 71),Z3864,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,(R u71 Z1988 71),Z2821⟩,⟨⟨Z527,Z3961,Z527,Z527⟩,(R (R u27 (R Z1343 u25 25) 27) u28 28),(R (R (R u107 Z2220 107) u108 108) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z704 7),Z4051,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u29 Z1550 29),(R u112 Z2416 112),Z3424⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3710,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z975 u28 28) u52 52),(R Z1847 u108 108),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z379 1),Z3886,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),(R Z2035 u48 48),Z2862⟩,⟨⟨(R Z576 u108 108),Z3981,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1422 u91 91),(R Z2297 u61 61),(R u128 Z3291 128)⟩,⟨⟨(R Z761 u48 48),Z4100,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u128 Z1632 128),(R u57 Z2496 57),Z3472⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3778,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1003,Z1892,Z2767⟩,⟨⟨Z428,Z3915,Z428,Z428⟩,Z1194,(R u121 (R u107 Z2102 107) 121),(R u57 Z2920 57)⟩,⟨⟨(R (R Z631 u69 69) u93 93),Z4007,(R (R Z631 u69 69) u93 93),(R (R Z631 u69 69) u93 93)⟩,(R u29 Z1487 29),Z2346,(R u128 Z3312 128)⟩,⟨⟨(R u1 Z808 1),Z4122,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1695,Z2583,Z3517⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3829,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1069 6),(R u70 Z1941 70),Z2792⟩,⟨⟨Z460,Z3937,Z460,Z460⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R Z2142 u58 58),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4028,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1526,(R u112 Z2369 112),Z3372⟩,⟨⟨Z863,Z4162,Z863,Z863⟩,Z1727,(R u115 Z2674 115),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z900 27),Z1799,Z2707⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3874,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1118 7),(R u71 Z1997 71),(R u115 Z2837 115)⟩,⟨⟨Z534,Z3969,Z534,Z534⟩,(R (R u27 Z1347 27) u28 28),Z2238,(R u128 Z3198 128)⟩,⟨⟨(R u71 Z717 71),Z4058,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1582 u91 91) u93 93),Z2422,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z979,(R Z1851 u108 108),Z2754⟩,⟨⟨(R u65 Z396 65),Z3899,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),(R u112 Z2054 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z580,Z3989,Z580,Z580⟩,(R u29 Z1430 29),Z2323,(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨(R u112 Z772 112),Z4106,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u1 Z1649 1),(R Z2511 u51 51),Z3495⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3801,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u29 Z1022 29),(R Z1902 u69 69),Z2776⟩,⟨⟨Z437,Z3921,Z437,Z437⟩,Z1207,(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨(R u6 Z638 6),Z4011,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1492,(R u112 Z2356 112),Z3320⟩,⟨⟨(R u65 Z826 65),Z4137,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1704,(R (R Z2591 u113 113) u122 122),Z3524⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3835,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1076 6),(R u70 Z1950 70),Z2801⟩,⟨⟨Z469,Z3943,Z469,Z469⟩,Z1300,(R (R Z2164 u108 108) u122 122),(R u121 Z3136 121)⟩,⟨⟨(R u70 Z676 70),Z4032,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u29 (R u27 Z1535 27) 29),Z2380,Z3378⟩,⟨⟨Z872,Z4166,Z872,Z872⟩,Z1736,(R u115 Z2678 115),Z3591⟩⟩⟩,⟨⟨⟨⟨Z35,Z3663,Z35,Z35⟩,(R u115 Z928 115),Z1821,(R Z2722 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3878,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1126 7),(R u71 Z2003 71),(R u115 Z2844 115)⟩,⟨⟨(R Z551 u28 28),Z3973,(R Z551 u28 28),(R Z551 u28 28)⟩,Z1414,Z2278,Z3231⟩,⟨⟨(R u71 Z727 71),Z4062,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1601,(R u128 (R u112 Z2464 112) 128),Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3750,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z987,Z1869,Z2758⟩,⟨⟨(R u65 Z405 65),Z3903,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1172,(R u57 Z2072 57),(R u128 Z2887 128)⟩,⟨⟨(R u29 Z596 29),Z3993,(R u29 Z596 29),(R u29 Z596 29)⟩,(R (R u29 (R Z1453 u25 25) 29) u61 61),Z2327,(R u128 Z3301 128)⟩,⟨⟨(R u112 Z781 112),Z4111,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1661,Z2551,Z3501⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3817,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1037,(R u6 Z1918 6),Z2783⟩,⟨⟨Z446,Z3929,Z446,Z446⟩,Z1214,Z2122,(R u57 Z3000 57)⟩,⟨⟨(R u6 Z647 6),Z4015,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1497,Z2360,Z3328⟩,⟨⟨(R Z840 u113 113),Z4149,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1715,(R u115 Z2627 115),Z3563⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3841,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1091 70),(R u7 Z1965 7),Z2805⟩,⟨⟨(R u27 Z480 27),Z3947,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1307,(R Z2168 u122 122),(R u121 Z3148 121)⟩,⟨⟨Z686,Z4039,Z686,Z686⟩,(R u27 Z1540 27),(R (R Z2404 u43 43) u48 48),Z3385⟩,⟨Z878,Z1744,(R u115 Z2682 115),Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476952 ok2476952)
