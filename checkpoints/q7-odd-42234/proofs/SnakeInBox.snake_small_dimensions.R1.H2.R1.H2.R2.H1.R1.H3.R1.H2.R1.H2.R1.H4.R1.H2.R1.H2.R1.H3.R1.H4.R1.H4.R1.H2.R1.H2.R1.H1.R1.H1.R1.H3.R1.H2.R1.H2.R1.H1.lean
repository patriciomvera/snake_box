import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2444370 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8892402629997261095088) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 3195245) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808193998979228) (lf 66526426767385)) (node (node (lf 1695889) (lf 14093884494345342271550) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 16643981317) (lf 3288703013) (lf 3288703013)) (lf 7121298999747529801888) (lf 105785658228184424664121374)) (node (node (lf 119307817394327) (lf 3522835) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187603) (lf 1917073) (lf 3557187603) (lf 3557187603)) (lf 119310502125705) (lf 130857454854310)) (node (node (lf 10805829783) (lf 3162431) (lf 10805829783) (lf 10805829783)) (node (lf 101717107875993) (lf 109963645616186) (lf 101717107875993) (lf 101717107875993)) (lf 16040714443) (lf 139104396091597))) (node (node (node (lf 172037) (lf 1876149) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 3539315) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672815) (lf 121510733373595)) (node (node (lf 1204243) (lf 141304358969569) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 12214255623) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 53332690018337)) (node (node (lf 10404368998033204142098) (lf 3490077) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148056213) (lf 123155503644696) (lf 12148056213) (lf 12148056213)) (lf 129206509478091) (lf 132506789404901)) (node (node (lf 87045020344130017658339344) (lf 3375433) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1531963) (lf 131954281152576) (lf 1531963) (lf 1531963)) (lf 101553901350691461298487312) (lf 132507192090855))) (node (node (node (lf 1122313) (lf 545000433077911608) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 3473791) (lf 101716168335497) (lf 101716168335497)) (lf 140200551866543) (lf 6510321693)) (node (node (lf 86321931657363) (lf 9482770504547611443392) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 1916935) (lf 12819226795) (lf 12819226795)) (lf 5302198343) (lf 9445746397716005191840)) (node (node (lf 1946378261) (lf 3457321) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552431766) (lf 126455112319016) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315529805) (lf 136905372803241)) (node (node (lf 6644080675) (lf 3359063) (lf 6644080675) (lf 6644080675)) (node (lf 68723839311931) (lf 131956025983066) (lf 68723839311931) (lf 68723839311931)) (lf 6241689621) (lf 9372026984762366017742))) (node (node (node (lf 1417361) (lf 2072701) (lf 1417361) (lf 1417361)) (node (lf 1342097980676988962) (lf 12214255621) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 11806208975238779502624) (lf 6510338139)) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 12214255633) (lf 106114751783085) (lf 106114751783085)) (lf 48933166964805) (lf 1062977070777794724)) (node (node (lf 12684861589) (lf 3359031) (lf 12684861589) (lf 12684861589)) (node (lf 31339638497305) (lf 136351522422836) (lf 31339638497305) (lf 31339638497305)) (lf 5436465227) (lf 1941613)) (node (node (lf 99517145063587) (lf 3375457) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187741) (lf 17047519358) (lf 106115557187741) (lf 106115557187741)) (lf 991321) (lf 13577312605488242360368)))) (node (node (node (node (lf 1204357) (lf 1007735) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 3309935) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244511) (lf 136903761928345)) (node (node (lf 1433759) (lf 140203773386943) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 17046683653) (lf 7315365933) (lf 7315365933)) (lf 9445602264933327044768) (lf 140202833862863)) (node (node (lf 101715631349897) (lf 3211543) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 16644186232) (lf 1482805) (lf 1482805)) (lf 8560262142083443769540) (lf 1908841)) (node (node (lf 12819095707) (lf 3375425) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703129) (lf 126456320278586) (lf 106115288703129) (lf 106115288703129)) (lf 8781650092566125297862) (lf 9298240007368015970476))) (node (node (node (lf 1220741) (lf 991351) (lf 1220741) (lf 1220741)) (node (lf 31339370061861) (lf 3219847) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405495) (lf 122060556427418)) (node (node (lf 10109040946669330530323) (lf 141304358772929) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 4228259887) (lf 12885426183) (lf 4228259887) (lf 4228259887)) (lf 11953832472922519257092) (lf 12986944728738332016672)) (node (node (lf 102814874558611) (lf 3277089) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638441930775) (lf 131951596797976) (lf 34638441930775) (lf 34638441930775)) (lf 120410416439491) (lf 136905372803303)) (node (node (lf 106113677910169) (lf 3162443) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124557991190806554) (lf 123158724870216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 123709085573321) (lf 140203907735783))) (node (node (node (lf 110512261243017) (lf 16712016089) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289417) (lf 1089543) (lf 128104984289417) (lf 128104984289417)) (lf 7084410014100092207262) (lf 8389369885)) (node (node (lf 810733704834072708) (lf 3195139) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040583343) (lf 16643981319) (lf 16040583343) (lf 16040583343)) (lf 6912860231) (lf 6913024067)) (node (node (lf 4093911069) (lf 3260715) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813353) (lf 138549740404776) (lf 31339772813353) (lf 31339772813353)) (lf 14027432139) (lf 8855486620552901755048)) (node (node (lf 6644129827) (lf 3490135) (lf 6644129827) (lf 6644129827)) (node (lf 68723570860077) (lf 15302656096) (lf 68723570860077) (lf 68723570860077)) (lf 186923151294484) (lf 9372026984762097385646))) (node (node (node (lf 1679517) (lf 14020088513050138345532) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 12885991488) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744829) (lf 6510338127)) (node (node (lf 1253401) (lf 3178765) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 12885426193) (lf 132504104607919) (lf 132504104607919)) (lf 57729796874311) (lf 57731273482279)) (node (node (lf 1302559) (lf 3506487) (lf 1302559) (lf 1302559)) (node (lf 66524816023593) (lf 105565330604086) (lf 66524816023593) (lf 66524816023593)) (lf 5302214727) (lf 132507057873125)) (node (node (lf 125905692598437) (lf 3490145) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021045) (lf 138553901154406) (lf 139100906021045) (lf 139100906021045)) (lf 6510288921) (lf 141303419363561)))) (node (node (node (node (lf 1335431) (lf 1007667) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 3441009) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956087) (lf 136354006106264)) (node (node (lf 139273) (lf 1153061708313116862) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 1105937) (lf 12684992683) (lf 12684992683)) (lf 5033730115) (lf 1144037465621479630)) (node (node (lf 7969822186296669536392) (lf 3408153) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638464533) (lf 17046839422) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443769480) (lf 66527500755017)) (node (node (lf 14966841503) (lf 3547567) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280857) (lf 138550948364346) (lf 136901614280857) (lf 136901614280857)) (lf 62127843434569) (lf 69826572574823))) (node (node (node (lf 73735) (lf 8523800631) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582308) (lf 3441021) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691372719) (lf 6510321755)) (node (node (lf 84672462880915) (lf 141303956250849) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468971) (lf 14630469639) (lf 7449468971) (lf 7449468971)) (lf 125907840344261) (lf 141302345490641)) (node (node (lf 120407194820755) (lf 3178789) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104703966975552176150) (lf 98967321215016) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 981897982156300482) (lf 136904835915945)) (node (node (lf 123705863938201) (lf 3490127) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911211163) (lf 131954818023496) (lf 105015911211163) (lf 105015911211163)) (lf 132505178579145) (lf 140203907735727))) (node (node (node (lf 237585) (lf 141303956185273) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 1089553) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1581121) (lf 123709890977949)) (node (node (lf 2080579607) (lf 3293443) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688745) (lf 17046683655) (lf 62125695688745) (lf 62125695688745)) (lf 127007486189767) (lf 130307766132933)) (node (node (lf 85837127663781805736280084) (lf 3211569) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558553) (lf 105565196386356) (lf 35737953558553) (lf 35737953558553)) (lf 14027432133) (lf 131407546245291)) (node (node (lf 11476983971) (lf 3440987) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311925) (lf 136354475212896) (lf 68723839311925) (lf 68723839311925)) (lf 1540282755513368598) (lf 62129856946257))) (node (node (node (lf 385041) (lf 141304224653533) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 1867781) (lf 129205167055019) (lf 129205167055019)) (lf 106115691323553) (lf 69825498701855)) (node (node (lf 84628054252200188107210772) (lf 3293453) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607913) (lf 14630469649) (lf 132504104607913) (lf 132504104607913)) (lf 99135754527527676485877768) (lf 108203214782563847118798918)) (node (node (lf 6375612447) (lf 3227961) (lf 6375612447) (lf 6375612447)) (node (lf 94300641436780481776779288) (lf 15302311990) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 7449862223) (lf 139104127639781)) (node (node (lf 8412526040113556504708) (lf 3228003) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557138589) (lf 16913350780) (lf 106115557138589) (lf 106115557138589)) (lf 6510288969) (lf 141303419347177)))) (node (node (node (node (lf 1597603) (lf 2040037) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 3391859) (lf 127005875298467) (lf 127005875298467)) (lf 34638576148511) (lf 12765696389844770185242)) (node (node (lf 1187977) (lf 141304359002353) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 11274616839) (lf 15906250925) (lf 15906250925)) (lf 13356277955) (lf 1144036915530023070)) (node (node (lf 50031738724379) (lf 3162395) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 102264782405656) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 50033081278531) (lf 66528037642281)) (node (node (lf 53330676293663) (lf 3342661) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614182553) (lf 123158187999296) (lf 136901614182553) (lf 136901614182553)) (lf 62128917192781) (lf 69826572574767))) (node (node (node (lf 1122439) (lf 2039929) (lf 1122439) (lf 1122439)) (node (lf 101716168335525) (lf 3359103) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117023) (lf 68725718605901)) (node (node (lf 1946361877) (lf 9482770506747171700960) (lf 1946361877) (lf 1946361877)) (node (lf 11879702695) (lf 1867783) (lf 11879702695) (lf 11879702695)) (lf 1026932878448541828) (lf 123709622460577)) (node (node (lf 981871590655615122) (lf 3162407) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 109962437656616) (lf 105015642742935) (lf 105015642742935)) (lf 5167996997) (lf 132506789388457)) (node (node (lf 8264866511433774596240) (lf 3375445) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103366643761306) (lf 123159932829786) (lf 103366643761306) (lf 103366643761306)) (lf 8855378520966094717072) (lf 140203773485263))) (node (node (node (lf 630813) (lf 8389615675) (lf 630813) (lf 630813)) (node (lf 25841543503907) (lf 11274616837) (lf 25841543503907) (lf 25841543503907)) (lf 35738356228129) (lf 139103322218653)) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446953) (lf 11274616849) (lf 62126769446953) (lf 62126769446953)) (lf 1035941177416278150) (lf 15906676933)) (node (node (lf 14832345243) (lf 3424565) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136281) (lf 15302295604) (lf 66524279136281) (lf 66524279136281)) (lf 15906480325) (lf 130857723322538)) (node (node (lf 29140078338083) (lf 3244383) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723570810909) (lf 1917156) (lf 68723570810909) (lf 68723570810909)) (lf 1540295950055555094) (lf 62129722695729))) (node (node (node (lf 647215) (lf 14093884496544902529118) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 1916933) (lf 1417261) (lf 1417261)) (lf 141300197728441) (lf 69825364451407)) (node (node (lf 88520954929301) (lf 3244303) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497287824) (lf 1867921) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119311039013063) (lf 108203214782563297027211302)) (node (node (lf 4228112407) (lf 3391803) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297269) (lf 136351656640566) (lf 136901614297269) (lf 136901614297269)) (lf 14966989007) (lf 139104127639725)) (node (node (lf 56627600613411) (lf 3424615) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298023808194401697964) (lf 139654083887216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 5973286937) (lf 132506789224625))))) (node (node (node (node (node (lf 548883) (lf 9445818464107209818288) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 3309933) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 136904298930377)) (node (node (lf 1302663) (lf 115457101795695841518534718) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 16644087928) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595545776) (lf 123710025195727)) (node (node (lf 119309428007063) (lf 3178773) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959873587) (lf 16107044881) (lf 3959873587) (lf 3959873587)) (lf 128107132035269) (lf 1071984270166769830)) (node (node (lf 12819112095) (lf 3277119) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297257) (lf 119859250413626) (lf 136901614297257) (lf 136901614297257)) (lf 14966972615) (lf 139104396091565))) (node (node (node (lf 303109) (lf 138555109966004) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 3252619) (lf 1384489) (lf 1384489)) (lf 69823216672799) (lf 122610245001371)) (node (node (lf 1543675923) (lf 141304358969537) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 12214919222) (lf 1433647) (lf 1433647)) (lf 4899512387) (lf 12986944728738600517712)) (node (node (lf 87421711769747) (lf 3178785) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163456660) (lf 15302066200) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 87046200935750735069642768) (lf 3408201) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 94905178124558541550665770) (lf 136352327729216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 114912858317001) (lf 140203907735787))) (node (node (node (lf 40134926082057) (lf 66527433523256) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 3506559) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866527) (lf 68725987057741)) (node (node (lf 99516071190675) (lf 9482761497348356702400) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 1917063) (lf 16040452267) (lf 16040452267)) (lf 56630151028807) (lf 9445746397716005126304)) (node (node (lf 4093878299) (lf 3162411) (lf 4093878299) (lf 4093878299)) (node (lf 104465886920854) (lf 15704850472) (lf 104465886920854) (lf 104465886920854)) (lf 6241755205) (lf 132506789159081)) (node (node (lf 2886000675) (lf 3408215) (lf 2886000675) (lf 2886000675)) (node (lf 33539064504365) (lf 136354072559706) (lf 33539064504365) (lf 33539064504365)) (lf 186923151458372) (lf 9372026984762366017710))) (node (node (node (lf 1679505) (lf 1711436586065690716) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 12214902838) (lf 102816082665643) (lf 102816082665643)) (lf 11806208974138999439392) (lf 53332690034767)) (node (node (lf 711652314142883974) (lf 3178761) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030849709) (lf 12215001142) (lf 132503030849709) (lf 132503030849709)) (lf 57729259987013) (lf 1892455)) (node (node (lf 14832345237) (lf 3408183) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119913) (lf 138550545711156) (lf 66524279119913) (lf 66524279119913)) (lf 5436465223) (lf 68727060930637)) (node (node (lf 125905424130211) (lf 3408225) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472891) (lf 15705358438) (lf 139101174472891) (lf 139101174472891)) (lf 729113) (lf 13577312604388730732592)))) (node (node (node (node (lf 1335429) (lf 974947) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 3342703) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956091) (lf 136354476007624)) (node (node (lf 1695903) (lf 140754603065566) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651620) (lf 17046741118) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9445602263833815416992) (lf 140202833862815)) (node (node (lf 6789122479188201341064) (lf 3227927) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286643) (lf 16912449553) (lf 33538930286643) (lf 33538930286643)) (lf 7969930299079227113608) (lf 66528037642343)) (node (node (lf 14966579355) (lf 3408193) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184565) (lf 15704997946) (lf 136902151184565) (lf 136902151184565)) (lf 1712209) (lf 9298226494919463764140))) (node (node (node (lf 1351813) (lf 8121147447) (lf 1351813) (lf 1351813)) (node (lf 57727649128485) (lf 3375485) (lf 57727649128485) (lf 57727649128485)) (lf 106115691405487) (lf 120960977551514)) (node (node (lf 10134659219) (lf 141304224686305) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 12886007872) (lf 7449485359) (lf 7449485359)) (lf 112713432342723) (lf 12986944727638820388896)) (node (node (lf 120407060603027) (lf 3293473) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772698647) (lf 136349643374616) (lf 31339772698647) (lf 31339772698647)) (lf 129206509461699) (lf 132506789404873)) (node (node (lf 123705863954585) (lf 3195211) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559979) (lf 15302459464) (lf 105016045559979) (lf 105016045559979)) (lf 132505178595529) (lf 132507192058063))) (node (node (node (lf 6198790635083801870468) (lf 16712016057) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 1106053) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751483038) (lf 105181121531399715726917660)) (node (node (lf 810733705035423876) (lf 3219847) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8781505959783715651750) (lf 16644104312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98531217785703672605851654) (lf 6913024035)) (node (node (lf 6241394717) (lf 3309867) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813337) (lf 139649252048936) (lf 31339772813337) (lf 31339772813337)) (lf 13758980293) (lf 9150634525732254580904)) (node (node (lf 87650737709102135901454371) (lf 3539287) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570860061) (lf 126458870415456) (lf 68723570860061) (lf 68723570860061)) (lf 1531274456746983444) (lf 9372022478413690945710))) (node (node (node (lf 1679533) (lf 1711436585126035516) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 13422862408) (lf 129205167038635) (lf 129205167038635)) (lf 106115691389105) (lf 8523620447)) (node (node (lf 18143619768341) (lf 3195149) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766697) (lf 12886089792) (lf 106114751766697) (lf 106114751766697)) (lf 99135754527527676485877828) (lf 61029942616135)) (node (node (lf 2214846491) (lf 3522871) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023577) (lf 109963377180726) (lf 66524816023577) (lf 66524816023577)) (lf 7449731147) (lf 139104396091627)) (node (node (lf 125906229469349) (lf 3514795) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021037) (lf 139653412798566) (lf 139100906021037) (lf 139100906021037)) (lf 8120901705) (lf 141303419363537)))) (node (node (node (node (lf 1597575) (lf 811059) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 3457393) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956079) (lf 1794139)) (node (node (lf 270353) (lf 1153061708313116862) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 1187975) (lf 15906218155) (lf 15906218155)) (lf 6644342851) (lf 1008928926708908190)) (node (node (lf 7969822190145161576584) (lf 3424537) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608782372) (lf 92369177608216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8560262142083443753096) (lf 66527500754985)) (node (node (lf 8191210140627843104918) (lf 3178821) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288604825) (lf 139650460008506) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192783) (lf 62129856897103))) (node (node (node (lf 188423) (lf 974951) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582280) (lf 3473789) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691372703) (lf 68725987057755)) (node (node (lf 1220629) (lf 141303956250817) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 14630838362) (lf 4228243495) (lf 4228243495)) (lf 918844288368394372) (lf 123710025113761)) (node (node (lf 120409073901723) (lf 3195173) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730989123407757334) (lf 100066832859176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1053955576194228418) (lf 128108608430249)) (node (node (lf 123708011454621) (lf 3178833) (lf 123708011454621) (lf 123708011454621)) (node (lf 104466222637226) (lf 136352864600136) (lf 104466222637226) (lf 104466222637226)) (lf 132506252353741) (lf 140203773485287))) (node (node (node (lf 368657) (lf 1153058409375531192) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 1187973) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260921) (lf 139103053766861)) (node (node (lf 3691192343) (lf 3326211) (lf 3691192343) (lf 3691192343)) (node (lf 62126769446959) (lf 17046757502) (lf 62126769446959) (lf 62126769446959)) (lf 127007486173379) (lf 15638241477)) (node (node (lf 10805813403) (lf 3309873) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023607) (lf 109963242962996) (lf 66524816023607) (lf 66524816023607)) (lf 14832771277) (lf 130307900137643)) (node (node (lf 93469629776035) (lf 3490139) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723839311917) (lf 138553498501216) (lf 68723839311917) (lf 68723839311917)) (lf 1540295950055702550) (lf 62129856946225))) (node (node (node (lf 647185) (lf 1153060608667254972) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 1867909) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744817) (lf 6376087631)) (node (node (lf 84628054252196339615170568) (lf 3326221) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7084346957107568115856) (lf 15033171985) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455614661) (lf 108203214782563847118798886)) (node (node (lf 2080595991) (lf 3277113) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719541) (lf 126456051843126) (lf 106115288719541) (lf 106115288719541)) (lf 100949364644900102929465414) (lf 130307900350669)) (node (node (lf 8412526040113757855876) (lf 3309923) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139101174472885) (lf 17047568510) (lf 139101174472885) (lf 139101174472885)) (lf 8120967257) (lf 141303419347153)))) (node (node (node (node (lf 873787397950718084) (lf 2039989) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 3424627) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705591) (lf 12765696388745191309338)) (node (node (lf 1319057) (lf 141304359002337) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 11275395112) (lf 12684992677) (lf 12684992677)) (lf 13624713411) (lf 1843297)) (node (node (lf 50031738740763) (lf 3195163) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608667668) (lf 105563317338136) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1486230763086635074) (lf 62129453998121)) (node (node (lf 35736342732825) (lf 3162439) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150449853405433594024) (lf 15302393920) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 62128917192777) (lf 69826438291535))) (node (node (node (lf 1237127) (lf 66528373178456) (lf 1237127) (lf 1237127)) (node (lf 128104447402149) (lf 3383707) (lf 128104447402149) (lf 128104447402149)) (lf 105015911309487) (lf 68725718605853)) (node (node (lf 3556974613) (lf 9482770506747171700928) (lf 3556974613) (lf 3556974613)) (node (lf 12819243183) (lf 1867911) (lf 12819243183) (lf 12819243183)) (lf 1026932878649892996) (lf 141302345441441)) (node (node (lf 981886983952629915) (lf 3227943) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465954168998) (lf 119858042454056) (lf 104465954168998) (lf 104465954168998)) (lf 7315497035) (lf 136904835899593)) (node (node (lf 8265006124671624773776) (lf 3391829) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 104466155389082) (lf 15302606938) (lf 104466155389082) (lf 104466155389082)) (lf 8855446076609906966672) (lf 140203773485231))) (node (node (node (lf 630829) (lf 8523833435) (lf 630829) (lf 630829)) (node (lf 32438747504683) (lf 11275378728) (lf 32438747504683) (lf 32438747504683)) (lf 35738222010401) (lf 1135028616763637916)) (node (node (lf 87421443301523) (lf 3482023) (lf 87421443301523) (lf 87421443301523)) (node (lf 91880723694654925561987088) (lf 11275477032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1035941177349128326) (lf 15906676901)) (node (node (lf 10805813397) (lf 3473717) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542185) (lf 126455917625396) (lf 35737953542185) (lf 35737953542185)) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 29140078370853) (lf 3277151) (lf 29140078370853) (lf 29140078370853)) (node (lf 95507501207548606221221916) (lf 16107995248) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1777753) (lf 13577312605488510992464))) (node (node (node (lf 9961593105864873607174) (lf 14093884496544902529086) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 1917061) (lf 3288703019) (lf 3288703019)) (lf 106115557105825) (lf 69825364451359)) (node (node (lf 119307280507029) (lf 3260687) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691421747) (lf 15435874321) (lf 3691421747) (lf 3691421747)) (lf 128107132035271) (lf 131407277777095)) (node (node (lf 6375596055) (lf 3440955) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719529) (lf 138550679928886) (lf 106115288719529) (lf 106115288719529)) (lf 16040730831) (lf 139104396091621)) (node (node (lf 30239724216359) (lf 3457383) (lf 30239724216359) (lf 30239724216359)) (node (lf 9298023808194401697948) (lf 138555109113976) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8120901657) (lf 141303419117745))))) (node (node (node (node (node (lf 548899) (lf 9445818464106941382832) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 3162479) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356244535) (lf 123709622395033)) (node (node (lf 1433735) (lf 141304358887615) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 16912449541) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545760) (lf 140202833862875)) (node (node (lf 119307817394325) (lf 3195157) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840803) (lf 16107315312) (lf 3959840803) (lf 3959840803)) (lf 128107668906181) (lf 127558852591782)) (node (node (lf 14966595743) (lf 3309887) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297241) (lf 123157785346106) (lf 136901614297241) (lf 136901614297241)) (lf 16040714439) (lf 9298240007368016167116))) (node (node (node (lf 565253) (lf 8523817079) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 3449251) (lf 26940786663461) (lf 26940786663461)) (lf 96111964126363120197550110) (lf 122060556427466)) (node (node (lf 1812111379) (lf 141304358904033) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 12482723847) (lf 3288719403) (lf 3288719403)) (lf 5167947843) (lf 12986944728738600517664)) (node (node (lf 102815008792731) (lf 3211553) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 126454038577176) (lf 1499191) (lf 1499191)) (lf 129206375243971) (lf 128108608659657)) (node (node (lf 87046201075363972919820304) (lf 3424585) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 94905178124558541550665754) (lf 138551351017536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123709085573325) (lf 132507192090831))) (node (node (node (lf 79790579942186610048679940) (lf 17249018089) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 3539327) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833775) (lf 68725987057693)) (node (node (lf 99516339658901) (lf 3162371) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 16107044871) (lf 12819226791) (lf 12819226791)) (lf 6912811079) (lf 9445746397715736690848)) (node (node (lf 6241361947) (lf 3195179) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 131952670539816) (lf 1515577) (lf 1515577)) (lf 7315497029) (lf 136904835670185)) (node (node (lf 3422871587) (lf 3424599) (lf 3422871587) (lf 3422871587)) (node (lf 33539064504349) (lf 138553095848026) (lf 33539064504349) (lf 33539064504349)) (lf 186923151458324) (lf 8855513644349823500462))) (node (node (node (lf 1417349) (lf 1711436586065690684) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 12483338298) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421873) (lf 69825498701915)) (node (node (lf 819742003801809030) (lf 3211529) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 106114751783081) (lf 12482723857) (lf 106114751783081) (lf 106114751783081)) (lf 40136939708425) (lf 61029942616163)) (node (node (lf 14832607389) (lf 3424567) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119897) (lf 139650057355316) (lf 66524279119897) (lf 66524279119897)) (lf 6376005711) (lf 68727060930605)) (node (node (lf 125905692565667) (lf 3440993) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399665325) (lf 131956831289446) (lf 103916399665325) (lf 103916399665325)) (lf 6510288969) (lf 141303419363565)))) (node (node (node (node (lf 1597573) (lf 974899) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 3375473) (lf 127004935774371) (lf 127004935774371)) (lf 35738356211759) (lf 123159866572952)) (node (node (lf 1695919) (lf 140754603065534) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 139271) (lf 11879686315) (lf 11879686315)) (lf 1597507) (lf 140202699612367)) (node (node (lf 7969714099905612644488) (lf 3277079) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638579221) (lf 16912621692) (lf 31339638579221) (lf 31339638579221)) (lf 8560226109437932765320) (lf 62129454243913)) (node (node (lf 12819095703) (lf 3440961) (lf 12819095703) (lf 12819095703)) (node (lf 101716973658265) (lf 131953878499386) (lf 101716973658265) (lf 101716973658265)) (lf 62127843434573) (lf 9298240007367613317292))) (node (node (node (lf 1613957) (lf 8523800679) (lf 1613957) (lf 1613957)) (node (lf 57728185999397) (lf 3391869) (lf 57728185999397) (lf 57728185999397)) (lf 106115691405471) (lf 122060489179290)) (node (node (lf 10403094675) (lf 141304224686273) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 13422362631) (lf 3154468903) (lf 3154468903)) (lf 125907571876035) (lf 123710025212121)) (node (node (lf 120409073885339) (lf 3326241) (lf 120409073885339) (lf 120409073885339)) (node (lf 93696104730989123407855654) (lf 138548666662936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 129207314800843) (lf 132506789404841)) (node (node (lf 123708011454623) (lf 3260747) (lf 123708011454623) (lf 123708011454623)) (node (lf 105016045559963) (lf 126457259802696) (lf 105016045559963) (lf 105016045559963)) (lf 132506252353743) (lf 132507192058031))) (node (node (node (lf 7379382255801213173892) (lf 16711884985) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 139269) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371810785588483047582) (lf 123709890977997)) (node (node (lf 1237015) (lf 3227907) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 16912449543) (lf 1450033) (lf 1450033)) (lf 113812943986883) (lf 1594330349826490402)) (node (node (lf 4093878293) (lf 3457325) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136309) (lf 100067638165556) (lf 66524279136309) (lf 66524279136309)) (lf 14832738507) (lf 9150666052579047833768)) (node (node (lf 11208532131) (lf 3359067) (lf 11208532131) (lf 11208532131)) (node (lf 35738221977645) (lf 15705309280) (lf 35738221977645) (lf 35738221977645)) (lf 6376071191) (lf 1974385))) (node (node (node (lf 918828892453732484) (lf 17249050861) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 14630821978) (lf 102816082649251) (lf 102816082649251)) (lf 106115691389089) (lf 6510338079)) (node (node (lf 31337759301653) (lf 3244301) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030833321) (lf 13422362641) (lf 132503030833321) (lf 132503030833321)) (lf 99135754491495030974873608) (lf 61029808365639)) (node (node (lf 2214846487) (lf 3178809) (lf 2214846487) (lf 2214846487)) (node (lf 66524279021593) (lf 119858981978166) (lf 66524279021593) (lf 66524279021593)) (lf 6375989319) (lf 132507057873101)) (node (node (lf 6641602578041397330052) (lf 3162467) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100906021021) (lf 16108044400) (lf 139100906021021) (lf 139100906021021)) (lf 5973286937) (lf 141303419363505)))) (node (node (node (node (lf 1335443) (lf 1666398940256026674) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 3482023) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956063) (lf 52233044189211)) (node (node (lf 401425) (lf 140203706269886) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 10200743943) (lf 11879686309) (lf 11879686309)) (lf 6644359235) (lf 1144037465621479582)) (node (node (lf 7969822190145161560200) (lf 3490073) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782356) (lf 98966247473176) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1663051) (lf 57731273269289)) (node (node (lf 1318945) (lf 3195205) (lf 1318945) (lf 1318945)) (node (lf 136902151184553) (lf 109964048269376) (lf 136902151184553) (lf 136902151184553)) (lf 53331750395977) (lf 62129856897071))) (node (node (node (lf 319495) (lf 7986798647) (lf 319495) (lf 319495)) (node (lf 89464347826477860678565896) (lf 3506557) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117047) (lf 53332555816989)) (node (node (lf 3556941843) (lf 141303956119745) (lf 3556941843) (lf 3556941843)) (node (lf 7449600047) (lf 15033171975) (lf 7449600047) (lf 7449600047)) (lf 8412634141899923931268) (lf 141302345474257)) (node (node (lf 120409073868947) (lf 3227941) (lf 120409073868947) (lf 120409073868947)) (node (lf 93696104730988573316399126) (lf 102265856147496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1679437) (lf 136905372803301)) (node (node (lf 123708011454617) (lf 3211601) (lf 123708011454617) (lf 123708011454617)) (node (lf 104466222637210) (lf 138551887888456) (lf 104466222637210) (lf 104466222637210)) (lf 132506252353737) (lf 131407411994831))) (node (node (node (lf 630801) (lf 8523849851) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 10200743941) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356260897) (lf 139103053766813)) (node (node (lf 3691175955) (lf 3350935) (lf 3691175955) (lf 3691175955)) (node (lf 62125695672361) (lf 10200743953) (lf 62125695672361) (lf 62125695672361)) (lf 927851487757353094) (lf 15638241445)) (node (node (lf 10537361557) (lf 3375413) (lf 10537361557) (lf 10537361557)) (node (lf 31339772715033) (lf 119858847760436) (lf 31339772715033) (lf 31339772715033)) (lf 15906513101) (lf 131407411765419)) (node (node (lf 1351717) (lf 3342685) (lf 1351717) (lf 1351717)) (node (lf 68723839311901) (lf 139653010145376) (lf 68723839311901) (lf 68723839311901)) (lf 1540295949652901910) (lf 62129856913489))) (node (node (node (lf 385055) (lf 2089087) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 15435874309) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744801) (lf 8523604059)) (node (node (lf 84628054252200188107210760) (lf 3162383) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855234388183685070992) (lf 15033573472) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119310502125765) (lf 108203214755541699262988326)) (node (node (lf 4228112411) (lf 3309881) (lf 4228112411) (lf 4228112411)) (node (lf 101717107974313) (lf 15704965174) (lf 101717107974313) (lf 101717107974313)) (lf 14027448523) (lf 130307900350637)) (node (node (lf 1368103) (lf 3342691) (lf 1368103) (lf 1368103)) (node (lf 139101174472877) (lf 136355548954736) (lf 139101174472877) (lf 139101174472877)) (lf 6510288921) (lf 141303419347121)))) (node (node (node (node (lf 1089541) (lf 2072805) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 3473779) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705583) (lf 122610379350219)) (node (node (lf 1450129) (lf 141304359002305) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 12080021511) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 53332690051161)) (node (node (lf 50031738707987) (lf 3244315) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685090997) (lf 109961363914776) (lf 12685090997) (lf 12685090997)) (lf 113813212455107) (lf 66527500509225)) (node (node (lf 53330676293661) (lf 3227975) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405433594008) (lf 126456722931776) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 101553310987325458780586000) (lf 69826438291503))) (node (node (node (lf 1368199) (lf 66528373178424) (lf 1368199) (lf 1368199)) (node (lf 97318121824393) (lf 3408255) (lf 97318121824393) (lf 97318121824393)) (lf 105015911309471) (lf 6510321741)) (node (node (lf 3557007381) (lf 9482770506747171569856) (lf 3557007381) (lf 3557007381)) (node (lf 16040468655) (lf 15435874311) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 9445746397716005191888)) (node (node (lf 1286173) (lf 3309863) (lf 1286173) (lf 1286173)) (node (lf 104465954168982) (lf 123156577386536) (lf 104465954168982) (lf 104465954168982)) (lf 5436448837) (lf 128108474212521)) (node (node (lf 2617548835) (lf 3424597) (lf 2617548835) (lf 2617548835)) (node (lf 1548349) (lf 126458467762266) (lf 1548349) (lf 1548349)) (lf 6241853509) (lf 140203773452495))) (node (node (node (lf 9887797121271134814212) (lf 8523833403) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438613270563) (lf 12080021509) (lf 32438613270563) (lf 32438613270563)) (lf 11806208975238779568176) (lf 1135030266232406172)) (node (node (lf 100615582834835) (lf 3514795) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494649641645491191824) (lf 12080021521) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1646665) (lf 130307497435301)) (node (node (lf 12684894365) (lf 3506485) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542169) (lf 15704948788) (lf 35737953542169) (lf 35737953542169)) (lf 8707854109071898132676) (lf 129758144315562)) (node (node (lf 10773096719422698307588) (lf 3318163) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 106115557187765) (lf 16644866168) (lf 106115557187765) (lf 106115557187765)) (lf 794713) (lf 13577312605488510992432))) (node (node (node (lf 1302673) (lf 14093884496544902398014) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 16107044869) (lf 3020251173) (lf 3020251173)) (lf 141300197728433) (lf 8523604047)) (node (node (lf 88520954929289) (lf 3293455) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959857203) (lf 15436226662) (lf 3959857203) (lf 3959857203)) (lf 114912455614601) (lf 131407143297191)) (node (node (lf 6375858207) (lf 3522875) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719513) (lf 139650191573046) (lf 106115288719513) (lf 106115288719513)) (lf 13893198023) (lf 132507057823949)) (node (node (lf 56628540153895) (lf 3506535) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298023808194401632412) (lf 139654620758136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526963769417) (lf 9445818464107210014928))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9445818463007429755056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811120685952352403462) (lf 3285391) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356244527) (lf 136904298930329)) (node (node (lf 1695879) (lf 141304358756543) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 16912523388) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595480224) (lf 123710025195679)) (node (node (lf 119307280490633) (lf 3162391) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959840787) (lf 16643981329) (lf 3959840787) (lf 3959840787)) (lf 128106595131529) (lf 130857387475110)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703145) (lf 15302344762) (lf 106115288703145) (lf 106115288703145)) (lf 16040845519) (lf 9298240007368016167084))) (node (node (node (lf 1122437) (lf 8121147495) (lf 1122437) (lf 1122437)) (node (lf 31338833174565) (lf 3187075) (lf 31338833174565) (lf 31338833174565)) (lf 96114251527134608588390430) (lf 999920078253801626)) (node (node (lf 1812127763) (lf 141304358904001) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 12483354682) (lf 3288719399) (lf 3288719399)) (lf 5167980613) (lf 12986944728738600452128)) (node (node (lf 120407194837147) (lf 3244321) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638441930791) (lf 15704719384) (lf 34638441930791) (lf 34638441930791)) (lf 129207314784459) (lf 128108608659625)) (node (node (lf 88521357631641) (lf 3457353) (lf 88521357631641) (lf 88521357631641)) (node (lf 94905178115550791936065562) (lf 139650862661696) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132505178595533) (lf 132507192090799))) (node (node (node (lf 79791760605864921497911300) (lf 17249018073) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 1105925) (lf 101716705222793) (lf 101716705222793)) (lf 140200551833759) (lf 8389369933)) (node (node (lf 702645114753925252) (lf 3187075) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040452263) (lf 16107233392) (lf 16040452263) (lf 16040452263)) (lf 6912794691) (lf 9445746396616225063072)) (node (node (lf 2214830101) (lf 3244331) (lf 2214830101) (lf 2214830101)) (node (lf 35737953558581) (lf 136350717116456) (lf 35737953558581) (lf 35737953558581)) (lf 7315628109) (lf 9150666052579048063144)) (node (node (lf 6644097059) (lf 3473751) (lf 6644097059) (lf 6644097059)) (node (lf 68723570860085) (lf 139652607492186) (lf 68723570860085) (lf 68723570860085)) (lf 186922882859028) (lf 9372026984762365821102))) (node (node (node (lf 1417373) (lf 1711436586065559612) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 12885426181) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421857) (lf 53332690034719)) (node (node (lf 819742003734659206) (lf 3326217) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132503030849705) (lf 12483436602) (lf 132503030849705) (lf 132503030849705)) (lf 48933703852103) (lf 57731273482311)) (node (node (lf 8117414157133615939732) (lf 3473719) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953443865) (lf 102266795671606) (lf 35737953443865) (lf 35737953443865)) (lf 7449747535) (lf 1639371844329504812)) (node (node (lf 99517413531813) (lf 3473761) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665309) (lf 136354877866086) (lf 103916399665309) (lf 103916399665309)) (lf 8120967257) (lf 132507192107217)))) (node (node (node (node (lf 1204359) (lf 1007715) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 3408241) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211743) (lf 136354476007576)) (node (node (lf 927837191354318982) (lf 140754602934462) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 1187847) (lf 11611234469) (lf 11611234469)) (lf 4765294659) (lf 140202699612319)) (node (node (lf 7969822190145161576596) (lf 3375385) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286613) (lf 17046683665) (lf 33538930286613) (lf 33538930286613)) (lf 8560262138234951729288) (lf 62129454243881)) (node (node (lf 14966579351) (lf 3522881) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280873) (lf 136351925076026) (lf 136901614280873) (lf 136901614280873)) (lf 53331750412361) (lf 1957999))) (node (node (node (lf 1105927) (lf 1040503) (lf 1105927) (lf 1105927)) (node (lf 57728186064937) (lf 3416479) (lf 57728186064937) (lf 57728186064937)) (lf 140200686117051) (lf 1810525)) (node (node (lf 10403111059) (lf 141304224555201) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 13422878792) (lf 4228243499) (lf 4228243499)) (lf 125907840311491) (lf 141302345490653)) (node (node (lf 102815008776339) (lf 3457315) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123407855638) (lf 139648178307096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 129207314768067) (lf 136904835915977)) (node (node (lf 106113677893785) (lf 3342667) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399583387) (lf 15705112648) (lf 103916399583387) (lf 103916399583387)) (lf 123709085556937) (lf 140203907735759))) (node (node (node (lf 7379454313395251101828) (lf 141303956185305) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 1187845) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371806279240076607646) (lf 139103322218715)) (node (node (lf 1677910035) (lf 3260675) (lf 1677910035) (lf 1677910035)) (node (lf 62125695688749) (lf 16912539772) (lf 62125695688749) (lf 62125695688749)) (lf 127007083520195) (lf 15906709733)) (node (node (lf 6241361941) (lf 3178801) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558569) (lf 102266661453876) (lf 35737953558569) (lf 35737953558569)) (lf 15906480331) (lf 131407546245323)) (node (node (lf 11476967587) (lf 3391835) (lf 11476967587) (lf 11476967587)) (node (lf 35738221977629) (lf 131956428636256) (lf 35738221977629) (lf 35738221977629)) (lf 1540295950055702598) (lf 62129856946281))) (node (node (node (lf 253969) (lf 17249050845) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 15033475168) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744825) (lf 69825498701903)) (node (node (lf 31338296188951) (lf 3260685) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607917) (lf 13422960712) (lf 132504104607917) (lf 132504104607917)) (lf 99135754527523827993837576) (lf 61029808365607)) (node (node (lf 4228128799) (lf 3211577) (lf 4228128799) (lf 4228128799)) (node (lf 94298575369917379513745432) (lf 123157516910646) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 7449731143) (lf 132507057873069)) (node (node (lf 8412490009117514285188) (lf 3195235) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557138605) (lf 16644915320) (lf 106115557138605) (lf 106115557138605)) (lf 8120901657) (lf 132507191877809)))) (node (node (node (node (lf 1597587) (lf 2072825) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 3359091) (lf 127005338427555) (lf 127005338427555)) (lf 34638576148527) (lf 12765696389844770185290)) (node (node (lf 663569) (lf 141304359002361) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 10201653272) (lf 12685025453) (lf 12685025453)) (lf 6644392003) (lf 1144037465621381278)) (node (node (lf 1269787) (lf 3522841) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 100065759117336) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 50032947060803) (lf 66528037642313)) (node (node (lf 53328528793625) (lf 3227973) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184537) (lf 119859653066816) (lf 136902151184537) (lf 136902151184537)) (lf 62127843418185) (lf 69826572574799))) (node (node (node (lf 581639) (lf 974903) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 3539325) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117039) (lf 8389369947)) (node (node (lf 29139004497941) (lf 141303419248833) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 15033491552) (lf 11879702699) (lf 11879702699)) (lf 1026930679425286276) (lf 141302345474209)) (node (node (lf 837756402579759250) (lf 3309861) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091751) (lf 105564391079976) (lf 105015777091751) (lf 105015777091751)) (lf 5436448843) (lf 132506789388489)) (node (node (lf 7084274890716363292816) (lf 3342673) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 855787295844155546) (lf 139651399532616) (lf 855787295844155546) (lf 855787295844155546)) (lf 8265082710607389065360) (lf 131407411994799))) (node (node (node (lf 368669) (lf 8389615707) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 10201636888) (lf 1400875) (lf 1400875)) (lf 35738356228145) (lf 139103322218701)) (node (node (lf 3691241495) (lf 3416479) (lf 3691241495) (lf 3691241495)) (node (lf 62126769446957) (lf 10201735192) (lf 62126769446957) (lf 62126769446957)) (lf 1035937878814244998) (lf 128108474179749)) (node (node (lf 12684861595) (lf 3391797) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136297) (lf 123157382692916) (lf 66524279136297) (lf 66524279136297)) (lf 14832738501) (lf 130857723322570)) (node (node (lf 29139809902627) (lf 3211615) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570810925) (lf 15436906598) (lf 68723570810925) (lf 68723570810925)) (lf 12618104422856315682838) (lf 62129722695761))) (node (node (node (lf 647199) (lf 69826438225983) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 15436128358) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557171377) (lf 6376087583)) (node (node (lf 84628054252200188107194376) (lf 3211535) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855301943827497320592) (lf 1867793) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595147973) (lf 108203214782563847118569510)) (node (node (lf 6375596059) (lf 3359035) (lf 6375596059) (lf 6375596059)) (node (lf 101717107974297) (lf 131953610063926) (lf 101717107974297) (lf 101717107974297)) (lf 14027448519) (lf 139104127639757)) (node (node (lf 25841275035683) (lf 3408231) (lf 25841275035683) (lf 25841275035683)) (node (lf 139101174472861) (lf 138554572243056) (lf 139101174472861) (lf 139101174472861)) (lf 8120901705) (lf 141303419314385)))) (node (node (node (node (lf 73733) (lf 2072757) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 3506547) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705567) (lf 122610379350171)) (node (node (lf 1712273) (lf 141304358969585) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 12080701492) (lf 15906349229) (lf 15906349229)) (lf 111063963566275) (lf 53332690018385)) (node (node (lf 10404224882845128286226) (lf 3277083) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996881045) (lf 119856968712216) (lf 103915996881045) (lf 103915996881045)) (lf 120410416455883) (lf 13282160193960348811304)) (node (node (lf 53330676293657) (lf 3342663) (lf 53330676293657) (lf 53330676293657)) (node (lf 9150449853405299277976) (lf 15705047104) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 101553901283135817486237712) (lf 13503521126143398363182))) (node (node (node (lf 1630343) (lf 66528373047352) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 3441023) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866551) (lf 8389402717)) (node (node (lf 83417800140907063963435012) (lf 9482770506746634698944) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 15436144742) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 8302034753247350751392)) (node (node (lf 2214830107) (lf 3408169) (lf 2214830107) (lf 2214830107)) (node (lf 101167352037526) (lf 15302197288) (lf 101167352037526) (lf 101167352037526)) (lf 6241787981) (lf 136905372803273)) (node (node (lf 2885984291) (lf 3490133) (lf 2885984291) (lf 2885984291)) (node (lf 35738222026805) (lf 15705260122) (lf 35738222026805) (lf 35738222026805)) (lf 6241853461) (lf 140203773452463))) (node (node (node (lf 1286289) (lf 8255135803) (lf 1286289) (lf 1286289)) (node (lf 32438747488291) (lf 12080685108) (lf 32438747488291) (lf 32438747488291)) (lf 11806208975238779568160) (lf 1826911)) (node (node (lf 100615985504407) (lf 3547567) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494649641645356941328) (lf 12080783412) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 44535120453701) (lf 15369543845)) (node (node (lf 14832378013) (lf 3522869) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023605) (lf 131953475846196) (lf 66524816023605) (lf 66524816023605)) (lf 1695823) (lf 130857655943338)) (node (node (lf 95119098552483) (lf 3342687) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557187757) (lf 16913301628) (lf 106115557187757) (lf 106115557187757)) (lf 729161) (lf 13577312605488510795824))) (node (node (node (lf 1433745) (lf 14093884496544365527102) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 16107217008) (lf 7315234859) (lf 7315234859)) (lf 141300197728417) (lf 8523603999)) (node (node (lf 101715631349911) (lf 3326223) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187619) (lf 1916945) (lf 3557187619) (lf 3557187619)) (lf 128107668906183) (lf 130857454854342)) (node (node (lf 10805829787) (lf 3277117) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184567) (lf 105565599039546) (lf 136902151184567) (lf 136902151184567)) (lf 14966972619) (lf 132507057823917)) (node (node (lf 56628003266595) (lf 3178857) (lf 56628003266595) (lf 56628003266595)) (node (lf 9298010295745849426076) (lf 139654889193596) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526963769369) (lf 9445818464107210014896))))))
set_option maxRecDepth 524288 in
private def p2444370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x342e1e383a49a13198430c4d07937628bc4f14d05826a0eea681c77d00d93406389883c99ff209441e4cfd8ed220023cdc82d0f3621e267dc8d910cd32362f1899d150232346534cf9905220ea67bc77d100d1e0e3c0878299eb10d465848d991b22562679c8d9137933c6214833c99df084c3804ced887e0ed2675c66b105e21f2674c7bd111532361b28c8d14b9339e43c8ce5991e2782671ccd7122133862b0851a99bf0b140474cdd937e219c46e8a3498bf317c51c4cdb99ae262a66cc56710f1335e517895699ab1c4442047838f0601b248ac9eb1229334e1de83b499a32584667ca3b131124665138918999b21f42b8887a923728a448d4ccb867a11e41da4cc9905e20fa663c5cf0ade21e2662c79710f1330e178848892830f0443348db91b62502660c81512aa28ec50b4cbf87c60ed22e5c63f0b9532f61bd834099771ea44464a2d945e28b2657c37f195d32e6109833e996f009401085c6996b10bc61b4cb391ae27da658c373067932be21a833c995b20ac41f4cab85e2122a654c809107d329e414883e994b14bc316495f91be257a651c2f104a532864aa8c9f91c228e443d4c9d87ea01b264dc375067d326646e89be992f0c5c4df8c9593d62572649ca2f137532461c381eb0499323e51d8a38991b20845384c8b8c66219a49dca23127532261d1897791c225da643c435068532160118021062d320e46b89bb0b8d32064e28a25147d267640c8a7091ef23e4511899c919701ec47b88cb128a09824a4ca07129131fe17e83c7062531d62c28c7498fb1efc2c2808e98f709cc3af4c798f421d7a63bc82510f531d6164808e98d7227c44543e987d22f3262dc54f0c55313e3d78c2b9132222a610c0d701aa30aa60dcb2101762d5a329ca1513f50fb609283b487d30fa41f68bd487d331ac5e9865307d209c4139826b15ea2adc537885b189e2ee4297852d0a4e006c047806d026a195463843ed95ea0fa4329826b14de31ac5e98c2107da01b42a683e31732306c62d4c2198d62f4c1f486530ea630846358bd307d2194c3aa827115ea2adc63a842f08862e64047857f1116306e44b8c1b17a131d61f4865304d62bd4537854d00da31ce0ac83b498d7194c1f4827104e609ac57a8ab714de215442b8bd5177214bc29685270036023c0368c6b026a110c0b283b498e30ed40c8862898d7194c1f4827104e62bd455b8a6f10aa215c5ea8bb90a5e31ac00d8c6f826a18a2636c42d0769316e1f486530eaa1d4c1388c5b17a621cc1d58c4f111a2f5262dcaf5156e215442b8bd5177231ac4454c5981a60cba62ac1fd065931362e985c50ea3317c4e0465387d209c41358af5156e29bc62a875117aa215442d8bd3177204cc096808f0eee01b43ab86530b0e18923a8cc5507d209c41358af5156e29bc3a88bd310ae2ee4099812d18d63134036862510db156c3ab475187d231541d8875110da22323a8cc5907d2316c3a88c21984221ca62cc3e918aa0ec457a8ab718b231340c58c2c98b32bd453781590eee1d5a62acab715ea316c62a862d1772216c5ea885717a60ed42218c4d111621b6436875698ab316c1f4827104d631545dc885b10ae2f545e98c6d18b21d5a636c8890769315657a8ab714de18ac6358bd510aa2f4c62a865500d9316e1f4827115ea2adc1d78c5b17aa31a45e98857177218b4635c68f0d1a023a634c81d1791319e1af883c98cb235c4ab831498c72264630c7a31119317e47089b898b70fa41d7826b15ea29bc42a885b17a62ee41f6806d18ab194c3154c538ca601b21f4c3e907722adc57a8c5317aa316c626875f0eb20fa45378c5517a6215c5dc852d011e317622083ba98b7314c5ea83e908860eea62ac3ed0eed314e1f48af514de21545e98c530772313e42a8bd307da313a629c75d0eee0fb41dc43e995ea2adc5378c5302ae0fa40998c47189a2f5442a8c4f17a61ddc3ae4c478eb21d7c14f854f00d90fa6629815715ea29bc5dc83e910ae311a629caf5156e29bc62d8133025a0ecc62987590ebe1ddc2968bd3011e215462a4c5b9772215c5e983b318a61d6462cc7711791315e16281d298ab11045ea4c5383122bd455b8a6f0592023c3dc858117aa1d7442a885b17a62ee4096877687d32ee442b8bd310b62f543ae8af514de0eb40ab83e307d60fa45cc806d16ae1484629818b0eb21e8c3d98bcf179631545e88897111d3156404835f0e1620f2629cbb910b62f5457a8ab7011e31463dd8758989f2bd4537885510b62f4c5dc83eb0a4e01b2626c7bb0f72023a625c8f718930174475c8cb11d5311e3bb8bd2988b23140034c438a5e1d72620c0bd187f001c02e88c5144e23a261ec0071366289c4624779947625823bbc7790eee01b261dc52d18731a343124c3787ba0ed261ac831083621ea619c3d110c9308640b8c2117a130c62668c2f8a52127a616c86f111d30ae10082031853001c03d88c9145223da613c8f700f5236646c8a30984b126c3ab4c23905620ec41f870b06a62e82610c89b112e227460d8b98983f1c2c413883c983b084c3824c1b98320d7c40f8b56983320a460bcc01107d3056385883a98272d6c3858b5e98230d7c5b44c0f96d230361b48b329817179c2f58ba89813301c5b4835f1699301e1a6835316a130165ee8bd70e162f6a601c5e7179130062f085dd17a1) (q (ReplayFast.packedGroup 6 0x23d271fc49b0a6538f601481610f05238640a88e10b9d38ee4148e398bc220ea71bc895111610bc4614a05944e281271ac8291b8d38be25e8e2e9c6701ec06c88fb140e2432718c2fd062538be06685d49c5b10fc1a14e1590663852715c897111538a617d8c589c4f21546cf4e2590aa218a67ec09f013a1e8467e4e2399e6170a4deca251379244e51289129c3f387c52049a5944a26924b5c99112d538863848dc69c3f194c378498f802e02bc4c74dc5904e371270ec7b31115386e3c787589c330e4c2404e17815e0ed270ac5cf0de2194c4e34e13903a196a708c829105e2c244508b109c1f29043f08e0d942a284a705c11515ad382638b8e078bee20ea64acddf0b9d26fe4df8c9506293816205887a9c071e442628e019a4621e26ffc0d306a22a4c2088dfd93760cba6fdc737100d30861978c21065923e647c807a9bf314e428d4d7f9afe2baa6fbc5db194d26a651389a90a3537d627486a29be71e3c4014df199ca1a926c5c36d1b162b6a6f7c71115f937b644e8d5493d327ac4f44deb802e04d44c748dd833e23745494de99146027404d843506fe12226f1cde315b5379e42c83c710cd379606685d29bc735c457e494190b225026ecc09f013a37626f0c43f1119377e68d89e09bbb20441964ddb83a209da6ecc8050f462c026ebc7c90ead375669788669ba734bc43c4dd18d4a219c6e7ca2d13c537362fe8dcb8e2e20ea6e4c2fb0625115622a86a49b6f17fc6db4dc78be620ea47bc8f700f537162f98c148d5f17d43574dc381760c5a6e0c5f10b361a8a659c1fd102a1bcc6598a189b7f10446938dbd865a36ee51f8965944a25926dcca2513f101862fd8db680bf020403e805f00c21a5a02fc06300be36bc32e86850cb536be40e8af8937727244f5896891c3270c5178a1891af235c4dd46ad8b9e1d442e140618d5a018462688e1161236e457548e1989a2c24030865f0c5e238456b85e11052027404c883b107e1c241a2836506da2b7c56d825503d62be26bfc09d01360d141ac8d7e91c31784414809f01360264089810d07260d140598adb0b8a26e447089c10b9e210425e87090e3a36ba6dcc5e11052026c04c8db715ae36640894db786d620fa6d9c5df0b8936c62ef84c51a3b34742e24c4d90322be2549c8371b6123764e088e113c21a92357c19f0d49018632f862f00c6017c0308af50cba1abc40b8b088d5f1774066809f013602644148c4d0ba602cc4e08db511c22b7c4dc80bb0b86352456b84a115d604541c983451b650186066865f0c5e026c04c8db515be018458488290bc2313405980bb15ae366408a40618c5e197c3578db515be0334031805f00c22b5c2f180bb0b8a26e447089c10ba620bc5888685102e196a030cadf0136026402f8a5300c203741c280c902290186066809f0136026403e8a9300c6294c57180e7106e0bec00a8017015602bc08a834507320e5c56d8aeb00c225a446e89c90ba617642ef84bd15de144439d84b90a15018603f806106620cbc0fe84030822101457e8b1115ce22341dd87b304ed36d64108af89b67210456d87090e3a144c5774c4d905231326d8c0d30ba536be2888aee9b5b26e441b80d311c227042e94da79b4e0c526d5c78f100136a604e8099070635ba6d3cd1b12a9362e04e8099068a0d646c54da584321c1a6d1c5330c49263e299862c91bf237c4c74da18a6618aa6cfc66b10f1367604e809b106e20bc5718b11086a228c2444d9b86e6122a6ccc345107d2586202832e921f258451d890e89cb175427280f2919328a44644c4b989601ea142c2850502118a05bc0b70629365e05d85c69b2b0efc22f4d9386be0bf41df83129b231ccc37f48e991d201726c7c65f0d85363604e809b068a0d34240842915c5362e129821315c53626421883b06be0d341b18825104e2bac5718adb16222bf46c3c4351b0b084c6b44d8381761712622c4a10a19231e4638c449b0313142e74d7f9af22b8a6bec345077a122c5754d7b946a32642e24d79886a12226bbc3d110cd35d605d8314941301ec3cf88fd13ba28226b9ca2713510fee24d854b09710fe61fd806707f128e642a88671456238451c8c3499ef16cc67b4d7186f635be1098252993b0fdc64e4d6d8f5a35ae10b87009ad30dec19d4d679116223c21c8c749acb156c03686590f15358e2ab84b29ac3155c25c4d5f8f5a20126aec361008603da6adc181031a121a629c65518a535662c085751009224e21b87b11125355e3d785ab1009355621a888e9aa70e4c0da81129aa31814362495789a21bfa49fc93f12ad353e39587009a9b17ac67c4d39904e34e26a5c2f1090535261af8ca69a8f179c6534d458bc232da6a1c85b1a4d350640382bd0ff934fe2f08d3d86a6329a46bc8d713c61a924d3ca15134d34ee388883a9a731c4441e4d37905620f269ac4bd0e0d34ce38c883c9a63218c697cc8f1455327e3c88c9e9a5b1e8c6354d2b933a2a0249fca2f127d34a63358d279062104443e4d258cd633ac691cc810b9d348651289c49a3f07ac1284d1d8ea2173a68dca3b1381260e03d842511f6281c4c14d198b161b0a68bc4c50de134564148d0e9a270d9441f4d11904a20ea687c5e3107d241e4838a27124533662b28cd89a1b0e1c6614cab870e32aa2e5c0250042172a47fc3591959235603d88d511fd) (ReplayFast.packedGroup 6 0x28565358a14940f297c5034a0194ae28024faca7713e927ce53989f293e3296c4f849ef94ca27ba4f6ca6d13d927762148cbe811f294c047498794a2277201cc027007100be524802e803b00744c34a2580563a5a048c2b71db5013e013804e8097009c025404d804e013200fc091003d011e0488046803f00c400f40478062011a047ca4b011d004e009808e80230044047400f801e023a00dcac70035288e555801a94432a8c00d4a1f959e006a50ecab70035286e565801a94332b4c00d4a179586006a50acaaf0035281e54f801a94032a5c00d49f5957e006a4f9cabb003527c654d801a93df2a9c00d49ed9566006a4eeca9100350216042801a8107020c00d403f807e006a01ec03d003500e601c801a805f00bc00d4987948e006a043c087003500ee01d801a80bb261c02e4007930e001a496c9871259239e4c388e680f7277403d48d193ba2342495c9dd125523be50388ee91a7281c46948cf940e233a4d6ca07135923ee51188fa919b288c4664971944625c249aca231269242e511890a8d9b28a436649eb945228024d5ca29135525165148944926728a4499490594522412480ca271201260651389809287289c4a14939944e24e24a6ca251299273e5178a18939b28bc4e74979945e25e2497ca3b125d264651d89cc81532644054497d932225f248bc991122d15ce4f5857282a327ac0a849d393d6274a4e4c9eb13910a2e50a828a839728540e54815944220524d8ca1f1029253650d8814925f285c40a4921943a2052366c9ef0d9924064f686cc91fb27d436648fb93e21b32479c9f30d9915ce4d885728517253414541cb925e072a0a8c92102a102a648080a880f723f403d48ef91f601ea02ec8f300b923b6476805c91a723bc02e400791a6001a468c8d1000d233e4678006919b23340034c21906a3082687c3591a1d259e41a89669a7717ac69d4ee5906617526ffc8371bfd36fe4188dbe982f305c5e84e61807e39824fcc80d13f1359e01f8d66918b008c4624eaf90623aba70fc8311c3d27ee41b89fa9c4f20bc7134ccb887e332a74dc3991d35397601f8e5c9d1f0e647474ee386fa395a770c8a7112531f61a68cac986b179c6a442dd807e31f204ac09505b90b7e04a82de8343024c0d041a5812606920d1c0930345167642e8c3485b7025416d41dd8046077206cc03301b1081601a8204840f00d410344cb806e132a254c0250951011604b859c803f007c02245a1812e16822cfc0970b3d011e00f8046817f008405f4edf90aa30ca76ec85518ed3a5e1478e969db7027476d4e51813e394267ec72119f9358e0168d629b531cc46d44d61805a358226dc03f09b5135601f84d489af00fc26b44d9807e136225bc02d096d013e01c804e8b6f027c2db45bb813e16ea2dcc09f0b71031e01480c6819300a406442f5813a0bd2179c09d05e50be604e82f8836f026c0db404b8072012a026c039009906e604d81b898eb00fc63a40e38076038a072c03b01c9087601e821c81cf00ec07344b3805a12ca065c02901950bde04e82f683e700ac0f941bb813606ea110c03d0441087e01e821e897300b425c44b5805a12d225dc02d097507c601581f083df00ac0f741ed805607b273fc09b1cfd3a660148e989c7f152c71f43fb805a0fea687c82b1a1d231636486cb000e07744628a2712613b6e14682f69db3067c1ae845e9daf059432e8ed580d61002769c04902253b462bb86fe9d9f1b0c35e81b50c213b3629687569d9706bc2454ec98b0e15e44024ec78ffe15ec4034ec58a5a1ed43ab4ec380921442760cce50d513afe024811492b328944ac4ebd82a6121275dc18b07693ae62d986c29d6f1db43b7806c9d6b09ac1d948f591ea01ea759c685111d3ac632283d910cd3abe2118ead8ce221f2755c14f062923c602e89dd11e13aa633a85ce9d4f058c35f46b98d72201a509c7ff0aaa20124f3ca13142a279a752c18509113a8e17d883701a60d2c19889bb0bad3a8651689c29ce339c43ed4e9f8c86218a4a8c85510c92326464800691d70b6c02e88eb12a1265e51189969d3b26d44caca291329271651289c50ba53a6e3a2860910a53a66056815501913a5e0e781f09d2b01240854e93832a1202748c1d107653a3e024860902253a3642b863310c53a2e02485129d131ecc44a4e87980220ea742c34d1a6d3a0e41a82010d961bca740c273076539fe0bf8153037139f60d68133032539ee3a288529cf322dc2da88049cef133473ac4ad0a1d39ce3ee8e7190ca39be5168a0e9a070eec1d98157188d1e1e3bf8d028f0b1e1403587869337289c4cd4e6d84260cea735c30308360e92734cc3510f6102c5b44e67906e20bc5be4e65906e2d9a731c82f17d537f610c8342999f37f44fd49c186a2067c549845f199e27020a4ca3113ca191443381490d49387e2118ddd8cfe21f24fdc0d30bda17524fcc8111026387c43d49678dee27e44fd8a25142a28fc4b38ddd10f5398626a85771cbf16144004e5d887a31d232cc6570cb201b272dc6690d52158c2e74e598bba170a72bc4331cab037c19e4e5397160f045cf4e518aaa16da727c34f06063936202832c9433286440a4e4b8ed62d0a270c4e109be1a8a66fc03d19bd39263d884411119391e17387b110093916223888e9c870bf417d8b669c832b2c04748f5944e))) (q (ReplayFast.packedGroup 6 0x2d2c31f8de7146228ac51a89bd1a4225dc4f48fdd06920d6c1b085dd1cb217147df894d092602f421383a507460724466891d024219b40b586a4884f1774213817d02de1a92213c5dd0b8a02f47df82fd084e0abc1d38121123a2464485892301b206842ea899b0d55109e2138985125601ec0d08e5a9fbb3da47dccbfd1f6b20645f04fa79f220e845618fb51f4e3f1c7dc4fdb85fa28c45158959129a25dc1d283a30392098402b81db1fb304847ebc0b506313f4617e83c71912333451f8a3d12b228b44bc8f891e9e379c1d286471fa224644744c8985fa0f1c47788f5123e3f5c6f388650c8e19244748f4f04fe32244aa4fd785fa28c4515895912ee3f441d24fb99f722cf27d3c63f1bce3e9c5154fd5817a0c627e9c1bf03b93ec63098c011f613f4617e8f89062a3f3e05a81209f6318fc6f38a31137a3ec41b18ac9160e309c48d8fbf02423f3605e85c49f7f02d42e24fb18c7e379c51889bd0b9628d44f48a2b191e256417e83c71ed238c47c48f4f062a2b2458381d7016a3ec27dac3a11f222b0c7da8fbf1f8d3f2e32989209f931cfc4294fc790322f22663c67d198d3f162b785ce9f8719f4691879a9f83206459f4fbf8bba18fc6f38a31137a172c5158a3513d228c469089bd05fa19ac2e986a30b9e24bc019899a9f7b20645cd4fbb90322c8a7dac40b083a107c201886107423ed459e8ad915322d1c59b863f0be6379c5158a35191e27a441f8d13068a159a7dacfb51f732f447dbc363182d3ed6205841d083e100c43083a10c7e379c5158a35191e27a47d9834506c60d845648b07174630042b3c66b0d4a21e435181950ace121424488f5052e248c1ff813d03413ece31f8de7146a27a45158c8f146225644de841d083e0bf41e38e311f123d3c642831503ae02d47b48ac9160e30047d8c4a51f1f19bc7c744a591ea12946134f919f223dea07bcb5f0f222d6a05cc0b901ed129647484a511913ebe13f83a69f3b0df47ce4fad8cd6174a7c8cf9118d331a45e94fa58e6e1ffa7c8cf911f493eae2fa8d129f53074413a4f1b883e3c6a7d2cb491f4a0d8c7d14fa7991e33aa7d2cf691f473d9c5fd4cdb877e336a7d0cba7080a2df27cfc9bf0b893e467b08f91102e0d8c7c94f9d8cd63ccc2e94f91902e3e427cdc3a51f33045c3144f97903a2ae27cac81d15ed3e4e40e8bdc894b12942e14f91903a3da45ee4f8f99b21a8a76cc791173908ae3ed822b0fbd336e05d8ed919b60c527c6c2690eb13e2e1df819908bd3e2617e83c51f0f02f418a4f858026003c01e4f839236251413083a71f0302940904f7f83421a9a7becf7507493dee5b18f79903a2d627bbc7a10dfd3dd64be8a449ee712842e34f71903a2eea7b7c6410c7a31227b6c3631e9f0bf47a74f6b86c63da62f9883e9ecf20645ef4f658f2216727b1c4930951325e05d8c971ebd3d8640e8b3e9ebf17d46c14f5d86d220f27adcafb157a312a7acc71d17553d5e0d086aa8b2b16543514f559b2608ac22e4f538ef61ff27a8c2d908b93d3e1e1823383b60c4a103c235046606f41034f4d97da166c5d74f4b9e122fea793c5dd147e290c4de8d211e4e25327a4c5dd0bbe2ea27a3cc8110f13d1631885c49e87237c5224f4186060d3c1964f3f85b20d6c22e4f3d88360cba79dca3d10f13ce62c284d49e6f1c8c37f4f35883e10746254f33819a0cf2798c11d187d3cbe464890901b13cb62cd84f091ef00dc20e88790ade23dc2654f2b812e024c3544f29979219845dd4f2793d2173c4cd86a294530b645144f258952001c4cc49a9895226a44c94f238f662f624cdc4950ac617142e180b509be14f44cd4f2185fa273a78fc8cd12393c764178be0933712a44c9899b118e1b2c2654f1b883a38ca78cc9cf1479241e0b68119023a068448380d89e2f068478ac8d3125126b60d0851b135a24a2789c66116a93c4649181a09e1f26ac28d4f0d9e1a0da41af8b309e1b2cdc1b18b509e173c2c1ab836316993c2e598834d16653c261b1883e9e0f217442d8b829e0b3c14335867517713c165ea8661178d3c0e181832c9e0309943ad4eff97a218cc5e14efd8af2160c2884efb880a0f0422e4ef984e6340a77bc5990b26312a77acef516660db458b4ef586b20d5c5894ef397aa18cc5e34ef185860b1c0e94eef842e1c1a776ceb70ead3bae046857f0ebe28ec13a4ee98e561bfa773c85917153b6e2c1857f093d3a5e0c780e49a77160c26d4cbf90ae2efa569c40b08362da2567c18b026d1a56418841b10f91a4634a808b0d212b2e04380830d2d2b1e3f487f10ead2b0e42c885517252afe0c780e2957720442e98aa393760cc253fcaa314fd2ade38c8bdc956702640274aaf95062c240364aab979217fc5914aa7963e034c5b64aa38bce17bc5904a9f90ae21645c14a9b85ea0a6454bc28d0eb12a462f38a1c93db27b43198a1c950f379c5ac4a7f97a217a45954a7796ae179c5b04a6d80d204da529c03f007a1c1a528c75714761e32517c1cf145d292e5b8838516452926202834f08b9291e297849e94771d5c149875e945320d45144367833e0d9c2314a2f851e07b2514c303080a0d3c0fe832d19a211724f3c6a713ce1f8a513c8271a75006e53f801a944729a45114a2194c6288250fca87143d28765378a1c94372a0c50d4a199516286250bca7b142d) (q (ReplayFast.packedGroup 6 0x1fb443c8a3d148628b44f4863f0be63da443386a5068a0ef47494d9988362d345988b610e262d6c384840314be1c047748a770432086c26784d114a640240708d990679415629b8b63102e4152707ce0f10f5415e06c85d2a0ab14dc5b08b5716c62cc421390551e1a22b45af87191b8d415629b8f5716c13dae0fe8f0283f31b2c0fc86f2896b126c2a584b48a6f14dc7b550539b9e1a9a7b5cbe116963dac828c81917f93fb67f68de6a09f27a43534f6b9ed62f52826c5990a8a1f6a80ed01d0345412e0e48260a08f256418a502d817a129c79a5021883e107447a89b30c8e192479a903b0eca0b5438d80450fbd3c4633e8f348a6f3c447e38536a02f0bf41e390430836191c3248f35078616fc05a90169fc723c44a583c705fa3f8a800c3c710ba25544af8c8f146e21e46f388650f2e191c32487651e693d8e20e841f10ba4122788c53710ba109c8168f110c7e379c5188a2b146a348464789e919d621742058b3711662d1433588791b821e3c3c88b3920422d02788d02d0a6e109c788866b1ec53f6e17e8a2b12ee0e8c158807b11de252c48f8fda9ec7217480048d991b2379a788c3c710ba0bf420f841d08163d8c554863f1bce28c45158a35137a256464789e9208617742e2866b1e21410e1b08d749ec722cc3358f62a06b236418a4f63a0863fd45188d211ec63dbe01b80330bb13d8e7fa8a3513d221745158c8f14622564205841d083e3d8c1e1863f0bba3c427b1cff5146a27a481a885d1456323c43c82fd146226f431f8f6f00b202f48258f63208e404a7b1c9bd132a25347b185c8a09717c42e24f6f90ba21e417e83c712b240e4205841d083e411c7b79044a06b18fc81a50499f06404a823c797208b20645ed44c389861bda821c3c705fa0d847fa8a31208325646ba4ff58c7e379a7f1cc7f1fea3f8a81fc001014a0f0c130503d84521f8281dc2d50eca1f7281cc02100460c6281bcd210bb140d604b80930d4d23de42e887d083e1a5447b8f1b0bb140ce6f38dcf0d453bde04b8ef6a06323c4501876680af015c17e8147027e3f8c18c4cdb86ba336a817c1110226056c0dd502d8a6e409640b8f66a0431cbc37f84bd0bba173a801cf851eff038419e4f6f984e23bc7b789291efd3f9e3ab88710c493f4e4c889e09f6f102c79fc3bf1e7d3ece205887c87870bf41e18fe69f634084312453790ba109c8128861117a11447db8b4717a23ecc1b08fb1178614dc8014fb197a218fc6f38a3513d228ac6478977146226f41e3885d05fa3f4c43e887b074a0e8c666867105623ec27e9cac917a2217420f841d0cd6300478885c49f672f445a3885d1f6618fc6f38a2b191e19ac43e4fb79fa63edc59e4fd3884e409443088bd08a20f1c7b4836306ca2b6454c863f0be6379c5188a2b146a25644bb8c8f13d219ac42e887d083a107c17e8f8f0d4a3c4480988f5063224cc49181a100ae04fc7e983a69f6721747d95025a04a31a27e6c6411f994096812902b9f262fea812d0251ed62d22812cf6b1ec118d631a90249e2b1a94351816d0342166478a4f55877e3d52814c5e5204f166c6e0814b0d51409608c8618a04703642ec4d3583ea34d2810c18b0c553dfe77b8f7ea03f068480ec8ef1251406e10d87069e5b00dc0188f2d15593aae17e8eaa9fc73f8c1d34eab878a3aaa80cc547189102de17e83c5016d336e17e8cdaa02f3c6c2e94f91874e158612b8758884f0e847c88ac3084e15845b250158792219413f83a2a027107c20e8c26a023163c26084f0a01f1a9435181a10a823c5279ec3031e793f7643e841d083e219c43186a31f1e0f242a08c4a8ac34034807834516ae18fc56e8a5d16623c3478583690be60db42b09011147e28f452189bd1a4228b44f4886710c60f241e5866b1fb940466758b569f3b1c746e345678a9216da2b0c5f30c7e2b7454e88610742100c20f841d0ac228ac51a8c8f13d2159a2b0c41d083e100c58a85f30c7e2b7454e8a5d10ce218c1e483cb1f3a279451f85609f3b17cc6908f9ca01f3d5c806cfa716c1402e07585c4a0132b7c00780130022281a7f0c819150d3f7672c85d30d4a1514469892902da06827d3c81916b13d5e7b48b568ac33e3c47a8fe1124615047ab44279f22109c7d385609de703ac35249ad8a2e185a2b0cb4b1de6379c51a89e91456264451889bd178e2f5417e83a115863f741ad8361129a3c1430b86190232046c2ee84970d4615844d650078c6e401a800c63f2001401e6978de6a00b3f1c5e849ad8b861a94351853d135914de20e841f05fa2f0c77f8ac9160e19946f38a31145628d44a68991191e27a430b861910f215ac24b811911aa23bc4d789290a36068429b86a69e233cac7c786a511ea051c78850038c661994800cde71fff34bc43e4ffd90322ae27fdc819177505ce0b980a702413fe60fe86f69fef05f43348c269feb05d4485493f855e098211ac1db1e9e0a0c49f82349fe700444f84ff1800202940ee83189fdf004450d4fed946a27a435245958c8616527f5c1bf04fa09827f4c0a30ba53f866248fe1184d3f9e0ed83189fcb249461381a10b1e1aa27f1c1d704c13f863378f8f19b2190c78b86a89fbf38c47a78e5b83ae30fa544c0a70ba5242e17e8f4f062a234c052891f0241109e30982fd1f220f1c1d08ac31f4e2f545448ad1161e) (ReplayFast.packedGroup 6 0x3c468338427160e2b245408f11191332245154f11a0ce109c485cb0715922a041e3885d1bce21943b186491912255433f83c710ba0bf47e8890b1efa4042644c3c710ba0bf44bb8c8f074a4044666817719112abe83384271e223e4451889590cea419c213836116563e44515897714663834518840b174606d443b8b0715922a0432f83c710ba0bf433e9049125e2abc11787630eca40f679a83c5045a40f2557cac9160e404c5e189bd083a107c540885d0d36162c35f86510c9a2abc13c905720d3107420f88f513663cd40228db3817a36ca82bc91b05fa016429e85c9016a3e0c09081c9074d08be3ed822f0fbd41265838ac915021a6c8104f9190ba3e42788d067084e2174788895f146e3e466f383c9160e2b24540867d200d3c4621383c718fe075c7888a2b0cea25dc17e83151e9e107420f8b07159221747c4867d20913c467a78b0715922a041e3885d1bce219475587631e211fb62ed8f088a2f14dc1e3885d05fa0b543f68f910bb641ac2138a8115922c1c28b887d147e28f44ac8d21145a25e46f3886507920e8c1d28763028a31244748909123241a41b0834920ae41b60b985d28a2f109c5838ac91502176c28b8361165618145d989c5878628fc51e8d21145a173c26086cc8787400420d885d10f21e443cb83c30d9a02d45188f1b138941ae7848bf4a0bb151c8184f918a6e0f1c42e82fd05aa419c7c8887d147e28f44ac8d21145a25e481c8de710ca0f241d183a50ec21d8c12b814520d20d8c5838bef11d21d643ae89191286160431b8173129a41742ec5069828a0bf41e3903918fe34cc0eb8b0711d2250c130863700ea242a7c8c3c710ba0bf4201841b0a2e0d141b1836115022c245648b0716f22cac19e81b5019a400447b8a3f147a34844a68a2d0ba617646f383c90d9a125426486490c8e16fc474831903ae240228bcf910a2d419e5fa905f8bc23c22103c93b0062081a82ec4950392240413086e305461f2282bcd21023604744a680d90392176424a88c6845308a418c5017816a16fc82b422985fa08b40eb822904c21f841d3856302e6176247bc85d05fa21e43c88797078602cc05a81151e36013c26e86cd146234844a685d9092a23da366c85d1bce0f2480343c3a0260f1c42e82fd07860c640eb90071bce28c44de894d0b92124c36650078c92191c79a4517a0be405c82e90070a2d419651686371bcd145e42e88790f2e31fc0eb8f4f05fa0f1c18a8c8520263e2405a86371e6a23246f3851720c728ac4c88616a02f10747a782fd190a217480b8a3d145a25e46998de7160e19243238fe2a02f417c82e9016a0bf34cc564501790ba21e43cb841d083e31fc0eb8f4f05fa0f1c18a8c852026417c4e18f89202e3e0c6f3906192fa28da82fc2fd078e0c5451689791bce3aac7c14f91878e217417e895512be25dc6478a3710fa21e46f38865079234cc3c7879717de1d843b18a8115922c1c79a81451f2141766998b06a0b70b4c22e5059836a1b0282ac35d1ae9383e42e8c272026383a72dc5df176902de02180bb06c20bf44de891312b225342e380f3062e02dc7a784a70926033c72d5027893a15f426a4f4386b63d0a29bd0250a6e3d867b08b48a023217420e900f8f3221ea805c1b506fa12127aec4a709d5017e805809b013e017c36347eda0061fb45fa8f4317451fb68018d33200621745d0840b1eba21f451f8a4512b21fb2805c09b013e1b127f2c0370066175229bcf510a6e109c7c94fd580ba26da1e2c2fd078a3f527a8cfe517ed3d0e42e840b1ea23d0c43e500386c60d6c5d14f51877e3d427f2c81d17b51fb646f87ec9eab1f841de82cd09011fb65fa8f55174114de5fd8bf7084f0d8c69942d5884e14dc5b28b5720aa1fb416a866b11662d44205885d16ae21f451e8a2d0c7e250216ac53716ca2d5c33582d49c1f1e641688e0e95bf19141e5886685ab109c82a8861117e14dc3f68b6505aa21745af887d148627a45ab8adf0b2b166c2f8863f0d450b5629b8b6516622d5c82a87ed084e218445f8b5f15be166c38d845110ba2b7454e8a5d05aa21e451f8a3d1482290c4d28a2d1c1a27a41e487db0ec6107420f871b0bca409c79a8c492022010c7f242d58a6e2d945988b5720aa1fb42138861117e2d7c56f87970b361c6c56e8a9d14ba17948018a33146a38344f490270b2a3cd43b282d50fc5400e2f2841d083e2a7456e879711ea1e445ad878f10ba29741e490031a42173c25e8f37150e190c3228f34a00727940a4859511d10f261e48f9d8eca219256fc85d16a62b7c7ce887c9fc334844de900b0ba52b7e42e840308362d341bf8adf10f23e7651e8a2d0c7e3f8256fcadf14be1e3c3c88b5b0e5e1c0437f82190436133c268900300793bce51f8a43137a34844f485c51de6174a3f6d05510c214dc5b28b57084e22f445c866b0fd9025647a88f9129e24ec04a82068fdb1fb45b0885d166221f451e8a43145a27a46cc871d16a611445b08add14ba2d5c598871316b63e743d687ab201205a431f85f31ed2219c431836d07920f2c8074f9d96622d843898b5b0e1229dc41f8f0b06da2c543808ee90436134477190088fdb2d5c33587ec9d270a1c4324095812a0a0c1e488648fdb2d845ab8b311f3a2d4c3f68d9996c229dc41d4a0b94161e7a3f6c40316c221745ab8d990f1e)))) (q (q (ReplayFast.packedGroup 6 0x296456c83c710ba0bf46f383c90c2a191c32488d311e2312448f8937045a256433f867d184e404451e8979074a3fc4090422d90ba25ec51f83a5202233340bb8c268457296456c83c710ba0bf443e8a3f147a348451689791bce0f241d286370c8e1924469891f02e608a62f085d280f33f0403c40f58f2e13047004079968e03d443b841b083a107c5a28a9914b22b6442e82fd0d36015c1b2867d0cea23544cf85e10d9a28c44de8d21129a01e441d84dd0e1608a47df85c31e36124c26585d484531b345158977146638345188959083a107c46a89b72026246c1e3885d05fa191c3249007008a1d943ef828104f6081e18c8fcf074d05462fd8d1281eb2d1c5a2885d00ae0d9407a8a3114563484647807910f21e3c3c88b41167e1c9437f84bd0bc2173a07aca9915b22964800841b083e0f1c42e82fd1bce0f2436686470c921e5c62488f110f2242449b8a3f1a42405c4a68319016f07040ee40799c122ce202bc5e1107d00c629b82d5045a01e48228031133a145c1e3885d05fa3ff402b8a2b12ee323c1d2887b199a05dc33a8fda80af3ff41e3885d05fa1a6c6f383c90c2a191c32488d300ba3124474891f136e19fc33e8c270f320b448088a3f147a29046dc894d12f238341d183a5084e0ab4090800312021c3c3f086f7098a0112018d04500f20f1c17e869b10ee015c2ed86070c0603d40188361152a295458e867d0d9a1c6c5188a33145626f47068977191e408481d822f0b8a1d8c671403185fa0f1c2ed80f5107234ac33e80b712ba257c48a8a370d9a00cc0188a95017603ca05bc41d083e0f1c17e90431f1231fc18a8f4f152a075c05a90070d9a33cc252405780f2411417e83c7045228c44ac90391456323c4bb8a331c1a28d41158361083a217434d8ffd0a2e3eec11787630eca02dc103867920263cd44a280bd00ae04640a842078d3608ac1148a31146638345158977191e3ff428b822f0eca1d8c17e83c712b240e443b867d046240f205bc65f0c5e02dc103422f90ee21741178cd90cea08c620f841d05fa0f1c4ac903910ee408480989bd10ba2534118841d083e23d44d982fd078e40e481080450e3640ec834423180b6415a115c877083a0f1c42e82fd133a3ff428b8229146228cc51589591c1a25dc6478f8918fe0c547a781d7046208ac3b18f350cf23f8a118c41d083e217466c90130cea3e0a114c5171ffa267433e86cc840f102c7de40b7916a416204ac0b51fbd01e61e3885d05fa01e42ed86070c06025407a80b710fa28fc51e89591a4228b44bc90391bce21941e483a50ec60514469891f0c6e41b205bc2fd078e03d405b8361152a29544e28b1c816f0bf41e380f510721a6c69580b7146228ac4ac8c8f20862a541e140f581262b544658aec816f379c31b83c710ba21941e482070ec6107c7a188d3046224a40198031152a06942e980f5122e272a04ac3c710ba0bf45628a7d16062ca45d88361208602ec05b804312b625544ae892f146228fc46d8d1b193221f434a88790b9e171c20f841d08161bb42b784e3012901e61e3885d05fa1a6c822822910fa28fc51e89bd12b236e451689792072379c43283c907460e943b181450a2e234c4788c4911d2247c4a589b51ffa18dc03c842704c201d43cc82ad129a048400180b512021c3c37b8e0f008a137c27385c6884f07244a6407980ee01e481f81208453145c8228229146234847b782291456323c17e83c71462256481c842706c20d1420d8f4310322e6c57c8b23036a23da114cde70c6e08a23e9c6c9129908a620d885d078e219428b899d1ffa1d8c1e48de7084e0d8420e841f05fa1924803900111a623c43cb891f121a252c43c8a3f147a290469089791c1a405c1144427883a107c1e3885d05fa3ff44ce8517084e28c4515895912ee26446478c7f062a3d3c43c81d70f2e309c4a28261074e05040528c491f06232431c89ac8a2f206457b442790ba0f1c43287631bce0f244ce8ffd083a081c79a879710f228fc51e895912f218dc7f14231878e379c42e88650792081c3b1841d200e40043cb8fe31eea21e2103c41d0836107c42e82fd1d5605144ad895511b625dc64783a710f21e443cb87d30f9e08c4130894b128e081c03d423183ae070c118425f852e0bd2116c537078e217416a851720ce109c5408ac9160e08b42ed8aaf0cea242c1b08b2b0c0a2ecc33f867d1e220f1c42e82fd1bce0f24324864711a623b4624891f184e404451f8a3d1a4225344bc83a3074a097c09081730006175426288fa9217109c5578b0715922a04644842712162abe2ed8b0715922a0434d88770cea2abc1b08b2b0c0a2ecc38d867d0d9a28c451989bd1c1a40ec81085c3205a1712671c0bd1e692abe5838ac9078e0bf47c88a31145625644bb8c7f062a3d3c0eb8f890cfa3d8a465c0bb2086338c6ae422d955e232c33a9067084e2c1c564865f078e217433f867d045a3c465158c8f1fb621ea116d00306c22cac0da8b0715922a041e3885d05fa379c43283c90c5e1d8c35f858b0c92234c624891f184e383c808822d147e28f44ac897906323f3c1d248cb955e419c2138b0715922a041e3885d05fa3c4433c867b0c2a28c4515895912ee323c63f8f4f074640440eb88ca8c2b19ec33c83c710ba0bf46f383c90c2a18e431d83a5189225f46138a452021) (q (ReplayFast.packedGroup 6 0x42164de85c4a10740d4432408f811e297a2e0c21d0e0113ae2e084eaa10320c4211832f02f621f283fc0a5023d3e761eb8f9c80530e4c014408f811e2a2c531834d1062015a83ac7390dc13ebe332885b10fa186420181170769352e268850c94df22b46a549ed8bc2329a465c64710c500a60148027119525fe30388ca88d30ab447a408f93da11a44bf842f086e10e4047800b1f5d25fe004800b001a27b4531888d1152228c50d882b14de0024005800d12fe41d4503446993da11a45315001a00225a283ec46d0d8141ee06b85d288d3002c004800d08d2281c44588a9114629bc50d9079905641d61a68f6888d300a40158895111611a4237832293db27b452fca5f12ff208453943db91a625fc1ed4f83826641d431649ed94c627b47c15077826618a283ac755077541ce26289fa93db0034005800913da286c1a6882b087241d4447868b20e541d61a6882b001a002c00488a920e72a4441f49ed8872003400580091146223c32f868b0d1e063c0c28a6f20e6280440b881b143e281c4f68f6ea0e700a4013839702153f0605d86d89f073f047c1507187c60eca837c3dd076541b615e82f49f1710247c5506b90ba107c75650698bc21712833c89b111514fe29e853f0b85417e3cb866f10f103d633e80f4a0b30f0c2ea5057841e10c41a0504984e21d6281fc4110659381642e8e0494d717dc535503d90aa35da81cc435197529ee3b48a7aa017009c015900aa05b06440c583b6a0431a24627500b85e20952803c6ff0e0a1eb410e4d5d80ca009c015825104aa0ae417b4c9990aa1e44739484f898a010c38480bb0bc6256c4aa895d134e346c64c891509e236042e28d5d0b16197c31781950d86213c35f4a4985b22922800c9c913f5369e2f180bb1b4e2a4a6ffc5e31bfd3fc641b8c589fc720645394fdb9b02377c6e04fd18ed61d5a7e7c5dd033e235c6c14fc18f7629ea7d7ceeb14f53e4639784d49f07023c3dc8a7a992b32546e04f7d9a42173a7bac92f14553dbe2ee8a930ea23d7a7b1c189089136064198d809e9f1dd43b9806c9e9707f4364833101aa23323c5c06900ce1e2a7a1c73f0a253c6e26384c918513c464b588149c1f18c47af4c898176320a632c5e31b2d2abe3b487fc943b178c05d89bf0b8d27162da8510935b126426d499d8b6a1b1a4afc78f0ffd245e2f18d82921b31944b1490b876a0a441dd4901878228a247dc813062523de0c281b691b721641f48b848fdf2bd4008800f14391fb6314862d02ca153403643c3806e31241e146d9878e18dc7cf43c38ada08d60be8c268463084c1c18250834b1cf4024850e809f08c403c82d5046a013c0d287ed17b906962ed83a110c20fe445b841b08061fb45418b0916f206945958605036a0df45598489052e0ba41ff816502c2042c06680df01ba0f0c5158de70c6e2f0c23b85ad0d063b3a23bc011002600ea1e1cbb3116e346c2e985d50cbe12f42628ecf17ce1fe43f786fe834b2c1c54085db078e102c20f885d05fa1a6c1b080bb208625544ae895f12ee326448a8a371bce219431b86470c921d841e18bb30086357407981a51246249448c8c4902e63eba027c47700f20b541d0823110c208d41fc88b700be106c2018b710db2013c59146d98db211de03c82d5074208c4430823507f222dc02f841b080611dc82f8b79009e2caa465c1b5022911de03c82d5074208c4430823507f222dc02f83c70816107420f82fd0d3603a402581510176410c5418ac9160e25544ae895f1a36245451b8de708ee18bc3248bb30bf235740ca81a50d82248c32f88f5098313042e746158cf21e6a23bc0790c2a0b5211ac23100f20b5411a847702a2232c5ee44778816106c20187ed08ed232e1e3885d05fa03a40a880bb208625544ae895f193228dc6f388650c8e1d8430883c3991e102c5d188b7160e2b242ed885d09ba16d439b87fd0f1e171c4978879092612a433e8995202508d6205841b080601e416a82350db22e6c45b83c28db305445ee42358816106c201807905aa08d482f8477974622dc23b423584620f1c205841b083e100c03c885d05fa0b5434d80e902a202ec8218a8316122e8c4ae895f009622dc48a8a371bce219431786370ec22f0c30a8bb30bf2357411a8195090e1b1c36082e90b5a16cc3fc8687002612cc37046cd8f421c0230ac8b700be21742da87370a261b6425887fd100e1e3c177806d03661b1c362862f0cbe374c6f345379462379a23bcb7920162caa11acf09160e0d844ae8915191a010c2a38d5d08ee052c0d28be7124a1c5411a8c4888ef010c4ae891506c23c246ae80f316f2065406684871bfa0bbc0f64231a04a08c2213c47719ed08c611885db1e961fb47c9423180f20b54815840b0836100c1d0823102a2109c5868b7b174a2cb445b804f836a0df4244829707fe05940b086c7022a16d4027442782a2102c20d881d1156017c5cd8a7316460fd421381b50cb2139e2d986c6884f3274013802914c6295c0da837d022908c6205841b0806054411888ab103a0f0e5cd8b7120162c8a118cb7b174a2cb445b900a845f0bbc401422b836a121203cc2d50a6e00c45a28079045608b67e08b4684572a6456c83c710ba0bf4115822d146228ac4ac8977191e0e8c1d29011199a05dc613891b128a3fac18c83c5016a19d4090422d9532) (ReplayFast.packedGroup 6 0x2b5c2f1809d013618bc6268b09224228f45168061194e35f44335121989a447e6f1805f0c222c246c58b051b5e2c3442a882f15ae178c04e809b00c2329c41d8aeb068a1c242448e7908061e3c63b4d8b905e2b5c2f18c4d161220ec3848d8aa23b0d4405d83d105f6243462c4de39bc6446e6268b089bc7384456b85e322360dac1ac8aeb15c622dc5828de31075446e68a8ad6a2331e642108edca22f02ec18d4de3813a0264384870b0e32378a7e2c5711f89331e68d8c8f198d362e653883b1b161c2c57e51158ec21d5a889ccf32141444642c83c110c931662088c58a21f14bc3124dcb904a372a60ec727183944361b08a1ca217248c0d142438686090c19e5109826a0ee24dac9b50b3d441e09a862a9e333c6411840638bc2018a882c09d0132084c1c08252a207346c2605101822a044c05580e680c7018c577910115fa38ec38b8af9160a33f667e8b0080c720a40318e0b8e1238e2031ce0b013e026403185110a26126425c4e0ba2022bf4414809f0136026439285110a2612f425091031386324c2e3883f01660d146c58e0aa207440457e8829013602642ea80cd107e0d140898d8b15ad44062f08cf90dc6027c04c80810e121c4457790ff8a2226b428944af8ee612bc3ab8585093d43f621490fd02aa30da87ec82100ce10a41b9832306760ecc1da81d102a607bc11b8480a1f70bc43ff50d98e4e436287cc2730eb943de1f283e700d9315e3a7829d18ae340a87ac4410f762252879c27107660b243ac42a98552403a1e5c86310ce1d8c1e588e8a1e3346c2e750ef8ab6059403650ed82a604e2875c5f7108143a639690e784221c024c0c3c707ae10944c088e8a1cb133c38250e38872223a870c7bf086e223286fcae30022003c0098a208d4322b417888068d3b1a84433869d107d1a8651b88df107e1a8422f50dd90f6333401682ab184d436e5d28b911c9a2dea86cc72d0f19435e2da88b70d8d4356267803e94032b5c0088013001e2802869c2fb068e0cb2868c5990c7a363a3f6c19d0c821a92247c48f0b9d002600487ec88ef002423b4f4f80123d3a7c2c0091f093be60048ef8810b00240424acb80122b2a776c0091dd9020e00480828077002401d40878012021a01ec009007900fe004803e94a70024529478780121e1a32cc0090cb1340e0048d029d6f002475b4d65801235923c1c0090f0532760048c9c98a70024629406d801201b2623c009188d1dde0048776a19f207458650cd82ca05641db50cb90b619d443c50c98a9614c2863c71913e207ac4f950c5851e09d20adc15b090d08d62b28234a187070c10250c18cfe10544404d8f8cd61a8a2b6c5d50ada174a078c5d31b1e03c285fc37b085239b285ec74110a5236646c8c7ea0931edc82450bb8f66223285cc899111942de3d08756a16b061c07150978fce1b0a849c72d19dd3eb606683429abb19f43cd4a919522087a633c1370c512a4616390928ff71fec12a4a8b8cea174a53dc5ad0ff929ce0ca8e9494d718fc7af4a5b882a312a118c85b0cea21f2047c899111d015e33085d280571c2441d4009801229ca014c63f0b85009e29687a50ead00364178fac80171cc41184009811e00340058009104220645038a1b00ae006c015802714d60d7c1b18a2314b6084c0148c1513e929ae006800b0012206450d85e10056003400580091032425a534c6c90d96233219bc62502e3161c3ab40658f721a3444a4027804e003400580091032286c047833b068a27b2016c16f02e221f2015c00d0016002440c88291435009e006800b0012206450d8829001a002c00488191436015c00d8821140e29ac0168a6906be009c69989f0804f0194532808f004e00ac6ae8337049d299615d82f6805b00ac0168a6b0dc21d84201800d0016002440c8a1b103a287c02b801b1042281c0478027086a10a45458a6515860f1c03c886506f628ac1288c8f042631dc3c889f494d7003400580091032286c02b8821140e023c3848a7b144610d42148a8b14ca01e439e8a6b107529ee384800d0016002440c8a1b1042319c5034057801a002c0048819143629ec4fa88271522015a859c8950fd2223a548c00d0016002440c8a1b1042281c1af836314462a4452d50b1887e225253dc02d00561c8453d86e0a073229c81c50af86860df407150ad85b20f4473950ab945a262a805c85910c9295e4538a569523023c1bd87392015295e21a888c8053176c006800b00122a442f7802914ad429e15990a6a15307140de8312a14f0a9c22e4c3f814630fa6c7c1951b1d297e2f18a92811f023c52f50a58c6e428e42b8866a14318dc2e24233879a08ca84fc3cd06260a0422e40a9816a02a284ec7a31185426e3968700a13309c41dd5097907e286a84ac98b145a35da849c2bf0eb13f8e164844c98bb09c462e408f9fc6023a848c62f0d81423e112908aa11b215431b86751ffe40f26dfc85b0cea36fa845c3d108b9422641b82fb068e103c06b832e9f0f0f3c7c34d958d12229444544c18cfa1302531c347080a3652047c00d0016002450d85e114c6023c5348347194d360e20083b492bb0f4405d863f0bea3e7a272c5e30176287418a895512ba346c48a84e4937f02ec2f189bf1b0536b62f18d830cea36b2541c0f3121e0cc2047ca73011e206454150878c7e39627e4c8b31f91))) (q (q (ReplayFast.packedGroup 6 0x40243dc8b5ca2b72d3c1818b4ca2b3153429951578bba455633086a292c30d1c4b051539eea218a8a8c18d0891453e316862502b204da8a6c0670cb945160578136a27b017c0078476a26f0b043af51158c7e18dc5dc50f1a19e18b4312815921d3154c32e50cf8aea15242dd50c587f618b431281590aae197285ac20f0675423602f82711a05417e0b08400a0af0e0c1dd81d1043d412e2ee88e1102a1324263896b184140fe12b875ea057111480a501f8872110c5d283bf1721405e3dc888aa02b1eec4464915872e1212078c2fb01a602ec2f1834b1fe2258c4b48c93122a27242e2862f01e124364868ff09fc3017c0088013001e287a7e0c4db1f67143c288855109713eb60c68c749f53012412a4f858092094a6d3c2c700fb017c03e498187a22602027c309009d00c6111803080f321d403c4c5986a231626c6c2fb1b4d1f0e1a58d8c8f831f0404687c29e2b3cac78a498187b226027adc0bb202d013e111804e806321d401849c18bd2270278dc0371e351b6617e86d89dd7178c7f04079861201e2735c8592029147641990f0895f14742574cc7905e331a62cc82f18b139a617e8fc09c5f20bc8464da78696369a714c093203d2aee41b8aba9c4329d47ad4db590ba39a26d7c85d1f6536a6418903e9b1b20dc714495d86ba2572260c82f098108ce1ad823295bf216456f43c990b20f2231ac85f0c6936262c38eea99bf21648a24b118f5a43a2118c82f04612a2e4178a8a846b025c11a461590b61852114c82904511a5642e8694961b21747354b098f661c1a582c37b20ad2bf613f904a95f30afc7d44af5839e4312577c83315d720645eb4ae78a1e15dc2894ae380be0044007801313e92b6e02f8011001e004c511495792ae0272547c05f0f7a0b7403f8704949f02bc85a409fa04a40aa031c43f076a0d0c0c38062813b017c00780130022294a040cb4704262f9a03fc05f19bd01f60088f8480bf020403e807f15f236d4804805f103244f4584405f95f2017c6c6409b901e21e202fcaeb15f22c3456d805f219d02660ea84a10dc1017e04d876100be2bd431f85f315f22b9c577873d010201fc03e8db520122a3c04f809d0132293c6c48345069a094c571821315fa209c6e28b05100e2004453878f1622389c42a866b147e3c9c4de830d0b89362641f8cad104e2b8c6d48afc961b020403f807d1b6a4024575805f15ea027c04e8e211b5e2c3404d87610be636247848719104a2c1458888a7100d3886040807f00fa36d4804836315ce2bbc57c87370e4a2c1457e88271a6537a620d8f029b933eb42ea4cfd868e3722573caf910322c2457387170e222c1467e8afc95cf2be402f8af510322c242fe8ae69b3b10fc19d4d8d90322c22573c07f00fa0204410913695af209482f409b95f22064410809b00be2bd457c88191a8e2c2204dcd9d068a020403f807d2012017c57a863f013e026c04c8b090be60d941af8ad715d637a45738a31137a348488a8aef0b8a396405984a1021638bc2864ae786be2bac02f8af50c7e379c4358ae7077a36326f4c05f15ea38845844da995f2027404c8da89b3b020403f807d20122be404e80991b3a2c241b1834d06be209c56d8ae315d62bf46d4c7271ae13676040807f00fa402402f8af50c7e367456b8f5f06ba0d2c4de8aeb15c628c46f44d9d810201fc03e90091b3a2bac1ad834715b62b8c4198da915f936761cb8d9c9bd3017c57a863f1bd23894588514b90b20f1c841514981760d2c18a5147878229223cdc66f0f3545161e38864a287104486951418bce015a0f7c1cf03dd44fe1398758a27b017c61a8af4a277082c19d5139802a032289bcd89201144d631183b4a2671e8c4539131885e2232897c7450a2544b617d8330a257127426a512980321352893c4351ad1353e3d48d4ea24b1e3c7134cc98be63322891cdd510f5448631f8e24a23f373c7124e17905e19ac31f85cf1d4238924d6cf43135a1442006c5dd0019350e3328d42989b348451f8d28988b19d46c04b01898a3b92031ce1701c5017e0318c4d15d631145888b0100be181c3028b0915de209488a511b90fa05e42e95115813a026403f807d010220ec41f87090e221c741a28afd15f22b6c6b8825515c607ac1a6900880bf313402f8aea9c23209442a89b9137a323c518887910761f3c7124063989a2bac2ed805f80be22d40314def87aa378e3248866989b2c04708860515de176c6228b11189a2c244128de31bde20ea882c647094e170a708cc4d00c7018c5844de3988a2c444128b010bc2329c41d8d3d06d21c24571910515b537663b282d70fb931166ec8c4511422c244548aeb114a2c145808e1110761c24385871915fa2b6c69e910515c5376662288a10bc22c22622cb0100be181c3028b0915de20a46228e091609362e32f888a9aff185c4318d7d8a2a4452622cb0100be181c58488290bb600ac6ec4b01960220a488d4b0196022c446f18ad70bc6313458480611afe329a580cde31b5e2c3404f809d013620bc42a8d8b160a35f4361865f160221e43c78805223e1cd457c4b01813e026c6f18d7d0d86197c6c58b05105e017c56b85e3147e26f469085d30b9e12f4622860315de360457e87291eee2c02622cad70bc6027c04c8b090c22329c41d80ed0e1231142e34d7d9b5e2c3442a882f1bc6) (ReplayFast.packedGroup 6 0x13602f804c98eb017c63a406d80be01b2623c05f188d0f6e14483daa3cf207440c8bfaa3cb3e9c8f1cb611a0320845ee4827904e34028f0c05f07660ed4135812d00d9477e39587ab0e07134438151dd80be01f40078013002200fc38151db8cc236028ecc35f183d475e14d81f09fdf017c0098fee9c83017c346868f1c8147564468da70685474e5fc8411174134de1a98d36a3a31b0436285530b7143de02f90f6a39f0a7c14e8322a39b42ac888509780be1cbc28685090c12012a3bbc05f0eee1d623f2c7e5212d3fce02f80131fe53eb602f833f0e0a3eb438051cb9cde1f6a8e4c15922b930564138c14a38f2dcc5b78b791b8a2dda75dc1911d754716163821ca387005c00a84b900d607c28e0c5e51b0146fe2088880a37b46f45ff8857178d46f642a885b178946ee5fb885517f146e63ae8757058609d24f7c05f0022003c00989eea36f0b0413a50bd872a22cc85e51b58afa127429851ab803214ac13b51a780be149c0368651024e18a28bdc1e31de1458e3df8894a2bb061c8a24fd58e421c027c2c6371c4933963928700911304b41dc482b84d61d620a6c14d1f4e17845b048258e863e12246c359169905367d38b6110562d94412883b0e12100c56e8a5d11121e3c164915d16b63f545ab8f7916c6215476e8a3f147a26f451691630e321c5c5ac8b3119ca218c2e285c310ce1d843b18765016612840a68b5d11da1b843da899703c64024254818d031212340588a06a2c7458c5ad4fd59ef63e9c5b0882b16ca2094201878f0cd6220452189e9147a28b451f8d21137a2b7452e88551fa945be0c881890c513f5631f85cf10c617142e186a310ce151427187d70ac6167c144814d1fa94576444878f1f4e2d844158b65104a20ec2018add14ba1c2c5ac881d16c6215476e8a3f147a28b48ae863f19ca2d5a8aec9bd10c617142e188671bcb1514144814d2061339640e8b63059218bc31b8b5519ca45ec3124ce5832245ba53bca2b191e08c2444ca771f4e2d844158b65104a20ec41f888916b21da45ae4a779f4e2d844158b65104a20ec41f8889080629dc2c58de516ae19ac5ac881d16c618fc42a86a319ca33aa6f2c7090b6a2d4c388871d16b62cc46778b4d180e32b645b90fa94ef017c7d38b6110562d94412883f068a20ec38487fd100211cc5a88c071e1a0dac5a682ed162a33bc5ad871116b22d4c40e8049117a181428984b10dbe01b412881b10672044a444c3450e1220ac5b28fa716c22d7c60987190e2e1c0437f915d16b22cc45a9820d00fe207467784cf140e06340c4818316c62d34058835901662c5402481130c0a2d5c335863f1c221712415cb5d1f4e2d84656882b10521a2453b88891bca00ac8bc4de5995a20ac2bf88890eae1d8451d875f1f4e2d84414868914ee197c8d38b4d087e10d45a78af916a237948d58b629bcb20a4888883f14620d146908de5067d469e5ad8cad105615fc44487570ec21a345aa8fa716c220a43448a7716ae197c8d48c07085e2d3c181885f23562d8c8d38e8d22a628c469085cf0dce20ea8d5cfa716c220743b58c05107546a67d38ca716c120ae656888903223e9c5b08f57233e40245a68c07058220ac5ae8759107a1c248bc8b590ed2304a49cc93912613d5e2238445201132b67bc8f57088e10d42229009195a1ef48d591a91f4e2d8441d883d1e1a33bc39985eb16a532b665691b39f4e2d848d8cb5b1826209c71c4f579eae2d328d0c3d305ae11728aecfa723622d827abd15d11163e9c5b0882b195a2d7c8d08b5b1eae222c7d38b61115210e421b9009235a20ec8d8c7090e2e1bfc2688b52a3433e9c5b0882b0e16307c41d8c07115246b28aec2c922ba46828d7c1b50d8946867d38b611eaf301c4f64d99928623a2656d1a11f4e2d8444588a5114e46b46cc8447169a301c6564d99911622944538f571b3240228d6cfa714ed3d5e7d38b61088a2d344158c0714ee20fa6cccb63235236648d68fa716c2222c4538b4d180e22947ab51ad8e1246a444588a716a222945ab8fa716c210fc5a791ab16b61c443898b53166216ac2f9863f128228c44de8d21107e01841a28b15009246b428684a10b8546b67d38b6116ae17cc25e857d20d2173c2ea80b30cc2033474a8b550376057c31251ab8e123e9c5b086ff19de1344598871d16a546a67d3882916c141fe30d861702ee41fa6ccc88b114a3e9c6cc51a78c5e18cc61d8b54a34b1ebc44551a38e86201a8d0c7a316b9467e21c843720114676177848aa337177c7115199831a02c288fc8050ffe162c3b0911f0d4526b64d6824780be091c025519787323afa2b3c5750acd465651e859ca327106c1818334a323036c041518f9092211435e518d870639b28c5c8551c4a20c46e9518986fe461e0c781910679461614682f2a307083c6b451819c0a34bc888517f841a09428bec21b0e0145ee2c08629031240228bcc1910e021bfc8bbc58300fd45d614d83b2a2e719fc43e81790bb145c602f852f0a4e04b409a806d18ae02128b7c683201145b6888916b9a5e36ba8b4c81b16b92826647899110fa21e430b82b50ad628228b3c21703a53e9e40d8fa6a2c7458c5af51658a5e13528b1c7a116b9458602f873f0b6a180c7e486bd072e0e540258f430a2212646b0515f8e7e457a8aec43922b9457e3018508a2bb)) (q (ReplayFast.packedGroup 6 0x4bce6648b8494db004c0078a6d09714bc626290dca5df004c976c00f142d4a76973929ca5d722b440152e997e621745c552e7905220bc5fe52e590522f9c4168bfca5c7022404686969dcf3b9c5f852e18e1213de60084f69b8f20a46e38bd2a5bf20ec965c5f7175d140e281855109754ae65cd83d116b14a9e9658b7d106a2faa71fc2d917351b5e414883116f10eb61d6801925724a9c36b92d925ba004409981910c4e38fc293827309661d6439287370f914b7616292db84da074a96cc44108860042953d2a725714b5e900883ca59b1c2471d8beea58f1c2496352a1a5424b3295cc6d325714b56561885d17214b4e43e887b25561e4495652d185920b043ac52cf96962ff45b2836316962fac4138bfca573006425c83fb00d24ae2966d2b117fd4b2e416883116e54b2645b8802a58f4a3c94dd29b0bc22fba95cd2b9258b06440c48626a573005495c52c3888e111400852c185aa2e1a95fcc0b176617945e84d0b85fa342a1d6c6d30759481621a9204a57b0b545c552bb905220cc5f343ad875a022c1fd8015003212e403492b9826e18aa95bca3f10f94ad6605883aa56321545f84e63914a1af21d6c3ad0032398c39f8735096d398e36983ad00321c241fd84b70e5643e431286830d1a30049588e6325354ace41d8be6a56333e45fe52af97fe19ac5e952ad8cd62f2a955cbf90cd62f3a1d6c3ad10324a9a954cbe5098a2ec2953c3fb254d398e4168e62a54f43e45ec52a58bba2f52950c85517e50eb636983aca53f421c5ea528f9066398a644c66b17a1300e6018bdc91832f542f38bfc89ef33e45f743ada51e006425084b907f612dc03485050a0e13dc1d647478cd62f221d6d0f9002a100c38486250c561a0c2c383b1075a30049508747103e21cc064814d118211d42378429022a2c9c64492948e8f1d1c384929f03c2208a951c63f17914a7e0e9820b253d4a8695081cd0e0d4a8638481d304324a7e733929d98024a6e41d8beea53317742f18b20a52f20dc4198b72a51f1b4c947529592c633e45bc87c316554a4e61988630c7e2e62948c829106e2de2947c68d251b0fec312528b8aa212ca944c345069a0cfc86f528780da149c7765285831a061c1dd5283830e02bc07351939062464a940c06900d60ffa93fc8b7235d49f6414883ca4f7105c20c8c2699ab20a41b28cd4a467004491944e7916e139a93cc2e524ef10c4244527585e21cb4129527398a60fd432a864f13ba10a40998483090e0df40dc52718f4a1e9c89e526f90061ff415b828d0e720bca936c4ab0a1a152424f526b83c245fa6a8c5b51aa149a633085e70b9d499e106923aa4cb1bfc38387270439498e0f38322a4c31c9c3804f3182323cc292fc3fb0a194976223868b1129496e0c583bb1d760a4413b5259878e337c92bd0610749495621a9253914e223a928c11719d9493e1be8340a1731ec485c524d809a092a925c445088e004a922c38124894926172824aa48f111410783428e071ef43815245888e490e06f8340a1371ea484d46d981762dfc36c8ba4a48317ec2fb8b1ca47f0f4422f48438bfa210a91ecda70e0948ee3938704a47310a41da523784260dec3968fad1b0948d615d8802a467003c0098a188337161c0c882c9002102e60cd80b8a46310cc03f8373086244f419f522f8f6e1ed489e522d900a1ff414c82f2a457162c4025229926a23b2913c52f237148961ba8e6ca4471ecc50b522185b239ca90fc00f007d48763d78da6a4370fc40dc521992820e943178f98a42f094c128829505ed48561ba90b4a42716e435f5211945a3a32907c7010436255a906c29505e9482e2bb84d4a41317dc42152078f7a1efc89e52059186222a901cab30c1604428d3cab302251aee088810b02a606ec35d888a92732d94156c82117c109f634391a6837b06f4156827d1271339e67386a6a1bb20bc470509f85720bd27aec53f1eb940661be8cf09be310e444644599c9222343d7913c88a7179c42a863f08b2219c4f6866b08a6116c6f88cea88b318fc42a866b145628d464789e913da33ac22c86a487df0fc41f7806c987f18a4312812d0a4e01b2112c3d1214e1174189909f044a24e6102893903b91bbe42a841110621bbc3648c3e82970f4442a898d146228fc845845f1dbe35dc14190dd02964062848c3d1131a28c422f8d77032a4242610c965129a1b246104eb594762be21f5c3eb1d6948069008b1b06a62c5a900c36b06b22da28ffcb2706d62e7a4e0cb2b17862e8c5c78b7917a2101433089c091ef1b1c47b86bc987f0f441a382fb10f628fc51e8a4512b2259451688df065a0cbc6bb8c33213e0c54854814f0a8e30fa8fec44522c547ee0d5844701be064a8fcca2d12813ce63808f390e0947de1378010a3eb1c1c380872509a947ce3df888c8e9b0864105874c8fef1fdc36051f187c20f7c03651ef8e4a255a8f6c429067547ae1d891b69917184c54f8c8aa3d32cfc3898bd698af2f443188bc280bf017c62b50ef80be43ba004c05f001111de02f84769e9f017c7a74ef980be3be2776c05f1dd9004602f8010801f017c007401380be004a3c3c05f0f0d397602f8e5c8cb3017c32c4d0380be340a75bc05f1d6d38f602f8e3c9acb017c6b2478380be1e0a6b3c05f1acd327602f8c9c98a7017c62942dd80be0b72025c05f0095) (ReplayFast.packedGroup 6 0x4d6e3d888a726b54fbe01d803d068a0d341a08a20a7db04cc1dd44b58e561cb425a53eb90524fa61b1883ca7cf160c2c38706a7cb4b6c10b8010a7c7099c0e951d3a3a62dda9f0c8b71d9d4f7e5ce841116e54f7613983baa7b71c2495d929aa7b304cc3438626a5b74b6c00853d78bd62eb2731c6851cc54f563d19286a7a343e40438acf8eae4e043e449018da60fea0dccacf102e06e225bc21b067506e636981b9159e12dc3a2872f27ae24045f092c1105a2f5a480d3d7159e1b4c25b872f0e8a1cfc28284b900d20fec2818d6103720eb448088b5251e1b1c0da93d117c2456c9ea8b86a7a30dfc9ec4901a7ae2b3c36984b70e5e1d1439f8505097201a41fd85031ac206e41d68dd712024f449ecc33d22ba18aa9ebc81b159d4eb69d68a2aa7ab01e45af8b5b16622c545a681fd0f220d5420d8dbd0b3924065f892a712022e2c03c933516be2d6c5988b5114522d326ebd381066e375a480cb9317d62fe45a58ba712022df29e9c3c720854f46428838511ed06e60dc8817159d4f3e59f8b9b12022dc29e5c7bb00210be617c82a083730eb45678eb309421b4c25c84b700d201ac39f87452796228c40d888f111a4a04347906d0906121c1cb81b8a7973acc9e593cd90362e1c5e48bdf10b24eec51889bd1cb14f2e7598bc9279318fc5ef53c7979a18fc5f853c597ee18fc5e75383a7062fa2759c8a11d652b3e3698acea7872f445d98bfd257e32246758c811b0145ae8b58940a7832b0c43353bf928234bc70253bd9586219c99a8b93169e40f45bf4e4f83fa393a9ddc867266a2d3c6bb8b7ea71f4cd49c78b4ea773037c89e53b7868a044a9dac85d1b5e3b6443c53b38ff212229d8c07d227a0d029d7c34d16b94eb66478b8b0b3a2dd29d5c365164d4ea61a28340a74f2e3403c8b5ea74b02bc01d4e39a5ce38e27d0cfa117254e8e5c8863f17094e865c4840b173932266448bfc94db29b450a526fa4de1d629cfc74b1c0a2e447138b84866f14b419b539d85c20a8265ec03b007a32f20b8c52d02e14e6e5b2835f174d3b6676c8ba0a7332b6c4f78daf24654e5e14b83fea49b0dec007820f160a0b9406e924ca72b14b43418624a6731d646d393390f9100a65d2802917314e4e1d1817502413f7e3648fde85071f8414187daa72317842f18b2a927f0e9c49f83a4a16f216485b537b801e04ac9bd538f87a22dfa9c6c7a311213af60ab8ebc82b705840ad538b80ce04ac0428274a7133cac5795387971e2d1c5f38bf5174624045bc52e18906121c1c98e7ea5af2e842028b769c7f38fc59f528d813a3bbc5294dffa5ae2e3c5fe8b7917462cac1818dfe959f2b3c94640ab815600ea567cd6107f62b3c312528d9ac21c2494692e1270b1a1497b53838c7e2f2a9c0c75705861d729bfc34d06ca2c5a9becb870b3a2dc29bdd36f00d94de6007801113e50996132937901092b3e6b084b907f601a40358ace9e031eec78053798412074a6cbcb631b2e2cb29bbc1df03a54dd604487c8a6e7219c9b8c859170d4dbe3dd82650eb14db6098808288ef11dc97ec20f06760d0c1c092fca6d71efc1088706a6d3337c5ab536796fe10445b351f7835a435a85bc3c7074d3e368fb8758959f18ac56780152371367e09381311f1a01b23a5cba717324b546cf44b5896a42dc3a54f8d9f1a020a8adce4322b5085619e833b0076085489e4477801e11dc03e8342980f301c6088b4ca6cb2e4420d8b7aa6c72e1c2058b9aa6c3155c312535f9722102c5d2535d9716102c5cf535b85d2200a993c00f026d4c862028b9a875b1b4c99083ad264e2f629acc6830b114c9e24d875d25a230941d8862d03224c9a9abcb71069a2d629aac26b0eb94d4e5b18b7b0f862cb21d6c3ad26a31b4c6b0534fa5a209ac3ac875d0a5a1f229a6c18d22794c8636993209c7338e4988534b8c3a1d5c2c387c8a66f216499a93371bcd4d265c78de716c14c9600b852f26494d1e5a58b6520862cba9a2c65100d94d0e5158c8f107621ec5fe533181164cc29a0cb5d1bce2e2a99fc0d316314cf6164888aa677300441d931088db11b423786c4a673074c04251af915246ba993c58700254c865ec83ad264e187499081911ac200646c48012a66f41841d15295945a4a545b05335878e0f045a85333970e25045cd4f6b92ca20f45c78b4717ce3dac5bc5235859248d2998c08d089d4cbe009801125d94cb62f38bd2a6573004994c83b17b9394e7298866a64f0eb46b083fb002e4c963168159031204da1d6c6d307594c8e1a9883c875b0eb498f83fb0eba0ec43154e078e7e1cbc3e443ad8da60eb2536c00f1fde20a470343ad875a29b498f52c596e20d645914a6d87f64b149908a6d1b121892536c3fb14d94c861648756a63f1b4c5ec4e079c0e286a854c00f0afe441a112d0a904494c7698c8bfd260620f298dcbe30f222fb292cc2fd24b14c6641486d717f94c5e3e3809ca0fb11bc83e53158a96126c259531397222ffc5fd8b4916c620a40185311971e2ff403c8b60a61f2e3c5b082fd07494c362ef8bb6a6170d7c7b4530985fa0efc1d25307a60e2d7403c8b8aa60f0b545c95305811a1122981cb7d069a2d92980c34d16e94bfe5138b9ca5fb02bc07152fb801e006a608cc1116f20d1c5d14c11980e304297cc70925ef4b9c94d4a6d94da18aa97ac81b2581))))) (q (q (q (ReplayFast.packedGroup 6 0x2d941b190eb176d089e4108a6d25aa140c3b480270e6e1ce43e687091bfe2fec1138bb29ed723544db85a093b7233c4ed422796c22e3c17e83c7168e2f9c972804f278625646dc8f6b098a3f7c1a2836120062cac113878f0eb24edc19d8ee325a238e2113cb61171e0bf41e38b07150221ec37b8a3d044e28b44bc8319269239ac4a8905d829e41727efc4c5134a25644de82fd078e2c1c5648a81062a3e242ef8f5d016a3f7c4a64f6b968e2de41a48f6aa78725ec51f83a310f6386e12b8e1aa76f074454853ad878e0bf41d1534b86c60db458a45a189de13c429e85a0a68b2cd41ab8b668a0f1b442835343878e28e2536c6cf14d94cee8f89238a3a7474c8dd885517d22dec5d28791237d474e43e887923a61e449ef429387be0a4c1d9532b9172122a994d40b17f94b369668bb4a6373a846bb52cd8c7e2ea2854d0a918dd469634691a4a29b13145da4fef8f5e200a536c81d14d9382e21e843b002129b609b87091fde4b348a68a6d1c1605c456785270c464c6c99490f707694c6e96881911c71453687c827325f2149c296875903ca01b43e4812d25a24f72705d3071c16286a536c821259a3fbc9728709263605c4567861d0a5e4ca49688191215200448a6873d14d94ca60b88acf0a5e187429393f327ed4c6e7f792e50e1220f49668137260e382c36a93d10a5a4be45038083010a00ec01e92889c1704d49678c6f0c5a4d3c96885270a5a01b4705800ea60f14bc24f87570b0a2b3a97cd0f904e6074c2968759058e1f2297bcd3110f54b3641092cca5bf18a4312812d0a4601b2966cbef259a1cf4972870925bd4b3e09a8c6f12160ed4316890102ca153432e52cd8e124b945f7883d16ba0d8c5a1529b82664576485915ca49f0f7c74893e2a2eb1af423f86bea2bb00241da4c319862021a7f7c7391fde20849674fef8a06214401387371fde37fc5f38bb317f638e442a868717a22fec32f8ebb077a18fc4338ea123814536008800f20124fa44f84fef8a061cdc39c87091bfe2fec42a88211fdd382e0c68e0a9fdf009c4288e3917f62ecc5f392e516c23fbc2ef802710a238e4099862d0a4e18a4317914d001209f48f084032785453601388511c7204cc135934b12161d645d184030f1e4d0c6bb4fef826628bc3ae8fef0a4e30fc5178fef00da05941dc4fef85360ee271cc00f1fdd382e0b180b09bff4b947054c2d987e2406326934490a34b44369483ba2ea07b2369c7a72119193e214924e8a0b10aca0945038e6e4ff227bc529002512d6035914c875b0a6c20041379202155c2839307075a141c27b81371d124b320dcc013026618b209bc507120204dc2ab86d309761ccc395864f03724b9c384933a8373240409b8c530e121b4c1fd935525ed04de28384f71202155c1d686d3107606e400b849b0c5a056409b806d02fe4be462184b505220a3497387090a0612ec86285050e661b1471c88bb09020e249c8932890771b4c480855709ee1c241fd90c525ce194494d806c8a0f20ec40b85069077240427b8507075a30b436989010a0e4b9432787092655141e36984f7075a141c41d8eb3218920ee41d89010aae1b4c25d85070e8a37fc25c8019002e141428183fb09ee18bc1d690c50c5a19448ae8137011602240bf8acf043e1b149748851116a2fcc1a08bf126364eb4729483b9202155c36983fb09ee4314328806d26aa2f62283c6d31202155c25c80170976141c28283fb09ee1c24862862d0ca24aeca11915d026e05fc5ee883b107a4edc9c854239202155c36984f7218a4aec328806d07f61c2494dd355253550865d183d116c14f365698fa0a3372ecc5c78ba3233625029c2cbfd171e4efc5d1535190522f9c41a8b78a6970bbc8f882a0a60f1c8c39784baa19b0a443ae506da3e20eda27bc4f7102e43341d684f71d664d44480861f0aae18bc250865d00ce057c0b286d309761d1483683b52799433627b881726a213dc4808557075a1b4c9c292e3097212ec32e80190e8a1cbc033934b04ee433498353858da6240430e8d61283e4e045ec535189ee24042ab8dff8e6a1cfc25d44f79bfe1c2427b8dff0e124e126ffd3510032005c480861d0cbe155c1d68709184a310c0b89381283e004c347818f030a50848dc806705220a3432e8dff159e1b4c25d873325ce4cee40f933a9bff46e403392e70e122b1c3d0881d103e121c25d80c90a0a141c3a1810d043e0d0c6ff542184d601b40b28ebaa6a34d44480506d9146121c836888ca60f206c983882f17e5507e34186870025507642291f2a8370afc19d5419908a120aa0bc63f16dd4c7e31f8bcc9203240424d93f9263d50561d982b70905504e1748486a823177c2f18b1c8bf32eac2fc8b22a5e32eac9788bd6a81f1cd45ec47f78fee1afa990d321170d50360668228a73b0f7c131939ca8172de42088ba2a8132e6c6938b70a80f083c1655405a6022d72a01cc0f28030d4c1ab8b36a7ff0a341d953fda5ca1c2496f8beea7f715e42c38802a7f33ec419b938100254fc617293f0a26b227c7244901a63e44d40dc890127e944d60dc83ad226a4fe43125135875a06e474086d3226a441c4f953f98a9647829f9d3f50c464f741dd826b04e201b40b093f927e642a29fcd2e51436281c9f7883ca7ef44d456753f58c560ebc3ae53f3831e02c29f8c2090595) (q (ReplayFast.packedGroup 6 0x526492e519b8c5e2e3c5d183c110b2219c5188d21137a2c1c5648a810c261cf45d9919b098a177c25184a70baa173c2e2817b23ca52de05183c110b2219c51889bd14560bf448b80bd125e1b2c46688c9123a23b448481210eca495c06c4cdb880a336a9bdcd9f26f638e2a5ac437087238e2a3bc63f22a5495e1818859078244442029256a4bb51fc92e9477112952ce95d894ca963160429954af9fe22c9aa56c0c3010552ae5cf835316e94c160459304a953111444a41d3824e04c403681d30105529e2028ff0a94b2dbc5a68f5f162d528e44e888aa9430ddc071549f8b0a160424f8086a93b022c04487c4a93722a46aa50e39152438aa49cf4f0e9e1944a4954998f7214b4a4bd48712021892766c7b91d995256480827d0c49524e0938626a91b1b24254498f815e263c316854d0c513fde36486cb11923c6c7fb85cea6f73e349bd8084a91714b43678756a90f14b451d547fa40a2252a3dc2c928cf10e49bcc01326f1509e00789f2a7b7492c2239378a7ab14b452853239052437c9918ada87fb311c14883fca6a3060c0c6811290db149c43642698872225211fc4371129074e0ef81d3047e09a295fc2eb090149660c0833ca3f3216492c50f58ab61892859c91716c51fa6113947321665234113947d216651cc3f493db103a1e8c3b490f48fd351f4a39822721664694113881d0fe21fa49ea93db21eb43d4a1387591c7209cc9ad50b3a8fa2074a3e873728e62f9c11390b30d0a1a3c34691f924de2fba8fccbfb0e6e1a1495f8bd10cbe2e3c5d988a71746360431f91f9138542cea398227290e51cc113947f28e62fec5c7947d0e722d1c11388a5114e2f445d1863f128228c44b2935127aa42ca9a8cbe726a251ea9ead473291542ce9ea90b3088e38e29eac44521654d6e22192cf01054ad641492b4a4df1e8c3b493d528ce1d647c6926f045e4d6c13a542fa70650ba993c6290d8605fc0a99326a92328b4729548f8a9a18b2a3ac73728e94eb642c93aca91b39045f788511d6e04b462e4fdf8a5a52047ef8c3aa9171fc40138beea9131dac968548797de521644c942ca9071ec444654819d6e009aa3fd42d17dd51f6a398bdca8f7393c5bc547987822164516897922220e8c3b08560a8ef111471c51d58806224222cc43f08b24752a3ac8290e124ad2a39c7091c7551c6a378baa805720a4015546f9b022f5a773c4451119394e773931f1ca551b60d986c2a8d70e4c244546988823be4042500ba66a402aa33d42d0d1a16da9eac06900d64f52a16c7a311154fe629793f8a59b2ed4966942ca8cb21ac432885927453a1e4148e86a3d7221c8f5862c9e2b3c542e9546384d651746218a18a8c305b40d145ff96ae17fc58a545f969e0d9458c545d84d64422a2dc2bf03a2088279dc85d1e423ceaa2cc135010d3c8642e8f20a37f19ac8df5457973a0d7c5ad545590ba102c1df82fd2785148e28f852309b5492621892fc93ab0824924464b80ba27543255453853643caa28c35f1629513e32685af0d7951360008305037e0e8c1d3840902412226444812d28970b041da47ef80261fbaa24d1f10856121a125c38703ce092aa23cb4f1b5e2d42a22c42927ed510e51f8d212883177c6c0543f85e20e1c45b83ef090550f62e185df17650f963b783e4a877218c66f93a2a873009ca1c8010a44f006491354398f4e3e32a1bc8b7195550d61a68b5684d3077c13482a0a8670e4c0da848aa86314bc51d542f971225045ce542d970225045ca542b8a4e43e2a14c52702c601b28ccd2cf2332003aa13c52f004e21440dc5425825a18b21f2c3e505da09ac0f382a0a4e7314c1779272a847207c5b05413a1f23a046ffc52723e1296e2098a5a844f37fc1138bdca81710ac2168e38a7fb10f421d8e38a7ef47c48f04ff3801e3fca9f9c9b30b3d4fa69c485f315e50fae1f58c52a7bf43dc8f0530798a630fa6f1c3d91bc507be14781ee94b737bc52d52c7916e49360da8d509f330f8c4394ee582fe054c0db4dd788520eca65ed231067929b62d9806c92e70da41b58b12844f2074113474d86b22c5236ac6870c510a067cc8d0a844f4b94113828117fa1b5439e8bb71c122fe236ac28125ca1c244108b4b17fa4fa45b245078c92191c4744281904237fc9ef873d17664fdc5f3822717ea1e445368b8f17f64b54972870916c24ff42628281147e28f46908db9145a25e468b86f70d9607d49f98403068203342ef8b00850337fc9ef873d17662f9c9728507044e2fec5368b8f17ea1e449fb92c716c24ff42628223064a2c1c56492d50e1221ec702887920223574201841f1746197c64488ef00f6177c4b9895305021d8498386d50676090c3a68dd7197a14b4070924c85030f1c17e8951193228c416d89591a420a0463f83191dca03b41b853fd878e0bf45838ac915020d141bd838117462cac2059041a082052a910c3c124414fde6ff8be7044e2fd43c88a6d171e4b543848b790836167451f8a3d1b7228b44bc8e8310424fce5c78bfb17ea2c1c5408bef16c24d241e48cdf1a164eb42a38761028a095c3ac875d11e214b44a587c9054609829efcdff044e29b45c792e500f24ede4108b60a28b037401d50eb8d921bc26ebcacf1bae18b4045865122893f7e0ac862c8a072d4c1a68b6a844f089c41087370e722ff497287091696) (ReplayFast.packedGroup 6 0x3d743868baa9de73bcc5c382fd1f4d3bce31f94c298cf031c6968bd887f3003c009914f296201a42a68c66818f2f245eb928f17be031c40d92c1012a2f841fc92f525323bca97ac6090092431487885129de718fca458b230e8e3bcc7135231929a052a8cdd28f233541061ae9040a08f411c0a540c7818e2f228cdd383297d031e0638bde9f3736bc0aacf211479031e94780c702aa2f826acc9791f35055631f9231170d031e40d80c7072a0dfc95392c0818f2f24947809525ea206c41c86290c4a031c31f809e818f20e4063809f1cfe045c5c38ac31f4e22cc8cd82fd078e379c1788a2b091225dc20183a4818f3e9c4598839013e2f845618b87022e0b5417e83c71bce0bc45158d5912ee0e94586840316e23b8c23b40ad815a055406352f5a51e4bd43178b87116652f2a60cb6329822d4297ad28f25ea5312535ccf314d5531631794bd170d530e7ba93baa97b2f849188bdea5eb4a3c40d809525ea0e5496052f5a97a0bc497a54c18cd645aaa5fcb8917d22fac956916b173952f69f894bd0cb94fc62ad93f0a97b05940af848aa7e3154c40351c99d32042a098c0bb164d025609888170129463e03c8be0812b04c440c809517ad3fde1a48361162d0256098881901293f2e7e58d16812b3fdc8c7809523922f7c098874517b62f649c393cea3932f7c04a8ff7252e47248ad918f02621c243098b8717562dc45ac83c717b24e1c5cd83471eba3acc450930511161eec224818323a2181c59180d309c93fde8c781312392025430992211fee3acc450851d9116111c2228bd90f7214727fbd3f117be1d145388ab917b62bdc5c38b3f16b22f249518b9b26664cd442c82fd0bba20cc1ad8a31146e25347cf8d2111be02d47c5cf3f1f16101c7fb53f18e122f7c7aecf4914e22ae45ed8af7170e2eac5ac8bc925462e6c9998859098a0bf47ed8833146219b44de89a51a4225342e28f5d0baa1b24a5b518f826252f43a280950e124fc49478bd92766463c5ef8ce39f4e2b0c5c38a7115722f6c57b8bab17c2522c26285df01ea338a8c7d18f272a16e2671c5df0c5e24046f38279146228ac4de89a5191e17147ae8ce310f54fc609894bd0e8a02549f854bd812a4724a5d537d967e00c45f049f9970e2b0c5d58b7117c2522c20d85df098a2dc457b8ab914e24df451f80f513f14c9e9478ac317b62eac5f085df098a11a670180f50cfe11a2924d3b30c524e542dc932701124922a5dd4bb105a2f82a5dcb8729722f829d3d3a717f152e603c8b58a9330b14110548b97b61e445f0537581164dd2a3fc8b5090542ce8598b2ca81f156c3c653f197be0fe45f053d385ea12229e7d3cf170d308600892fa93f334846dc8c210baa0cac37b44698f222e1c42c8af7157229c45cd93630782460470293bf13f21d943b18a3f147a19246dc897911d21bdc23483a2a767149c3268624a397472c43153879146223c445843708721ee49bc5221914635521fccf4917562f6c5e492a30e8e3f6a04ac09502621cd45eb409582621cd41fc8d2d17c20254098873517bd213e17e93d2812b04c439f83f924421cd469692d5105a1d045388ab917562bdc5c38b3f0bbe206c5ac82fd078e213c59192ed17364d8c1ad814b137a25644a69105062a3e243648094a5db4bb49bd484f909e410a9bdc8b10e7e1d045598397036a181c08986c5220206349d952ed86fe1cfc3a08ab3036a181c08981150fee037432880c8a4af073401e523197361d1c8b54215a4620852910c1310e6a0fe4696882d0e822e1c16a91c9903604c28cdc81b05a94136518895093b7193428f86248a3b4b0c925942687f3503c09842f9888e4b0c92592ec85070a5414d848684d310e4997423f8b66193476741f986922d82098d47302622fba0f2c625239218b20e9c1e9054104c6a3e881d28e62feca3e87e917ea089c3848131047e30ec0f28b4703a61e3c3dd8e391042438c5e88c010c7e07e20f2c227047e18943148c3b221e04c4a398bfb28fa1fa45fa8be70e121cf45d982690f1e1eec71c88212576438c5e8863f0b360792134c52726f63d3c3a98127025638e450d843727e108fe098947328fa1fa4113870903a61ee43dd8e39047e438c5fd8b470f1e18bc5fa8bd1180220840fcd2bb171e21645f38b0715922a045b0934905fa28c451989bd1b7252cc7068e591f7e17140fc86c920764134620423f844e51cc0e987b90f7638e40b4878f0c5e2e3c5fd885928fa1fa45fa8be715922a0443a87090c261cf45d992bb098a177c4108b612692079417e8a31145616442cd89bd129a14743408fbf0d961b244ed41e58bbe2e3c42c8b0715922a045b0934905fa28c451989bd129a38342e291051f7e1b2c36482831881074ea39947d0262089ca4581d304d238e20e9c23f044d04c6a3e94730fd2089c92b87b90f7638e48cd910f0c52189409881270a4e1d3c3aa8a1b00da079441083f903a60be28cdc7e928e651f45fd92570f1e2e3c5d183c110b22fd45f38b0715922a04384862f10ce28c45198a2b12b236e47068dd92576466c5a38821244207e45b0876306b60bf47c48315125e23b405a86c91199495ea398ba317f62e3c3f48227270e443c61d86290c4a497408b852716f2495c3b0937aa70f51f49c3947317f61fa45fa8be72576466a9c3d47317f61fa4113938728fe))) (q (q (ReplayFast.packedGroup 6 0x18063008cd49c1320a470451578c62455a8a5c2fd2295258617d8960a18320bc8604d33905234ca6e6c8291b9936de4148db6a3571eeca3450e38d16438a125c2eb0495466e096938aa16f0bf485b5197a64a443a727c8351c9d342e42c8d0aa32720a4934515f8d1647ea0a8c82902a144361bd9278a1df17948ed50ed8b6a457a79ec8311e793eae4148faa9e1320a4784406190520182689c8291a2521064148840a1930e849e6495b88a2256a848c68520cd30461848c10a0fb02348d5500182fe43b27d4c49b21913e4e14f90ee9f170bf431f88591eea379a7b4c3931f513d767af86a30d5619b40d04f578b261a8a35dc0bd0c8241a2003c4dd0d76001c0638f929e5f44ec1058445242d3c7e33681990d4907fe3ca81ff0de5359e3ca90a70de51d2e3c98c26800f031c6b380c70c26001c3a58b9916ae388e1af89ec8e97031c600874b173a20fe60a8ba08e97031c6008c3516b6016e60a8b5e800f30045408ac917ce2f445b08bfb28420bf47fa863f10b228c45158a35072226f4a59897713d2124c7df85c50d9623444678007017a252c48f89990952016c29e893f0d5605ac09046bb818e359c063874b0d76521460092bb0c26299c78f8e23107e2d5a78fc81d1735388e61a8f7894cf300495d8a8115922f9c5e88b6117462ff464482fd077e21742058daf147e28f45218d21129a25e44f4800d0d921b2c98787ed02e62a2478f474b818e4aec79786bb180e21d48cd8e2310ea4b547ab8ba3174a299c5548b511c6a18fc17e866b277a3c9c518874b0dca25327abcf5717f630d45b14f5790ea18fca60916b186a3222797cc01171e2dfc41f8b4e980f031c60092bb180e388e5e88b9916ae0d7c60b4c07a576388c5d18ba71ed21e8c6038895088a111c5cd8adb1de71da40134e239c462d845b287a31a8e2d646038769004e3d5c44a4e23a576388c41fc35f107d388e04a8bfb17fa18fc42c87a3072212845ee87690dc21d6457a82c11129359e5c78b8516fe30d45a746bb818e2f345cf8d6716b906ee28684bd0afa1754066810b0d7606ec0af86269b2f225419e87b10f5e4ee26b3d2bb26162fba6acc9ed1745031e40b80c699c7201c76385b6818f20640634ccf9bce28e667989168c97365c2a1864a921b02ec1a5890c871f1e4420d887b147a25e45168a3f078e28e43248647071d30f6304919693f3181c4d349ad878226b24afc40b078226345188a3f08ba444443d82cd0ec2257a1c7cf9d19be23a448c8943071d26b670293bf147a18bc6ac49a78732214a449c40b1125256e6338351162913ae4ac89a509d60c6228ec4c510662564690894d063236042ea86c90d9602d40bd8f2e894f1314419885927760e4451884a7094626f469085c51b0217540bd94b688db4e0457a875c8723388c9dd4379a60a2252063c0c717bd0a0640d8b62818f0e440638095050222d45eb8bdb170e20cc1bc8bab0e1a11b440d8fa724422f64671924926f911b65d58bdb0e1a20cc5c38b71060627e41c5d38717b10de645a860306f2214c5f0838b072a52e2234c8b50c0e0e5c4294379916a180c4298397072a012c7598d6721c610dc83e846d0a1e16a40098d6085030e440638bd717b62e1c42c88330502176c3018bab0e1a13141bc8b710a3a22842348be086f3181c5918b9b170e0c0c990835112b50a065eb8833170e2e6c1c88859018e0de44508be129164d8c43d93bf147a18bc4bc82811f4d0e3e4b28303161a25341d1817315fa080c8c94379970e2e6c1e0839117b621645eb80c7012a214c1a2838f064a206c1c1837914962d6459f8eb305fa410c201895921210e3e1a28b9b170e21645b893cf06064c841cc838f16462d647f88965212114761c89327018e1474759489387820bf482045a186060d44a53437987060de4a5d44e5897a162c2844391818e22c42d0834507220dfc8b0838b072e456c94b8b8716e22d645918bab01a60f1c2724391970e2f5c2d0839106f24cd41928a7115722bdc5cd8a4b16b220cc17e8bd91a5a2f849b1904087232e1c5eb9297018e16841a2809514e22ae457b8b9b16e21014181889307220e645ac8b3f1c9e25940a58bd91a5a2f82449c34512b62c8c2f180d31fe225a44e48bd90baa34b426288931755256e301860717562c8c26290011fe1224e45885b50d8a1af40af8901036e022c04489ad100e20143b787ca8b432e1c06380951162214c6678893251e181c301804d0d36206c35c8bd71f4e0f1c17e88590bb61f345388ab916462eac5f08b3f098a1c540219043221a0d847e1895b12aa128c27289a7125e033c2d086cb18791ae6178825304aa07348eb81f109160a7435c489391623acc69691a5112609a2667c0c7199e025445888530c0e3bcc9478fa705fa206c99a8a7115722bdc5cd8b2317c2102c8204ef391623acc6968c6b234a111422383f8999f031c04a88b110a6181c301929717ae2e6c5b88b23175610141a880d3060613146674c67868e0d2c58d40c7a04a2e1c0638c671f4e0f1c7798a2b25464dca779c85911463e9c4478403111625dc68581170c5a1604a3d4c67a04a206c633495d92ba2c62633caef17922f5c9b88c67012a18fc9dd8a31146e26f469088df1de6204c5ac8b9b14e22ae45ed8af7170e25742ee8b231f7e3d7459f835b1f153d765ed861325ea) (ReplayFast.packedGroup 6 0x404c68592f512f214742758a3d0dca16724d6c2fd146228ac4bb8b0d0a39248631789010b8a3efc13c8c40840f26e44de89771462081a40ac0c717ba207406381c3000e2e3c17e8be725762fec42c83c7125e20544a68a2b12aa25f45f7892117fa21943b0820692432e3c17e8859125e28ac1e3858e8ddb0bac0f48f688b1f22a45c7885910ca1d8476694b5111d026605d8c6501320c62103ca3f171e0f1c42c82fd15922c1c54083090c2621949a48de31aba4bd43238f352026107c143827f1236081a0e1c1c30acb218404f44a5947a3812119c60503561b020e1c0c717ce070c5f78bdd0d961b245c78bfb10b22e8c00392bb012a12942ed85df27222ecc2b28bf50466163c09e80bd0c9237bc7a78a31137a25642e48099078908ce5ee82fd04f21d9416b83c9120228c451989591c1a08cc5a380490dda162c35f851303621f8e258806c8ddb1f8c37287de8b1f2fd45fd83bf05fa2b245838a810b1e2ff43c891811c0a1d8c51f89591325163e5f78bdd17f621641df82fd15922a04309858f0c8e35dc5188a2b12b225944bb8921128e1bb449f8961022e2de48af89ad0a5a3b3431386511e9d26b692e87bb1c71248649a892111991bb648e894702e624fa2c7cbef17f621641df82fd15922c1c54086131326234c474895512b2247c4a188c70ef225dc518893f014221944a0811702e61d8431789611d9a443c5bc8a1b24ba457c9e54565818e2f9c0e18bef17ba1b2c3648bfb171e2e8c1df800705fa2b2495d8b0715021da425389ad17fa51544ac85650c8e19244c9456588164efc70d9288894b031c5f38bef0d961b245c78859000e1a6c56492bb160e2a0430984a517ea159405e86491af637ba2b2c6cb0d9221642c7876505ae0f245188a331456348470689770dda17542e7856513ae1e448c045658ae215943ef49d782f61a044eb89df123623540b9840726111bb637386ed1bb1163e42c83bf05fa2a2432389930b1e25542058c9e951321641df82fd1aee28c451589bd1a4225dc7df88cd123a251c49f8173024205dc2e9458f90b20efc17e899311a623a44aa8959123e250c46389771a3628c449f8173151215b42c744a5818e2f745c78859000e2f9c56492bb160e2a043b484a717fa3f0ca2a89bd12b226b425280bd0c921712252c3bf05fa264c32393bf1f7e45ac3ce867f094926b63b480c7171e4aec00384a717fa102c42c82fd04f2240491389ad276618a4a4a878f00da50e48cd875894cf18142da8ec2932723a447688c7126a248605a831506320d6c0ee44a7914a50b20e1c0c7171e2fec42c8ba3077e0bf495d8b071502184c4978815145625544be8865128237bc0e185470b7e0c5418c835b050e234c476891f126a51340ee41c3818e4aec5c78bfb10b20bf44e789c31242194c40a897d125e28ac4a683bf000e1a6c5f38ac9160e2a043098865128237bc3b08547094e3e745f78c4911a623a44768909123e250c4cb94551326163c26485710ada1be40b990b7038624fa4c9c2fd139e270c6c089928b1f0efc42c88651282151c17e858f02ee1026204930893270bf44e789c3102a25f449789b911c2174c263817309524c242e38409080a3d6a253c0c7171e0efc42c92bb05fa24bc51588650ec225340038be7094e2ff420592f517dd129e5fa83bf10b20bf44978a2b10ca25042a3862f1bde255482a8b2b139e270c4908653102a25f434d8ac9160e2a043098875094e2ecc26294410baa05ec066858f0ae21be40fa9031050e39ac67e8e3108064ea45bc458f8d02275c4ef8c4911aa101c73544a78b6a18147314007818e2e3c5f392bb012a184c600930b17ba001c228858f103a2fd45f78bdd0d961b244078bd115922c1c5408bfb078e18fc43384a7146228d47a789bd13d204f48438fbf118e248c4c98f5d0a7a166c254458f88a22f7440e8bdd17de1da45e88ac9160e2a043098bfb094f18fc1e386cb0d92203c17e8867199e28c45158a35137a34844bb89e9210e3f347df84a1118e233446486e11246264c48e81d51eba14f44cd84a90baa14742c7817324f6342a003c0c717ce2fbc6008bd1171e2b245838a810612184c0038ba314ce2ecc04f887510c218fc60384a717e94c9e0d48488a64b1e4479d530b818e2f445c792bb1f16027a28ec5df0a3941061e890409e971b2c7a543cb87920f2a969c87525a51a76414869ca5130c249445279a27a49e2881c82f22053c6642d8f189f8720cc7e1490d85f624328edc19123b502a618080a8a1fb0f9c87e52fd8f66228444586850d1222340c8807f0e0e0274160875f25a2153c8da4fdd9e563f7278ac5dd1e29412e41b904a9413216c5044a5b90aa296a97ac85d27853d2e41b8f4a92bf21544af43cb90b20f2a64ac5e519291ae645b86b89f9720cc7e5526f9de649ba8ccc13523314b4e94792d2a5ab21d49cf46ef806a1bba078c83701e1380e4178e02933700dc4cd52c190c25192944c2fd266d49e603e9288a2e720bc8b95269903e3de278cc82f1e3103d641780f4809f21d40274fdb8be23f6a7e1c4c91f8508561b98214a4b74dec2345249885650528fdc08925f9476e044925aa2e31d4c8b851619166458202fc27300bd43462ee90d0a23b20dc88e4031861200c20ffc6cb03fd3f7e34394929ad31a347ef4d17886635a266ac8331a2d)) (q (ReplayFast.packedGroup 6 0x3b5c1dd890b0c56100403481610162327a67ec8391242205c660937917b221443b78eb7187e3b5c4444cc1811204cc314862d0a9a3b5c25a865d0772058c8cc8c9f993e14cc00c8276993f14bc1398082988320e44909135113e4694620868f26f1310644f9135111e34b496c844325dd301e303910095d7216442e8bfe950f001c8f149bb84aa094415c82208c3b187462988711e01248600391e48a7f177436586c91016203c1e0863f10ce28c451a89bd1a4227a48438cb70b8a51047f285d30d46028c29f8f24860f2a4c4dd85a0860b177431f8859128228c451a89bd1a4225344f48cb7210e17147f2848f060e0c143f686a5118e067c48180be82f7111427740078c260c24003865f02aa2a0458392bb17ce2e3c17e817b0d0e1a0c3428e3917fa089c42e892117ba2fbc40e8bfb078e257c5fa8791071e01e443c8b7905ca2c141bd8a3f147a083c066824d12b2348451685d303aa4d242df831892bf22dc17487690f4e1ffa490c155000e05ec3428b8f17ce4aec32f89210d921b2c5ee881d17fa2e8c20583bf05fa2b245838a8117f645b48b58daf0a8e192451f8a3d12b228b44bc8e6b132524865fe8f9b174505ee0aa92bb000e30040bd8bdd17a22e3c540865f061220745fd863f269240cc4908a3091c31eec45382e90ed23e94937417b82aa2f445c792bb1f16479c0aa8bdc82b7522485c4155800e05ec0aa81c30d0a1a0c343865f12be2bac40b88131f6a23840ad88190d73203c5ed8bab0bbe380a0adc30902b62064026830917be2eac59183c72882270c66b90430d722cfa470c8b5251e0c2430188e100f226c61ca8e7a92bf205c409880f0d0a4a3c34186870cbe257c53a8afb15c62fac5ce8be905464e848b5916d10fa191c3248a3d145a25e473593ad11e2252c57e495f8cbe1a14947880f12be3ed440c93631756510c43e495f8cbe1a1494786830d0e257c7da93b5147e28f44ac8a2d12f2206436586c91026203c1848bdf26c62e6c57b8ab914e22a1c1e38de31cd6191c4c9495f8c0622c439f8853136220641a2881317be2e6c57b8ab914e2224c4af8a4b12ca2c363778da8936348cc5f08bf30ed22a220aac15515d5269e3a089a682ab070c40b8154933b180c4ce4155800e05ec0aa809e91c3056c39f8b0c82ab216434386830d0a197c0aa88b5251e26c46208c07193e4a3c47085df261a4c945d84c9f9d361cec8c74c07a51e2164603874528222382620c859116a4a3c32f8469180e0e5442985db0c06238617e88e1098a4aa49928bb6980f21641e382fd061201e4660934693632164184815505fa4a3c0ad89b11392510460387350e7e2eaa603cb0d251e50444d889c9103251c2586c6030b6a42f44ecc04b21fd056e45a8469036a0e5c303858f0e822acc88081150226037489e80c905d210c40ad46b98e8208fe1ca86b92179055617e928f061208fc42c89b1125e273c4e48a2b147a510480593990ec2276454481551f692a26458873f0b6a35024eccb951b5e2eda4d6cb9b20aa2c8a0bdc00702f6205c0e1880b135a0c2416a865f13b213ac40c8a8893b320644ec4a899e922f7c9519471078e3a849e049df91660e541788ec90d2e064475249d997be4a8c6678b22935b1a3434789ad11461f2421b888d0f76275e40c8bd8935b197c0e190251f8e0e46405880f0612177431f93bb072240cc5188025124326f469088e39336173a40ac8051ca21ffa3e4c00f0026004440c89f28d0310dc80a458f872e18247e4451d886e13ba0bdcaef02f513be44f948289d7182402487451dfa1a5c0c781851d1d05560aa93b48967003c00980111429129e3b492d0847f2e947cd8bfe82f705ec81242078aaa16ea0bdc17b038720645c3417b90323e2c5e44041898e2382003c0c7012a4aec5f38007038620541038bf5171e184c5ee881d17f60f1c5f786cb0d92203c22882fd15922c1c540830902f62ff4988879100620e3c5bc823f01d201043b08cdf146228ac4ac8c8f1aba404443d841f202623e44648971016a0dc418a4041878e129c0748613160e2a041c78b7906f61e4417e8ac909662ecc2ef870d01ea010451892f510ca378c7ce87631e6901062ef84c5134a36e428e86f703aa07d437082510942010427744b3a21e06d41bd860500921afc75f8d530b52037c055913d22f63e32253c62f0ca224044338f4f05d607a451886e11ed226f4250943c847f0c2495d9311171e2cac66793b30c5e443c9ca8629149e2c143e48e391b3e049c7a7417b97ea2e3c1e3869b15922a0430988751152526c5bc823f01d206d42c78a31134a34846dc84a70d821b0c2ed86050b162ecc262870d28821754278817b01aa233446389d911c61a0400f85711ff1129e32889011e9e4dbc76690e31c7108fe1e382fd160e2a0459593910176452466780d30696363448689550c8e192484184171a361d9482c420797ba2fbc2538bfd0ed222dc5c7881d17f60f1c40782fd15922c1c5408309040e25544ac8c8f14624bd46ae93491bc6100c20d804f2026191c5bc8b4718920dec1788279090633dc244815d00d9081e5ee8bef094e2ff43b488b7171e20745fd83c70d961b2440782fd15922c1c5408309040e026459581b5249a2ecc11f84c50bbe44147e18921221e1b0c31484b30b16045c37081d5135a0c649a480b51192) (ReplayFast.packedGroup 6 0x2f7c00e865f0d061a1c5f093790d722f6426bc43b211a09c46d38d0506860cec1c28abe803b206400e8bd884cb177c5d6401d804e205c40c8bdf1036259c00e84d709b227d4887401d84ca2a0c88387c30c9612ec138878d053a0a7c52392dd22120072541d2cf25b64cd40178e811df227d46d38a8284cb452488387c30c9612ec138878d053a0a7c523910904c9452696792db266a00bc1398ef9120227d46d3937692cf009c40b881917be206c36a802f0ca2240413589f5217a259c9678f4b075a4cdc99c49f5920209ac328864d0c5e27d429689671e961d7251cca390ec24d3c5ec4a3994722d624ecc8b50c0626c423489d885c316bc35991f105c2222403644f7944a01b4927939d13e613dc9bc51379b1a2c8a51ccbdf17c22c8c51c8e24a06b1e2c81a51078c9a149c9ec8fe3226e113283bd10727f24f423e1c44d0d0e04cc83b930b2929192e968934f089a24043438c3e879f2e9c5be8b65165e0f4448643cd950a2ffc5858ba516f62d8c59691490f86178c1e783cd12c6324c32590b2a6b3215443d8a3d145a4ae44a85149974a10448a444f78b52133427b9358a6f72da452f8b1a986330c42568086a5b71a1c9784ec3a59e023499b808515074b6c5178ec30759280650084b315c6402486f8ff301a6178c05d834b00860bec0fe8a82a4b7496c3438a18847f22c43a0823f13f201329b8c3bd26df215443e8d2f12a14d6e34193478d0e4de2891c85522454bde179828d25bf0a5c1d951d3853a07c28bac90125bd45265b1890d165941365be8b651b1a2cba620c76910a1301e637826d04c64b7c04242e185c25122511c8b508d20e5c0da86072202287e3a48249091128661cb81b5180d28561358f4f0eb91ae65b8928f23a6215451f8b5905f6253435c8bd6940f2f7c317864d120247c44b3842d08564de44fac403251e4d3c9ea87610f1e2f844c3c85525ed259e480945d1d024cd2377cc6f221e27cc0138bdf27ee504c74085550ec20ef41ee917517c2181c591904d12b22d6402fc2fb229100be6378625272a30fc99a801100be43cc14d92f8803b4a3c5038a1f1442285400d801d005e27d4511898714321c343c884c508220d1c62086ef12cd4cde297910f12023e4c9aa533593e614bc887864d09762944523949f09b14c96016845ea6174d3c1358f9307714bd617d83470a394bc66e98133259e4f740414dd38112022c6e946d5826610f448589010da94aa6217888ea527022c660527b81760c628c7c06900ce1e32625d18f10f12bfe53c8ac115fe312a938ca7115722bdc625526f8ab61e226e1cb6316f60bec5b18b7b165a0d2c6e1525da3162dc2918c08b011204cc04181b904ee1534836522785ce47ae1078252a3c750bc5f4518f9a5e463a8d5d44b0771466e40387fd057a0bca8c0c63f169a460458b518fa78e219a8c0ca6b207945ee15f82c5076545b6288850f0aa216ea727cb9b16e2393c59f515f80fa485a8acc62d22b218a285ac43b216943ae0f486e0a17b10ec21e9378a0b30a740f95057857a094a81ac3b31e970a7c2004ea5853e316a6dec03b007a0cfa61dcdbd10f5147681a8866804f206c0138c3b1166206441c89211e9614748d28ea526f13d2e4eb88191792009c61d8819102e415c5eb8fa717be18fc2ee928f116629c455c8b7117c23d2c17d88550cd60bc43a08f27224a447a7a5c63f0bba4a3c5388ab915ee2d645b88be1167e0bec42a866b06923f0c7938f6f1c4e387c591879d11f2163ca3892f1139625ac7a55057804e20e4490842906fe0cec19e93f700d201ac3b6942b250e2a44938874113be3e0a61dc81b10322f6440c88391242205c61d8027102e206441c89211ece2f845e4928f08a20e8482c832508520dfc67893f7019a14d482b5059a51e2f5c5b88bdb0cd6215431f87911c4e29c455c8b5905f63c9a82bc63f0bba2154335800d138634846498a2d13ca28fc0a48cb72242219c9c486a51c4e33ac1ed802d056a260262fcc5f0b894056296862a9fff1bac7134ff9887e44ea7e7c0c301b602c2728cd7b00224b647284fa590da01b262dc78d281e316a013c81b004d3e6e8838a189ebb35ec0328e5115c53d6e17f8f249c5b01f489e8e2d21bd3cae42a866b0c7e177481e8fcf146228ac51a89bd1a42323c4f48fbf1fca00346938f1f1e5638ca79ad1eb0ebd3c064858276898f20cc26390ea9d8704b41dd4b0d85f60d1c5868c409d4b1a3c221888e804f206440b802685a70b4c3ee4027804e2d6273dc4431ca130ee61d8e631ca24de46bdcd7b026a3172728c13327ba3942731c44125b2110c00994269ca302243478dd326b5386e220844315b5374e29781b89af71eec13891ab0a5e1d7a61dc68d00ca14b43dc8c390c5a12d4a0783b10eb5009e41c809f004e30ec9478bc917c2215431f8bd717361d1ca458dd3207930ee0138d7b18762f626bdc839124235ec5ec8d8126f130ee61d8ecd1b3f12d4a074d8188821eec8464d7b8d1e33026aecebb1216417c0584d41867a415c1a14c9f90fa21e4201878f1df1310642a82fb08220d1c9184027902e3e9c6208d41193e2f842bf865f251e20e44908bd92902009c09687610c563b5c1da8403013e21547ff92929a83327c41c892117b233f629694252901327e62088171072248467e869725c63aec0c5818f0322)))) (q (q (ReplayFast.packedGroup 6 0x1b5414e93e487d700741f5872f0e4607cc40b8477185a16e4238860d18de51740078f932091183635c8a530a5e2942238cc2d00ce206c40b80891ba64b6c04191990306032c42286070d890fae0f98817003a11dc616847125b610b41f54471940e4b3c36a89f90eea14bc00987b714a10fae00e81f3102e11dc40d8c2d00ce0fac733826b1072374c96d808322de100ca2e862f077a311c40c878f013e11ae8918be087d70fac50386d51e9647821f5c43d25b50ec609a83b118dd07ce00e81f30e520fac51c8015003235b450f808b0f5600bc4ab86ff041a08640e8920b15661134073881b11662014238846b08ca214c1dc91c90c19301e37e8800957f01a476a4a838bba2f4a51cc01d03e61ca450f87ab018e1bfc31684d328b1287e0f9881707d600743948a1e944712d432e827702ca4422098c13116b91b4e2968a2283e7205c0f986d313ad288e3da8c7a8da7007440c8ec50a5a367c31243b1a91e37aa0f9c3eb076207cc216842b002107ce40b801d14461c8c39883b11472006400e881b0da64f940f9806b096a368a51cc01d14461c8c39883b1102e007440d86d300224f9482c904894470fac40b801d143f281c21686d3903633021d8c3eb003a1b4c216842b140e0ec498b46d3803a287c3918bd9076300743978723102e0fac5118133026a0ec4369910f1b3e310a511c01d0e5e1c8c40b83eb0c5a18a42a6852f1b3e197496881632332020c3694a1f902e0fac00e8a0710364a4a503c2e100fe31d43804a0182c646ac8cc474185921f1a1f5c3eb102e4b3c00e87290e82022c04687ab005e031c4ab86ff09a615dc043820d03a23a441dd812d140222cc8f890f50ff9280639492f71cc2206c7a547c19cce4abc5e98ba516f631342e74741803a1ca43a08a011166205c967801d0e521f044fc8967096a48c41708013099e0ba43d688148e8300743948741140335b494d80108e83205c967801d0e521f044fc89670e8212740dc862d0f5a04b4380865d0572156c2a9880093f300f401f870492cf1894314813305c2127401f47c1a59e1b543d08eb714a604b46524741902e12d400e87290e0a1bfc3d68da704ee04cc40d8ed7076d0fae00e87c10e8220641f547c389a630ba3a0c9d70f8200743a08817259e4bc44b38d9f0daa412439787c292cf205c39186d50ee64fda3e0c01d12ce1f044eb49f5a55e2dec5968d8d16c5259e4eb862902661d04637801d221e30fc1ef8e81007a00fc52980850e0a381c39186d28e831d0440c801d12ce0fae1f58bd892cf1d0440c801d0f822f621f5cec507d6367a444cb5905f62dc23e0cc6f0f6a443c77c80868e83206400e881710364b3c66088890e5e1d046cf8ed70daa0ecc98b87c104da43523a0c01d11121cbc8ae812d102e206c66092cf0e824c5c3e08c07099e00fc1d983ad22cd222640b881912ce367c4448bd892cf205c40c874117b11b5696792f12092004c008803f0da922269678819003a4bc482487c380261b4a3e0c7050dfe0b1c3e34741a59e206400e92f1221e1b4c39786d5007e1bbe77c87b700211b5691e928c8da7135494686b98f6e4de235bc701042e07449f691dc8c971c1c94681d127d9187e3358d23237d13de5f087470b9d0b863828da70dfd031e2c0857d0dfd00be38085850e09007600e8819004e1a14450888b018e3acc0178e6282ab4b64977402f8f722f6200ec8391f4e055440c8fa7004e007445a861f005e197c341868709ee180c5b8937905c227644259249077a47c432686c7036a44da27bc81909ee10ac9bc44f790323e9c27b93790da62f6227bcb7126f2288c5918d8d077a0ecc1388bd8805f007401388b51032206c40b802f0c064584a2784f7085a10ac9bc85a90d7a1b143178901036a28e227bd1f122ba4b3c35b83b3026604b43e0878509ed00be00e861f251e206440d80270c962acc017925b17b233f4616876f0d6e21442168a008d6f11dc9fb402f9032007430f8817004e2dc45ec8a07005e10b4377464b803a206440d8817004e08fc325842d17b200be503802e8c97009c00e8819072a4574096864b23e201b4175947e8c9711dc5ec461f804e22d4214837f19e20cec35b861f0d061a1c9d8461f86fe10a401388b50c96187c0da8605289e47c424246b7857e0ae41dd8489036a293a30fc37f0852009c45a8819103645743258e9908d206d430392ed143e045200ec0270c3e197c00e928f1032205c9ad8bdf17c22f64369885108061d8475b936f077a222230fc61f13ad192e8ae8a4f0679187e00e928f1032205c0138cfd185a09ac3b788510eb21e3c5ef8be126f204cc97886290772100c31783bd22451366458874113f1135e3c79122803b2064013801d17b2206434388170d064de440d84d704e21364883864b1fc61ada26cc3b3077604b430f86231e9641da00ec9d71032206c40b8027003a11dc26c87c30c960b2435bc78d053e29448b891aa89b311dc8ae92cf025a478499b8f4b075a4be44f9447780d6193461f401d804e205c40c928f1036409400e8403217a4e54296864d120229449a7878f0ec24d645f0401d804e205c36a801d1032206c8ae812d1d3211dc26c93950a5a193448091e11e964d5226cd37904e242341d98da71d8511de3018745070611dc429833d272a1adc61e8a4e803b205c40c881b004e) (q (ReplayFast.packedGroup 6 0x10dc4614c6b914e4382524cb9516d6292459c4c4da6d22e12625cb9126122e92621c1a91c3130fe1089260985f2fbc5e68dcd175d2b2e2678508953722540c491590c5a127437f43798f7a0de251cc7a918d5288e7bf8082943f1a343478012942f0f4497a49f9a2be369c82b49df865e334491f47c78ec248d23e1c68d19d11f063db90e68dab1ed49ea464b84260e0c1e7cfad1cd90f365a78b7f16ce447458c41b98f6e1d7a0aac1b902aa1a3c221929a82ab06e400e81550d1a0f34397864b079e003c220941c8c97006400884d50f7e3bba1e7c1b902aa00741e687230d1a0f3c32546b79612285a1e6c1b902aa1a3400e86b7079a003c22086d48d6f004496c87bf0d6d0f3640c83cc8ddf11048f943cd83720554346801d079a0f3e6bd8bd8879b004c4fc42638f7e021426786fe82ab05540dc801d07620f3413183cf0022211467443cf803a1c8c0aa83cd003a06e41d883cf0c97004c2e0d22301390f3e0dc801d0f7a021c3e18e2b21890f3600e81b90762005409a8c6f001e18b43de852d0a3e38ac51143b18882458a131c81904c600441d8801c84c706e400e89f904c6281c8b1801284c71ef426986fe82ab06e400e92fd11421a147598ce9088205520dcc1b9079a1a1c00e83cf0e52098c4ef8191026602248c4864b0f424f742e0464b803a098c1e783cd011206e4343813303221ca44ef91890c96399c40d83eb102e197c95086b30d6e3aec1dd878f077a074438284d50b1e413462589f48d670224235464b8e52006410e87010f4211aa23bcd6d00210f36131801d079e1ca445981b907d61a5c1f5847700220f3223bc7ad05d2357c50986b328910f3e0dc83cf032204cc00e8263030a022423b87311216211442593d288ef20640dc83cf04c646247338477102e1a1c045865f0c961f0425e84d5093a3ec431784b5281e1d5c3c786ee8f8306e41e786870c963d2413191891cce0644099847727ba007440b818f0cbe1bfc3c787c1010634140588ebb0eaa02cc1de8fb10c5e287c37d8bd517f21f1c5db4a1f97ee2ed45e987c78b8a341c6e047c18a5e127c25d8fb08c9706e41e782632312399c0c8813308ee4f7400e8817186e1a1c0c7865f0c96020c0588ebb27ee242c0598161077a149c62d80cb1f621d5c275862f1ac2154c3c79097097a1f0437d92a51a391f065418d1c8df721546ea88788ddf3d243778bdf10aa3802377cbd517f232545db44bb8aae12ea325c4770a5e06e41e7801d04c606447d884cf093e155c9fb447783720f3c0c881330112098c00e846b0112022c3e3801908ee3e4435b4471851a09da1e7c9d7102e06e400e83cf08e21c8c32586ef0da60042377c01d0372098c4eb8817079e11c4391864b26f2205c391864b0e624f9c2bf85871d8a521c10e875f1536316c214837f075e5062238c3eb0d2d0f3e00e88170d060f3c391864b26f10f3e3418a0705c21bbc34183cf0799098e0dc801d04c61ca440b83eb08e200646b680110d0e04cc0c88ebb27ba1bea3c2ca830f811bee40d8ed7157e3682238c01d0372098c39483eb102e206c23887a11eee1834943812d0df61a1c3c24967974a10445bd46fb940e0f3c8ee4471803a06e413191db0e52206c1f58817140e11c44fc800f0dab0b0c68244718e520fac50380130d2e1eb416182bd1162206481a87fe87d7160c2c386fe84c7205c0dc83eb1032098c099819127ba2f62131c01d0372098c1f588190022192c5ec43eb803a206c13181b907d61c8c4b384710c964de409986d5010614bc7d88d9f0eae04dc37d8a4692cf00741f5872304c606e423893470c9741243db82710ebe188c75291aa88e3007423883eb87d6098c0dc86970c960fac00e881b037204cc3c2c1910daa27e42978fb11dae0ed236ac18f0322357235cd2b910cd192e1f581b925c6007413181b9262e04cc0c8846b9e020eea1f5c01d04c606e434382e1140e0f344eb83cf8f6e09c43af8d050a5e00fa1e6c687283e003c4fc42bd857a0ae438042c3857e0b0c3804263902e00740dc85870b063cdc13183b18da62f62131c01d103606e42c185871e6e1bfc2bf8683011a022c1318ec514a2367c2ac90a90f862b2a131c683011a022c3c281370f862b2c85484b51dae09dc88441f388d222d430185111362012a0dcc1f3003a06e44eb852d0f6a525a0dcc1f3003a0fac394864b037200646b68011026645620dcc01d03e60fac32588b10e520ec44fc896722ea19340dc91f105de098c009842d1ab639f20dcc1f3003a0fac394864b076227e48ba83cd04c606e424e83ce84c71ca40448263140e0eca1e7c3cd003a0fac39481f30c960ec44b3862f102e206c30986ff05c21c143c787ad0266206434d83b5080610f410e8e6709b211ac1e792b922450f3600e83eb0e5207cc32583b112ce18bc4fc9175102e206c458869b0c260ef414b8f930ffe1e3c3d68013037204cc24e915d0e0a100c21e821d1cce13641e69123079d192e3d08c2d0c1b09ac3b7875888ef006400a8089085a1f1c32544718e462f621f5c3eb13ad11ae5ff8b7b174a10441e643eb83e600741f5846b0e5e205c2388c2d108a21248e8818300224f9414e904888e34bc4377446b87d609cc0f98817003a20e46168067103211c42018a07087a04cc31483b90c5e0ef4623878f013e399c2354471a5e2) (ReplayFast.packedGroup 6 0x2ddc5a292d712820c0c1a78d351461098e1e0801d07221eec151861d0c7e25045188a35146e26f469089e911be421c9c48f1f1b821a8c35284a11492162c2c99097033e1cbc25e82630b9e174405088371a0b00cc719461d96de2cf418184050c3a451a471cb85154a2b945c68b7f2746399447184bd0b9e270c6908c93145a27947ab8d0491c73cdc5c348e18596056c00e839105ce42ec44b88a309de35ec32f8bf7174a2e445bd8b49106e101447084bd0b9e272c46f8f3f1f4d2386173801d2176225c3dd8f3717bd1876a3c898a87231cc43e042e7803a1eec347868d058a0b045038b090ebe1cbc8b2415b82b60b2c3dd88e114ae35ec1c889212576300432f8d6b05ce18fc67c8c051042304c3118de71f1640cc51889bd1a4232dc47142e7859630040ad82e7072235ec49088e11ad61eec52b861c9ad71eec52b8d01979630545e748e1859635ec1c8892102b60b9c21b8c010f761a3c68088a705d21fa44708a130ffe05741a291369a0333e465391c7180a0d34635c8211825188e5c68dc5171118765fb8dc517d10e46165815b05ce114460087bb1af60a8c32f8c6b07222b245838bd117ea2fec31f8623064a406c25e861d146228d44de8d2113d217142e886a30d4a028c0b680eb0b2638ca62dcde723c9188e6bd8b8f10b218fc56482a30cbe4a445bc86231386278c2e98a930d461a9406b85931c5205240a390848c4735ec516861d9a024d221c8c2cb18021eec1c8821b1fc50e46165815b18d60b9c60087bb0d1e1a3467c8ca70e120d1417087c105861c047858ef50eb21d7c10b852f0c4600fc41080c3239e316a173c89d0d01056e60082cb1af61a3c346865f0c3a4aec490815b1ad61fa46d08b9916fe2e945ce82e716a20e447c54da19802187495d815b0cbe1a3434782cb1af624846b587e91a9e11141928da11d4233e465387110e260d7c7a08ed516a53d06030925b250e14fc9464ea1970a30d470ccb8710422d3a6d0cc011796478c9c18a311b6e35244de8d21164a2d6c2e28229194e493c1bb9215016603349014d4f9a9e2e645b48b9d20f22d44173ccf9194e1c4c76a834505cd353e6d08e191a9e33e465387130dce0d7c604928d1da9353e2e78cf9194e01844e187110e260d4c51692cd1a9e4a1a70ccd3d16e5368669e8b669ad73004461902b1b4233e43858b03158a29f45e78ba1171a2ddc96b8bf70a7e0d4c18188592095353ea0b89409a0b32dc5c28b8d17224e8c3f690871e3e1a8c8268ef7247a1d94960415b8596056c30e8d05103a3012682c2cb1af618747438920981f05b4719461d98020b2c3dd8d7b0d1e1a3432f861d02b6303c5e88ba3171e2fec31f8941145638646a7821b1a0a1c02607c2cb16221eec67c8ca70e125004380821b181d30be1b48ca68c3b0b2c6008d7b0d1e1a3432f861d118640ac85d9291058a281c9688b090e121d8425e8cf917462e3c5fd85cf07823a84960461d9ad62fd41658ba318021eec3468f412056086c383861d185e2f727a0cd7b171e1eec32f8b791c3226247a09293168d3d066bd8f41171d4a4e1089175a4c22f727a0c4051e7e508a70ccd1b0ef24a445bc85cf080a12f4584936b03ea3d045a34d6b8596300467c87090f82207c54d4c2f8ee233949fc84d4859745d4165801d11464382165cbef059630048ba8437185e42e43d888a705d21fa450987ff1c320576241848923e20fbc14f815d07fd30be1658bed179a37145f142cb85962fba131c7bf1ad6098a165d1750f7e300421b8c2f13da38ec1a291990596339410d82111e150b2e3848b591e122cfc1728211059530be8ba8c6b185e2fb2173cb9b166e0b9c0f58255049a01241078cfca51b27b4030835324b64a1c1828b35163242f45b3528796922cb485e8b7aa4b72cf459090bd16dd493e5ce806106a60da45928b73217a2d0291ec63f0fda3c7c47a83d311d148c631f93baa4471c445d751f397961c445d451db99f247466ea8bd6a3932cfc5d5871d1a9945d64eb91749a6b20dc4b28d21065a34d42e751bf8bba2e128bad175233320845ec517598022d745f78d49173d459e67c915f9cc22eb438b8be4a2bb2f2ca208ba8a29302240468a071d1144de6018ca6a23b229c4455107a20e2d62884c2130e05441e6898b22a1cf110c44a50d5a3d249f26a7c21b1a9d42f61c08049244d0b2e1268a250595393e17394069c7f393c5c3436797b62f245918b3f1c7e0d9c5cd4a1b99f2286a855c08b0a5a453a64acc95112942a66088c0916c112369bf848d162941de0f4824ca0b30e4c7694d6d9ada2e2282bc34d16e5065e0cb8ef6a09b150c29e86a2a06b133c24f4fe380561c027c8c4370f7622427bfce7b1c71010636480409e03398467c4eef8e2e33e276ac8211ba93b0ea2b8ca69d670f2485591a09b432b8c6d0902b16e53a961bb833c9cfb30545f64e618e161c445d84e19868a329a703c2ed03ce09526d5c58b1b5538060f2833c9bd730d45d24dd58e222eaa6e9cc0519f1368e1768255053a20026d0cd3d173936366048ca69adb2d6c1e38be89abb12149cb84889ab710e404e4d058f66341429784d5161201fc15f90bb0fe21d62682c1b9158e0b0485d4cfda402329a668c7171755330644a8379140d2a6e7868ca68da3022c54d42a185d6120411c82a0826f1b4409b4c959116))) (q (q (ReplayFast.packedGroup 6 0x41e4410919e879730040dd809d0d1a056c10d8c4f10e234048e3887120f231ac67c43c98792141c1e54d5b982a2fda627ce890f66356a61ccd3d16f51a366008a1f013b06ec10d815b013a1b4c61c843510e21a3261cc15b043606ec04e861d27b621be44a909d111d027610d886f28ce06ec04e886f1802056c6e98871914e4e32437cc01190d027630e83f90376300410d815b1d121ecc04e888b0872465c8a8818311861fc47bb870109aa2e6c6c68ca719fa0d143f4820d295a3a523f8c7b30e561cb43f884d50eb22c24368c1d1043918760dd861d0f72056c2968fe71115187640e81bb0c3a056c10d86d10da73a243d984470139187640e81bb0c3a1ecc0ad86d1a90a1a3230ec61d02b6528c10d83f90892222c437916e87f306ec10d815b0da20fe461c8f7e87f30fe471c84431f06439a368c1bb0436056c36888710da530e63dc852d187218b425a812d1f4921c6192843f00ca4bc471646d38da206ec0ad86d30f7235a471b46d38da6110c217821b1802437c69e8e1a8e9b21b432e46d38da2056c96781bb25e2086c1348f5d00ca225400980110fde1e8c6e2801a87f31ee41fc888a8da320740ad81bb1802521410d82691ba50fe62968c39260e21c4135875a84d33a243d984431116027429686d3290e3cd20ddcbef0376300410d815b0da20fe421a8d55112a229c3e2858104d2329c1a28e0084d306ec1fc86d102b635544538435112a527413492cf0e9a086c3e28c011ba62f8c67c8c151cc21c4c618820b16891d3621a90af1b390fe6368815b0e9a02540dd8c01043614fc6278bcd16ea41e41fc4cc19ed207341104c4f97c6229c6538cf9068a47a41788dd516e2355c1ac9379164610e4993453f97da300429f474d82b606ec217874d24a62fb23a6cc010da214fe3a688210f9a329c67c853f238d1d363e68dd28da306ec0ad82f917da06ec3688c0119f21c646c38b428da3300413481bb189e3a948cc815b05f22f3431f9341146226f46908ca719f21c247508f0b0436056c70485030e9a3304368474d9e160d1431f8829210e41a425080b31daa52949bf874c9dab0be40d480491d2a03342ea84bd21e21432368c6d112ad3a960ad81bb05f209a471b87bd02b610bc10d929b265d3a865bb834d16bd394e1a689ec8d6f04841d342f98f5244720ddcbef189e1adc0ad82f91cca09a4600821b194e33e41a28ea11d4a3b540dd806110422e6a0ddc8210116056c04a8829180a394c8f48dd525462c8ca4887af146216ac02489c3137a06ea76acea510422f5a0ddd0690b8602cc25081ba9d43300475088211d4b329c5cf835f16b93a866008ca7068a33e46028ea1265e441c2238d969d432e7c03093791646111c6b54d35973a2b8c03084471ad62c9217cc2691cca300410d815b00560be43d48d351b42208454d4d358f52329c6778b9b06d22cfa17cc8c319d20be44474c4f84d22fc235bce65064a09a410d815b216210fc44788c30f5e34d21fcc82116b909a610d815b0d6e2274750826917da222c4478439189e0fe2134cc0104d2056c35b881d0f9a30147508cf912413a8644e92a89d0f0a3c13b4e65a95627b2334c4c90cd109a610d815b0d6e22744478ce904d1390622392c324964bea35bcbef0d6e2e7a16ecc1d0426368492282dc9b43084c93046b798320d7c35b4d6b81be3a92334c6690b9d353e9908b708da31ccc3684d35a53638b2668c7170e322ce2660c7bd265d2ade5ed8ab7167d326e5ed8cd117b9086e10d801d02b6055404487bf22c6222c2228437108a330264ac5f317093246516897907824862557cc1517c51ade40f8b5c8a7f0d34609421b843614fc4908d7b17dd14fe600815b0d6e14fc3d88ee12952287e6538821181114fe0ad853f155e287a524c82116c51ade10d815b1492025495d853f18021adc3d88ee12952353c5ef8b8717922dc45cd885907820d4c202869c990f329c62dcb71181b0d4c5cd4aaf8f763252524c15b088229243d88894949335ec50fc21b1d0e2f8c3858bec931f2f2c3858bce91c707a4036466d8cda41ea3f4c353181914fe0ad853f103a1fa2470c8e1131e0d0a3f4c21b0fd21a3449048e1867652841a147e99af62fbc40e86b784361a366008dd28c3b056c44a453f8f6230aa277d0cf24bd086e3df815b22c60b1404483b1043613bc29f45c19d2a2d1a29fc08d0f7e0b148fa8bdc89df02340449473140d086e00b821b0e0d098e67c8bdc843712748a7415b8d1a1a3c0ad8a1f00fa003c008803f04361adc00e421b8d1e1a340ad8011143e003c3f7865f1c82086c57182631fc213bc86f8e2d13de0c1456d8215086a40249f78d46860b20a429f8c35060913be57185dd0022003c03e82cb15b6371400d87e926f233e46538713069a3fcc80482f119210b9e3d18aae8597177469e426382b61a343478e410fde44f403e8263103e402461a8c8715b50a8e8048c9b1fe5098e346868f0bba437c40f8c7d2011086e0ad8a1f0d1e1a3400780110b81056e1658d7b0f76056c00e82e709de42ec45188970722086c13191bf150617745cc861d179d086e00e82e721761eec10d88450e01098e470865f05460b2c6bd87bb02b6007417384ef2176228c44b88e31072098c5cc8b690c7e20dc52484bd0b9e270c5168c5a94933cdc5cd4263803a0e443dd8263278a) (ReplayFast.packedGroup 6 0x2340448a52985f206c17888211843301471d8bdc97db00ec563c0e7152f07841058250950f0fec2ac91b9100e301494e4a5389b6005c07348e1831a113a44dc0db03523a52438ce6d04263eb2437c57b0b0e1b123e1c3091f4d1b4e6ef85d28d0b0efc486464b87a20b6484a845c8b830f44208903d029628dc4ac896511be0c4c8478da88a0f0d741e88637137d0de6417835d08223164134c965029502765b38cdf169902565f98007800e206404e8007003a019697e8bd8800f0274342850700ca02543dc88e12122276c44588a504d2001c5638b6084d3141c032809511c22e3c04e87b921222fec342808d111622a45d18c21146e237c44a808b089222945fa84030b8236845a38f3f276d02560328095013a1a142838e1d1116223c3dd8e3908862a1a04ac065013a226c13485070d0a02543698a8683770d445954095813a019444d8269150e019404e889b04d22e3c4548ba317f622945fa8b790a0e0c0c20287b310de262c8a38b4712c602543428e891ec6465c71c92910b422cac0dd870103ea08348698a531f9e2d820ddc0650e4e2f7204ac065013a226c1348b8f16f20c0c4548ba3080a2fec4528bf50a0e1a1404487bb112a21bc03f82bb12c6262c8a38b4706f202545bc8b8f1746001c2d08b61165606ec0f58bdc86f3019404e889b04d22e3c4548ba317f622945fa8507060610143dd886f1316451c5a38685112a022403f917484d301942838d7b1efd0196283809d0d0a019480b850700ca09a404e868506f250b404e86851f22438c50f43798a0e0194134864b013a1a14815837911161e8c50f464b813a1a1470e942d0c951dbe3b78a970ffd192e5f2864b16ed09a62838065013a1a1470e8bed10e21f0c34090e304d121c6815887097db114404e86851c3a1f0c815837904d31a3c57140658a0e027445288a9113609a4045808d11c201942248bed1742178461789ed19f20d7c6028c4f90422d7a617c09d0d0a02343dc85c11b4230bc5a24bed8d1e2fb2610cc212221308e2d48e8a90df21644374c218ec23b325f6c50704d2027445288a911362fb42838269013a1a1445487b913b6226c45289ed158e515a5f6c08d11c2022c04e86850f72019422485c11b4247bc6688e3a958f20849ea4aaf982a2fa2470c52d0f7202743428c7b185a18b4a18945884d3027445488a50a0e1a14134877f11c22e847208a1f13da0d7c1b58b5f1ad62ca250fc0131841238604e850704d222a434788e0854744f403e82a292bb208456e48e1813a1a143bf86d313da34d4a2b477f8f7652a2369ce89088a1b4a134c09d11522294134877f013a22a43e1c7c311971a3c5b947c39a7e1a3c5ce47bf8d1e2fa2134c09d114a22a4134877f96ee34fc5d04269813a22a41348b6911521dfc4f64269813a141c454889b114a09a43428d3f1ab20d1490094011c763a2438487172292281c5ca9151030618147694269813a1a146bd82691ca239ec009800f15c6006c385932282d705ac09f901c8a0f2fbc2f087bf0a0e1f0c5f191a51cf9141e3df8507013a4cbc1bc90e31cc921c604e868529360de456d486f813a1a1464847f1887e223a3dfc09d114a2fb42f08aaf013a22a45cf8bd90bc234f45ba89ed23fe0da416e8b428f632cdc1b68b1a8eff0d4c60486d590422dc234ec7631195141e04e86850a0e1b5434e8bee8dab1114447469d813a1a1434e8bed1dc2399234ec09d0d0a141c30e8be30d1f178460a461d8f7e222a18dc2ff03ba0c6a283c09d1152141c30e868f0d3a1b540038b608dab2e7c7118b5c8d3b027434294a9058e1114044808d11c11a3e04e86850c3a52a41638d9d0d1b0d144f68bee8c3b18745f7464b8bc2308a30ec09d114a22a428385e1143e301471d4507813a22a434287bf295239945f743cb835251aa1bcc68f1c89056e3d88ee6813b027440c815a84372e144ae8b4e82b702740aa821b02b600742838e890f66222c45183cb147217047b183790e5e1c0431484b51b3e2be43ac45c18da614b476290f50da90de604e815b003a141c3d9888b02aa3a248cb837909aa211437f450793ae02721bcc155003a1f0c451837888df1cc432543f98e5e255a1e5c81701390d3e3bf8800860b1c8437f41bb871a093204ec15b180206ec1fc809d17a224845c78e890f66222c201834f011614b47629487060a1d7c3b090f515f246dc3808707002a1c24268860b0aca2fec461878d240a436431f885908de11d40738ab310c620840899294869f06ec1fc815b013a2484744919708061ecc4458b8f17a2300410d8e390da6313c0c6818325222de45d183030aca2fec46194790c7e1fc44b189410e021bfc2d08a3103ea135459589bd1c9a17141a2834f01661702182c52d18f2521c5638af90e0102760ad81bb07f202743dc80650a5a521c3af91b7002a42aa04ec61d07f206ec10d815b013a0f2c3698305086a21c460085071ab63404311869d104218fc6008cf9182a304c667868d16511a769d883451a8d1a361be8e548a0f2fa49c18b8915c62f9442c8ca719f238241a28719175a2d044108d6d16b6219c6678a31164a26f406f81a90b8a0f060598e94860b056c10d81bb07961b4c30e83f910de100c8cb92c3088e3f844f7800f0fde2b8c56d885907820c1434e83451b790f2e10d868d013a0f2c21c87ef21be)) (q (ReplayFast.packedGroup 6 0x3a540d480f9046e041418f819511ae316441085db1962120c0f388b9058e4b8c07385b1100212743b0876d0ab618949508f0517be44544318a3513d21a945e4431f804e18140578cf503ce023416382c50d262252082c0db016603e411b80af07263a5446b8c591042009c30485db08ce11fc65881e7058e284c6b440f9815e0e4c74a832308f63da206dc821015e01241c980db032a042c06180270c12176c07c84bd1ad2235c1c982f10e8620940738f690032495a07cc0db032a009c30492bb0c0a176c05780f9000e33d4190810505e230145e48bdf19f218fc18f8bc286431c245e48cf91786315c18fc6611a39041619081e681f3181430485db0209036e01386050c12176c05780f9097a13fc27c882101b60bc40828cf5114e391c0f34105a5762f2427b89c319264f242e240f99042009c4ea81050186235c38180f9011a181430485db015e0e4c024853f0aa2094c0f38f69039a33d418f80e71172366a4eac8d70e0603e404680270c0a18242ed80af072601244108c591d2a14fc2a8806b0b46094c0f38f690a1a32c480c81cd19ea11d454348d7815e0e4c06281af1d291c0e41080af00920e4c0d4810b0112009c30286090bb614fc2a88f6903ce0c7c2198c428aa30bc406dcc0501b5079e1c980491982094a07cc0270c0a18242ed80af0726012407c80c3001e208462c82e5160a079c29fc743044e235a0f3c00f0d26094c6d382bf03ce16c440085590a19079e46b84ef17ba14fc87a875a81f301241c980270c1203e40f38227064201f468f9378864302bc024839302160b94648831f1ed1079e01386050c12176c0f3873d0e86235a0f3c04907261c0c01386050c12176c073882111ad039e1c980491c0e039c03640f980920e4c38180270c0a18242ed81051042316407c88d70e86039a07cc6050d261824024822701ce13bc4f984ab0c4a154c28640e78726012417885b1104a1434255803c804f02bc1c980490222354c19090590166065440f81e701ce275407c8027044e15424eac0e703ce02bc82c81a900920e4c39988210422004c7d940f981f2154687f850f22da1544703806c81f31cf43a1874514a5039e05780490726044406180e720b206a40f38703103e065405983211aa600fc267849d158e03e43a289d481f302bc82c80490726044406181e703521c0c01f84cf00262c1407c4ac7804e089c31290e921fd079e61080e7009202bc1908d53158e009c11381e705d601b42d1851f26c2144a0f3cc21015e01246a983930222009c11380c30642094c7b481cd007a079c266926d00d9308619080490e66134428885a300da2fb60f382eb1ed12b1e1848fa7103e02bc82c819500920e4c08880c30166354c4ea8ac71042294a563c39300920bc42d582531ed214440e684cd0079294e60088d79792301446b49d598021c2439e8bc911af33e46008bc318ae03ec33088d681cf02bc0248d5313aa039c77e49d5815e41640d480491aa61a4a381c1e113aa0042349c693000e1a5a190c393018a06bc75f424b849601b2073c7450e7a039a113c007044d02be05787450e7a51f207dcd350b89039e38480db979238d45ee40af81b602bc02480e70116208407d80191f8103ee057839301ce06a475f80db01be012407cc3211375039e06d80af072601240738c6b1042206c07c913d099a2fb400a80dd0442094c1788c2081f302bc63580db072601241728f6904a607841078a5281cf036c05783930092030c06280f9158e02ac07d850f099a44f407382e523d503ee05584ab07de01b41758cd081b702bc1c980490e66084406d913d09a231ac28880c30af633bc07340db8e660e4c024926b015e036c0c681a901063afc26780c50a22143c2a883ef257e01b2057c393009230bc399926b015e022c6de8ddf07dd02be0248393185e1ccc108870301f604043028609227a134405783ef1c0235ec1914e0187de1ccc108913d09a220846b880e7002e207c25c848b0a1a16ac45c40af985e1ccc02480af1ad9084610882e504a5377e06d8083099e49b26dec0fb185e1ccc1c9804924d604041918c91227a036c0c680830902133c6bdc2370e0935b62688d598b461432057c0fb185e208438187330726012493581010c0a182425584f50aae00ec44d80af103e35641918c91227a00bc37f82370f564caa6acc3fb25ce176c1de83dd019a18ac6ac4703985e03ec30286090bb603341c980071b0e4a443818323077a0fcc1ee88211ab335645ef47038c1230bc3998d8725220e4c024926b0c0a176c0f58d6d077a0fcc1ee8d7b05ca08dc3814d7b800e1ccc0668253042235ec21c818f1d122fc46accd59146234845dd8057179135ee90389569adb30bc3998393009249ac0808c910e0608dc2458481110a10e44ab47038e0644f406d90e5010535a660282629ab71c241314d59a22a4dca617c8210c123084080839300920bc43a188251ed2073466883ef03c207ac3048d59007612ac61080490e8616c4617850c9ab307ac30483930092037461087430b6230bc0f081eb0a1a156461082f11002094c16382209a6b44543188bc499a33244129848106720882648c08d01120b94129807f090131ae1c980491d7e144428781af0aa231661f7926300d930be1c98049185e094c7b481cd14a63b8c06e820f227a13345f64a538442) (ReplayFast.packedGroup 6 0x27c6302804913e138061188c81151537965d38007172d377e22284472212003a6decaf90ebd36d658d882106ca2d426bdc0071af61d643ab91b700d646d26bdc0070ee61dd48da91b70ebd35c60198035225a2a826b4c879056a21f26afc637080605d42428619077a274c51a90a49ab71ca4398807899870e4c6614d598bce1a9269ad0e311421a0468fc00f0d12405a668c8b510a53306223800e9963259471f4ca3a60a22342c3888e91030234226487f9102202443f4c97809244ba641d04d0b8531d60218f6a98d70a6417b4ae3851a093a510cf8f143f38a435249f38c62325a4f8c5b50e86144200dc2f10e8639e2007c7c91c72003c00d49c59392174a46ec82f151619d47a344b390b619d47014379937a383a147c2fb06f1085633088dc807f180c4e2403988220d1c17d828e801f0044007801313e2177c25980390e7627ca01cc9f10022004c0078039007e176c2ef82150965271639f89c493e3178471c421590323eca00dcca7003631ac56d401b99f21c241a280130022003c01c807d00362b8c60a8713143e328c4f8401b8e120d140098011001e00e489e807d042a27c493a82510036431c804834d1972288210ac0130022003c7848357201208545104c6b802600440078ca71a7a0da41af82a31441314e6be861690571dd44154c2f82ca196a610c63f17fd301e86d8b9106062dea5f6c769177d2c168e68efa958f47143824a87947e220a0dbc6bd0d8a057c0db4a538b0a14424d8c8b50c0626c224dcf9302ca155c24d90cd00d9286e9fc8f9a93ab001c5b68b9717822efc3d18a5691af2bc40038b0e913728b46498857214a218c6f285c28fdf19ac3308b7d000e2db23f1c8550bca19ac70143cd95c229845508b1716d22d342f1889301760f34850815516d91dde1de86fa8e830a845914703a3be44f22a8c57f01f114fea0b8b7a8a47126480344ff8c6e2efa255c403076611fa23ac4d52416023423a447f9f4243249b343339e064cfc199447b96da10445cb44758f5648b2239c63717490c8615e8d5e863f242c82f83b4862f36d49b3887a8543034c41b85e900ad0a7688a8bc50c622f4a147c3d1208d098e063853281f3063c349400391aa267c2e985cf1c66000c26540db8dda1f8a01ec0490726084406d85db0c0a00f206dc51126a2133c90f403d81f201241c98211004e036c073807d035200f41758f690536122a01ec02701b607c47b4846500920e4c10880e700fa10b413a818d0352042c0598189032210e407c8e9b042602bc131803d02c6133c37f84ef0a1a1e3c31384a11e0a100c9488c83051d098e059818903224a44201806d0192005c13186ff097a208c3bb829d1e0a314c8b7429da5d22fcc7be92b684c74a443c786fd09de14342ac8d6110e6189c5e48f05051e324c07d40e784a6094417581f081b7036c21c8a0681b71bb411b804903c203e474d839304224b9c14e91dd0352063421681910312020c08580e701b602cc036881d09621b842868f4f097a4564782826302090a7637682370092078407c8e9b015e0e4c108829d0a1a1284258806d007a0944073881d085a502c7f087ef143e48cc31f90870cd6384201ec07d01b600f214ec2370726012437e8c7504a6094421682eb01cd08de6778c1d086631d2073c1d501f23a6c973804903c2100c05783930422009c8ad844f0352063408580b301060304036881d07fe122c11b86db029a49843c787412372149c782828f1926335c0738317069a03ec5b7428f947a22045fe9303194d098e64980fb179903e6057804907260844013847308ea35c41298f6900fa4d440c6842d087206440c485db0c1218140858af5117203e440e81f083c3133c09dc4ad0a1903e605981d500d6019c0f480c9002e470c28684bd0dfa1ddc2998e6722b618b40a68f0501f204164e185ce81f3324c66b83172602039e62b85c4815f01241c98211004e0bc493a8f6900fa06a40578067053a0a3c14d81e90542122c9a8818d021603248e180e70dfa13e46d140e78a1a1fac77440af8092009c178839324ea3da410680af035235c4108806d03e2036c92b84cf095a143407383cb091606340b0810a81cf1fac93240db8726030444d40af80d201ac2d881f109621e1c603850c804f0e4c02480af11ae036c399821124d603e4036802705e249d47b4810500fa06a408580c301ce133c92b41058b6235b43d585591001009e02480db0e660e4c10880270186226c00784d110421bfc3da8bd8804f235c07c806d01b60e4c024873324d604144108027099e27ca082c4b1095627ca013c0db07260124399926b104227cc013804901b61ccc302882109de40d207cc0db0e662fb206dc81f004e182495d88d70c0a176c05783930092036c059882118b23a540ca81a901f2356c0f082f1104a041418f80b117be098c09d8cf122f6079a131c5b1002e04d449082630cbe431428684db0a46161487a880084c733e45e48bd717c24a8c35289e513c234846478fff09ed078641080270c1230142ed826281f3208401386090bb6356c057839301b602cc74a81a911ae31640248821004e18242ed80f903c20c8412982f105ca301450d84678956119c0094321815e0e4c06d80b31d2a06a446b8c59009200f4255832100fe119e2668d58864300f401386090c0a02bc1c980db0166)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd945898f0d1e160d14414800705aa2cd42148a7707ea001c7858f0d10522cc416a8b350852037444e83af247204b434b846516850ebe44e83f5167a001c5a58f0d10520b5459a866b0bce03741de83e123e20f8c5a48425075e25445158a35191e27a467c8e270d521c243c7858b0ade1a5e3c38b3e8adf200423e87fc875f0ebc2938b42875f1d8400386250c563ec434b8587075e1d6c5a1442590522cc41b2834d07ea2cf40038b4b1e1a0b5459a85e707c62d248f8889d06be2b6454c8425147a28b41de8007169625443b08b430a4e4fd2212c8550cd6389c6758d69005a10944c2892b00f606842b78f7d029122761fa8b3d000e2d2c7858f0d10522cc416a8b3506ca19ac2f380dd069a2b6454c862f113a2d2442a8981077a219c5188a2b146a26f46908c8f198e27a47df85d31ad2303c35249819e1a0fd4414800705aa2cd478584290526037444e8b3d10720ecc51789810aae38d438486e1104526067868f0b07ea20a400382d5166a10a49fb8b428527156c7c98292913b22b493944659d024fe49f740dd87ea2cf41a28f0b1e1a2cc41b28b13113a001c414846505aa2cd42f38b45182a2d0425b8ee320320cec00780dd0432373459c8c31167d227659e8b3b0cc2179c4148b3108ca260452c8b49113a0b5459a83e31c01227644e8ded1dc6391683d888c9c03277432c900114ef037419e4a599462279431988570d4a219c6f38195077a196459a49818bce20a469086f59e66015a1fac82916623c341a28f0b06ca0d341fa88b711522d2c03c8b3508ca2c4c0da865907be47c41f08ee320320cec06e86f502722d0c48093950676003c6d3908c8deb0eec0e882bf043e11ac9f7800f245e134c29085a51e0e16242ac8eda8cb312049ff84d7a13e0cea1facb13036a2cc441483f508ca12242428297213e20a419d8465886a10a45a5807916690fd658981b50dea0fd45a4862f215e20a452c800f0b5a1194066865900d6019c177865b0916122400383bd1f26100c5a584d7045d19662f083f51692240459d8659090a0ef40b290a507fe28c46908a8b04522d2c32f87af2161196620184351c022d2a1fac3f50cb1119658981b50dea18bc5988b4908ca12142458403086a10a41778b4b166a24046f38a77167511965a48b13036a42bc52c800f0b5a1bd43178829077a3e4c4c08403086a11945a584d7259126060b28b13036a26042444a5996261bd40da843301be431c242848902ca260614b8a588deb06d48578b311c8a1bd4007843301be1214244829713021814559810b02c2296680c83fe930306d486b91a68deb2d240da8a5915b220a42d686f50d8e1b0c59c85db0cbe1a0c3448b3b169646f431b8e4b13a228c451f86190c2e219c71282311ad214ec0ba89809c9720a44de8d210b863aa42718cf89c8b06d485790c7001e16b4361857f0b0e392c722878121910fd61fa919c9c97392c439846527f543263ab8b42a18f06d42198e450cae16cc8c386c2a15f0ba493b50999aaa438c84c50ab94ae1ebc07c833c8deb06d430286c6838b1b2c4e781c50de92b1e56386fe832f1a940cb86a2a13b22bc43950998d12003a84acf130cd6001c5b24fdb8cc23f6a848cb9917aa38145c2508f83221a4a842c4f32515418e3449062a0f7161c3494f318ec63cc2831c68b001d417e2c1818f001d0f3e109872d079d412e1c092429e73006479c50478f4a1e9c007501d84fa3ec280bd06310c53c4631b8bba9103022c4404f0386063c4478150078eb216043ae4fff8eb21d7c2a785309fe706440074fe787a2445a7f1c5cf0baa19845534fe186f633c27e7c43b21313f06045808d08953e961dc83b3031211327d0c79121953e6e5a88b691ede2c6a3a8cb571642245c3a88a5e9f23110c220800e85270ed4149815900d931be8878c6f01053e0e74c831e9eff34844de8f4901f645727b5d1131f093d8e13983b898ef1e7420e8c769ebb18cc8318e8c9eaf22dca364f478d92273a7a0c439086e003a571d217011227e20efc1df15c64dda79bd38517f53cd60c086be9e3f49f45f74f07a45e1d5c8248521001d36f63d98dbd161116de2a791b50b6d3bee5f08bc90cca2eea679ccf30b913ba60c791009dc310b41d947b78f6a1edc0074ed5a36e0b04769c42d001d3b3664d8cf89d4b2cbc1ac8b7c9cfb2aac0434e7b9e0e21e2043d2c5194d021639682f10499020e0418087010a003a687d24119f116de3a786fe859739ec3d0872d059639445be8bfd21f62e9c73e88c11a790b2e73e8bd51ca22df45fe85b7115a0b2c5d345b79cfa22f473d872d05e23a9473e8e5116fa1e845fe88010dfe15dc2db80af1a1e2cba752c7a10eda20042a487569cfb2ff473e8e5116fa22dc7524eb5824e18aa73ece5116fa2ff473e82f11d4b34fc5d34e8b8eda16cc3fe4e7d8e5a1e843ff8e7b8ed22f82732d1f1085a121a63cce6518f22be48f8842d07d9399613e91b49cab06d430290589ca3084c39686cc8a6f21845ea8c21253e26f429b4e4d8c6e2f0a3d6c7ad0f56003a723c6c30d8216d43084e45915e32742424e41811a022c3da91ee9c7f1eac4538e1d226615fc9f38eb518f138e62688ee89c6f215c4bd89d114620e941d1861710d2072424b853b04fe3cc2716cbfb0df62ff270dc48509123af49cb4e079152438217ac28d05e9) (q (ReplayFast.packedGroup 6 0x337c1af836505fa28c45d08b291a4225340d98cf90dce39842ea8605019a4162137c0110ea6248410b83451032001c00892e50ee21da43a98f4f0ec21a3c5c48be90bc24acc7048719175a2d044108c131d86337c1b281b314622c944de8d210c0a416475f80cd016617542e384bd0942069210bc753002227b4490412b8256020a04ecaeb15862e42008c09d04de14b43a7827d0022085c367870084fb09bc3ba827c84df027400a87750ea609bc500875f15f230240458683229d302600c91f4940302743da8fdf002109be13781b8813b1dd4480809d0106443ca0f852f03721b3c161409d8ee2001c40c877512021d4c7a78761002e04ac31493950c56197c343874f001e208436782e122fa12f426a809d16c62fec435ce5316f50276973886b0bc227b42e783452606302478589c31a4208445168a3f0092027434a945e90d72d845fe8b8f16f2106c1e3936e8ea7206450088211e9e04b4003886b0d0e1a0c0078fcf0ea62ff498189ec8ea7280443586870d063d3c09687751202003c3158773235647c47e7800725ce20843b8865f0ea62d8c5fd8c1113d921ae0038a010cbe3d3c3b98761213e21ac5e88bfd224221545158c8f182e4b9c32f812d10fa100c63791e102ca405260bc00717fa4c6443e840327ee4ca2435d09f0ee220845008f4f0ee621ac41480070cbe1d8460c8c172606215443e8a3d145a389489094350a7d305e414865f025a001c3b0933b18de4e6c80a898f90aa21f43178d3090d73d3c096840319a61da44108a010cbe1dc4003909f10521d844358a2b146a323c4f4898f16be2d945ab88550c7e17cc71a90ab10f121ae432895110d630841f4498f8ed21dcc7a788211402197c3b88007213e04f43b08c17131e2fe45ea8dc517d5263e414885512a228ac64788791db233fc664898e9db30d7c1a68ed9288a471a60bc4030cbe42e44a88a31145628d46908c8f13d2305a85cc0070bc2329c7848345260639b45a54c1782a220a442a88791ad2305c5628bcf278a17cc6a486a51f1e00b47144c17a7d238243cb8c170c7e17cc71a90ab8faa1a8a60bc6e302a220a455a8c01182e08a41a681790005066e9ee819b18f51d4e3b0875307760ee42019370a13f20843b88f4f0ee62f4c5fd909f16c531f663e8b7aa13f04b483c8b7b267641567118ba498df04b47e7800f1d7610f40b283bb0ea63ad2500cf4f025a1dd450080091ec528067a7812d194a1dd43b88c6f20aa020c7c98a00a0ab31bc296862d02b204d403684af010540de2f08cc68577181415d8bce959712b45655001836a181435f4f39801e1ed44ab4dbd8be6171214cc55b090a120c0af829900d9366e34d866120024aaa627ca3b1b79162693392648577313c8228bf50bce1a6c228882901d22fdc15d800717823ce433089c30ba6329c0668345206e2ddc67a8cf10b122d7a15dc69b189e4f1480d8bf709ba41145fa85e7105203a45818ac517f24aac45c8e35194e0d1481b8b7720aa26e451589e10b8a219c6ac80b3061e0ef40ca8b5f1b360c8c24280270576483282acc8f1a36331c713887d1ad2173c00681790dd6000a81bd04517ea0d5c1a68b45004e2d7a627cc4f176241145fa8b450e3a38d2627d04517ea40dc6278b771b0a179c67c8709046e326a627d04517ea179c5fa8cf9194e326c1a68c4ea06f2ec48228bf517ca40863888e34a0372fdc42b91bb2003001c5e04f7da06e28fa2c4c589171909a613490d2943f19ac4dc8c93137a323c66389e30292387c6b48a1e9e732f045fb8bcf0c662c0c53e8c93113603ea67dccfb06250fc61f88480940f06445034c6b905e2fe2277d04517e90bde12a825101220ae417b8c6b00d61d748da84ee9e673ce4073495b92b62c5c5a6835d16d11fbe3f78b6e9e27037c65c4edb800e3ed272bce57000e205c9504e57902e32fa30ec88f19d21874725c443001d32fe65f8bf09c7b20c45b84e01a22a444c6bb4ded9ebe2c8a6d2c76507a6326266dcdcf214932c65d28b2d16f62d8c5e98cdb17211b6658d8b510db22e5a633c7b90f76003a4adc95b18ce2d42618c2c1203644ac0dc4c0fa1761ecc70e81910d26328c6c485831b492d0e32f8d2c8caf195c64e4a779c7a122a52cce57001d26162028f029303106c7f8408fa042023c0ad8cc0816302c4041492b96ba2e7c82a8b26860f2d5c7898b51060e2c52047d0b920c6023a070c88d0322222a01dc0e10075241e5c5885f177d227633a8bba8deb32c45eb4697858e0ae43ff4691914644c2212c1b5116e122a1fac15b21310ebe1748437091103761fa8b3106ca0d341af8f0d1e160d1441480dd075e2cec2128b3505aa10d459e88290bce16245a490ab1bd91626330885f0c663fb46f38a31145634844c88057120e1862212c3af16760fd459e8f0d1e160d1441484290bce19842129071169218cc23289c30de9119642b8a2d139a219c30c83bd022e0eda212c3f5167a3c2c7868429068a2cc41b28b130bce037453b8425096e3b8c19d800f0f5a08649f784d300561bfa212c3451e162cc41b28b131e1a10a453b8465084a09cc5a144259e1a3c2c21483af01ba0fd4598836516260d1421293ee88cb09c45a1442596822cf459d85e7043e0d046ce80cd01be2d2c3488a27001e216c59c85ab099a23743c785890a562d0a1d7c3f51662) (ReplayFast.packedGroup 6 0x3865c8809d000e2a7a047c08f0f461dac63192d101c211222b8cd1b0cd90aae2b882ab11e931e62548e9d0b3d060617888a7086a33d44f78d0d0302486a4f7c43506f6120a004c875013a070c5c785e11fbe20a436d8b67080600242af867d1f8621e45c4878f0f2e329c67c8b8d17160d14384876f1eee3a2c19d84b700da31e44f7400980123f7c2288ae5154a41844c1400990ea02740e18b8f1fbe19fc4f68fa1068a05a42018b910db62d9c5a7945f06c606d459a8d5f090a122470d910d001e2e0c14b8683001141862018875013a070c5c78fdf10521b6c6b4865f0cea2e0c8288345170e2084a2f81b5090a122470d8297001141460e1901d93da2e3a7f3d22504261cb47d64fdf83862dfc5c789ed06be38626eec4151bb9104e3cc841310f5056e36d8b6702b6418c447888b088e1ebc4f746db8db63aa60e18b8e9cbf228c9108435111a462483d46db9db22e145b38ea90db63e842f98d13169d1b6e70c8b191072218418486db10451b7e3938fdc8db717cc6538cf906be1c245bf8ee31fba2e24311871105e22e047b490bd00921b6c36f92790b56397c2864fdd846e3612754cb351d520d8c70c4fa190422e1a44dcc931136428276ccb911d9b20745c34ec3800e4ba252bca571dc648748934ea99a8e2e12738c92120563986831888e9c830d8c699417782ee05f49874e3399be385e83093ac824700ec09180b0912f225c4464db590aa3f722e0c3490b812c3641a8b0c84d30d1c134478590ea1e124efc2fb13bd34962ee8d24807320c401c4a1b800e286a61dc831187534c600394629a3f20e4766464b86b6192a291c0190a45010641980409a2f20b47d04c4f8f66313a4c0c303130131de42e8c7699930d747f34c55906a315264cc82f1d5119a62ee8668992b1ecc4ab466d906e19b2359c12f0d6531f62ee8e1698df1e847764135905e432a094c7b30ead020e09480828247048c041412f825e020a060c0c10105030e0618082819304d404140a18142020a00bc017019104e600b8138802b005409c40e3802a038a626cb1f214a2cb2610c473172d305e0ca86be968b307c93e8713168930261af8a488bf717ec67c43f1870e0fc25a0c08d01121a4c3bf47bf8ee220645fd87690f7d2bae454902b21311efe3df8bf695872f143308bd2925b068449689988bdb17b425949c5978a2dec9a98b2d12d2034c2f186751389280631b8dac92cf259c5ff496d8032136a3e4c8a30d02222c44787b908721f2210ac5e90429248681584471a3d1f56450869f0886110468f469f9142223c44687bb20c519c654f88628cdf02cc68e426f98422f52030c8210ee200443a9806104de20645fd8b8f17a22d84595863f199d0a8e43c8a3f147a26f45168863216509be03087690ea609bc40c800725ce4c42137c06104de40348f3800720a20044151881917a10a8e3b087710ea6001c04e80110ed250ec51a89e9145625dc6478a331c1a28c44de87730eea436411180e90dc6184c7a7813d10322fd45648b07171e0a8c5d980490cde1a545bc838101021f0479c8d17242d19be0038c8886df1f0479c42a38c7e17c42cd8dc11f7e1aac338866f05461e6420e87df054a4eb2151cc271c52246c20581212611018613780070ee21da40088753013a3d3c09e87750ee61d84414869f16be2d945b18b57169e2a7456e82d5224218fc2f98cc921b228ac51a8c8f13d238d4704901120d62b5c5a988f512da018458a804905462d3469e859d1c521f5435542a3868a088c192821306de1f04228921680c3088c030835916a22d3472082130f82345c151469f800e00443b88769107220a41378753013a1dd43b9869f17fe2f4c98985f321b231f460e8cef0f821614007892102a22cb2490cc1d097a084c692840320951a7e003801104de1d4c34f8b93170a32546a48cc91c6a3c245bf8345069a1c2459a892116cd1a7e3b88007002220a441c826f0eea1dcc16a90d90d3e280453f8ca719f2344c9bf835f0e2e084c6da8b1d0f82345c79c4a0190720044600826f1052001c3b8801105aa1a7c3b9877521b21d843a9809d0ed250ec51a89e91456323c7a78ca719f20d141a6835f0e2e2b0c4908b7d069a0d144908b6f282e20a48088f8f14012b0e5b48b9519de084c024802f15c52806414906b06be0d341a280e9027a24845508e290fde3fb2490c2371cd91a7e3b987750ee243640088769179e3eac83c85f31a922ca45bb8ba1046e084c01787c12096003a137c0070ee21da40088753013a3d3c3b9876104de20a434f8ac516062fdc5fc8bcf17ca2e345af93c519be41e42f98a31145628d40a889bd1a42323c4f48fbf18ee41ac7c789208d3f20e434f8a7f182a2c946898b5a8d3f20a404e876101d21a7c5c48be917d62af457d938317962d6c89085f320f228c451589bd1a42323c7df901115ae41ac490ce3300191a7e385869f1c6a2f5234fc9210e1620e445c8829013a1d8434f8ac3080628041a2839305aa4bca561c791105221ec51e8a2d182a17cc626469f8f221c2c414938f10ca39c45158c8f182a21e434f909094031d840d7815d090a0b341de8c9892431c2c6e346cf97963eac592427da6ca4d4a137c7531241085e480901c80232064003801125ca1dc43b48753013a3d3c3b0821704de2fdc5fa8be5171a178441093a716be))) (q (ReplayFast.packedGroup 6 0x3d6c79346f5835a39922c0cc471ec515663978603007e16d42c7881903e6012c74e84cf0a2635848fb45238eb21d742c08530864319d45cb41098c6e19d437d40d1876610f421d800e807f1cfc45885b5064200fc0358559233500fe19080d10c061cfc45888530b6a148c4ce86bd021206ac0d88efd007e003c24c8a890f0e12e2291c3210c061cfc458885301a20e142da881700ca20646b085230932007401f91bd185e042436286f5011a21bc916432181a2180c39f88b110a616d440b90ed1e86042436386c50b06206447b8a87064248b400787a10d0e196c033878b23352a1e39f88b10b6a180c42980d11e86042436388f7103243b43628583070a205c032801d237a30bc37ad2a70cbe1a640448ebb245a2f843c786f491ef01ac2ad919a8deb11fc37a8a8681a316d4458873f0c06012c01f8513093223dc40c84b8819f03440678c289a6b377c8c643b1811a022434983b099ab377c91248979c56281c44b4ca3818602c2638c8a3172322348bc888a9687160c7154a939372346c5454a7f99e2293c91c47d18cd620bc6c786a50fa23bac518912094c712f464c4a29972e18cc5d249a78afe1d7a4c2c3c700bd25863d0875892571e9c3ac48fb91f646ac314862b0afe003a47dc13318e122861eb8e9311f51f562f58f008e971ccc6b744d7886a0df40da8907090a0a5c26b46ef8cc219ac6f246778ce619dc47c469f8a36185a336c4c517290e2e161918510010c4e41c8a7f19f90b868318e4a80cb206403242618f2a1d2a100c3bd078e0ecc0e1414785924d32078c88b1dce418a032c0650d3e2f62051c1ad001d0196032843720c60e2a032c8a100ca2e445ec406580ca028c86490910f5e398a051c065102e2f7c5b8881b11122e6c0038bbb01462d6407888a1194618dc41b85071646269c0a387291976281c51c4147967e353c0e1881717be4ae45ac8b9b16e20d1c4448a7115722bdc0038bbb17ae1bd44c28bd9168638da051ce5710be1f543364065a04a206c5cd92b905c2353c0328bdb05c2070c40d8b5916e20d1c75980071776215c4448a7115722bdc5eb88351452051c36486cb040225644b283150626258405188c48403215c4bd8a3126123cc46194147906a0d1c7598f03139e253449782030402262c4bd8a3112aa298c1d18c33062a051c13087631b310b863ea8bd881e3206c3778ff7114203c4222844720c633a400740f18dde4bf407881c31fee181c2ed88a11f4e21245ba892b06960b82495c6ef25fa181c59342e1a2b6100c41b80d31fe2258c4b48b5d19ae272454985d50cbe12f467482e108722e7c1df892a8ddf1bbc4508b9113ad1bbe40c86ee928318dc4a049fb90362d42377c0f10386180c3038bab17ae2dc459184c513f6272c5ec896b0b4234d45cd40f19fee1f5421f86ef0c06181c07889fd139241cc5f140f19fee110c220800f1142418c44587af0af610fc3ea84030c0e33545948b7701e245a266ac6030dde3fdc21784411142418c44587d5173e181c201843f0f1e43345f18b2720e62dd438689cb06a233544b58813295d433630187d5175d3fde34f89d686ab3fdc58a8355169941ce5d78b2720e62dd2865c0bb163d26160fe8984a193228489a8e608ddf228430e86ef20c5431e0e18fa7105e01e285cc8751e3a52e2756c73119dd385e70b8de69c97392c447489b8c6e226a20ac4151d592a5e0248a970b6a181453385130932030c8a28110a157105499248f780d216cc2ab88f6a13f22dc17885b5234542660aa81c2a1232294724908fa0c6222a83ccb11001d418631b8d1c9c731eac71c5051979a351c5f74fef8c664c6c2e74d118bfa34427efc8a71fdd1f2e3ff8ec70f9529ee45b87ad14f61eb400782e90ffd3eb63d688009f4347a467c4f418c0a435a766c67f22353a2e2188433001d394e45b83ef090a120c0d98e1985de01b26bcd06311212e0687e8373085233c461b8b35966a061c00a4b35a74a061c09c4b19915235e238ecfad067517de3938226801338640e18b8f00122e0458c87090e221c745c48b3503862e3c0048b810bee329c6a4834d16fe386c5b34e23914e1e8c446888b0eae15fc7a04b8d8f422e16366876f15f11b6e39682f121f6200445b8566801300243848b1882b719ec20a887c8013386476c81c3061221844118e8b171219b436d815b170a21841848b9303862e3c5c68b7f116e388c515800913da197c926945e9c473a2c5c486db02b62e345bf81c3171e17841848b9313da33e4a2f86051f41002664781c3171e20a443e8e5300112e360e18e23171d2e160e18b85171d056e36d8e8b1712070c5c78ecd02b62e163478b8c82b722940ad4b19838638ec5c746db83862e3c5c286db0bce2c646534fa183862e3c3858713171a2cd445b85b505e2201c3b087871c4a06cc31790d6998706d445b8cc29d870f448524b1983862e3c1a98b1916fd3a2e7458ec320a22c6619281c3171e0d341ac9345169e009c58c4ecd83862e3c5c388211ca62d3a761c1c3171e178469e8b7e9d173f7c5b381c3171e178470d8e8b16693a762da88b706421eb44ab4e8b83862e3c7848e189c37084c6c2837b1f59357e85d8435181d33461bf8cd09a1b15fc8474cf5831a038a662c67d1989318e3188fda9723248434f4907836a0df4244466d9d9a0382224cec3120d) (q (ReplayFast.packedGroup 6 0x21845ea8bcd156a39448098fc3270524de184836301ba0d345b78b6919864dfa468c2f10fab22dc48346b78076003a15dc2bb00be002c97342bb90b20bf44e78a2d19be2f6466b83c70632219c0a78547037e008471880b700be002c49a897906122f7455c8be120620d8c9ab827f1cd6037472883a717ae029436586c9119e234448f894b214a1ada0dfc0b717b602dc1e38cd71c62002c5fa836516520d345bb8d9317420bf418c8a2d10b2017c4308867074231ac18493a701660d149e28f01036a17dc0df8bb11c361f545f241bf85763afa05bc00b00be4b9c5168935001606fc540805f0f9a0f244a1891910b2378c5fe9065078e337c4bc8cd705fa00c405b8319016a26144e786b7074906fe83281be816f008c5168cdf10b20f1c05b8866837f29a40118829145a337c42c83c710ce151c7ce893512f2335c17e8de3079223c448c8943126e3b6c4c2831506c6077400081bf2725261651688591bc6337c4bc82fd016a273c0908175130929a64148a2d10b20f1c02f886719be151c7ce893512f2335c17e83091c620c641a283630042053c06e88d311e223b448f894b016a273c4c284030d6e2b449818e6d14d22faa35bc41d083e2bf435b4985a75a342c4c28afc89ff28b442c83c710ce18ec66f80b78a8e24d417e8ec080bf24d466b8a2d10b20f1c17e800700be13fc66f88670a8e39344148c21190a31fc755828711e224dc05b8f01a14a2f0205bc9cf1a6602da76dc859078e0bf41d290b7055e3faa610c859078e219c430835f18413b064a089ce9c9b28b442c83c70016219c0038e4c8d0322a43408ec0914322a43d98a7889ff2ccc45084ff1d8322a453c90e30f72003a27fc3c710b228b400384fe91430f1c42c8a2d000e228427fc4ff10cd228659988a90d0115860b2857b0d85017e02f800b11422fbc4508ec1145a337c3b08b33114a1e8c078856091433b045168859078e219c66f85470f9a24d466b82fd10520d7c4e78c851d5622848184ec1945a21641e38cdf0ec22ccc452897905fa3b045cf875904ae3b6c8ea83a29db72ccc4528a2d19be3b04831888d0ec24b445cf4ec18f462e7a6f2c48325020572614cac9150230a25bac7fd0ffe1c0437f85ad0b6a0af4894821c94f32234445843720c51586005897916f210142b04949914a25222a1c7a30eb1017e59988a50f9a001c0058935139a335c5168c9310b20f1c4a483f509fe2fbc5df8a7916ea21a41a68f8900be31fc5938287036a40c42a1853b0b86185c965865f1aa132be39c90fa970b1ce4178837b04a92cce5168859000e21841e3829d10cd15862b093ac92830a1c91480b6801725040058eda940f0fac5034af1911a32bc3dc80f886ab0c241aa8b3306962c4a4c2c0750241002e516800b1fea3f1a1adc7a1170a1d62005c35b1282007466b8af110320c2400587290e6242e2005c8b510320f1c17e846910a62c8c301898524f6410c0268b7103aa002c59f4af1878e0bf41a28397062a02ec7dd435b86b63ef24a0d0651ff50d6e516903d12f2102c68581451dbe151c9d682fd1cd621d449a8cd710b20f1c1ad8021014a23c4474894b12322504090807515fa273c546c8191e390d6e18a831906b6008c0df88f11bc929367608e269293438c8238681211d24d65168de7126a251e28b8b06926b252456c82fd078e18dc5168cdf0ec220e45788cd7192624d405a831903aa2bdc2fb86e10bc23dca49ac82910b20bf44e78a2d19be01c4037805112f224d448e894702422bf485b49359052216417e89cf15b22a34526805319ae0f1c49a80b71c62364c1a68ae915c23c0446686cb15f53c063648afb95ee1b7c57d4949945a18dc46b8cdf105220e4038806f00a225e466b8859078e0bf41b1804f062a4eb468580b50242273c48f894915f9150e2a2854310d13bae03580670cb53b9e04a8be09d6b11bc00e4eb385061b8204ac00710322ff404a89ec9d3b20640a88bfc9c57412400741378196005c8a2833c812b001c4108b65049a0d1440e881917fa17dc9cd930306ca2cbc7718e2b026e0bc474e80951002154c32e816502be05642408e8b0aea15e431640959042001c40c8bfd27362d9409b930306ca2cbc771904701293a761788901116e41dc87d8ec71b4d04de715800710422d9440c8bfd06ca2cbc981939b049a17dc40e83451272240409b90ea9c57001c715424d9f6a2d2c1b18bfc826f04dc41c80071d3a24040f486ed05d609345db8e3b04261c445f54e9d8aae12840038bff12721974178816502be1204214853717253a4e39082269ccb3bcc620800f085a3aec9784e638e5a089a331c5930cc61a8a72cce8b0679395e21593811c97149c9fb4e3799263f3249ccbe112722fe45ea8bfd1c6a351c6e287090e322fac5a588211fba4c0a715c06117e524e65d388c117fa329c1af89389bcb24dc0ee4d99842609326c7c8d311da247c466849120fd35be0b281611d6a14bc0584d4f896e4ee419e45238032148a52fc60909c90c86190937a88f721e423d887a92cf22745918a5f16e116867338a89174a2cb44b38b7b10f6034c2f18a3f11ba25945e285a12131317e14e8c5e951346f40aa809c950f34bc7c2447b8cea11ea47bc5af0962144a272ce590bba128435184e50b9d21be52189e9147e34844de8e590bba32dc868848f1f7e) (ReplayFast.packedGroup 6 0x197c0c8936f0f8e113a391c62f0ab637cc89143af8b6622dc1d7843920c6003c361855b1fbd1c1e0f88ad9004e2bb47778b028a2f145c56a83650b7f13fc56e456f8e7233da28bc5e109fe2b741af8ae90a2e2c0c67c854983e22b643858afa8a2f0d142f084ff15ba0d7c57481f115b20bc445b8cc31d1600ac13f41f18a2e2c1c037807100a601cc028805503e238843898cf90a2e178458341f180e601c4037805500a2014c0f88afe85070a0c0f641f183e213fe4108af683e301cc038806f00aa0144029927103e213fc58141f18a923e540f882230f4216fc2b78af70ed21b847ea8f7705861d5c61281d10a9642148da88010716399417782748bef3af459a456f8b7e15240f8822300e601c4037805500a2014c93887a10ed21b847bb8c25210a15bc1c545bf80e601c4037805500a2014c29b92708a9301cc038806f00aa01440299271044628bc27f8b030a6f1da44b044ff95ba390440c8b06855b1e843b587590eae1ffc3fe876f056e15d42a482f3001e3274036887302b231b45c641f180a60154037807100e601440f8927085531c1c917833e83e31c9457687230e12257458383632411051615482da824332645e240b78b7e051477382ad16ca02dc5f08fb517fa078c2fb86e1066e1f540a88fb1165e4c547b486ed05e2085c49c40b7855a2d947da8bfd0fca07c40908b93055a2d9402f89c30b7e051477393f91f6a13fc42c870917c21b8425080db0a6e02dc5db48599f6a2ff467c931d1a9a23048a28e55176d13fe9fc812b10b218a432f8fb517fa503405841f1828a04842368527055a16fc0f881e917c107c67da8b65028a3b9c9fc8bfd03e201b409588591d3a2cbc27f8ca72606451405848599f6a2ff406087e582a22cba3eacf8d1de248ca2dfcfb517fa2d2c2df8bf90bd71c6471d45bf969605140908b931f6a2ff441485bf0f421d641568b6505aa4fac45b8709171916fe7da8bfd16962fac38984ff19f1151e1c4842489ff3ed42f08bfc849b1a1c341800e824304840a2c06117c10486090941321f2395c216852d246504860908fb5028a24e2090c24d046e240406481211bfe23ea126c3df1a6108de29793f926aa24020a2cbe1012a3bcc62081212466149c21693f6824343e450d40b797fa17ac2fb830919f2329c6898e090e224e6c9818b2f17f22fac11b88d080bf002c02f83a717fa051466b83c705fa093418a812116963db401180b7126a28b442c8cdf20ba219a0a2c1450446017c00583a70b7e2ff20a2c05f016e0e9c5fc800b17fa25e466b8a2d10b20f1c17e830910ce2b7c0a28eab17aa0e941b2939b2606100c4688b2e874f28b442c83a70446378c3ea43a78a8e28b442c83c7074e219c66b83091e1a13fc48e47d58b7e151e516800b074e337c42c83c710ce151c0908287004602dc49a89791746102c685814511e2280c1438766874f02dc13c82270242008c49a8a2d10b20f1c66f8867050e151c1d39030810b28b466f8859078e219c2a38121004624d400580b717ea075402f82fd168e250404289ce874f002c05b8bf512f2335c42c83c710c20bf418483a1027a19140a28eab17a20e941a288b7036a100c6ae4279844e114409081d5001625e466b8a2d10b20f1c17e830910ce0e9c3f286450c76051475584ff074a037420182f1126e1f545dc8e631ed209e45d491f31a991f9627f85be874f28b466f8859078e219c2a388290242008c49a82fd0062378c7604227816e002c1138bf502a22ca2113c3a7145a21641e3822710ce18fc0a88b20874f28b400582271fea2f4213cc37b1b31021698c92e506f6084c04242278016335c1e382fd0fca2cac821800b0fca2cac1d3822710c20c241d08b4704f22de41a5894284f322dc1bd827892871f940058b2b19ae0f1c17e8d748fcb0e9c1138cd7145a21641e388610742219c27f87e5123b3aac2df47e5916e0c241a2937f04f203722dfc82910b20bf449a8121004628b41e3886719be151c76044ff824228b466f828710b20f1c4338547004602dc49a8cd70b7d0e9e0908023016e24d466b8a2d10b20f1c1d38cdf10ce151c14384ff0b7f0d8c755903089ff20a400585bf162613fc7318b1e89ff048401184fe874f002c59583a7168e1ce45ee43a799ae213a113c3a7123a002c0908023016e24d45168859078e337c4338547050e089c3f28bc2923b048401180b7001624d45168859078e337c4338547050e089c2df8b1f0fcb18ec81845bf8e120d9467f42278ec23a4c1138ec517b10e9e2d688b7024207540058a2d10b20f1c66f88670ec218bc76387fd05de1e942c38bd91eae1b8403684b11d9d0aee085810f0c0a2aca13fc1b5037e109213cc2f11d1612246f281ad213e003c0269226837f16b476388051d923e4c3f2412199ae0bf41e38319004202dc49a8a2d10b2337c4338547029e40c466b82fd078e0c64516885910ce053c66f8e3100be002c4bc827f1cd60e9c0ba80a50c6e49ec090891d12e206fc5fe841b08160dc4973804e837f335c17e83c7063228b442c8867029e25e466f827f074e029473581750c6e048448d85bf24f618fc2018279057606fc718805f126a218418483631b26037439c893712862c845938c4d16363bcc4af8217001d250e20188590742250c4688ba726ba2aa472890131f864e824a1c63f10b2)))) (q (q (ReplayFast.packedGroup 6 0x25c2378e671512206c7d388191f6a1cc474d80e70dfe1e3c0ef81551e0a21e4126ca3f044f34844b341df83860f3451f8a3d12ca002c13e40e78e6204841ca8853020a3a6c40b89b1012e08fc1c88f3908de399c544881b1f4e20647da850105c21e3c37e80e704a2077c0ea81cf05461d7428a824d02aa070c1a883cd044e28f2126d2991cce3c1414e8879147a317c4e6824c85471e3c3b0874f281e3ec4782829d05450b8608284cf097a04844d88817012e08fc39883911e72022c2378e67072a206c7d388191f6a1c0410682e104aa0bac07d8761281e1e342a7875f1f623b5457c8f05053a0bde09783b5077a27d417b8c7d0ea103ee3988701041a041426784bd024226c494c8817012e0e4479c808b08de399c544881b1f4e3ed43ab87590a2a3b5457c8155025e3c1414e83b5077a27d443382f7146228ac3a889bd132203ec126c617219508fe0828121072a1cc43d08fc911663ddc17884f910090416090881b10321cc408287a111663ddc178823f042b20542bb8804820b1cc40908395020a22d4234804d012e11bc733881710363e9c40c8fb507220fec1f9824d04290fce1f9936513890fee090873110320414234809708de205c7d38fb502aa2f7c1f9cbbb0c6e085e5b88dad16450856799820d276608543da800f035a085c175848b23ae095210ac6ff27aa44ac52841059032025c7da87470e62025c7da846f0242114410a878f0dfe12f47a48e67020a205c04b8fb5151211bc73387310242114410a878f0dfe12f41f9887d1f4e20641fd81c300164d921fdcf4902aa0a74140904487e73d2404b846f1cce348a10ac8171cce2a247d38819107208540aa81c3079a28f4005809e879b16743f78878842b3d245448f05053a21e451f8a3d148626f46908a2d13d208542e185c517be03a48228025179202f41d7c86707ae3c521a8d3651942370a10ac29d1bda2f220f8c47d04a6095410691d682431cc409086ff0f1e1c140fa846f012e205c5448fb51cce085451e8a2d06a1048640b809708de206c7d388190e6204840f842f7962e2db405d85e30cea41820f8ce6712b62a247da81f10f1e1c040fa83af02aa0bdc51889bd12ca34841909143079a2dea1d7ce67038611fc72183af174a2dec3428b2c875f014400589631bd235c45b48a6120822c5a0f8ce671512168410a8a3d145a002c84c822a824311bc04b83910e6207c4090870103ea3e9c40c8fb51cce0d44518896516e2450c5cd43519cce205c544881b1f4e206441c82f702aa070c23f809f0016258c5cd90d316e10bde1158bc5174a2dec17d83471b7d048625e88171512206c7d388191f6a1e3c3da8e6709aa085451f8a3d1a4228b44bc812102aa070c23f800b0f0a312ca0f8117194904861158e5b024108ae78886b8842b11ec0aa831683e30e643988049099e13440f887a10dfa2b8a0f8c0490732182439883911e724d4474d881b102e206404b8701041a46447478111034e06ac7c188bf1dda3adc1fd8759192e2bd43fd40978e62001c03287b318e23ab437f8701097a083417b80970732085440c8fa7103608ac0f882e1944a474c3ac422b800e01947a4822b17bd0a062e78d211792279413ccdc1175508ae13c8f290456173a13cc83716e108ae4e18a2d17360f448528bba842b227c5c840978e621ecc17b8ead0e0207d437f84bd00ca001c1f9809717a62f145bd83af0501025e1f980650e621ecc6388ead0dfe12f438081f5000e08545cb8bb9154e2db404b881b16a9025e41b819f05c2025c32f84031d1108561f980650e621ecc6388ead0dfe12f438081f505ee001c13c82150fde2da45b78633033e17a435289e3145a273430b85151d1a1d84094421587e61cc43d98c710e0207d437f84bd00ca08545cc83af13f508561f980650e621ecc6388ead0dfe12f438081f505ee001c13c8351042a08ac39887b30e0220dc1f980d30dfe12f40fa85d5139625ac8968fa6842b0fcc319821487e7019439887b318e23ab437f84bd0e0207d417b800704f22c6c5908b1f162e2cb4330883710362c5494c8fee84f309e458f8857165909e61f9885704f22e5c1a88b6c87e72f4c5d28ac316f6034c2f4835115750ebe33082e085ef1bfc5a1889685c317a475142799022202442b88db154e2db458f85e915463f8a115c7310f6631c45cc85db1036205c5ab8bd305f60d1c1e8829d142e33ec60d81d507322064429889f1e9207c602482f6812f0d1c4ef40938f522e42028c051128d020e45290911c921ebc170407385e20e4c4124071810601b2037c3930455014602889ec80ab06d41bd86050e7a39540248ebf0dda037c47b806d02c2058c648800f0b523bf480040538426426a028c05115d20d7c2df405180a22c0c1d78af309fe2b741a68ae10a9238d2028c0511f2a2c2a028c4ff15ba0d3457083af15e60fcc587866b075e2bcc27f8add069a2b841f98b0f0bce024c04b86a910aa0ebc579834d15c220a40f88ad900e601c4037805500a2014c4f289e313c2348413c8c8f15ca21e485f8e210bce33e4227c6eb0b9d0fce0f88ad905e2024c04b8875114e35544f788d70cbe0ef4319885720a6219a1d7c345105207c456c85e10a2e2b841a6835906a62b7456a8ae9036a1c1c17888b71986151c20183bd07de0fcc1ee85b316160ebc58787230d86) (q (ReplayFast.packedGroup 6 0x268620d8c548deb4b242d685b30dea003a2fbc37f19e210a42fb9238922b22d40da891493271e5c34244e5937a34842724985991e34a24b8d18720f520ee210900e84d320c41344459945e20ea0bdc43f111a161c0bd8459031e062c6a047f18fe234b44b84983911a34343ab497980ca10d45784971a056222c4a1888e92d70234044869292cf387485d842f296a15fc2c18c4e92c327344e1495f993a42724aed0af001d252e02e8998928f06448bb494392861ee44904943a6ea112a49ac1fd12691d065dd874116e12506349800f267a223a183c307169924d66a18dbb1b5124862228cc0923b511c5b248f98eb223d64eb8bee91db23b400748f18bde2c92477d0f7235523b621e846a91d750145f7439b8266022448583b508d635bc2004241821e0434120839a91d304cc1da890b0a4e4f746b7806c85a71e5416948db819218aa46bc50910f923565e88c890cc2001c5e148d397f63bfc28e8b6083f33c2c5a381f916f1233e21c938f203d13964f484e4875315ec52942a1947e28f44a68a2d139a3d1c365886310ce185c37783d907ae14ec2a440cb93ca0ea2020c0cb1f860bec02082a1104a172c36585090dde387c6b485e885433c644e7894d0846270c4f18a3d05420ea2466c707123d232662a84fe8fab122415b83ba868f0d1c0a589650fa9231e36a8516918b178c28b48c1a1e63e9245fd1f1090501460288c2891370144818489380a23c5a008c01100a2363a33bc01100a219da437c01110dd21ce028889a819f004402880ce84c3004402882608557014400882aa90b30044028898284d300440288268904b004450f41978022065a001c01100a2000a01cc01100a200e240bc01100a231d2147c05100220a3a0b5c01100a205aa1e4c051079120560288d048ff7004402889928fd3004479247e580a223aa1c7c051071d1f56008805116191f1e008805111251e36008805114b5052e028801102950f6e02883da8f0b00440288a08846b004411a476f80a23c6a1e1c05107851d46008805120251cee0088e288e6b004477b4723802236d2383c011119d1bf600888c88ddf004446646d58022231a342c01100a2309a2f4c01100a223e22f1c051002223d22ecc01100a223522e0c01100a223ba03dc01100a201ea2dfc05111a5168602888f080bb014402e454980a223b22a3c0511891145e02888e88a13004479344ff8022231227cc6ef173113ae26c858f007d11f6028801116b22dc44448a7117362cfc2e08bde88f73d6459f43fd8fd249f21fdc33f19ea0cea1b7c7a3205624846bc42f58e8614220f8c73306dd03860f880e0856f0adc17a43f3907230621d4c0111ad20524510417387460ea40a18172854727b415183570da90e46545832904610a8e0138821167d00de0da8f4080230e4454c8ffd1592004455e89ed15720a8c55486df006e2a82151cffd15920d7c15140379ffa00dc56443919ffa2b2455c839113d90f3677183958f5a483a1c8cffd15920d8c151435191520fd426b42e1905e3caa0f5c9e30d4500de1a682a28067311c13983fc80232ae440c82e115922ae43858ac510660044558803315a23e5c566803703d61da4560403790ae00dc45288a7156a2aa42f386611fde0a8e4108a9c83d73e5c56682e115721c4c54c8711155a1c2c562803315a2004455882a31066215c2f08fe50c6e270c6498a2d0b86128437081eb153a35dc48b805f15522a5455290fb05e210bc03987af0796369a019c011156220cc01980370cea17644e18c93145a3ff45648ab910422a741a8881d15990d462f0885b0c6e329c85082f7861e219a170ce3b1ffa2b2204dc05110ae18cc74688670c2e1864144853b028640c201acf7d1a2d004604d8ac900222ad42f38cf901362b240088ab50bce001c5688037106600cc33585d71572271c3298ac11a4228fc01a8ac51de60a8c3888713155a2a644108a9d194e3eac61a8345069a2a545548aa100920bc40398e8b170a42f40e6800f0352037c6218e9502c204da008c09b15920b845628a27155a178471d8ca70e262a6455c8ac10022427c4108aa906be2a72170c09b0d1e2b2204dc6e3003900d601a80370f22026c37c42a3957251cc564870910661cd439d8ac5155a0a8c55a85e505c2268468d8fe4854751cc564873b155a1cd45628709106600d401b80651f6a1e4437b89fd13920a8a170caad0bca3cb2151c5df1fc909f62488f0e847f3f0422582c9186104ae09580b083e32a7c42f8bc483cb42545ab412184e609ac09781250a4a01b2082c089011603447d240fb86860cf41c08a9081cf1d0c87d40cb9f7e03545494085812e3ed41c887311032205c7d3881b08de0484733810513623ce4045823f01ce211c042878f0dfe1c0425e84cf041a077c0f880cb03ca3c1414e827d00d603ec3b085b70ebe3b5417b8af884fb46d452841e582aa4db40588e9703ca18a4293865c83e30484082873107223ce40738847012e206440b8fa7103611bc11f80850f1e1bfc2678701041a077c03480670f1a03ea0efc1a923224162042c9b11cce2a247da808502aa077c27590c521e2325a042c9b10116399c1ca8a891f6a1cc411188391e0a21e451f8a3d1a42259c02481a926a245b40f88c3d20b2133c0598e990156317c1da91391506070c09e808481cf205c09081051362) (ReplayFast.packedGroup 6 0x15a0bdc15b0082089c0cb415b9032206c0208e5f02f60e141c1815a844f01047d3881902f6397c7e3863f080610fc490844503864a245ec82570fe2250c4d34197911e461c722417b8082054c0e1889f10320c940038ffb1f4e05ec39f8853068a0e1494c8e69149505ee02081c31666270c40c8a031e9251c20adcb9b0082001c7fd8fc70c7e056c51b88df16b20f441b3415b90ae1ae20a9c89f02f502fe51f8a3d137a172c43940a5946228ac51a89bd132227a42e286190d5e1fb405280be8083054c0208fc71f6a2184544863f10323e9c0cb81c302aa3fec3328a8d044e2e6c332863f207a0f445188a2b0df626f464789911ad2056c30b86190ad61a1448d89ab028217242488df882eb1994647899110fa35a43cd861902ea2162113c1c302aa3fec1928451116617dc1de90a50df628ac647899110fa35a430b861902ea15ac42c41979f4e054c3e680411f8e3ed431f886100163fd451e8a2b105e26447d382fd1032206c5448fb505aa41ac4978eb51ff6199430b86190f0a35a424b811d0f361b2c2f48a710ddd054e0cb804102a63ed4947846f218d054e7e3863f1f4e01040a98a31137a3d7c822819703860f1c51589911f6a2184544881b1032089c80882d520d63ad477d8ffb1cf636bc31a87970e7617746e841979f8e01040a98a2b13223ed44308a89103620647d38227064a18fc1d081551ff6411433286170c3214540cb8a8d17b221f443c8d6902ea1e3c3cb8a5110b2114455f41979f6a05547fd882f1f5d054e7da8861151241147d38ff5038605547fd8665103218fc43383d7077a3ac4712881b0d721a741bf8cf1085248e42fb8201022e3a6459a88470c32054c4e889cd090226f44f182b71c1e065c75f8b22844f18fc51e8a2d139a002c43381c3077a05547fd86650c321ae408b92388287290c4f48dc110de2d4a020c819008105060528141023d0106020824d1ff6089c9538b711f8e3ed43328861151218fc13c8a3d148628b44e689e91c4a219c30b86190a76050c144819684f33f1c7da866510c22a2431f88790f1e09e44dc89bd132228c430b8e251afa2f6213ccfb51f8e19944308a8910f209e45eb879117b509e67e3863f1f6a19944308a891d5e35a43e68bab17ae17c4882879b0b861a1425189ab13d6146c30b8f5d13a61d9c51a828910cd089e7e38fb5049a3fec332822700822184544863f0dc609e43e684651456323c5b888310e89119645987291c4a2f643b080850f421b343fe86970ace08740e8875a84f3206c7da866510c22a2471e846510f235a413c870517b51d1675787848e0b18fc4338e2505121e5c34e8b7116b23abc758927084f33ed4332863f04f228d2232c63f148609e64f4827917b5093640d801d14b605540e18e6705a9089e0208fc71f6a21845448227049a3fec0aa847f19d50e6640d8b52849b089c7da886115121994a0442278c7e28f4516824d044e3fea126c8611512219c0aa881b271d089e4308a890c7e3ed451e8a2d10ce38941448a4313d2273433286170c3214ec0a18197975629c46e0889a80830e6440c8465003a3f1c02081970e7e3ed47fd8665254e2184544863f103622cc2c782d52532070c126887910fa1e3c201911f05de0ba411390a5077a1c12113c22714611c1671287610ffa16c42d5806d07da003a1aacc8f13223eba0cbcfb5003a3fec33292a710c22a2431f88391032206c5b88b5905f6065c0749045167e0d245eb879103fa24d492e8a710df621e461d87650ec60f6452184210846224c39a904e832f2dc417d8665254e18fc59183550bea02ec7af8d2b13e63dac28e89b919260a1c1ec8c8f13c6065c5ed446590320e6439780411f8e3ed44308a890c7e280c733846517b2431c0aa870509a2133c3a28879193e1e3c3808fff04e208723a2cfc71f6a20640208465218e05547338a030e5e18fc126860909c91c1656386ff0e0a07443c787b51b4e1ddc77044659cce206439780411f8e3ed440d82d50386055423284db9eee2f62232c4bd09a2133c63e876117b2412436687a1043a07447ff4399903201047e38e671f6a218431f881b08f901065308e671f8e3ed452f81551ff619947d3881910c22a2431f839908a22dc42ee8dad00822f5a1cccfc71f6a297c0aa8ffb0cca3e9c18488190e8a2184544863f130a18241cc804917b2399c4608019193e09cc7d98a3d09b6220423248c19376475c8e98a251181297e0e18fc71f4e3ed47fa8a31137a002c51e89e313860c243a2863f1406399c34a8a5f29492616184886115123ed47e3863f14063e6c6bb9181130a28aa0cbcd69032d1b4604b86d0952738047fd490f9c7a356a197c32f121e03ca2acc9b10ab1139651f84e514852a0e09783b494d3056c6b4868494c3206452d49fd93fa068a0fdc79903f630ea52dc08517b1294e66c85e327e527f62e0892892f3011402e89b68da3001c3d987010dfe13442678fff057e1b420bdc06502f627f23e4c9790f91288621f8ef88127227c394809284bf097c2424a1f9cde219a50dcd9b179d28260ab8b34918f02d405e88c694073f1c501866b1f69280e7e380070cc23fea4fec88f1116110c3d78940842b0bc439682150dfd27ee21c83ca93eb165c3f2492b8442516c495417f82fe061c08949df84a20a5412949cb90422eea4e2c743152d))) (q (q (ReplayFast.packedGroup 6 0x22d40da839726a205fc3ea40938126002c01f80851566010440c80651f6a0e14863815b23da10a448a897f04320f8409b4093801641140428819007e2184020806515123ed400e87491ff611a41158a2b01b22f5a042c00b008213648228819036e3fec0328fb517b202145eb8093145603666478d16812720640db8ffb0c6e002c0208fa710c201945448de710ce1ae40e183bd116a11a448a9433012610b41248a1880173e9c40c803f008201947da800b036e3fec31b8bab164617e405d85c517b226e40428d1b188a2f5a005cfa7103200fc59185f9167e02ec00589bd12b242847fd8155109e070a005c819167e3e9c5918361007e2eac02185f9008201947da8a3101b222d40058e3d16e203ac7fd8f111b5903ae40c8b3f1f4e2c8c1b080bb008201947da801d02aa070c487914b00f21d841ad8bd881b32184020806515123e9c5188de3131a25ec40c8a711f6a2e6c761903d1dbe3fec323815503864d8c17e8fb71cd6226a005cfa7017620641bf80931e2200740aa81c30016452c488876117b203cc76280cd1cb1024e7d38861008201945448de710ce070c1de81550bed00fe40c80410c0601947da8093038603ac27588b10e7e214c7d3800b1386036401f838315a606dc7fd8e2f064106de52d801c81d73e9c0208065012603ac7da81c30016025c51e8a61003a4a3c44e93b4832f0bf43e3835d004a2872075c04100ca024c4d88097a18e3ed2049c04102aa065c0758fa7036e26c445a860319a2024c3978096836f01040328ffb0c6e085c7da40eb8082065c4d888b510c20194075881b02aa3fec31b8a891f6a11a4822872f16b222749478b3f17b22f5c04b8d1716e228fc4448a71069207f44b2833101aa0a820cbc04110c203ac40d815b808201947da81551ff618dc4308a890d7228ac64789910cea08c409a8bd90c2e1864201878f0a2a045c3ab83b5231e3d2a075c1550c0613ac2da88b11036036407586bd0d8a06dc7758ee502be060c6c140eb8c0613ac458873f10a603ac40d815500ca1a6475d8185157e30bc4ce40eb8b6a022c0db8ec9048e3bf206cc73f0b6a15648b081f30b06276204bc37f085217dc19e833b07c22cd49ee8fcf043d024e1bf84290bee0cf419d83df07c22cd41dd82bf1bb5010640d8097012601040038ffb1f8e280c94b80d901d220640ad8b590bba215c31f80eb146228ac51a89bd1a4226444f485cb0b8a421c7df80570c321a94247817b02da25347c5814105fe2332075c8570c7e35dc5eb8a7118c603aa0adc15b01b2411440c80970082001c7fd8fc71f4e065c5eb90ef13862e6c59981c322662f620cbcbab0b1e2e6a0adcfa71f8e17740498097252e280c02080071ff6215c31f8d7707a22a4c7f78a31145628d46e889bd1a4226444f48199210e185c30c915709c241342b4817b0b3e3e2c4d98919028103ae2ee88570c7e03ac6498a2d139a38dc2e18f9d0d3a185c248894b095103ae2ee88570c7e270c4f180eb0b8a26f40a9ca3102920eba075c5dd0c7e278c4e180bd1e2a0f5c11340d99f4e01040038ffb1f763f1c70789b91a36024c40c8740812f206c40c80971406024c7e3863f16e22c8c7b78b58812f010404b872f01261b444eb4097812e024c0208fc71032280c075904501b2211485d8bd881d7227c65d40d98c7e036425e8f230dfd025e0758819012601047e3863f1406025c44f8885108a411437f84bd01b1025e0758f4914063e9c0208fc70c7e054c3988097140e28e430e81c31e9a40ca0a9c0eb1e92280c7d38819012601040038ffb10ae3f1c31f8ab302a6212c4249351128244043de81951fda37440e183d10d222e6a0a9c819140e38745ec40eb9032024c020872f0da22f6206ccf4916e220dc1404093808203640758093087e221c6af89d6812703ac049838501b2054c42283eb1a9d054e0208093070a065a075c0d901260e1402080eb0f7a24846a740eb81b201040a9892119d201040a98435216203648fe8fc70c7e11bc0758a3513d2010444f90451f8e0364501863f1b82111c21a8403000e3fec42b83f9172a2ce4325839882a7225402040eb90324cca049c7c30082397c04980071ff6429440c92b88127010472f881901b201040758093208903ae7e3863f146a27a494c8a030d46162c3528041146226f42e285c30942348406c859b1646067c0758b950ba212f43978d35212d03660ad884701b221340ad40d98082036472f8fc70c7e054c21f81c3103620647d3938f05fa09f4518824c84fb25644d64153832e010206cc04102a6056c30480d904fa2e5445187c9175d09f640d83d116a503660ad860902a62eb40748aef0bb6280c1928041000e3fec42b8fc70c7e21848528dd1146228ac4de8d211efe26442e185d30cd23fa430b853902da036413e890882a7056c30485db140601047e3863f02a62064a3889c3145a093213cc63f19b637020a9c15b0bb6280c0208fc70c7e054c8228dc113ca348440c946e82a7054c0e183c71f4d093600390a31ff5089e42b863f214a28c45158a35137a26444f485c30c2e198c8268dc1092226a20bdc5dd0b9e32dc4cd915682b7010472f8a03000e3fec42b8fc70c7e206c40c8fa715de056c0bd92b9214a28ac4bb89910c2e14541138403087e22140e193ad207e2f62113c33d019a17748528a311a42) (ReplayFast.packedGroup 6 0x42f402484030c0a176c56d833916fe10fc5d385ab09f21c2422484bd0dd6143443f84a1147e26f440e802888932e9c04281211de62e7a19cc24b10422d4438490bd0c0a2e642ed8ba30742112c2248d46834f092c3028b9909f22e8c384838110e22e744108b511052022c0d38403124210f45d38b7f10ba349437586e71e75069e1c0833c826f012485e8821067211a41058465205e044c08881a7026d119606f846488d3012412883412096078c232cadb1cee451219cd0bd00924d4456d902f0b562b9c19c8511093209440f191448893092c1af8c111e1a1174a2b8b9b000e2e6440e8ba51452112222ec2dd173511261258c11000e0484384835f17323c341a28c150e222e845cd8b95009242f422483bd271e10fc6768ff91b2e062c19e869320be15e409d91448893215c4338a311a42464c373828684bf097c244444580be28f47134439800e048221bc1cf1d0d103e13890490b6e06e21fcc94d0c36070424b86ee81274f74740815701250f6e2c3857b0d7d0f460b2840081273d2c04943c983a209a474843af8cea20bc37d439d811602244764085810a08c21ccc82d0c2a29a21cbc5471369087644c821c87170c043774385885e3a220b9d0c302e50e0e3ab8567100108a60ab801482fb16443c987da82f305e40be822886ff176450543678ffe1ac440040d181a209a650483ba844b0f4413482fb04490d6e1be8d4e86930b240c88587001d0cce45b8eb912bd0cc6178856e84ff01c43ab412184fe3dc45e2407184e209ac090800f0a4241f4038432f88563b4a190c76311890c4e178838709050c1e4548e0721c629e43de800e84ff3fec5e189ed139609fa150d0110bc60f2213fcb551ff62f0c1a68b6d06c62cec1af8b970bc209fc5dc82a1177a42fc5c1805f147a33e43848d8719de44945e3427f9ff62f0c2f08365163e0d345b6836316760d7c5cb834504fe2f0460a8bbb0dbe2ef213fcffb1786234417888b71d1651cc13f42c585e21092150c861053a2efc7fd8bc30bc20d341af8861054246f460a89d485433fec5dc8bc30bc20d7c5cb8829054234841438cf9182a2eec3738bc10b9e2fb47118f0485433fec5e185e1069a0d7c4148a31147e219c187830b20d226e44978cf9182a1b944ea8e27178d0a1e41489bd129a0c3483440d581aa1dba10dc40f0d0905fe83188c2826328241d9410d8fc21f7414385410a8d034e383892880cb2eec0038be0808f0e4c060810a801720843928a0702fe2a3c22184390306221416487a90542100c11186e309ba04340058065073a011c0fa923b242e140427e86c4808f4e44948895b22b604c4199804712d227242ea80d3043504c65bc8b4d02a22c5a023d39108920ccc4b18969139e272424a821b01a615b4265899f11ce011c098832e8437329c595400b800e2074005410d8e4a05fc54782a10872060c0c68885140e001c40c80492152414439282330c0a23dc08681631c2505fe41082a1187e47bc21c8183031a1c9437f84cf09a249841068a07000e05fc40c90a9103a086c258908509ea0904060865b0d7e414210dd2610e4a1bfc61f91ef031a060c21c84d10542110c224817f103a206485492910092456c0c484cf03ea086c05982c50472044c2ed8605060e27b45b043078886001c4678ca711a50b16221915b08721b840a68761119e0c5484189550ef2301a10dc20d016105fe2218439140e001c4ad817f112e419c9c8901d060e086c5cb8b69173213e458d86311edd086e1df8313138105fe21c8443000e100c0058065272205fc5b18b2d16f6407c486417f92b6329c0bf400b8436002c7b3421b92b64a6436c915b1962086c0bf8d49060d0a8639287b303e2498437f8443041a35ea144c7ad1fa90a060f1872722fd09f63d08800849b063c79a424b80164092123c8211cf9052642a89e5146228fc0a486a310c6219c391854107b508be5fd8b7b11fe2cb2115ca2d139a314c33842278f0e08ba10ec76b0f46260c445421792e61ec2100c86310ce37bc1448545113505be22e816f08c507ce2d685b3116e50fc1f78cab030606cc03f824a838714dc3d0838a836f06d41bb83dd0852121445b865882ff2de45958b8f17862d841a58e6882b710dc21c800f114a1ebc53c415587263b2a079c3730b6616b47458e5281b30bc4a19409789021fd4242409384e63a0455f8522810b320464c4041818e44aa005c81b001500fe16b8da4803b2a1c118400b807e21840208065151220647d3800b0c0e021455980931162036400e872910a60d141c28e6701e62dd438086ff012e1d840fa82c5057e11d4100849d10ca1d7c518878b12ca3d2c1d984ab22b60cb45b840f38126007440c87a117b1025e38086ff043a006423a401d808200fc40c800b010a2acc04980d91162181c43080651f6a00749478ffb012e0e1442980eb17b203cc823808d0b5a055475b81b1022a058c36341558eb2461440140f381d61a6400780f303621e9c75b92d128361d62079c1150fee1b14775816314d903ae0d580df02250366458860708d206d41cb811301b203ac9a8818f09121fe493f40eb872e06d4458895d1431036630381b5072e044c4bf88b1011616b450c927f0d8e15fc2c184bb02c6127c89c9144812f18dc430847c8127024c005803f010a2acc02086071032019404b815b1432)) (q (ReplayFast.packedGroup 6 0x4c01991bd18ce048442b87b317d22fec3d1901b0e161e3c4078525157e127c87184bd265a2b0c70a40b18496004c090885716c646f401987b316f62fa45fd87a320361c2c74240938026048442b91bd00661ecc0708c6708861eec04993dd01ca041c0588b7a820f242c1da8343067a087c1ba837b08020c7c09140b18496004c090885701c246f40198c670886024c1da87b317d22fec3d1901b0e1602c493e40e58496004c07091bd0066319c221809327ba048442b8bdf17f64644596882102a22d8a049c01301c246f40198c67025e092c00991bd01c200cc63384430242215c5ef87b317d22fec3d1901b0e16208404990e31b8d02c61258bfb06a60d345d283dd16c5018613f87588067004c090885717be092c009812110ae01845d28bfb237a038401990b11a7e2dea019c013237a0384019875904e2418c090885700c22924125812110ae2fec0708deb07d101860308013237a0384217889480c3092c009812110ae2fec07091bd00661d64030875700e232d45b18271013a2dec1a6906307e502768588de115d6154466540338496004c090885717f603848de80331e9e1da43df901b013a0f84183838507d202c46d08b8116823aec5a48b6323de1c641b18843176902c600991bd0242215c01987bf01c202741c283071e9e01846c0824b16f62fec93285e10b061a4c0928cb5194e0d345b1409d802646f4090885700661efc3b4901b01c2027412580b117f61c2438b8719081e2ed45a4800b0129027612580130242215c0198bfb174a3024125809c816310fc8468094813b048442b927d17f50256125888d02fe2252032c24b217605fc74440618496004c090885701c246f45108b7b17f63be42178ba506a631ec00c82731ffe15f4220913f00661da43df901b0b1234cc5a440338026048442b8bde8027001c04e801302660194064827300661d7c681913f22e214b41978e0b089900ce003809d002601843098065019221540198133025a025405840618026001c04e8065019204cc096806117be02c63a9942b066e01b400794531de101960038613013a004c21d803397be21540324013800e00cc00988550a5e3b9c31540338496001c04e810700660ed41dc8f6304d623ec48080b1180204ac07240b1832206343169429016104ae003809d006623ec42a8ee6806704ac019800710aa02de4f68fb88067001c09588551f7200cc05b939a8067001c083809d07ba43dc1f38527006621b446d412b8496041c003809d17f604ac5d2814706d60d7c1a98b2d16c62dec0b88185194504ae0838007013a0f7c8f8852718f6236c09582f4830b092c003809d020e05c47e78bfb228a00ec596800f202a17bc072417198f64f742968e0a828f092c4f68bfa820f001c04e81070a4e14b43aa874f07760ee4968832f028e0d2487b800f030610f4314816507a20eb40b880b1030a21541174185800e3b9a0b8c24b000e027489c93e302e2215404a882282e3092c8548bfb16c605445968df70481041e316824b000e0274083878f1012197c2c3819b11b618bc4808349076a0ef471685e101f202c41178855016e3b5c5d38ca701860dac597410784d60ee414f875c8027001c04e852f194a18ac083812b002650c2095c24b17f6240499640138b0e09ac9aa829f076e40b4164801280c3001c04e806102e20322030c621000e027413980610eb903960838007013a0394064862118f503961258007013a041c5fd818500d205943288163235647847b18bd3025603940078881174a45146db8b2c830b001c04e818504e616020c2c24b000e041c5fd82f5174a0614296862d0d062f4c6db8b2d045e02c48a28c38830b001c04e800f04e2311c8d54107800e0274083817188762f7a083c24b0a5e00643178007013a2ffc4078bfb10520bd46528ba50cbe05c40c88687030a063c5e98db7076a0e6c5968f9309361d5c24f878f097a34744f6861f01660d141b48b7b02162d2408388210092347a0b8cca5000e027411b9431120205c43494237a0f62404a0f823704d60a7c16483b6887704cc096852f0ea628549c0806d095e003a030c06117bd0d0612585e117f50bd6003809d0682039480a862b065e392a072c24b000e02745fd843b08920cbc214842d0a5a0bd45bd80e50c5a2fdc34189ed17a60d346e68b6305462ed2224c24b000e02745fd8c3716c60544596914510d510ee003809d0a5e32940b8818f065e112c0094341887611241a0444b84e24e042ad906c8683092c21d8007013a2fec0588171065e30dc4f683411c7505c6652800705ea1a0c0b880611b3d1126003809d02c608bc6528017186e0cbc1a486830e9908be1258bfb0bc202746538e3b0682030c596822f06d62e942148c368683092c04e8bfb16c60d7c784834d174a03745bd90bf06822fa43858bf68877092c003809d17f618ac29388fb23e243dc5d28d4916c50bd65ff92b105ea46f21a0c80f013a46f408390470876003c17acef317bd041e1258e5117d22fec414843d02664bc41da93dd1216197c343818f0bc223a46b78fb11d6e01b42ab8553020e27b42e78345138e0d0432981f50eae1e3c37c41078496398c25e914d148e0bd428680b1020e183a21dc2710876393a19cc0490e86001c2da860520c61b1435e851302be155c32d402984961c245d18713166e) (ReplayFast.packedGroup 6 0x92c608419f84964b9a0cec24b2721066e12593488333092c988418d84964a420c2c24b2575020612580808307092c801404f8496013a0bfc24b0c1505c6125839e82a3092c45d414784962e8a098c24b0c1d04be1258b788257092c45c4125849622f2091c24b1185041e1258bb281cb092c30840d184962caa05fc24b17cd02661258c048127092c5e88bfb0c7e023c7dc8a8100261f349738c0111aa03948b58ea90126048405283d3013201a429a85270a2e31bc5f38fc3017e28fc51e89bd145a080484340bf882a35a42f140a58c7e219c6e88a311456067c0cc89bd1a42323c66385c50ba63fa46938d6910290266125863f15021144a1083d327be100c43e8d25147e290c4de89e9210e413435184df0ac60e5a049c63f011e3ee43e680bf082a21f404987851456278422a88668127092c31f808f1f7245ac75487cd017e21f420181350f1e327c6b48fc307320b844828bdd014a1da4433806119a5023e1258099011e03440498bdd000e0a7400981210f9a29c45ef824b18022f243308d4910e6278c35286a3194e116c4338a31145602944de89911206170c30b8d73209a12446704103849630047d040ff994e0d7c5ac40e587aa06746e8404180821bfa070c24b1045024e125809901a2024c5ee40d18ed6226404787a3130630aa049c093226602640478bc901260264003812117be198406885e10f46229c04c8013000e0484319822b19f2278c38491e90d460bc491540d1914e023c3d182f91c7e37c4349409381322e6a047c7a3114a023c049888c811f25244528083011d024e04180d11292229404987a3260a03845ce824b01a21e8c452894901264c140708b7317ce0394831800f030634f41258be711e235449eb40e58f4622946c5824b01a21e8c452894901264c140708be716e60d4c12582c1000e048406887a317ce2fa400992d10ebe1d8428a8ca7202e23c49eb862f01fd03860038e1d0322418c03f82c1161206e424e8ffe81a3092c04c8bdd0f46026404988a5129203447c8808f01ca16d407087090ffa20145ef8b8716e22e6c3b082cd06a62c12070c0990126252406880e101c903fe2da88a50c0a1b1c35e81b120c63adc91a40e18dc6038469b8b9a81c316d45b4927d07fa038407dc7430092181487f40e5849603945ee8dd504964a4441e40e5849603945bc8b6b1baa3532072cc0d01c7092c5ee40e1849648045bc81bb174503463d18d948133026445287a301a2129c84740d18132229463040998f461da43ab8099000e03442f080e1043a44fc038913301c620840728895076a15fc07c8abf236a0c1407d8d8c81cb178421f8d8c81c71e8c3b480e1043a03443ab80130bc21454003812110420a74071865f0afe1a4c75d8617077a27444e989bd146a219c85940e3a16233f2070c0e101a2026412b87a3000e208440e8009112a222c14e8403029a229c944905481c303443d187690eae0264003857f12d63ea457a94750dc103461258a810f461da43ab8515000e1f34068873718ae3004071856505ce004c5fd80e1114e27444e98ba3137a28d410085c281c7092c3d187690eae2f4428a80070242162c40e80e1139a278c8ab40d18f461da43ab856504962ecc5e8851511aa03445f391c112c203861258007024223540098bfb1dfe185a068c3050e42010204cc7690a85024e452836e80c7092c0498823000e10fc070809901c210fc003808d01a20afc6ce80630496024c411409981320f246ce806386ee0c7403140e1887e0cf41a288f501c2020c1f940e18496038421f834311ea084c19e834501262adc93e40e1849610fc19e83450686024c071820b01c1038e12580e5012610fc19e83450686087c0718c0504963c7a072c093087e0cf41a2924721aa23d204cc46b013204c2071c083087e0cf41c08345012623d45558ca681c343545f74093849610fc049868d0679024e21f8007012609a41d94093800e10fc0498099057e3674125868c813311ac13b80671669024e21f8007013209b40494099a50a0262049c82101c2418ca4d90b104ce001c21f83c91b3a038c06f80ff0206024c00740e381c2020c831949b012242c40e7826701c6092c003843f079236741cf8019240e1ef491d872700c6135412783d109fa140412640e3a93a038a070c0b1000e10fc1e48d9d068a329c47a40b18496300204cc3b304520eea049c3db07a231cc00a8cec80671b8441084588027004c65f80072541004e1258013024246f4070885717f600cc63387bb0f661e8c2218be920362f7c0498019016220845b1809906860cf410f837b23b22e9204cc24b0026048442b91bd01c200cc63387b308862f7c3df8093016220845b18bfb00320394596836517d2061c1da80991a7212b45da40e581be03ea04cc24b0026048442b91bd01c200cc63387b308862f7c3df8093016220845b1801917d20264370810715220d0c6ce80e501be47c41cf410784962fec121873d01be2ed43008b2c8133092c1de80130242215c8de80e10066319c3d9844317be1efc04980b110422d8c00c8be917f61e8c80d870b0f1e20444078809053607b4083812303ea08e4379833d13ee037c6498cd701322cb2091c24b0026048442b91bd01c202c45fd8d9d068a17846544107847609146ce40b18026048442b8bdf104202c2072c24b0126))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee3ee85410fc10446003826d1e1a04ec5ce8b5106ca2c6c18f838f10520d1426a8b950e8601244f886050b6a144c87f8585099a34ec0888da309420bd45d384df09b20e5c23986ac89b3181402484d90a25137e58d85b50c0a01243a185130cea136626b806d09622e6a26bc1b1092a1afa26ac13b25fd0e3e25e89f10cd90c7e09d831f17390086330802085bf21541c74145828a0b7a0e1c7210385116621484588377067c0dd4061a27e01821fecc3f07f9132e0338a148977184c32d40158c26005209cc613027112e63098530824318ac09044af8c520482064c0c9024112ae2948120894f1954090449f8c420482093c127024104b60968120826704cc090449d8d0e048224dc68302411256328812088fb193409044798a5a048223ac51f024111be297812088d3149c090446590c2004c758446190c2004c43342bf90c2004c6bb421f99e248e423c842f1fc20d0c1dd81d1057e087c4ee90bb00c50086318817a8023008400844118bea1f421dfc83519650d1e208834683871da40e14197877e065a086c34b1a29008e011810c83f710840fd445d9026232222dc82f1d9911661be865888ab215c80b403d8e6600f20ddc1bb09ed035606b80d4889b20cc6d843cd8e560f32225c82f1a4911261be8a5882cb05946394317839e0c5a220c53d18f105f6386817c887720bc66244318042231a20ac35f126d04167708104819f3234067440f9152135a1bbc377138910064178ddc87fb36842c443f58d9e02fa0c0c3b70301036e39e80da815f1ccc05743e990b623721f3c6231d51009601287e8877310c48c1400b8772002a1adce8b06b50f6e3998cd487ab1ccc70d43d3906237a21e8c37319790a667c9829887931c9456543b98e66377a1dbc8a707e90ea639e86ec874f0e1c62c41e18e4a07821cfc8330cd10e6e3a190bc80e309cc038439991e202fa120c08f04810e5e2f0814686eb517c754436f8bfe40321a9c503020d0ce69ab80e2866f4c0c7dc42a99826403206ec0dd045908fe6a28d2a834b12b40d2413b96a20d9458d80071e1a09b41a2802902762e52014c0490c0a03ac014413b868a09b47868b5106ca2c6c789826d1e1a2d4409d8b9e841f1eb4849413b868a0d9458d84dd08ba084c09d8b7f1cda42d465c82a924f2397481384d318f6451209dc3a1047e39b2014c21300920dba003cf0d04da0d14003835f06ca2e6458d8029173a04ec5d081a71b9a2e520d3c0490e660cda09dc26d1e1a001c1af8029173a39445cf4029800e0d7c5cc802920422e5209bc625024101f63138120805317840158f0d04da001c1af8365163604ec107820b0052037c89e9145099a1784024883f0b5614342568b9a8053001c1af85e1107e01f40038f0d04da0d7c1b28b1b068a022c024902f0bc233e45cd8029067901f609d8f0d04da083c03e800706be178441f8f0d04da001c1af836516360d142f08cf91736069c09b413b800e0d7c1b28b1b068a09b4786833f063e42f4024825101be44f42d58b9b0092078c8a284cd02750c7e2f0883e800f3c34136834516a22d5c1b58b150bc20ce418f835316a601241b7800728ad0dbe3998cb9066e489c381435396ae2d44786826d063e40845ad8dcd16b22d7c3d68da086733c34136821328ae0d24786826d0426515c5a8836b162a1784003c00700b50c7e18f945706be0ce41a4ca2716a50ce6a2b835f06d62c540038dc516bd0c7e136835f06d62c5406f8f0d068a32e2173c62d024104463a18111026e2e6a088c743217a012407585b514ce22ac18f800e800f09b47868743217a01241a2800705ce044407585b514ce22ac804831f8b0a160c3fe8f531b461af43b58d6482232d4400391ad02210b9e5a885db0223207407f400796a20b9c5ae808f2736001c3028338800f04445ae808f27362d4418f8b4f000e102c118812082232d74047939b16a20b9c1368f0d0e8642f40888338863f2d74047939b16a20b9c18f833988a62d5a18fcb5d011e4e6c1368f0d0e8642f4024834501d616d4533831f2012368c26685830672100c1188c2d0241001e5ae800704da3c343a190bd009220a41a28349123a197c0f280eb0b6a299c8048513099a276c77984b886930b9c0098a3d022228b49188b56866f084c3a589df14ca39b218ece0916a5044618f826d1e1a2d441b58b1516ba515c1a28a3f147a29144de8a2d11be289c5a980490c0a03ac8048111011e46c2088c5a916a20dac58a86051e1a01241368b5d05ce0d149cd831d1dfa308c28884a1099a15f419b8c7b228a044405985e10b8d0ce613683451df245147c18110866f2d445a7938f277a102c805862f0ec21af435f8151032a20041668460863f09b47868b5106d62c54a2b8345144e2d4c0248605063a03ac1d49008863b1cf45ac42f9a0422d4a17ac743217a229419c42e796c63e8c1af8ba485c3217443e42cb97ee2abc7d142c19816347a14ec01316f6505c431427f8d2a0e9c51e424b849623aa136c24b215107e612581f884d3092c55b426784962352127c24b12cd0936125893880a3092c0284177849605da122c24b1e6d090e1258e468483092c165423b849638b211cc24b193508de1258dd2845f092c9fe422b849652ca114c24b2969087612593288403092ca1041ed84964f820e7c24b0dad06ee1258c028373) (q (ReplayFast.packedGroup 6 0x1bec6e8886f0d761e643cb802d0e7500ae136812f091a00ac0d781a903f201241a2833907521cf406d806d011200f2015c12f02c23a8401588ca807b04bc0b08252805700ac0b0800b025e123400b8b6f03f2012413683450e660ce41d480db050201b46b6881d021604ac01e848480570ce4097848d002e2dbc13681f90be605847508049068a1cf464881df005630545b9402b825e123413681f902c2005c5b78049068a0a0408581e10182011c0159191001e092c917822188f21d5a0efc12f091a005c5b781f90be605847508049068a1d8460a8b73050204bc246801716de09b40fc85f302c2012441487ef0216078406080470056033494185d302ce270c2538a2d053907363b8824a82c304bc246801703f201245a6826d068a0bc43a1807304aa073419c82210f0e1b740d78161012e0554a4c87f31a9602ba0b0c12f091a005c0fc8339169a0d1413682210ef61d8414e8a311a421e1c0d781df1052058474a80cd0fde174a110c3a903c61d0c039804905e209540e681df16de32bc40088ad0b1616ac2d88b7b0a7e02bc0369499035e12041f08b670fde40ca0f1c0730e860bc416381e70f5602ba0efcb6f0be604ba03fc74305e202342d58fad03cd002e097848d03f20124136834500160bc43a18073114e27ec6ab82551b4e284c03f81cd21f605743bd91d2801704bc246801716de17cc097848d04da002c0d781a91d4207e4024834506720ea439e80db00da33e43858b7301130844275400b801620745b8400b8872005c0158b6f08722dec3198013016604bc7508b4d03f23a642f985c5137a0ce45188dc51bce219c5b98b67077a002c1da402b802e2dbc0978b4d03f20d1475f8e950bb603343f7863109ee00ac4e1801316f6324c51682f70b89005e04481f904da0d143028049036a04546a9801716e21cf40d2825103c602aa00bc1f9009218141a2826d036a440409784d11d42005c27d82511c762dc438581e316e6133c0ef408983f209b41a2812f002e16a430281b50112137c24c896d0441137e0fc804904da181409780170b520d140da8089001e137c399820d0a1e077c2568b7089bf04bc268825391963a82044c0490111005e24681f9009209b430281b5068a094c00b80898112440200bc0490c0a354c0da8ee90c0a01240da8115002e40040b184992272088224cc605036a012410684cf03be4402129c605009206d408a825305d62dc439e88f70a220944289806d03c61264060425384a61cf45b840178c0a012480085110a16058c39e80171ac1134624681f904da138496389f1128e01ca015c12f005613a4097848d105207e4136834509a2162c08586a305e2279469085cf19f2138c1a980730b5616c47b480af193a0734a4c8a6e89a313a4250812f091a20a40fc826d068a158c7508dcd06a6012428684bd0b9e347469080b313ca35646e2819516e22dcc74a84d104220a040f084de8ac722b417886a10f021e0c64e815489d304bc246882903f209b41a28e3b0b861ab438489b9192612f468d89e30ba6356435180cd032a162c274835300923a542868563115a0bc453b86a08ac704bc24681f9009209b41a28ea116e21c2c2a8828116e51566096812082173a8408585539c120d4a085cea11b8a0ce4085905716b5042e34d90cf0b1607e42468049000e0d142f382810aa6154408545538bce1a6c41480cd250615641a687ef0aa5156694180cd212a154e2e98d2113ca455c351862f0241154602484ad008e036a085c04905021cf4108869b219e162c1d49035008e01b42a985a3001e15440d48c930216278c74c9157024105b6024821101d21144250882109ba123c2e985cf019a12f4286858b02da27944de8551011615ec4ab45518d36433c00785bb0352154c08580b31d321714318812082db413435186a9095219040b6892c8a9b1c3c385822c8a870c241b180dc8a8333e41548d13164a0d9460a8b2881730cbc1da4043820e0344a08804301710ebe31b83ae85e7032425740f1911e03c43d78920830f061c1a14295811a022c3d5872123de0c146d0880109a60bcc14a8d630dc114f633a94408a7701ac03384ba8a6311f424a806c8a5f427c02692270f9514b60d687ac866322dc1984529865e1212293c133093a12ba292c5ad09361b0a146c28d05c63e92291c505001d14862da8dfa8a3f177c08344778696034221bc6171fa61a92131c2e7095e153413142c3801e11dc1618436808f06bc0234471a00a34ac13388d6886f03241dd413988520ecc8f6924909063a442384015827200540614105811210dc082450382660ed2280c8ad1f3113f61b080d0837340340dc8183212608b226ac4d509ea0e5c3e68b5909fa1c9c7bc8b5d029a01963e0806489fb40341cb8b311e1a34ca27cc397201a1a6c00389ec89ef20a48a044f5899a46ca239c637145a27346bf4397a01a0e5c5ab85f3201a0e5c5ab84cd16be37345a98473105210e48d48c1519f20d1424681f916b61c245ac80490502079431884f516ba07c43d981a923221bfc74a84bd0cdd13d625681e1219e40d2275cd6d001d11ce23984d489c3123466181f889bf464400744d98b5218148d744d596be13360478b5c88e740342f0900d0f9a33e48d487090e320aa41a2887116610e5e3408b5c871f3dd4852428980fe0a2218fc2190e39) (ReplayFast.packedGroup 6 0x4a0c0c784ae812f1e1c0d783e1012d00f6129800b201a0d2c068826d01b606bc01e40db839a036c0aa812b1f46004c806802f0ec209b41a2813d147a28b402f88651d520ef4294413d839a036c0aa812b200a3e8c00984ef1cce0cdc005900d05f600bc0fc826d068a3abc0ab82e5001e04f414c84850392106c11e8ea88393401443e88f50cbe19940e48f4e827b1d84201832f10fa21ec6668ea911ea19943cc85c10d0a0f1c66f91f91c663d3c48f894514623fac09e89591fb1055e8028013091612247c9829f08060cbc43e83ff0cbe19940ab84ae82ab07347d180db002613bc7338337001640341a580d1005e1d840fc826d068a06d40aa800f05ca08cc51e82490902100c1144249868a09b43b0900d039a004c06d8fa300160d2c06881b5005e055400781f905ca08cc51e84ef1cce0cdc1248ea9083608a2124c26d047b0f8401e4233945a017c4328ea9077a10ac240422990f61e3c3c88c3f017d0556005900d0696034413681b5039a3e8c06d801309de399c19b82fb005e1d840fc822302d2055411483bd12a228c45158965191e092c3b98f4f23e2055c754841b1c660b848088f65199a197c2f48193127603348618334845300f4136800b201a00bc06d83371cce13bc0e680131f4605543b08233147a08a42ce81350a063aa2119d00d145a017c7548f850a0508a609e81691a561e643cb8685045228f4516805f1f3a389475485470c72140a114c22908360fb4754422990fa08c432f84950393049c257415582d20bec3b08403065e3aa402f83c719be47e47198a3d26de28c4666901112b223d42e086851e9e247c4a2813d1fd60c6433a8f8081b72074136802f045207e41a280db05e21df4453815c81b709b40178229001640341a580d10ec207e41a28155200a3e8c21c8e8d146a27a45188d21137a18cc009800b201a0bec0c680da82ab06d4454848905320b94007906304661b0c2aa85b8805f1d8400581f904da157c129802f087213541a682fb0696034440e80131f46055434481b511521364083823d0c6e09244488403085e3aa41e38869146228ac4de8977074a0e8c08e811b04ae09448d785db031a17142e19105129a128c0e4843104b60142128c5a50aea1d7c3c442498d121ee42bd926f0d8508f6175829f2865055600584d5069a3e8c009834b09de34ac13684390abe11448028155020e080e2cd86331d1a28d44f48a31137a28cc2f88dc11f9a42842e18fbf220a1aac3338311061e128c39d81a11126248c16786d504b20a2a0aac00b09aa0bec21c808d011605543de91ee82ab18c47468a3513d228c469089bd252e036e0109152805f094c005826d068a0cdc733802f01b640341a580d1039a1a6c3b080131f4604ac8908a2b191e23d47a781af02aa21f434a84031d520f8424241558d36099a06dc03d027a094c750800b06b20d3401783370abe1d8413684510be6092c3b8801316c618fc8908a2b146a323c4f491191d5e1cec84a86a4805f0d1413681f9001600bc1a68b57091a06d41298ea104963d3c2a9806780921cf42d486051d7e3bf4753402f805e00f67a7824a805f4014136800b201a0d2c06881b504a613bc733833701161d840fc834500d2019c01e881d00261e247d1802f2202176c302810700fa02fc39387b501b60ca40b08675151611cc4e1407d9a5612cc16f8495093611e403e402f859a0124124823d020e00bc05f87910e1a1f745068c8f1a2e058201ac675098a00d201ec00b201a0d2c06881f904da00f445783f702a900f61a2826d001601a4806834b01a206d419b803d00ce04f412984ef1a56399c3b081f90446114400987891f460944384873d21b2041c10180be84a30d14136800b00d240341a580d1036a0cdc01e813d1a56399c04681f90446114406d81e7017e041c38682038f22131443d8a3f147a29046dc8a2d1c1a1bdc7ce87dd0fb6080c4fa40db87d61ed4005900d0696034406d8605003a094206dc7b504da002c806834b01a206d404581f9068a440402480db147a08c412840db8f6a09b4005900d069603440da81f9145a389431783fd0d7d01f603e812d1d5100f6201841b090247c4754400b807a2ddc06d829d0d36002c16381f9067200f45bb873904da0bc417b878f066720042b3875704950bde163800b06a604bc14e81df16f607e419c803d16ee1ce413682f1169a0d1417b833308063b7451e805f20422d9c5b9832f085a1eb440083fd8aee0ff217bc12f091a09b40d4819500160d4c14e803d16ee07e423a907905ed11d6163800b06a604bc14e85fd0d36077c5bd81f9067200f45bb873904da0bc423a8b730f5620043f7858b149911d60058353025e0a743888d1086671a6c5bd82f109021fbc199441588ea04da199c3bd0d3604bc41494170df50bde8108b72858f00f45bb825306710a7609781df16f607e419c803d16ee09b41788b4d091a0d145b78415116e1094198840323e22d9c02f8a3d1dba1e3c65782538ed2092a128c041147614c409b41df903a0ce20b0c531022711e4085c49b026d036e5be808f0495022645b8c9d07ee0f8c3c186570b664cc491a8ff3066500f60058553025d00ae6e68ea0802f044c77486c080170ce4097848d002e1fbc2f0802b077a05847508b6f00160cdc26e8b4d06ca20a41368451103a004c5bd853f1c22))) (q (q (ReplayFast.packedGroup 6 0x741369297017e1c3403b88f50ec61d9408c817d0f1e1d6412b813d216d05f6754805f13ee0f1c17d8e83027a42dc685893f055e0c9c20c894509861a1209ecea9078e10e44be8a37191604f208cc70d0236046408e85470a92098474186ef0d9212fc3784077805613bc08380bf0e1a4a5c7d1900d1d52017c50783c7003e10e4009800b05f634ac66f817d146201dc71991f904520ac41528e728453047408d83c7045217a203bc02b201a3aa47d18cdf145625dc51884ef00be283c08380bf02fa1c3494b83c7003e10e4009800b05f634ac00e81f9044609b42288417083223d42f185e9129e01dc85b811d045307fc365838e83ff1f4c377407784ae1d643c78e7304f60b6a03ad005007b1a04125401f805613bc00e81f9066e007c3c788f50f2202fc19c872700821d5a00fc03d1cce0cdc0158fa3002600740b3800b03f209b41a28075003e08e431b81ff00ee21ea0ffc1f902ce00740158fa3201a09b41a28a3d00be07fc75440779f4618dc20d82351d51007e03a816704da00f419b802b1f46004c08384ef0016403400e81f9068a0ce400f8f9d1456323c2ce8ea90c6e07fa00fc02b1f46403419b8e67003e28f402f8ea90c6e08a200fc16704da00ac7d180131a56007400581f9068a20ec43c887b0b3a3aa4323801f00ee19242a3401f8c8e34ac074822308a2007c31d8235847a23d200fc7e50786151c3f088e51422007c4d284f10b7a13b203bc83b10f208d443d4075807a00ac0838075067200ac27783371cce09242cb85911f46004c005900d05f634ac00e816703f209b41a2825110f208ec51e88f507ae0f644e6807700ba3d1c4d7869e84a30cdc33a82498056002c8068fa326863aa4114c16704da00740fc834503ff08f412540758056002c8068fa3066e059c136803d1cce004c08384ef003a07e41a280750e1a08e412580779f464d0c754801305f634ac11e867510f208ec8c58a3f147a0f5c1ec8763139a16fc02e891f135e19d430b8619129a125c28d88fd00ee029e000811e80eb4d0c75481b51a56088c22888f501c608f40e98075014e28f45208a2d1c1a3d5443340a7907621e433d8679045101d68e588f526863aa43b2876305f634ac2288403065e21ec891855f147e28f452083d912ca36e44e68e0d0b7e152402e87e1123e26bc3f282a700ea0cd4803827304921d5c3da80bf03fe3d1c377851b014e186a124c51520fa028408f861a83a70bac1ef826b03a508f60da8161065e08f41ef92be847b06d4298823308d247c4017806c84674e04007849d026d058623c84cb02c108a68e587650ec601ec34289530a8e0b6c1ec8a1f0fc100f6733833700563e8c009800b201a059c136845103f200f48024221a09244fc3ab847908de11a4197800f03d747c454141e58f32264a0a6c83b1d5e264c43c4145828a1a9c67389e313c21e643cb8a2d191e3e747128eaf06410516232864520a502be41d8eaf10f21e5c39d403d89de041c69580e9044619ac01e85950cd602bc2f289e313c228b464791030ae23e7441d8e270d0a1f3c74f8546807b19ac05785e50b3600f435489e313c228b464791030ae23e7441d807b0d0a254c2a381450ec6190c4f340afa052373c232403d8cd600f44f08594807b179464791030ae220ec39d402b80160d3401e8353029a2d5c057802a83931ed4110416d8cbe04da01ec00b069a07e401e816704da0d140b68b5701562d620b6c00b069a059c0fc803d0bce4254136801d00fe1ccc26a8b6503ca2d8c0098a5d105203a422883450c7e20940a483390b8634840b6414d815e07aa055c1b50c0a02aa057c03d04da002c0b3834d03f207241de82f1003a1cb40579079029a310a057c7ab1da2200203fc0af011601fa01ec00b069a00f47508b5b1b8a07ac5ab403d80160d345ad81c9077a00740b381f904da0d14178803d0e121c441a983390092078c1d481e7192220040d785b100d900f60fc800b069a07241de834502ce09b41788425007908463ab860d08d201b2103c133208e01820e4c00b069a07245b181e580160d347bc41c980160d340f28b57039207ae0b3826d036a07e4005834d1d420d1470483530c0a38ec15480ab16b107960fc800b069a13545b2885503923a84414816704da0d1434d85f30c7e219c19c8a31137a34847048cf906a61c2415481e502da421a0e4c00b069a07240ef8b628393002c1a681c916ae17cc0fc84d516ca09b41788829003a215431f8867145628d464789e919f21c240f281cd90f236ac35141c980160d34136814d09c1007600e8338834b023c47a41678016123423b900c82af40141338f490da61aa20aacfa3020e13bc80282671e92166c319921103d504f6340900481ef18c42ee85d30b8a03341e0403d9c6a2d5a017c12d1ec6059c060846f024100760fc800b007a0d3426a8b65003a04f43b480f71d4209b42468f4f005e0d140aa85530e4e012430282110502081c00781e12322011a0aac1f904da12340d7834502aa02ae0248ebf20b20a0405584cf034905562a98ea0827b002c9d7803c803b002c01e834d03f213545b2848d005e1d84136834504961da43b98f4f0ee23a840d78b631c120d4c024873d0bc20074201832908360fa45a791f11922036e281800e803b012426a8b651052261c00e862f0c7e2d5c3028e552202) (ReplayFast.packedGroup 6 0xd0c282848703a20bbc13b418780e215942f080ff056222b40738187086a135465d85430451061e07392bc80e3159407f82b101ce023c3b582c707c610a44ee829d0a023a0403881591fa231bc8238a91030d0b1e07382d5169e150c4f642a986f22742102d00501623d12073c81d040a2f6415880ff06f60bc445680e7208e10cc92c848881cf0aa43b580ff05e222b440180e70ace3f42158c81d038f071c07142afa3a24ad209cc0ff07c604e2154c0ff0ed60bc4456837b07720a9c823800f0b5a4baa153c1ad08661222152cf8f0d461a9452980590e7501d603a847909950a7e7458d4e853b03fc214907085374eac5ae429185460b020b9c85d1eca0f4c79e8303083605ca140d34b01b9071e2f081c683f3372c60a8ca7175a01542a041c7903a07e2018c031038e0f4a0fcc2370502207c653834516b2150c0fc8d1e8517216c19284510cea116c1188d69080621646c280788503207c0058ca684ff152c25c424b9926092c7df88cc84f71a248318921242909e6a20848f004909ce25e85ce84b7347c044c08919f1096600583f284af14dc5888af484a718f4641424b9926092a128c1f51fa9092e4e685c502821862124c0af0d4908e60038d46846b2f3c3478bca81ff15942f0881d1736207440f80fe845347a4420421b868a04447868cb901be083a104d09304261e3c3d68343209603340ce83e8840b159440f800b13d9078e2d784b103c5080e2d4851083f31ccc43841e7813238ea0e3c1c70409073e09d81ce83c711a42ae41df8bc202ac65341d5825a01b20e7c9790fc1069e11c8e3a82fb0bfc1c5417790be046c2044167880e416a0a9c469040e048209ec19f0cea2472088c11106d65142085c381034d032e21e819281570d7c088408984d20f6c04c407f8956042a03bcba706d22d2a01ec20b07f500ae206821a803b11a43ae4017a09200f2005c26d03f2059c00e801705e202240058f4900fe1d0c03981e7041224ac125401f80be106c51e82e0801700ac0fc826d002e0bc400e8167019602ac015808904ce01dc21c8337031a005c0058107003e1e3c12585650f42004c05f8879098a04f451f401f803e092a09ecd211b7204f42eb401f811201dc21c802b04da005c19b801d02ce002c0fc801f0e720ce2055c02b002e00740b381f904da02ac00b81f90672054c39c817682a7022403b84390056041c4078267200a0cdc0c680170f1e21e451f8d212382054a0bbc01704da00740fc808905e20cca04dc6db0ead022603b802b002e00740b381f904da0d1484f82c5011214c414d829111ea1d7498a907501c50226136801703f2007445b8089195e0ce2044c02b04da005c1a281f902ce0b140da80770872330c0448fa3201a026c8f88ea900be28f4998801308060cdc0c6878f0592220c007865f031212ba0a9c0bf0f42092a09ec32b0df1026e45b847d2502149419740778056027c0c681f904da005c17887cd001600ac00e816701d211440d28337027a3aa403b809b019701fc3a1807303ce082449588f48137401433a8d2b1e92032c6908391147a28b44e6809a80ef005c015801d02ce07e41368345058a330c1d58077065d032e51f867510ae40147a486331d5e032a09ec02b0016403400b81a5066e19d413f40f788de1d5a00fc2f1100215947d182f1201a159c07b80690b4e04f4754801f0f1e3bb209ec2f1065e3bb482387eb079503de2b38ce30fd61d5a055c07f03c601cca2d88f8803f017c8ca401783be0d1413681f902ce007c01580ab1f72005c80284391f4618dc00984ef201a34ac0748451031a099c05880db21420c3c4338dd1145a06544e180f681b726e464989bd1a36278c0a94017887201240da860511523afc00b910102c612ec34585af235d02ae12580ab0c5e036c32f802b02ce07e400f826d04ce19d472a9283095d02ae19c80db039e077c00f802b003a059c00581f904da0d1409e80ab04cd04f67d184ef002613748068d2b068a02fc3c893431d5204f41338d17047904f617d8a3f147a28b47ce8de30d3a219c2a4830f132e26f44a6948d0b91036e06d813d0672007c0b381cf0056077c7d184ef201a34ac00e800b03f209b41a280ab017e18dc16f823d1d5104f600f816701b618140fc8049068a09b40da91010056077c7d184ef039e21d4009900d003a002c07180ab017e4dd43c8934310f23aa451e84730479036e015900503be3e8c27781cf002640340b380e9001609b422880b10c7e20942e28fcd061e37444338d2f015d01de80388f480eb09ac9aa832f093e41b201ec32f01b5007e01585650672007c01e826d0056007403a824b017e10e47d1810709de01dc80286331fb501de03b842f1152398203bc27118a101d600f802b003a07e439388f50f660104094403d803e09b401e802b09de3e8c009801f01c601dc136811900ea1d948068ea900be278c21c81071a56059c0748451200a18cc0588663040504667d1900d1d520f1c21c88f51916228480240758056403475483c7023209b403a802b0872041c0b380e904da1144319859b145625dc5188959137a4034754805f13c60f1c69585f1078a441413c86ab02ee224a08cc1f90e4e10e4015900d003a09b40ea83110dc2128418390050c7e33cc852407780563e8c8068ea900be27dc00f84390026041c277800b1a56)) (q (ReplayFast.packedGroup 6 0x1eb416181b305d10b0e45b87210f5a0b0c174c7870ffa1ffc2d98e18858722dc24a83e10a4a148a154c8b7066247c406c429f8e420a24161425786fa06d445b8525053d089e2da88b7258e00dc24e84950a621eb4113422f916e1c845c6853681cf024c07080e713da027c695900d1f7202fc12b8147068e04bc47a80ff8ed2081c0b08851045e03fc007425793da039c04980e100ea23d2065cfcf001e12740d580df019503ee2da80fa80eb1da40b0832f0422411c293847d00ea14c2073c0b701261a6c4f6900d017e3aa413188f5013e403402f89c301c2095c08385df017e1314a20867f0982039a152c8b70e720bc415240e781c21da48068257020e22dc04f805f147a268c4b182fd017e1a6c3e682a906861e3c3ce8caf0eae08b423c871518aa205c09780d11d16039c22442a9916e106c027812f045a1ce4178837b054b0a9c0f84263813e017c51e898b078e0bf4695814704b21f1c2058e05058e117c1c8879d13f9095e47a88b70e6e16d43b481f10a4206b424e82ef0a621b0a129c8b70a4a3a2c24441f18ed207c20edc09f0c6640346958ea90336017c46c8e691fda28c44f181db112626f41294093833e0fcc04f827f07e6024c070826307e6095c8028fb91a56027c07080930e420bc447a876901620bda12bc3f3013e095c13fc1470402029212bc3f301c2024c12b826385aa3aa406388f484af038412b88f4844313645b2401982660e7400c8262818f1c843d085370ed208843ab8a2f018e1b84612827e84af0bc439087a10ed209f4152822104ae1b842798d90854b1c843d082a48127038426582d509aa40347dc8093016223d4802809f0c7e34ac1548a3f147a26f45168e37224211841eb84c285533aa43b48451200a027c31f80bf096605d409782fb06a60964154847109a2389a154c665069612643c787570a2a10dc19c82a90e7505d62598451064a0ba43328175066e12644f08859005a1a9226ccd49174d13562658d471796209c59e44cb87e63ee42658093828e024c47a44cba01a038405884cb11ea0bc4802809f0c7e02fc69587390ed209e409782fb05ee099c238837906961346201878f04210bde3e682f710e628f217bc6650c7e0d2c0e6878f08e6278a13cc76905e2401404f863f1a561ce413382db147e290c1bc89bd1a4227a417f8301210e094c13c42db864a0e8422882db039a0bdc4f044cb85e2401404f863f201a038439c8ea900be278c51e88f5200a1da413381cc89871f3444d85450b850ba63b482db8852081c10883bb0f1e1d54174834a8423081c9ee87590eae084407b827108f20f8416d40b9840e0b9c23c80b8854b1da41c1408d811a1e9437a401380260a92125c0130495036e00980da815f004c057414d802605320a2c013028910de009843683ff004c0ff41cd80260732038c0710a7512fe0098d0882ab01c40aa4471802611c208cc07102310bd603882f4871f004c1c74473802611ca25dc07109750b2e03882ca812701c4049406380e2018a04ac07101290fe600983f8850f004c14341438026050a0bac01302e907ee00981fa877f004c1df443b802610ea25cc0131ba100460098010896b004c43744b380261e6a22dc01308b509be038826e8897004c22544ab802633ea200c0130801104e0098412894f004c81b44a180263d1a24fc0711f0509160388244838b004c0e2423b80e208ea24cc0131ad10c5e009831682bb01c40ae448d80261a72243c0130a3911de0098a1688eb004c61d446580263f2a221c01323950d0603883408457004c1154425802651da1d6c071075910660098de2882f01c425a440d80e24aba204c0712705101e00992d287ff01c496a43fd80e24d7a1fdc01321b90fde038928087db004c67343e9802645ca1f1c01315ad0f7e0098dee8797004c70143c3802642b21e0c013210100b6009802c8757004c7ce40f5802603d21d2c01318650e8e0098fc28723004c666438b80263e3a1bcc0130a110d7e009894c86a7004c757434d80e22a121a5c01310f10d0e009887a82a301c40a8433b8026186219cc0130c2d0cde009887c825701c4095412580e2049219ac07116f50cce0388ba4824701c4091432b80e22cb2194c07117d10c9e0388bfe864301c432e431980e20ffa186c07117bd0c2e00988628607004c43242f7802618cc0ba42e98cbe0b9a167c43f23f631720f8c8b7208e1ff43ff85ad059d0196038873303e2110c03241c9839238aa172c0410ab10a763b0829d17b10b7e396876117b21e8465642db9506003a167c2e9001d029605880a4849301c40098fa3200a18fc13380b105620922127c8a9049e23d2163c01321550ae62b087c4814b01c40098fb9200a3e8c133819f01490ac60388fa3200a18fc1338f6e842b1ea44538214855b004c31f830d061633746de429d8f42088212cc01307b2192405e851c84530f6432480bd1f3d081e0968eb7040d083e02f8b8a81c301c407041d180e22fc20e3c8b705e20dec153820e830f04cc07fc527121614c2009c01300e301c4414856480e3207403881c681cf0df448382b9067501c607f8071115e2f640738565030e49f2073c56501ce1c2415691e8830f039c2a1926882730cbc00781ad090901c640f881d01c6096440f881d01fe0ac44568071030e0f8c21489dd053a04e41be8a4f1cfe) (ReplayFast.packedGroup 6 0x3c844f140098ed213742a1873905e20d8c2f0928f0f9a002453a8bcb255a0ab431f8e3506f21c7c71381cd093227fc4f08a05094e1e7a004c4510bc20c943e680090742021404989c3147a185409a82310f3a05e442c4093992608fc439408588521da4108804b9dc6411a004c7690a8601cc105873905e23da402483a90bc22be467c800905fa017c51e801d026a08c437286eb10ee0fea023c6610c66073200ec01d08da01b42379145008d00de2f08cf924462f8a009c05f147a278c7f6802d002500664f681a5003100ce0ad8cc28033067c019803700323ee45d38d3f16f9006601b8033003227b404f900d028e087471740378066012c7dc8b6516fa00dc0868b2e809700cc00c803713da027c80680d1140204ba01bc085006e024c07082a9018e012a042c0330032021423f80b713da027c8068e2f028d02160708093006e08bc025c9ed11e900ce01b801901260384019808501ae067407d81710096041407382211f710416390831f0b6a0e540f0843d144503ee3908cef183a39741048ca71f71035e0428033006e038439080190126030406b80e71f722d945d3930d1a91039e07080e7013e40340a38201020e3b0c2ef83af14621e3c6908a630609039e2f08a9a81af1c8406085b50c0a070c1e4839501be10f46fe86b2818333bc60e83811cba39b2042c033003203ec06b80850181035e0ce80b7024e329c073408581f6067401980b7006e00640708c1d097a002404289ed01ad02161fe808481f700cc05b80370032038408280c1027a002407d812787fa08c2082c72119de0e0478987ac81f727b40a3840b1c5d030651e8a2d0182027c1a08a9a818318dc9de403381c200dc3908019012622dc0e38041018206b4219810501ca03ec093816509760a4c2d985570d8a00cc0c78dfc824f06b445b84e70486062c99d410581c2024c01b88b70082030421981c700961c842da81e101f6031c3598dfd063e293c91c8427267503ee04980e1006e010400c819d001227b406b809e81cf3aa406bd00d1cd20342060c7210f5a483c8be830501ca003c269858324161af436287fd02be1e1a020c1c7116e06d41be90af0082022c1ad40418e421eb40078701060a16b410c84d30ffa45143c380c1057500de00c80e113da027c8068fb9006e051c10088f50ed219d431b83af1d861e3c51587571322145419c403793da02fc7dc900d1a56027c01b83a10032024c07086750c6e010408384c50bbe510422686ad1386271c05d84a3139a194c0688339055214541168715038a23d4125876902d2411c3ab4041813e18dc7dc8675116e403439b804101a2245c47a89b90ed207c44c8909f035a0cec08b80d6808322dc96381b5055201040c588f501af10b439b876927ba0a0c37084b1095a07aa020c737008101c6543834a80cf1cdc2da860501f627c402483810b0a23dc6d1806d0362019a01bc0930d3627b48068fb9017e3aa413189ed1d52027c806805f138602fc7dc80d70032024c01b853d020d00de0d688b71d52027c806805f12c60f1c17e80bf011618dc4df80d1006e4b1c07d8071031e064411689a1025e0df415d848502c60c6206bc9ed1d5203840498019201a035c083809f00be270c05f853d1f71035e05f8fb90d361cdc131804183e223d200cc09301c2039c39089ed013e34ac8068fb90082061c082820d028e034424e828f025e03fc00c404193da3ee4806809f01c2039c049869b1d520bf402f83c7131628f40208169032e041c06b862f0bbe26fc7cf80bd024e051c122840b211609446d74127845e23d206bc093008212744f68ea91f72403404f80d713da038404980e7201a01040cb810702d2027c754805f147a262c17e8fb90d3603a42ef8229024e051c205908b1b5e0944702412781c21c840d5849d013e4034754805f12c622dc12b81ed025e16cc1e981f51faa1f9c2578137024e062498a8eb300d9065e04f8ea900be262c1e382fd1f721c842da81970c5e14c44df80d1044e051c122840b21161e3c166834e832f12747dc809f04fa035e0688197028e22dc0d68242808327b404f900d1d52017c51e898b078e0bf47dc8d2b01c2039c39080930d36035c020862f092a1e1c53d8147048a096420582c7211636bc3e38251a47e0aac885404181ce1eb44f6809f201a017c4b18fb901c21c840498251025e45f4007804101c1094612883d281af1eb404f8ea900be28f44c58963078e3ee439086e30f9a483c097841b13023cf41e980d101ae089c0a383170722429c1bf427d8b6a027c02f8a3d13163ee41138605028e102c6d7923f0cbe305a106c1050e421eb4106827d092a14c43c38295057a003a13ec20d0f5a0a5c020c72109360102106c7ad030e1c842da820d0a620d3c17182ed25ee38e4144420d8b6a083402581e1053d083683c91df093601fc10682f2820b061c39082c3093a04cc13e852705ce125481393150f0e1b841d68f77020909f60d58133093a022c39085b50c0a0f2426b86bf0f0e11f4298890b087a0a3413e853305cd0b0e39087ad05860a540078297092a14c43c382bd85c61ffc35a8800852f1eb4390800f00820b943908787057a0d9a14ac1870e4216b424d8041092a14c43c3834f052a0a3614b828c8083010409b42c38b6a18141e4829f9c720a7a0c3c2c3085a061a161c8b70e42)))) (q (q (ReplayFast.packedGroup 6 0x33c41ad845923da47c410c847d00fe4512016c35b01163252009c00b001a150c2f08cf90e12386a006c00d000e27b41a2800b00b62d6c2a18365164a06d40098beb11522bac21a8b1900ce01bc88682eb20c635e415c83188027016c00689ed00162d6c2a18013000e00b4070406795d6018a02dc68f002500b601681f8809f1a1416881ce80970eac24684190a8d00b613280550731004e0038be516be004c01640478a4e044c00740138bc2001c5af800d13da002c1b28b29002601548b3402f872606d411e87751e9e14c41f0802e806f19fc20f82e0801b0034003803716b60dbc02d4037800e003401b836516522c9494c8c14806f00dc0068c1f07e900de0068007179e3eac594402d8a862d12006c00d000e0fcc2a191b0801b00340058007005a002c6a3402d9796307c5e7400d8726003421c8397086a44ec0168063216a4064771914518ce003c44a852b0cbe1d5c3b080e10ee64cec08b87bf0c6e0c2c5158991067500b62f08007005a0ca460a8f50805b17840038d010c6620a400383e700be379c00ccf8b1386278c51889bd0041003600391b1000e17846808019001a0fcc003824d064a17841d080071052114431f82ad19f200dc53a8be5255a0de4708840707c612648348859061e00b425c40378c7e17840038829182a29f450d83791c4e1bac37283fa8033001c2f082ca801b001c126832501d2178468085e110520f9c31f805f1fea270c4f18a3d14620e2c8358407137a10747df88150019004e00381e68013075499d40078032002400380370032001c005821b0011001e00380090032002c0e380dd002601069a584fd2019004e00c800b0012001c02080e0800f002400c8013000e00de0dc87a111e9004e00980190012002c91b80dd201a0d8406880e111ea00243908019001648dc3d08537018e1b343b48a2f15f21b8451d83cd2629004e0048019001648dc2a18b5709f20064004800b246e150c1408829068a0b545a7835b23da40643d58219228a134c1828b5880130064004808f099a004c05588f48027004c0048019076e002a009c0190012023c009800711e9004e004808f11ea002400c800b086a229c0478063099a0d141b2854305e227bc1fb815d164e0bc4453925513f64fec34940098032002c1a28009006e403400980d106c20d74116814705e222dc07082a506621ce429788b70f0e05740d98e8b037e122a009c037017e3ee48068009251e0064005834501d2004c0c18147045a038403388f5020e177c1d184c5064a1da402389c3147a0fa429e85d501fe03347548e050f1e1e7419f80f7102a082c05040479a56027c3e6805f10e603fc7544013806e00240708047017e041c7dc928f11ea177c262801900160d1400988b7036a42bc06e900d0ed2012c4e18a3d0b9e175429e865f019a01d415d8ea91d32013c1a1878f0eae11e40078e8b0325012e695809f0f9a017c43980751d51011e00c800b068a0024070803711ea1cdc963918703e100de004801900160d140258281022200dc0238b588097011c5ad80090032002c0258f0d01c2019c1a4404b808e2d6c0048019002603743898e3a808f002400c85430156004c005834501c200de152829a803b10a445f4013916e0bc400c800b198603640da8e8b037e1ce40704009a51e00640058009013e40347dc80bf200a004c068929906c20d74116814701c218fc6678ea904f223d2009c009013e09fc070800904ce401405f8fb9201a4a3c00c800b0026041c7a4801d05aa23d4754809f0032002c31f9441190205d200ec0bf11ea131422880e9200a027c31f844d04f2112c1d1830f017a3aa420f841d0e7612e2009c0e10012401405f8fb9201a027c94780190016004c16a8ea9016223d431f87cd010a05d40498a3c8027137422880e904ce40147dc809f0f9a02c431f88f504f23aa41e380130f3a08ea004c00916ae2d6c17c8019251e00245ad801d16ca2d64140873916ae42547bd8a5d000e11442f081310c7e33e40a484e51a42113c713401d86922d945ab8019000e11442f084dd212a3dec52e8019068a1f341d1863f19f2052438989bd1a422cc484390690ba6173c2478441016603343758a7307d900262f08019000e4a3c1b280e100122c845978b25003a289c58e401d80320a6c26e866b00320d9452a832b0a861ce4178845100161f343b482ad0c7e0de424c82db00260dd2004c009006e03843b480090032002c00385430e720bc4025838280130064005800701c200245f980190016001c070800903a200642a1800b0736001c039820b01c20ea400482770092137439c82f10bc24a3c1a287cd003a10a404b80b70126278c51e8047179902de1d9846b23e204cc23380c8803b00641b2800708a2178494787cd003a29d45e592ad1712102415683790932004a00ec01906ca001c22887cd041e28f45e685e1171631dc335931f002500262a1807304161ce41788f6900920ea42f0928f0f9a1da4004832717d62f54137801d010a024c33089c313c6174c2e79155019a12f42c585510a190076193820b15f22e4c00e805f1f1633e433089c30dce173a004c7690a861ce41788f69009201cc1d485e1251e00241a6840d18d20ca405b83a1010a18c40ba8a3f06f2204c14340b7869a082c1788af91db2007417e863119f20de409a81cd0dca) (q (ReplayFast.packedGroup 6 0x1e4400c800b09ba007c75480b3014219d403f401f817e0e8c3c88d2b013e0bf402f8ccf138628f4323845b06860a843a88a31132a26f4115948d18c900769478007001a3ee400c80bf0022000400584ef036a0074083870d003e08b40cc803508b247c401788f4803f003405f801d020e4a3c262800709de1c340748fb90f2200040058325201a34ac04f845104460dc44b789750bbe012c1d183cb146228ac33f8db9191e01ec37b82b30685007600881b5001a02fc00384ef1f721e4494780190002002c04f8055033211641de91f1021200440068019012623d200cc00d01c5005e57588f480230004005800d201a001c00880e10032007c36f801d002d007e1339005013e10e431984ef020e3d240aa859b0ec223d481981290f663aa4030809c803b004400c80e10002002c392801d00c60ec4016401d88a20034806800709de038400c8439002203a426e801d101a202c058800100160b741168267200a027c3198d2b1d5204648198fed146228cc51585990b2626f44c890871f9a42847df833b06721244188811b004a1cec44981f704ba072a00ec0b104ce401404f86331a56036c002401981c200040058011001a4014003834509de40347dc812b033e01cc1168199008210a48f68cf106b612dc10c80cd228a097c2698195020203f400c81070b36055a00cc7251ce9005e020822c802300348028007000213bc8068d2b013e114405f806f087218cc0c282671fb602c400289b91926036c68d89e300ae03bc3524005a00a027c002805f1f16270c4f18020800300340008011049e003447a801101c2000421c800d013e4014319800709de1ecc00b8019070a197c23989e31b82041c39283eb031a03e4349818b043d0066006809f000e005c406900d04b2004400087b301c210e480286330dc613bc69584511d52046402f83c711b2004c51889e3010a02d44de8019020e1c94672818d04ce02c4907808102d2076a00cc6330b3617c46e091050d56170c33388930342128c0ec80d2802f000400887b301c210e4006809f200a18cc00384ef002e0e1432f84731386278c6e081070e4a1bfc05882728023061400688f500021a0400680bf000210e400384ef201a34ac04f8451200a18cc00b83a104ce02c47ed80051372036c4c88f6f010a12fc09783bd24a100160588267013e40143198d2b210e08147e68fbf000a484422a89c313c614e40bd8491084a0bfc01240058ec61d9402e89990952001424789610021005e0008439001a027c8028633201a3aa40cd805f003100060cf8007001a3ee4277900d1a56027c02786e301c2005c00e83a10cea23d4018812f05f6000412c801e806300347dc8007013e13bc47a8675074240342288325085201fc3c787990f2e423423989c3147a08c414588590bbe05a48f78106803f18dc371807106961d8c3b28a3f147a16842df835f139a11cc48f833b06721edc24b8169014e23ca000c2fb04b218dc3cb87990f1e11cc4b18a3d0782079403d891b009628c4515835f13220cec19c811f092e0004479401d802e03840278007001a3ee4806809f03323aa402f8a3d0cea04d400f878f1b4204ba00bc00d11ea0384027801d006200bc8f8803702c2005a01bc02f23e21dd47a78531012d00c600680e1009e1b8c0038fb909de403404f81991d52088c17e805f12c628f401b9011087601ec2e0893d123e1b7c097803102e60d7c4bd404f800e00347dc84ef201a34ac04f80bf0f22022c754804f1a2e19d431b8a3d11ea01c411d89cd0ec21d8c3b283d9067201fc28b8515025e35cc56782fb0abe128428d404f801a403400384ef1f72022c75480bf01c6007402788f5020e13bc2ef83cb0cfe03d4262870d0f2234ac04f8009045a00bc057812f05f607f40fd86f70d0a27dc516804a805f11f405b4009820e13bc2ef83cb0cbe027c017806701ca14c405b800900da04bc0d9807d242502de3b9846902c208ca027c00d009e23d2059c00d11e9013e26e800d201a001c2778fb901163aa405f879101c6007434d8d2b013e0284116854d012602bc09782fb03fa07ec12c83bf08ea1b2c21180b3142228c451f903b009610ec02740b392ca36e489680d50ded02be8f8800904d6375a049c47d012502860338531012647c40368097825a46ac02340938ee6078a045c0bf1a56027c17e805f078e28f401b901108760a84518895904560c5436486cb016a014203fc09f0c6e3ee41a5823b147a0ef44e69239022e0cea01acd17147e36e43c884c5006a1bdc06681f503fa193c09740678eea074a00ec19f00de0384003812b001a40147dc84ef201a34ac04f845100fe066413388f500ce389c00e812f05f6053412c804b1b9e0922033c09f0c7e001c7dc84ef201a019c26e8142803b10a4006809f0c7e001c277900d0f1e340c15b801d01a2245c6838410803b0df480c8ee3003a1dcc78340858c7e29ac230407f801a401404f863f00de03840038fb909de4034695845104ce02c4039812f05f60ac4238825906f2108421180af028a12e41eb873480eb0a64201898680e7027c85f8da11d521e3c222406f801a40140038fb909de403404f80bf251e1e4413387e31c4e019e31f84b480270bf41e38486801b27b4005800700262d7c00685eb01b90036033800c8027004c4f640678dbe038202dc37d036a) (ReplayFast.packedGroup 6 0x28dc4de899111be422c2318403032a007c33a8637122e05ac19d401f8012041c002801f0696197c47a8017802e1edc099819327ba0eec01d8755095a40d200fc0090f1e005c47a401d801221d40cf800709de00040a3900d1a56027c00286e3025e087401c814b12b225941129089131626245168c8f074a0afc1d5843b0826007a00cc0e110ea067c003800102a20024277809f0402051c8068d2b000a0044116801903320b64052801d147a29045228a2d1c1a237c1d282bf1d86012c0b784630ec218bc0f2819503921f8424e8d18803b00040048147013e080443a80e100220064003819f03320294277822d05b2403403c8d2b080210ec20985d90bc61a144db804b146228cc5158a37122638344c888df2116118c20180230cea18dc00e813f0675008e34d80010012051c00384ef05b20014695809f002e1e3c3da87b7207604ec3f081330a2e011406584dd0085005e415908d0a62011a008c005001221d40cf800709de00040a3900d1a56027c3938cef0f1e008c75480c1033a00444e18d21145a28fc0258016804700040048147201a027c02f84a4803f1d8c0a788c4803b001c0008009013e08048528a2b132228c44ac863709de051c80685c10d0a247c494801d0676199443b81a30046332200ec009013e0004100900d0282047c1808486803323d4004c005000e00040048b5f13da002c786811102160c72008cda10426307472e84bd1b91003621f80630f66007a004c00103bd00160038001001210e427a800504da4a5c008809f1a56051c10084ef017e04bc17d8ec30c6e0e3c12c8a31146628dc23b84ab0d921b2c4b28d211c1a237c05a80bb03fe1b5437e89271262003400c870f0dd213fc196912d050a00ac1cf946080331b2c00e81dd08ba00641e1401da342376400cc793005500363b187650861001600484f50872001c0008011013e051c27780bf030a006400e834503060d7411680d1004a003407187090e1a041c0248f2f1d8628c44de80051ce21814075802d0d121ac487f402d98ce1dfc44a800f1af6080a006c00909ea004400c801d068a00040c1822d028e0d7406880251d520bf40c280bf000e13bc04f820108720e3c76186370d921b2c5188a2b146e26f44ac8977132205dc006802d023a3efc05485cd067500b604f8001028e001c277805f141e376436586c91a561b5427f83c50a2e1d8c16984430b1a0142006c2fd0f2a1e4c0068fd700a100960008007087e0b3c19e809501be319a00ec009003200440c280bf000e13bc0008147013e13d421c80250e1a15340838ec30c6e00745188ea9137a10fc48b8005093e007c0688c670702037c0d58e94804b00640088185017e001c277809f000208040a3800909ea10e47618637146228cc51b89bd1b72383446f891701a20074754843f003e1e3c63384c71bb205a406f8025067a0e3c24383810d9610c411682d902750096263881305fe0c046b386f10992014200fc001000e423404a401d801210e4008809f0c6e13d40038001028e3b0c51889bd122e28dc46f8a2b12ee34840c280bf09de0804695832505fa004c0bb8167071e02d436486cb03fe1dbc37e86771212408a00cc01111e9003604f879304c201444a2811d1fd642da004c001251e004404f8d2b201a051c05f8fb9001a00447dc800709de02fc3c880e30002051c8068009251e00741a2818306ba08b406880190e121c3408380490c0a23dc075801f1456323c70283431d52100c24f8115036201b40f4825501224b7a00fc09f0002051c10083af000e13bc8068d2b0606012c3b088f5002e28f402f8ea902c2032c4fc80608033004400e8fb9000e13bc05f87910002051c8068d2b013e002434d928f007e00645188a33145626f47068c8f082643041a1843b08ae178c09d87e11366145c02286491b6500760088fb9000e13bc05f8791013e038c0008201028e403469580090d364a3c1318ea9003a1c24386870f0a9a041c00f8a31146628ac51b89bd12b2383464788df082643041a1843b002e100c2f1849f124626cc012853500b2191c48b80d1034601241c0860508c6045416681b111c60952012c045004a1d9416b87de804b24cc2a38f87017a0c6a00fc0111f72002434d928f017e403400082631d52001c2778791013e051c10083af01c634ac18183ab091a012c3b088f50fb21f5c00b8161159e290c522851511be422c3c684c90cfa15ca00ec0111f72001c27780bf0f22027c0008201028e4034695928f003228c451589591b72323c2638413218210ec2f4817d04560c5436580b50ddd0066008809f0002051c05f800709de3ee401f879104024034695928f07be12340258549002e28fc4ac8db9098e05f411586cb0ff5005e20990c108761a12008c007000227b405591b0801b0d1c09740098012027c000827e8013001c11a82390003001c00680010016004400480171b0e08b42078040802f0024000800b001a038400b80410dbe08b200bc0e1001a067c00380090022000400586df033200c402d400980220004005800d002e006400680bf0022000400384ef201a027c7dc928f003a0344020822d033a007c08385ed004a3aa400488f4804b1c341d1879105fa017c23289c3147a1b243658b012022033a00fc00d003a03448068011251e0004020822d033a02fc00384ef1f72))) (q (q (ReplayFast.packedGroup 6 0x441089ed001a00e400088210002003400289ed0022500c00385e104b5001e00885e1000e27b40068011000a500c1a28e3b0e1247a41ca8e39088e353a008c9ed001a316c00b85e11a3e000400980110009005e000800500260bd41ed81e68027004c1608013000a02c402991da8027000400285e1011200140478bd8801b000441089ed002e00340008821002e001400d80132391006e000801713da006c151802b08f638d200dc001000a178412d8005207217847d08017800220844f68017258a00044108001004e069c0008027000a008c0198821055d005e00088210002005c0ce80051b0e060411b4017800200146c3802714ae457c71d40058016001400c8001104227b400b8039000220844f6801718b6000400b80050036208408581a680370004410800503cd005e0008821000a005c00cc2691c75005e00b8019033a002c04340178002005c0028821003206741ea8d1e8033000441080050011005e0008821000a026400b85fb1645005e0008009804e069a002c00113da005c002882118b5001600088210002005c4f680051dea0a8c8e440058002005c00289ed068a1cb41788031116e00ec7528019003601340f98805100e1eb4004855b035a0394273401b8002002c16f801d213e006c1de83ef0ab61e3c3d68303006e007a01dc001116e0bc4396802719860b141f785b314264fc43d6819103d900c600589ed002e4b14002800b002e00c44f6834502fe2f6400082f10e5a008475b80c5035e0fc408787c111c100de6978134806300040058017054627b400b92c480330cd41ac832a802f000441089ed00320d1400283cf002e085c2f0800700020d143958605072a0c7c0d580df021e030c26784da802f000441089ed00320d1400283cf006e01dc00b8369173500660008821000a48dc018801908f6343a018c005246e17841e6800788f633e2002c001000a001c410802f98b627b2003c031000200144f68007104200e2003c001000e0ddc005802e80732c8c1b58b9a806f0ccc1b48f60802f2cdc2298b3c800f000400b8001000a178467c8821000e28c45158d21191e2f8441483ff006a2f2c2298b9c806b1bac0dd40058002005c0028031801600b68f48e3a801b2cfc1b68b22800b00044f68821000a00b4962400980020fbca1f943726620b24051400580022084002800d005a2f84000882105e20024414819d19f21c248e88e790f1e19d4038402d80022084016402fa3a238ea006c001104200145f0800113da0d1401a882105e20024414800d23a2343a006c8b70036427c3c7800d0c5e01d2006c00100361e3c84f8035116e00342a7802f06263a2c24d8030805f0ef44a88a2b191e05b41a5400d80020034a1f802f09363a2a01ac00105e206d4162825308fa0fba018c00d082a00be00083a7015a12ba002c001000a178441080250546476a002c0050016040a002c00110422f8400080050062208401785e108a227b44148bc90cc218cc5388149164626f46908a8b01da4282018c0011042040c0008821005e27b41a2803117b211a4035876d007a46e2018c001104200bc4f6834517b200c4237847900020ee401e86b707a100c6000803d0062048409b8a4f1b120f42018c3b9082e0c840ac827505ce25c43af402f800200b62f0802723b500ae59e835716dd0096123800080470c1c10a40218f42026a00fc8b7035a1274121401d8002006c296943680332f64000872b06e60c7c7bb8e39072a133c01d83d0802f2084186401380020a8c0138350802309ec45280f0801b000445b837300d206cc24a8e530a4a3a2a005c8210001002600080f3116e0dcc153876117b2411c4014007a5464cca002c30900030024000900d000e060c116800b000a051c1ae80d1001a0b74070400d801240340008007030608b40058fb900220382003c007001213bc04f80010402051c8068d2b002e3ee421c800d025e0bec00983a1214a18dc12c8a31145628dc23b84ab12ca264446f80bb016a006434d818d2112007411682d908c6068c4918927123205041fc401d8012027c00b8fb908720004100900d001a04bc17d8007031a0e3c8528a31137a18dc00980050446007424988f50b86019428f401d80124034006812f05f6027c0008201002e3ee421c8637095606341c781c1028e429451889652112006434d8477016a02ec51b88df04b234ac37e86d5124a24c40d1828503b900660008009013e080400b8fb90872429451a89e9146234844de900d001a04bc17d9005031a00841c74013801200340978005002e3ee421c800709de00040a3900d013e1b8c754805f080a258c4c58f3f0c6e236470b81bd031a434a006c009002e3ee421c800709de027c0008201028e4034695800501c2003475482fd00be262c0b390a50c6e09642838a2b002623640688977132202d416e8177045a0b640eb846300321a6c0d189230bc61b5433985190671003600680048033001400480171f7200040038123181e23d200bc007001213bc04f80010402051c806800510ea067c070801d00220064116819905b21c6c08380a5003e28f45228a2d11be0e94761908b08c61d8447a8403032a072424e8016803f00040048147013e080443a8007003a00640708011014a1a6c277822d0e360b640cf8199201a34ac200843b08261a140258a311456) (ReplayFast.packedGroup 4 0x10f46b54003861a000c0038e3b002200ba001c00300020ddc004c007005d000e007800300260aba001c00f001213743e680e9064a02c45388cf910e6270c51e8be1105208c409a867508b63f1415a8035000500261868009000a2f6400083e5040e14c4090804708d223ba00ac0111c75004e000838d1fcd002600380090026302c64340138012302c67c801180020e34384887123a10026004800f800e00360588c868013001c3a1839b17c204940048bcd08a62e7a004c0051052081c00483b5080610f400790470b5611e43fe82e702421d8432f898e8013000400283bd21ee16c40028829040e1db423481530ffa0b9c317878f0cbe1bea003c001104200140038009001a00041c483dd087232d4217906f03de0adc1918481018a06a400a400d8002001c0048005001a06dc15181a6801b00040038009000a04ac148800107120f742148483056e375a004c0010012001e00391c90002001400382a3079a06dc0814007861a000400283dd07120b1401392b525462f248e8800717b2000400283dd1052090401083550ec228ac7c24007800200141ee802707120b1400392b523a22f24951870918160a741858a31146a34844f4800d17e61d1c5d58df50375003600083dd040e02e45038c36800f000417883dd196a10bc45392e0800b)) (q (ReplayFast.packedGroup 3 0x4b12000c00b0bc20004003c007194d00065ec8e3b23d202640018005000200240124007800600e2000c8b7000200440078006801300140088003002629fa003c01705e204e40d98eb70119000621582710001000e00180071c76002c1344007800e002c017801b001a002c004800700520052004c00b0012002c00e80030031007600d80070006002c08582c08037002c2f08003046d00068378000802f32ac000401386e60002008c3dd0001003e1c38000801b0e3400040038002208400180050106000c0478007000a018c00640038016003c00191c8801f000c0078007280627b2007c003000a00b4000872b072a) (ReplayFast.packedGroup 1 0x580e30002000c0ce8005042e329a002c001000606740048ef5194d00060058003033a001c0018001033a001485f8ca70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444370 : (runProg 6 (evenMask 217) (s2444370,get4 s2444370 0) p2444370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h43 h50 h53 h58 h64 h106 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have good : Claims4 f s2444370 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2908,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,Z3811,Z913,Z913⟩,Z1533,Z2243⟩,⟨⟨(R u71 Z303 71),(R Z3236 u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z3933,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1634,Z2406⟩,⟨⟨Z560,Z3410,Z560,Z560⟩,⟨(R u57 Z1226 57),(R Z4006 u53 53),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1834,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3606,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1409,Z4078,Z1409,Z1409⟩,(R u71 Z2000 71),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 (R u121 Z2981 121) 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,Z3841,Z950,Z950⟩,Z1552,Z2311⟩,⟨⟨Z368,Z3296,Z368,Z368⟩,⟨Z1105,Z3949,Z1105,Z1105⟩,Z1693,Z2442⟩,⟨⟨(R Z602 u5 5),Z3456,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u122 Z1315 122),Z4024,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1881,Z2674⟩,⟨⟨Z760,Z3652,Z760,Z760⟩,⟨Z1428,Z4098,Z1428,Z1428⟩,Z2035,Z2833⟩⟩,⟨⟨⟨Z141,(R (R Z3076 u58 58) u188 188),Z141,Z141⟩,⟨Z985,Z3884,Z985,Z985⟩,Z1575,(R u42 Z2342 42)⟩,⟨⟨Z448,Z3315,Z448,Z448⟩,⟨(R u71 Z1150 71),(R Z3969 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u43 Z1751 43),Z2484⟩,⟨⟨(R u6 Z638 6),Z3512,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1373 u123 123),Z4042,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1921 6),Z2691⟩,⟨⟨(R u1 Z802 1),Z3716,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1485,Z4136,Z1485,Z1485⟩,(R u42 Z2135 42),Z2853⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3158,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3909,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1611 u64 64),(R u43 Z2383 43)⟩,⟨⟨Z512,Z3341,Z512,Z512⟩,⟨Z1191,Z3985,Z1191,Z1191⟩,Z1801,(R Z2590 u113 113)⟩,⟨⟨(R u70 Z676 70),Z3572,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1389,Z4060,Z1389,Z1389⟩,(R u7 Z1962 7),Z2753⟩,⟨⟨Z873,Z3758,Z873,Z873⟩,⟨Z1510,(R Z4152 u50 50),Z1510,Z1510⟩,(R u43 (R u42 Z2226 42) 43),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2919 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z3824,Z925,Z925⟩,Z1537,Z2269⟩,⟨⟨(R u71 Z311 71),Z3257,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z3937,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1638,Z2416⟩,⟨⟨Z570,Z3424,Z570,Z570⟩,⟨Z1269,Z4010,Z1269,Z1269⟩,Z1846,Z2647⟩,⟨⟨(R u71 Z726 71),Z3614,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1413,Z4084,Z1413,Z1413⟩,Z2005,Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 (R u43 Z3002 43) 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z962,Z3868,Z962,Z962⟩,Z1561,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z391 u41 41),Z3300,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1118 7),Z3953,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1716 u50 50),(R Z2460 u64 64)⟩,⟨⟨Z612,Z3472,Z612,Z612⟩,⟨Z1328,Z4028,Z1328,Z1328⟩,Z1889,Z2678⟩,⟨⟨Z771,Z3661,Z771,Z771⟩,⟨Z1454,Z4105,Z1454,Z1454⟩,Z2042,Z2837⟩⟩,⟨⟨⟨Z187,(R u122 Z3092 122),Z187,Z187⟩,⟨Z996,Z3897,Z996,Z996⟩,Z1581,(R u42 Z2348 42)⟩,⟨⟨(R Z472 u106 106),Z3319,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1156 71),Z3973,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u43 Z1763 43),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z647 6),Z3522,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1377,Z4046,Z1377,Z1377⟩,(R u70 Z1935 70),Z2696⟩,⟨⟨(R u1 Z811 1),Z3722,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1490,(R Z4140 u50 50),Z1490,Z1490⟩,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z2857⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3183 u58 58),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z3914,Z1037,Z1037⟩,Z1617,(R u43 Z2387 43)⟩,⟨⟨Z527,Z3372,Z527,Z527⟩,⟨Z1198,Z3989,Z1198,Z1198⟩,Z1805,Z2598⟩,⟨⟨Z686,Z3578,Z686,Z686⟩,⟨Z1393,Z4064,Z1393,Z1393⟩,(R u7 Z1971 7),Z2780⟩,⟨⟨Z884,Z3762,Z884,Z884⟩,⟨Z1514,Z4156,Z1514,Z1514⟩,(R u43 Z2230 43),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2925 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z3828,Z931,Z931⟩,Z1541,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3261 u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z3941,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1647 1),(R Z2429 u107 107)⟩,⟨⟨Z577,Z3433,Z577,Z577⟩,⟨Z1283,Z4014,Z1283,Z1283⟩,Z1850,Z2655⟩,⟨⟨(R u71 Z732 71),Z3620,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1417,Z4088,Z1417,Z1417⟩,Z2017,Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3012 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z3876,Z973,Z973⟩,Z1565,(R u42 Z2330 42)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3307,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1126 7),Z3961,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1731,Z2469⟩,⟨⟨Z619,Z3488,Z619,Z619⟩,⟨Z1346,Z4032,Z1346,Z1346⟩,(R Z1900 u69 69),Z2682⟩,⟨⟨Z778,Z3686,Z778,Z778⟩,⟨Z1468,Z4109,Z1468,Z1468⟩,Z2049,Z2841⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3096,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z3901,Z1001,Z1001⟩,Z1587,Z2359⟩,⟨⟨(R u43 Z481 43),Z3325,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1170,Z3977,Z1170,Z1170⟩,Z1778,Z2579⟩,⟨⟨Z656,Z3546,Z656,Z656⟩,⟨Z1381,Z4050,Z1381,Z1381⟩,(R u70 Z1944 70),Z2730⟩,⟨⟨(R u65 Z830 65),Z3737,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1494,Z4144,Z1494,Z1494⟩,(R u43 (R Z2192 u41 41) 43),Z2862⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3198,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,(R Z3925 u50 50),Z1045,Z1045⟩,Z1621,Z2392⟩,⟨⟨Z550,Z3378,Z550,Z550⟩,⟨Z1207,Z3997,Z1207,Z1207⟩,Z1824,Z2615⟩,⟨⟨(R u7 Z695 7),Z3583,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1400,(R Z4070 u50 50),Z1400,Z1400⟩,(R u7 Z1978 7),Z2784⟩,⟨⟨Z896,Z3769,Z896,Z896⟩,⟨Z1519,(R Z4160 u53 53),Z1519,Z1519⟩,(R u42 Z2234 42),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z3835,Z939,Z939⟩,Z1546,(R Z2299 u41 41)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3292,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z3945,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1670 65),(R Z2434 u107 107)⟩,⟨⟨Z590,Z3441,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4018,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1863,Z2665⟩,⟨⟨Z749,Z3641,Z749,Z749⟩,⟨Z1421,Z4094,Z1421,Z1421⟩,Z2025,Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z979,Z3880,Z979,Z979⟩,Z1570,Z2337⟩,⟨⟨(R u42 Z434 42),Z3311,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u71 Z1142 71),(R Z3965 u50 50),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1744 u106 106),Z2479⟩,⟨⟨(R Z628 u69 69),Z3498,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,Z4036,Z1365,Z1365⟩,(R u6 Z1912 6),Z2686⟩,⟨⟨Z787,Z3707,Z787,Z787⟩,⟨(R (R Z1479 u89 89) u125 125),Z4132,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2060,Z2846⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3112 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1005,Z3905,Z1005,Z1005⟩,Z1593,Z2371⟩,⟨⟨Z495,Z3333,Z495,Z495⟩,⟨Z1181,Z3981,Z1181,Z1181⟩,(R Z1797 u107 107),(R u122 Z2584 122)⟩,⟨⟨(R u70 Z668 70),Z3566,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1385,(R Z4056 u50 50),Z1385,Z1385⟩,(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z850,Z3753,Z850,Z850⟩,⟨Z1500,(R (R Z4148 u50 50) u53 53),Z1500,Z1500⟩,(R u43 (R Z2196 u41 41) 43),Z2872⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3232 u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,(R Z3929 u53 53),Z1057,Z1057⟩,Z1626,Z2396⟩,⟨⟨Z554,Z3385,Z554,Z554⟩,⟨Z1214,(R Z4002 u50 50),Z1214,Z1214⟩,Z1830,Z2620⟩,⟨⟨(R u7 Z703 7),Z3591,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1405,Z4074,Z1405,Z1405⟩,(R u71 Z1993 71),Z2788⟩,⟨⟨Z902,Z3787,Z902,Z902⟩,⟨Z1529,Z4164,Z1529,Z1529⟩,(R u42 Z2238 42),Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2909,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,Z3816,Z916,Z916⟩,Z1534,Z2266⟩,⟨⟨(R u71 Z308 71),Z3237,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z3934,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1635,Z2410⟩,⟨⟨Z563,Z3412,Z563,Z563⟩,⟨(R u57 Z1229 57),Z4007,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1837,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3610,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1410,Z4081,Z1410,Z1410⟩,(R u71 Z2002 71),Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 (R Z2998 u106 106) 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z3854,Z951,Z951⟩,Z1553,Z2317⟩,⟨⟨(R u1 Z370 1),Z3297,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z3950,Z1110,Z1110⟩,(R u42 Z1695 42),(R Z2456 u64 64)⟩,⟨⟨Z607,Z3469,Z607,Z607⟩,⟨(R Z1316 u89 89),(R Z4025 u50 50),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1883,Z2675⟩,⟨⟨Z761,Z3653,Z761,Z761⟩,⟨Z1450,Z4099,Z1450,Z1450⟩,Z2038,Z2834⟩⟩,⟨⟨⟨Z161,(R (R (R Z3078 u58 58) u64 64) u188 188),Z161,Z161⟩,⟨Z986,Z3885,Z986,Z986⟩,Z1576,Z2343⟩,⟨⟨Z450,Z3316,Z450,Z450⟩,⟨(R u71 Z1152 71),(R Z3970 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1752,Z2485⟩,⟨⟨(R u6 Z641 6),Z3517,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4043 u53 53),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1923 6),Z2692⟩,⟨⟨(R u1 Z804 1),Z3718,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1486,Z4137,Z1486,Z1486⟩,(R (R u42 (R Z2138 u41 41) 42) u58 58),Z2854⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3179 u58 58) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z3910,Z1032,Z1032⟩,(R Z1613 u64 64),Z2384⟩,⟨⟨(R Z522 u107 107),Z3351,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1193,Z3986,Z1193,Z1193⟩,Z1802,Z2594⟩,⟨⟨(R u70 Z677 70),Z3574,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1390,Z4061,Z1390,Z1390⟩,(R u7 Z1965 7),Z2767⟩,⟨⟨Z875,Z3759,Z875,Z875⟩,⟨Z1511,(R Z4153 u53 53),Z1511,Z1511⟩,(R u43 (R u42 Z2227 42) 43),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2920 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z3825,Z926,Z926⟩,Z1538,(R (R Z2270 u106 106) u107 107)⟩,⟨⟨(R u71 Z312 71),(R (R Z3258 u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1079,Z3938,Z1079,Z1079⟩,Z1639,Z2418⟩,⟨⟨Z574,Z3425,Z574,Z574⟩,⟨Z1270,Z4011,Z1270,Z1270⟩,Z1847,Z2652⟩,⟨⟨(R u71 Z727 71),Z3615,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1414,(R Z4085 u53 53),Z1414,Z1414⟩,Z2011,Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3003 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z964,Z3873,Z964,Z964⟩,Z1562,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3304,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z3954,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1720,(R Z2461 u64 64)⟩,⟨⟨Z613,Z3473,Z613,Z613⟩,⟨Z1330,Z4029,Z1330,Z1330⟩,Z1890,Z2679⟩,⟨⟨Z772,Z3663,Z772,Z772⟩,⟨Z1456,(R Z4106 u50 50),Z1456,Z1456⟩,Z2043,Z2838⟩⟩,⟨⟨⟨Z188,(R u122 Z3093 122),Z188,Z188⟩,⟨Z998,Z3898,Z998,Z998⟩,Z1584,Z2353⟩,⟨⟨(R Z473 u106 106),Z3320,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1158,Z3974,Z1158,Z1158⟩,Z1769,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z648 6),Z3524,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1378,Z4047,Z1378,Z1378⟩,(R u70 Z1938 70),Z2697⟩,⟨⟨Z814,Z3724,Z814,Z814⟩,⟨Z1491,Z4141,Z1491,Z1491⟩,(R (R u42 Z2143 42) u58 58),Z2858⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3184 u58 58) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z3916,Z1039,Z1039⟩,Z1618,(R u43 Z2388 43)⟩,⟨⟨Z528,Z3373,Z528,Z528⟩,⟨Z1200,Z3990,Z1200,Z1200⟩,Z1820,Z2600⟩,⟨⟨(R u7 Z688 7),Z3579,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1394,Z4065,Z1394,Z1394⟩,(R u7 Z1974 7),Z2781⟩,⟨⟨Z886,Z3763,Z886,Z886⟩,⟨Z1516,Z4157,Z1516,Z1516⟩,(R u43 Z2231 43),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2927 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z3829,Z933,Z933⟩,Z1543,Z2276⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3262 u123 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z3942,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1650 1),(R Z2430 u107 107)⟩,⟨⟨Z578,Z3434,Z578,Z578⟩,⟨(R Z1291 u58 58),Z4015,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1851,Z2656⟩,⟨⟨Z735,Z3632,Z735,Z735⟩,⟨Z1418,Z4089,Z1418,Z1418⟩,Z2019,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 (R u43 Z3013 43) 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z3877,Z976,Z976⟩,Z1566,Z2332⟩,⟨⟨Z421,Z3308,Z421,Z421⟩,⟨(R u7 Z1127 7),Z3962,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1741 u106 106),Z2470⟩,⟨⟨Z622,Z3489,Z622,Z622⟩,⟨Z1347,Z4033,Z1347,Z1347⟩,(R Z1901 u69 69),Z2683⟩,⟨⟨Z781,Z3689,Z781,Z781⟩,⟨(R (R Z1476 u89 89) u125 125),Z4110,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2051,Z2843⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3103 u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z3902,Z1002,Z1002⟩,Z1588,Z2363⟩,⟨⟨(R u43 Z484 43),Z3327,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨Z1172,Z3978,Z1172,Z1172⟩,Z1784,(R u122 Z2581 122)⟩,⟨⟨(R u70 Z661 70),Z3550,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1382,Z4051,Z1382,Z1382⟩,(R u70 Z1946 70),Z2736⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3739,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1496,Z4145,Z1496,Z1496⟩,(R u43 (R Z2193 u41 41) 43),Z2863⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3208 u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,(R Z3926 u50 50),Z1048,Z1048⟩,Z1622,(R u43 Z2393 43)⟩,⟨⟨Z551,Z3380,Z551,Z551⟩,⟨Z1210,Z3999,Z1210,Z1210⟩,Z1826,Z2616⟩,⟨⟨(R u7 Z697 7),Z3585,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1402,Z4071,Z1402,Z1402⟩,Z1979,Z2785⟩,⟨⟨Z897,Z3773,Z897,Z897⟩,⟨Z1520,(R Z4161 u53 53),Z1520,Z1520⟩,(R u42 Z2235 42),Z2899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 (R u121 Z2976 121) 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,Z3837,Z942,Z942⟩,Z1547,(R Z2301 u41 41)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3293,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z3946,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1673 65),Z2435⟩,⟨⟨Z596,Z3443,Z596,Z596⟩,⟨(R Z1295 u58 58),Z4019,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R (R Z1875 u5 5) u53 53),Z2666⟩,⟨⟨Z751,Z3642,Z751,Z751⟩,⟨Z1423,(R Z4095 u50 50),Z1423,Z1423⟩,Z2028,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3073 u58 58) u64 64) u188 188),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z981,Z3881,Z981,Z981⟩,Z1571,Z2339⟩,⟨⟨(R u42 Z437 42),Z3312,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u71 Z1144 71),(R Z3966 u50 50),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1745 u106 106),Z2480⟩,⟨⟨(R Z630 u69 69),Z3501,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4039,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1915 6),Z2687⟩,⟨⟨Z789,Z3708,Z789,Z789⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4133 u50 50),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2061,Z2847⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3117 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1006,Z3906,Z1006,Z1006⟩,Z1599,(R Z2380 u106 106)⟩,⟨⟨Z501,Z3335,Z501,Z501⟩,⟨Z1184,Z3982,Z1184,Z1184⟩,(R Z1798 u107 107),(R u122 Z2585 122)⟩,⟨⟨(R u70 Z670 70),Z3568,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1386,Z4057,Z1386,Z1386⟩,(R u70 Z1951 70),(R Z2750 u125 125)⟩,⟨⟨Z856,Z3754,Z856,Z856⟩,⟨Z1502,(R Z4149 u50 50),Z1502,Z1502⟩,Z2223,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3233 u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),(R Z3930 u53 53),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1627,Z2398⟩,⟨⟨Z557,Z3386,Z557,Z557⟩,⟨(R u57 Z1220 57),Z4003,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1831,Z2626⟩,⟨⟨(R u7 Z704 7),Z3593,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1406,Z4075,Z1406,Z1406⟩,(R u71 Z1994 71),Z2790⟩,⟨⟨Z903,Z3789,Z903,Z903⟩,⟨Z1530,Z4165,Z1530,Z1530⟩,(R u42 Z2239 42),Z2905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2910,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z3818,Z921,Z921⟩,Z1535,Z2267⟩,⟨⟨(R u71 Z309 71),Z3246,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z3935,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1636,Z2411⟩,⟨⟨Z566,Z3413,Z566,Z566⟩,⟨(R u57 Z1234 57),Z4008,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1839,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3611,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1411,Z4082,Z1411,Z1411⟩,(R u71 Z2003 71),Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3000 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,Z3861,Z952,Z952⟩,Z1555,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3298,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z3951,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u42 Z1698 42),(R Z2458 u64 64)⟩,⟨⟨Z609,Z3470,Z609,Z609⟩,⟨Z1322,Z4026,Z1322,Z1322⟩,Z1884,Z2676⟩,⟨⟨Z763,Z3654,Z763,Z763⟩,⟨Z1451,Z4100,Z1451,Z1451⟩,Z2039,Z2835⟩⟩,⟨⟨⟨Z162,(R u122 Z3089 122),Z162,Z162⟩,⟨Z992,Z3886,Z992,Z992⟩,Z1578,Z2345⟩,⟨⟨Z459,Z3317,Z459,Z459⟩,⟨(R u71 Z1153 71),Z3971,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u43 Z1754 43),Z2486⟩,⟨⟨(R u6 Z642 6),Z3519,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4044,Z1375,Z1375⟩,(R u6 Z1924 6),Z2693⟩,⟨⟨(R u1 Z806 1),Z3719,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1487,Z4138,Z1487,Z1487⟩,(R (R u42 (R Z2140 u41 41) 42) u58 58),Z2855⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3180 u58 58) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z3912,Z1034,Z1034⟩,Z1615,Z2385⟩,⟨⟨(R Z525 u107 107),Z3352,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1194,Z3987,Z1194,Z1194⟩,Z1803,Z2595⟩,⟨⟨(R u70 Z679 70),Z3575,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1391,Z4062,Z1391,Z1391⟩,(R u7 Z1967 7),Z2768⟩,⟨⟨Z878,Z3760,Z878,Z878⟩,⟨Z1512,Z4154,Z1512,Z1512⟩,(R u43 Z2228 43),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2922 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z3826,Z928,Z928⟩,Z1539,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨(R u71 Z313 71),(R (R Z3259 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z3939,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1640,Z2422⟩,⟨⟨Z575,Z3427,Z575,Z575⟩,⟨Z1272,Z4012,Z1272,Z1272⟩,Z1848,Z2653⟩,⟨⟨(R u71 Z729 71),Z3616,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1415,Z4086,Z1415,Z1415⟩,Z2014,Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3010 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z966,Z3874,Z966,Z966⟩,Z1563,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3305,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z3955,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1722,Z2462⟩,⟨⟨Z616,Z3475,Z616,Z616⟩,⟨Z1344,Z4030,Z1344,Z1344⟩,Z1892,Z2680⟩,⟨⟨Z775,Z3666,Z775,Z775⟩,⟨Z1457,Z4107,Z1457,Z1457⟩,Z2045,Z2839⟩⟩,⟨⟨⟨Z189,(R u122 Z3094 122),Z189,Z189⟩,⟨Z999,Z3899,Z999,Z999⟩,Z1585,Z2357⟩,⟨⟨Z474,Z3321,Z474,Z474⟩,⟨Z1163,Z3975,Z1163,Z1163⟩,Z1773,(R (R Z2511 u50 50) u53 53)⟩,⟨⟨(R u6 Z650 6),Z3531,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1379,Z4048,Z1379,Z1379⟩,(R u70 Z1940 70),Z2698⟩,⟨⟨(R u65 Z821 65),Z3733,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1492,(R Z4142 u53 53),Z1492,Z1492⟩,(R u43 Z2177 43),Z2859⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3195 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z3922,Z1041,Z1041⟩,Z1619,(R u43 Z2389 43)⟩,⟨⟨Z530,Z3375,Z530,Z530⟩,⟨Z1202,Z3991,Z1202,Z1202⟩,Z1822,Z2606⟩,⟨⟨(R u7 Z691 7),Z3581,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1395,Z4068,Z1395,Z1395⟩,(R u7 Z1976 7),Z2782⟩,⟨⟨Z892,Z3765,Z892,Z892⟩,⟨Z1517,(R Z4158 u53 53),Z1517,Z1517⟩,(R u43 Z2232 43),Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u57 (R Z2929 u41 41) 57) u58 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3830,Z935,Z935⟩,Z1544,Z2280⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z3943,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1656 1),(R Z2431 u107 107)⟩,⟨⟨Z579,Z3437,Z579,Z579⟩,⟨(R Z1292 u58 58),Z4016,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1852,Z2657⟩,⟨⟨Z739,Z3633,Z739,Z739⟩,⟨Z1419,Z4090,Z1419,Z1419⟩,Z2022,Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3014 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z3878,Z977,Z977⟩,Z1567,Z2333⟩,⟨⟨(R u42 Z431 42),Z3309,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u7 Z1130 7),Z3963,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1742,Z2475⟩,⟨⟨Z625,Z3491,Z625,Z625⟩,⟨Z1348,Z4034,Z1348,Z1348⟩,Z1905,Z2684⟩,⟨⟨Z784,Z3690,Z784,Z784⟩,⟨(R (R Z1477 u89 89) u125 125),Z4111,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2054,Z2844⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3106 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z3903,Z1003,Z1003⟩,Z1590,Z2365⟩,⟨⟨(R u43 Z490 43),Z3328,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨Z1176,Z3979,Z1176,Z1176⟩,(R Z1794 u107 107),(R u122 Z2582 122)⟩,⟨⟨(R u70 Z664 70),Z3563,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1383,Z4054,Z1383,Z1383⟩,(R u70 Z1947 70),Z2742⟩,⟨⟨Z845,Z3749,Z845,Z845⟩,⟨Z1497,Z4146,Z1497,Z1497⟩,(R u43 (R Z2194 u41 41) 43),Z2865⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3211,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z3927,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1623,(R u43 Z2394 43)⟩,⟨⟨Z552,Z3382,Z552,Z552⟩,⟨Z1212,Z4000,Z1212,Z1212⟩,Z1827,Z2618⟩,⟨⟨(R u7 Z700 7),Z3586,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1403,(R Z4072 u53 53),Z1403,Z1403⟩,(R u71 Z1988 71),Z2786⟩,⟨⟨Z898,Z3774,Z898,Z898⟩,⟨Z1522,Z4162,Z1522,Z1522⟩,(R u42 Z2236 42),Z2900⟩⟩⟩,⟨⟨⟨⟨Z35,(R u122 (R u121 Z2977 121) 122),Z35,Z35⟩,⟨Z945,Z3839,Z945,Z945⟩,Z1549,Z2304⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3294,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z3947,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),Z2436⟩,⟨⟨Z599,Z3445,Z599,Z599⟩,⟨(R u122 Z1308 122),Z4020,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1879,Z2667⟩,⟨⟨Z755,Z3645,Z755,Z755⟩,⟨Z1424,Z4096,Z1424,Z1424⟩,Z2033,Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3074 u58 58) u64 64) u188 188),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,Z3882,Z983,Z983⟩,Z1572,(R u42 Z2340 42)⟩,⟨⟨(R u42 Z440 42),Z3313,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u71 Z1146 71),Z3967,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2482⟩,⟨⟨Z633,Z3505,Z633,Z633⟩,⟨(R (R Z1371 u89 89) u123 123),Z4040,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1918 6),Z2689⟩,⟨⟨(R u1 Z795 1),Z3710,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1481,Z4134,Z1481,Z1481⟩,(R u42 Z2128 42),Z2849⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3118 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1009,Z3907,Z1009,Z1009⟩,(R Z1609 u64 64),(R Z2381 u106 106)⟩,⟨⟨Z503,Z3337,Z503,Z503⟩,⟨Z1187,Z3983,Z1187,Z1187⟩,Z1799,Z2586⟩,⟨⟨(R u70 Z673 70),Z3569,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1387,(R Z4058 u53 53),Z1387,Z1387⟩,Z1952,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z868 u50 50),Z3756,(R Z868 u50 50),(R Z868 u50 50)⟩,⟨Z1508,(R Z4150 u50 50),Z1508,Z1508⟩,(R u43 (R u42 Z2224 42) 43),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3234 u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z3931,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1628,(R u43 Z2399 43)⟩,⟨⟨Z558,Z3388,Z558,Z558⟩,⟨(R u57 Z1223 57),Z4004,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1832,Z2639⟩,⟨⟨(R u7 Z706 7),Z3596,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1407,Z4076,Z1407,Z1407⟩,(R u71 Z1997 71),Z2791⟩,⟨⟨Z907,Z3791,Z907,Z907⟩,⟨Z1531,Z4166,Z1531,Z1531⟩,Z2240,Z2906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,Z3823,Z924,Z924⟩,Z1536,Z2268⟩,⟨⟨(R u71 Z310 71),Z3247,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),Z3936,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1637,Z2412⟩,⟨⟨Z568,Z3422,Z568,Z568⟩,⟨(R u57 Z1235 57),Z4009,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1841,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3613,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1412,(R Z4083 u50 50),Z1412,Z1412⟩,(R u71 Z2004 71),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3001 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z953,Z3866,Z953,Z953⟩,Z1559,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z379 1),Z3299,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z3952,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u42 Z1704 42),(R Z2459 u64 64)⟩,⟨⟨Z610,Z3471,Z610,Z610⟩,⟨Z1327,(R Z4027 u53 53),Z1327,Z1327⟩,Z1886,Z2677⟩,⟨⟨Z766,Z3656,Z766,Z766⟩,⟨Z1453,Z4101,Z1453,Z1453⟩,Z2040,Z2836⟩⟩,⟨⟨⟨Z164,(R u122 Z3090 122),Z164,Z164⟩,⟨Z994,Z3896,Z994,Z994⟩,Z1579,(R u42 Z2346 42)⟩,⟨⟨(R Z469 u106 106),Z3318,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1155 71),Z3972,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u43 Z1760 43),Z2487⟩,⟨⟨(R u6 Z644 6),Z3521,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1376,Z4045,Z1376,Z1376⟩,(R u6 Z1925 6),Z2695⟩,⟨⟨(R u1 Z808 1),Z3721,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1488,Z4139,Z1488,Z1488⟩,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z2856⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3181 u58 58) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z3913,Z1035,Z1035⟩,Z1616,Z2386⟩,⟨⟨(R Z526 u107 107),Z3359,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1196,Z3988,Z1196,Z1196⟩,Z1804,Z2597⟩,⟨⟨Z682,Z3577,Z682,Z682⟩,⟨Z1392,Z4063,Z1392,Z1392⟩,(R u7 Z1968 7),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z882,Z3761,Z882,Z882⟩,⟨Z1513,Z4155,Z1513,Z1513⟩,(R u43 Z2229 43),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2923 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z3827,Z929,Z929⟩,Z1540,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z3940,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1644 1),Z2424⟩,⟨⟨Z576,Z3432,Z576,Z576⟩,⟨Z1281,Z4013,Z1281,Z1281⟩,Z1849,Z2654⟩,⟨⟨(R u71 Z730 71),Z3619,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1416,Z4087,Z1416,Z1416⟩,Z2016,Z2806⟩⟩,⟨⟨⟨Z88,(R u57 (R u43 Z3011 43) 57),Z88,Z88⟩,⟨Z969,Z3875,Z969,Z969⟩,Z1564,Z2329⟩,⟨⟨(R u65 Z405 65),Z3306,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z3956,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1725,Z2464⟩,⟨⟨Z618,Z3483,Z618,Z618⟩,⟨Z1345,Z4031,Z1345,Z1345⟩,Z1895,Z2681⟩,⟨⟨Z777,Z3670,Z777,Z777⟩,⟨Z1462,(R Z4108 u53 53),Z1462,Z1462⟩,Z2048,Z2840⟩⟩,⟨⟨⟨Z190,Z3095,Z190,Z190⟩,⟨Z1000,Z3900,Z1000,Z1000⟩,Z1586,Z2358⟩,⟨⟨(R u43 Z478 43),Z3323,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1167,Z3976,Z1167,Z1167⟩,Z1775,(R u122 Z2578 122)⟩,⟨⟨(R u6 Z651 6),Z3545,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1380,Z4049,Z1380,Z1380⟩,(R u70 Z1941 70),Z2729⟩,⟨⟨(R u65 Z824 65),Z3735,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1493,Z4143,Z1493,Z1493⟩,(R u43 (R Z2191 u41 41) 43),Z2860⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 Z3196 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z3924,Z1043,Z1043⟩,Z1620,Z2390⟩,⟨⟨Z533,Z3376,Z533,Z533⟩,⟨Z1204,Z3992,Z1204,Z1204⟩,Z1823,Z2607⟩,⟨⟨(R u7 Z694 7),Z3582,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1396,Z4069,Z1396,Z1396⟩,(R u7 Z1977 7),Z2783⟩,⟨⟨Z894,Z3767,Z894,Z894⟩,⟨Z1518,(R Z4159 u53 53),Z1518,Z1518⟩,(R u43 Z2233 43),Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z3833,Z937,Z937⟩,Z1545,(R Z2297 u41 41)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3291,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z3944,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1659 1),(R Z2433 u107 107)⟩,⟨⟨Z580,Z3439,Z580,Z580⟩,⟨(R Z1293 u58 58),Z4017,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1857,Z2664⟩,⟨⟨Z746,Z3635,Z746,Z746⟩,⟨Z1420,Z4093,Z1420,Z1420⟩,Z2023,Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 (R u43 Z3015 43) 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,Z3879,Z978,Z978⟩,Z1569,(R u42 Z2335 42)⟩,⟨⟨Z433,Z3310,Z433,Z433⟩,⟨(R u71 Z1139 71),Z3964,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1743 u106 106),Z2477⟩,⟨⟨(R Z627 u69 69),Z3495,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1353,Z4035,Z1353,Z1353⟩,(R u6 Z1909 6),Z2685⟩,⟨⟨Z786,Z3696,Z786,Z786⟩,⟨(R Z1478 u125 125),Z4112,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2059,Z2845⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3111 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z3904,Z1004,Z1004⟩,Z1592,Z2369⟩,⟨⟨(R u43 Z493 43),Z3331,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨Z1178,Z3980,Z1178,Z1178⟩,(R Z1796 u107 107),Z2583⟩,⟨⟨(R u70 Z667 70),Z3564,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1384,Z4055,Z1384,Z1384⟩,(R u70 Z1949 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z847,Z3752,Z847,Z847⟩,⟨Z1499,(R Z4147 u50 50),Z1499,Z1499⟩,(R u43 Z2195 43),Z2871⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3231,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),Z3928,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1624,(R u43 Z2395 43)⟩,⟨⟨Z553,Z3384,Z553,Z553⟩,⟨Z1213,(R Z4001 u50 50),Z1213,Z1213⟩,Z1828,Z2619⟩,⟨⟨(R u7 Z701 7),Z3589,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1404,Z4073,Z1404,Z1404⟩,(R u71 Z1991 71),Z2787⟩,⟨⟨Z899,Z3786,Z899,Z899⟩,⟨Z1523,Z4163,Z1523,Z1523⟩,(R u42 Z2237 42),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 (R u121 Z2979 121) 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z3840,Z947,Z947⟩,Z1550,Z2306⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3295,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z3948,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1687 u105 105) u113 113),Z2440⟩,⟨⟨(R Z601 u5 5),Z3446,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1312,Z4023,Z1312,Z1312⟩,Z1880,(R Z2670 u50 50)⟩,⟨⟨Z758,Z3651,Z758,Z758⟩,⟨Z1427,(R Z4097 u53 53),Z1427,Z1427⟩,Z2034,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3075 u58 58) u64 64) u188 188),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z984,Z3883,Z984,Z984⟩,Z1573,(R u42 Z2341 42)⟩,⟨⟨Z442,Z3314,Z442,Z442⟩,⟨(R u71 Z1148 71),Z3968,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,Z2483⟩,⟨⟨(R u6 Z635 6),Z3509,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4041 u50 50),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1920 6),Z2690⟩,⟨⟨(R u1 Z798 1),Z3713,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1482,(R Z4135 u53 53),Z1482,Z1482⟩,(R u42 Z2130 42),Z2850⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3124 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1015,Z3908,Z1015,Z1015⟩,(R Z1610 u64 64),Z2382⟩,⟨⟨Z506,Z3339,Z506,Z506⟩,⟨Z1189,Z3984,Z1189,Z1189⟩,Z1800,(R u122 Z2587 122)⟩,⟨⟨(R u70 Z674 70),Z3570,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1388,Z4059,Z1388,Z1388⟩,Z1958,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z872,Z3757,Z872,Z872⟩,⟨Z1509,(R Z4151 u50 50),Z1509,Z1509⟩,(R u43 (R u42 Z2225 42) 43),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3235 u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z3932,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1629,(R u43 Z2401 43)⟩,⟨⟨Z559,Z3390,Z559,Z559⟩,⟨(R u57 Z1225 57),(R Z4005 u53 53),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1833,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3602,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1408,Z4077,Z1408,Z1408⟩,(R u71 Z1999 71),Z2792⟩,⟨⟨Z911,Z3793,Z911,Z911⟩,⟨Z1532,Z4167,Z1532,Z1532⟩,Z2242,Z2907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444370 ok2444370)
