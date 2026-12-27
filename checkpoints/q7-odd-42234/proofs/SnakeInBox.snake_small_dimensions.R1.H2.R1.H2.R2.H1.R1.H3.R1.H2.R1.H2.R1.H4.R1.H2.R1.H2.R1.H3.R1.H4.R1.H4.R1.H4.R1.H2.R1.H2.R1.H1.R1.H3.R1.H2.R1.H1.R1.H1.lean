import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2437828 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 139104127639757) (lf 286727) (lf 286727)) (node (lf 125906229469349) (lf 14227767303) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472891) (lf 5704933395)) (node (node (lf 1302663) (lf 9445818464107209818288) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 16912449560) (lf 129204227498147) (lf 129204227498147)) (lf 106115557105825) (lf 52233044189211)) (node (node (lf 118209782145171) (lf 3178773) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783085) (lf 15034024008) (lf 106114751783085) (lf 106114751783085)) (lf 98531217785703672605851654) (lf 1008928926440472734)) (node (node (lf 4228128799) (lf 3195229) (lf 4228128799) (lf 4228128799)) (lf 1515577) (lf 5167996997) (lf 130857454854310))) (node (node (node (lf 1220741) (lf 7584211047) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 16912449543) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808193998979228) (lf 121510599237829)) (node (node (lf 1204243) (lf 8389492828) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 102266661453876) (lf 4094042157) (lf 4094042157)) (lf 5570601027) (lf 51133398294605)) (node (node (lf 3246879172297385738248) (lf 3178789) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 3557187603) (lf 125358687682646) (lf 3557187603) (lf 3557187603)) (lf 44535120453701) (lf 123709622460577)) (node (node (lf 12819095703) (lf 3195245) (lf 12819095703) (lf 12819095703)) (lf 35737953443865) (lf 15906513101) (lf 62129454227529))) (node (node (node (lf 9740205152083120300038) (lf 1080995317913796782) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8486322024707362447494) (lf 14227767313) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691405495) (lf 396364601467912214)) (node (node (lf 29138736029715) (lf 7382745150) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (lf 46734412161093) (lf 139103053766869)) (node (node (lf 120407060603027) (lf 3309873) (lf 120407060603027) (lf 120407060603027)) (node (lf 252230719546621972) (lf 126459138850916) (lf 252230719546621972) (lf 252230719546621972)) (lf 114912455614601) (lf 55531981545509)) (node (node (lf 2885984291) (lf 12080685108) (lf 2885984291) (lf 2885984291)) (lf 34638576115739) (lf 14966989007) (lf 132506789388457))) (node (node (node (lf 1417373) (lf 132507192107185) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 16912449553) (lf 128104984289447) (lf 128104984289447)) (lf 292768064666533936) (lf 48934106505241)) (node (node (lf 810733704834072708) (lf 3350935) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226791) (lf 15704997946) (lf 12819226791) (lf 12819226791)) (lf 125908377215173) (lf 52232909938719)) (node (node (lf 6241624093) (lf 3260741) (lf 6241624093) (lf 6241624093)) (lf 30239992635415) (lf 1486237360290627659) (lf 127558718357668)) (node (node (lf 55528894275619) (lf 1105937) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 123709085573325) (lf 62129722662957)))) (node (node (node (node (lf 1161964990027153414) (lf 132507057823917) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 8412526037914533249156) (lf 14630469639) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557138605) (lf 6107586627)) (node (node (lf 1695903) (lf 811059) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 105564391079976) (lf 129205167022243) (lf 129205167022243)) (lf 141300197695665) (lf 423388948615282714)) (node (node (lf 963870385950048390) (lf 3162391) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 132504104607919) (lf 131954818023496) (lf 132504104607919) (lf 132504104607919)) (lf 127007083520195) (lf 123710025212065)) (node (node (lf 6375596059) (lf 3342685) (lf 6375596059) (lf 6375596059)) (lf 35737953558569) (lf 6241787981) (lf 130857387475110))) (node (node (node (lf 73735) (lf 7584210991) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 11274616849) (lf 100616656707747) (lf 100616656707747)) (lf 4362592315) (lf 990910679573102740)) (node (node (lf 5570207763) (lf 17249050861) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 117659824472116) (lf 7315365933) (lf 7315365933)) (lf 5570650179) (lf 68725718605853)) (node (node (lf 32437539397651) (lf 3162407) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840803) (lf 138552827412566) (lf 3959840803) (lf 3959840803)) (lf 44535120437257) (lf 9445746397716005126304)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (lf 106115288719541) (lf 8707854109071898132676) (lf 57731139051561))) (node (node (node (lf 368657) (lf 1974385) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 14630469649) (lf 22542605918217) (lf 22542605918217)) (lf 106115691372703) (lf 119311441649815)) (node (node (lf 29139004497941) (lf 141303419248833) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 126456051843126) (lf 4228243499) (lf 4228243499)) (lf 11953868503918762827842) (lf 123709890928797)) (node (node (lf 981871590655615122) (lf 3195197) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 15705358438) (lf 103916265447573) (lf 103916265447573)) (lf 128107668906181) (lf 486445941139456068)) (node (node (lf 3422871587) (lf 13422862408) (lf 3422871587) (lf 3422871587)) (lf 270248416591036442) (lf 16040714443) (lf 1080992019110461608))) (node (node (node (lf 253969) (lf 132507191877809) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 12214255640) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421881) (lf 5973385241)) (node (node (lf 30238247673875) (lf 3178765) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (lf 8412670170696942895236) (lf 6376054815)) (node (node (lf 12684861595) (lf 3211591) (lf 12684861595) (lf 12684861595)) (lf 252231819058266134) (lf 129206509478091) (lf 61029808365607)) (node (node (lf 55528894341157) (lf 11274616839) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977645) (lf 132506252353743) (lf 68726792429613)))) (node (node (node (node (lf 1204359) (lf 139104127590573) (lf 1204359) (lf 1204359)) (node (lf 25841275035683) (lf 15301640199) (lf 25841275035683) (lf 25841275035683)) (lf 139101174472861) (lf 51132995624981)) (node (node (lf 139273) (lf 2072795) (lf 139273) (lf 139273)) (node (lf 1053944578930204834) (lf 119858042454056) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545776) (lf 14967087323)) (node (node (lf 31337759301653) (lf 3162395) (lf 31337759301653) (lf 31337759301653)) (node (lf 132504104607913) (lf 15034122324) (lf 132504104607913) (lf 132504104607913)) (lf 118211393151171) (lf 123710025113761)) (node (node (lf 3468267126628559306774) (lf 3277151) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 3825655849) (lf 7315628109) (lf 57731273498697))) (node (node (node (lf 1122439) (lf 132507192090855) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 12214255633) (lf 127005875314855) (lf 127005875314855)) (lf 4362592303) (lf 990910679573102740)) (node (node (lf 3422773267) (lf 16980484285) (lf 3422773267) (lf 3422773267)) (node (lf 15906218155) (lf 126455917625396) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 12839492372788973043740)) (node (node (lf 10404224882845128286226) (lf 3326247) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 15705260122) (lf 33538661834789) (lf 33538661834789)) (lf 3837319124235667931144) (lf 6778806339)) (node (node (lf 10625612834976808796176) (lf 3187075) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 105565532897460) (lf 7449747535) (lf 7047028777))) (node (node (node (lf 630829) (lf 62129722499121) (lf 630829) (lf 630829)) (node (lf 3837174995301750325284) (lf 15301640209) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 864796144299327646) (lf 118761685827734)) (node (node (lf 10182836931263069331474) (lf 3162371) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7449600047) (lf 105565599039546) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 139103053717661)) (node (node (lf 1946378261) (lf 3211583) (lf 1946378261) (lf 1946378261)) (node (lf 103366442524836) (lf 16913350780) (lf 103366442524836) (lf 103366442524836)) (lf 8560226109437932765320) (lf 486445941139210276)) (node (node (lf 3615787041520735256611) (lf 1835141) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12819325083) (lf 8781650092566125297862) (lf 16040960235))) (node (node (node (lf 385031) (lf 141303419347153) (lf 385031) (lf 385031)) (node (lf 8560118005452542083208) (lf 14227767320) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389105) (lf 123709622509769)) (node (node (lf 47832447000599) (lf 3293453) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416605737) (lf 125357211287616) (lf 35737416605737) (lf 35737416605737)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 14832378013) (lf 3195211) (lf 14832378013) (lf 14832378013)) (lf 105015777091735) (lf 129206509461699) (lf 495453140528414758)) (node (node (lf 95119098552483) (lf 12214255623) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311901) (lf 132506252353737) (lf 13429788191944442740780)))) (node (node (node (node (lf 1597587) (lf 9298240007368015970476) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 1916935) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401697964) (lf 414379549934632980)) (node (node (lf 1187977) (lf 1794235) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 15704850472) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 14967070875)) (node (node (lf 48930482233365) (lf 3211553) (lf 48930482233365) (lf 48930482233365)) (node (lf 8855301943827497287824) (lf 131955623329876) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7896134315035445444742) (lf 123709890961569)) (node (node (lf 14966595743) (lf 3228003) (lf 14966595743) (lf 14966595743)) (lf 4362543157) (lf 14832738507) (lf 7047274569))) (node (node (node (lf 1122313) (lf 132507192058031) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 12885426193) (lf 127005875364007) (lf 127005875364007)) (lf 4228341791) (lf 47834326425623)) (node (node (lf 10403094675) (lf 901214) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 102266795671606) (lf 12684992677) (lf 12684992677)) (lf 55530236715075) (lf 123709890977997)) (node (node (lf 87421711769747) (lf 3309867) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339638464533) (lf 15436873830) (lf 31339638464533) (lf 31339638464533)) (lf 119310502125765) (lf 13060754226330580041762)) (node (node (lf 123708011454621) (lf 1089553) (lf 123708011454621) (lf 123708011454621)) (lf 1531963) (lf 7449731143) (lf 132506789404873))) (node (node (node (lf 1679505) (lf 508967238012370992) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 1916945) (lf 97318121824421) (lf 97318121824421)) (lf 1581121) (lf 48934106603593)) (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 119859250413626) (lf 16040468655) (lf 16040468655)) (lf 125907840311491) (lf 9298167940976408625308)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (lf 846777897163456660) (lf 1663051) (lf 130307497435301)) (node (node (lf 93469629776035) (lf 16107217008) (lf 93469629776035) (lf 93469629776035)) (lf 35738222026797) (lf 12396576851988690042896) (lf 1071986469458493610))) (node (node (node (lf 9961593105864873607174) (lf 132506789224625) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218878664867) (lf 15301640216) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744801) (lf 123159866687688)) (node (node (lf 84023517438318590189256710) (lf 3244303) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91880723694654925561987088) (lf 138551351017536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 8117414157133615939732) (lf 3244369) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104465954168982) (lf 1053962173398221003) (lf 131407277777063)) (node (node (lf 125905692565667) (lf 12885426183) (lf 125905692565667) (lf 125905692565667)) (lf 95509714830349899919622172) (lf 8855446076609772716176) (lf 132507057873069))))) (node (node (node (node (node (lf 286739) (lf 139104127639725) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 14228185172) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665325) (lf 6107619411)) (node (node (lf 1433735) (lf 9445818464106941382832) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 98967321215016) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728433) (lf 51133398278171)) (node (node (lf 118209782210711) (lf 3195157) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849709) (lf 125357748158536) (lf 132503030849709) (lf 132503030849709)) (lf 98531217821735768159698950) (lf 1004422578034032798)) (node (node (lf 6375612447) (lf 3244381) (lf 6375612447) (lf 6375612447)) (lf 35737953558581) (lf 6241755211) (lf 1071984270166769830))) (node (node (node (lf 1351813) (lf 62129856897103) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 16912539772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1564735) (lf 119311307415701)) (node (node (lf 1543675923) (lf 8389492796) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 105565196386356) (lf 7315267629) (lf 7315267629)) (lf 6644342851) (lf 68725718605909)) (node (node (lf 3246879176145877778440) (lf 3195173) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 3959873587) (lf 126458199326806) (lf 3959873587) (lf 3959873587)) (lf 40136939708425) (lf 9445746397716005191888)) (node (node (lf 14966579351) (lf 3244397) (lf 14966579351) (lf 14966579351)) (lf 4362543145) (lf 14832738501) (lf 62129454227497))) (node (node (node (lf 756683911430455428) (lf 1080995317913600174) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 14228267092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405487) (lf 423386749323493398)) (node (node (lf 46730922074131) (lf 141304224686305) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (lf 55530505183301) (lf 121510733455517)) (node (node (lf 102815008776339) (lf 3277107) (lf 102815008776339) (lf 102815008776339)) (node (lf 270245118056103956) (lf 15705342052) (lf 270245118056103956) (lf 270245118056103956)) (lf 119310502125705) (lf 59930430971941)) (node (node (lf 3422855203) (lf 12214902838) (lf 3422855203) (lf 3422855203)) (lf 279256166205636650) (lf 16040730831) (lf 128108474212521))) (node (node (node (lf 1679517) (lf 141303419363561) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 16912621692) (lf 128105521160359) (lf 128105521160359)) (lf 292768064666533920) (lf 5973401625)) (node (node (lf 954848892909928580) (lf 3178761) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040452263) (lf 131953878499386) (lf 16040452263) (lf 16040452263)) (lf 125908377247941) (lf 6376087631)) (node (node (lf 3394471143134332141588) (lf 3293509) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 34638307581975) (lf 1486237360290619458) (lf 129757741613220)) (node (node (lf 29140078370853) (lf 1187975) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 132505178595533) (lf 68727060930637)))) (node (node (node (node (lf 1204357) (lf 139104396091597) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 14630838362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557138589) (lf 6107586579)) (node (node (lf 1695919) (lf 679987) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 109962437656616) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197695649) (lf 423388948615217178)) (node (node (lf 963870386419851398) (lf 3211543) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106114751766697) (lf 138551887888456) (lf 106114751766697) (lf 106114751766697)) (lf 118211393167559) (lf 123710025179345)) (node (node (lf 4228112407) (lf 3162463) (lf 4228112407) (lf 4228112407)) (lf 35737953558553) (lf 7315529805) (lf 1908841))) (node (node (node (lf 188423) (lf 7449927759) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 11275477032) (lf 127004935774371) (lf 127004935774371)) (lf 35738356211759) (lf 120960776315028)) (node (node (lf 1812127763) (lf 17249050845) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 119858847760436) (lf 11879686315) (lf 11879686315)) (lf 3615931174303144902723) (lf 68725718556749)) (node (node (lf 50031738724379) (lf 3211559) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840787) (lf 15034171482) (lf 3959840787) (lf 3959840787)) (lf 3837319128084159971396) (lf 9445746397715736690848)) (node (node (lf 35736342749209) (lf 3309935) (lf 35736342749209) (lf 35736342749209)) (lf 101717107974313) (lf 1695823) (lf 7584161865))) (node (node (node (lf 630801) (lf 62129856946257) (lf 630801) (lf 630801)) (node (lf 26940786663433) (lf 14630920282) (lf 26940786663433) (lf 26940786663433)) (lf 105015911309487) (lf 122609976533143)) (node (node (lf 46731190542357) (lf 141304157569248) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 15704965174) (lf 7449468971) (lf 7449468971)) (lf 11953940561512800755778) (lf 139103322218701)) (node (node (lf 981886983952629915) (lf 3277117) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973625493) (lf 131956831289446) (lf 101716973625493) (lf 101716973625493)) (lf 128106595131529) (lf 486445941139456036)) (node (node (lf 6644097059) (lf 14228168788) (lf 6644097059) (lf 6644097059)) (lf 279255615845777434) (lf 14966972615) (lf 1049465172316979368))) (node (node (node (lf 385041) (lf 141303419347177) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 12482723864) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421873) (lf 5973286937)) (node (node (lf 47830433718291) (lf 3195149) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 117660629778496) (lf 35737416622121) (lf 35737416622121)) (lf 8412670172895966150788) (lf 12913148743045081579550)) (node (node (lf 14832345243) (lf 3227975) (lf 14832345243) (lf 14832345243)) (lf 279253966913847318) (lf 120410282221763) (lf 56631493189671)) (node (node (lf 10773132750418941878306) (lf 11275395112) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738221977629) (lf 123709085556937) (lf 13429788193594314358828)))) (node (node (node (node (lf 1335431) (lf 9298240007368016167116) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 15301927012) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971885) (lf 46734814781461)) (node (node (lf 270353) (lf 2072763) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 15033761832) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545760) (lf 14832853195)) (node (node (lf 18143619768329) (lf 3195163) (lf 18143619768329) (lf 18143619768329)) (node (lf 7084346957107568115856) (lf 125358553464916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127007486173379) (lf 141302345490593)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (lf 3825655833) (lf 3984911095072614334532) (lf 57731273498665))) (node (node (node (lf 1237127) (lf 132507192090831) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 12215001142) (lf 100617059360931) (lf 100617059360931)) (lf 4362592287) (lf 1761367)) (node (node (lf 5570256915) (lf 16980353213) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 15704948788) (lf 11879686309) (lf 11879686309)) (lf 111063963566275) (lf 12839492372788972978204)) (node (node (lf 10404368998033204142098) (lf 3162411) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834773) (lf 131956025983066) (lf 33538661834773) (lf 33538661834773)) (lf 3837319128084159971336) (lf 6778806307)) (node (node (lf 106113677910173) (lf 3219847) (lf 106113677910173) (lf 106113677910173)) (lf 101717040857256) (lf 6375989323) (lf 132506789404901))) (node (node (node (lf 1207006484530167824) (lf 508967238281003088) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 3837174991453258285064) (lf 15302008932) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 864796144299262110) (lf 999917878962077846)) (node (node (lf 10182981046451145187346) (lf 3187075) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11879702699) (lf 109963645616186) (lf 11879702699) (lf 11879702699)) (lf 117111478853827) (lf 8265136760400524181660)) (node (node (lf 4093878299) (lf 3244351) (lf 4093878299) (lf 4093878299)) (node (lf 103366442524820) (lf 138554572243056) (lf 103366442524820) (lf 103366442524820)) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 11208532131) (lf 15301910628) (lf 11208532131) (lf 11208532131)) (lf 855787295844155546) (lf 1712209) (lf 131407546245323))) (node (node (node (lf 647175) (lf 132507057660081) (lf 647175) (lf 647175)) (node (lf 8560118009301034123400) (lf 14362001432) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389089) (lf 123709622493385)) (node (node (lf 47832446984211) (lf 3326221) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695672361) (lf 126456722931776) (lf 62125695672361) (lf 62125695672361)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (lf 101717107859607) (lf 129207314800843) (lf 468430992672604198)) (node (node (lf 99517145063587) (lf 12214919222) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 8265082710607389065360) (lf 132507057873125)))) (node (node (node (node (lf 1597603) (lf 9298226494919463764140) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 1917063) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808194401697948) (lf 396363501956268052)) (node (node (lf 1319057) (lf 138554170359994) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 131952670539816) (lf 4094009387) (lf 4094009387)) (lf 1597507) (lf 14698504347)) (node (node (lf 2066179465188917542920) (lf 3244321) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (lf 8486430125394151096454) (lf 141302345474257)) (node (node (lf 10671579287) (lf 3309923) (lf 10671579287) (lf 10671579287)) (lf 31339638497305) (lf 15906480331) (lf 7047274537))) (node (node (node (lf 40134926082057) (lf 131407411994831) (lf 40134926082057) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 12886089792) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4228309039) (lf 52232641372183)) (node (node (lf 10403111059) (lf 901182) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 105565330604086) (lf 15906218149) (lf 15906218149)) (lf 46734412128323) (lf 139103322218715)) (node (node (lf 102815008792731) (lf 3178801) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661720085) (lf 1917152) (lf 33538661720085) (lf 33538661720085)) (lf 128106595147973) (lf 1876069)) (node (node (lf 864779649745649808) (lf 1187973) (lf 864779649745649808) (lf 864779649745649808)) (lf 34638710399019) (lf 7449862223) (lf 132506789404841))) (node (node (node (lf 1286277) (lf 508966138500743216) (lf 1286277) (lf 1286277)) (node (lf 101716168335525) (lf 1917073) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260913) (lf 5973401685)) (node (node (lf 117108525670547) (lf 3260675) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 15033909306) (lf 11745452199) (lf 11745452199)) (lf 125908377182403) (lf 1826911)) (node (node (lf 6241394717) (lf 3178821) (lf 6241394717) (lf 6241394717)) (lf 1499191) (lf 50032947060803) (lf 129757943210180)) (node (node (lf 1351717) (lf 16912523388) (lf 1351717) (lf 1351717)) (lf 35738222026781) (lf 12396716465226540220432) (lf 1941613))) (node (node (node (lf 1302673) (lf 9445818464107210014928) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 15435874328) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171377) (lf 123159866671304)) (node (node (lf 84023517546408279781031942) (lf 3260687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91882494582086001678942224) (lf 116561655005256) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 56630687883331) (lf 1008928926708973774)) (node (node (lf 1302559) (lf 3293521) (lf 1302559) (lf 1302559)) (lf 101167352037526) (lf 1053962173263995074) (lf 128108608413863)) (node (node (lf 125906229436579) (lf 12886007872) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187765) (lf 5839167571) (lf 139104127639781))))) (node (node (node (node (node (lf 548883) (lf 139104396091621) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 14362001415) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665309) (lf 5839151171)) (node (node (lf 1695879) (lf 9445818463007429755056) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 100066832859176) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728417) (lf 52232909905947)) (node (node (lf 819742003734659206) (lf 3227925) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751783081) (lf 126457259802696) (lf 106114751783081) (lf 106114751783081)) (lf 113812943986883) (lf 123710025212113)) (node (node (lf 2080595991) (lf 3277149) (lf 2080595991) (lf 2080595991)) (lf 31339772813337) (lf 7315497035) (lf 127558852591782))) (node (node (node (lf 1613957) (lf 62129856897071) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 196625) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356244535) (lf 121510330671253)) (node (node (lf 1812111379) (lf 8389361724) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 109963242962996) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 51133398294557)) (node (node (lf 3246879176145877762056) (lf 3227941) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 3691405347) (lf 15705227350) (lf 3691405347) (lf 3691405347)) (lf 48933703852103) (lf 8302034753247350751392)) (node (node (lf 14966841503) (lf 3309933) (lf 14966841503) (lf 14966841503)) (lf 4362543129) (lf 15906480325) (lf 7047258185))) (node (node (node (lf 900799099506311300) (lf 1080995317645164718) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1384489) (lf 14362001425) (lf 1384489) (lf 1384489)) (lf 106115691405471) (lf 423386199232135190)) (node (node (lf 46731190509587) (lf 141304224686273) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 15033876534) (lf 4228259887) (lf 4228259887)) (lf 55531042054213) (lf 123709890928845)) (node (node (lf 120407194820755) (lf 3309875) (lf 120407194820755) (lf 120407194820755)) (node (lf 270246767524872212) (lf 131956697071716) (lf 270246767524872212) (lf 270246767524872212)) (lf 119311039013061) (lf 57731139018789)) (node (node (lf 6644080675) (lf 12483338298) (lf 6644080675) (lf 6644080675)) (lf 279256166205636634) (lf 13893198023) (lf 132506789159081))) (node (node (node (lf 1679533) (lf 132507192074449) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 11274616856) (lf 101716705222821) (lf 101716705222821)) (lf 292768064398032928) (lf 5973385289)) (node (node (lf 954862087519248516) (lf 3211529) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 7822338331541218279556) (lf 6376087583)) (node (node (lf 10805813403) (lf 3342661) (lf 10805813403) (lf 10805813403)) (lf 279253966913945638) (lf 113813212455107) (lf 1892455)) (node (node (lf 55528357437477) (lf 196615) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 123709085573321) (lf 68727060930605)))) (node (node (node (node (lf 1335429) (lf 139104396091565) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1835015) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472885) (lf 1744981)) (node (node (lf 927837191354318982) (lf 6577340466) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 116559507521576) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197630113) (lf 414381199000682522)) (node (node (lf 18143619768341) (lf 3227927) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833321) (lf 117661971955796) (lf 132503030833321) (lf 132503030833321)) (lf 127007486189767) (lf 123710025179297)) (node (node (lf 6375596055) (lf 3211615) (lf 6375596055) (lf 6375596055)) (lf 4362543159) (lf 6241755205) (lf 62129454243941))) (node (node (node (lf 319495) (lf 7449927727) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 12080021521) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211743) (lf 118761551593620)) (node (node (lf 3422740499) (lf 17249050813) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 15033860148) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 68725718556701)) (node (node (lf 50031738740763) (lf 3227943) (lf 50031738740763) (lf 50031738740763)) (node (lf 92484965266054652776169490) (lf 125358956118106) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 3246987285079943315464) (lf 9445746396616225063072)) (node (node (lf 35736342732825) (lf 3342703) (lf 35736342732825) (lf 35736342732825)) (lf 106115288719529) (lf 5436465223) (lf 7584161833))) (node (node (node (lf 368669) (lf 62129856946225) (lf 368669) (lf 368669)) (node (lf 26940786647049) (lf 1835025) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309471) (lf 122060287959238)) (node (node (lf 46732801155093) (lf 141304157569216) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 131953610063926) (lf 4228243495) (lf 4228243495)) (lf 11953940565910847266882) (lf 139103322218653)) (node (node (lf 1286173) (lf 3309885) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 138553901154406) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443769540) (lf 468429893160960036)) (node (node (lf 3422904355) (lf 14362386518) (lf 3422904355) (lf 3422904355)) (lf 12819341499) (lf 16040714439) (lf 1080992019110232232))) (node (node (node (lf 647185) (lf 132507057856721) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 12885426200) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421857) (lf 123709622509781)) (node (node (lf 30238650343447) (lf 3244301) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688745) (lf 119859653066816) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172896167501956) (lf 123710025195735)) (node (node (lf 10805813397) (lf 3342663) (lf 10805813397) (lf 10805813397)) (lf 279253416822489110) (lf 129206375243971) (lf 61029808136231)) (node (node (lf 10773348923201055662114) (lf 12080021511) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723839311925) (lf 132505178579145) (lf 13429734148748914294828)))) (node (node (node (node (lf 1597575) (lf 9298240007368016167084) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 15435874311) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971869) (lf 51132995510293)) (node (node (lf 401425) (lf 1925339) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 125355600674856) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 14832853147)) (node (node (lf 31337759301641) (lf 3277083) (lf 31337759301641) (lf 31337759301641)) (node (lf 8855234388183685070992) (lf 126458065109076) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127008023044291) (lf 123709890961617)) (node (node (lf 10805829783) (lf 3342687) (lf 10805829783) (lf 10805829783)) (lf 35737953542185) (lf 14027432139) (lf 7584161895))) (node (node (node (lf 1368199) (lf 132507192090799) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 12482723857) (lf 127005338427555) (lf 127005338427555)) (lf 4228341815) (lf 52232641470535)) (node (node (lf 3025491222364862709779) (lf 1153060608667254972) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12685025453) (lf 131953475846196) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 12839492372788570325020)) (node (node (lf 10404369013426501156891) (lf 3195179) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 29140480991253) (lf 138553095848026) (lf 29140480991253) (lf 29140480991253)) (lf 3837319128084159954952) (lf 6913024067)) (node (node (lf 123705863954589) (lf 1089543) (lf 123705863954589) (lf 123705863954589)) (lf 105565532897448) (lf 7449731147) (lf 128108608659657))) (node (node (node (lf 1286289) (lf 508967238281003056) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325256) (lf 15435874321) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 864796144030826654) (lf 122060220711062)) (node (node (lf 10182981059645553156114) (lf 3195139) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11879702695) (lf 116560715481146) (lf 11879702695) (lf 11879702695)) (lf 125907571876035) (lf 9298167940976811278492)) (node (node (lf 6241361947) (lf 3277119) (lf 6241361947) (lf 6241361947)) (lf 101167217803412) (lf 8560262142083443769480) (lf 130307766132901)) (node (node (lf 11476967587) (lf 15436128358) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 62127843434569) (lf 15906726059))) (node (node (node (lf 385055) (lf 141303419314385) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 14630469656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744825) (lf 123159866687700)) (node (node (lf 47832447049751) (lf 3162383) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446957) (lf 15705047104) (lf 62126769446957) (lf 62126769446957)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (lf 105015642742935) (lf 981897982156300482) (lf 495453140528185382)) (node (node (lf 125905424130211) (lf 12482723847) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 8855378520966094717072) (lf 139104396091627)))) (node (node (node (node (lf 873787397950718084) (lf 9298240007367613317292) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 16107044871) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808194401632412) (lf 414377900465750036)) (node (node (lf 1450129) (lf 2072701) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 138549740404776) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 999920078253801626)) (node (node (lf 3246771085906328846344) (lf 3277089) (lf 3246771085906328846344) (lf 3246771085906328846344)) (node (lf 3959857203) (lf 119861129461846) (lf 3959857203) (lf 3959857203)) (lf 8486466157489704943750) (lf 123709890896033)) (node (node (lf 12819095707) (lf 3342691) (lf 12819095707) (lf 12819095707)) (lf 3825639465) (lf 14027432133) (lf 57731273269289))) (node (node (node (lf 9740061028098951421958) (lf 131407411994799) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486285992611741450374) (lf 13422362641) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4228309023) (lf 423386749323591750)) (node (node (lf 84672462880915) (lf 770110) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906349229) (lf 109963377180726) (lf 15906349229) (lf 15906349229)) (lf 55530505150531) (lf 123709890977949)) (node (node (lf 120407194837147) (lf 3211569) (lf 120407194837147) (lf 120407194837147)) (node (lf 270246767524986916) (lf 16107962480) (lf 270246767524986916) (lf 270246767524986916)) (lf 119311039013063) (lf 59930162520133)) (node (node (lf 1008894837821505680) (lf 1089560) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 34638710399003) (lf 14027448523) (lf 128108608430249))) (node (node (node (lf 1417349) (lf 141303419363565) (lf 1417349) (lf 1417349)) (node (lf 92919941079177) (lf 16107044881) (lf 92919941079177) (lf 92919941079177)) (lf 35738356162593) (lf 48934106603545)) (node (node (lf 117110136283283) (lf 3293443) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 117111747322053) (lf 52232909938767)) (node (node (lf 4093878293) (lf 3195205) (lf 4093878293) (lf 4093878293)) (lf 34638307680295) (lf 50033081278531) (lf 129757943210148)) (node (node (lf 29139809902627) (lf 139271) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311931) (lf 12396716465226540187664) (lf 68727060930661))) (node (node (node (lf 1433745) (lf 9445818464107210014896) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 1916952) (lf 129204361732267) (lf 129204361732267)) (lf 106115557171361) (lf 1794139)) (node (node (lf 100615985488019) (lf 3293455) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494649641645491191824) (lf 117661166649416) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56630687948871) (lf 1008928926708973726)) (node (node (lf 2214846491) (lf 3342673) (lf 2214846491) (lf 2214846491)) (lf 855785096552431766) (lf 1053962173398212802) (lf 131407143297191)) (node (node (lf 99517413531813) (lf 13422362631) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187757) (lf 6107603027) (lf 130307900350669))))) (node (node (node (node (node (lf 548899) (lf 132507057823949) (lf 548899) (lf 548899)) (node (lf 8412490009117514285188) (lf 14362402902) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021045) (lf 5839151123)) (node (node (lf 1433759) (lf 811091) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 102265856147496) (lf 129205167055019) (lf 129205167055019)) (lf 106115288670369) (lf 423388948615282762)) (node (node (lf 963857191810515078) (lf 3277077) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132503030849705) (lf 15705112648) (lf 132503030849705) (lf 132503030849705)) (lf 118210990497987) (lf 141302345490653)) (node (node (lf 4228112411) (lf 3293533) (lf 4228112411) (lf 4228112411)) (lf 3825655861) (lf 5436448837) (lf 1071984270166769830))) (node (node (node (lf 1105927) (lf 7584211023) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1187864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356244511) (lf 120960776315076)) (node (node (lf 3422724115) (lf 68726725247036) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 116560312827956) (lf 7315234853) (lf 7315234853)) (lf 6644359235) (lf 68725718605901)) (node (node (lf 1269787) (lf 3309861) (lf 1269787) (lf 1269787)) (node (lf 3691405331) (lf 131955757547606) (lf 3691405331) (lf 3691405331)) (lf 44535120453641) (lf 9445746397716005191840)) (node (node (lf 8191210140627843104918) (lf 3342701) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 3825541145) (lf 15906611405) (lf 7047258153))) (node (node (node (lf 237585) (lf 1076488969238724782) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 14362484822) (lf 26940786663461) (lf 26940786663461)) (lf 106115691372719) (lf 122610110881943)) (node (node (lf 46732801122323) (lf 141304224555201) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (lf 55531042086981) (lf 139103322218709)) (node (node (lf 837756402579759250) (lf 3178813) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 138553766936676) (lf 103916265447589) (lf 103916265447589)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 2886000675) (lf 12885991488) (lf 2886000675) (lf 2886000675)) (lf 279256166205571098) (lf 14966972619) (lf 1080992019110461640))) (node (node (node (lf 918828892453732484) (lf 141303419363505) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 12080021528) (lf 128104984289445) (lf 128104984289445)) (lf 292766964886405152) (lf 48933972287513)) (node (node (lf 1237015) (lf 3227913) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 109964048269376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412634141899923931268) (lf 6376054863)) (node (node (lf 10537361557) (lf 3162439) (lf 10537361557) (lf 10537361557)) (lf 279253966913945622) (lf 120410416455883) (lf 61029808365639)) (node (node (lf 55528894308389) (lf 1105944) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 132505178595529) (lf 68726792429645)))) (node (node (node (node (lf 1597573) (lf 139104127590605) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1835143) (lf 1368103) (lf 1368103)) (lf 139101174472877) (lf 51132995625029)) (node (node (lf 1187857) (lf 2072811) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 117659019165736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7121298999747529801888) (lf 423388398255423514)) (node (node (lf 13745439023113) (lf 3277079) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607917) (lf 119860995244116) (lf 132504104607917) (lf 132504104607917)) (lf 127008023060679) (lf 141302345490641)) (node (node (lf 6375858207) (lf 3244383) (lf 6375858207) (lf 6375858207)) (lf 31339772715033) (lf 7315497029) (lf 7047274597))) (node (node (node (lf 581639) (lf 13503521126143398363182) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 12080783412) (lf 127005338443943) (lf 127005338443943)) (lf 4362592311) (lf 120960574849172)) (node (node (lf 5570224147) (lf 16980484317) (lf 5570224147) (lf 5570224147)) (node (lf 12684992683) (lf 125356405981236) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 12839352759550854397980)) (node (node (lf 50031738707987) (lf 3309863) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 126458467762266) (lf 1482805) (lf 1482805)) (lf 3837283095438648967176) (lf 6913040483)) (node (node (lf 10625473221738958618640) (lf 3252619) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115288703145) (lf 6376005711) (lf 62129453998121))) (node (node (node (lf 630813) (lf 62129856716849) (lf 630813) (lf 630813)) (node (lf 2066251531580122365960) (lf 1835153) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 864796144299327662) (lf 122060287959190)) (node (node (lf 46732801187861) (lf 141304157438144) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (lf 11953940565911115702338) (lf 139103053717709)) (node (node (lf 2214830107) (lf 3162431) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 16108044400) (lf 846777897163456660) (lf 846777897163456660)) (lf 7969930299079227113608) (lf 486444291670442020)) (node (node (lf 6644129827) (lf 14630821978) (lf 6644129827) (lf 6644129827)) (lf 12819325099) (lf 16040845519) (lf 1080992018976014504))) (node (node (node (lf 253959) (lf 132507057856689) (lf 253959) (lf 253959)) (node (lf 8560081976655523119240) (lf 13422362648) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 119311441764553)) (node (node (lf 47830836387863) (lf 3260685) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446959) (lf 15033958464) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 123710025195727)) (node (node (lf 12684894365) (lf 3162443) (lf 12684894365) (lf 12684894365)) (lf 105015777091751) (lf 120410416439491) (lf 495453140528414790)) (node (node (lf 10773348927599370608674) (lf 12080701492) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 68723839311917) (lf 132506252353741) (lf 13429788193594314162220)))) (node (node (node (node (lf 1335443) (lf 8855504637150434525356) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 15436144742) (lf 30239724216359) (lf 30239724216359)) (lf 7084401006900703232156) (lf 414379549934633028)) (node (node (lf 663569) (lf 1925307) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 126455112319016) (lf 3288703019) (lf 3288703019)) (lf 9445602264933327044768) (lf 14967070923)) (node (node (lf 18143619751945) (lf 3178785) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497320592) (lf 15705210964) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 127008023109831) (lf 141302345474265)) (node (node (lf 12819112095) (lf 3195235) (lf 12819112095) (lf 12819112095)) (lf 35737953542169) (lf 13758980293) (lf 62129454243881))) (node (node (node (lf 1630343) (lf 132507192058063) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 12483436602) (lf 127005875298467) (lf 127005875298467)) (lf 4228341807) (lf 52232641470487)) (node (node (lf 10134659219) (lf 7449862207) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 138550545711156) (lf 15906250925) (lf 15906250925)) (lf 46734143692867) (lf 123709890978005)) (node (node (lf 10404369013426366930962) (lf 3244331) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33538930286629) (lf 15302656100) (lf 33538930286629) (lf 33538930286629)) (lf 114912455614661) (lf 6913024035)) (node (node (lf 123708011454623) (lf 1106053) (lf 123708011454623) (lf 123708011454623)) (lf 105565532881064) (lf 6375989319) (lf 128108608659625))) (node (node (node (lf 1417361) (lf 508967238280806448) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750308872) (lf 15436226662) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 860289795624386718) (lf 1777753)) (node (node (lf 10182981059645553180693) (lf 3219847) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12819243183) (lf 117660227125306) (lf 12819243183) (lf 12819243183)) (lf 117111747289283) (lf 9298154428528259072156)) (node (node (lf 2214830101) (lf 3309887) (lf 2214830101) (lf 2214830101)) (lf 103366241058964) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 11476983971) (lf 1917061) (lf 11476983971) (lf 11476983971)) (lf 35738222026805) (lf 62127843418185) (lf 131407411765419))) (node (node (node (lf 647215) (lf 141303419314353) (lf 647215) (lf 647215)) (node (lf 1342097980676988962) (lf 1835032) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 106115691323553) (lf 119311374647496)) (node (node (lf 84022336846697872777953286) (lf 3211535) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446953) (lf 131954281152576) (lf 62126769446953) (lf 62126769446953)) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 14832607389) (lf 3211601) (lf 14832607389) (lf 14832607389)) (lf 104465954168998) (lf 1053955576194228418) (lf 131407277777095)) (node (node (lf 99517413499043) (lf 12483354682) (lf 99517413499043) (lf 99517413499043)) (lf 95507501207548606221221916) (lf 8855446076609906966672) (lf 132507057873101)))) (node (node (node (node (lf 1122437) (lf 1957999) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 16107233392) (lf 56628540137507) (lf 56628540137507)) (lf 9298010295745849426076) (lf 414379549934518292)) (node (node (lf 1712273) (lf 68726792364093) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 100067638165556) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 1810525)) (node (node (lf 3246879176145877778452) (lf 3326241) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 3557187619) (lf 15034138710) (lf 3557187619) (lf 3557187619)) (lf 1646665) (lf 141302345441489)) (node (node (lf 14966579355) (lf 3178861) (lf 14966579355) (lf 14966579355)) (lf 3825639449) (lf 14832771277) (lf 7584161893))) (node (node (node (lf 9740205143287027277830) (lf 1080995317913796814) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8486322021408760414342) (lf 13422960712) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 96111964126363120197550110) (lf 423386749323591702)) (node (node (lf 1220629) (lf 7382745150) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 102814874558611) (lf 3244337) (lf 102814874558611) (lf 102814874558611)) (node (lf 270246767524986900) (lf 16913268860) (lf 270246767524986900) (lf 270246767524986900)) (lf 128107132035271) (lf 59930162520101)) (node (node (lf 2617548835) (lf 11275378728) (lf 2617548835) (lf 2617548835)) (lf 33539064487963) (lf 14027448519) (lf 132506789388489))) (node (node (node (lf 1679493) (lf 132507192107217) (lf 1679493) (lf 1679493)) (node (lf 128104447402149) (lf 16107315312) (lf 128104447402149) (lf 128104447402149)) (lf 35738221944865) (lf 5973401673)) (node (node (lf 117110136348821) (lf 3326211) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (lf 125907840344261) (lf 6376087639)) (node (node (lf 6241361941) (lf 3227973) (lf 6241361941) (lf 6241361941)) (lf 34638307680279) (lf 1486230763086635074) (lf 1062977070777794724)) (node (node (lf 55528088969251) (lf 1187847) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 114912858317001) (lf 62129722662989))) (node (node (node (lf 1695889) (lf 8892402629997261095088) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 16107044888) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728441) (lf 52233044189267)) (node (node (lf 118208171532435) (lf 3326223) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494649641645356941328) (lf 119860189937736) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 98530627489893313900199942) (lf 1008928926708908190)) (node (node (lf 2214846487) (lf 3178845) (lf 2214846487) (lf 2214846487)) (lf 104465886920854) (lf 1679437) (lf 130857454854342)) (node (node (lf 125905692598437) (lf 13422878792) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187741) (lf 5704933443) (lf 130307900350637))))))
set_option maxRecDepth 524288 in
private def p2437828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c4504d2d8e0e34b2698c7dd114134be5d88a630db61a7c69787071a6234cc51d83a91a6f28bc69ac8a51a560f8c51b4d33917a34ac2148a369a63027404d88bd1a56108c51b8497085228ea697c07f00f634b634886fe9a57225c52d4bb1976201fc03d86c10d8e1bfa694c31b0679349e05f8d1c9a4b03741ab4d23876a0d52690c2010f99347e305888c9a3b12d43164d1b83ce2eaa5d8c05900aa2ec434886d29a33080413a4d178fb61d225dacbb500f1345641088b89a2703341a04d1184361dc2685c1e706792ec668586ed1496290c2fe8bb1145e1a7c5138caf8cd232ba687c893146d2ec63838d0f0db622cc4498a371762315451d4bb1813a026c03e807b1762115c24a4bb1813a026c5d84d0f9a16016402a86d90dda1b5a686c5fb1961342e03f807b0d221c0a684c3a5144d341e1fd84569a0b079c1a24d0385ee0952680c65b19ff17ec31f4cfd817e03341a98a2e99f7197465a4cf981e218fa67bc2f710a933d6262861699e71a7c3944cf18bf6185a677c7a5175933b62fd8618996f027404c8381072632da675c32319d317ec4464ce7846e1e22672c2370f09338e2fe861899c30ea424c4cdf903e1dc266ec42908c5336e261874899a303c46684cd98656223266bc8c3116933563bc837e989f313c4514cd38bfe18045bd4cd1884a0d9a667c0bf06a933364ef808f0186032c5bd4ccb835a032408f4cc988460dfa46ac9b311a92e2e0788a2691af235c25f8b8a97072e0c03c4cc789de1902662c31b06cd330e064833e97fb03345fe4cc187320c741eb833c997f1ef43bf4cbd84620dfa474c8e900a51d163a2861a99770f544524cb987c6229265bc273046228ca65ac5fb195d234e3d28ca891a3234c4684cb388460f5424a4cb189f218f2657c0cd0c3132b618e8cab819a0cfa654c4c50e9126ae03c882f11fa264c4d5496f936225ba20dc4af0b2e13aa20cc41b00c21062653c34106860e041ea8498986f17bc61b4ca5875a328e118827297bb10445ee4ca18b4216743ad4c9f907208d43c04c9d875a0dda64dc1b90d9a1c9a63ac51718e932662d380670d9a206a64bc13d0d3932562d184e499271454649877f0caa20e441b81030119324e00d85150efe1e1441c823a9923168c2754c8f9072220a646c76113a5322e1cd8c898076049229ec64f0a7a1952643c19503421252642c40d06a5320e286877e99031bcc3914c7f8d8a189a63ec311092131ee118837a98f32f7c3c44c778de6142c3294c75906e1dfa639cc0d06fd31c640f88b898df12b43134c6d841e1e22635c23706f531a6277878898cf080c3ae4c658d8e13843184c63841e0d92630c20f0f01317e270862c98bb083c1bd48578fb6215a62dc42f1179316617b825692ab01e421f88fb135225524a4c9b312912e165c2898098af1b7c62ac4291179314620a841318a1314e10087c10fe61d7260fc5af183d301e1d78c0697cb0ebc5f24c519016019a4c5c9b11315313e1ea8350989b0fec1a84c4b875e0c4424748ff932a238603c88e111fd31261f183c4988f222c30d4c45895a146a621c80700cd310641588b8987f1f6c4514c3d89c21d6a61dc80b101a05b40334c399016221261bc807110930d60dc8c1b9016306a619c82118631cbc3b74c2f89f230b63978772985711041bc4c2984621e02613c50f0efd309641688ba984708c45ed4c2185c2023260fc5b111713076376864e983720340334c198d8a305e26e8626982b0c8c1b2491193622442609c8bd0b7622ea608c079026623dc489c9b31225303e2b284b2981b108c45e4c0b904e22e2604c6df1179301e1888496980b0fb41a24c03840230063e1875c97ff138c0334bfd8bf6186a5fdc3dd11492fe626b862697ef20440334bf583aa0a325f9c6db11712fc618d834097df1b6c3274bed87520de25f5c6f90ca92fa63278be78db622f25f2c31109312f8e336864e97c30f5c1e14bdf903e22ea5eec40f00cd2f6e1d5837a97b3136c3134bd7900a1d725eac4e10d8e189a5e9c4ef0ca92f461d7820104d92f3e41088ba979b0ebc1fd8bcb84020d425e4c20109c21d825e3c4f70edd2f1616688ba925b26bc4964bc38c7a16e445c4bc18a1e2eca5dfc7bf177b13842ab4bbb89fa18f42dd876e977313bc31e4bb78a1e1e125dac8f912d726bc4b546dd8c061b7427e863c97630ea45d84bb38cde19425d8c40d09312ebe18e83e306792eb6262874c97571cbc3a54ba98fc61f940294ba789c6188c1ab840b174b10240334ba38bfa22325d0c7610eba16944048066973f1d843ae85a509c92e762e682e501192e6e07a80f316d12e6653b80cd15592e5e05f8618972b076c3b14b93817e0d025c8c4bf0e912e3e0788366971b086c1b24b8b91aa00225c4c0c70c312de600481e916f12e1e02981af11d62e164d98918970723dc5c0c05316ff235c4754b7d91a6031c468c8d100112dee0048b7980a623444d888e896ef1e7c3a54b7591ea26c44ba4b7389f21dba401c8031002019a5b8c43511752dbe3ee8b6d87da228a5b5c50f0c992da610f822116cf002403c88d5136623da5b2c8f700f12d8e118878496c308043b04b5f95621e5455a4b5d962a1e5458c4b5b963e197c5804b59957a197c5604b5796ae2aec1cc8a9e96af0e1c1c68aa296ab2d545a0879516892d563c7879f1695) (q (ReplayFast.packedGroup 6 0xb411344ff805e13fa281c02f0a05140601785008bb3025c2ec45db812e176a2eec0970bb9364604f8d90988b00dc6224c95804a3252648c0251921147601b851c8a3300dc28c451b806e146a274c02509d117e604f85f88be7027c2f945f7813e17da2fac09f0be9038601080e081c700840714315813a0c52189c09d06250c6604e83188377026c0dd40438062010a022c031008906f604d81bc973b00dc5ce410580660412083c033020d042e019810a821300cc0844241806a090211dc0350475139601284e481cb00840724317813a0c5a106c023041908fe01a823e848700d4121423d806a08f2275c02509d5139e01284e689db0094276420b8046082a103c023040d08260118208840b008c1024dd1813637426c2c5971b09106e012841a998f198c078836b06ce083c4458cc70f0d38ae3318cf89c53222419281eb0e95389e3fe875c9c4b145c3c44e238cee1c8a710c4f91bdd387e0dc84989c3b173c2e088829c3721f42e1888498c7318c3c04e19884622ea70bc67b0c9d385628786710a99384e12e85509c2310ec45d4e0f83fe09d2706c6df1171382e26a84b29c13137c3af4e078c062c32702c5ef0e51380e3fb87f900cd38060af88a491eb23d403c4dff85620a326e1c4f91b8537f62998535093a133a6fdc3f5114937e616882cf06c937de06483f5067d37d618d83871be70fd44528df182be0cfa478c053132623c26f7c6df0c0618f26f6c7db0ec537ae18d80f1070a0da26f4c1b90929235646a800892c7264c4b14b7f85f2014c5bf893c92bf26bc4af4de7858a0b0c1b24de5817e0cfa4aec9b312b9378e40f88b70c86378627787829bbf0da46eec0f114e1376e10f87370ee137662f5872496eb2dd403c4dd78b42153a6eac6711ba71b6c3264dd1832605940de4dcf961a198c5384dc39b861dba6e6c3d51145372e3ee88a29b931bcc3264dc78ae212ca6e2c603161d370e44386409b83225c58b4dbf919217c44414dbd89be1d6a621c7db10b520564048c429027204c032881492cf26c44b34dbb8e961d4439884c89b731cbc41087709b6f08c41bb4cf78f4633da6dac323086a0f126d9cb71117636c62148aba9b5f08dc1bf481780c6018440b44518a1a1e12227c451010e113a6d6c4f90c8536ae07886429b5310f46d3c6e91179198607886610c81369628c85bf0b9a21fa6d1c44d1739368616f828c9b3f1b4436780669b3b1b2c36680669b37018c03284169b331e3c3b94d9786aa0d440b980e29b2b2b841ee8af4973f2e7c6c9c0250ec136462d085f299531cbc6544d8f83ea1d72610c0351841363601080250c59362e18e831b157136260d086549b0f1cbc5a448f5936223d26c2c4af0aed31464e98c51155d360e01080250c5d35063dc8d409b0301e407b88fb1352243a6bfc31d067935f618d8b8e9af70bdc42d4d3b813e026427784f91a7535e63c687489aef18ec2994d758cde2daa6b8cbfb1adf226451b4d6986360e1c1b34d67898a14aa6acc0190a2a041432a4d3580aa23ae44a8a5a915734d452b4845912201565d8809f0136015402c88eb108a1b4c36b88ab0e5521166ac88449acb079c1a04d5d813e02644f1807f0aaa155c269851c9a83027c04e87db10fe20c452d4d3784561e0269ac8210edd21165d888eb00aa016436a884514a6298c34f809f01361cac6988a5f119228ec5fd8d68908b23ac6ae805500b21b5436b8a631ace1a7c69b869f1762211268cc03b04a5211668c809f01361cac53189e300fe193432780e7108a28ec4668d091a6a146c3df8bbc9a6b12b4283862d147e02fc513866b114204843ed803b1a961d6a422c07d00ae01fc46488451a6a006c2588a5b112e0a2c45087db0fb134d64dd89e300fe146c270862d01ba350400e83a903f632ec1a84d19813e026c3958a630c9a193c277850f0a2a28fc69a8a2f1a321e2c3d987b7119a35bc5154d1994c6027c04e807d00ae26ec4f18d19119228ec5fd88a1114a28dc3ed83d5112e21fc3ae881f03f622ec00e828d084602ec1e94d19813a026452f88cd1aca35bc51583af1a3135be4dd89e31ae235bc080801d046e07ec1bb846f06a135ce01d85309ae30ea46b7cd41144e18b43358d6d807635ae25a85309ad334ac51b4d67948e35745258a630c061b7c34f8a5b114a1a2445e8897077a28da6b2c78b0f562ef451f4d6387da22926aec8ab1ab935863018cb09abf14543264d5d91d62ec404f809b0e56293a5dec09f01322ef26a2c09f013a35126adc6650c2d35663638a4e9aaf1efc61e48eb80aa016452788eb148e19b46a886d69aab08046a9c7b70ec135464478a5a9a9f10a445d4d219a421d8a475ca4b0dbe23aa69fc7bf11092ea61b1877491f323e403c48f789f21902475ca4f1496180c38b865713be023c34f86870d1222e445e863d0c7e0b442dc818b094a01e447b89b311d625c46a78a430d8e298c69f88a1114a297c0a98ba89a9f185c2c0855e9a9b1ecc3ad4d4b8f8228aa6a4c4a50abd351e40f88809a8b20144404d43886a22f265bc3a7196e28aa6a0c07b13c603740824d3b8a9e28fa697c35306ae08041da4d2d8f721efc52b872f14a52ec66968d2f14662ec453186db0d3e34ea69fc09f013a22e4450881f1a7b1f6c4404d3b813a026c45e8c5b084628ec65d84949a5b01fc03d8d2c9a73) (ReplayFast.packedGroup 6 0x163430d4f258bfe180446a4f2383ae0a2a734c4391cd12fbe0738bee9e43033c06388e911da23444738215007e094a78fc4b50c2d3c7678d82370caa1bdc77e4f1b846e145c77e4f19898a186a78bc8e7007d3c56014802d04a53c4e048809504ad3c4626287a90c2e221c5d64f0f858e0b3c1284f0d89462232733c341019a29b25c4c601171112ee2ff84bb0c2d03e61b38df91cce03e2785c4b50ec53c2626287509e0f20845794f05898a187a781c31d07c23c06067833e9dff066424a4efd802a004401a4efb8076095277ccd7516993bde489893504ee0f2405281329deb1fcc7774ef38ffe1d8a778c03b0a693bbe3d9875c9ddb22545a84ec583ce1cbc68d882d1d893bae0f38d7e9dd3079c3a84c1185963042773c81f17e53b9639b8b669dc7143c3dc8ee190621dfa76fcb3910422cf276ec39d1d430c747504edb8682184e44386130e993b6658d8ed7911e2c5a76ac82116e13b4e0ee81e319a53b462ff860111a13b3e3d48bac9d9b03345324ecb9cee2ada764cc5515453b1e30588d89d8b1d345b2858f17013b0e1a080bf0c56349c34f88870d113b063f78053134d3afe24e85029cfb39f454e4ebd887222f275dca55142a2e0a75cc7b11605349e3a68d2706813ade73f8b349d6b18244464eb3843208545b34eb183b63302757ce79167d3ab64478af49d5735d45e08c270b9e068c37f4ea98ec21d6c15d82049d4f32842f94ea585ee1182751c627116a138c5ee4ea187be3a7e0f1833c9d3b095c12a81bf044d2ee65dc877e9d3710d45c64e99886a0d9a74bc5cd0a313a562e9881f10f53a4e4478b069d23223c5a74e8f911e2d22746c4db09653a2e2df85f29d133a145a34e8785da2162742c88f16853a0e4478b249d0310e421b8b829cff223c5984e7d911e2a6273dc3d5067939e64478b3a9cef223c5594e75911e29f2739c90511d939c62c888e89cdf02ac3474bb5805e10dc45c85b9176a1402525ca4b002a004400989969cd7129c2d686190c2e031c29085871cd539b618e888c9cc7398c0984e6b8996256c4b388d10e6e1402734c4371b01399e48688f89ccb131c30b4e6392262d92730ce6107460e645414e6195120e745514e5f9cbe0e441ce8a9e9cbf2a0c1c38a8494170f5c5054e5d9656396e36f8b1e9cb318fc53e80f1159515162a2854910fd395e06f840b06a5395672a8a85074e29a272ac39307222992729c3a70076095a728c1990379393e40a806709c61d8a726c2df05c60762725c2350f1139263dc877e9c8f00dc01986509c83172c28e4db19b623902722c429086a2aea6d8c8bd1a8636c2721cd43159539065688c5b157138d671a8b4e9b27008c6c94e3f810e1c0237ec02300420d5237dc6fd01121bea71ec1a3020d38ee580866b14ed38e626e854e9c6f134c2a74e358fba2d0a719cac7142e2a7a718ca7501e22b0a717cb1f0cc629da685cd0b15b538b631681750c4d38a608083789a17228c1f18aac9427005c5094c33997222843ee8aae9447018c0a34a1f806e00d43c44a1b8e5e086c44687730c720da2503c1d5140d285e0f38bae94270374507c35506a60ae41034a0b863a0e546854a07855a0812501c323084a0e245c649ff83ca2eaa4fdc31b1c5127de32c8d0c93e71e34619401d93b200724f7c9cd13e527ae4e589ee93cf271c4f549e39386279a4f0c9db13c526de4e889e09367275c4d949b1939226c24d7c9c1135d26a64de89a8934327544d0499d93a626724cdc9bf133526664e28998932f273c4cb408d937602324c9c9bb132525664dc89588063007c0184027936a009a021c01f0085011600f8044807f024401f403d812200f2020c091008100fe014803e807b00a401e404180520102046c9b70119005600a808c8027004c04640118022023200eca1f003927ce503801c93df280c00e49eb93f600724f3c9f30039278e511801c93c3283c00e49b3943600724d8c9ff003926be4f7801c9353279c00e49a1942e00724ceca130039266e4f5801c933327dc00e4997941600724c9c9e3003925664f0801c8107020c00e40818102007201bc037003900d601a801c806300c400e4027804e0072042c085003900ce019801c80a72564029400992b2002248fc959123d24c64ac893080f3264c03c48dd932623724c3c993130d25ee4c9897a91df26a447748df9352237a46dc9a911b525864d4896091fb26bc47e48d9935e2362492c9af124924364d7890c920b26bc48248e7935e239a39cc9b30e7126064d989a092e326cc4c0494f936625c249ac9b31269248e4d98922920726cc48149459362253a499c9b1126524a64d88928921326c44844739932e1ce24a1c99d0e7123f64cc873891f7266c39c432d92860cb2479c945065901e647e807891df23ec03c405391e6014a476c8ed00a5237e47780528013237c00448dd91ba002246dc8db0011236646c8008998f0e4c6634ba7804a2e9a6d6c65f1b5932a63c88ca8992700546494b9b80562e6a5b4c02d16d1369601b8da49ab300546ac4d998e5e3662628c80518a1332e1cb8cca9b731e346dc4da3806e368a228c7b508a1346e3c98d1a9937231c64d40f9805603e217ec09505f90bee04a82fa85ff025417f41b1812606c20d7c093035d0be604a82f881f700ac07d40f7805603da112c02d0449088e0168222844f))) (q (q (ReplayFast.packedGroup 6 0x307c2db8532a04f330c01d8ea10dd21b9c80c88bb105223bc5b2891d1e8e06c42eb8d779aee048a80cc8b71d02175c429858f1de1404e5858b5314c2288422c88bd1a8622e421c8437104e23bc5b2890f123a2a047edc7ad073a0c7401d866b19863d1c0d885d702463ecc2998fa50c72077444681cb04a53ca680290131fb623341ce8c6598ca4064810902514d93c5e47c8f171e5140862148a6ca033319480c87ad07360c7460988bb10523e7437286df2042409451c89f915e22d948078f46a04b0f5c752502395e635d45755021863a3a0c80f8ed71f920f5c756501f8ce22f5280cc39b0db60c742148a3913f21eb476e8cc3203e2bac8118ae9019a0d040ee90191f0e3cc481050198dc64062811c6710d8e35d43268af31e9a13bc4f98af0a03f10a436f901991222bb2632c31d143a297457b839d08520f5c632833f078a0f0c60988bb08c6055c0c482cb1f5531961ce8af707ae3bac5a2831d067e3f2405f8b190ce631927edc8c716a63e467ed8c131176207c4108829169a40645404f2996ca24d44898edd073a0c742fd8f030cb630444468b811e520c7419d80c704a604cc0e58f90a0330e7436d831d20322ca46ba8c2716362d1c0668d64a0330e7466187ad14c2288418e86e90cc61b7c4708b6513123d1c8078b47203e16345fe86b0a02f033430d4fdb9fb62a02734c6df0dce0c74781865b1e622e247344fdb916e3b743d6839d14c6276c5308a21063a330c0219017169a3fd480c8f871e623a042bf900f168e407c594867116a23f6c58d90219e4a32ba7edc4e11fb638b4033501f8cc61b7c59a8cb51636406e339901ca0331b8c60f86e70b6e2cd442c8b2913e61dd43388b47048e40741a080cd1635405e1ce8cc3116e3b743d68a6114421b6c18e90191f0e3cc4740900f168e1ed480b86630dbe2cd480d8673196a2c6a80dd01b10a6163c6788b1b203b1adc7a6501b8ba6161c2ab84e119e22c6a80cc6db0dce405e5948b6b8ce22daa809c8bd0852404c80acead15f1404e45c881f118e28845308b531042209c5a68f8720232a043d6839d14c2288418e8f47201e2d1c3da87810efe083c2779011184e2ca2808c39d063a198c31e8643110e3e940ee81d107760cf2807c1e70fbe0d043a580c11e5540363b788870c79402e1f388a4a0130f94803c7e5114540167ba8aaca007248c3d8803b1ca603a429881ef09722352800c2c7059e09527ffc2a711453dee7bd8aaa9ffb0e9c5334ffb84aa094c14f82fc9ff310dc21c89aa9fef26b44174ff58e6e08543b84ff38c4e3fc6257859709cd3fbe4ae8b8103ca36ea7f6c4f90a553fae47388ec9fd30d0430f8f0b83b63c2a7f3c5fd0c2d3f962788fd09fc713847ef4fe1817e18ba7efc66f0c4d3f767a38b649fb713843378ef30c5a076c5c94fd9858a09527ebc6c10c553eae7d581ae839f073c13b4f6991e224e41f1831d1ed13f5639a8eb29fa70be442d4fc9873632aa7b4cbaf1ed23f227e8c6050c793f3e622862c9f9b0bcc3f288549f9720a413b893911e2225452c4fc98792077413b4fc78fd22e027e2c5fb0c793f0e792888c9f83129c2804f478736330c7a34fbf814a0f2a7dec5c50aed3eee27087bf1f731fcc3ad4f759d5e2a4c1ce8f451ee93ede1ce8f589f6b24cc13b4bd78f662f5a7d9c03b1916048c06080fa9f631a242c1868e9f5f14043224fad833e02f27d5c8ef12393ea63d8803b1f093e9e11c87889f4b03ac46a8605111a129c31e4fa384660dda7d0c167017203827cfceed16693afe2998ebf0a693e764488e7e9f37086c60a4df1863a37c27ccca7511222a02613c7b5184d3e5e39987310b222dea608c31d067e0f141e180c703123042798cf871f2e16245c04e69886e10d421c8f871cd23cc447c88ef1702001c4b589910dd617ec320888d0c2e1cdc26085009be30f846f84f97916e3e1c4298f958b222e027c9c4ef0a653e4613b83ca9f1f07741a04cc3863a0f846614f8d800a1ce27c5c39d1e053e261f288a3053a0f0a743c8291d0d3e1e21c843716c93e1660f85b90a653e0e3f489fe9d330c8c74c4f8187860f1c19581329eff039c3274f7d945e004400a8013135d3dee44a8ab29eeb3dd45958f7987c60c7465c8f77878a1a0445e4f7587c63a847758b2b086e10e45268a0d0772342c65c85910d522e044788b65134a1b8c60587ec9ee71a8c65c4f71962a208458c4185830a02ac0994f6f8076048a7b6c18b0302048a7b5c72f0f261d327b4c1871e913d9e16482769ecb244c0994f63863a0f8c65c88a30b223a847b0cdf71ebf1abc46f89849ebb164435789891d42014a7adc013133539ce73980d29eb30e7c53240f78c8618f405780f69eaf028c303863e9eab0c3c4424f5389c21d7a7a8c091012e0cfc05f862f096a138451e87b10a693d3e49c82769e9b13843134f4b9afe3a840ee8b7a9e930c74750833f11be029448a81329e8f3a845c04de59bca18aa7a2c89516752f0e3738bc29e8716e431e4f418dce310279fc39d063a0f8c65c88a31dba35fc781833f0b22077406388e9122224cc0998f3d84ee0f22798c8f51e622d9279dc4c717053ce655a882115613cde26285309e6b1ee46134f338196030c798c8e909762352797c94f16c93cb6287878891af3cac446874d0652235a795c7330e622352794cced1e4f) (ReplayFast.packedGroup 6 0x33408f506793d228a41f18cb9114640243f18df11f9541960e281eca0af2a6c65c9009153222e44f48a29104e417444a8a909ed30f8c18e8cb9114640247b483c50fc605547af5055819a04827e5cf5f0dc63a0279ec7dd10b53bde2538ef71e7a41927b4c3e3063a32e434083c49e931f744294f3d87c60c741ce87ad1972228c804833d207237c43f181dd1e7a0f0c1e288bb1eee06247a48fcb14913cf66f8831d07c622dc82288e91ed224cc3408f3c9ee732e41f188a30b220e746f88439086e3a043718f3f1eb93bde253905520ca195c1f1831d073a3bac65c88bd1a8622e481c869f0872208482b8a511dee3d447b9506587c629741ce8eeb1dba32e44518df10b22418e47889a50fd941562539055117a0e7418e83e3067e02fc21b8435087222e441090571dee41447b95057904e20847508437086a0f8c3d68cb9114637c43f1884d11da3a044969056a0c332e4804905e8e73128c39c505f8d5a1aac740505d8d4e1aa47404f739ee629027e2c65b1f893bde5d781dd1d424174113892b063a0f8c19f8cb91be23bda82ec091012a416e3d68254a0b31a7c315505780523a7282ad05316320f8c18e8fc914fd414e1ce83e3063a0cfc05f90518c56413e34f8cb89ff3180c32f863d117213e427a8ff8a0970e5c65550498bf62a32823c5bd0be9410e29d84ad09cd404e7418b649e9f1adc3154f2982b606c247fc8ff0dd53c5e393872d0b8217d2747c9190361319645c88211691129e2538e7c92c31bd43798efc894f40142538961073a3d3c6324961894e3ca480284592042404c8028e8f1e2e0e743d69047209a409c81c904912c2410c45d843920963b741ce86651e0640d460f85b7205214ac01d84c514f1412e8248ed6a0870e7482487ad209a409c81c8edd0b763e74372904320954136014802d1422079c129504b873a1eb48138edd162628047758b6507c22e043ef84c31dd1258618e89fd16062bec0f389310682184c4b0888ca0930e7418e86c71d0a079c1a080bf111e18ac3368b24a08f0e7481c8edd1d45411604b809510b13a8e36d8ea3111e3e745838a1914b22c5c37186e52087199478190349d471b1c751809b013e1ca2751c88f164a275c7515039886e40ce41488ba9d4719b47518c9b17ef203c5fb50279e26079c5284f1791220e7436f8f170f5a116457f8a090cbe409c53a503182fe06c27edc16d0e593a8e3638ea29d1f223c7474fd5898214aa7c8c7fb004600943b14e8f9172209c45e84370872350c22c8b07143229645b288f511f229f448b890d1fb53a0e795888c97632ec48214bb5804200944e586c70c612ec604d809f17621cb24b0c7310e662ed2253d005094e0e744b08c6596a640cc57c4961873a319481844a7894e40848028f91073a3b7418e87ad0a3e40144b090391e063a0c74281e712623c4c1a08b81019a184c472888d007e1cc43998253005a2ed2741d0050db60c743d690391f3a17f47418671111a1b94371888f0c9e193407384ef0a1e142c41f90451d1e286452c88211faa1dd2822c5fd063a031c09780b4a087026c04f872aa0730e7418e903903ce0d0405f8ed7208319cc81fc6c70c5540e67428bd51dad25861ce831d0f5a147c36f90390bf6196c446896103ce24c439887331e262ed4734c02f005619024b0c39d063a17ec4468f030cb61b7c4b08f171cd222445044f1791222922734c6df0dce1ba41ce8edd0f5a39a445d88291e2d40ee471803e92c317ec0668cb50c36128c2c684cb0d6625844c25039873a0c7481c903b202140f62c38e80a07719cc3638891205e2cb281ccbd5202322445874bd58ce62f524a1c25704a60b0c17e44a7a042129c5108a61117a22e421c8437103e20844138b6520222d32253d0051286129a807c5d91f1b014c4be4f158ba61cb25dac31d1d423c0c1a08b7d96fa23a2498c4c70fbe3ba2253c51f063a0e743d688bd1172207c4108827206e3b5c2538e8f14f2079c78983410c26031c78a88d71f0d129e45e84370872350c2fd865b111a18f42538501176a25b4048809512623a724a1d0050736116418e87ad198622f46a188b9087210dc40f8821104e40dc80789431d1e28445898a511f0e23e447a80cd0cd2243448b83410362077408f8f2501f63e344464e8f9d06309c74749438736330c18e8ea10cc6250c81c500f8736330c18e8ea103ce3c4c1a080cd14023e1c8078e80a07328445898a51019a32d42fd8f271d01250e1cd873b1dae03342fd8cff0682186c446802b01d607742518009128540de18e86730d8e3d34742902f83ce40961a080bf0c5540867488b529fbb06dc24a4f29a00a3ca481788cd1e9f0e748188f4f1fba40848128eaca06b23bc5b289910dd617f45c0902d8982406635086169fbb3d3c1ce87ad1d42330c80c8c13117640944148a3913f22b9c335902715d63f748168ae8a0331eb42148a3913f22b9c01d866b205240627a7c39d063a287452e8af708520f5c7508cc1078a0f0c60988bb03ba062416580791e9d40c61ce903120663ab207bc65f01ed40ce2149024a063315457b502f88b2231c5a990139616404c540839d1d421eb45308a21007619ac6619027165240a480c88bb10523f7458d902d819a322c0c188ef205724740d84fdd80761b6c336864d0c9e13bc07385330246175c0c18fdca053)) (q (ReplayFast.packedGroup 6 0x74436387190d7601544e584951ceb0c3c6ce41d183a2230c45a8891111e1f6c73a83bb873a0c741dd8eeb067a2c4c5088a51165a13340ee866d11721ce459043bb873a0c741de83bb099a079c3d387511dae0d0425a8fe0899b2c4c596866d0dbe2c821ddc39d19860c7476e88b90776079c3d38751068212d405f862f162d0eee5898a1114a22cb433684cd164107464618805116a1b1c76b40af9e624014057831d073a07441ea8cab15020c741ce83d519563bac1dd8a7893b717bc39643bb91660c741ce8429111e2bd4461880517620f5419e81db0ec600945ee85ef0e461cb436d84811d2507461ce831d03a23bac6558a8114f2230c18e839d195610a42118805111e22d47c285fd15ea230c40288b50d3e2ec43068f990f7e0cf40ed8763096a009464a86171ed212b4332865b0db6193457e41d1873a10a421b84350872212418e83e107be184c1dd8a21168e2a0433480cd06820774485869f03a1243e7408f870b1a3c9430d490b819a19a45c48cb50c323c9448541d1884610a454080cd063a0d040ee81db15f2232453189db03a23bbc5a6890f11721b6c39187270be206a46458b0a921f2984510831d10563a047c38f251e4e3fa246bc78b0eb9074646481d110290eee4248435086e10a41ef8613077507460dc81d08c270e7418e873b03ce1e9c1a0904d018e184c46b888d125624f4399872f11f50eee4618bb107763a141ce88c3100a22d434f888f08520c744878f8515ea1b7c46183df086e108c7cc87bf1d453e664618805116a364c6ce830f092a1c744424f858d7629d261dc30f0929243e33480cd1fd10eee46183bd0852108c1dd869f0d762efc5968805121d2efe2fe8688921f2bb44e78f688bbb02dc07040af9e6240140578ed9073a0c742ee8eeb177e2d1c21a8a6114420e74214843708720c7419f80bf1e9e2cd437186df11de243c48e862d150213846618b0b036219ac7d94bbf873a261a2eec39d085210dc21c8423063a0f541f083df0bba2efc0f387a706823c4c05f903f1502030461d4ec38cd63bc261dc31d068202fc7a78b350dc63e1c7958d26977f0f542ee86db073a21245df8a6114c62d1c54080430fd62c2c3d8803b0cd640a44778079123a25040d882fd024a0cec7294bbf91861b1c5da903f17621c9c61d88b4815f0e74798831d200a02bc5308a4111861b1c4488a49130e0e7418e83d5077a22d44028a5103ce1e9c76140af873a10a421a84231e6240140578eeb177e2c6c52189cb157e2ba458988c3100a223c7b4840f17ba36742f7872d0e4611f42408377186e22043bc82e30b9e211a7b4c8c3116a367418784950e3a3a4e6388880977f0e74798831d200a261c540839d1dd62d1c5318a21085210dc21a8439063a010c3f58b0b0f6200ec3358cc3067e0cf445c8f85017e07744778f4f121e247459a81b10e723eca4c3c6c71bc9242618788808fd717c45df47398cc6180c31f863d1f4a16e47c340af8852108c1ea80af0bbb26d44ef8a21140227e446186c7116a306c315816d03a31254439872c815f0f540578a7111720ef41ef83e1073a0c740e885dd1f0e3a044818fb10c1618240698f8f11a917761ce85b50d161a7c8178a810b07230c1ddc8b5100a3a120e8cf99015f22e41dd83bd07be0f8421b843910920c7405784cd0b063e1c74088e1135a3ec4443860b0c1223540ee81d11d6620ba2c1c8b9077a10a421a84390b6a1a3c345860b0c121a7c2c180bf0c563b622c1c3e1073a0c741a081dd03ce2354485866b1db21ce41ce90371d25133633186030c7a1a3c34485b90b063a02057c8b907be0f84214843708723da480880af1f0e3a0447088ef12ba253c4b8898112fa243c48e86b1036241ac808906107be0f541ce84350872212418e834103ce133433585dd118622d444888051659177659a8b47203a2c2a266c34103ce322c08f85dd01f6001426687eb0ac6164a057d01120d602ba47dc22705fa0942057c39d10920c741a081e720224184057866b1f3a1ce65a38f4d161502be2da85b110560e74214843508720c747d480af0e722232057d061015d1ce618e834103ce07741ef83e10e72001447d88fd12c6261c47889a3099a409239cc31d0682079c0ee83e112161ce448440af863a0d040f383df07c2189c25a8909015e047c0d8891912e226047a390258d624092484c31d0682079c1ef83e112121ac448589811e8e40963f585929217242c48c9024921325fc4c48909123e409607d81b1023d3da61ef83e1073a10a421b8439063a198c7b48f8711de24740d89025017e41a480850258682047c0ee8fa49ed3198c45c88490b6216d42dc8fa90c8618f407586051ed240468088b1a9ed30e747b49025068241ae05f90698c56418636386b7166940960ee81e711b223444d188ed12b61fac26685929ed31a7c358897f11a207748124f31a00a129c77b8a9b1e623da282bc29907853da67b488bd13d228a41f1831d1972402435586ad17020f1481c8c1303122d9214cc1c1053209da7b4ca291ed222f2798ca9b20ae41847ac8f31151a0f8c18e8ecd067d3cc64f48a29063a19cc3368a8b151e29943d586e7073e32e48048df71e61418654d8f5920c1419e3cf8a94a0c3419c36d8429087227a45148cb92012418435586ad0dce2e0454789190c9e06c453280e70cd2) (ReplayFast.packedGroup 6 0x26d41a08d431176304c1b38365037e06346fc80e916ca3cac7e150a1938a270c85989c1214210d419189b9136a22ec6a18c1306ce0d946fc818d00f224e485a50b78d56228285ac323086a3e24010800f001a002c011835506ae0ebc1ea899b0786084c13b50a5a14a272a859c38707c610d419189b9136a228c65c8f891176350c6098f771be21644858cc111ebd11a61aa846906ad42be3018e2aa15b19b45c789cca15727ac854c69f1b05429e46f894b07ed32363c5802500461e7c64650a58cd226a2851c021004610341ab50a187020e1c84fc6fd13814276007800d00161a7c35d8ce3132d426e41386e7117d4266232815908c1425e2c3858919e14256849846302b6055c676509382c205746765091819e1862847c5fd195d42361778df910a9422e3738c0aa11304848188124a10f0f8c4515085845a111c1be4fef804a008c7f7508383d20fa419e5081887637e445d507f9b0627aa83ec6c10c5d41ee21783648e7b1cf445050799dd2079c83bc61506811cf6446873d0c2d41d645089e0a0e7007c011906ca0e3143c4ea506f8f4e079c3a5506d862209d2835c7f30ec541a6768892103d541863c288390475414e398873311a1414602e801f004609c413a82d5062d40f64108854a06f007475189a0a05f086c4cd502585a22e0a808c77301de3aca807c7dd00393fe626384bf16f53fbe3ed87dd0ec6274a7f4c2bb06a13f86336862a9f971ffc3fe80669f93086c39a836901e623627d9c06300c2206a7d8c3d506ad3e963ce87728cc313e43304f9989f613f45b34f8b882610540334f858bf6197480b4f738be2155228ec4ad0a393da6100875c9ec70bdc3d688589ebb17647f789769ea30fc40d684669e97228c45083f107de16248074f3f8e963c9e444833c833306640dd4ef984021ffc3fe835106aa05cc03349b7949e004c00889b696f307845bc4ed787e63b4e3f488a29d8b1ccc18f888c9d471cbc3c688211d461dba756c02f1d893a8e41088b90b6e3ab401788bb1d46063c3c6872f0fba411442988f512ea1d242db85870bb13b165c08de49d5b20843c6872f0fba214c29087489d470b346dc4e8581da2da273ac19b020937962db8c81831e2d9261ac367059a0da25ffc60509e219025d2c0c106420cfa4e7c62b0c5a05dc5ff47eb9cae2e9239cc7550eae16a21ddc39b063a17c439c83bb019a35944648bb1168e274c45e88bb0db6207c3918c9b1b3a306c48443bb8be223245d887eb1636272c1dd88bd11761b6c40f87231cea22024c3c4dd1fbd1fae2f888c907360c747508cc3130e273c0f387eb0682288405f9040939f23245d88b4713a61b1c45a8c350e59261e18e83d51afe079c4c38b468fd7079c2f88341017e40fc53087a7117a22ec60986db0e46418436f86e516523b1477c47398be223245d887bf0fd6155c25a802509be1ce458d80cd0cd2187c45e89638d3e1b6c3914739919220145ee88b51cea2212266c013002a00ca0eec6e31881074605783e3063a07447e48437087232e43518a251e7d074605783e31e62212480281d103ba37941f1839b190219cc3368a171d4228445288b0316423dcc7fc8f6283bb0f8c42481dd14e20e74339866d1dba27945128a6f14e63dcc65c88a31be23fe47ae41dd87c60c741cd89631482280476e8f73099a19c465c88a319862ebc45c8b0d1eba077439c49638cae19cc4b1497b90621e024b1c39b0e760f8c4248edd1972228c6618baf0fb616440ed8eef139e00ec3d88963117240a43d8831d07c60cfc05f8cb91146164434f8edd0c5e3d4425a8e81005e14c24b1c7b100763ea43f689a512c625ec2ed8dfc939f28f44fe8b051d023f2c62041d1815e0f8c0e889cf1bcb29e46a2c39d1dd5273e057904f07c60e6c4e78c819dd62c4a4e7c31d1bc9074605781d120a629c2487c021004a18c2309c5e919010746798839b015e0f8c18e8baf1d420cfc0ed80bf03a24144266c39b1482280457d866b1ee622e465c8f631f5241720e8c7bf187e1d72057cf3110920c7480280af03a20f54266839d0c262c6c6558a808c273b741ce8a811986273a2c1c4e31a9913361ea831d073a3bac19f84cd019a29e41ce831d07aa195c19f84cd019a10a4536839d063a0f547c5833d1186076c4028eef07aa223c3ae87630c261e2c3df84b5004a2f742bf890b0b0600bc014853113f9242e04b80910a6a28f22c1c31d067e031c7698f4b111a1cd45a444cd87aa0e7418e833d03ba3bac2c18b13142229443368891164229e459684cd0e7222e22c1c42907aa0e7418e833d03b6230c2c148d78dc622e22c1c8051dde223c30985831d59184e03f807d108e35122c1c411081e20143b18025111e393c58b41d18cae10a421b84350872212418e81d114422984540839d1dba330c4e78b1b019a184c1a08b4703ba242c4878e8503b6298451086571dde235c5a68c4110561b9c2db8b290eea19c4124858316153a163f98b50939f29845108657085210dc21a84390ce619b45858b290f6200ec2c184f909ea23e403c892d12820bf474e45838a6614c460f903c83a3074421484230b061c6475686bb00aa1a7c4618495061e36744e785fd195e26f22c1c849086a10dc2148edd0c26160a1ddc7f5162d0746461842903a22ba4363889114da223c45a87db100a0eea0e8c8c30846)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc44298775110e148430d50b985d240f2852c00f001a002c32b8d8d214941fe3b4802100463c961d58354976b003c005800d0042008c5da89bb87aa0d5c4d783ed13752ed601280231bda2ed2628c2cd18a1354e0e481bf067931461618460976b003c005800d1387228c4ddc9e11f22275a428c0250046354a3b4c9bb0042003c006800b004641fc4e0885113b21da44e9835707aa270c4df90b90fb6314445189e09387003c005800d2202268483f89c10042008c3b489d306ae0f5487f89c31e4a2ed44e389b9136a435c230846305e20bac10d836511120dac3b9877102fe445488985b902b616445c151018ed2274c42889d9004a008c49fc7b30ec11da6007800d001621444ec90ff13863c945da89c7221e1184174893f13621da44e691172222083c88047698ed219c44e8511b864e18044465117a0fe27045da80210046348a888c01f00461f14137493f9e4a2ed44e390ff221e118442887a5222e444c161911b2222130c3a88749037e091c397822505f624b449f511ba21e445c889820f0f4a3c945da89c721fe1184174885113b2007c011829f05e22eac4df89d50f7609ba888cf25176a271c87f910f08c2445c88891139386003c006800b1e4a43fc83f89c1182a26644519112a22f1e945da89c71e4a43fc4e187690cae443c231846120fe26e44da82a3222e056c2c888ed11d2249488d836b06ca05fc4448327064a236425c874d03d6093417585350a6216b447a511ba22e16447928bb5138e43fc8878461054644468888462a23316b42ed51179e4a2ed44e390ff1386003c006800b0ed2195c887846105461e94231907f1382445c261858b0fce14d44f09105138a0c8c4d4811306cd445e8879115176a271c79290ff08c6444423051159386003c006800b1e4a43fc83f89c1182a26644529113a20a2782888c9b922222e0449e8021004641fc4e0835510a22ed416182fb048a0ed2888cbb5138e06b44de510fa0fe3fbe4e0802100463ec2428c00f001a002c42889e120fe2704010802306ae3fbc6e6485193a2003c006800b176a271c87f89c30ed2195c792907f138200940108023220a32341ab89c507aa0c8c1b3846108c60bdc4df89a901e2043408989ef0cda19c44e589c9221e27546aa89d3098a442c4288534a21f1da4792800f001a002c5da89c713a2270c83f89c1220a271419190ff06ce0084011835707aa11844d480f113de19b44e58463021a19c44e480e9035a0bd460a821f221e17f4738510f8ed2195c4dc89b50c32186c2c6910d896e2dea885c4c511a6221c30d510981ce083c1b5506b804a008c83551078c3a19a40684769a0fe2704010802306ae0f544e1800b001a003c3b48323133244144f088a520fe2704010802306ae0f54005800d001e41fc4e089c30ed20c8c4cc910513c21a7c48789cb0d561ab45da89c7085e3c944dc89b5114622ec60988bd08c61184163818305462e0a882c0210046440e2038356a20326a4078836a8ed31da487fc9c3176a10bc4e347698ed23c965da89c7071a270a08cc9b9136a1dcc3b885b916ca2e042638f6b0e92077c2c88f250c2e046430e4de78d4622923b4c9c306ce039c83f89c1176a271c010800f001a002c011835506ae0f542308de713520ed4078824513de27446c689cb001e00340058c1d132e17f43b450fd8bfa1a8c30c4e9f87d23a7a87dc3e9067a43e614f8460a1ef24940f650f58b6e1dba83fd07f13791da64dc89b5111a22ec609836521a21da447c81cb21e724b411250f18d46358a877c3ed08c13c061f58f00a1db1b9c27a863c9f2f26e44da8cf10ea23e5c3a650e58db6174c39150ab8d3e358a83fc9c321ca002c007800d176a271c1c1831b20fe278486f90aaa1c30094010866d0c5141fe5da89c713860e0c007800d0016439434f907f07ae4382875c9b9136a43a645e8c1311fd41fe18d800f001a002c655907ea1cb003c006800b21ca272c874908f132d43a6005800d001e2ed44e389c307060c6c87289cb21be22444f050e593a2003c006800b004a0084872899721cf1adc31750e5a1ca270c5da8c5b138d43964e8800f001a002c5da89c700421b7c4f7866d207e438e6b189e0a1c3224c4cc50df87da32aa86ec11f03521c9a782c6671e092ed68638bb4a1b71a7c45250d9983e176286bc02500461e2c3b050d592b6238c01f80cd0991434e45c85b50d1d434621e8367219f063445e50cd8fce3ba4865c58d114143260528130a18f003c006800b218b225c4d950c39132265a860c3f3200d42fe21e80ed06cd42f6012801f0be219c42ab50bb9bda228285cc02500461f043af50b5801e0034005889313c142ce4e580cd0cd2016c02f909d0da542b6012802120f9252e1fc88df129542863a0888ca05f231463e4bb5938627148508bb4894f003c006800b094e26ba5dacbb513793f0e36f8e719122265a5dac00f001a002c4f0843506460e4c73889eb13a242b45da4e718016003400789e10726428c4d78435064600940118669019a0d947e18e7113a62014777875f13421f048174fc3801e003400589af086a0094011801d179e3f0c25389d51aa6274a738c341041e26e44da801f001e00340058023037e07a40f389bf062209bc3c587c50f7627244d084c50e5e186c30f87491e063b447384fc3819a0e4c21a83231372) (ReplayFast.packedGroup 6 0xb8c16a89d1119217c444040afa1860c5c835805f13a61da4007800d001602bc4cc844118560ddc10787a7077626bc0f3825113a20ba485e88c9020e06dc24b43bb8042008c1fd834e815f023402f89d320d6285c84f408da1860c5c835805f13a6007c007800d0016278485189af011a26a444989c5063a41c44cd8ef7200a079c05783bb068219cc06689caa0e3017c4e98769003e003c006800b004641c2046c08d13a136363378d8c811b0c5c463906b00be274c006800b001e428c4d78769011a11240db83770926125c1ea840104c22714775899a811b003c005800d1352017c4e98317214626bc861906b0ed2023433986711396273408385fb019a30ac30d89c5063a42841a0408d862e231c007800b001a26a485189af218641ac3b48021221e02341bc80e7207e272c066909d21b90236463800d0016003c85189af0ed2111c04685e50e461b1c35d90b2a21f1b6c6068769004a007c005837906ee041c32586f30a9e023438882d5092d430e861805f13a627244e584c5001e003400583172222278485189af1ce217f4887861aa223003c006800b13ae22544cb91018bfa435e3518616a187430c6c6866d13a1430e007800d001627344d490d701ce440486a90c2a2030034005800f0dfa26bc4e2800f001a002c86a8997215a360c82789e0a1ab180c86a50d7801e003400586fd135e1834835805f13a60c5c3b489b918560de44e28423198630244cb90ad13c23b5c1f188a521ae421a83fc1e71aca22245d65073832a125a838c271046241cc10789a11b720072291c7a51b32148c12950518ba63c86174887e96fb12e4398874c937f002c007800d137d270e4da8321063e234218bc02100460c5c4e48b7d138526fe4d98421911e278218bc9c7001e0034005831708420074828899b00be274c79084ef137e27cc83889ee9e43009400f85510ba63d8c40f88210efe27524dfd07f139617ec007800d0016108400e805f13a61da427789f30c822754073850d06f23c844df4421884227144e3800d0016003c37e89af07ae0c7483f89cb20d6443c19f49bf938a271c006800b001e1bf44d783d7062e017c4e9906b003e008c2118d45137e09d4174846088430c5c010800f001a002c0118421069e26bc88089ef16fa26c485e89d09e431da4226844b01192df618b800f001a002c83f89cb138e41ac02f89d30ed2007c01187a5098a2df44df82710462268439788d3175a07840f48f21221f03344de510188420034005800f004600841a789af062e017c4e9907f1396271c8358769003e17ec88789c90f4a2df44df82710462268427c9100a21f41fc4e585fb062e1da488784ef0c82440407389d506f20dec11c850d089a0232887c633004a007c2a885530be219d2880c05f13a61da43208d9918bb039c62e4fed80be274c2e985f1139213147f644219126108286ac6df0c7d364e2f4887a88430084011805d00b60d5421044bb983e176a18bc0210046270c835800f001a002c3c5805f13a641fc4e589c7136a0c5c4ec8d93137e1f143dd89c9134213143978749175a0a9c0f08f21018e033406790d50b16164425d853511a2438e471803ca1ab26e44da8b8111d22394468803d1f2313cc2984f21937226d430d861f11163b442c88f0111d1364e3c5805f13a626e44da800f001a002c0f38b7d13621ee44d08d1b1ed6131c25f8d9306420c7c46888d91e420d141f483eb11d93c8602f89d3097e131c0f389b9136a033486a8f210546095a6c9c05f13a6079c4dc89b506823a7c0668f2096fb017c4e981e7137226d42628bad1e223ba444388890e661cc42c8861b1e023a7c5be4317a0d6003c006800b0f16017c4e9907f1396271c3b48849062e266c3e481e705ee282c12889b31332083c1bb844d0896023441d8f90862f2124007800d00161da46c989a1062e0ddc02f90e313a50c5e007800b001a21246c989a100be274c02e801f00460c5c13590e3841e36e26c9c76900ba007c0118d92a0eb039c83a50a98d3e1b1c871507f801e002c00689c720fe42a44f050d78fce3d7a854c00d0016003c37e89af2152358a85cc433170541fe4e8802500421b1c317507588460de2835c3810042003c006800b004626a41cf89c29f231da41bd878901ce13bc28b89cd1bdb17ec3204d93846236dc18b826a93870d544e048518302060c45e431785ae0c5a290c2e10479129e171823c80bf0094011885113aa1d8c3b087b30a42008402f89c5138622744588357094d270e007800d001627844e180250046323661f876280bf017402f8897112620624e1c023001e0034005802107aa0d5c4d789b31f2227841f189bb912e2662428c025004637b4007800d0016270c42889c7001e00340058021004626ea428c85113b241ac4eb4851801e00340058521133632344d7884908b2435c012802310423bdc6c988511bda214a6c9c00f001a002c290899b21ae009401182ed1bda2152646c7690042008c1d4835490a31da41ad89b9136a22ec60f88b9031e2552290c8510a412ed634f88a090a3003c005800d004a008c6c1869f0ec61f6c45790748a43003c005800d10a226845da89e7214a41fc4d790b9003a32346c987c31396272401280231352033429050ff836e1c9285cc769075a1f048394521904237b43b483ad003e008c85c826b041e)) (q (ReplayFast.packedGroup 6 0x26fe2d78c80937b207c4108a1f134126e63748433117d229e1f688a6936b131c25f8b78935f002c01a80370f161e3c4d0899b90621e0a487cbbb09f61ea62b084aa8ed317c43dc85508dfb19042db863e884325a45b2850101de19020b1c0ef0dd218fa046c82d0ee1017e0c1811e80bb07940ef8b7a80b70eb42208db68043078418f8340803f0eb41be400f81e2047a006c0cd0049002e85289bd011a1da402f89c10752271c02d81ab004244144e2816320d6003c006800b0756266c00f89b9136a10a460988bb08c20b1c47082f71fed016e046876900be27041d489c7004244144e2816320d63372011c03b1de244642984021801e0034005808d0ed2017c4e083a91366017402d802100460d5c44b841c848f1fa41f788a280bf091c4eb800b001e003402f84208abb066c08343bb90be1ca202fc459065e007c4ea808d16da017c4e98769001e003400587dd13b226cc41883b7062f1eec6144247801e003400589e7137e41ac007800d001602343b483ad0776266a012c7a920fd007e005800f001a1da4046801f075626bc37e89c7135200944e5805f13a641ac12280cd0232091c65583d71332437c85a4247819a017c4e989b91116186c26384c5097e270c47188e9008206b4092411987d207a41a2402593a2017c4e9800f001a002c3b4808d003e1e3c1d589af1352091437e89c70e5e41ac1ad89b9136a0094870890f139a19cc4e484f91b321dbc1678e21132e42b44f083ed174a354c111892b125e23543028bff177632c40c68078804b003c006800b2151007e4e886fd011a003c006800b0232265c00f89eb076e003c006800b004a008401183570c5e0f5434f86c7114a278200fc05f13a6007c4e68603001e0034005899b0f261bf44e3872f20d626e44da89a9062e079c0f281df13822eec123855d1b321dc427d8cff19da43f435286a113c22e04474910516ca23444e282d10596058c19583c299ff017c4e98793137226d40618f9905d60b4412a811708c9157602f89d303be07944dc89b5043209245b288f50aba032c79986a117010c5e02f89d3001e0034005899b1ed612fc26387930e5e26a400f89cd0c061bf44e3906b137226d45dd824719fe1dc47cb83171e1e33b45b286a5170133fe00f89cd00be274c1238603001e0034005899b0f261cbc5dd89b9136a3acc07590d4848f03bc12343178186032c1298251021e3cec123c6e119fd046612389cb003e27342fd805f13a619f4007800d0016266c3c986fd138e1cbc83589a91776360c7758771103e046407780eb105a0c5c0ef8bab04a609443ed810f05d20bdc79d8ced13b21ab47f688811186278208cc05f13a641ac37e89c7001e0034005899b0f2619f44d48eeb1f2e007c4e6872f0ee2360c2fd8bbb19fe1ba47c881ad105a04627cbc2f103ca09427c8c01f139a017c4e9800f001a002c4cd87930dfa271c83589b9136a047c09180cb01863cec232825105a2077c7cc4f3b80be274c4dc89b505e20bac1268f3b1f2d3bae6c1801f139a17ec02f89d3001e0034005899b0f261cbc5dd86fd138e41ac10c8215062e33fc77581ab031e048c12584649dd7086410a83170bf6017c4e98793137226d45b28f9912e2030c676861b0aba047c2638249035a1acc7e38baa862f26e44da83169b07007c4e685fb00be274c007800d0016266c3c9872f177626e44da86411b3203bc07582191d662d9425f84ab129e27fe3a485850ac1157602f89d30bf6186c25f87930e5e26e44da8121024a03bc07581ad1d66094c12a81e505d60462291c4c51ae5091e35b8d82803f007c44c801f0cfa18cc007800d00161bf44e3906b138a26a40b184291a9e118c41681ab21d5007e37e89c7218e271400f816387ae3fba00fc00f001a002c4cd8997218e27144ff86fd138e41ac77589c1003e0a8c2148460803f003c006800b1336265c8638163138a27fc02f89d30f261bf44e3876520d626e44da8025003e26a47b581df0a46272c2fe861b0c2e032c0618591170223a44e888d11b1a26c4338824709de153c2a985f10f91091e02f89d30e5e26e44da8d9909560864123855d16ca109c2304d8d80763e42291c05d00b6009401080232139058e4e289ff00be274c397906b001e003400587471dd627040b18329042a22342fe852313d636344d84eeb80be3bac4e94163938a1bf44e3805f13a61cbc02e805b004a0084007800d0016008c4d4816313d642763178357116610720b1c05f13a626e44da85fd098e12fc446832b11b223b4352812b035a032c0b149ff801e003400586fd138e26e44da8c550dc61b946a7882d13662d944ff8420a0f30fc4838c6a9114927fe02f89d30f261bf44e3872f1372228c4ff874911420fc42c68b808dfb0234835876907520eb437e50378dca22f237ec00f001a002c4d7899b0776278444789d68777017c4e9800f001a002c50b90c513310c5e07780eb1f3102be1fa80c90689023602f89d3011a430c18b800f001a002c05790710f8a1ef481b434f9d460072057c00f001a002c4cd805f13a602bc00e87a3011a1f74861851f20d626e401080231a62228c1ea8161069e26bc76b90cd20de3ba402988890e62259483c84c8815f003c006800b13360234861831720d6017c4e98769015e1ee44d0872f0dfa26bc50b906f13321f6c2208377047a) (ReplayFast.packedGroup 6 0x290c45e842301ce0dfc1bc8bed041e08c41c08a3b1456289c6b8803b04aa02fc22e81248223039c2fd84c521da185c30d911302be28bc513811101e203bc0878a330a6a16244ef808f117a22e421182d106fe2fb45b2820f046228ec5c08f97145521165de8a3f0a3a295c6ae88450c6601fc4c98a531a6a1e9465b8bb9148622e440f877f18de14625dcc9df011e17ec262863d0c2e186c27784f102be3d5c51380f1021e28cc29a85890f0a083c1188a2b00ba094a4c9cbbd0a3a295c4c98cb71172207c5dc8bd90c6601fc28c877e9773290c2fd8bb89327264c5318d5d13be027c04e808f0d3e228445287db05522f1445e88b90316207c168887f14be209c6b787e316ca290c8498b80978b264c5318d5d0d3e22843ed80550c76293c35b8a43178a343e25a875a9327264c3fd8a5a93272ef428e8a57108a01f403d807f0eb61d7425a81db13263df48898a431fae02fc1a0831d1a1d444e2fd861b019a289a4c9c75d03b61d6c4228a3f00b23da40fd8a2b0f62264c27284ad144e00ec129820f0f09264e26d899301ba3f5e3158fd700a940761d3803b0241357603e807b00fe435469dc8eb149531ce1ce8d64977b147452b89df013e026428f8bbd14a634d465b8d3b0f161ef43dc8a2b14be31cc321863f117213bc44386070c0a209c2a78501096a25a43a681df11a931ce28e8bbd18e634ea6a5c3a7144d31ce51380e714ae34d465b8a53013e026407880ef01d628cc6398d4b0a9d31ce3bd8c729a971ee452f8a5b0f1612d445c89df011e20a44138b651e561d243ee888f14c534ee28e8bbd1a6a32dc5298a5713be027c04e8099011e15542ab84ef096a18f432188870c0e181407388b9117a207c21182d10316289c6d58a3306fe08c451587a70e921d343ed81df10fe235452f882716c932de04f809b0db61c945274bbd8a3a295c04f80990f6a2ef42aa8557148613bc25a8bc58bf6027c04d863d0db6293c392869f0c2d211665b8a268a3b18cc04f80990a3a2f1442291131a9628fc69d8a430bf618f427785550f7e345452f4d4b93be027c04e808f09f232c4321900d110e181c302881f104220ac45e877314be296c0c587f31d66352c43f4d3b8eca18cc6ae87bf09c2297c69d882120192116319809f013601ec03f865b0cbe290c5278a3f108a294c80e870300aa1c925e2c633178a14763b2809f013201fc3c587990a3a28fa5e2ca4f00f601f403f86df1496026c36d809f0e4a1adc52185fb0cb61aec531869f0dce1ba44ef808f0c2e12d469d8619114222940ae858f05522e045b2882d178a1dd2889ca53149e21164228bb09ae318ac6b7c0550d6e293a422d11514761e3c4228a631ade1a7c6b880549adf445451d8633013e026c03d807f0e4a1b6c38188bd085235ba28ec5550a3a155a422d11514761cbc04f809b01322114461872514be1b6c4108db913e622fc27784f91a7610bc51f84b50aaa1d340df9112a22b231c4648a631d46297a889c7650e76277c04f809b011e2114461872514be1f2436d88211b7227cc12288bf137213f4218911180f224bc1114bf588820ea4030910f02ce05b41e9848f112e0b4c5fa8350a21f0ea41a9510b87ba2ae2882c31110f943ae1bd852106f143860ba8c9521bf006407150b586aa0d440b990b4a1bb0d44863c403080a019a862c35506a21d743b081730b4a42d615e8066a0670b1481950b3914222943f183e711d14046806863d0c8620ac44386050c0e4042856c2e508ae022442150a98b4e05dc0334ec78c123b1a70ac69d1132064c0b281468f0f17c43dc8a330a1e19c470a90ad216642a485a84eb083616943c390c31fde1bd439281950ca5430e41b86f30ba11e1e41c8787217b0b5443f50b5978235d40d186f31fde20e479a50b3a15a28cc3dc850f0ce217c470a90a90b4632443648bc11aea019c0d187070de63fbc1818c8ea15b28cc3dc850f0ce217c48548555184e31d43c288391fde1bd432980ff008608ac01850a980361dfc326878510722582852c687177e22f42da8187014a054416888ef11f22d9448a88d91e5604c4851c3291119398e3478687030e055473150a1916a18bc3ac8356a13f17c43398722a13b19b4326507f8f7641ae117878099b71f9c66d4fef9466004c008801513c53fb60d181049fa3231418888849f971adc7f04fc79176304c42882c716c93e46332910a9f1717c4464872c9e7728944784f338f021dfc2848237006d3c760d0810498db10d45b88365103e31b24d4ca270026005400889a89e370c6c1c183649dfb2c8c7cd8ad69df3152464a4eeb85ea2e0a3f5c49d1fa1002e00587ea9c9f002c7c5496180162582266c00b09992fde0058bf69c8f002c7e54e0380163be24e7c00b139d367e0058f1a9b3b002c77e4d9780163c726c1c00b1c9d020e00580828103002c0404033801600ca042c00b010900d6005803499ff002c7234037801600da50fc00b143d33760058d9e902b002c40a4c9980163672640c00b1c05306e0058d9697bb002c64c4bbb8016306a5d0c00b17b92de60058ba080cf002c03348038016200a4ecc5a509cd275e2cb857493ab05a40a349d385260afa4e8c7dd1755273640f8b7093970ab414549bd801626f24e1c40d08e6270a4e4c16d0929271e1038356938b05c40de49c382da0d4a4e0c3871a51))) (q (q (ReplayFast.packedGroup 6 0x28ac1d3803b1ed9277e6a88a63176228ec4648a5f13be023c47a9025181523ae03d807d00fe23ac36f8d3a9817277c047895491d72ec451d8a271192297c6a88a6313be023c03e807b00fe22e445e8c0b105223ac525860302c633e447a807912ae10fc812d00920ba42ca803c017028d3e5e3ed8dcc976323ac04e8a43176219b404f809b00aa1ca403d807f0e05015604e8a430d6e01527a1c8bd1dd7062c31f4e11903e386269ac3f11a5b1ab44524ccd87de228c1518466996b1aac2608616945f0e341b542ef85de3baa088c75b0ec609a43e6409d82222ec466685fb144e19743198d5114c618344ef809f013a026c0478a2f14be34d439486db117a22e440f82d11102220c3ed878b0cee1ee469687c50f7e295c5158a53111a2f0c3a58f831a3622840b18cf90c7e077c82f807901d623ca517cccd02222ec42fd8a270cba18cc306809f013619dc5e18cb5145e384451d8f4302c6147c4ef808f117a22e467c863f0c7a10a4218881f104203ac27788f900f2295c3bf896b0f6a140452980070e6223cc4464cb5944e333432e85fb1aa2298c0b18bc30222277c04f809b011e32d4860869f0d5a1aac5c0872916ca1b6c41488b89c23289c666865d0bf6044404f809b1c223d0e36d8d350e51384604e809b117a33e42118a330752125a6a0c8291c2131661f7900682233544531807b00fa01fc08886a31a7522ae066834489471f9445182a110a910861d68db6832316ec7a1413783f60d5a088c421199a17ec513865d0c663544531860d011e128c52f88c91476044433b86190186032c30b88a511422fec2c782a911be2e0448a8137032222ac6a08a569157277c0478f4116ca1fae2188c24832303bc3748851086606423d7c7af00760e8462c44a3999a17ec513865d0c663544531860d011e186430b88a51142032c25a858f05521f6c3ee805314a625943ad84a30a3e19dc08844a38f16294c51f84cb0f6a128c24e88aa884319f402a8d5114c6333451386330c1a027c04d807b00fe1c0c3928f97119219dc52f851f0dbe17ec32e89df011e43f430b8de711421a1c45c80cb0fd616041548827105220845c084209f2f333436f85fb144e19747cb8a5313be023c8124f979aa2289c666865d013619f402a809f0c6601fc03d87030e4a17ec3068677119a1efc52d86170fe6343a666ca27199a294c3348a471aa2298c4ef808f00fa01ec03f8f970db61bb452586a30bfa409630c8617117212fc8524f978cd234d45238d5114c6027c04d807d00f601fc3928671147e131447591011495333651386691a6a291c6a88a6313be027c04d808f00fa01ec03f8ccd0ce21c9436d86ed14961a8c2fe86190196185c6f388a1177e1a1c45c88bd0b024092666cccd147d3a0e0298994999b289c88a8f9700f601f403f8e831a76354453185fd0d4619a430c80cd145e185c6f388a1096a130425b82a90eb61d8c666878b03b60804515803b04a6072c0e4888ca04b0aa40c385b5204944561ea8d5114c601f403d807f1bce34ea741c7db1a6a291c6a88a63013e026c03e807b00fe3a0c39486ed117e292a741c7db1aa2298c03e807b00fe3a0c52f88c91476228c1ee8a3711421a8c44c8a4a9d071f6c02b80591aa221247418818a2270f744514fd79a86225c51b4f97944e0e041cf83a7145e2f2c5154f8f87de1182741cd5114c601f403d807f11421a8c44a8a4a9c0316bc2dd88529bdb10bc5c74b638f6e2d8a6b8c2f708cd35be3c4877f04c61f3a6aec76f0eea1cdc1114d4b813e026c39286ed0222291a67ec355016e306a623c39f195603346234cb7854611825e2c37f04c60de25dec0bf21f92e2e1fa8e010689264e32f8cb0917f1a8c450484581ce3dba318c0bf024914763518cae85db196c6f641118222198c5134111977a28fc0888fe5196e33f44c94111908a1e2c6ae851d14ae04443db8a2b1a962e2c3d98a5f177a28fc4ef808f00fa01ec03f8bc5017e028c51380ef007633f460588bf125a0bb446c8f7d0422032406688f51d3a290c1798d6f0c6223a425a85d71de122fe5e288bf19fb289c422851d14ae04445c58a330f6601f403d807f0dbe32dc5258a4f0d3e35bc5d886bb1486298c4668cb5114a28bc1ea83a919f92f165e288450f16357428e8a5702221edc5158d4b17161ecc52f873b177a28fc4ef807d00f601fc45f82ed1efa31bc46c88fd0c0e02b444642ed925a28cc07389df144e03ac01d88d904223a7417b8a3b181a2fb2108c2ed04220952637c31f1f1d22fe28e8a57108a04443db8a2b1a962ef451f851d14ae211408887b314be302c3db8a2b0f1635744ef808f144e03bc01d88f910520bb445f82cd04a92e2e5c58d5c978b32dc4c9c69f1ade33b452141119aba2e2c6ae8bc50c721814303888b110e147452b88450f16294c69a8cb7177a28fc0888a43117a22e4168818b00fa01ec03f8a3313263df463785b1104e14ac52f84b50f7618a451580bf18e531be4ef808f16ca23e446a890d03c203dc3a6839f096a008405f8628978b147452b8a531a6a32dc5de8a3f1aba22f445c82d1103e062c4ef808f00fa01ec03f90ed0c7a2d9447c84ef09e22f1451989930f123df41188ec5145623641ce81e701460c841a04bc593be2ee6079835f1d05264e28e8a57108a1e2c5298d35196e2ef451f8d5d0222) (ReplayFast.packedGroup 6 0x7d43b051c18d9232028dfc1f306a13a5e3c08e970f0941761ee842917f6444c23184610d4e1aa465b8b811f8d28ae81c8a2b20ba235e41388d6a0bb10e4804905d11ea42ca515d039201222f460986e511ea2d9451590b2a37b1aa45c151bb8086153a8dcc889078531462128c50850b0a1400951b7811639343c487810f6a14628dac23704521f328d9c8750e4d46c61ff83fd00cd46be3da8c82a35b0ed41a851ab88820dda4c9c6df132526ae45d8c13135532de1548cb6a1f30a9487c51a987120c94109907aa34f0e041aa8e5ea34b469454a879b168146963c787a7152d42a65a387a71539015602a90a8a16b015485a50dd80aa4372862c0552189002e02a800a9c9f0154727496180aa2582266c05509992fde02a8bf69c8f01547234e0380aa380a4e7c055139d367e02a8d9e9b2f01546cb4d8380aa360a009c0550025004602a8010802b015400a4cdd80aa337240ac0551029368e02a8da29933015464c4c8180aa3202649c05519252f7602a8bdc977701545dd4ba180aa2e825d3c055174d2de602a8b7880870154021404580aa01125cec0551739019e02a80669007015440151a38552429a8d0c5ff0c022da28cfc78f03d22eac154833ca33b1ee441b850d0f05466e6048b34a3331cbc3c78748a32f286450e8a110fe61f628cac0550d861afc03348f78cbe23da8c9c3971749464615d8356a31f172c2e78ce6a31b23545c0831f1d3d462e02a8cdd1031462602a82011ed21d842d290b4a30f10bc57b51859f4a460e4448368a3032b1410d8b3898a30e3462850c780aa431a481c90312310eee42e83ba9eb7015400a8f5aa24f01541bd8785224e1e028bfc64f22fb02dc082517b85c608ea8bcc62b0c5e19cc273517780aa1b143648066a2eb01540098011002a26628b9c2dd051545c602a84e11e9a1d6c3b08e2d0b4e0aec0334fa584363e92094c5c5096215d2062cb8111aa031409480b4976f1ef45db516f82020dfa8b6c1f51c9945ae00c8106a26b066c89a48718e4e21c439250c38a2e17a4861516982da06ea8b3c7b30f01359e33287a51acd45963da8780a2c71e3c55851618a1619328afc3111b7d45761c98a9ea2b72324882515987ba379a8abc3ef05ea11827dac5d7098614aa628c3dd06462fec8899009182a0f141e1859102aa23a462881c71f6943263468687031243228aac7c511090c0e1818880a2a70c3c24c5151834a1ca28a7c05510fa21ec18785ef19322e8445a514d81fe02021b6c43506460db28a5cea3156945261558312a28f015438881b9190222028a2c22d193902c60588130a28708ac138514184721e020e6c1cd04ed44fe37488bd0316191289ec8bd11721a1c16885b5135544ee27c8791186144e65508323153d38ce7198a84a26f2b8c3ee8adca26b02ec0a351338f221e34584513180aa0044266512f8e5e44ba6bcc72f1af144be3b787930f1a2a6a896cb110d462caa895c22d06ed44a602a8013002a00444f0512783422e72892c2e31b393dd6081864e9b3b01546ce4a1b8f26286a636c32318d939ae4438e6a83a30cbc0e84ef7848a3bda655c39f195537b61978f749afb0e2c6f649d1870a35f2420c78d13a120fe41f808b1081400e01590029ebb025c7ae41d1848a0742623c669188d448e3cd8d109f3300bc7cc4f31865e3cc2759c02d1d653a7e1ca8e9e8b07201c2c149318f4624c2729c7b11ca53e0e3c98f82a0ff20e483f4ced8cb633b24dfc097137d37960178de4a10b0eb484251218cda40fa0e7c29d039d3c8e16d8f2280f7171403d49cb83aa272a73ac0bb1ce9447e2a985bf0aad268602a8013002200544d0511d80aa004c008801513cd320e64191168abb02ec2ae511780aa004400a8013143d308602a8c209b3b004c6ce5115840a1d8a880c3ed072e22aa852c4e10c5d417e10783a91c320dda812c43518293f5e00b81fb183534a61c18d289da7086c78d4d518f823da202bd03300ad352e00b80e09a77306c67e801721d534ce5c089be9a5708041d783509a1310bc78d4c0b854a0a841284bb1981a12525cac1d5040d298e30f80bf06b1297e114837694b7118c23382c505f5295e3c78baa94a7005c0e98c1a949f006c2754a4786360da202cc73300b1290e41688bb059a026251fc3e51da528ee1528b82946f006407049df85460aa4233481d912a1bfa04fc2a105f5027608080bc813710cc45e40998e5e1dc2047c1d3040d01fe3f088e880fb233c440405580aa293a03dc4b10a3501660df874a80af20a442c40559762015c52f88c914760274521808f147e19cc02a809b013e1c9436d8d3280af0274521808f147e19cc02a809b013e1c9403f807b1a961c0c7a68a531aa2298c36d809900fa015c02c88491d46207452b850f1c6e22e42ba8a5b103e1f643c488971e4523ae3ed8b94811f23ac6848d5114c634ac51b83dd013a023c2148c0b13be291a605c09d148634ac51b88eb00aa027c04d866d0e4a1b6c62a4a3382b6118a513c6db1a85277e23188a3144e06b45fd8c0908c216441518f5e91d723ac3358a2691d7015404e8a43013e026c4758a470cda1c9436d8a5b1fae277a515c6a90d4e2e024efcbb11476232452f809b00aa027c04e8a4311d6291c33687250db622e44108a57117a108c414882700f601f403f8d4b149628cc51389df0842)) (q (ReplayFast.packedGroup 6 0x2b845a88e35210d288e2a3859d0be5152e008801c8a4322642a592b12552106c2b99279033a1a6495b85491446174434c864d033a114c22b928f0a4220fc3bc87bd255e4b041bd52afa55e0ea48eed00515b5288e00a8011144613aa290c45308ae1ee43e28521258a17444318723257e0ea48ee52c5a262211c938837aa4f3106c93c52c3918a2202957c475255d4a3e05c928ea58302ec08352af88e61cb293bce351145152e95482e105ca1e2416b92b1084612d43c592770f8e1f242a4854b255e49b40ed826b08ea11cc396929ca55f0b8417287891122108c5f388cd0e464a7293bd2a905c20b943c4808708464abc93b52bf8f8a4a5293bc78b096a106c95d87c5256e49da95ecb070cca2c5a95dd27516854ae65058a9ca56f13a4276801914454abe93992aea563151c2ce84eca55f4abc22792b125520b841728789010e106c34e92b50f8a0ebc274835300324a3a95ac78b096a4ac46c382e50f96151c938835116864ace0ed874ca5630b5c17290ef08de167444052af85c20b9444882d7010e106c2b98423088e4abc0318065255649dc4e3c147226a02e45ed89c6a55f224420d84eb09da00642a485471102233c5f392ad9c2a1c92955c06300ca1072954c53b095a13a22b9c8990ae54a9e57883ed155d463e0fb82be8ae715cc93d801305ba30848c7875703b14a965a6929f979e2d4a93dc1a5033a4a7c34e518f912a463c043927b0a92005c2b98d8524e61a74947862aa4f715cc6c280870036005c93d84e6a54738d45a852a19c6a1d444518add07c62aba94cc28303b1463e2b992990eae463c94fc8951b094a7676f88baa53315cc94c853b096a106c907918f112a004c17280131c96076c3c5926ca53723244405299803613a427287570b2e463e8c7920f834a067434e518f8026308416e81d88ae722642b9920f0a9214ec27084dd112a0224045845708a6022400b862b251e463c94b92990dee1bbc94d9294a53318ac94b864d25364a643e4529b802e08a41d6810706f54a663e292951192427a94bd28d01be07dc033518f99ce463c2e4869ca51f059c0a3520f81122264045845708a615cc947875709c64a34949920f0dde22548da87c12529483e44a80890116115c9498453002e483c8dac0452369483e045808908a61f0494a85e911921ca470a84770b9222028dac7cd236a0eb40ec920f04d54a568028ae0a527022c0448017112a08dc0ec918f051e01840a3869d252317142e48ce6a51f022444c801b002e108c27380630b2e051c93b527d863a31222b9c8990116022400d927d0ace15cc2de85c709ca15242299283967611e639184790e4949fe58c85fb164d46068c08a92a4fb226493e80890116115c93f92830dde3d12946d0ef25170ea41a8528995ae17ec56a5281803613948da9280a5074a0c044801b002e225434e883f028e018c272853b0a8e1742943c01b002e1a740a3806309ca4a162a4853b0c994a0e3ab808b003622543da823709ca4a060ec8065051d49fe44c927d00361efc2728089002e49ea93ec8990112106c00b801b09d649ee031814724f3108c93bcbe70d3949d66c3874d1566079c54c52738db63032938c47508e22202937ca5914322bd47ca8ab2a4db361c3a68b42a4d70c4c03e4d879b0e2d0a934cb6d15dd499e2ce84e4a4cb16247af52638d6e427c33985f111923d3c8b48724a4c32da41b2434f869e267292fc5f50e4a15dc70a525d80c6019420f525b8f1e026292cc201075e0d624edc8c913b5495e3ee874aa4ab0c142238496a4a70c443dd8272a4a320cc41a9130a49f13442a88595096549363e09188a49719cc91e52498456489a923c77f0f121edc11d5245896a3552921c1fd06b149063db87809d4b0e8c75251e38a1e478a91fc2e1047548f63da9170a4770dd43c452398cde458291bc94114b548d63168e2d01c148ce182826aa46308c45db522f8a2a00da916c6690cca29ba915c3ed08c548a61db837aa44f1edc3c25225820611241bf520b8a2e1124223920aa44714543c452218e5a1bcc2fa521f875a31ea90ec231075a1eec8938420a4370f5c1e252199aea19bc2e08e36a42f0b5c44052159d1a1d5c67e521391021f6c4695203846e33943c485cf242636bc0d19131240639340fd87cea427173c0d282e50025484687c82f104ad483e185828ea41b112461083a9088e44c41bd520b802647ea904c37524061e22903c83d107644c2902c1db1a31480e41b883922614806441887b056e0c4a8ffc92511d947f61d58db6a3f7145428b8011006d47e60b781ba93df0054008801313dd47de11c8d9f0ca947d62b285d10b3a12ca8f9c7ad152d446629891190a6947c61d5912aa3df019c2718626a3db018c0b685f50e4947ae60d80e300c2081a68cc3a71a3147a63c082391905479e5fd8ad6a3cb0acc18a51e38f7a1e0a8f0c6790c5536961898da4a3bf07ec1aa51dd86aa0d4c507873921dd476e10190b50ec5476641a830710fd475e16a83149fab425c7ea51d58f763f428e9c6a30d19474643b886b057d43be205840900cd3e561f690ef08c62db46b182a31f8e056c7ca51cf875642d28e6d1cd14da0e3453451cd874a0e4c55d51cb94fa0e9457a41998e5a066439151c9845200d28e3c2af051d471611c837696f70f2c1e3832906560f9c1f28b7aa387) (ReplayFast.packedGroup 6 0x1e22980cbdf11020acc15a830d06ae4a52290c78b0f8e1484936890903b64c02959c07d19d61adc0458a230b46410c8ca86c10d3e12d416e82e105ca4c2c22793070f1621944848b4308de4acc8e8530b85ae0b9422388cf11022192984c08b08ad4c1e3c48d8690cb4a8c43252f9914a2cfa675c89119d54b0e18792c2a41f33c45894ceb88462f9c25a807d0b46106c95492b1192213b42a4920f0c9a1a7c974927308461ee45ef85d1002a361c979844915962b8458b8ceb16494bce6ca88a4a41f01f42d184ed0a924aa432684b50d3e483c974cb1b16524ad62fd865b0c2d483e03e869f241e49ce95188a0a41f01f42d182e525520b843c482d705ba13b425a92b10f161f14440920f11924ad495f520f8d3e49b446781db0d7a019c65d82be90cb22845a8407d912a01f22b9d0c706ad11e6563839314f101f644c889108462f9c03e875710ca49cc271857309b6483c974847908ae020c692808b1b0a108c34e812725f21edc979447988462f9c2118479260b22ec981cb4910422d3a23cc75709c6002c22384db241e108c3db92e5010a4a5423c862325f2049c34e80bd0b92171491d52e980fa49cc432875708464ba45f393029a4b43bc6925303a41e115c0458d850846482434e8623024e11a462452e988462f9c974400b8752002c1a8530188de0afa974c07d0f661f0493984e110ca483c3ab84b50f164ba4973929508f24bfe32b92cd960e2a645a48b25259a29f297ec5fb16494a0e5598f3115c149ce03e8865250649cc9078457011636143ab84230d3a4a3c2348d850d3a049c624cab31b162b846248b50a5cb210c88b5283a4e62194223920f00fa1d5c21192e725ca4bf497f92830d3a049c97952839b0a16f497a854925054bfe3df87c1252a2324711859d0bd2005427252fd8f661ed43db92f50d3a049c97c52fb8cbe196c57d52f9a5c22acc97bd27d15c14b9603e8757241e21942b992e7088e108c97292e9250a4bcc093869d25eb165c25784e4a5e74a94978c8bb156649f4977cadf10422b8a976c101006619ec256864ca5d301f43ab920f10ca15cc97384470f7e1f0497492950bd223243948477037211cc94d90eb0b924bae89a869ca5d344c46228654a5cf4a341d4859706aa4a3c34e52e5a41e108c8fd92e38caa31e61ba8c78a5c32b9454e8ef7156d3bf65608efd151d4b7e8778356a5bb037406d8419057e019a96dcad71e622aa2432d27310c94b3627c8d72a45333f41bd4865a41e114c0458d850ae60b5c16e82e1089e01f43ab8423096a1e2c33e869d11224a3c432862b0c1a136c27084e30cae020c05d814106f6019c1c08295057e2d441ea88a31976242c2c88f5f02b6118c57a4e2ba5122b5c7158a6aa41f02246c2920e90cb113c03e85730846114c04582e11b0a1a74093928f10ca006405d814106f60e043ab921b06ae4aac0dd84e50a92151c3928b3aa4372bd4559919713ea28d47ca8ae4a32f0c7490d486588a6022c6c2869d251e0b5c16e82e105ca1d5c25a80831c2a051c25684d509b205a43c4835710ca114c0458423232e23342fa87292539465e22982e1089e1f04960922890cb1e24227873b0846193432a865706e20114135878b0f9a21244328ae516362be45408ab7063a284e1eb8caa90cb39844858ab3232e3e5457a407d913201f2290c8cf11021f1a03ec8910a4249ec2b98423259a2194509845717ce01f2509d273088e49ec50992d908f215243e78ff10d3a4b0490f87c688f349ec9048d850b7a11e296cc66d25a1284e211929d088e49ec2118ae114261a7490485490f9e08c490f9131017602142568c78942736142578ff1010a1ef49638a1320094b1e1d49294a413482434e4865a4f6219496352d7870e0cfa96acacf156e2ca44e88a80a4134a3c315486588462f9c29092cd2412111c464927b084612d43c5909f1fe2011443287cb06220eb445d926d103e076c440826b0bd23672432c8c910ca1ca470a8477002220dc94d486590ca17a488b52d38752283a904d27b24124b1e9638456a4134b34290857308462f9c93d920925a618ac2a48678a5a74a3c34e8d85095e3fc404280dd257d482622384b50f16482496885490c461f2c0228311075a361c211926d03b609ac1078d9d06ea19541aa84ef0a2200dc3b980bd15be2d34558812724f94b46327864d226204042888036a41347ec9048654a59f14ec96452cda4f6114c963d27300f94b163dc92cca4f7022493d407d8a4215cc045808705ca0b846c2869d251e18ac03e92c5258d4b369648788a58b361434e928f0c5615243e78eed258a4b2e1d7835307aa49da963c549258e113a964c4ad0a314b1e3e387cf0f1212b401b80bb184649e2962ce35255f2b844e3d087156501f62908087251e18ac2a4865705ae0b84172808b0c1a12d43c5867d00fa271c94d88c90b3a1c842738019095a051c3c4814d02d21f2c5f28d8712162d0c9368749054e2d443f38ae115663d7c65c49c78a9212d43c58a23110249c42378353252a1eec93681db008a09aa03ec521010e4a3c31582d705c20b9404585730846113c03e866d138e4b1400c8107255d4b1604180bb255f0dec1c0926fa4de2d424e3c087251e18ac3368549138e006425681070f122f6c3e549c7810e4a3c04191790282019495589c680fb288c03e52799566))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44d4245837910c54d7627580650f921f3c29d8789011e106c64885470a924d7423f935f01721a749b1c6db0de21bbc972936184724cfa9afca1f1c964ab437886ef002511fe1aa8357255611fc23e872ca6bb1f3c29d87c925464d749af80b716a2218c570911317da2bba9afc4eb00c6038a9aec7c90f9e14ec275935f002e4d729afc0650f9e14ec3e4820706ae4aac9698862a6bb1e249518a1f03a60d5c6e68b50847f225411f535b95a210bc55c53598de24cda9abc9c509294d560db8f8aa6a70f8c1e453518ca202dc67f534f876e0dda9a6d28f06ad4d2e5948b4d19622c2a89ccd8b22714b161bc8377006608cc898423f912208fa749c435157d08fe03e823f0db62cec96285490a8e4cfc7cd86f10dde1b6c9a088c91f163a4c2438309269344c41bc52c5847e2cec03e84e700ca4b149a1534794e6197c537534590720c2494d52c58dda1bbc37892c50f961b6c5e29131060e08b471e8017052231c417352c5a58a133600884cd1b3a0dfa962c83904724b129a1c6db267d4d0699488bca67f4cf445e52bb95ca10d4567423f847e12d43c592bb0b4632443128f9b09ce4c543dc8d87252a4b7c0ed93338e9a2cda95dc23f00fa12d459d88c9266e3fc427384e926661a74031857f0b3a049c89a9339183a195c3c592bb06224a6c5ef933d959610d457052bba5764cee5728acf16522a0419184351caa2e3a95dce5512164aea99bc5490a8e1c8a997c3d5265e2b2a95dcacb15c221de19184351b6a2dc474c90d11f12304c1f38df900562e0a431ce55159631b4570423f80fa2cec7cd84b50f164cdc99d85490a76151c3dc87c50e4a1c8c4318877257613ac20d80650d3a38542e88193002e004411f829105cd4cee7cd84b50f163fc427384e90d3a167495581272672188c71987bb16864cc45a84e33876a0d4c7308ae116a238cc9598db4a6731a743928193241130763368c1ca66f1e2c25a93330a92151c3dc87c50e4a4cdc95dd26325754c8e56e842915e1498e31580dd1c2a4c8c931533789d6106c031869d266b064c0dd53339fe2139c34e80630b3a44d41bf837904c61f2c6d7877b0ef208e401a85d1028a0042998cd870e922b2c979889f265f36d4570532d8d3a44d45e2532b95ca10a457c532995c210a457a532783ce2ada992c011028d3e6e35b8c90884b2b9454e8acf15f20e442128f9aa64702246c253218dde174203ec89900f94c7e58b92b516494c765638387155d4c6e54c8b071de229f298ac7c10f8a139a988c1a1226101f644a807ca61f2ae45438aa115be2b5c535821b1bd54b8e95a92da9df3188477c52a587222e3238ac6bd00cd113e5fd8aea80fb113c348807c8a432c6c2fd8b2888e71bb40bb86d8889f148403e8473003212b426a84db0e2a113a4e9cad51e622a9a227c8910eae12d422789d311221a7c21192a493a71a7c25a87b708ea19540d089d3215a4c2460dcc210f11274e25a869f13a611d623a92db1e622a9c9878aa493a7108c971444f8d3e05dc60d89d3089d306e78e93150caa0dc460d4f1d81c60d5a38ac47300fa0064448852109b6135425687570b461a7c21184b50f821ecc36086bd0e2a113c4e993111e3a1952988ce5f08ea3e6c986ccb91565274e07184688e2b1b0435e80670036006434f930d26221c6438a871713a633ac32a81a106e2114c187849926330f5498bc8a515ca2c6c55b8a81063a32aa988c01b0c9a274e23a9311114a0f54959830f088e274a23acad515a611d432c8ad6a61b038c986531599764c4658d8b0b16524c3e32c8cf0a61b4c3c1ab46c18db24a540bbc17502ed11ce290807d08e64c3435b84230d824a72984c08926111b063db86b70c4a1d5c360530d80fa11cc29087570f821adc31286c1a52a1b0435b92f98d3e0d5c1ea92f8a4b32b5c0788a6a9dfb43bc92c44738a421d5c03e8c951df214ec2a387b50f861efc448847288eb2b54944861688e7168c986844f1dfa05d436c8473250643bc1a8447388e611d43954efd96a21a7c21184b50c9a3bf2986c5a3261a05d436c9311251a0392988c8cd0e56065c8b4530d907e2cec35e930d088e112498853138cd2196c53952a5a54a22ec5598cb925dd4c4634984690ba245d47988f7ca61b23343958197037505de0bb83569dfb469c45283d506ae4c4477e865b26194c4672f8efd19e24c3655983e315a94c061ee8ae88a43225429052c783424afe0ce80bd01014ace1f183dd15453e6e5728acf169a3e6c54e527195ba2fec578526d8c9a15242d184ed0c42193290bd0ef06a514862118be70a4133ae17292168a434acc03e85a3208633ac8ca86250d6e108c29084d324da4a7457087bd200a49c487792bf08ae42b40d0819d08d202f43c481f700694afe9638352a4e3114c2278089034206744218ce7017a287a936cceb0a42151c03e85a30d821adc95991950c4a1ee43e2926d252a43bc95f84570112211c9388352a57f168c95f90ef221d49b621188cf2601148603e85a3208633ac3c584b50d821adc95991950c4a1a7c7f884e700360a4c2908a230bf2022443c845308ae4c343dd926d03b60afc987c3d5114a2d42986d2d325291486149869f261a148459e8b3f1a622cda290c423061e2f7c29085d1222e1eec3c4844904754c362118453089e233c04493010f8e1f3c421930b8462) (ReplayFast.packedGroup 6 0x4b94624c2392649288e2468a2325ca1bbc1bc867709161c9260ec4e5119a4aac59d84e50b3a018c97a87cd144644d434e86ef259e4b9411c878905be07649b58357269d288e24692e50dde388a246c23906fd09060a2889501c21d5c2a4854709c21ed43e184df107e0904946930311721b6c8ee85470a76152403e8a23266e1a7439285d126e605942458485091a004405d806706fa0b6c15f4a238a8e15246c2808b0b8e4cdc39281b9091612142468067057e0a4c00b81d7020e0df2120c8cd26fe4bc43914145912a03843ab807d096a1e2c04480871b0a325c60e87bf0f661f0428d8beb2676138c9568241028a288c5ad92cc94471bc446481b726b24e4c43c90ef0766125a0a2c08701c230743e087b3112a02246c28c970f7e146c5f58757255a211c0a2869d0de2288c93588cf11020ad48d69005261d05160438241024e051404081d9238e46b46248e4515c14ab604387b30f8202246c28c9700fa0dfc11e8017096a2cec3d987c10f7e1e2c3788e15255a21d497f8726a55b1bc43c592ff25594cee0448d85192e146c5f5808709ca01942ce828f267609040ec8081028a4d0c34e533b992e4cec9ac8bed23b94d664649382a677021c0328089108e49ac378869d0326489633b87249c872b7c2148af2983b22540448d85192e038403e8c1d0f6e38ae5e29366992f068c7214c1d912a02246c2807d01c238ac27084e30eae1f3499d922526b21be434e8c97028a066c03380810caa30743bd88cb27260abc0ec535989c21f340448757259e4d649aecae11caa31b456253598112138427185f527022e9c94152258f9a002c9ac92250df2040c3bd8654a6b31f34044808710863614967935d028a1a743789294a677038403e88951c5613840448d8509c617d49c85281885e2b42715c0891b0a4a0471587b70f8613942ce939126764a74565843515b54cee044851b0de24e0434e819b272d390e0cd869c9c574a040448d85010e1d5c25a935909ca01942ce828f27224e6499d86db0df2390c715533b8f16021c032828f0f9a1a740a2819b010207643bd86551c76242c465808700ca0c542bf81270326125c1c0887790ee4cea9ccc7cd0de24e0434e8145033602040ec877b272f195433b5391919a2cec9c1c6f127221a729acd2810112361404387570a92151c3da84df04824d649c088cb27064e4c36d886390c622e29c9c69d192e05140c980670102125415581d8a6b323349ac5281810e1d5c9c987c32502020407e8bc4a727021c3ab9393272e139494080630102051407e80bd17da03929cbc7570a92151c26f9381272b4a3494a539381123614043875727264a0404081450d3a1bc459d5393919a1ed49acd35926fd4e460c98728a71f0f8c5b88a9ea71b0c8c1c88e9aa71700cc01a801e9e0f3c1c57b538987323e529c3c3ab06a121de56d887715894e166f88f5ea7071f0c26f90ef23b94e0637890fea6ff4a749becaef08522b6a9bdc3c3030e04ca9bccb2319f229ea989c8590546214a6e7d3131b9d35c65798d71152d3d9e1e48f6707894dde27c8774a6eb0fb4568426184c2123a9b9c14700c6059427293718a92151c39249c982e627225fecb1b16522adc5fe8a80a6df374424a40e1912203829b6d1ff03d5392e30d815f0c2d287e88b8e4b143d38ae7158ab8a6d702dc01940e1912a03829b4c3af06a93e6e1c3839f14d138f656e8b71158d218e34b8821159a350c571469795be350c564434f802244a44d08013069d13a60f881d8899b0514040423f899a08b4960837e81c308fc03e80e10d2e13a44318f9b0a9218ac71e87bd26cf4c0c9b2d33d11754ce60fe8350a5431bb43264e3d978a472405b88cd266e1bb471e4f9b8c1a12d433e84e70b3a4ce432b86230afe4a8c3c5890b16a23e6c45088a3254205841528f5ea66b233499a8728a6731f1c7f893390db61bc437786ed25ca4b3c117932598e21e22431c4e910c615243de93250c554d8e13c81d8a64b4a74570843508524c948e48ac925764d865638ea3159947265e28c9d016e4722992caf326462be4965cea315ed218e43186db16a21f1c9518ae11c8610848fe8eeda566228a431c4e700c61f1c7f884e90d3a44d443186231dda49e47cdd2cb25560d4c134835690c71a7431592090c9e02e40448087259e0204421822b0f1113a627487bd09d6018c20d88631f364bc636d92a9a60622e27cdc7bd107e361c2a492a908364ac495184b50f164cdc39285d10d3a4ab446681b7091612149928127226a02e484283531f361d245a34f9ba67a4bc2431c8630db6319459e48638d3a4a745709135086a2f1456246978d3e2192070c23f00fa218c3e785470a7615243e4869726c23e6c7a780e10f124d7c99c86db0dda4cfc1bf80b71c7903863e487cf26c6151c2a49339266e1c946c288cd0372122c04580e1002e02dc1bc823aa6c34a5434bc7cf10c613742a385490f922cec7cd8f4f01be037403386970ef24d7c99c86ef10860b7c04181f703b14d7e2e48d848d2f151c29d8549143e4d7c0fb8697266e1c94466848b090a0d429aecce7143d218e3e4935d0ef2207c2758c9117e6018c20d87cf0a761f2434e913506fe218a9aec4eb00c632443e7853b0f921e249ae929526ca1b6c37886ef26c2445a9b2c41b0f9e151c29d85490f924cdc34e8725119a)) (q (ReplayFast.packedGroup 6 0xa4603e92dd0032006c257823f112a22643ab84d90f661f04448869d024e38541488087027a325c149823d00ce0dfc9978241857e47441204291824e27549478d2306ae39841484d2391921254120c8790e5108fe44c92dd00fa22546918b3b0482225436d84af00321bbc37686f1002a08fc9b4933e847f22543e49303047e4cfa120c895167613643ab88950db612bc00c86ef0dda1bc400a935d0f6e4d7c120936984724ab41bf535fa5064a3499f535d912a4aa2691cd231e894cee2c888a29a474b7444c88950db6006403e86ef0de20054691854726821bc437686ef0db623241848881224a041c1bf933e9a47226444a847f25ba226444a8d2300fa1bbc3788015112a1b6c256933b0f96451499f4d238db61d5c26a84db09b21ecc3e0935d26824e54691535d8dda1b6c6864ddf9bbe2afa9a3cd9511454cee36d86ef002a20e47d3933ea66f2a9c0f38a8ca66b2bc462d8ac6a65b08b417353278cca2c02686cb07162e2d2459292bd1a194c6e2e085cf11014c3e57a8c5b15954bfe565842f15e94be694c823500254bae13f81d8a5cf4c9c54e5187a30e2b32972c8c91c454b8e579842f15914b7644c800aa59b03c46d652c183b61d4294cd29900254ace582865f16454ab664b81069c7f022c71f434f81060214040834ea4d720843ba51dd9506344454f4c9595ea2b2c5a48a03153111ce975864e81c32d0454b8af314162ac2005c89101c211cc00587b5192a1adc31287b70b461d5c93592df23b949ae35b869f167e225497944738016168c070875708e61efc3e08c950c4a1adc93592df200a4a4e44a8ae0a4d71a7c97c90050a77497c57244738016168c34f80e10eae11cc64a87cd0c4a1adc29d521b96a64cac5e7453b8a763bf459f8ef9a436229229dcb3f19760d5c92f44739df2168c34f8757096a14ec27087c324d611cc32686db0dda401456f8d1515c511ce2399284a4d74ba4935928717f64a0494692df017e373c30f8b1516323b5455f528795aa4ad456b528195d24ad4575526ba5c6274a92fc8a525662a846b18ad0a4372ab41f18adaa4134acc9ba8aa0a4072b8c5fd8af68017224400551c99d3a00ec0d751a798aa411e78388b8828b353c551400b81c2225400587b30f82051443bc8771691385e5918ac914f6365e0788e989a471a5c43bcae115324e345654145912a038400587bf0f661f04691807d0eae05146cb88771675365e2728d970dda1bdc28d929500c634ec1d4867b255619440808f1c9b2f139403192f5250e1a7489a865506fe146c045823c9a47038400588950f821ecc3df84b50f164b34511d3470cd6198c57e448b82b6119a23fc6db26810a46994921a8017051444a80e100fa002c23f82910916411c941448b89161d5c2718d25020a4cfc36d8ba70c9d21de376866d241236142e2864c89171d5c6919283076a36c436d83550c4645fa148c47f14461d5c25a878b25ea1394031848b05221edc43b86330cfa1bb434e8127251e44d432793690caa195c28d85ab12164c0c5a8933f1176063c37589951b2e2b8c566938f1b69365e50c8ae120722382148c4e500c60a4443bd34325ea1a7489a8e1685231f34272806500c64bd4376869d251e44d49b98655002e1dec3bb91fb05220b9c941835508f60d5a245c59d00c64bd43ab92ab091621dc691c7b716b74c0c6d988bb25022b2a43bd2f523ba36c436d934d0d39122e37693350d3911fe23f90471a46288c3ab87cd09164a0c9a18ba7241236142e2935c8917288c691875725064d0c2718d25174e43bc9048d9724be16f4392848b06a111fe8238a2309ca15fc97a8757096a1e2c23f8b5b12164cfc36d869d024e4a3c8d3887688ff4d0c3ab8a2309ca167497a869d251e4a0c33b847ea36b02fc1ab4d2394461d5c3c58d23208f1edc9b34d978e46411c9044d239b2e138c59d8241096a46d46919282a36b174c2fa85bd2412195c98d4d23919a1c8c3118d229b2f13942ce8b3b119a09047114a238f6a4d9a18ccb711595090636d8db08017051444a80e10eae01f4005824106321f348db83ad1c524e2c7d191b4891b45a439343198eae01f418c810100664a4c6c292e51c9a287c325864924124a1a18cc48d1b2e0dfa120c7b525e24a12005c89501c21d5c03e878b04820c643db8a2309c646dc00591c90c5612d433e8b5115662b8484383e324061f945a752038cae18344858b5115662294451859115c247869c291c7873e29f28dbd303265222ea11fcd85047e480a511d2f509ca018c98188b90e031b6c99643198482051444a80e10eae01f451184e30632002c941469b95c63cc455a46998db61a7218cc0e100fa1d5c44a81450482288c27187cd238e17e418c869925264dac8f046999b0a1c04972869d047246dc05dc0bb00650c666d7848d06324b94149808506fe4b743bd8779017a1a6c34c85d0a38f03843ab8895028a09043e691c724d61bbc949808526d602ec34e935f0b8a1e241b98355250549ae3e68d85259e4b9411c8789103e4b04901cbf30d39471e070807d0eae22540a282411446138c3e684b50f1636bc246831925ca0a4c377808506fe4b743bd87790c5602f432b869b0ba230762e9931a94471f3460e8a2323ba0ea45f692e706aa1c042e5920326d5288e272859d00c64bd43e68a23226a1a7436d86ef259e) (ReplayFast.packedGroup 6 0x2d3c5a49045086e1dc43ba8a1916a22c5c44388890e6a1cdc6f290091f1a1f8c06246998f82044444c8895241e1a6443b83a9236e348c72b919500ce360c313862f250a07ec875913526d615ac34e86472559348e44a878b241e04443e087bf0d32348c5a44ed391920ea42f788790bd243bc90684909a47225444c8877075246dc691882b105a2a645838b3b1da622f42118d3b14fa0ddc0ed820f1a313b4e36d8895162e2c1c95e83a911921c548e78b251c463b4c2f480e7240b48341bc51cfa39e476e1d38a7ca39f286452c867d0c6623fc53e803b24d946de03291daa1632b4c3328ad49a47225444c8877075222e445d86db08462fb41bb8d231cae205489a8763040607ec8ca8067047a4a1434e856b0105348e45d88951132108c1bb820f15c210dc45c818f1a462a5c5828d3b240a29ea691c377041e225433e87751a46296450c8b0709ee23fa34cc891113222548db411182221a6281ad1cf25564e1a360c3a3074a299234cc89515ea226444a930309db353c57041118222226444a920f0f161f043df88770d321d8c40488151dfa13b234cc20303f6226444a84ed232a3bf43178067069643ac89a936b0ad61a649a044ed912a1b0457a8891113222545709329162e4d045a48c13105a13b452c8a1916a2365495e8a99160e18cc8898d35074632dc231885120691b0644a86c11a9e2bd2360c899252504464488899112a1b043e0936715c204443ed93031a9e2a8c8438af882231f0c3e0920f0ec6044412f8fcb06ed1b064488899112a1b04858932aa50b0374317528195aa353c5744145828a2a8286cc6ad0d5623a2701c2011c061d8a7c6d009208a228c450885307ce16247c690d89b871cd43b748eba10e23ac5d74ba98cbe13e45d48dc2a4f34c0c18c49e78102279c04183a926913bf606f8efca44b23844be9224a4db0634936527581ce0bb2937c3e3063a0f0a7e4c7371f913ff61ce8ffc9fb308647ec526d8306048a912c5310a66161c2ed5215835a2e0a907c75300f947462c88f5ea36f2d44858cab30cfa2b8465c90870b222a641f181d11dba0e7445d88bd182637c452c8a1921613f2e21193049e8b0c241734f1d961613e45944efda32a18ba242c723090a1c92769c5fb11ed1c5635c87148483110c1204c3b8d6e189a60ec6591961219633c86268e2f23d449d82fc8db34c9c58846c19cc249ba349c31b1a251a46484806689db22f460988bb105a296450c8b51160e2c9454c92bd1a6a13e437483a31faa23d447483ef08eb32dc451429397863aea0a3cb4d153a2be45678ed3156d002e448807d0d22051c34f889511321a4c00584ad08ea49b414986b7167511d600c85a30d3e12d43ab87b30f6a1edc26d84ed08ea05dc7a280e325bd13b625686550f661edc94184db0f6e1ed43ab84ad0b461a7c870921525be0ed41b98789103e4bcc99588ba852712d498f407d912201f40a3869f112a219460e81470b4601f427687c5112a361c44c84b50f160a4c36c92952666076c0bb42938f1612d403e8c1d112a051c34f85a309d61a4427692850f8a1c5c44c801b00324ac435e86c100ce24246e780e305262f7c50783a926791c5e44c8f448d8323247a24293a4ea483c590407d9122226400584d5095a006c00c8757183a1a440a385a30d3e01f425a889505261f3436092e9250e2fec9409367251a4c32360c6550c9a3c7436092ed26cd1b062d1869f0d7a1c6438b806721c20c2c77e931909290a4e44a8c1d1132002c3ab8691028e01f43e084b50d3e30ec7a2801b0b461b0435e806705260f547e54293861e232424a82bf0e3a0a4c16f89089877168c00c84ad0c9a3c7434f86c118760f5487793168d83168c3604c3b8d7a1c6438b8c3b00cd3c765a8869f24be32ec0bb8f1c9f9722949744f45a5d24a1c5fd92809d071c7424a4e33951a086c55f4e2b9566358c57a4d6fa56a2c5a691c77509f22c1a60ec1470d6e3d125f5cadb17f62bba4eacb050cca2c52348c691028d10662e7884284c32acc7748a9884830c2424a423f94b23d7a0a3d2dd00fa08fc0a38f45003212bc70a9371095e1a74448889511320064256824104c2022404388430f9e1f1c3c4825f1ade4a8c5a888a307aa0d4493c426191221f1c3e7928f256e3f2c9568bc526ca207c3c48d6f04be0d5493c4241895e225444c869d0032385425684db09b209841208089192e17d45f5922484831d5c12084188a933a0c37544198f6e4a0a130c8910d3a38543e68261192e38aa130c7cd13aa106432a810504c246da20cc419119a19dc39344198f9a4d9c130c3ad04c232720a3c1471e890a461d58352848327549a64147a5ba0064257823f1c2a46cc2a4823f25ba00642578e1523662244148869d024e006c44a8899095a01f40a3808702f604f464b829317d6348c3b287bb183a19dc8d986571092006c25a878b09ae188c033824107aa10645078381121628649948af5135622ec163846084831e2c1208e3303b60dfc1078b071532346453e4c1da366195c25a878b183a4d62691cc970d3a049c44884b523a24d642ce8d22a36746cc3924d238f961a744488c97178a049c69190ef15662d4499e92f6828f1a7409388911132385425a89d5251e051c95b8d231f96018495691d10f76081c7198357076e0de28e8c78b0f962d445e293311685))) (q (q (ReplayFast.packedGroup 6 0x375699c806680fb01f40628895168534ce06180b48f9319a453c407d80be01f43e48b4b112a31923e4cb4d16961f7450a8a550f16228445187c902c2215442988bb054240cc2c48d328f932254981407d80be4e549c7805f018a1f1c03e805f26fe4e545a9882114c2288439780c50f8e1f2412289f31b7213bc2db8dd522211ace02989890d65444668b85fb0dd213ec9cb88bb111a0b340e49110a72f446c5b4407d8e5e01f29cac05f1d4622545a74289851207629c9cb3727232ce459f8ea316794e3e68a8b52a70b05b40b78352a70729ac5368bfb15014e0635c85eb0e454dfe58c8ea31635345e5938ea3165101f603e8d16a6eb358c34f862899b33b4466c88d09dff069477f5147861220d48a351bb8e1a46ea9b9c80d081f103c45a537183b62eb24dbc015136d4dbe8d8844309293b6e76d888ca6d3005c071533d875e07f4135523791ca4cf202fc89100bd3b4e1d68a5f1c524e2a69ec3d707321182196cadb063a2ab202fc895018a2d0c44a8b51112a2d243c580c5065a017c44a88991b0e31048659359239e4d0445c88bd0622207c570843514b248dc7408acb15662cec1f388c911463b4c69e53658c0e22329afc15b14b54d663f4874b269b0a944514ec99d922a8297bc0970122291427c8532a46f0c741f190cb197228fc45e8f871d0224d40af8155068607847b351e199b6221c65a519580f2056c91b50b9866a186a70ac6ad2015334e18883af119243bc2484a638c3e185c0678cd280bf031444a8b43112a2d445318895018a017c1964c3b8cae30ec71d486d88064ce202fcd870db61f143c5807d00be1f6c435886f10da228c45083d50d3e385440d859b0d3a2264317928f033a4e0c9b793469c2b1f6c451884925ee226443acab307c62b8202fc07d0cfa22649a6805f15c228fc8f0405fa32a3bf40338ae1147e017c174831115ea4ca48e58d9508c1017e31780bf250a1b6c3e2824510921e2c85c81f304be09a41a689b30ad616a434e8e1510ea44d424c8bdb2396017a9a6c78b0f8a01f444c88490cfa0a5418692f723c32d245708ab31972432c52c860d23c14bde14a81fd21732cec5838b49048a1adc022862f0c4e02fc3368b2509f230b4107826b07020ebc1d5805f94b228645a48b0725fe2bd453e90cb18264bdc335818d00bd298e44a80c51686031444a832d0f8a1e2c33e889916a2361c1228849162e42e458b8d87160e33bc46981db054e298a85cd34d160e2acc4698ed726b1298e1978d87048a298c58b90b926bb234c58350b98d5a4ab444f8a5916922c1c57088e911da42e45218bad1266249414c81eb06520f0a531ccbb25e62c1c58b92bd075e131453153598fce227c52c8b07162e4af426286ad188e2e044728977007a44629a6c8a5160e2c5c95e8ab3175a131419d861ea69323245f2533d807a14d2999cadf17f62bca998c8c9036e2f92997c17506b14c9e7ca89c78862271a27ec82b09fa1dba98fc23d06f9463e140918e86bb0d744465319812602542324f5b80223d6a98bd0ef09254c3641a83090886451c24a52f7917620b45b288f5170224ec17d90989e1f02b408f42c59e1e22ec16282cd04a14bb61d4850b0a0e483471492c4a5d30fc445252dd843220b404c52b78b221d22958c7db0e954a4e35c85a8a4c70fc451988a4a1971f9c8659198a39f00bc0168772a1731cbc9568a43116e063c04c876f005a16dc94988fe865b22541964f8f85e23e3a696c58f1141348e1fa8d2c865b03143e5878b1b0e2d0c1968d2300fa2cec68bc673187501f63c584b51a2e01f2691ca9916922d0c6c388911a452e561568b949a472c5c5a88b3b14b2286462088bd117220b47c192ad138e2bd46918b251a02196c67485fb031602b431e835f00f23e644ab8329087d348e3768d22938f34d485c432d969203145a191cf1b0e1f2c4488b5115321e2c19686db167619cc35b926323650cb619791db162e4ab45218f830db6286452c851f0cfa0cb457a89c718264a4c5928d2316754a4e374865b16ca2e046b7c6ad2525348e46485f11a4619c43ed8bb50e45271e58b8f831432296445b8d6f138e1ab432d9293a1262292196cb17255a290c7c18a1914b219f469a8d6f00a62e04609896d16ca4a4c374832d000e085427f8772a55b131c3f38748865b304c69a8a1914b2237c5c088e916ca3b44428818d111a118c1ee832d14fa029c334811ea527086c3b9836b0c76063447f4d6f962e286452c88b70ede271c75684c70d5635ba943c3a906ed498e9318626a39f22448e74165832605940dd520f8be219c439151cf96a203145a18ab315320e7450b907391322b827c6c9650991360e35b909e9a4719f43198d23103e271a691c8c90be219c437689090e2a1c8a4e3c8b90ede22ec2db818f11fd1c060738bec8d33039c091411181ce0dea062c8911132225490781110d3203144e383af040246dc3b1835506a2206402a81730b364d9c44c8895260a4aa42118700938f1a64062920f1122226444a936702222b849828423193a097c3b187db138e2d4243bd22d14e219ac57d40c5a41e224444c8699112a4a0c0889367075246dc3e680c5203646544658fdf250a4c142118bed06ee041c8eb9072818b044444888990d322254941878b26ce1f3428f83a926064c14954842317da0ddc073820f15c2) (ReplayFast.packedGroup 6 0x53c7d549b3802a004400989b2a9432a241d38a6ca16f1f8c85b4f4b9e9635eaa05d40b1635527e404887ea93b1ecc3bf5339a67229daa19c0112865436609981c1079142ce80490d92165526e0eb823a986b330455346fd91da23a446c86fd01e630d2a4cc13307910ab6156828ca92f411442a8853212e0bbaa4ac31b19d1524e11892408dfb23d446880f30df95246017802b05da2812a47c7ab0f5a2a2aa3cd06728f22d12833c7ad20cd5166a2c8b450f4a2c22a2cc79f28b152365bc81ff00cd0d8632083610ee507ae49181eaa9174c641778b8107b21182a44c3d917012f6e7be8bdb1eb536060158d80a90f124424b91b121de0af40b7841ea90b517c58294838f4a2d02505ca0b156551363de944ca903519458287ab169527de59c8b11160227dc58f547f861e21f2a3ec123144951ee40a8d56a04f28b48138a28a65b0c1c99654798f4e2a6a8c8c055232151de5a38c31169937ae5948a81156e37ac56751c38f86470a8aecf9b22ba299aa3ac7b5283151ce0fd8762a8e31424259546f956a1e7c557546d80861542a35c24523590b4e16989ca985f2c2c5948c2f168d44ee5698add22762b5aa34c2031de5519ea2f87990f361fcc7b48a8aa8cb1e543cc8b08a25713bc293912a9c1f0c2c7075463a8aa2adaa30c1f90eb9517e3c787991605505e8779416a8bb2d1c55b906f1539516ea148d850eb64fcca0f54598f562c0aa2bcb530f3e2d1aa2acae5232e2be2a29c5f310fd51463d287a71515513e1179240a89b08bc3c140e181c22b7a835c83d20d5512e28c942aa89350a4258942aa3d747ac50754478fb61d6c951544595c63054566544384721e0aa20cc9f002550fe57c842f159d50f62e585cf0efd0b6616c82d50f0150ee16d82df0f01377e6ef8b0ca87314dc3925437a85630845ce8780a86b0b944214035806a00dc3c25433802a004ca0754319e122c1aa17caaf06362b1aa16c7850efe0b8c421542b8f0a44943bf54298b9217143bf54278f0217343c25251a4a232043ec541da83a2a02a12c2bb0415508e00d8ea8a6df2b7456f8ae31d462b92180c30126dd50860b68498a83f50643ad859b00cd345e68b8b22a83b29ec53f8ea314f14b2e9658af2a837214423154198ec20aec3ad5361a6c22b22a0bc20306ad452e5588ab722962abaa0ac0cd0685504e50c8a59170550465088a511705503e01b80330ca950361068e4ca8172adc567831b156e2b3c5408385870a344aa04c307045a09ca3c8cb4d168e1cbc3c85407910a21ec16c8312a80b2c6c5408ab7168e500e54e800d1615500608191308f231e445d653ff860e09ca9fec0cd02494fee0ba80e4a2571a6432a4389889644aa1c1c38307122a0a662c38319894fe60ff875ca7ef0c9c46c537fa6fe2c529fac8071b794fce031806110314fc6030820316f14fbe3b1800b0eb9370e27d8dc2a7db03cc523442b88563e629f5c4fb0991140637e8500a7d310bc1c18f949a2f345c5905361a6c22b3a9f3cc8125354b2e9658af0a7cb06146da53e3a2262bba9f0c8c906121fcc41a887c9b23220c6c8887c9363004400a801313614e462d085f6884f109c8cb4c398bda30e296ec7e103d22eaa859d00921652ea63cc8ba8a03b19ac80e52c58f6234628e9c5fd23a52fd62028bf4a4c30d9c07a80f324c1400e3f09390982316ec6084fd58cd6400a7a5c0971e953ea63358fa89f8f02547e34e6b805e39aa32cc6591fa946ee38891baa3db0ea49624717812a1c5a8c2c17523d9451e10d91849b1b1e3c521479d8f3a363277bc32f1ded087639b821ca01f005480747138e26451a92bc79325b9279e04289e6a433142c90c4fb58f3e495a3d0c7a11f69453e464914ea67b0c2c99e52c3901a4b0a9a9c31d26a54f7e33692a0a4ab0eb492a518b8b4e462a637c39d18dd367e11c8d9ea6e723149b95145888e4512870c3a91909275e31290e0895f12bc4eb4055857a01529eec093012a119a10ec825043a1dc29edc0a51ecd4de69bc8ac8a7b3221470d85f2a7af13145694ddd9bba2c329eac201270d4f4e0fd90c4a7a3168c3ad4cd183f62e7a1c5c323071633429e7c88511061fe4423400d873600329bfd37f1625059e05c816701c54f364458b9706a54f2e2d3859f11094f264108b52a78f20845a2454b8026152a9e2d36b141d4f0e15982b506ad4e7e008939e999f076c6675371a6e20d42824d049151d4b1690692c4a78300640824e939d262b529dfc2b3057212529dec65b16314eee10187629ccf2ba47338aa2a7732c945c78a7ca76f080479253b595ea0e3456552b78b1a4ada9d9caaf0e5e2ac29d8c1fd270d4ebe2e685c9096602129d6c2b1051d1f5e3eb81d8a7570ebc7014c5194a22d1456e8af118a22b1a9d4d2711142229489b87dd07ba2bda807c0110026403c4ce5217875e485a9d3cae322262bda9d2cad51c66305455f51759efa0f8c8ba53a39636196c59453a194aa4bdc51e539f802600544ce539d8ee60d844464a0b94162a629cdcadf15ae2b4c9448cb0a73349b401d82faa72f06e4394539587c6351277ec0611df9479e8f38aea9437222c50d405f9122017a9c8c7df11d200841a08ed10e8e186a99cc6691621090e550839f14d5031616d81d7048501f615c82b504d5017e062805f00fa2cda02fc05f00fa4e42888c3350e99)) (q (ReplayFast.packedGroup 6 0x10f4076836a933b005400880130a96207400e8f5b04361e6c4448773006e44c427984fb13622ecc4f7481d903a152a4cbcc41105616dc3ba481d803a3d6c4d980150022004c952843513750236444831f06422364759808d11f1152e00a80110026278c2a5860d003a3d6c4ac91311b3a47b47be839d132e222440e899922ea07447bc927d1d4232e4843833f02a247424cbce6d13322076220837e8a9700440098015103a27bc301854a92ff19cc7b9481d9366004c00a801119fe503c336881c8dbb086c1c8879b0ee222241b4836503161cd43ba8ff5175203c40798f9911a240ec7ec44558d1a1614450401d8062447400a8013002244c46ce882500390df64bf859111d21abc15388aa829f180c36f8e631a9218f200ec013002a004445d814f137a00720a7c01500260044013895900624474a7d9129271209140a78bdb08a9053e018911d29f644a445d86dd134220b460988bd29fa0054009801112b2009c1be8fef071a54044cc832307ba41748688463078a23fc0a78b8f01e2222c19383251f3219021bed4fb225200c488e8015002600444ac8027226236741be838107563e547be4825884610bc77246dd8026005400880371b3a1eec5ef87828d270aac1374031806226da2a5d505132d082e40f87d880630054018820b0dba27ba018c20b13de20942a58311002a004c0088031273e1f0434989eb0cda33fa018c20b13de1bb452588250a96232401889b1048a53f400a801300222674336870d135227ac26285fd202e3df45ed93491a0e301a4cec20b13de0054009801119fd209610589ef002a004c00889bd17e650ca36ec0130022503a018c013002a004401b80312262367433886530db62edc4d086dd1a2a007236ec5f10f8a15521a7c6dd0f2a180c65884f911ee1b84412420b802a004c0088a1f04162784447834f1342211c4cd801d1f8634524cdc3110f8a36fa1a7c013002a004410589e1271639c2105ca1f0a3e004c00a8011006e00c46ce889d1476082c9c587bd0f06265c40f88b90db61ba4373834f10860c4446485f10ed2360c44285a509d50d3e00a80130022267401b8959004e36744d7899b003a403c698885310aa16242ec903316e9082e018834f062223242f887c504e609bc9e783af041528ee4d98a1f0f8628ec4d0889514961b7c45c8d15103e457c2a54a3b943e1f0c0098015002200dc6ce8784943f004c00a8011006e36744d895072716265c4489129143e1ba437392270026005400880371b3a28ec4cd89b2947711641229131002a004c008900f114628ec4f18c2300b645d251dd00f114600540098011133a007469881610f4a25640138d4116ca23d44b8893b14761abc02885d71fa528ee80788a3002a004c008899d29fa007469881610bf632d451d499b8f76266a51dc015002600444ce87a512b2009c00e900f1a82228c51d8f08943f00440098015006e22e440f8a1ea7171b7c30194fd00260054008803712b2009c6ce8bc3181222e486a84230316207c168938b0f062d947f787b717722672a83c9b129fa2684a828e211495541644a89b28d270054009801100623674139826f07020ebc1d681db1efa3fbc34989a888570da41b58327064a10aaa81c5eb1c71540644b89b2a9ff17c42a754fd8cae004c00a80111352198c67f89eea9f7223c4d954f98f6a1e0a4d7c015002600443cf89af0a9553de44a89969dcb0dfc4f14b9b8ce2143c329482581e62e6c3ba8773104a3b92a5ec59d0b461ca26ecc6c51bb148065dd80df224136466c894bd240153d632581a3285553cea1e942b034619428bdc0cb0c3145be1ea8de6a2db45ec3c24e8591160e7c19f403596c6145411887b7284e524c8b780351b5e45b4a00460b8e461cac0b881ba8c130c6c4468d6906ca182c3048e84a99f0ebc43651d38bfa379c4508617055205742c788e911be014c4838965134e474ca7980d10666533c44654f3800a029c39e84caa3a717f430b858f098a1fb22d9c005014a474c5df85b30abd53c636f8d14a97b17cc0328312a9130f6ca4451eb941e02dc8f5535b92fa4462885cabb22162b3a6e2cdc5297a2c32722ce4526b553be60a925906d553b67188b1ca9d743f430d94e9961613145a354e7958610bc5764dc5a97a3712830c4d50a12355483054e595f21a8c57454e39c8a3052647c2d9191d4186830949c9f5b022c1894823880a0f4a07fc0ff1f5a193a27bc21b09ee208c3ba54df8ca219340d194dea9c3068c8be4db39b664d6c45d54dfa2fa041431580190d9e139a03fc7df00fd537606686670c35536e1018066a9b3006ca6bc1d31d2d53564028d56a9a713cc27b8b66a9a3127427f512da25a2cfaa67d0530fd9533629c84e50a32188c7f054cba85215da90ac46108c60bac90a427184e609c4185820aa99330a45b194c788922e72a62c50909aa15426dec06717ee36f2a61c7c32311530699e8066a97f14142a754bd8bfa17ec58e54bb845e0c1413954b984b21e12a5bc50d0bbe1542921d0ef2486019aa5ac1f3045209c2927c509249d52ce6db8231224d52c61cf832101820d02a57c7b50eb5170e2e185cf0e5552b615d8066a9572ae48438a9ea953230c84f54a7875e4622a52c18102fe0d9aa51caeb0cb62ba27d5c89116a1152e00a854a97b744c46ce8bda82fb1edc7b4414f82fa) (ReplayFast.packedGroup 6 0x138c03344eb81be1b2431543478cae02dc91e8e3b068e02040fd93d30ec2138c275877f0f02145c11b822b046a00442fa83b50dea4b7c0db86250e4913ae72684191086173432643478036136c40142e194fe19a458c40b7a672373c7e986570ca2193436d81a30dda1bcc05b80111892041205bc87721361ef46e786571fa61944080864d0346006405b903b1bae005c1a386510202010c32681a3003202dc81d80171fb64f141ab83b5040e019415984eb0a9e17042fb870f0e22004424a82e105ca1e221a3c0430c9a19440d18fdb0db64f141da834725be0fec204933f240e1e2411d8f2301161f642ca84af0a9d426e32b8fd31b9e41b6a79864ca0771ee48014dd79b9e195c7e9865110ee19340d18dd71fb71ed48014dd79bae373c32b8fd30ca219340d188771fb61ef48014fdb8202005c1da91ea9baf005c6e786571fa6194432681a310ee3f6c02190030f6a403c81d85a51bad40ee05b92dea01f0aec1035003a87a50aa7edc017075e038c7ed88131fdf1edc8c44fdb9b9e195c7e986510c9a068c903877f0f121ef411789611c753f4e6e7850f10ed20064008b2c9f8708ac0ec426784ce52e27dac83b107a00427b9c3af06a53d6e3bf825f0f113b962228010990b1b7c5944803a45e1dfc9d7942c84b3099c24c40e3881a020c1d787db1152038c642835101b202dc4018bbb243e224c7728f5b1ee6124418282591efb1e04a1388429ee7065c98494369eb712642498259215a1e02071c40d075e0d4c454840d0106038c0b6888f1eb62f943db88169eb710341d7888f06a646240718817270a2f92772c20103b61e2c3de8b430ea22c1c2628b169ce72b341c98a7e9b131954327850f0cf520063cf8b328b4306946c44083875e02142d2859b0b42169c9428083100210341a881f3010251c42598627008a144c9178e732976004443288c7036e45442494e73875e10341a882670cf22244463849108462c946048b30810702142d285a7250a35541d78083045607cc0ec8bb90faa204a5dcc7bb062209b2041c08307f60f5404285a51aaa169c2cd83af010251c42598e730c4e144c917834d0cae01146ea8bb90f7641b25dcc7db102622545dc4dd5a41a47f25dcc8a314c228845a98b47159e2cd459492bb21362ee2041c0850b4a35542d3859b075e0d4c1a880dd03b607cc04094710966375431384ef0a2648bc3bd87770f76099c32b88130cf2225c44a87d51dca00440db848f084611240414ee585ce451421180839dca304c0168f7d010630248cd8e31165a221c7da4083948a2ca47ad8ad6810302040414dd5810a16946aa83af0b3651c42d3862706a603741a881f3096648bc02294bb0a2600446ea8679036e3dca718cc091c6219027beca5d168a2ccc5668a1d17722c9a7b9c813112e52cc44a87d10f02083c12c848f08463b967728f729bab4cc433c4085875e395c8778dd48107021404180109ee728145228b2915ae2c9c7adca2b16393b966048e3115860db456c4ea19142466c5944e73875e0d4c90b80550b4a18ba6c1c83100ca1fdc43f8595112e360c3ec4e718fee17bc43d4d9da362111424a4d839e4625ea6a4c1612005341e11887bb12f520e641c8837002133fe39487270be219da664c9610ca930764638ba109252ee66d486030dbe302486a895917722d924d6c50d1c9120be3d38b6511c22e044d687e7219620bc45085891af530465398a8f15fa2c340068b2097b72c4c3cf8b18971f2b5c1918ac096eb189c31584dd1497037c0334a3b8ce63d32095c9b302562bdc51c89f915ea223c44a8af914562bb2095d0151092473455d8a3913f2227457a889715a23914191812b0eca20c4a71820f0f021eec544821721a226aa50fcaf30f362a224d9c9b315a127be6a186371d3126c64d88aec93d72fbc74c49e78a36311400c923493c71efc8b849e19fb606624ded385037526ee06f8198936f20146a849af83a608ea095caf915e647344d88aed135e2bc48658d8d025639144d9c89715e904ae57981dd157628e44fc8af5117a225c3728ad111ea2d9419194e3147e23a449a821f07ce04ac7b349b1912a2bd24d7cabb15ea225c4478ad11c8a2be41918bcf15ee4a947bc87f31512354455149a983c2000c010833d02ba39ca4d0d493006a08c45b18b9d03420dea4ccc02b005a291c4f8495991720b4445e494b8f8630f240ec5fd0dbe307201bce0d1581009e4268466803b16943134015898a29ba009d1330ee100460088d9d00260054898802713422074a80801d1eb600540098011133200dc21181d1086a3df44f389e2904b0d0419e815d0552252a40ec81d103e445a40ec8251175009e00a8013002244c46ce802713c6332401b454b8076489201bc0150022004c4d9803713de3024a7b4037917a1b6ca194027803a3d6c2a5911d07461e6c0098015002200dc4ac80272262086c21791a906d641ec444832718b6265c45d87730db618ec0c6882d13de2d9432988d509e626c433889b68a97004400a80130a9653ec4f0454b803a3d6c00a80130022152c4f59501133220749c691ed13c5267610d8996903b3df4691801d1eb60e7400a801300222564013899922ea07447bc88bb182222f22a5c01d1eb61e6c00a801300222564013854b0722086c4cb881d11120c9c1928d11105a26a44ce88d911f2)))) (q (q (q (ReplayFast.packedGroup 6 0x30dc4028ba11dde22d40ff8c98aa6b1ab48bd5533817e02f2696c6ab1a5a4ad28cad1951707432c6c68b82aa631f841f481e91e4e2dda6d3c4331b4d54be414843111754c9636d864b264954b63db94c90841474e8e990fcaa570c840638340aa53221c4458eda897b3cac3a5874903c212f2a93cac70f3e2b32a92ce470b29548e0fa8fc2aa4319bc8b8551f89aa51c2a7ec1b70e51538e05f80b721f93da60418f68a953143c3388346a8cf53f48a65465806604e405e5215875a52ca6e4c5f50b7e37226ebc4ef1ba509ee336851517b23a3432686c51bad02e633692150de61bd400883010c4e18ac2719129017246c4033827b07a50c0636291770e0e1c2418052158cda1934327851701764dac8a6862b00221b148bb827b23620f4a1d0c3a1242918261c38608869f197c1a7506180364182009c72f00254b761ad94e2a05b1994816478da8ce51920a4c78d25b9037636394a881030374040413f827e020209cc1390101050e0a180808203040404040b981720202050c0a10101006600c8148802f005c0a44105802e0412083c017020d042600b8108aa3b2a749628b0aaa3729c453a8de71501545e54886a315194bbe5408a9d203a2c2a80bc669202d48860fa826b04da1f0c02240db8ff6488458d80db0cd22a0206dc7fb169a488444a8b3516361fcc5a987950fb6036c2c393c910a5036e3fd87f3169a036c57c88951c8e05343ed8b530f2a2cd45308a2127924a7c0ee951710a940b62fe902ca4431fec97792212a3319b459f5221a5de036c72387fd0ff61fcc71684e1119a2cfc455c6c91fc205b491040dba5de1fec5a68e470fe622aca8c86c90cda3f842758bd901b6020444b929f25c24aec21183ad14bd54663fd8b3e91571fec59f87fb0fe62d3494f87f30ff64f2444a8e4703722c6c5a98795166a2984510814d0fb6108c54086691a2a1b94371885310aa0ba48198b650b0e2e04179829f05422a74a8c8ab7073e22aaa8cc3af29f5161e2fe86a10b0e185a977c7fb1652225459a8b4d0fe653c45a940f581ea34028d3c8b9234e4bbaa8bc43305dd54560dc8f16aa2753cc54f41d983f607627e4c4991f92124a9f1d3e315b5544683592489c5338a452f808082830504040550fa7a603641a9550da412228aa85c64f0caa19c428d550996523f1458d55078bf6196c5e15249802220ec641460f910e22843078748980301845fb81ff1801491e2d38493092205c415b8066a28f49249234fc985ae47927d2c3910dba451c7d280f5110e22247e481911bf223e2a82c7b701c63da2a80c08302f953f628a80fea45f38a491751f7a41611243c2900306ea47daa7dc40b091d48be917864b1b5d3a5e0d2943684e33a5c13854f790721e0aa79c42f1545271624c8491032e2712a6fc5150efd53760b982b9069a105a965d2cb15f152ee3f2903ca443488439354b9817e4eda5dbc22b176d50ce53284c529b9508e3658ba0a843193432894df034645f4316540f898a2c129facd87111932c65458a8f19622a5a608cc1115514f3e0448087108d03f6576842915b102f605e8080806703f401953af85c60b5443e539f946a27d403c53978f7e4fd240dc5a70576320440a881a890721fc241887a9eb33d6454143398672186a8a9c8b322a632629c7c737111a07243b94015802a29c266bc6c719ad45b68b6877ea7171034998c8c71169334600d8cd0a50b10345dd886f28420d4a933c2b3062548d64618c99280e22d42f78e4e81b3036404048119022319a90bcca1280d483629b9266862b124c24c82d7062947e611887bb224e36da8f7c7bb23db0eaca5951d18756449c8fe4e9780363a5a257c8f51276296a06ac123024a028c06a42d390f621f42f484af05a61f628e1d4270f0a3a5c9649422906b20cc41a8010a37b04641a08021068a0c841f58ff89e67005c6728f330b9a210a6a4c669019a0e7c3f091bd0c36311c4458d48a37b03341cf80210e8e52c41a281611ff1466e0cb819506fd45d63978733044912f646a84bd1701389641d8e24a2bf0eb4615515185ee1e8c12851338112022c229513196122c2c5818ea3160944a606d8080870b0c6c1c2511da71e2d3288bd1d7092d06f69c281bca21b17f433390fd0c2e32d406580c3221943fe86588a3114a36343f491bca15b20b421b88baa1372b146a18adaa07723249cb4fed912a04a43ec4eb58e6a3ad2349c46d23f113a627091c283e307c434984e89fb714247e9c4d30a993bce53f8663164d349637a90fe900728f44fe8b0915fe2c2c5158ad28bef14541a3c64d0de603fa13fc06504fe431c1e940ff8ca253d4326409d816e195c04e85830f664fc4033923d09d638ea04ec0b70cae0d1c3da87b71c76288c275875300ca080c2fb8895112e3bcc26d880301ba349407f8355076a052c04e480381020a044014753a2ee47ba2fbc5f7016e0d1c3da8a231c76019410187630016136c3a991210ae6226a3a9c065016e38ec32b80dd0c4a020440181d704f21d4c28b85f50022393637a864f1877065439247538c9a10643c445f78cae02dc1a387b514461d4c3aa85f70c4e30ec06e918b0b4e0ac44018081245e12cc3268dd78b8e15e2401c1d9046e1dec3288fed0c990d1e05b8657247a38ec51184eb0b2a391c2fb80dd068d17de3159191231516563ae875b0406) (ReplayFast.packedGroup 6 0x2a648ed87b11b4e263c03582eb0862119493188bb1f1e0b3c12a803b170d263e3858da718f6263c974956698f71f9c5a1498f9b4e197c2c8870b2ace056c0af8c8914f91c2e3d8865f09ea307cab785328a8309c463d419d8a820674385810306fe08c454c877b09de09c4086810306fe083c1bc83811c6a1f6c53e87b10cd600ec12a90510a651c2e385819d0a82145c277810d1c6a367c008837f06ee0b04073956d07021e2c3dd8a7d153219ac01d901d0a66048c7b6858b183e263a385c19d0a82145c277810d1c6a1c2c6cf801106fe0ddc16080e72ada0e043c587bb14fa2a64335803b203a14cc60988bd0246162c936898f82ae559a385c5410a2a0674081837f04622a646d780a1021a22f436d870b028602f405f898f16751c2e0ce810306fe08c454c810d06f20e04609820f02f636445f68a7d0e162aca6c8caf525e6498c44f85912ae106762a085171c6a108c9058af51d3a0044226819d0f762a648ed8db705d64bcc44f8460833b1504905889d0a2e3a74008819d034a040c211851504e2043428f8e35288608c411b8a99014202f405f898f119e36424c7c1030c9e195c0bd863306b619b453e8b17203a03ec48690fd182622f44c786eaa88709c43c04e9d8a82482c2118271058208e422587811b6f38d43dd91db15ea498c9798c13113e1644a0d95668a8309c459d85410caa3e9c64bc6f30dea00422a0ce3504e226b454c810d1676476c6738a7d0cd61ec42a08af50076039c081810102461e247d3820f12c2004412a92d92186117c58b856f1bce2cc24d6c7bb04621e0a2a0c27119ce043471a854101ce040453e94df062e1e243c58a9923b6083c1b98375007619ac12a812305d206a424b88c91675150671a87db0caa19442a08b3a8e174b140f38b428a831bd4379870b268a0042138ce35107209c4592810316761bd432a8e35107209c45928103192d09c671a8633107205ec40f810d0a3e1d945a187e90f4a286452c88bb1c1a22e42118b310dce2264570843711f224b42a093290f7608c48fe83ad008a09c22a0c43702f60d6c71a88491532476cabf84590e2e29f420dc03b1d39043671a8b07021a0c1e41b89ac821b2c1c0868a7d1c6a14243dc877f0a822c9440f942b08360c1c7068043166222ec59d84230ed225fc25a8b1711323e14ac08bed1565043671a8b070f7204346db8839288600426dbcdb71566538c18391db15322d0c50b8ae0a9c738d43dc8541164a22643bf8b31103e38326dbce350f72339420d8db7075256040a18899166202f404094e3162d56060bd8541164a0c1c8ed8a992aff4bcc2c8889f15ea2b8462a84290dce498cab8c46105d6559a6dbce3508360de421188bb103e3922086cb07167629f408686db09de106c2a08b250cc622f431e84230c060dfc59882390de20042086ce350be20c1c53e84ef0836150459291db0f721f6c6db887b10fe23241748af5021a2c5c3399571084636bc1bc837f076e08e404093c3062555c66048465166206a435b8724821b198c2fd86411f8a54d407786e71a5a559c218846508c2043444f86189b6f106c64bc81f0efa38641bf441b8a822c9420d84ef0a1a142453e80e70cc6190432186db167638d42f887b90bf6180c58b8b310ce61adc392819528824dac7a7441b8a820c1c6db804301ce2c9471a87b9167625fc3b48dcf162e106c25a92b521aa1a7c64b8b309b6f38d441c8e488a8338d43dc850f19ca150408195708a83143c328867116750c1e183923116490c1e71a8c7b113a207c3ed830702f615041d68af507562acc53e86631ac6164445d88b9084610c43738cbd2ace039c6654c7b862e38d2183c541075a08c48ce87b9002220e4183887f10fa17c44674541846246743dc8db718f60684008883905ae5024a26854110fd55f650c8a5916922b8485688feaaf72cc459d95798cda2c5c35185fd0c2e13145a15483a8be520aabbc87d1c36211aabac30f22ed55be01d8a7c9b27232441c8d932add55ce44c8b30899b050c266889aaae320e4a6f8100aadf20e4008830910f955b628a8517020651040804bb983e62ee2ab5c59f0be555a641c887eaacf2d0c3f49412a64323242f493210dde24242b39566a527232494989092acf019c38a903aaacb1fa452c8b8316913d0e3748f42aac7111c2248010a3b7476c54c5561919243bc249849103720c3c033555f8f72179c43d419b87f62fd41d4844118560ddc0cd83d305b6075c1568c4c8337557c0cd8016aabf02ec0cd8018aabb19b428b864ca1eb23a403f81e90ea131062d184e69057310441590f4a32b36348ca555b83ba43faaacd12706ed48de02885910b1212f47749236aaaf13143d28665110e1d3446981e703d2078476888e311d216442c5861f0a6a033401e555590a206c296bcaa1157244e496b555383c21d32aa8c65f15ad553e1c3831b21a12f1e4158bc681371b9404d554d872629aa83bc74120ed552e2ec885aaa93062c45e5547884600d2aa2c6db1ae9550e0d08106aa83367c1bf553f83a60812950c0c30c352e3628792a08ed72e344448d108beb039c32245c191121dac1b4448d8bea02242e0848caa7b0784a948ec4aa774adc73255398cb62b5a5eec5bb058e23d2018c3110be21f144cd88850fea20144068bbb17ba40ec0dc85cf1dfe12541728030aa6f)) (q (ReplayFast.packedGroup 6 0x13d44158e35119231ec3ed888510fa55dc2f7881f05820b9445c88bb1a22063c56595671d3a2acc1d4956088e738d446484f50fb60c4423981b7037212a43048b0728be15ea304c5f122a915ee2118e350622232427a800b1b0e1f6c28f8045239e22ec45e881f16862964882929b00be17bc2f48b3100ce004461086e508864cf443a955a895311cc0db8e350622232427a800b1b0e12a42f785f10bd2334c583804500222acca4191cf105629645a1857b07aa0fd42489565075a553c565457b8016361c27a882b239e38d4304805f166243fc2bd90368c130c443ed93af04de09cc0ed83ad13822b2a2bdc4f521fe10f421c8acb15c20eb41c445598d5237ea27ac00b169112a671a831114fa23240058c7b0fb64a6c442881f00be1f1445c8b31160e1b8c70686e50cd622ec592957b0e461a7c45283d509220eb41d78acb156610ec1fa956688e738d418888c908e6125424b8c0707aa0e041d68ab3159608fc86d8728847f29f41ea831b195631ec71a85ef23622b8421a8f79114a270419f82a702be08fa239c4231c6a0c4453e88c90016361c3ed88bd1176304c40f8b43220a4a6c02f85e9143229645a48b312ac61b94565955b0c120f545f28ab2821b24248bb40f78bfa1a8c63d88b9117a25645df8687030e16d425495668017002c57a80f715960e3497f926302190bae17d8464821b002c07b92ff18f6304c086806900d6559a086c00b01ee4bfc57a8acb071a0bac65b810c85d7002c07b92ff1176207c71a8473160e3cd4089cb250cc629f2086cc7b1c6a21240058af5170225dc25d891911d2262c48880f71596316c36d92ff182622ec59d838d021a01d40389081059e0b1c4458323064e0c945a18a2f08c21194468813101ce227c0d7811301e22c943758b9b0d1a2c1c24f81d78f4a14d2086c0f71596002c57a8c5b0db64bfc6098b3b071a1d9463d8e351092559c6d38851031a43445928465145e0c9c192810d16d62c1a086c02d11d22e0449488d112ee089425d87b1049614cc24e853480172cec0eb810d001603dc1758aca88e719ac53e42eb836e38d4464881f02f631ec3ed8b71117222ec57086db087609c4394872b110a1a7c32b830f114a45dc38a8b17166243f4371815d2acd09c60db88c910d217bc6ce41d7821a05ec043800b01ee2b2c3b28e3510921f6c59d88c9220a21ec43e8a9923b617c45a185ef061e2c1c3d280671432296423989ab084610d457091b102760f4c14681d70f010676565839314f904360058e350fb6364c59d400b9c6a1f6c086819d001609c436d82eb1072004427a8b3a85d7296407b8acb0f1638d43dc87bb1532476c0ce84730eca21240bd82eb086a41ca138c0f7159606746a19072833b09c40868559002205ec5988e350f762a643dc8b0718f6256445c84a9033a559a254c0470d5222940a9868b0d1212a42da855f14323cba138c10d0ab200440bd8b3104e21e2c71a87bb1532476c3dc8b0701ee2b2c63d86db0dc62cec46481b708e6559c35488a507aa05640ae849510f21cac53e8657191111ce21d84731175156659d8e350b562cc43dc8b0701ee2b2c63d88c90af6256445e843d2ace1aa445281530d161a242ac860321862c922bdce350bd2022459880f70db61b7c5928d59218615ec2cc87230cae55e24a9c5fd0e17131486b44f58bd24c842e2929284e31e2c71a87bb1532476c3dc810d04e2111441c8011084622f427a88bb01ee2b2c3b2884914b211cc17544f581ee2b2c71a87db1b521b945928b311676145c9904473960e085c1638b8684e3108c71a87bb1532476c08680f715961d944248ae1143229641388c15042e26aa138c17b08ad043671a87bb23b603dc565876518f62124160810d0846110c6098ae106464344ab3804705d5043671a8309010e022c07b8acb0fb604345928271087a553c59d88bd156623249a286db0dca17bc6ac8b3121de15dc24a88990e421c740dc847284e309c459d42eb943226aa138c10d164a38d43dd91db06120b0404387b9160e2a6407b8acb18f61f6c46493450bde09c4ab3814d1bea019c5598409092a06a438887210e3a29f48bf866b007618ac09280cb162d09c671a87bb0f722c1c54c80f71596304c13884350dc641cc598410d9c6a1eec8ed830905821ee45838a9901ee2b2c63d87db167636a49a285ef021a1c2cab34271917206767d48a7c821b38d459d88c90cbe05346fa80671566102424a81a914fa03c47b740f79c6a1f6c0868271033a2c94175865f167603dc0bd86e9117a3d0c0c586030c862cc427793211f4e004207bc98f1c6a0434138819d05d60c5c54c8459164a0d6c63d865f1b6e2acc82880f71aee559a07bc4f50dce304c07b81d1087e24344a950518f62197c63d803b1d3a559c27a8c1f0a653a761fa80c9114a056c6454db79c6a0434138819d05d60c5c54c91db164a1ec44c7845918f621241d4870b2ace013453e803b1b6e076c7298253005a1c5a380c4230e0243524c7ce35021a09c40ce82eb062e476c54c8b250cbe263c3d882c503b635dc55983a914fa36de32f803b06a20d541ea80bf114a36460ad81249aef0fd4452815b02be322c53e4b87aade09524c7cb250f62197c4ac806b08b231ec71a884916861fa45c0891912ee06c425d8a7d007635da175c19d164a043463d8af50a82) (ReplayFast.packedGroup 6 0xc746558a24a1ff2944a968a54a0cb1cfc83250db89c219cc3164f0d8f6214c2250c4a11e19435e864861c80bf1ecc02f50a18f76017a082cd751782068c0824501854a4db4474805d12ce03ac28086409eeb19bc7ef862d1c5a010c04080670a0e3dd240cc75b28322062839c8b52142037c5fb505d8e66428a828c15902ba0492805c2b902e6019a7ffc6a3162d3f4e1a580d91c8e1d727d4c5eb1f1f137c2ab4f758b3e153a7b7cbe31e5f0c4c0328fec9d3b17bc74e4f21836e367274ec6c5033138e64be85d896cf03bc0758b66899725742654e35886606ac9154dfba7922d326dbd563238a00426bbc4bf0e99347e1f98fff1e4d3446379801098f710347e48350939f0d5410189cf06a531a6069800327b531763de8c2897c750ec8a4887e8ab73374209855a97a7407462e92c48ab73374101855b06ad280e26d87628ab7337410186d117ee18943b1442b80ca203c88a438395060e2c5588a9f14ce2a8c1c18a03154210ac44c8aaa88572a8c10d8a2d0ab62aa433180f10c061904175842a8ab72a8c2ad86db18b5156e2ad80e70f36086ca79836511122f4c3b9455b843653cc1b5438b94ce2a7c5518383150628b44f68f7b07162adc3d78aa92a2646a482e8c5b0136304c9318f8f0db62ab45f180e706ce0dac4458327042e23bc5b289151702235409886a70ab61a325f1ca2d13da2e6c55284f517c62a9a4bfc20f1c491ebe33180f121a90e2e5338aa3153e1ebc554838b1a211ebe551897f156a2a0c3d68f7b14ce2a7c1c18a2d13da544c63d91a9103e20a44138aad117a026c36d8079124e31a4552803b0f5e484468181ef041e1cec3e7878098d3143c5cd91090f1125fe7bd804314ce2a7c5518383150631ec5568c690cd619a45528aa70a1e1ee44bf4c69953e207c5519513109228b44f68c1301363cd4552803b0f62347c10782cf18d2489268fd2dd1a23224c5504c7baa2622ea619c1ff04dd09f613e87d8971b28dc6a5935090eb1aa447647a380ce45dc391859d0c4d1c5617293108dc31f74889463f836e004227ac6a3221912be55a84af155e1f7445183e7186628fc8a58a2d13da401427a863f171a28ac555463f95062a9430687a30fba28b44f68a2b15563d7c9ef858d0bae13bc3a8885b049a14ba27acab5155e1f7455388bf1ef512be55787dd145a27b4802866d0ce22a9c5528a6711a642cc7c880c320a50bae30186e101de18fa11fc6a323a502b607b8af509ea002c6c380ad0f16017c4158b31013641e443a40ad815a2c1c71a8b3b0be203dc57a84f50016361c3ed823f23b64694175882b10ea10cc42888bb08ca207c79042eb81ee2bd41f888a50d522cc4175842920e508fe07b8af50e2a08fa175c0f715ea472c931423f89ea08fc12284f501ee2bd43f5800b1b0e31ec71a8849239e20ac17584332ace29f4026804707e206b425742eb89ea03dc57a87eb18f638d4424931924c632dc5c09567127a21441754b878a0e3f4a4c5c31f03d924a637992388c131bd47ba45618b9a211a056c0ad14f912a644f8616815b03dc57a80ad08662d0c3f483a524c612a2056c4f501ee2bd43f5851f0016520c6c38bc7239e02b43198c7b2ace011c1f888a50d5223fc494898b14f902b6304851f0016520c07b8af509ea361c63d8b250cbe13e4734888d1e824bdc9c7867f1686369c47b8def16ca02b44a788d50ac212e4255467f8ee60b3c3b746098c1219fa4c7c433283519fe28f800b290603dc57a84f51b0e38d44248b250cbe13e4302860725ee473c5b98773059e2d0c5e38da70fd23acc5c188f9244a0fc447388a5007a0e948ca46098c12227c31989290cfe2b8407b8af50a3e002ca4193dd1b0e13d48e78bc720ba4d04214941b2af919fe28f800b2906182427a8d87178e55cc07b8af518f61aa433f8959117a10ccab3498b8cd603dc57a889f0a3e002ca4193dd1b0e13d48e78e3510922f1c5a188bd0fd210cc2549195035a057c644492981ee472a38ac3a514f9182645280f715ea0aa41f88a7d095313d428f800b2906361c07b8af5074a2f1c8e7866b18f638d44248a5916862e045c18d8d127a10cc0d588bd27321192239c0630bde168c0cc40f781ee2cea11fc78f168503de3ed8e350016232411f85f10af6010c23986db1172207c94d887b12120c2402f8b3101ee2c5c8bb86730e5a4d540dc801100ce172c71c423f9c6a2c1c254831108e61b6c58388bd084622e440f84a91c6a23243ed929b0bde1c446698495092e2acc1c083ad047e2b2a2bdc8c906221822239ce351192116427a800b1b0e1f6c2398a99234a473c41584a9160e17c42bd830f1212221440f805f117222ec3b88d111662262c10c8875008e1aa480589548af738d423984a9160e17c400591a51b0e13d44158a7d11921f6c2bd8b170cd21c5443a898b117203dc494498b8fb6063c37288bb12532cc440f805f10f521d60058d8709ea473cab28b428e2b38d42bd8b17029a019c06595350bf643f45928b310ce24e022bdd177213d12a600591a523b6361c27a882b239e2a6453e8e351192116463d87db0a3e19ac01d87cb09520ba418783091ca609540df821b043215ec43d881f117222ec5b9876f031e559c02394d311fe25541958d1e8af70a9c2e985ef0bd23bc403380110e8e05340bd9410895329f4335800b1b0e))) (q (q (ReplayFast.packedGroup 6 0x198c512453593ba1ed451e87b30f1637b4516839d0a6a28f404a80910cae197c5228a4d0c9a194437a92070f12083c12a4ded8f6a28f43d9878b18d2027429aca5d012a024404b8f130a6a076c25a8c430ec535fe3c4920706f5277627787b5147a1ecc3c589dd18d30e9c5124c4d8122025c29949dd94ba0254048809710b63c4c29787db1e1524de5048e0d140923ae81982f891bb228c5d5860f07ce0f9482e936c89ff3fd410a8c2d0b7213fa43ac1b70e3a1a0e41a929a8b930ebc62643e387c61aa435388f087c7229445083f10fce23c2185c30b00cd0d0e0339177182d0b4e3648b78853b12d431441cf8ce63e2a059c0b307c6017c452832f1cc20d0c2e440b387c6017c4528245016637c40c3c39f073229b2059c05f210e0f8c452859101520a9c475831d11be3b3448a888d030e10e421489f905a602cc00190d8830f0f8c45280a924de49f40e08683016504ce6cf8780816702a484382a707c622942c888eb11e224e446f8915063a3d9c059813300ea061c915405f85920f8c18e805f143a29fc77b82d31956073a02fc05f1bda091414e8875141a0b4a43ac3e3113a2294896860d039e29d214ec05f1bda421c3ed80a903b642843ae9154839f421c1f188a50b2202a415388eb063a0e7c7b0405f853a017c1f1889d077222941a181cf0b9337c42e441cf91920cbc1c08f9b039e3d622e4c31d11d602a41f188a5210e1644766888d054e23c449c833f0c223d7c169868300023d9a1a1c0a9210e0a9c1f188a50b220b244758342853b02a416488eb07c6421c4528591054e0a741a1d395073a37c4831429d853a279453282d3214229d2169c0a9210e0a9c1f188a50b2223ac8278874853b02a484382a707c622942c888eb063a0e7c6558df706863d7c4768073209d017e14e85ab01520b2447583e3210e22942c882a700be0b4c306834313ca29d4354906311da079c82743438152421c15383e3114a16443c588eb063a0e7c6fb8f5f1eee10e40e88e81086e3b348e789e90f763aea169c0a9210e0a9c1f188a50b2223ac44e831d2a360e7c6558df714022c3c7408f7680bf017c886429d8bd2022446480a903b60f8c1dc9087114a1f6c34f8e1b10f60c4418788330b9e17242e680ad20760a743af806709b2137c71182d30d3a401c05d865485a702a484382a707c622942c888eb113a0c74a8d9517073e32ac0e88df71ef23d7a14ec5e911920a7470d875f061e138c8bb903b00cd0a76404881522ee40ea0e7c3112ac6125c8ca81b70af60044093c045281102a618e83e306860b244759087114a16440af80a90e76418c18e83e3024e5054306889d14fa2254a8d4127863a0f8c1a19087053a0f2405281271f12061c05488a502be1f6c49b80bf1afe0cbc1ce8cc1073e3d640698901122204cc33e8f9b14e21f041dc875d0eb607d426d80bd006629dc53e8a6d106a232416940a9863a0f8c1a188a502be35fc0e78611015223741cf80d291bb0f8c45290870b2223ac18e8901120e244446f829d1f120f2421c86830265073e1f18d7f073e0c744469087015a0f8c1a188a502be164449b8d7f059223ac19789dd1422418c1ce931d053a3e247ac8d0707922d0405287370e6a236c46e8915120e24e40e78de701a527761f188a502be421c2c888eb063a3b5c76288df11e22454483893918d23d9c35189dc926f0b241f18d7f073e29fa164c8eb07c60c7484388a52182164491c860d126e1aa41648d7f0686237c47889071272474a164c93707c6212486088a5210e164447586a911e224e41648683124e0c744468ef720c948e691c89379092421c3ee90c107c6229492e8ef7252605549a982c9038243dc49b5293a10e1f741f188a50b224304475831d11be23c47668915124e24e444681ed059202cc0e0937a93bb348c1f188a5210e0c7430880c7111a04cc0c389dca4bb0f8c45290870b224304475831d1afe0d0c1cf815f11be23c448a8907127231a430880c7111a27740e7c4370872073ca4c49dda4de49f44ee81cea4730f8c42488a5210e164486088eb063a379c3548a0111be23c4476890712723bdc8278d7f0686474e1cf8c68a09f0f8c45286a9210e1644475831d209e474a915c29924dd47fe6f38b1885930f8c18e83c526a60b2414c51d39d9a22328cac49124ba521a88ac7c12209413e3418ec703824d4a766c2a723fe419250bd43d1d2d277603a8132873729c44ee839b151927761f1831d067e2ebc1978a171d9a4cda475c3e3063a413c05f804b008e01ac036804900d223aca08834303c2277484388a5015a1cfc446889514921a0c76389371ecd413e88a904ea2133cf452e504fa32a2924526804b008e01ac036804900d223aca08910914820c745d791d3111a180c8278a44a3a71cfc84351a98f7644128cac8eb22ab421c886c8950159413e8278fe091d7421c8848a410fb632e434f8a4d221a23ac1cc9155147123ae8848a4107c60c745d7833f11d6076c05f84b509c21d747f08a3d0f16291432f890aa2ab297404a806d00d601a40258047012e01241ce8387145228c44a58a3d0f5654b475d914990422162886d10d222b0e7c512510da21229046ab8a3d012201b403580690096011c02483e3063a2ebc19f88eb03b602fc25a84e309b61d747778fe1262a3aec5228a2909f2197c786510987c6) (ReplayFast.packedGroup 6 0x1f746018a50973b1f0c5e440318af600c44058ba0949314d451249dd812a025c3cc914892c3082498c468390421e5442c4535841a28c4104809101262eca106c20d147214d41048683146a28b4711869991262982341c20d147214d4516820907ae4f72106ca4d0d32083429a8a2d041202440498a250d06049405f80cd21b62902341c6990d062914106811b14520eb451e804512c229541188b6324a613bc52e8c69189925863cc84f918991a664ee8683949a046c51483ad1ec229843418699041202440498c1906f11a6608d8a29075a3d8453086990d0714d4516844100be28d2106c11b14520eb4526820d0d06277434cc11b14520de41bb8a5f144a040c11689610cd24b645204683841a0124025806900d601b40239411149a14d451684230882558c51a86831d761cbc5e78a5d0bd202cc7368a610d321bcc3778a450c06292234cc8c90cae1c8c6f68a248d070124025806900d601b40239411023628a490e8a5d0d323d84530420d8092012c034806b00da011ca088a4d0412046c5148091012608343418a551832487a341c535145a110451a80b314c2231c211811b14520eb43b2878f179e2974188868310162eec5d08e1e8d07558c2f4811b14520c44224857b25364c6c51e93a1173a075c326866d14810836024804b00d201ac03680472822046c51483ad0a6a28b45e28a61041a1a0c4648a5c978b08247c9811b14520eb40488093205e28945d081230bde202c0738bc51fa11a0e024804b00d201ac03680472822046c514820d00be297451a83110922125c1ea91b1036e228c2f787db0d0602b260cc0e728f91a6604a809718d23cf2318c3ab046247f43de91268a6b14d452641d78122025c26281d68a6b289460c811b1452082404880930a6a294431893b68a6b289460c82090122024c34c8a251832046c51483ab04120244036806b00d2012c04980470092308c75d8125017e0d4c1048c190f1e046c51483ab07aa3c2c52e8f770a69351e1d594c29833046c51482090cae2894334866b0cc629345208a3d148a1824494801123e2108cab19319147108363cf820c841329341048c1898ff351c45d420984120e0404a8097144a0e7c1d28a2d147231fc7bb8a5d18d221627fac80f27153dde63f811b14523fd4530904f1eed416e41b8dd4a09f232418888bb0846301cab08491036e0f5441a88a301ee409e3e08c369eef232408d8a291fea29841888c7f1176108cab084910bde0f5461f888098ff046c514881f1eee2974188899b147a011463f878b0f32329452a4c7f823628a47bb8a5d103e266c51e809100da01ac034804b008e025c024890b0a6612d427789ad274229647019411098a29043368c7f01093fd64648311191610340fe8ce1193206e45dd938a9eef31a47bb4f9394ba31a48228f77903e046c5148091012e208452a82310f1230a427787bd0a6628f2634c11b14521e7c3ca90fe8413082451c83a5144908261048f76983328c41c98a248413289432b811b14520e7c3348a2d14823064042411b98d23d845308a59023628e49ee83dd1e25046e034806b009201b4023804b04123aec52c809501221e6c7b08a6104aa086c518811b075228b40598f13912e28d208dca2500d201ac024806d008e012c1048ebb012a02443cd8f6114c2095410d8a31041e3c4c0ed8093235628d40598a2d06ee0dec073811b017e11a27b0c06900d6012403680470096223ca094c8b881a4a2a333c0cd0cce322a711c3ed27b937c626986269bdb19a452686c714810826024806d009601ac02380690412504a621c42f263114d69ee8a38849f02b445042098a6a08240488097149a310c12784ef0a6628f42878a451bde388a127cee10efe093c52e4c439eee52a44ee420d812a025c79e4209841a14d4104809101261eb43d387b114ba294451e87f3272e3b8ca578eef18ce43bc0338a4509aa07ec06c8a25013a0d4c1d383a914622ece0788122841b14d44478a6114720e8c1068a51188629743f98fb91dde12d40ed8f130f6228f47718d57148a29045d992b49887025404b87ad1be2076c621875c841b223c5308095012e1e9c884809514720e8c04887a70a6a37b2104c20914ba28b429a87ad041a083c3c0824f903e4112106c09501220e7482d4209841228b4036806b00d2012c02380491dea5044106820f03ce0254048839d049d083629a897a841328b429a824503b6281c7c98209041a074c03282bb1ec229744188fed0f0504a63f981291f713e4e1228a07145a14d47c98ff51f7229727faca2d03b63d827c9c1db0a6a1d640948a5d1ec30e746f84129906222543ec859702523b826f8c7ad1e2537b612a820f12f514d6634853497671a8c71145358092012c034806b00da011c29a94110f16091404a8091204e09547898df1041e076c5188f6114ba1f3c5d98f0b1bda0d5a5d9cbb313bb27745224bb38a1e02dc3c48bb31ef3040c9034f618f723d847bbca3d1cc319ac5124df18a6a1e2c12290271e26076c6f88e609e170f547854f618f16024404b88310f721e247c98a3c9e17025404b93dd1472103479e8a609cc30d5c1ea8897146a225444783231492298421a8f77114937c61ad8df09c4722545244df18f1614d412290271bda277452280b7144a19ac51e8bc129c235d26f6c0bf0122024c0928a2493bb)) (q (ReplayFast.packedGroup 6 0xac334905480d7011c4b089f1005200b412981db04aa0a7c5008301142a01bc015806b13f20ea405b89e50242048c06580bf06b243bc2bf807391be40aa035c07313ea00a4016825303b60c0450a8a01005e340c2148a1d1176207c79a89fd0cca3c342628a11293a1ecc0354073808e25844f88029005a094c0ed8255053e18cc5008301142a01cc037802b016e27940908123019602fc8818a2112c627e422e845f117a228c4528de70b2215224b1c3fb075246ac5fa844106b20de411b90df02012586014802d04a60c0450a802b06da291c1b589ed085e02dc0ed89f513f20fec014802b06ae02fc09089e48a5b0e7c82a435f8f4a3cda180ca31060227c44f28393141a0d7c4f4879b13990d7e1c98a2d142227343cc89fd143214b450286710f821fcc8b88d51140227b43348a48860314b4502802d005e279452289e9074e258c4f683010cae19ac3348a0d13fa28041af84eb203e13847a6875314421a7c10190ba86031e6c4b0802d005200bc12a8301185a1dd41748a1d1432284440f87f310fa22043df8a5492c727941d3879b12c200b4014802b005e258c12981e714220954180877502420ba450e8a19103e03343f98a011aae220452ac9fd14a3174c299496393ca19a4500866b13fa283432b802d005e36645088bd51e9a288434f8cb912c529164f2802d005e29144f68d991492284432b866b0cd227f45008a4d8f8645c2524c39f005a00a4015802f1b3228441808121143a286406687c10fe628046ab89fd1f721e646b54a45948a00b40178301143a29241d289f9146a0d7a524c02d005200ac0178d99024252e45084a45805a00bc33589fd1a8e0d7a520c3a713c925861808960947b4e5c877496192c2287451cc8c9141928d61d78bcb0f8208042058b7892c3258447b8a2094630c0450e4a2d805a00bc6cc4a2993f22896016802b14492736016802b2306473a4b0c9f9005a00ac4e6896113e228962178a2e92c300bc0168d99142225844f6807300e200a4000806f144a27a43cd825504a6473c178888903de28644908927112e24cc9cf829908520f741e14a25805200ac6a393b713fa277605f89e50cd604824e6c9f9074a27924b1c9f5112e28624b0ca0d060228744618a19144202cc485c89713e923de4478a188d0726644f646459ea607fc66e452d8a5a2824301802b005e1b7c322452d941a00ac017868313fa14b41768a008d0700b4015802f0f321dcc44388f68a5b00b4017901b06bf36645084301805a00bc3ca926a841b0c949fb4209957e196c56041d7808e34040799507117a25641af901282374bec57e8665161901b63e2910480d71d842568b9e80d31f7459b405f8d563992025c0471fd60102024c3111192266c2bd881f10721f6c0db8094808f0124025806900d601b4023805f2825025e4648495110606dc42b405f8412017c107820d1462225c8128a34812b228c65988ba812720145d08cd6812317a470e872280bf289404a805f147a082408d8a290122024c04b866b03ae017c51e866b12c202543418a45149a083451882090122024c04b866d024a048c05f80e70ca22fa432784ef0a2e1bd421a852d002228d425a83010c51075e52081d714a2489c09284ef019a14b49228a2c90af17a400846998d8a276a04ac05f147a3984034806b009201b4023804b1d76258c42b8a5d00be28f43cc8683149a046c514806d00d601a4025804700921a6451c88c91216108c52c8be71176207c88287f3012a5042485c05f0412242c25a8a3d012e024429984ef0d062914526820d1462046c5148093062223245128045024a09bc13980bf03b60ebc51689c1019a0f5452084950cda1934384862892c701a4035804900da011c0258ebb10ae297402f8a3d0f32025c04882090a6613bc3418a45149a046c51480930f8250440eb8a410cda3064328485780be277451e468380be28f432f8a488a6b156c31784e31c9e0d5a04aca4500be28f410480910126025c3d2853309de306432a405f949a14d44b189cd0112021c421853514ba258c40f8a6114a21a0c52a8095012e215c1068a310412017c6218a3894c31e7c822405f823628a4447817d14c228b402f8f12939b258c08d8a290d0629543de8a59107a49224b1c11b14521a0c52a87bd0f0114d608d8a290d0629543de853510721e0229ac5351192258229ac68314aa17c410480910126258c40f8699147206dc51289cd117214d409186db148a039c5cd49cd8cae198c39586f51489258e08d8a290d0629543de820d1462266c8f18a39148a10bc6638a248d071a0c4b0ca390d330834518842f12c11a0e04a80970d321a0c52e4699939a28d434c811b145228943b282090122024c5d98a2d170e039c0918657149a23244cd857b0be2207c3ed88a112c622e25c3ca4d144a046c51487c5133617c440f8bc90cae19a43318a41148a2e1c63b8bc4979328941048091012614d40928a45019a19c463b8a41170e2f1645c86db2a152ece08d8a2906221f144e68a3500da01ac034804b008e01245e683af282209b43c781db17561f6c2bd8a4c939b046c5148f6114c22ecc52e87c5139a232452649cd823628a4188820d146201b403580690096011c02480b3145a0ebc5e8826d2822076c3c78bab0fb627348824bb3823628a404a80970f2a02cc516885b0fb6) (ReplayFast.packedGroup 6 0xdb44f680010ce60d7c4fc8301142a010c0158a050a1e2f046ba95030dea43bc946917d06ad00ae02388f7144201ac30680290056198c73481230242221c301815711424adc7af402f800201ac339835f13f20c0450a8029005600bc3de80b913da0ebc4f284eb00e6281433186430246048436d81a9017e3764921407380d600043398301142a01c6287834680df3bfc395400186022854054835f13f201ac03989ed010627a4520804713fa0c0450a80a906be27e4035807313da020c4f487b100de1f6c47b8a2100e200b401480010056094c12a81db053e0bf449e892303de04744f883691112336c5c088a102c2228a08ec07313da27f41af89f9005200ac1d489dd06a901ce47b8a2106be27e41808a1500e627a4297806f143a0d7c4fc807313d20c0450a8387243a27c2039c9e513fa1ec40378a1d06022854016802f0cd634640ed81e7142215046b9406f93fa01cc4f6806f11ee28841af89f90602285405c838713e2016c16489f4817323dc510835f13f20c042978a1480e727f4054835f13f201ac1808a15010601be4f489e5008e1eac1af802d005201bc015802f0cd60e9c80e92c504aa14cc091829f0bae055c03940a993fa00ac01780a9140a197c32086031412225450c40a993fa02a403588f71442283433680b913da1eac13d869f1a620474508427b80d61eac014802f0c4e12d44f2866b0a61047603584eb06022854017817d0ea627a41018763096a279404e8d7281732834500806b0cda0c0450a8849023a284405c881f145222e436d864f0c9a266428a877d0c1204041808a15144a4a643ae89f50f6e3cc205cc11d142228345008301142a2124035845d0dda1bd400880b9289e09ec798890a88bb2834035866d060228543268515017218247cd8998817301ac08e8a11060228545068a0110920d7c4fc8011289e27a4798845d13ea076c97c84430171047647b8a2106be27e41808a15023a27a4514852f816627d402d8998815302a450e411d83ce1172054c35f13f227f40548a0d119228443d2806b005200ac017852f140a197c29985310c82190c2e984b50c061b6c50486b70c5e1ca405f89e503520472297c35f13f202a450688c900d60c0450a866d0a5e06dc37a87270d32193c32691770d92068428a830f092a139c8a690ef1a9618b2297ca0d140214bc0084a0180d60c0450a86218de65572297c301142a27f40548a0d06be27e46c987bb13d201ac3368a110f4a00a401793450ba617bc31087050c4e12d4297462180d619b450887a511ee28840168029005e193452090430c4e1a7c45082530e8e14ba054ca0d060228543d9862100d61d6c26d8eef03b6160c4fe88f714420d7c4fc8d93036e28040338a25146243bc8d889ed015227d2512c1db03ea07ec5124a31a25204e40bc4a0186be27e40db808911920c0450a87b3061e0ae49f881ff277e12644d0d563076518860358301142a1ecc3ad86250c4228c477781db13fa23dc510802d140227d45d789ed02fa2682500c06b060228542c1835f13f246c451c8a00946301ac1c089cf145b27b4514c39f13c928964f689e908bb0e7422e4a01860228540358eef03b61ecc2c188f714420d7c4fc8a011b2645dc0db830f27e212646ce89ed07022ebc4fa4a0180d60c0450a87b31dde076c2c189fd06be27e401693d9062226864f492c513c924de9ec88b5061e3372341c43518110db650887a720990d7e1af8a2513e10d7e0358029005600bc1af89e906da2814506866d13ca1a0c4fe901d0cd602fc68e8f0c8d0701ac3368609060228542878d7512521b6c624801086db28341af89e9074601ac014802b005e0db44f28e690c06048450480bf0d6e3d3c3178673096a3c344fe4541896a24fa22ec02d00521ec4129436d8cc627921afc35f06da18cc1808a152926207c6a78937113227d21b6c301142a08c43db942700d628144d0803506e23a5c327866d14190d7e1808a1506da27941af89ed184647f42118c7886db28441808a1506da308c4f689e506bf28441af89fd0f4a0e6422c806b06022854014802b005e19ac50685310a66048409184b50ba602fc0d4845d140a190c6f786db14121adc83e8729144223345b68d070a811176035866d224218a48558a2086db0d7c4fe87a50602285422c806b005200ac01789e5074a19ac50685310a66048425a85d3017e0db428b81030c961924890860b002241fc466436d93fa2794335806b005e28146f790e714110d7e1af89e5140a01ac014802b005e0e943318a0d0ce637bc0908a09017e3d3a1afc30124622852035c301142a00a40158a0100d627a44f2866906da27e41d28a0d2922048422e80bf13da1a0c4f88231276e0eac61191fd1422040c1af89fd0a1e2dac8f18d7f0de620e4a1a468394520db61b6868314210db650089e50cd201ac4f48301142a00b4014802b29220d7c4fe923113e20e4c1b68999024227d44f680bf07f63dca341c06b13d228041808a150d0652444e6c3ad1341258e18887bb2a6d0d7e3328029005e0d7a341c02b005a27c41b689f500d627a44b18bcd0d05258e03589e9005a00ac1b6838713ea2f344f6406b80d61e2c3d889fd0f5a28741228a01060228540218a0d0be2524428786710aa925861878c988a9320e48f4406b940252445208a0100d627b44f2845d8052)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f2801c80727a13fe649a89989fd7031c0678c689f8f45741a24dc78a22371a7c6cd750a1e1be4801400991120c7c190874d00123e327d6c89716753e960568b6c9f3702cc56d4f9991e225022f3c50d0bce15527cac3ed068a3c9c05f874d096a4dd27c9c89716493e1e5928f77912e2b5a7b9cad91ec3225c5984f21a53617a42f78f2100213d7e41389989e9f083c40f91669e8f23e4496822286c3222c1b04937a9aa24da79ed4d70eb93cde3d981289e6b1c7c3908fc89a2334448bf4779a756138c04244a79e461f643bc84a68857018c271842b1e57352c3174d9182be3642792cbc511d13c4e5d093309e1b3cd46ba8bc10f7220dca7a4f0ba402335a49bc805118a160c3d98ba1012624da768c80b11693b3636d869d1cb93b1e2e5917e850700442258fa11d8e44a40b9828307a53b1e5c685dd2a82146a760c10121d526962258fa28da323c44d287f08c8b1f0c3688bf70c893ae60f98f249d6702043154ead8116021ca254e97881a038c45a86cf01093a0628a8e8c9cd3501c9ec8fad0be514d627185349ccb207ca494e6380f2250417d4e618c9e46142ee4c33856e30ca711c3730179387e030949f05662de2630c81f18c138763e08ded875646226f2d4db251901f6114807c9b0301543174d7fa2ee18ba6b5c89715c9352606f93bb00cd3476622875a9a0718bca6e876299b331d441c91410021331e3df8f5299730aec00d8206939f3a9454a48038b4a1d6494647d5aa322ca23bdc821206621523bbcaa5210e2b4a34ac81f29264c0a29ac8070ebd11a60f183f313810f460f985c8879f29ec3318b22879b29e43318b2085bb05844ee42af815a228a147c16d07660c520b4c5170a2a05a404080df0eee07ec16e87610ec6021c3bd8e4703b20f3c9d641698a2e145414783cd286e1edc0b481010c92273c31683b509c61d5c96f41698a2a0a3c1e680bd07a205a4317816b0d2a052a0b4c28f0a2e14542718169055d0f368a692be851f145c0fd91df05ba0d5c29a8469010e06840d283d5079a4aac32782af0cae19b40bb862f24f60a3ca9181d9046e0ed2147c4b500c2143c2778423051e1f54777875d0f162cfc45188030a5622ec4258b3c8eef020431182dd0342069432742dd8022308416e81d8855f019c10183570ae614d415782bd0b2a4fbc3bb8fed113505a605e816902720d5c3ab94369967236447c4c7791b62452106c21b01e20e3c1068369087a10ec192832713fa1902634c8d111d131362628bad0e920a9c5bd48dd91ea23a2106c0f1071e0daa000c0010419075e00081d6808f011c46e43e3808e0f8a624c0471d99310e02390628a030004023850098330004023955698070004023923697bb011c932423f8002011c11f4b678002011c5b34bd1808e43d25e4c001008e43a225ec047000212f25e2c04700022f724aac001008e25525c1c04700022e0a5d9c04729112ebe00080471a9101fe023807e9353011c4d44b8f8002011ca694b87808e00048de482f8002011c41744f58002011c27a46dd8002011c36e434f808e00041a7408d808e00040464b81808e00049c4414f808e00040a74b7f8002011c7fc437d808e0df21d0c001008e0e82412c0471049152e00080470a952dee023936c8dfb000402386fc96eb0004a454b698002525a5b2c0472165298e023926094c3011c6c04a5d808e2dfa52cc0471d812956023800127d10bbe000804705dd293e0008cd88d67011c3594a4b808e429a38bc0010e2d29260008047264d2916000906891ff011c00088fe938f000402389c69483011c00092249473011c0008a629357011c00089aa945b011c0008b7a9457011c0008f94945300048294a25808e00045154a21808e468a50ec0472341286600080472279285602380012319284600080471cc528360008ec69413011c0009010940b00047e3405d8002011c02e49b58002011c4da49bf800226fa500c0471bc927f60238f9893f3011c75649f580023b424f8c0471e8d27b60008f2a93d300040238f8693cb011c0008e8093bb011c7af40f98002011c07c40098002002246dc00111b5235600088d491b3000446c48d1800223424ccc001008e2d9247cc001008e23e247ac047000223d2470c001008e2382477c001008e23ba03cc001008e01e246fc04711bd23c602388f080a7011c02948ed808e23b2485c047170123a602388e891ef011c7594643808e2da2318c4dd0b511506a288eb91529002e5a8800b114114be3ec85991fd911ce3dc94a888bb0decaa18376878745dc525917886030c04313436da2ee19cc5ba435f808e000432f84f91f490d1e8bb8fe0860311cc273429f8f8a153213dc7bd2a21061686f936a823b1e6c5a540f7949e081a055c04700020c8c5b88d43086a3a6484090d10b7603e403c80ab127236d41e5829b04ed02e69de8b2681532a3c3d68b268057011c32d802a80e73a6456c8ad50cb64352035cb8f21a100be1e183cb02a60612016ca8d0f5a2c62015d093234500a644b8a98800300a400089f107262792000c02b005200041808a1513ca0e9c31889e8805728b4014ca0d000201ac1808a150ce648f401789e9005a00a450887a704aa0ba40158a11000223dc510835f13f20c0450a80f70fba28743dc88311b7d00ae4f2802f13d22844014802d0f4e094c0f281db00d6) (ReplayFast.packedGroup 6 0x34020e2c31b019a0e1430c8121049207120e9cabf153e29a455d8a13157105c658d8d6315d104263da8c3d0fb6548408484e904ba1fec7238265225242940b884231d4105c613282730f6a30f4084825d1c8e074c3f987fb09c2492ca9087610fb6232c0b842658f6a30f412e87f309c251c43e9841e82e313a489490a502e23a8413288971c8909ce12e81090f6a30f43e8949284bb042427484e11aaa1ed43b081db28ea30f43ed836f2316429405f8fa104e60974894936b1b7a0dcc65e85bd07aa228c7e38ab68b7b11441e943738f6a13840848d5528ea30f41b7918b214a13a412e9129283e492ca908fa11d9a303212ec7b509c204241b787610a1216f412e922684e704243da8c3d09c251d41b7918b214a13a413983730f6a285c27081091aaa30f4a3a836f231642947d0941f1b7a1a7444d441f82121ed427087610a1216f412e878286e704243da8c3d09c251d41b7918b214a13a41b9827380c64fcc894889104e651c21b9c7b509c204246aa8c3d28ea0dbc8c590a51f42492ca9087610fb6507c6de85dd083e32f41b942658926099424a43739136232c34e8ae11f5638fc72891131efa04ac12d849286df1ed461e8109102a074c27088050b0613a4a3a845120fe0a3c1b783730a1244a485286c311350dce08487b509c21d8461e949d244e217c709436f913209cca389129027e02f40d083d2851f20e48d74273a85215e20e9c17300aa4292084c7b5249654842708761187a0a3c40a87f306de0dcc0fd81d503a604241d9919d252a226413994410df604ec1e9816f034d150e44c8e5c86e70dbc14787b52a4213847548c3d102a037c317805506a60ed40b58efd0fe62014a3a845120c202f444d810b088a208a1b7c7b5187a0a3c3f98815100a1384a3a922b06e63aa406f8efd0c5e226c0b5845110460dbc226883922cd1146a1d828c86e71ed461e828f102a13843b081fb046e327c1db9167233a0044ab181b310ba21844e48d8109290a3e3da804309c251d43b08c3d0b7a0dcc40787fb17ee337431780df2252402c0b6828f24563ccc1db88a905b20e2e2238494851f1ed461e837317ee1384a3a8cdd0c5e037c72f880f0ec2076c147838b112644e45c9428f81be402c454828e86e71ed402185bd24961384a3a8761187a11440fd85432a4a1f4446580df0c5e01540b8816b06a602f43c08373247e475c24a83b48b7b492c27087b5187a5314a3885bd2721150e3da84e10ec207eca3a8c3d23164fcc317941f28e20202228c7b509c251d43b08c3d2a7e3aa4228918b27e63caa228c7b5187a1f443c0427388a21ed4a1b819722ca0b9421187850a12143c2708761187a1f6c92591710fa2150c42188050b06205442e886104e6449c750862f201612640958b3f16da0e2a750c69f0d863a82893d3d30102449a915c7b52ab21384a3a87b50ec230f411882372a7e010c89380df0102493c03351279b020d4a1bac375224d48963da850f0206040426a94490965481e2118449088e22ec40f91aea40307ec3b0875d096a1f6c30d88a3017e0f5409b514383ea1edc8a148ab80c619b445551f598122aa28f4c83110fd30ee0d18c3a9ed33da48e651e38622360c0425105862212445f29105032e20e208ac11514813ec645180df1f61477e3978c2d0cfe3d1a22ac6a708a9474e10792c4a39f12e43a451bd8a2247d28d1c80517ae1ecc10192348d831b04a5051a18b1e310a8cad1950d4e242a8cacb0f0d56242a8c6c89715b143de10083ab276e02fc30d88870ee2083c914418188c2060423341c58d5a1aac30d8341067e41dc0e283f321ee23b2844c04b211146262ae83d2a06340c480e51858bd217bc4648cd321de2f940cb81b9184253028c1c7f3166145263389148825304a44188be2a2f3086c517448b87e2122a425c84b0b62228c47a83ef11d145563f28c0b11453bee1d38efaa293143c3dc8ce50bee0404328510994ea2b641c98d97086a0c8c47dd0bf1791038612291a5221245544248b41065e116407091490b220e540f383ed0fd20cf47938345063e0c843a6815f16fe23b458a890511b2034c25c8b0511f62ce2884cb412212079c1ca8f2720dd44261f683d722122d328aacb41048a0cbc22c8b4b16de2d3444980e0a293224c5a6510d80f2250247dc673221a2d040f3851f0c1a0e7c76b90cd1f2a02bca58890b00a623a4514892b127a25943a684c9000e128418d82c511f544368868b4d227b02cc56f912d912e2d22886d10d0d8e2ce2886ca3b167144264498ade83ff1efc27086730be233c42ab81ff0085440e597889915bd33c633991771e992f1633483a51b4e541c67888f5138e227c4ac88bb178a118287fc3a90bde17a4ab19560a1eb4b0c64c50e9910e2c5c30b8619094213047f587371691439e81282130155436e3c78cb721f22eaa86cc1ff1ea538ce55f8e331a1142ee04d81dd11e942ce8f59204a15729e46cb8ac6a14f2acc0668a7ca1430bd4a5d509380221bcc305507d82ea1cb2834cd0f0c2d418e55280cd14dd0546052815102612f2e5e58d5509be43ba82ac05326b527861f389e4891b27842ce848ca0a750cc545504d841e5562822c09b12b2266280dd01b035d40ae4f68998a03f28a43a64419888e48ecab1883b0831406e477891ca0271764029897c85b70b6ca4d501183a6)) (q (ReplayFast.packedGroup 6 0xc441848a910f621e6c3d38aff165e2cb42f88109013a309c021887b272e2c3c58e94ed1b8a531440a87f321de01cc900950f027e37fc238882292ff1e2c0778b331192220c6df8aff0f6201148c28a9081db3adc0778b33087a22f40c688bb103e05ec0238e9906d62b641078b3101da004422182871e8903b675b80ef166610f445e8a75011606340238e9915b20fec1b588bb103e23240768b2f04362a44188934903373c840dc8c8081db36a40768b1d12fe0daa077cf7301de2b0c75b804707720d62077c0ef03362b62077ceb7008e2e4c5978bc5117622f440f8b3101de1ba458e841915fe36048fe8a9111b629d401d80b724d93606223956324163894673923b199103be75b8b93165e2f1445d8b31103e40e460983b904f62f24587863301de47f46ea8083184602142248569020e01948b987d8978b0ea4211843923fa47145f688db161e09ec2d5908b0022040c58e4b939d6e3a8c5e78821165a22e40c78d8115860ea40cd8ad9086e2f1413d8b0f172603ba5e2c6e71789360675b8bcf0f2a208445c818f1d462cb46a08ed515b22f3454886dd0436265c47f4d1fa94a06c25e5c3af179532f60338c991fe9305e6ba8bc11fc21bd48be44198c660ea420c8b2f197a066c60b8ad916662f3c21b8bc4997b19c422395631977325c8b04c4f83e62a4260bd0ff07520ddc5f6819b2ac2040c0328f231662018c41a87f724a24a6c2b482d500212f165e788210f2a108c21c88b906ee184647f820f132d10661d486712292143c5b58651192e10648e2435995b2442419190808337225c0cd41bf89520d64211803b008e06fc93688bc86b31ec41d4837717da083c0738d19203a076c05f861119760d620dfc03b0f6218042ff888b08b2011c2118441182622ec56c827b20023e2447c871711b2394c0df8efa91b703bc59541118752558c24781bd032a4812077c3a91cae2a4446d910f06a229d402180bf03b603bc94b8de500ce02048078b2d056604445e28aff09a6189c34f8d31166643fc94d94ff298e55825e2c3a917a504463d383a9008e195c3398aff007634641078111024103be0ed8a7508b2011c2bf8bc50cae19cc0778aff0076394c0909051024a0a840bf81b111be24725e2c6c503b629d41d48bd3182e2bfa46dca9107aa102487783fb22ee15fc56c8a7511b602fc077862709ba2bfc335857f01de1834023803b024a06a434c8b33201222945c2c15b13b903be3068459008e195c3368673163a2bfc01d8125024203bc452815b0d5e2e140d848db94ea15fc8bb860d0752011c1aa834703b62c74331862b0ce62bfc01d8e53114622941518d9113b9011e65e88db178a2cac0238b0f18fa2bb40428d1f0d8a2fe41c081f3189d347e68f8b3311b62cac0238b0f18fa2bb41c0867314ea2bfc1c987ab158602142bf8bc51142228c1ea82dd054a0d441f2820115b22cb45d5805b165d2f1668f8b3311b6011c5878c7d15da1f745e24d1f91b62cac0238b0f18fa2bb41c088c914ea0e4c1d38ac3152243fc188808519ee22043fb8b309083021436290ff1192276c391884108da297c5fccbf91d6530361a6862a9083021418884912ac6007498d4047981a183446d8cdd0952011c5968a75074e2a44a968b2f146a2ccc3ca882121ee2cc425a93aa84f740e447a8b64808f33744208ad91656236c53a83a7152209ec59988c9062243fc023878b0f1e220c82d8b2e808f2a441888b2b1192210456c88db065e0e0467b899b1106220457f87bb0fb647840238b2e99ef207c827427b95220cbc3cf87dd1a621aac3569009008e183c597905d23fa2dec2248b311e1209ec57f484191b632f44208b2d179a33765768c7d874a29d2420c8db165632f41dc832f070229d41d2839315da2b0c1fd844100b62cbc4208b33119231f2420c72f0f1e4ab43ee8d311082228c35682a5149532f654883a714e93036561839314e92f165968b938ef22cc2509c72f10562e0a487c69f0b51236e555839f14e9212e3a58337866e228a2d8c2cd0ee910b63cf87dd0b62212c7a48d310b1210b2425c38d00b20c9483d45b1904e236a216c79f0fba2db455588a307de0f541c68d3102c2284c846835b121624ac4878bab0b6208941b2845b085a2154425885a8b631e7c3ee8cf71af616c446d490f88b2243a509c79f06b611643ee8889063634c4451874b256e2aac0b083d507de243a46dc79f071a0d6c22c87dd1b960fc41f7952f29ce2644509888911b61d2a509c38d06ca434441789c9a1e623e24c8c059064a0d92487cb7b03b651aa46dc2a50fba1e7c44481c3064e34c43a48b7f256e0b72454c15d149522460df8f468df70f5c1dc839908b203f46a78c551826118c2308851058e23bc4c886eb11221bea453c93b05f522461cc8ad9063a0f5c19f845901fa1ba42308463232e055c50280a51ec91fee46d891c8df7315456c42659666228c15388df120e242c4bb88e912de1f6c2fd87d30df61d0c39f861b166222340e180a716f62344132890f165e20c40118aff0f7217c443d88c9178a2bb23e9c2a718851bee45182a70e8e310a274c73711b112a63348a74883f1e3c59643738d564ad42c788a686df1d1c2544273897e1d04000888c84cb186c72580d084bb2f0c69688dc838b0c6c840888d1a3e348c1b48367038a29cc696864113f2) (ReplayFast.packedGroup 6 0x118c0d68a7486b301cc576838d085a2cd44498358885b3d84216447588ea174a216c07315da10bc1c68ad9085a0c8c1ee8f890ba7498c99d89dc885b01cc5768bfb15b1037621680dd0ba62cc45968b2f1666223c7518b348ba72c3c2e988010ffe2cc2400ccf1161d174e67884e100e62bb42e98a91074620043b148dba6d6236c87548018ce601cc57681db04062aac5ea8c5f166a02fc60245d38f86436206ecb0f0ce6037459687bf1e9a45dc0ff88091ea503762e98b0f01ba2cd4023807315da2cc440088a3114a1fa43f389dd24c6225c07e480180e6174c58780dd166a2cc457683dd231910b6216880112fe341c598497f9002174c58780dd166a1ee42f88073085a2bb459888311dc245044bf87db1ede21fa4bfd113231920062168b0f0ce6174c0398aed166620043638a1b15220e8c17b8a3d12fe224c56c80fd1a9e119440f81a90f1214fc3924a3d87460424596820f046e454443c81e7155525fe0398aed12fe353c7b94a1b80e62bb43de823111262b6437d91d1155525fe40f8780900301cc5768b330212200459685d31aea2c74339851f166a23343ee8b6f1a622aac34f88790e4e1c8c370908b046e179456c8f4b2336313c94c442d961e0424596876500e62bb4561897f0f722ccc2168eb692ff2c3c0398aed1586174c6ba8b1d29ce22ec40f8a7529da198c6be8a2f1116083c6f08e3091b702041db48799be23aca390c8e11fed1c4643e870f10fd174e03986db117a14067b080fc895317c43df888288871f8c700441f9efe047a20cc85f10c223244058bbb17421b340dc84950e520b940d285cf00210d8e4648e051e250c2e41588fe84cb0c4481342539d3242fc0748642837f0c6c840407380e62aac7ce8b35037e2cc210bc5f10f7e21ea0dfc0b32319043e464810f17421b2c2f7880b0e521204440410f919203bc0878bbb10e637a2087c5ef1192453c78988791d0503be46490f5116a40ec5dd40ed918e2e8460e849103720c2a05ac4431dc901ce0778b331d6e01cc56190ff016a0c44076929b042e4d240dc8b92816b3adc0238073158602d40778b3321fe2a4446d8b0f14ea12a41328b2f06c62cb40df8b1d1b8a058ca838d6f06de2bfc3df8253021e186c25a8fb91661043e05f810f221e0bb487784ef09be51b2129c45904a623d448b81b1024a02fc51e910e86df00ec27c854b04a720b47ec88ba837f3adc0398ac311b60ea41b18b2d1fae09945978b0f095229d45488047016a116420c8ec115fe34ec875849b007606fc0ed80e704a654d45e98123042a030c42887fb03610d8e1328b2f1d6e01cc56188db161e12a453a8a91016a03bc7c1925706de10641b18afe86df2c3c58e8dc502c60a3e6b7825c84cb3adc0398ac311b62c3c2548a751522011c05a80ef065e11643b2828f165a0d8c57f8419163a37140b195071ade34b413282c504ba26ac51f895484cb09940ef836f0a021cc45c8436391b62c3c2548a75152213140df91e10c36392c01180c312ea25dc514890b11a60a9c3a6428f80e62b0c53a8a91016a0ea40778b330f6643140ed820d15fe413468c420d8752481c9cb9560816b03bc59990ff075223243c580b515221ec43cd87a715fe2cbc5969397191e0a3c2249560816b03bc599831112fe416c5978a35083d01ce0778b33119201cc40f88b911762dc436d842315b20fec2e88a91016a1e6c1b18b2f10c23f7441c40b581de2ccc4648eb700e6207c5b88ad911721b6c05a820d114206dc1388cf28ba30c441d7849086c71e2c1fd80ef1666232475b889d15221ec43cd87a715fe2cbc59685f1107220c461e8043036e4e5c3ae93f1298a1ca436b81fb027e16f205ac0731d6e03bc59980ed152202d453a40ed875e33da05aceb7008e03bc5998073103e22ec21d88b90db62dc407688c9065e116405a8aff0be208340db87290e561a7c3388673114a2c745878d2d0055083641a8b30816b19ac01d902908b223fc2e882a30e2d01ce076835b01de2ccc4648eb7008e0cbc22c8073041a085c53a8359077202d42e985f115fe01143359185152200ec761853309de0d8c3ed8f21048206a439087110246039c32994ec86c72284451858d02c2292c09ac2a506c502d675b804700e603bc599821706b20ee453a88c908b2220c94d87db1142228c05a9183165902d60b0832f1436076c1528a4b07ee4adc4a3888711121ccc398891111a204d407491b50169286e0b08bab0ea22cbc2c687b90f76292c57f8a9106c70a84729421787aa43bc45185ef0fb64a6a106ceb7008e03bc59982e906222a441068aff06c6085c58e8a750ba3394c078835903b640741fd91b486c703bc5998311041a2bfc54882e900e621e453a8efb041e086c3c08b2e842f03bc5998309192e18cc1068aff06222a441748eb7008e01cc07688c908b229d43358e5300763bec107821704362f245978363024640748b381a902ae2cb439481b103ca1a7c48c88a108e31f9c485420d81de2ccc184830f119217c41068c970ce21cac0dc81b700ce004459885690a161742106ceb7008e03bc5998a750be20c4454888c9163a198c238887b0f721efc5978b2d14360832238ca75163a198c0778b331d6e1f6c450869f08e22e4e6408b3088e317c40dc903b039e1b6c6e28cf880e70d6c0778b3311923adc023878b12fe))) (q (q (ReplayFast.packedGroup 6 0x192487546f9a0fe112c11c934e872f03341cb8f011a260084474874713ea186a37bc6f90dee0042522c7431bb62912772c0c316fd3b0ea478a9b0f622c2275bd23b0ca933c6a8e8a80939f1f744e78af0998f0f7444f8af71a622bc20ffc1ff19e220246634eb38f861d7a755d2091bcd3a8607988d49d3b0cbc1cf824301662a0273fc7b92ab116be11b95588b0f16bc84b858711fd397e42a858b10b138fe575866314d938c63388c9722c20042475c0b311322b423c9c6e92a9236b237ec8870df90bfe47582fe89ff1e4c27f49a9863e26a2058c88b016104a63d981289bff1eec71f436191120d8268cc88920ed226e2fe94ea8cbb1edc71843758cba37fa1b8c37106e91c0ea278d188cfb19f438146d58cfa1b5237fc67d11351b5e33e86fe8da719f436b457d8cfa1b4a00bc67d002d006633e80188af319f42bc45758cfa15d20a5c67d0af9050633e814a808f0504023456f8ade011a35fc6bf008d1b0e3618046827b04f4023456b8ad6011a37cc6f9008d1bc637880468ddf1bbc02346ed8dda011a35ec6bd008d1aee35d80468d731ae402346b78d6e011a37bc6f7008d159e2b38046913322640234e5d803614548b646fd91121bf2601c58d18051496292912a89ff001c27f486b90d64a1244ec89d24e506fe1c381be82531fcc0944e3f875e4412246c9d7091938d600d8f3c8b671a8c2d94e319bda3da24f0c3e513c121061d788409c4b3e347554e1380c63a72702c3971c6937fe30092a09b93018ca8a45f99b9217e21ccc3992a6137c633495349bd30af47f44de18f7241826ecc4ad2999372e1e793789b8b42c49cd4d918cca33d21a1c673068536063e0948c9afb1ec477d442d874e10b26adc7b11d853466a4991468f2f231c8a944f78f2e13da67ccc9725b1179e3dc85e699ef1ef490a4cf38752481266ec8372abd32261d594b480ab01549234031918e00c263ec6731bb131ae3da94c498cf19cca814c5f8f6e53223c6c78b0f191e1e8a48786989f1b3c4c34c41854e41923ffc7ff18cd30f628f948290372eec40d4c25895a4832349c1970d25307641c8316980b225c5684187830e301234ec69d008d301655183a514cd2f163e287c322952e4e55b839915f114f632a85bf0a7a146a5c8c7950ee12dce43f887b0612233a59ac2d706fd2cce56f8d9915b92cc63138b2f896a4662596c04504dd06260818c6a81631a1c346818901612cae0408eb3188218b258ecae525722d1a37ec7310e661bf250dc0ad14352c3e2f585508a8b16742a285f2850f0a1c225932c95ff19a430b861901962dfa576cf0711752b66466848c95873fcc3ec4aab881a2a462ad907294eb271445a4895912a011a529d09908ca304c04d901a855b0754156425984b23f22000c00111d900762d3801c947b169c2cc87d88b2f165c3174a1b91462ab41f68aee93130e64841498383ce41bc639833d02ba01fa4bfc37b14a643aa22fc9fd06424d9214bc3eb1996464c07d40f98852281422f891312160a5c7c0400398260c8c055800301f125763378c5e927f1eb412b44cb89962662490c8870e82186a48fc2a71e0223a4368872f03c2247a2e0c5c10c81247e4fa888c90db0c8446c480183ce0b1237dc2311c4a558c21046b3943a2232358c2cd12a9174e21d8c248a0307ec49f4047808e2caa0c1c665073201341f58f01019e0d14445831f0642186c30c84c5096e056c468846712420bdc0f640fd8cca131460c90170c36356c0638c030d650376428846480e723e419588d8808f2cc444b8eb700e62bb406e8d35008e183456c80fd07ba060a267c9cb1ddd11d6056911286df27d4446835986422dfc888861a85f7196c67681190c36163425f88e911b20c84780418388c6228c23088a5196e465450240dd81ba01cc66e40dd86b20bec3b2807315da0dbc23a82f701ba2bfc3d5952f0a02426445e8c1308ca060c47a88f9122e24b48e442fb86de2cbc41088b911760dbc597882108ea037457f87ab00e62bb4219843105f63d8c2ea85d7137e23fc4ae865f09f2370c2678d7314e911d606e8aff06de1eac58782fb165a0d64561807315da2a4423a8aab1bda4edc1d587b701be2cbc5e78431086603f425d886d163a164e33687528977208484584f916e61dd439b8f4688eb01cc57686fb1ee50dbe1b78a7486fb23d48718a4086df01cc5768b3305f62cb41ac8ac306de2a4470e8aab0df62b644498b3507da037457f866b1ac6228c23a8591086210cc25d837d13ba1abc47a89df054e260c60f8b31068a257c6838117165e158e3cc8dfc89770fb402681ad015e37dc52d831f127a248c0f6436f80e62bb406e8aff14ea39fc59a836f07e222940d6815f085b19ac644436f81ba2bfc3d882fb00e62bb41b788a511420fbc53a866b00760f6c476805312be25f425d8dfc87b71ec42c5858f1d850dbe06e8aff0f6201cc576836f11460fbc16e8bdd0b1a3b0c53a436f913e164423a89dd0d5e10cc4ef82f1054e2624729891f035d0bee7b980dd15fe01cc5768c7d07b60bec1ee8eb685f710a43d28c1318aa353c23184610306281416388f51792253c4b88917127606bc1b782fb11d243e465b829723721d2a17dc65f058e014426182fb0dc2213c42687a10d62164c278856286df197c3d28c1305ee0dbc4d543db80e62bb463e842907b6) (ReplayFast.packedGroup 6 0x19b4363862711860c042569420880f39148718f9c84c7223c4498e4504663e7468891210cda4c1498786210db639820e1c1c316f508ce4478b3b04661054209834304c608cc72786cf101e101c1ea90a518fe223c4618f9d101617bc70986570cda33547858af115ce29b45688aeb086e180c5e1912a9e1710a487b8ad699ab3c2c230846305d206a444288810e52173c33e93cf034a068c66a4c7f8466393c367880f0afe101c7ba8a2318fe3e748938af115ce29b457b8ad115d6422c81c8603225743546f7905d09e22d9a893ca232082436446b8433086210a44cc8ad7129e4354075814ea08310a45714f758466393c3678263082a101c336888f0c4e18242ce81bb224d31fe1198e4f0afe0f548528f9d115a31fc46b82ef1e17302457542ef88c20bbc2314c7f981229ca177c1ab05dd22b66048b2684c7223c59d8233080e391472783d5214a22b413188c3101617bc095846105d231fa456c41508260d0a131c2331c9e1b3c13191210cda189c456848c84c708cc2038f748467223c131823320822cea5adce0d163d08ce59d80df04c6441462780670cde1b1c43c81f711262d6c3048929002208cc9b14b5b9e16098c3638c1716b53dd687c8f9c84c7223c13186c7167535667ba85790112171c6ac4263911e098c59d4eb98f161504a2f83ab23da3ae45824263a20a224c131880d224219b406f86090c4e06ec884912788fe1c92888cc5515e944262ce85f8a20b3e7444990f9964a43de9948c0884c7098c879cd111f39438e6048b249a232c9436f930e9a07302458f426396764484336862704c6224ca1084ad09ce1674726934322fd098e33686272242037c7858bd90ea62fdc2ca84e3040646b41a885f904c639340ec8d10901f393c203880f09c6340a548cbf900cd20364618cd7152220345dd880b01be0f0c1ab8291197109ae0f9826a94bf0de48f881030022297c607cbf90102188c3248c0e9d731e2ca598c3c8283018c75c862f09ae040471480bd258e050286cca6b18ae29ca852c88f2395114e114845c85af15ac040426b8452297c1bd826b03420b5c2294eeb831e3baa851c23708b90bbe0d682eea11b429c30d4ec781123b1a344c7490ede2d021e0c88b07821a2260dd4351835420e3b189d706ad41f62699470930b237c4c2401787f60f4c00b88989867037c0be87b71aaa138c26d8067010208ac619507b8f6a143c8b6507780ce0d4c33b907ca0e706e423b93e6a0cb1ae44b090ef061e1fe443a849884db09ac13687c5008941868df80808ee32314236930908ae22d4ab58cea8443376c110873511b108866ed87710ede08845c742f99a8222e44df88ba83eb07d4115828880eb24f44c682f900ea416e03b86ea9ebf20a47af504f8dbe2262826c8bf113140f66048894a04f541c6d489989fef1d243a88733054a2dea7fac6a31ea50cde19b875086730ce47844ff390520be27f4c897154107ae1508a5d05fe336c261893d0e6607ac3a84fdf91322a827e7c7e312150ff61fe83ff0ea53be688682fe9d9b225c55c4b61882236f251dc7952079252e35b8a3a8a873b344a58645214a13843e1876103b62d8405f81091f9e2f545598341063a4aa42a18ada9d9b252c3e184e116c22f545598b9d873e29da4a5c1091f9e2e7477c90a51f4228ec3e184e1129620642cd8ecd25513be63e191710d3e2e740848fcf0ce64aa459f85431df10b265a782c915c13f761cf8a729f9f1f0ca904279a92650d401a41d9810213ac0ec82790ea53f1e5b187b725921d6a4bcc8d912f1338e2fe8f9c8d771a7c67186ba9f7b4714a0083789f5708041d592289f1f1e2491d8ce71f4e33227c6c1ff0cda3f843048bd90c9a45a428d85e90e490a0e37686f3192e1bd40ff866d1fc2189c5ec8c4526a208cc37f929903f60a0a7b4c08902061bd432a8dd90e4d1c7e3d98da5010e022418b831310fa21fc2f8871f0c123da26d2c839062e450400885e924ce21fa641c7b310720c5ca4e914119064b242898da49f13004441c8fa69f03428c5274f7f80ca01843694f758a2a12ca7b9c7b319b13dbe28d8c45140618b41018a369ed33534964949c9a7f07fc36486c51bca19b4327909d0c12177461b8fce92c31ae435e8066916706dc41c464791921ca497284811a7d0e3e4648c97088e0c244598f13116a17bc1c78f610c8e0ddc23e89da91671c24459849488f723242f887bf272e22144b08f12803f08c400f438f8bde23241bc837f08f611f47b0838f0e513d960578f991285099646482649ec30c241718880986f1ecc6c9438f8bde30dc440931b0f66211a16fc30905be220205dc0190175095601d838f04a93d4e2f486ef0e513d361d984929e97050c0d34f458be234fa79ec7c111920c440db8c371b3904f609e869c896312c47de4f33896a35323c1c9af0f05198630186609df745b4a15810319e52cb61888b2c9d5b137c26a90ef2a1e379271acefb1d81075677787b328c20754a20806702760f4a2dfc1090b061ecc71685bf0f661d6c77781091c6a4b24a6c916c9c6b022c41b89af0f0116fe8d88eef0f6611047568e35055a0f4c0a1813f1072512c033949d0b7e387a716c4db0eb51b563db93f88ab719bc2708fdf28e638b42ad8f7500ca1b52795d369026d3bf62f68f8e9df74e5c26c90df0ad62f6443285830966)) (q (ReplayFast.packedGroup 6 0x224c11984170e3e20443328eb109d920462fe934115c210a46a78ab31d62061c18e8e6d232e43ec34090e88e3f105c06e838d065205bc4498805118626dc7ce871f0f164d0404d86e30d822b842148d4f1d622a648168b490fd629f44cc803b176648441d0471f936e2014408441784662c5a0b7c893100a08cc5eb87b31af2076c6d28187082e05bc5688aa3063a399a20bc6570c12373a0b7c7b3118620146a68f9d0466224c6bc8bd703b626f42fe84b51b4a185c34f88b51b360ae420b871f02de207c6a78e0d1ed22b5a4decc3515a90ca657a88931f3a282c1198329162e17f46c388af911a2acc18e8ae08653224c7ce8a0b071a03744618233162e43e419491a5290a0eac2f886710c1226f4849872d23e222bc675432986523dd63348a7c865317f46c3888d2682026c3718b4326522b845a48a7d239654ec86d832906561fac57f86a52825384e2fe86a52121343659286df1a1932b608d8b15161a388457d4a0b871a037411988931f3a384c7ba8af522922c5c6568b4314162b82656c18710ee3de456e8aaf14f20f5c6564f798bfa3de421488bb103e0c5a7bccaa115a629ac0668f189eeb0e3406e8e1322923e74449884923de2bd436087652652150404d88bb18262a6453e8721160e00ec8004e1381ba2bd47ce88930eca21247ba8e1321c53dd61198f0b95aa315c5864e13886210cc2fe8b250cb61b7c5e1872111710e36447838c992b026c727438d95ea03747098805071a224c7858c949d63207c10b8b06992b32543e0875d15c23ac45594f0b81ba384c1c68893136e3252408c8112469325664a8ae09c272b2c1c68d87112608cc7098f9c871b224c722838d01b93b468688e4e871b3e74119812b159621241c687650136384c4448e4fa10226aa709cb170bfa22341918ae09b37366c7684dc3a2c62aba6bcc9b72345359e5648b230d062b7a6b0cadf1e622ac26a9cb15156232ac53d40718ce21ed40384d11a12e404a48fc795123d170618d865b292a3ad439b88d901e6170266ac5770d3931fe04d81dd2a5e3d1a5b4c6ed0c9927fe4ff8b69107a325a5b4c9ff1ef22e6a4ffc50f1f4e31fa4dcc6710f1601c45aa46b395c62b34a22832321a21aca232c1af13bd027e232809f08c519660e58224898f397c32c44ab933223d4485807f098e35e222fc9b91c1a54bc8458999129e23e439785fb1d8a223422f8427097e27fc2554395872a079c762822722a1247e32d8dc3137217eca83952f133223e4213888d1e021cdc5b488d52a562e242c8891e93270724111463591ea260c7a380591326354a23fc63508fd037644780dd1126318c8824cbf8a1e32fa527ca4f12e932fea268c7f992e2daa631cae12652444498286db16d5313625f8cb2872f1f7c3f08669175e0e5c4458cae8e871cc47f542fb8e860d12067c79f073217ec41488272a7a369c7af88f911ea0bec06780c7097930f67068b269807223485c8bac96eb300c5e840dd911e0372426c4c50bf6422c72588f500fe2da234ac6f100211966809885882af1a940ab86188c7717f4263901880d701ac07ac6e901e90e8e1b2888d18c645d412287ce85df37e4390429991120c6c19292b718990376119889315ea2c1c5a78ae1257a2c5c99488bd117654bc9828c1301ba0a6434a8a9907460bdc752846521320f64428941311de13042c3891d1ab606ba14ccc1315ea54bc45d87ab117a4ed45658e99064643444cc829918fe000c2608bb305dd0a6684a863b0cb22dd206ecaf52a5e2d0c2628299187a213454c83a305ee037463f484d9686131445d881f15ea08c48e58c7f10a21194427884d1ace234c277930698ff304ca978bc9133217f48168e4b16e930f660988bb276a2b2c74c832321a2000c5e4899901d217f460dc9ed11190a662628c132a5e1eac2fd8da71c96186c03c899911ea01fc49c8f0911a60a644448fbf13d92dee352917a96cf12dc2134335911a2c1c67783351e31217e5dd86c7207e189c0b689d90e5a12b442f877e846708cc73c49e7818203a408f486d964a35845834427863e21b2096c12d084d264e1f5807e8daf2f046ba850f0206339c65f86d70202010c90c447f9d8a117a1e2c005094a2842196cdb1030e0cb45778b3715b62ab49be83d7078a34f4231812f0d0a28144f68e6c880f2cdc3d28b0084c730f48e742338d8e101c336823304c6182489088931186223c8b4847f0e4d203e5528aa91562192e3018992886f1b7c592427995521b7c7644233880e4484363866d0c4e098c304823322d210dc5ea91090e4a223c36d8c970de6224c13c91a689a72a943358a6684f308e413c83b706f60ddc3258c1a886f101c89082630cda18248b482330d8e189c449880f1252134c0088b670db610dc2ee810100c2279c8d34b67a87219324f3c50f176e50346734437978210dc327480f84c6101c890866d0c1245a444986c70c4e442439286db111e4d02367d0d914d910de36d91a6882b22b46048bcf164506465118b250dbe383486a8def0c0625645a18b07032213c47628b6714f9101e44791048603544c8fa42638d8e098c3398301118617c40cc872d02da18aa180c2630602223c4498e45261e55149824301911e43ca131c263111e224c20388c30d8e08cc890866d1c260c0440288b502e6402c0cc8b8d17ae104e2f489e68603) (ReplayFast.packedGroup 6 0x1b3420780dd21c20ea405b90df26d23b0221bc09902260644076840f01ba231c8708c8b075231ec9c5900f03724da2207c89313a62b843348f3114cd0aee6e7809881db026432b8dcf10ee0cd406e83ad118e0aec39186cb01da4584ab1433581ba451464b42bb81ba0eb42f285eb086d044e0c88099066a51e415d80dd118e1b1c32b81132242366c3138e671b0e4c0c25a84dd081d1a267fe8f58866b02640c882bb0d8e195c06e88c7066a1a2489086091cce24a48a280108d13044c04c4437aac603b219ac0dd1b3633dc51142bb8d8e03747308c8b07524e2c72b82bb0686288a0c8c88f013206447ba8b16832306449818b550132195c449833515c22d3c798843722ba44e46b08a9f1d362a0a21bc6c701ba231c9c587db10a6439445c43358132195c4de86c70c4e12d489081912606361c5aa80dd118e0cd47338c4f081f3c4c3ed8817171a13bc34443358d8e03749c5801d01090646447819101320cd405b87fa866b064421b889314164a0a0c8c88f013206448ae83351b9e18cc4498f9d15c22c5c33485fd14f241740558aca866b02640c88f9d1126103c5df9120832303744638e97016d026604c888f032220fc44983350a464a0c06e888f26063e741d69145169e319435093050db6108c1bc80ed164a38a408191bd00211a8636f90d520ea2302291c6a10a450cd6447819106691a8606e840d1a5505fe0bf89f11d1d14c619185fd025e03a469941cb91f2266446c890b0d422e220c8c0dd0132224c4478b750321067681982cd1af906463b28f9d1126223c0c881cb065e362c8ae8b4f162e4cfc2fe86e30dca2234570903911f224b40ce8aca8397223c7ce81911d222acc0e583918bfa2c5a0e5c099175e223c03886331f3a224c39d8c1b1d864cfc37186e515c240e447c8a9915960e443b28323204a439c6368b07111a072c01d84ef11fa12842984c1baa0a03725d7c0dd0132224c44789bd16eb54b429192828cb31eb4543452381ba231c2068c8b0752080c7e481b9197902664478098833b3bdc32c902481c7299c5418523154902665a1819d03222d3c0718b1716ea361c67193030f3e03745598b491cda0264570820f088232748538a7d153218645d78d1a96eb038c58b8ce317362dd45834b9b898a4232071c79f01ba3e748708c8b075202fc58b85fd0d762e6c9c58d87102e038c9b4900e8e331ef4a54419d833a0cd6449936684e722344cc88f511f227b45e882732a5506765a1819111263e745a78335162e17f47ce933f0dca1b8c0ce871897370374206888d279a0d4434f81db25624e2a38cd33f0db62b8481c88f9159610d474c8b71125a0c8c073881f17360e8a19ac88f066a35e47ce468398361d2a19ac88f168606443418719169e3e7431b8335156530f61ad84590dbe3d0c6048959084625542108f308b732c9c36f8b19187a30247e28d0105a216e40c58720866b2c5c5ba83351649324655385fb15512dd606e8cf70ff50cd63cf8335111a2c1c2628d911e323e1472580c714522dd219ac8890669306e3ed874717ef39ec45a46378bfa381a079d03921a210d46a18b711d322f247af80f30c6e306a50ed08b063603d43cf8ce91a8254f439888f912d623647e080f305d91c66447871883af2a9c55486df03ad1c660c88f9d21c62c5c2fe8b251dd61b7c5a181d715951a0e0c880dd118e103450e868321c2322c1d48cf71f9206e49b490df0086403c8f5938b19e61c6438e8c910a1a153a50ec0dd111e103446389bd19160ea47ce8a1d2716326415984910846438a50ec0dd0752322c07187cf0b5e403a4dec88f086f224c7ce840f886e4cfa0c8c0dd118e1b1c0c88bd5137a19b4455875317ee103a4dec0dd032228747ce888f137a54b46bc49bd81ba064446389bd111e1fee4499282824300ec2168121036203ac3fd4191943a037444788c70d8e0644890866d1b3639847338c4f1e26205c2ee92f10c9d399e33686271156442439186f3188a2e32730c66d22421b1c06e938b1916037c00e94ac9b3719b430491210d8e037444786212ac6004411c92871b36313c5e08f13102e17726cdc0dd0c42558c3368609002208e49439121118e22ac2ee837e83233e7444781911af34c0c694ce0d164930d66c3880f15c20c7444686031649064661a8a1d01ba223c449819119ee4a0a0c8cc351f3a223c0c88ab2986b28747ce80dd111e231c363938b19161f6c0ed82bb06da3ae461a8d8718ee1d2c59094f1168131de5938b091c422d2a61ac0dd0752322c74b87cf0b5e081a50ec6c701ba231c341866d0c4e28745ea84e311562f5e5fb8f12943b1a0c8908893111e28749b38bbfa6862aae310866d1aea398250ec6831126223c9b38a0b8cda1b1c06e938b003a189c60b84e70a2a50824decaab01b91a0e7ce888f112626f45658683164926f655c8ad724b243524dbc79915f513a675a84e911192626444863b13123b1439888c39fd624841a0481183d20fa4694474587563fba1aecb890bfa185c25f8ec518ee0d7238fc83122cd13fe27f81df19dd18068688bc886bb17f41ae44ed9e66185a20bcd13019a1d121c6c6010bfe23a402e896713ea2eb427f435d8c3205445df4329943a0d72119ce9901ce362206ec88f1676223c06e416f863a0f5c82b8cc081bb2bd406e88c3065220147ce838d02de)))) (q (q (q (ReplayFast.packedGroup 6 0x1b66f8831f06422dfa018c09901ba00c42068e7900da201423d938b1932080c841403181ba39e4036810f0062024c04c40319cf201b408786c7006210aa087c099021e00c41d982c300da201406e8e79118e224ca118c990f2e0c3c0db871d092233ac22b42c381ba39e4463806d1126043c89c915d100a223c45a83d515662c5c853833e821f01b473c80dd100a11ec43b888f021e2c5c85386ba821f01b473c80dd100a11ec43b80311f3a223c46388b51e2603bc1c7836308fa06dc3498f7306ee043c17190110ec612d458b8ce3211903be2f786770c8e276c0db8481263619f2036ce790586223c04c80ef00da2d0a077c0dd081a00c43638cd726e62eec40580df078632e41ab406d911e00c454c888f11262b8473c82c30132223c7ce806d0d3e326420882950722417458b8a7d159614c457f406d9cf20b0c04c80dd1f3a223c9c58bbb037203bc1c8806c81df195c7c5887680db39e416180990716037420c806d177605343ed80310802223c7ce905d066a4fd44468473162e29f45658731160e18ec298805d1e1101b606e840d00da43fc2238c9701dd0e2e1c5888f00622a621c5ce79058602647ce888f071610446e78637164a1b7c72c44118d9a0374018806d21c20ea487f956326d2437c9e290f5106e43aa1c5c88f11262b8404c8e7905860374463938b177606e467f86db029a1f6c6e787a71f3a18dc447905d066a4fd45928e5900da0ea44358a16866b0374444832306561d2c3a481db03ca2dfc6458abe8587223c5a18031066a39e404c8689111e1b1c4498e7705863f841c580bf2272359454c44018f164694a548540858739dc0188335111e2a6401880dd1cf21a2436388c70f4e079c161888711161002161c03101321a24161438b81ba1b1c463866d08222eec45881b919361cb464b887307150b0e449888f15c2079c7ce80dd1cf2212444786c708b20c742768bbb0372073c5118a7d160e394c9628edd05862c9417590ed0e2d13b60f380dd0d8e231c5fb44118d8e037433686271fc24dcc46388b51e26104462786990f462e3423e86930de648bc6224335911e0cd2200c6830e990e1605a8011036e124a19ac031153200c4344889316862c5c5598ae114fa079c18e8d12832f17f4276416ba092079ca94408f963e2ce47108b0080db03741d48c8b081a2314018928709220c3c0474031813200c44b1833501ba026401888050f823f446c788c5111e0c4470d91151f3a24dc0cb8c39174215e445a806d0c8a15f49fd88392a3e05ac64380bc866b037404c8031100a1f047e888c50622386c1d69563092232845d04031866a223c5928f9d0dbe180c447809901ba10040188335070a288c72c440191260cd458f83851f3a223c36f933e832f0374462840d075e2f942e889c31126065c5dd877101ba0c4446287c518722e8453a438581ba026419a83ad070a1004447880d1b0e39e401894851f3a32b440e8b4115be2c1442f88af01b920761c2888f0132203419a80dd1cf200c47ce8cad0c6e52146c38401075a20745908ad715fa39b455488af881a4dc240ec385111e0264406833501ba39e40188f9d195a2074583485f995a203c18e8bd6901b487406e440181ba0eb42008441205d0e1606e8099066a223c4498f9d243a0e140188c3501ba1034406438581ba0264447921d1f3a0eb44498335070a2c946c38603115d0e1606e8311118a1034042880b14e90cd606e809906220e1419a88050f82223c7e88963126e217c036493781ba23144028e1b1d4d217e04c8385066a258c3e0880501ba3f4446283111c36445449b88390daa3a9c5b0885e92c7037446287c1111e201488a8963177d0e1606e88c5081a0ebc2e88be51386065c5dd88b506a207f464c81bc866b223c19a8b3a80db037418887c5118a30e45d0806d2aee22d49e782e526ad0cd61c280dd013223140188b9b0d8e19b489093730c4e300419a8c9b0f453006a108ec718892e6e7ce8099111e2c5c06e803110ee2d0c2fe80dd00622e6a5ebc5fd27e92f568e38ab2977f037418888c5083255dc7e882e50bde2e847418f128feb06dc2248496870b02641c287f51675217e6438eff1b110e1604c87bb01ba231401883850d8e19b442f91d50bde3c4a1c2c0990fea2c5c04c80dd00620c443dd8baf22ba2efc5638a79155e224c56e84350132037401887bb070a30525dfc09901ba00c43fa8f9d10ee2efa5bac0b509290e161c2820f16e92efe2fe8b9b97362c1a5d7c3ad008a328a5bac1db16591fd606e88c510621fd48d44a0b8ce6155a4f8d0df1d8126f626d804691fb558c7de48c1960a2af476a8ad2907f23e450688fe902f29c41cf8aa68ff7000c5b846cb83c2349a139d54f063635043cf86e30c76384c2fe82728d430bac4aa45e5958a29dc8578b1e8a473a4c45e443796862c1c8538f908467350c36d8232881f32ac5344305958a2b6c76f8b7085771ef471241919646180c6e54099911e0262076c9ed0e91026659d80ed111e224c04c852303224a0a089cb190cca2c2204cc0990cae03b40898893111e373c43b8071260a2b8474984350cd229a20c8c0ed01ba026432b8113111e231c6e7887700e230043e193051b7a2d8421181b9193612541828c968227037446386c717aa189c6e484e317ad03b644780990322044c07682bb086e) (ReplayFast.packedGroup 6 0x26d495b861e81c7038c20b878f14f619a406680b321fa440a20bc35b0822061c344839f0af629ec3ed872f10951046a9e8ed71a461044049866914f62994397882b2196363479d8a49125e29b41118cdf1335038e018884901c62a020e1c6710be2483c3968713192d038e0188b4d0e5e1e3c1ad86330a3e20ac1bb81c30cd20e7c3c7953d0e5e0334446953b0c360c8425f842711aa268c495896929a230b433f899320de341415487ee80db373c071842b0f1e29ec591839f0bf6105c7c28ed700d910ae6918ed701260e7c7ee8a7b0bf63d047a18b8281273b5c691953d06de221c444872f00be1cf40498a7a86df3b5c69192ad06de23a2071c0311b9e2a042908b4d16520e7c066878f0e5e2234676831f06422ff427e8163097e023421388d5123623e447287eb00823ca40924039801a2abc558842b007200c45588aa51b864ecc55b8bc7155e13148cc87db19de0a9c5598a6701c6457454f8437048a0a6444590bf17061ab40658f04853336444468df1053110de5338aa51562370c9d98383150647743e588c91d2a356a071caa5098a46643ed81db01c6061c0d9868881c700c455b8aa51b1a13148cc87e70fb60a9c0ed884901c609140d98aa3138e34d44858b83127a214404f41b391920c441d687f504da20d411688572535038e0188a67156e2a9433284c51506038c0ef8d5b004613d44ba86ed11ea21442924039955e0034558842b007200c40068dc327662adc8ae8ab110562abc8658a9f0a3e299c3348ab3086e091404a8aa318b6091c69a804b24da2e0a04ac8c90af60c444cd87db1902207c41a81b3012910de0068a9f15622a0c9c68fe880732acc01c81c38bfa225201cc03114ce2acc1ad86710be22ac46e193b3155e2adc21b8245178a00e41c0818711920c444cd87f5106900e6334888d105636348658df1038612d42ab854d007213bc616938f1e8e49b423dcf6d1179070e3a69199054e070a21bc03114ce19a49d98ab71b862234558882b155e432c3198689150637c47c188e91706259c42884ff156610dc7728f0f16fd10de30b86a3112910ae0188ab71552324432d8f411ade3d0c5c187e9269a295a20cc69f1fe90b0e58d82c3154d10463d381e72a7a3b5c69190cd2a5623a45bf901e881b00c45a38b0b29d254f4012c031153a4b9c0128ee9175a3c445be8f270b220aa47f544019e8609721cdc1bf10022a121c8caeb071f295456043738dda193a1b1c0b315a90376351908e801b00c400680dd06c5079644b8adc81bb03740f28ee310ee0034424838f06e608fc44a4373819a0dca1c7c0311dc62a04066889b1129079606e8377015a22fc3768b6b086d0036018800d22ba03744248ab7155e2a9c5338a9f0cd22acc4188ee3154a1e948f081e50f7625ec1078897204a2a820f2caa5098a1e9453386690c661d9454180e31ab6008c27785ad12ea25dc3c48967041e140c96285ff03ca392c485416b8dda2daa006c03101ba05ac006836396360b0e0598b17112e2b52006d1490586341c44b8031001a2b740598b46801b0d8c0598a8714d6003456943638062500c54042c3a292075e16183768127024c474416b806203748a488770c661d944248ab7155e2a9c5338aa50f4a13148f08ab31a0e20c454180e31ab6008c27785ad12ea1e247d38ce712ce3324281849b020104861ff8b7481bb03746e7812102d629c45868abf01e2435444a416b8062075c06e915d1b9e0d8c0b58b4686c7075c06e8121106245746e783631a463b5c1c880cd071d0e465398a691a5a03d437e9494871f373c1b9d0fd11290d8e0188dcf16522b3c540852101e20d8ca1f8d6886c700c454080cd063600c46398f19153a266c58541d781ba04845578aa71552324454f80f503ae2252090cab3162e373c1bb80ad22ba228c1f983f5049e1aac474812102d729e45908ac70bf603c40e2412194fa024e066802113ea186c68c809281bb03740188187071e341c1db839102422ba45898a7116362a3499b839b07da091c5b684010f4e02bca58833d0fce2bec18f88ed16fa2362090c38f0722061c68383631a4602cc1db8849080205ac0908a9514f22c845b6910106e6078c621440190621ee4724897b2282142411b924900660de4211844d07872e04568436380620d8c5a3439180622adc5518aaf154e2aa412395071a5a271c81e438f95660ddc1c5c0ad16da2bd21bbc03116a10dd60188af11f4a2d1a1b1c0311b9e2a049738af917fa03345c3433591920c441d687f51839037601884591092037468388310d120cd4a02854106c604845898a8d14e24cdc57d8ed7219a00ec7b241218062373c34494051a4605ac54a8a7916422c0c0668f850bf63d0c63784b7024105ae0188dcf280a1504691868902d6414c76b805f1822079c4748f4317860b1447a43638062373c2a09405155e2a9c5338aa9154a2a0c07191e11ade131427784f106ea1e2402e91d2866b341c344883111921ee42f883071c9225ec8a0888310f6558c284820f046e492417487db190204e401981b7034e1bc41718363117e2c4c19a8a8c86c700c45a38a9d066b1e9c0f3825085c700c455b88bf154d037601880dd008a043ca028b17058702b421b410f86221eec65240dd95662c5c0188cf716a22d0c54c90a7015a41bc4448c728133226456e4093911a)) (q (ReplayFast.packedGroup 6 0x4b2a02fced715ee2d2c865872f1056292202ec03116aa452c0c3953d1bf62d4c5a6805f1172496c45d872f0fd620ac217843308be23fc31a8c7f048a01b201ec00d004a00f40c3805d00ea1e7c57b83ed0f3e29fc06682fb114501d601881870126199403a8b6f1a622b9ca5194e502d501d632d8af7164e044c878816a80bb00c4012803d030e1d94006945716a62be4a9e83992a5e0174567943f06363424aa78c131e0223d403c88e9125e24c4112405d80620034012818728ae2d4c57c8b510732017403a89ff161619940c188d31832262407e4075806254bc59493a3019e541c6d3884d1172214c47085871c710176018800d004a2be45a98397150100f60188ab7001a2ad43ee80251a621a8c7768fde804b00c422c800d00ba00945aa807502922d1c5818b45168219949e38d151a4602cc86090b7117623b402988f111be242c0c788e7132a255c48e955500ee10fc50089bf2822088429984f7007a0e1c4f340779176063c332807720660b3442c8b910eea13e473586a30dd50526018802500ba0034139814880eb00c4006802516aa017422c851f065205245a38b45168202cc69190c1216e4f1c5e7890b1172063c4a88337087e28044df9411204e1dd442c81dd043601d219bc0772066131a194c031001a009402e8273873e50720a4c03116aa116402f80930cd2507202fc03116aa37ec5a98b4d24b622eca3b88b90e5e0524521818f0b6e12ac1948f0312a900960188459001a00945a3805f28b201745818d23168a430485b890b123255540598add04e62b1c6a0954f28223d7c2ea88d710a60bb644a80ac84e7016c54a866714f1075e7068898804b017c02e800d004a45747db805b04e61bec0eb4273a8b209cc059913727ae0cda139c03128b2046c58594e916a6148419c8f1918063b143ef87e10e850096006805f28b201740128273012602cc08990b10fba4132139c03116a22c2c332827311290096006945906b60bb4012887701250096018800d28b254f45a88b0b29d21bec332802485db00c400694590236024c58594e916a610342908b2908fa186c60195071e8640e4063902a80bf00c402e800d0146017c5a38b4505da2b1c6918031168e430485b8d412a9e242c81394111ebe2c8445c86e302d50bb63e48031168a2d1c28f80b31a46430456e805b152a51e405c8b2102d627fc95188be817317eca838d111d0e1002051d15d19ee3eda02fc00d00be19a4051816b09021a8c69882e0814700c402f865b001a4e8c05c8d310d462254592405f80ba003402f816b014609cc4dc809284e700c4709863b0bfa515c5a98acf04e6235c0df954f0636350c1ae88f5111a34645e840a3806205ac4ff92a3117e2d4202fc00d0a3e1d9405182ed01263b5ca93879f00be525459342ed80622d4c5948a1d159d028e00680a3012602cca3c879f00b62b8a051c031001a2d4467b889725c10176018800d08b2452c55b8aaf28de2ad43ee8359154a131469886ab0d5a234c7c88f0911461ccc39882a51fee242c4748a4b048a01744999039095e02940518277155234041768a0114590d66018851f155e2adc0068ab50fba51bc69886a30d561ab43078359153e05ac554865b09db350445180f52a0e100447a82a112ea552a1acc031156e2abc0068ab50fba51bc30783590cd2299a1acc031156e2acc4ff8aa92a0e3d0c13d8fe8801b00c4161800d09e2003459b800d06b21b6455684ed080e024e76b809300bf222402f450386221eec5d7435986b20034278cb9d155912060188a8086b310440068359166d10ae44b824e86b3003499c800d155a0d64006842b155a13b49348ed7015a3b8c240805f09e112066918ed711160c7c190848088570034556842b26720d667578ed706b2017c281809286b3222444583590a071e3c59c442b801a4ce40068aad085613b476b805f09e213d67718b3a80bf221c399805e89e333a458f44ed801a3aba252cee316a1017e398805f118510ae0068aad11160c7418d831f064210ac23e8ed71a4612065bf8b990c3511f60188ae500b62b3a215caad085610de3d38a92885700c4445888906b22cfa20bc311133623241d687f504da08b465d912486b354f44468ed71a460d62006c00d082300c4161439d8f1e36344158ed709f201043028607185a222c3c98b8311ea290447b8df311c60e7c01e436f9d8a363476b90cb01661b7c2ac8c0911d22e0c50888d1094a44fa057c6050c0e014c474896511a21324aa940418f1e36344158ed7111a3b147a1831b064227f45c1864123be29840f3839d015d00e6018836f168d003601c800d00810dbe05981e506e901063e48031168e02cc56e8a79019a43f444c400d9092003401c8041290a105c208872f290a10ac43b836e8857348ca9e8ec5073e30645374411960a19942628411110e1ccc3988f1923c23b5c7f54417806252144248b0b29d22d3439784118cca33bc0f381e103d2300c4458c1913ea013c4718975147244640b08cab0079038e40f929a812754f41b7406d80621cbc54e92e71aee0232020c51f0072003403680e322ba010404991a50f1e2b2452a8af3012a2d22049c51f0082104476b8d232a9e024c3348a1314f501060188a81169a2b3c33480cd0f1e1cbc18d888d1db654f488d85ff1d0a27d40f381e911b2238c020905111da) (ReplayFast.packedGroup 6 0x6bc48180d285fb2d1417e8541166e00c41ac8b4685fb00c422c8a95168a2d1c450869f0d4e1aa459b88a302920fcc58188f11216250448c955514f200ec216833b1285089e0188b47015a079605981e48263033c0068131044e0bf4a3c87a70a822a4c1ac829d96da2a2208cc29503d204648bb8f27017e0a743a74359976a052217ec7650c1a02cc003802980522a1a052c8c9261a325a003c8a10d521a9c76b88ed12be23c44a0892f11d2242c5b681e720de001c16288871452553c5f88999014a1b8c8694227806204c40678b5321522a74973945d0ea2221c4448b510e661cc46398f3f05fa089c57c88971639089e0188a9d08b2089c0a842fd806216342c084c30d0e2c2c36f8ee31651089e01883df1ad505460ae88f111d224e44a688d107f202940e883cb11760b2c13b4131819e0034306822705fa02b409887a701660e1a098c7e70fd21d94059855911e2242c4748941123224441ac83ed1456026c52a8423086226642d586e3117216d40a88a8514b606bc5d283b702623ef43478603151d05460f38d05067a0544445868e86b31fa43f3855911da257c4788941125e2a2400381bf04a10bf60188227019e2be458e81c980620bea06bc1c901ad089e0678765001a183422c8359044e0e5c05680b307360e1c128c7e90ab21f9c478894105fa23b44af892f1216079c00382511382553c109889f133228343718a18872f00c4567954f037e1d945a889ab112e4aea1acc7db28f21e9c2a083671525089e1ad8459019e1d94006860d06b2156405687e90fce02cc47888ed125e25044af8387000f079c16282fd04a2089c00389a90e66394c264874c870f225c543435980624b9c59f8031153a2d4c3ed835906ce2c2c1c38a590546394c540438780620da41a28159085a2a021b4c03101922a021b3c8c90f7205242f88f5522ed0d6601888c9153a1f6c2c7858b16a220c403a8b0b1ab62a02194c7b90be2282a17dc89716a107260af81610689035e4c286b4819f00c43b28ab7155e033c54f80d7048a07241688f7a80a30b4469887dd114635043cf805085a334c43ee88a302c235043cf88d70d4e0b4448582fb0136017a168cd310d4e35043ee879f054a0a845bb8855110e222439890d100be23e44a789ed125a157c8ba836506d222dc73741c99ef62ad406b8245019e2abc00682d10062544c5518a9f156e1d9455682470602316c45d83e30cda1b6c497864f01ce28bc1b382cf03920892168c03101ae1eec12280cf153e2abc55b800d06220b4419487a5154a0d64450435d9782453441c43598d3e2ab419cc1cf1166266a194c03108b22adc3b288a1155a1a9c35488c911460bec14a8a3f15422acc4188d831106019c2f481218372048217dc90b149624ac1918435204a42044c8822485a300c406b87bb156e1f6c056883122b62ab206bc031019e2a7c5578ab7001a183454187a701ae1f7469882c311460584168824717ba35ea168c031156e34c454187dd11460b0c6a087a700a305843ee818311121ccc868805f122624d44a489710d5e014413b83f7086a00bc74c40d781ae3dea09ac4351da1035e067838300622ad454180cf153e2adc3b2800d0c1a116406b88a111461a7c55686a70d5205245528077026a0a941508e5314cd04d609a8a4a81af00c45578a83019e2a7c55b800d015a1fa43f380d7114a2ab40188ab510621f6c22c8ab70eca18344648075154a01dc16883e71fd10b4651081358126439a06bc031156a11645418a9f156e1d94306869f113e2ab4354814911da2a9448280770126035c873889725ad024e335803b0125033e0188aaf156e003430680cf0fba34c4451816105a20bec09a81eb80622adc3ee88a30f3e00c402d8aa120722adc1f28459048a05843ee8bdd10b633dc0f58aa485f700c43cf8ab7144a1a9c550805b1546091ca97809b1216017a168c0cf001a2abc5418ab30062183455b8895058734c43ee88a302c2235c51286a70586292c474952f013623d2161c79f054a0bcc3a8885b127e14a47ae413591324822067caad0062033c55b8135114600c455b920904e7225c559413580622adc067800d015a04d444a42238be21ee45f1413595462ad43b2809b026a2a9403b8aa90cda188430480110582225c4d58429154104d68a4889704f1033e55a8aaf243a2a0c3d38aad00622a0c55a8aaf156e003430680cf1142228c34f816102922a9409a818314ce134c11187511ca6130c15089dc84470584152874117ba3bc20c1c1610e964adc15289dc826b00c4552816108b22adc3538a6709a600ec09a809282931ee43399355008620e42f38dbf01fb0c2400840cf80622ad44648a83156e1d9400687db015a20c403a8aa5019e01dc44a40cf954a2aa433686210c123e2453384d3002213bc01d8a512689024e48588ed12322414aaa80d480ef197c3018c091c1a3d0c87682d10e4101d62f887b910f501b618d90d11a82017e4cc8f5f183e3d22012c5fd09d10036006805f004a00c49c9405f80620b0c0128b37004a2ab402f806d030e45747db805b1f3501b602f800d004a2ab499c80930f3e2cf202fc031167e00960128410807b31cc2af8039814a1b943474025804a00f401c8aae80bb271c485882b183e265c49587371ec6088a01ec00d004a00f40188b552296061c02e805f16de))) (q (q (ReplayFast.packedGroup 6 0x4354211803f01ce0ee400f92ba82a300c404b884905f64b82099c6091f6a04ca01fc6030dbe197c7068c091d8a3bac4ac90d51ebe3a844aa4009812e033c006860d0a3e19cc01f87bd001200840a8807f254e2bc404b80cf164206fe36f85592182228c8458fcf20890546006860d019e025c28f8009004200fc3de867314f233dc563807f01331ebc59040218f3e0262004c031007e1ef4006867300120084594807f8c42143c07f402180623834604881f18ba50fa004c031001a025c5a38b511092515c46b803f048a033c3b2860d08b22a0467b8acf06363504aa788f911ea00240df8d6a801301fc66180c90012008439f8119941a223201fc51f012e2124067800d0c1a419c798803f0132035e56e889716850266860855911ae2dbc3ee8d310d4e23c448588ed128225dc4af85d91b763d2442d81e71fe500fe018809720ce235c28f80cf0eca2d1c54e92e7013254bc17b809b11f2095c47a899911ce24b401f94b113da260c445831b072902660188b47012e419c0678a9d16a24b9c4248f31001a19cc306800928ba3ba479f888711121ccc39884b518e602fc0ae86290d3e45dc14a83f902a2251c2c0891121910026018851f0fbe1f8441280d71112222c18d80090e9a2b3c24f89ff190a1a1a04bc09900622d4c067809715ee0fb408c889524ed09c60598ae28133026404b8119071622640679209055e341c72280b30785089e336839a82cb1adc39281650d3a2254a148d850c4d04c6018943f25a9026601880970232033c04c8b4715e22db401882ed168d026608c8097019e0034306809905da04c43d3829c826322845b68ed711462a2486682dc813300c40678af911322c7204bc119019e04c404b8b45166e00c45a38271210e026204bc1310232033c04b8225912a2cea0dfc435204a304c4c889c8812f025c11280b311322b8a04bc225001a1adc3dd921d119209c404b86ed0c4219b41cd85f706e61c8c73a85ef19a9025e35b8339012e1e9444c8776812f1adc19c83110f7611643b2860d114202cc76b88a305fa0f540c182dd110e22242c6875103b62cb4107822f012e089c0df88992955025e5608b2506ca20c42118096844f3d0c5e189ab133225549f680ec844b00c400686b716a61eec90e8339159e089c3ed81bf2a9e0894376866d073617dc3278fb313b20da2112c03116161e94567831b0f7609143b28b290cbe0e3c1078059165a08940ed892b125e2df41a088d500f21b9c7ab438f806237aa098c119019e04c41c743db9e862f0ca08438f80622d1c0598098826304c408c80cf001a18341c582ed086e228c4508ed7071e3ba4549438f8b1a0b721c5c119065b00c47cf4131801a046406786b7065a23240a481310dda19b4326864f06eb1c8c39385150bde06e427383698bba18a2196c11911321a6a098c00d0d6e18340a4854102620bb44508ed7065a228c16e84c3112a0982196c895160d04c601886b702922a749738b2916162df432f8131150233c472994b1065a01647748f3f11b2130c15088ec865b394c15183db14b104c601883691502341401d90508233033c0988119065a2cdc5a2800d071619b41cd837487172d1459086df06ea341c99a432d826204645a28b37001a0cb4590866d07362d0a196d21d158e1b7c8578a7885fb228434f83391445046608c8131019e02cc17e838f0716286c683889706590e3e5718af707da225c93b438b801a0e3c336838b07371eec2fb88311dc241ac69b91fb192e4534327438f8eca00341c783911a0e0e2a1c8c39b00ee0e421cdcae714aa2af21c7c765071e2db45758e3f05110e3e3b280ad1a0e0e6c36d86df071e408a1cdc8971b610bf608c80cf02620bf459e83110f760bf43b2800d07363c341ef8fad1a150f7e3ed80ad23d220c46c18e8b0efd0e6e7178289163d0bf676b855901660bf41cbcae306bb225c5a7433b964e3bcc14442fd801a0c4446482711142228c34f86a707aa0ce448582fd0c4219b419d86db0dc61b943278999190e0b04008433b86221eec45c88bd103e108c8ad8d37012e50941178b2c85fb1d945118f870513180c36f8e0d17863d0c4ac872084e31eec3ed80ad1062456a08cc131019e003413882fd00622be45a9833b165204643d284a5161504660188b3f0062026c3dd866d0c4217dc1ae839b16161b6c371864f1502039c3358ccb02320e5c4cc84bd29622e9405081db07ae08ac5a8828915c90e5e01882c1037e00440818ace82330fa408c433b8062180c36f8e0d1812207c211943f046226b41bf84ef0be90bf60188b5302624874567800d167e00c45a9822705fa45dc3fc8b5085fb00c45a987bb0eca0ce4585807716521f542fb89d90c4d09c60188131019e00341388b3f00622be45a982fd0f4a2c2c1ae8b290dbe0e5a17ec03115f22d4c3b2809b06760bf41ac8b290faa0d74585839b0db6193432784ef1502039c3358ccb14b2163c2c5852a873700c41cbc8b918b6207c18b8ace85fb164417e435d8f7619cc2f88fdb176e0d7465f43598c061b7c50c433b806220445a88d07159d0bf60188af916a629641f5815b08c650fc6838b5084e300c45a987db243a2b3c59f822780620c443dd88c922b6221440f883904e22dc457241318062033c0068131168e089c17e8b6d15e1034e02681e305e23a7c1a284670642) (ReplayFast.packedGroup 6 0x254a42411981662b7c53d85591dae11644248095160a01dc3358b230cda058c08c81e111421a9c46f88e9123a28a4aaa94b113ce076c0d98ac883c31f9c39f88e9296228a208cccdb023223b20b1c66d19021b240dc83ff014a21c208cc119111a1b2c50641198636109c5648b7d03b606ca07fc6ed00b2427c209872281c319b48a282ae816300f4056800d01c219b405888a10d3e2cc2070c03d015a00246c3800d0c1a02c43c788a117564adc45182a505ba1e3c4158ab302a22c92058c009169102be336864d192e1c4c92a40978be215ec14f87db165d01663368b68807b00c40048b4d156e001c0068377007a22540188af90e5e1e3c4158a43156e026c03c8939112e008201ec031169a0ddc01e866d00b22d4c6fd89f3011b375c45c4059806201645858895006221245a6872f0f1e20ac521808d17561d345be87db0b1e025c0bd954f0dca02bc0b78acf117a09a412f843923562b9204bc8e111f2269c2138096811b00c44248b4d0e5e1e3c0ed81e1015e23bc47c808d122a283402784c3256e223473680b10b0a1d22057c03106222324aa786e5159e22f41d681b308461fdca43408d806207a40f08b4d0e5e238447c89a7141a1fbc4468263084d016646481c3238215ea01ec031169a1e3c3978a4306ee2ca401e8b531bf627cc5e788b9031e11fa01ec03116522d34397878f1056290c1228849007a1adc0208c2f1e3a2c2ca3b865f0f26238447c837d134e24b40468f471326078402c874d0b1e025e8cf87ee811b36ac45b89d0808319cc4cd9355106900f60188b290dbe3834301881f1336288c9a540078062002401e809701fe001c059889726dd001e00491a501660034003808d00820e1c33680e08083432c397882b1486212476b860d0232079c07086571716284c0208aeb1c0a29ca020c72f073a02bc02041199dae2a3c5448da71ac62e0c47a88a70915038605981e71f2a3012046caf3152e03846b140079dae469430688c9000e058c397882b2196092441a808d0f9605bc3ed8c8111422eac451814d13ba0784198811911d909263368ed702f606dc37a8b830e4e156435b416f919220d443d887d0bd203f20b1c0b3112e2b7a003d1a5000e1cbc41580b31eee22540a8c72f0c062234190836e800f1164424860d152e079c162889504a2001a07fc09701fe3fa20a4d0bb20f223a2099c6a1181103fe018803d00124ecc8d28ab1105636345418f832196452c04b83b9271a2a7c07f8133154648240a28429131e498c4174133801a19b43048835150600243068459119202343e58aa51ce2299c049814d19020436a3f8066811b232404640ff80620ee401e800915622a0c8d28f8321964ecc8a5800d0c1a2aa407f8aa324be482413c84291466277207fca831056363442480ff1ed612d40868aa509f2197c3c9854b14cd04364648a830ce6299c021866329fe13bc6f78a090d6e1b6c84f40ff905636347c1884903be03fc55284f90cbe36643c98249148103fe4648d8d219603fc4468a670cc6058c06b8b830e8e0f9c45140ff8c06181430386b711aa427c4f48be681af222c1958f4313fa23844cc8def12e61ea446a4097807a002455980ad1b0e41bc54c408d83864704037c5f1021a070a01ec03100122d3439792e7153a2adc8d2945d1ed6290c4158377007a2d4c77b8dfb225e2f3c6dc9123117212740c7808d0c6a255201ec031169a2a749738f6b0b1e2adc4248d6b007a3b7452c406d8ce61ee42f8814906ce45dc15e82b7110620e40db806e807f0c745f0403d87c23512004c009112a003430680cf012e002401e803f168600c442492a3048a2dbc3cf8d310166430493b818305ba22242c48af51e92216c07f8829104e0bfc868910c807f00f40048097019e2254018906721822124006860d254649dc12782dd0b1a09845a1403d80120cb2010c03115f22b94995816e8013025c067800d0c1a002401f8021166e2dbc3cf87dd1a620bec3548aef2182342c485805b00da2b12010d06711ae0bec2ac90c1166e1f7401088e9007a2a4a01fc031167e002606781510166002406b403985f22162004c039048a025c424800928b2054417d80cf2182156405988d7001a18345b787dd004200fc485893d05fe21547af954f136603fc09986fb1d9904ce56b805b158103fe570805b159500e60a8809710920024a2c80cf001a1f3c07f8b6f007103fe04b884900121f3c0a882fb019e43042ac88d7001a2c0c5a188e905fa2c84310866d01fe04cc563942f1a82434447a42fd8c061b7c32f895907b50bee3f186a7114100e686085590166235c30687dd1a620084353890b11d224f401c803f007a0bfc54788550c4219b407f8f5f0266553c542403d92de079c83782c516fa221c4448a29007a23d201fc6df0cbe3f9401f40398ab223a44b78a9904c2079c83784b9058a221c4448a290abe504c01c8c7282a300c404b800911ae033c0068b47161605441bb82fb15f20e64a97809b11f2266448682fd16521f5419c842f18b62fbc6b4433980622ca456782310c122a047da866b0f120a5c27787a112150bf601886030dbe197c7068c090c7a207ca1f84ef26150bee018809700122c2c1bb8151168e235c067800d04ae2ca43ea86fb159e0a746b542af992e193214ec43513d622f212bc03108b21b7c32f8c091fca)) (q (ReplayFast.packedGroup 6 0x22845fd88a50fb62a8c1f283e71566310c46488350b1e162c88a8a831ab6299a1ebc0c7025a1a7c2d6815124be02cc464869f000e212434186c50d9245dc4528815061e0f54290883510ea360494d8499092a17a44d041819e8213ec26540c782a2001c0ff85ad03023b2c12881631db21a4480a82af07ae118c23085fd063a0cfc0638e6d1d6a1cdc46a8a048d231efc296c5dd06ed06060a8812d0d3e16b40c0925f000e1efc2ee8ab2830302cc0c0440f881e2afa0c0c00703fe19143df85dd0a4104b62d68181025a203c296861b84a2079432582488a5b02cc0bfcadf15ae192c569412d8b5a001c39d884902fe04b47658aa107332a8c2148bfb24c61a9c174c61b222504b60bf85ad05d2094480a8163055e0c741cc812d03ba42b462a8685025e13a447c42e982fe06042d688490d0e48242d68151000e3f8405f803122720cfa018c66d0c4e138c5ec8fe11f1a1bcc0188c450aea0ba20bfc1810b5a0544003873b109223240bf8ecb15422a942968aa70d1f40b445f8de70a770f941f38c428a5b19b47f0862717b2184c62284e30aea0ba4559417f88b206042d68151000e14ec0b182490d1e3b642fe866506ee384c2ee87c11cfa12040669017007610b4260817f0a591a3e464866d1fc2189c5ec8613188a138c2ba82e906ed14ee0a881810b5a212429d868781661a0e56a90b10b1114ee46480070cda3f843138bd90c26311427185750a420ba63f988350fb20a149a841818a760ba40a8800703fe16b46e781810cff07941578c088a77054400387bf0bba14ea174c151000e07fc2d6864305d23b2c5508aa722b22a8a174c00702a2190c33885ad0c8e02cc3df85f1202a0abc1eb8d3d08c60ba40d4872506ee1fcc41a87108c8f001c0ff864582c63aac56a46438ce217c44648f8b0e4606e464b881506123d12320c22f27fd18d65509139153e10d484088fa899f1ecc79b87f327c2133a23fcb07203a29f2151c8c90f820c443fa85dc830348244518181154e2ac45518aa1155232446b787eb085232dc2004181816648245688adf15ae2b54696847f1e82228c3568a49054e0a8c666910103021fac80d461f91921efc2f887f30bba3d140db86f1061e2584394461b996e310a303c31d07ae32ac24046058f361e6454545ff8f82363a2d6c5ad065917d644a8520892f23247a99563092d17763f9816e8bab226456d45cb9e6e281c77a45ad912a22642908ab2828f104c0a345898d4617f42c0ccaf047d15f644b8e2a86c70d8c76c454d8d4633ec11f453b956614ce57080b306ed14c644a8ae08233401408c4151955a054475745298d3e34e2290c0b315c113de2718d8081c3038422082830a223b4a1bac3d31f423f821b9c6730be2073c9aa909f0372010c33e85cb190238dc1ba403d801a0dcc01e44f1a1163eba1bac8c90ce6427c2f881cf26aa39040dc88350086319c34843739192003433686b70dda05ac5b4837506e5139e4138ef88507457c8a29400806300c414144cd80623dfa264c0310999130e0188cf0897b00c437f44b980621b4a257c0312a1112b60188e9c895700c45c944a58062447224fc03116e51276018936e88ff00c429d447d80622b620b8c03102e111c601887d488cf00c478e445f80622062005c031001510f60188dfa886f00c4a0e442580624bba20fc031253d1076018940a882700c4a1f441180624b2a206c03122610fe601894e487ef00c444d43eb806253a21f1c0310a410f86018910a87b700c468b43c38062521a1d6c03128ed0e760188790873700c4a2a43998062518a1cac03128b50e3e0189360871700c4a23438780624fca1bec03126fd0dbe018938286d300c49d143398062486a0a3c031028d0cc60189034864300c495142fd8062109217cc03125750af601892d4856f00c45fe42af80624caa149c03125550a1e01892e084f300c47d9426980622332131c0311195098601888ce84bf00c4567425180622d32124c031161507960188b28835f00c420e419b8062204a0b1c03115c9053e3f4847081ff358c5b6859101662e047a08da70fd6266447a894f12e2260448b87ed009a277c15386af035e52c4331814e808315ec8e08040800f001c07f8b4282b339d432740ff8062001c5a381e5155d02c63218221116e0d9201ec6b7119219b407f4007807a02c40038151816604667d68ada8163001c55640af84e62a82052cf43052500f675780078062002401e8007229600c405280b326de3a8c1ae40a5806202cc896936e800f00f400380a5015e212412280b1013e23ac551409f8f1e290c865872f26b20464428843324c63e6404f41198f1e1cbc4158a43142601e41f8894126be2292058c78f0e5e290c865935903d205244d940af807a002489e8ab0814b04640588007007a003444a878f0e5e4d64415809503d202942ac8151170605ec42886e52a9e20d445e84230316056444b866d11922b4c5358ab90cd6047c1d680af017e38a4256862c82b30c444648ad715820eb4143819b092d02960f4878f0e5e20ac04a8aa51542192c55484d314ce058c05282491705029633686a9114a0f540ae8159014a107a124c311119205ec3728835117a3c8421e8287153d07a60f081e787ce41c20f0ca3f0f1e1cbc41590cb1706279481b41198162225401e8009156202c4003800d0232) (ReplayFast.packedGroup 6 0x18240038171018e16b439d88490162051c2ac81dd03960fb46b18b6d0d3e1a9c52a862b18862a1405f81e30689072e302817b15ce2aec54484690436174c38b825514d902c60a880d30cda18240b886f502f6022406385ad03964054124841309021e6445e86e30fd602c447c41cb800e1f0409583ed1ac6228c34f87db17b218ac2ff8d1d26d6194a0b8c0c70b5a054400381ff02e20ff4558417182a2001c0ff80d3018e16b40b88ecb202a3b642fe867102f61824240825f0cd232bc18d86a51956223475a83e90e6e07743f581ca82e3054400381ff018e16b44248171092a2a8a279c3b707ad125655385fd0d461cec53386691be2185c45288a1052f163c1f78c4282e3054400381ff01a6031c01085ad02e20fb414b83b707ae379c2a643d7820611341bc42978ce207fc3df85f107da2294351849482e30fe457485fd195e29b2069c02104e60f5c06385ad02a2001c069825115e60fb4452869f0d4628ac58a803125c5034e14b83d7018e00842d68151000e072430288490ab2077429d88770b122a340698ae915f605c41f687eb0136152c3539193133213cc50a453b912e2bd46b1869f145600c497f44f78cca08fa19fc7eb02910c0e382870706050a5e1eb80c70b5a0544003829704a22bcc1fe853b067d0a5e1eb8633018e16b40a8800709ee4054124879903ba1fac04d90bb11f22434240866b01620d6c29d82971db217f4816901711d212dc1f48427195502c680a809b03ba104c12f8cc5117a0c6c0748eb5016113de003873b109213dc43b81dd0b1229c45748afb02e238141f68b6d0fd61e6435388f50292256c4ba8ccd054e176c1a281171bf913de003866d0a7604ac1f687c1114a228c34f87db17b218ac3138d8f225213da29dc0310d8a1b246c043d7818e00841dc85ad02a2001c0ff83d71d962ac45518aa70a671a8c2fe88a511420fbc1f887eb03ba026c0a489990b1e161448990d687af0544338800703fe1efc2f880c7004216b41fe8533076e010c2aa850b0a0e004429d814702a2001c0ff83d70a9915f63cd8a648a9b38cc574453b934a3b02299c89706ee14cc35185fd195e43c453645338be21efc0ff867115d212562ac8d6316da1fac85d869f0d4e1f6c4748b1713be47640d48c970e490ff61288b1521e22bca1ebc6a30af9034e5748a8d07da229435387eb0136034c0a4439b84a22bcc19fd2e3145507465748a55157d06c62a5803b043240043ba40c7804216b40a8800703623b2c55881d11552192c0638aa483a33b2c22c83b902a2001c01f8aa503a20e6419f41d19d96001c0a8803f154a11641dc81d1067f2a9c53385fd1bce22fc8168df11441070658a854d164506c62d681c103620084511889716920ade59286df10d906c60e08459004216b40a880070e760cfc0bd8f3d07320adc24082491cfa3b6406685fd195e405c35284b718de06c433343998dea06dc464866d0d321c9caba8d9c867f00841cc81c8836306c419f842712350e660e080210b5a074443b8897162e429c87e42b79092370435185fd10ee16020e8c1511192001c33683fd03a20adc3649177102a0c3c18e87090e3a4a6c40f88bb084612441d98d3f0b9a427218ec499092a11041d942b78cda23243098bd90c56004428d830902422e320e8c66d11921f0418881d10c262f6431581210a362e320e0c151119200842d680070be21efc0ff81c104a200fc0f283690dbe0ddc3f9857b042e39f440f879b201a13bca3684b5056d00fe096803e8383054400380210b5a031e0638151025a001c46481c1117e1f6c10b8897279d07060ff88c9161a2c5c36f87f318e2085a063c03f0f7e17740ff851f11922c5c45f87db1d6234a201fc03f0086190c33881ff0f7e17c446485551f52142c25c80110612048201fc6430ce207fc46482650622266c25c81b90b860482010c0c7004205ec2d683d707323b2c1289015055e0c7475a8cc1007e0e6c85681dd038204bc659439987ae031c2d680070e7621241cc80b307af031c01085ad02a221240b18aa115a2191c341817f0cda18247228a2a818f00842d68151000e1cec42480c71d962ac455083d7154e1a8c2608aa9025a2a94816852d914214ec452412d836e23242f8812c89831a8c6968c091e82278445243d7956206dc464800703fe2a943258aa90dea19b430486990e4e2a7c364938d1b022a0a063c02102a211640bd85ad000e1cec063831d07ae02cc1288ed90bfa14b4124866517461cdc7098481067f033480b8d13067e1304152890b11e2246449381b10cce07b2296c3d7016623240db85f1025a07943df8ed90a6612043f98d0f1f090f5e0db88c903fe02cc12882490c96079423886f50d321824393825f0d9236049c68e7c818f06dc464884902c6031c3418ad50be204b456b865b0a9904b637a86710e55031e0b181b71192022400381ff02fe1bd433687270d3e1b248bb88a5102a0c3c1ea8c871ede194a010c5ad02a2001c09680c707ae00847654521a71a097a0e8d177061e1b2440a8e2d110a386c382851b213900861288163215a07740e890150042026c7fc41d184a2092432581e50d3e07441b184cb8bfa32bc24041d19192058c33686c922ee205429687c11cfa074445d88bd103e1b6c484909d0bd23dba1ebc0c7025a1a7c0a880070e7621241eb8aa1154a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456331802110922acc0208aa509f21e4c08a8dac807b069c010915d0702061c3448127156200f41518ab2807b3b2c010915d0d12003401e8aaf01c207a4121412780420e040d381871192457434483110fea21241cf848103a21f0413281cb024e205c0e9804510ee50247078c970022019c11f85e90d7a40ea0e9c5f10ce215ec0e084170eb20a7a093c7c103fe049c67c41d18042069c0c3915d0d12003407084ac839708a491041c18a0e142cab18ed2834f2ab40d2c021073e12b40cac89714f9060640a8e0900cd05c65a48b2515962c1c1af8a98818f02cc56f40b18a0e382a010c0c7016200843b285ad1092373c144815d8c6e07945548a730a3a2c32098cc0903c904861b18aa6818f048406380070042042405887650b5a21241808391026104860638007016200843d98151024205742268171076e16bc1bc8ea909b600ca0b8c0890212160c3d98d81185208c47e386c9036a0dfc0d183ba82bb031c003802102a202c409086f90f66042444b8a230b0616b441c80110f02524ca4e85e9046e144c70f8ea908a2019c641813f22521f6c05e80e706e20f4c1ea88a321aa0792090c0070042042405881510f66160c2d681211b0230a4364881f106e20e47e381b517e60eea090c5cb0979031e01080070b0602c42d681511192031c0db812102ba3cf422291b11e99057600381510b5a008405880c7024205741d980d302e2207c0a14171836e021c04488c90b061ecc08686c902e21f6c45183d50932124c43981a5207505c608487b31c5a3bbc28c878282db2ae40598a9e821b2054086415d800e05442d680210162031c09080b101a6001c0a88021099e23242d68143103e46a43ed92ae828700dc7068b7115ad04860db8089119204242c187b3066a470c2e584bd046e36742df8ea910c24b243bf4117aaa22b4a063c1511192001c010858301621ecc2ee80c7022e46c42df88150d9206e4120831d002221cca1e903a822f001c01081510b5a1ecc072c5dd0979034e17c82bc818f001c0108109016205442d68a23107223242c187b30a060c446c091a911061b240dc85e9002219f4090822f10e244e4a7b8b2d1bb213bc0ed862f017e329c6f78aa88163001c0a880210b5a02c406380d301ca045c1db86f50f66324c1eb838316d621dc04388490286207c3c089af173d050e45d84130b120742072c00702a200842d680b1018e034c3d986f516d6011408b81710762450c0a187db0fe6205440381b502ba207c43080e504ea1d646ac415d8276537c3c0914d041e069c21182e302563c6c515825e828701140b883b12286057440f883101ca14542d086551cea1b547778da103b60f4c20e83d51bce074455340e5a29a050c05e80e502da38640d34171889a00d20aec7b329be34dc0a1914d017a039403184e51a99045e0038151004216b405880c701a61ecc37a8b6b0c8a057464983b702e2045c3ed950d1d9640543038ed882e3459c40f8db302060dea08bc15d076e083c96e81712272045c1c14171820608dc1bc92c701ca018c03084e5040a1d7a0aec15d103e36ccaa388ba82bb1e04614820f1c8a44e41b281d2822f0f8420740d3800e1ecc63a8839002250aca208c2729be41fc16c80d30f6621fc6128d4c81a7201c2728ea8818f1ecc2c181090cda17dc06380870dea18243278045076206840ca914d2286172c06982ad03f245dc1a38067097a05cc1ba40d38f663bbc1698870818f1ecc33685f718ea20e40089437288241fc2e584bd018e20544049129068d031e3d9943b05b241fc3c093af1dde21fc10282b90e360dd2058c1510b5a008400380c7025a02c439d884901a63b2c5528aa70d4617f43328619114a057465a88a10552310a069c007018e1bd40db8087016223243d98c7501a602d479e8c930b96052c08b83b3070a0f541ff91b10bde52f40b88815121d05c645284cb1db1045e0818daf1e95034e00380c7025a02c442484cf0d0e0dda063c0b111921ecc63a801128565104647907f184a3aa2058c8c90f6631d42c180b1107200447b994370f020c2483f93af07660f0a058c66d11921ecc0db86f50e4e193c8bb82d303424efa010c5ad000e1cec42480c70042034c30d880f02e2046c0588d630d46045c0e04171909205c459192b3051105c60a3860d0e762124511811787da358c45181710d4e1aa40ee87eb2176256c4ba88e901fe176c15389df15fa0d1408b856282e315646b18b6d01361fac85d86a7122e1194474414795e62bac3258ae681a7008406385ad02a2001c39d851f03fe034c7658ab115462a9c55486a30dbe34b460492b51f8a10c4219818081a707fc0698251202a079476c86df18123d0425788b9086210cc27d876711f2109c67440d383fe212405880d3109207fc058873b21e202c407f8b0c8163528c2c48ae88043031c2d68171016200847658ab115462a9455386a3205a22941f7833e804302c406385ad00420ff2069d0f116290086058817101a605ec06380210b5a05440a3901504923b642fe8665205a384c0ee87eb217623e447483e90902405c5b3904a828f21240a381cb21e213cc0e841cb95d22b9c3328588828f021c044800710921f0443b858903a22ba4081844d16da0de41bf87db0452096c6648c450ebd02c6010827302a2034c3368609018e0e6c0a880d30cda) (ReplayFast.packedGroup 6 0x294004811908b20d6c4e6823900522a0c07d8195944a02ba07dc7ad14ce002439d863302d60b242698aa5154e00ec060926d20521bac47f898d10520b1410889231f9a07ba060c959117222f44138f6d04f62552014c0a5001208e44e6835b0c66116415e8029032a037454682b905f621dc57d803b2182156447688df121a2474aaa842d0246030407d81a58dca11ea0caca710166235c2fe86a305f622941fa83f30572014c46f887712e6245487e861721920ccc0d24029857a029408c800904722734084866d0c42182400882c1016643042ac8195059a072c372866b039622f47b6803b005106560ca8a6a857b029408c80090472273422c816b01660af416682d31a46086448c802905c30334818866683172464aaa88b9117a047c0c58f5e85a700840528009139a04641648dc113a50b365698897160d0b2637680210d6e2aac7f042bd913229aa11cc0a5001227340108119156a1a6c54d844114fe226406e8b19021219b43108ec316121824335801104720dfc9928aab0c9a18b42778d6c8233046475742b9984e3b9c12142ad91420a0e3518b1084e7162458c4119955a0464138d15d014a3edc02d84ac82332ab408c8e2f00420294004845904e22cf45628a77163e430418d8d412a9e422c6fb88ef1332247410c890b2aaa2c443f1800f0212228405f867920b109c608c8e2f004202cc59e8adb163e422c44c825b814a00843018c3c84433504813411984420462121c50f0f6a3394912865484430294110915d0df62f52110caad014a002405981f92182088418d8d412a9e29dc6fb81cb0ba9088605289cd1589072e46b82fb11b905468608219216e00e67af80388243198c24040a5814a0724052812100420a1a090c0a5039202947658481073e0084810825102c6330c12280070e761e540a88459087a22e445d8b71215a063c17c81cb03ca198c845821d11ea092449d8975040a048476c85870bb1072e45d818f0db609143ca84590382092433581cb11ea01e448b893b125e555409085251ab9072e60f8e010b6e14ac989858f0da1070633881c10c99038676a825e814b03840528ab1073e29ea070c0e11566225c07081cb154108763ca8793215a12ea0e5c1e3144a03847bd41538ce207045b440e1814a054c0638fb703c60384a788f9281c302948ae844102a20a0c0708ed317aa1bcc2888571102e193425985fd0d46195c78f4153895a0292090d31305fe2162063c899048500162e988f512ea24ec4cc894f11f2376c50682fb04e20bfc3548859114a17640a982210d1a00142af40a5814a09cc06340a584b604840e58b230dbe22e412d812103962c8c36f8603018e0ee40f180211052209c17d90c10ab210540298ebb014a062c4b6913f0cbe0f1427841cb818e0ee4003873b03c6116412d80578ab21e5417d90c110422f3c46b88b9031e242c47488f111da25444cc891112de249c6a0877b043a0b3402b8a0d172207b44448735067a0d042af889f2191069e41088b9031e25440d3843f059a4ddc19b412183c6096c0e5812115920c6c17d88d71be643046a0954f1d75072e063825b02420ee40f184590396156486082fb1042235c45c86e5055a174c46e42ad950a242c4a880568397001c122855921820bec1dc873b08b220845e788d711721b940e582a3a18209c20e5c79514d2255410e82cd03961cd45c8429f979e1e5441088b9031e430485b8d2304ca10ec47f899d04e1099610c81a68243031c89680c702a2001c1ad83b90e76078c22c90c10242096c2ac82fb0f2a20845e781dd11721b944aa821d059a2e4439a88e9128a015c0e58a6484b722640634219a18242dc691890a834f063c4a8898d20b610fa090d0c108823b4c8a280e10506126c64b8dc10a2242dc691864d0cae23b421381a71131031e06381e315662a845128894818f078c10c80c701662b7c5438ad702422ae441086dc824311641ad8264818f086400381e302a2096c063829f05f644e40598eb51be6430456b8ab9069e23b43018ad30b820814090429f86b608640f1845904c9096e122821903c6116414f80c722721e5412d82651be643047a090d104e220846a08ef91cbd0a7e22c835b018e09963ca80b321822b5c8458821179e22e4374895520660b345c88775111213e46f984c68433078c13280b321822b7c54385f50ab20bec485821922722ae410d92a5148e062c0ee8d411331086617d890b12a211641ad80578f2a20845e788b90dca10fc02b8219066e3f64293877484cb078c122824304ca031c89c845905f637cc05990c1157209c63ca88211a8200e2132c24303c6031c17d85592182242c49e80b30f2a0914003873b08b220845e782ff1172108c42c8a6b1da626fc24d821d0395096e89c80210f2a37cc05990c115723504431954f104223fc22180388487008444a82c8840b19cc52641f9816600841cb41e380422ad41ae827083a71ba475e41d18cae29fc170866b149a2c220e5c8f111da249c0f694b111b1069e3518b8900490696250855e8073242c52e8038824f0be408ac41f04a100f694e88b91672063c59e8b01163e12ec27c85b0804300840c38021007a457490e8688807b069c010915d07021a240c3803d05462f5201ec021034e061c344803d034a2aa45338ab1001a2abc9d98dc31b1a13f408a86df1ef5)) (q (ReplayFast.packedGroup 6 0xa401bca55159100a61f6800916ae1e548508bcf114a10bc05187e316d9009e006800916ae01c401b805a803f00340048b5700e2016c0108af715762bb497f8211112900360108009003e003439d802709563b2c80a8251204210f476c88b90052247c0f240298c66120400490151d96008481084ab179e10c40c787950cd2033402b805d00520bd41f48a3b054e0d1202ec669031e161c72f885308b6163c62340579e02384c444830a8053063c029890b134e26643f88e00804f00240c3801f06b6009c010800916be2ac45518ab51e722a9c8508bcf086242dc69a805c804f007c0048027014a43040148af3162a2a5c51583ed131e42dc10c82f70f5a271c7af8c1f10b100a6860835b10421e545e7802907da358c5b685910146271c69a8c1f10563d8c02b402986b600a2052c245004e007c006873b001243040528af3162a0fb485b8d351aa623b453d831f124a07b488040a5a18209141ad8795179e00a41f68d6316da164405189c71a6a20ac02bcc491e4d00a65e78795001243040598ae914da348c10c80dd034d009e010800915ee007c58c800d0e7634d46b18b6d0d5629fc3e99100803f0084004801f04a240845e781c9055d007e010801f156a2ac4559800915462f3c2148fe8803f18341ad8009030e00a4013801f07da015c8608d6316da16440518b231ae206fc5c240a387da263ca9788210f2a052406489dd05ee122a02bc009030e001c39d80210149007e0108009004e3cc40148187000e1cec00f8af315ee028c02b894a804f00a40048187000e1cec306835b003e008412282052902028c1f68d6316da263c2c88a2b08620294860802701922c8c84589991d76248c6f9898b171503260a489dd1be6222418f8b9110563d1a013c8211ebe009c53d81ad121502965a580ff164d028e0048147136100a60048187000e007c01082690cda182405280290145029600f866d0c1200240c38007004209a410280a391561d4c03285f90332182c34f86db1ac6411a038c0090042104c08a405b801200845589513179e2ad201bc0090042461c5158af6803f007c757402980123f8c4ae8175146e352c46d401f955a0024059801f11763eb49be401f80424c0c44b8ada80130294010801f1d964084004838122ba028c7db8151049254b40f28e892116095c19640098042007c00481c9050d002605280090052007c052952d0392034a014c01f1d96029408c802120420024a96825f063601c4124954f1a8200a476c8665006e235c709902d1332242c240841d054a32aa01bc01f014a002401090212a5a097c6a08ecb2a9e18cc5e4889905f100a600f80a502320024a96825f0cda0a740e48162803f00dc8ae802901921a2455480a500b600345538c5f16c6007c277927480b70294a96860d014a016c5508021156a2abc51281eb1a6103261388036807310e481b4037807202940048029004200dc55a8aa914ce2a0c33187ad015e2a9408487b5154e35bc05c8fcd18c24552057c663031600ec0ca9051114a056c0af842c806f00e405280090052008422c80c9006e04246e7815d0c6e09cc5e1825b015d00de06480290072008479884591446156409188d705f6430401b890b04b629cc5478afd007606940ce4123964e29fc45686030dbe0bac3d78bc302d9032605280290072226406440afa11643046e7851f0f6a02bc18d954f1a82266447a8219122e29c45468ddd1bbe27446fb87ad041e55546f181230496131a0cad08b00760af40e2890b0339032601092db032a288c0108f310d364b6c5438a6b15a64304845803b038a0af40ce890b07ea0324452815b085906767af8999033a22ea0e2c6e908f502be5608a8504122afc3d680ae832b008434d8f31150e43043d680090a3e04244e9865b015f348c05c4039805200e4057416d92b22552057caa914ce0294004952d153e365c0574039805200e2025cb2714fe1ebc5664039814a00243db824508b207e4a96804b02da065444b80390f562c1a01ccd412a9e43046fa8b0700721f8c2eb885309ce216a01cc90b0071065622c80a5048a00243db81f92a5a012c11c816d94464304059913902da2b4c5358ad724b2420486889d10f56422c6fb8a4700f2266410789411216378c17f8e5e80970294004952d03f2091422c851f0212373c86081951b82086485b8d231232012caaa93fd14d2088453941959b9e02cc0b68ad524b24a240e2403784220bec5608b590c0643042ac80371e86242c7af40399596553c6a08038805300a41c0915d0d1205460528119139a003431088fc8053078c0a8819502a2078c014826504230c6c6f990c1042109960b68239912e2b2a0c5c7e505e6228c1528e5282a318cc0a8802914ce226431a4151814a0464164816b0052078c3198877218202cc22c802104723b0c0c5954f1a8237d4132821902a2246444c8a6b05c22b4a132c87714e22a3457d803b04ca242c15ec7e30bae22842c68d5a84cb3d7c4cc90291171062e55f8219031508e643b90c108b2091411c87ab157a29bc57d9063063637dc10c90b71232422211cc2450166116411c8dc10432348c0c5954f1a8205420c5cd23123255544c680b314d2033408f818b04ca063460986ea84732ae456a954f1a8237d40a842119a82553c0e541ef91ae08646a0954f133103ee5128ad48053) (ReplayFast.packedGroup 6 0x263c7928460813f432c04f800900be1cbc3c7882b1b1a4d64865835b00de18cc56a8ad1003e05244e38d35117a2f2447688f1071a29ac0d5818d12d62234334811f09fe029c479405f800e00d403786330182017c5a08add162642b407f8b45278e28945e788b9084610e4308928681ff001c5a080ff152a42b442488c921fe29e43348119114222fc451869f0d561ab437680cd07ca1ca40298b03035225f42168615004504665a082ed1bce07742fe80390d460f9c1f286170b1e504207fd0ad0c6603fc5a28a25179e345421184390c22327207fc31101ba22fc038c8951685017e0378035018201c402f8ade81832d548d29485228a04b4718405f962a11641ad8a3f01fe2a5c08c8b4b1a62289481c90b70d5a03344858a7b13aa2c1402f803b24da030208cc84914f619a408a80cd05da2c14450803b098a47843569054822b19a42fe86a321fa41740618afe81ff03fc3ee8b4b0622037207fc009048a228445f88a30d561ab40a9940f1fed037600390ff11920ea43fa80c98fb602b441a888080e31e3c01a806f219601c404f80c8819b001c338860925da2da2064c0070e5e0ea424e8ad5150e25fc69d80430206076c5d68f6b15a612d433892ed29fd01c6865803500de01c404fc1e9012b0bb4046c78f0e5e4d6445088a323320f9c16e84bf11d2183c7c04071800e1cbc1d4849d15aa232487f831115c21fd404a883524262b4a037c035013e4694037825102c63a2473e85211cfa058c0518007090219b430482510e5e13ac521882b007223e40388849003a40540dd8c551a9e1b6c40f83770c9a193c64084ef0ee60854506888d065623dc24d8101011a0924052c66b0a9502361a18c7d05023fb2038c251087a0234618401d9192001c33684eb0c120074ab184470de6184c96887a30d8a07dc946401d800e43fc1d4866d09d64a1cab08065003a1e8c7b08c9680df01bc04f80350c6602946d8807101ba000c0668ac926660f743408db4814b01bc04f80350c6601c40528a250072000c564869706462dc437182ee814b01c422c91a5093a2b7c5438add01922ae44248d8d03ba086c7c1817b025a29ac38b825515a501c68d280a480df00d4051809f00de037403880cc81bb2b7c5438add15a2432c6c68f83029101be0038035014619b4304809f09d6032451280dd169623240378b4881bb001c8d28039144a19b427581e9215a077454a8b4514f223d446490ff12760374211956311761bcc40f8b4320e61caa06ec007168a0ea422c92872ac2083c0328ffb068600ec58140c9800e19b4275849d11922b84037cc81106a05bc03787ca814719b435b862b0146189a04fc035013e0944744872f0f1e058c31990ad1056032412f83231a864094868888d043e20fa064c0071d121e3c397882b02c642b433684eb01a609149c383d50192405415781af131e2f3c23082951cc50326064832c81a7001c0fe81f322ee2a42067c00706220ebc3368cd30ba2301c2f786c5003a30340db86132536449413640cd95e602ce0f48af0813f033401a866d013e02cc31980cf000700e40f481dd158e38f41918435204a000c75a8252819f19b414e8ac8819b00d4336809f018e02ca064c007075619b43049145010a325c00886c5028219342f08511090a4182063ca25018e01c61ee8bfb222610a423084630d521a9c65b8070818f001c06381e915e221045a240c7800e2bcc4208b4a813f001c122849d15be2b74424809f15a20c4442080c70c4e1a7c8bb88a1049e10243ed88752691031e003878f06220ebc39784b523321d343ed80ad03b615ec1368ff1041e0314105925a8167001c01a866d09d61adc37680a516aa52142f8805d0e4a021472681ba814b19b435b8627096a22540568d870e922d0a051c6ed0c122da4947869d112a36142b384b080e3242c50240298052089202ec6bf130d015e0aa8db4806b3abc1128adb00532cdc013c1e9167100861769112803f127456f8add1092027a004c32f000f00240c38006801b54bc2004007800e00345418021112e007a010c00700422ad40048aa31d963b240a29209116e3a9200fc007156500360038009001a033c00f8aa9004e0c047bd40278012001c0069493103e383444c8144803f003400380210012033c3db8ab5154654bc7658633003e544c45d926322ae304c45e881f289e1c0c69b91fb02f6072c47f401f800e00340049493006a207c0a24007801a007c013825f0012061c0108007202a10bc68488bb041e207c1bb9241112e0a1a013c009030e007c00381c900124054006802102c60a1c7328d4e803f008406380270052015c00f40298012061c003800d0212031c02b8029018e00343b2802100b72c9c03b8b08805300a402b80c6806b524c5b18da3006900a601480c7004e0fb401091fe8053031c0148057804e0fb40048187114a1aa4860898f006f54bc0e54029804200241348187000e0034084802707da229434f8b3d0cda3f842468626804f002405989b2803f43c458c400d80120034010805b00e2007c013802915e62aec7838ae900ae1b746968d23054500a6013800d00e2016c01b83ed00122d5c410879521422f3c01488b9114a10c435586ad11da242c4fc8b6d124a26fc3b78f6318823c9a02bc00915e62aec57480b303de0a7a00fc0270c1a0034038805b003e))) (q (q (ReplayFast.packedGroup 6 0x31e3bc80068057001c1d7820106aa4a343bc86bf1f96297a007c633001e017c562400f800e28d41d48e57102a379427186bf0c5e51cc71a400580121164001800f000a2b5c07a8ad51a5a031c45f802b1bcd031e56b800f01ea4a2456a865b1e8635bc696845915be031c5718bcf01ae09744858d41034d031e0038ad515ae196c6b78adb15be28d40638a87052a2584570861f15a637141af86db157243fc97240f595ae2b7c7a08adb01ea53c40bf81ff15c503d656b800f15be11644a58ad3022e13e43c98a6b01ea2b8c4108bcf17521ac43ba40f5800e2b7c4248a3503622a1a007c00715be1e6c3ca8a87146a2b8a002c459000a2b5429886a31bce22fc2fe82a900e6038c2c78616800b001c56f845900062b6c33684eb0ea60a540328de5157214c40ee800f01ea2b8c43188210dca001457082450f9a549207ac00700ca10241018815061e2b84501918f01d7020496f400f801e001a06bc8210945031e00484591496228c39d88491885030600384e11fc6257402e801f8a523522007c4e128d22b82001c003001e007c33f832c803f003c00f8b4115e22b7499180ab979e029e5fd809f222632dc2c88c42803f003c001801f15be2bcc7218b23009f2fec053809f147e444c60487e713b9007e00780030e5e1e3c9ac8d8d003e02ac0f4804f03a6284c70a809f15d102ae56b8ad125122b5469a8da70cb6097200fc00f0f1e1cbc4158d8d26b2000c00f81e9009e074c4cc8a13126a0f9c452815f02aa056c04f8a6d0cc6047c07580ab111618e47b383c9038e30b2055c72f111a41740e689fd078e1dbc45b863c813f10a4931404f95d60f74214898f1791007e306800f0f1e1cbc4158d8d26b2432c0018ad715a2007c6d388f91426257c1f888a502be122c0ad8a6b0cc60494216824d04961d349f58b32801f000c007825102c63a240f2872f009e097c19189ef1119013e0078e8904a21cbc00181e502c6013c76c83e306d2015e446905d0f1e1cbc27e832b1e8654ec8568c4d01ad013e003800f1d120944397800303ca058c757804f0c36180c36f8c091c1a19cc4468377087a21041e088c90d3e0dca027c32d001f000c027800f15ba42ac590400f809e000c02b8d6700ae003c02780030e5e1e3c9ac8d8d03d2027a02bc00f009e000c02b8adf15922c8c58a80f5064610d40798e4e80af003c02780030e5e1e3c9ac8d8d1056027c03881d317060f9c70a88a500ae2afa04fcad7157201cc9448ad501ea0a3a007c04f0006003c6b38003009e003c0f4809595ae2ae436f90af14d5003e0278003001e385c56f400f844a1adc027872f0f1e432c4158095001d01c602f8ac0801f000c24e8ad7157229ac92c866300e219cc0e7862b035202fc007407195ae2b4c89d92cd09f22ffc45b836114c501be003867310f1013e001804f16822b74590806f16261304038406f8006013c56e806f000e2d04590864b16062cdc33986df0752395c45c80c7103e2d0c9e38c81119243fc484917706e501be038804f8006013c037808d164628941e78288811b22545a4406f809e07a48658094809f000c56f8ad70e5e1e3c5708d8d09fa0d6c22c8a6b0cc604cc44a4027800e0ebc376920f0af637a44b04003809e01bc04680271c8a000c5a08af101fe2b72001c04f011a009c722806f013e000c0608af28007013c0468027013e391403786331b1a000c08c805f014e2aea04fce4515be2b4455c878f003e3e0c8bc9263219e284a046c04f00de18cc12881631d123b6412f872f064622342fe805e804f013c319802716822b74563800300bf10d4191805f1a85009e027806f0c66009c56f8b15012e023451f8115144a08fa04bcb150cd229ea046cadf159210d4191869700bf4204609805e804f009c027806f0c661cbc3c78ea321963634415809f03d2046404686b3086a0e3a046d0cb03d2023405687db0dda36347518633012e21dc02280ab02821f2c0b7817b028a10d45e441458f1e1cbc55e84c519de2a140ef879d149e008a0a0c007119202b41d78311230a4194a7e80c8815729a4055821f2049046655f8e930646180204fc0090e5e1e3c9ac802708b2013c037849d15aa2ae488d807301c6027c45088a30d5a292a071c0091bce22a487e409f800e00243ed878f0e5e025c56984c519de29ac022809f150e0a64188918501c6291204fc1df0f3a25e40114097800e1bb405688c90ce217c409681c30e560324243906480e72b543348a6a804f2cdc59c804f0c661cbc3c78d8d10562b6c0138ac521360c8c02fd0d111fd013e02f8e8904a21e3c397806f1db2058c01a90ad1056025c80a82af06ee013c8cc84bf112a17f401c905d00e62232027c0091d1209443c78377179e1cbc41590ad1db232dc44a85fd007242ec82e888d133224044cf832b11aa1fbc25f804f0c764adc8834097800e3a241288097087a417c92d4097800e0944744872f0f1e20ac85684810cd2027c338812d019a4bb42fe80390c76025c4cc804329fe12d43a691991c960a9c485409f890219a442482511d121cbc3c7882b04920fac1ce88d303b61f6c04f8e7d1de21e740ef858b149e176a04fc1b306ed017e037805f013e2d045788add264603fe5898bcf17f6498c35582e8813f017c037809f15be2bcc72180c1962a029e1ee8bfb24c61aac51f8c551a9e) (ReplayFast.packedGroup 6 0x3d045204005800e000c002825100f6039421e902101c22f3c45c842305f23abc36f83a903ca4a1c5f68fd7041e33f41bb81db040202c426140e1800a0944072902102c60384001800500f60394757806109790396003800502c609440018a351cfa1484002807b000603947578153021a186a072c005000601ec12880e5018a07fc07e81e504921204330825e81cb0014757407b800a0cb2030c0070752395c0b78de4801f001c1d48fd70dda033410093b7228a3eac9468cfd02ce332435c807b0d390016002800f01ca0184077815d086a1052077c06101de039400780050006061c5128b4b164e130458c4187800e0ea472b8de500ca0d0c5118a2518ed05be27180650ffa0d0c0924061912a01820adc4df187e05ba030c00501ca49e400380ef01ca000c0ad81b908164f5444a800700c20ea4982842329f6475c943415b800e000c002800f01ca03bc0ad8de50afe22540b8417581121bbc803869c82e32d3c58b9305201238544f29507164905be00382011d65056e003860d129605b46f2857f09c604943ed88a111460f9416e4125800e34842ca40ef81ca003c1128edf16b50396003800f000a000c39d8849146a04940b780e50c6e03bc0b8811b02b61a8c70a88bf1bce185c1f291a082e3001c0018005001e04940b780e501de232451a814302b6207c45f87db042d03be003816f11920ea487f810d01de018e003806300c206e4205907681df001c0b7810d21fe0ea446488151bca05c42d192e50db622e440f887b0eae03bc1a84171800e379440a816f021a28d439d94731a1a15fc42481710d3e14b20b8c00721fe0ea497285a90ada171cab1867d010e00cc98f410d800e43fc1d48a350f7e010c08680630816543cab084d52ac614142a8410d800e28d402187bf21fe232440a8de5042e3d1426f83090aa23ee42b040e5800e000c07e8143103e04340dc840b01be1b2409b862f09b603ac51880e4821b001c464881502e2138c877810d00ce03ac187918f097905c6003881528e61d8c101917700ce18bc2f780810b5215b425e40fd800e23241d490ff1cae20546f284e30d8a51cc31785a9010215943b19563069a124c24881b701f905be6818b5b086a22dc562816f000e28d401589f682df001c5ad8d03116e0ea472b8de50afe138c0a288650d3e22941de868b0b6a27820a2c0070752395ca3d4125800e000c51a800f024a051444a817082bf05b40af881502de03ae00384e309b61d5c075416f800e1adc3b1862f1a9202042f7856b0e7105b600386b70372102c06f81790c5e04dc4de415f800e20542ca4145800e049400282251192000c51a851f03fe187c2f8815b0632207c75884a90fb6205418488a103721af481d84190d290496003800f0006089446490ff024a055440a8de5028a1ae497286db0dde1bc445c95630022207c1848f6105be0b9a0aac00711920ea403181b90d7a55847a99562828b001c51a8043112a1efc87f88c9102a37947a282170d72137c1848b0f0b5217144234125800e43fc1d48e570d6e20546f284e328e616a416b862e80571efc33a80431dfa001c02187bf075243bc6f2950f09aa155c88f802b0eb5047608e8a9a8183181458287b1152d003e3198005001e051401c80c102aa218c371815d06462dc48408e99024a3dc447a88f901d217f45b284e90e4105765128acc82ab000c002800f028a03040aa84bd000e0ea47eb873b01622894584868f163102c600383a90ce2351c30480431d824bb426a80b10c9a153c6e3856d23761c3cab1931682ab098c94e8423026610d45624133800e0ea40998de500ca4a1c5f6810319fa06f410091168183001c0a2800f000a000c39d8849146a03040a9804302b638543518de7117e17f41f281550fb6057446487bf0ce217c47a282170aaa0c242b0415590921cec0aa815d90ee468430b415b962a3a4c9d241558f7e04b42ee4153800e28d41d490ff1fae25fc69d8ec1020612f43f985dd106a1d5c94d8dc701f903060038a350182001c1d48a351fae3b040a993390816443c5de8b1082a7001c86f8b1122de443a0a2c00f0c660014001822500be05540a980070dda0ea40668fd7028a018c20586bd221e4f540b380d90f9a1a7444a845f0ade36120a2c00707523f5c3768de50d722254982842306f205140804155800a18cc112805f001e000c0a88153912a2b2a0a8c007146a1bb41d490ff12fe34ec7eb8ec10406258481d8de5028b44d42b5869c8267001c1d4806108164e149ea8314824b10d43fd411f86a2001a07fc47f153100ae4398110801f001c0028003001e00ac33684eb0ea601946f280c5003e03fa08cca25169503fe00380ff0f9a549408bca25169d007e00384e11fc6007c4ae40ff818e0a7456540c5800e19b4275875300ca37942048203119220541878a03057e031496f81d91a92325c5bc86250c2618fc8d9402b800600ac18280f5800e0ea472b8de501ea03fc3e69525097903fe0038fe30b4e156a07ac0c7097900ae0038003000a28d401580c1958a4604812402b800e28d41d48e571bca205403284e328e63b0471684bd0ada371c2539563250d003e00180c1001e19b437680a30d6e2f64315864d1d8e146a007c00301820014007802b0f9a0c1400383a91cae4f4c6f28ec121d61afc5ec856b0c923a32015c02b24f2)) (q (ReplayFast.packedGroup 6 0x1d403583b5008600840b285f10f72051c9cb81c918d64f4c6d8806712c2011c36d94cb0d3907269f88006838b185c452930115a9022e04580870cf9070ea9c8ad482cb17c43dc883123d23b8411182d91e5d01ae01581c30fb64d1c0e187db02ca00ac03a8e451092000c3b28ee3114636cc1f094ef059e26ac6d4806b1619070e003802b000605f40a381bf800e0594015800310921d9477180b7112a0a240a191e682cb000c010802b00ea06fc0e184bd000e17c43dc86730d6e13ac0378627068607dc1da816509ba46b485a86f1056a55a20e1c0070be21ee40e191e906da0ad415991ac8387001c33984eb190106fe0038003004217c43dc86731fb600ac03a8db3103e06d48bb81fd061a21fc15891911f8602020dac7b91a6e01ba0d9c0070be21ee43398fdb106234dc037808122ee4f0c8c891e880eb001c01580210be2000c3dc9149027201d405b8043036604a49f8939718d6152418380670aee021c189813d0c6e050c45087db1a9a21fc25a881f0c2e4a0209ec9610de204f20d9c02b000600840a38075027245242f887b910623b848a08895028622843ed91e904463cba0a1c3f90d463c2a03ac1390ce601d402185e7097a050a0d3c6730be21ee403782372882466c61d8725142e36ba0bcc6730be2427c0cc872d036a19f20a1c6730be21ee435b816500de1bc4a204139800e08c41d58e7e80eb001c2f887b90ce63f6c4bd8549046e01bc040946522ee32049e191e88057001c0018021005611cc464806d0be21ee403a8bcb27e24e5c021806718d604e43ed88a10d3e40ec36d81430d46148a0a1c0070f724fc49cb8067037211cc464806d03563d4c41c8011061212a209cc0070f724fc49cb806721de543c0dc88c9042e364c777881f03f60d2c09c81790286258203ac003004200ac464806d00ea11cc056824f11461a7c1ea81a7008606c47ff81aa83631ee441c8d931b7e09e4184830f00ce00442d294b6835723240db86f119fd069e003899b11664d2203ac473119201b4418889500ea1f6c64088a103721a7c3518cff15aa289c55f406d800e01b4041857a80570084001802b033b0834003402b919233dc036818d015a228c1ea80070f720ea42d791eb06a233cc8078cdc8043001c001802b035606749f187db004205f40d38b3a835b207c6d9402195b63914681802115dd06ae015826100064f8c3ed8b3b0f7220c46838ee1228221f443d83130bda0aac7f6419d89ea000a0a3c0ad268d00ae0018147005606740d2cadb034a29da0d3c7b910623cdc77a87f31f720b6c4e594f90a6e127a0d2cb1f1b2e2b120cec147000600ac0abc00315b608cc562402b82ae0674a96802a833b001c0ab86750f720ea42d781950086179c8594195a3da001a0c6c0070f720ea42d78ee1060e1524284818b806633ca0abc0070f720ea42d7850f246205260038c751df5051e0018f0d15b629dc58f8d9700062b1400381090f7205141ea90ef114617b43ed80ad1062120a0a2c0070f720ea42d7810923da4a2c18380d1840e0acc08840538012379c35188a1055217f456890b11a6a186446f8053120e25cc2d980d0825f1a7c1274119800e0eac22940e58bfa41a206dcae315aa42dc07140b195b62cf457786e1166d01a60348b3c8157051401540a7a49a001a052c23f14e1027e450911307f10096577847515b50016535866315ad000e002802504a20ce400380a7004a001415781630006029404f8ed9181207942fe901504a2023473e8eaf03ba00e48568d4f06ee23d44cc881f01b602ac1248665205a2ecc231846105e2055c47440ab800e1efc2f88fb90ffe1d7443f84d503f60c4c16a81011669029600380a7004a001480a816304a2000c04f80071092387473e879b18ae079424081dd007242b462a86db1d5e11c40ff864d049213bc052408d811a001a053c0250659027e17e808d98a60dda012c025011a027c08c8ade813f0094046800500061cec04f80b115c61e545e782fb214210c40a4409f95a2289457b4025811a00140128e45013e2b7c5798ac90646212464a409f800a009472280030156027c424873b014d02ae0018005004a3914055812f013f027c00340ab800a0094722800301ca051c39d80aa828f2b840038025157203940028e45011a000c3f98c531aae2a1c0608ad3254a45e43b5888911160c94193939d105a026c5c740e5800e00140128e450006027e5688abb06464a945448c5315e9009604680050006009456f8af31672027c8ac8b14813f2bcc0ff8c5717f62c8c34f866d0c1200c2012c025011a03945708429013e444c5fd81dd007242b465b859128250396012800515e90096424808d000a000c39d80e5004a04bc053c429014d04be046853315a900965688ae907f217f445288a107ca0f9c621845503ba00e4856812f077e009447c40e5800e000c62987f310920234002873b1aae1e340ee80e501361fac05880070fe6355c629884902fe2a1c5698a6b0cd600ec5208adb09de19b4304864d09d600c441a8c9706061d4a072c08d000a0774568814715122b9c01c90ad00f229b44a0866b007606c47fd8aef09de1db43368dd311710236072808c830f37b400340e5912a0014072800282df354400340ef912a3652072c73b15c202c457a40e1964a2b845658d9714f902c621480aa80f7) (ReplayFast.packedGroup 6 0x28c46490ff121222049a280b906a233f42358bec81732e5410387d903124a4400840a3800a1b641568adb050622941548b11047e045459b407590621eec1888c7522b6360ca294071800e212403887f719021fe487780df221e0d1c0494071912a000c002807100ea02e442488a507aa024c0038831119219b40519177061e24248c787051abe2caa05cc0050006212434f80930147001c03888310cda18847f086271fe21f6416d897b0f12488c82180810b3a3494142409380061d94562800d15b501d600380050c1a11641d4801d15b62cdc03a88a511420f541f3814f06a6246405f9555152629dc2168b0080eb002435486a7152629dc5808a3f012501c63dd8311044e31d48f48d830be501ae89b80091142228c0b0945915c62b4c56a8add216e01762628ff6809f01c40e98021211609ec5898abf004b0c8c0794021959a00361918134800b000c002810900ba009402792f30286000c002810900420174027802525e62c5c356800d22221b6c34f87b500d6028c1ca869c80d7013c00180050212008402e8075004a4bcc58b86ad001a147c45193a700d6444c07087ad1511028e00387db07161d7426f84d5040607ec023806680eb001c012800500ba000c0be87db268d013e001800500ba008401287b50a1e50b461385cf048606b2012c003000a0424010805d112a009431b814301b222843ed94af096a0714a519159038500960038003000a1ed402e850f184e1e1441e8025009e26bc1da90c4809f001c61387d102f9009600182b90009003600180050212008457181c300190016010805d01460174010802500ea4ea40a180750042017400280b918a21f7402740b9804a01d4010805d000a228c03583e103be0c8c8898af701e62bc203ac02500060014010850f02ba0412012c895004a01740028e45004207e44564025800601740028e45004235d45e080e7034604ac7da8c511e5a083c51794450dc22ae2002c02100ba001405c80fb015a00946318074804b03ec02e802481f702e400280fa817300140108003020a0344a3c810b009e017403588a11146058428f800d22260f945448aeb01722ba2006c05d15a22b5456b928918b20032027c021009e2b8a085c02100060344082805d226e331c02787dd2646273a027c02100ba2d1457b8b272082013a082c02100ba000c0b580b0800b041425e80070006008402e80d128f24ea434f8105016201bc11b867304d21d940df810b000a055c0b287810f121434967853f137618a20b2c81f1f6a214c8cd8f14800b00145128ef28217000c08281bf00421d94085802b02af0a24593410b9de61f741e641058042017444a80a39b2a49da034c0650109017600180a3021201a402e87db00420412051c06900ba1f6c01080a3020b2284054c6a301b1028e051806900ba1f6c0108003034a228434f8c1703f9028e010805d033601a43ed88a10d46073c06c4069800e01743ed8021000601a444a819b070e2f2c05488a307aa22840b0810520f6028a082cf2b000d02a6003819b17961ed41c387db0752200c2d78de5072a547c45183d5221e4dac02194b719e5028e01080a3015204140e981e30f5a422c13d8a8c820b196457140a3800e000c05b88a10042147c0f58ae315aa2ae456b92890d5613b2034c05d0042000c0848895033501760038021000601a402e80b7014603642fe86a3049e185c25a94ae81b3059456a40a3800e017403480210006028c08287b5179652bc3ae84df09aa080c0fd806701b2011c05e907b0216021c4d78f7c820b001c00180b7004204140f581de820b000c0b581568147001c00183a903b2001c001802100d2017405b80a30a3e093c93b80d128f22b845a780e187ca058458b8b2501722a62068c7bd0329028e0b58b3a80bb01a425e806900060424056805d01c2001c3378105176a21e202ec00700d2000c08480ad00420ea402e90a301464b4c93b88a101020f5434f907d251601bc2b780d08147001c6ea80850ace13742ef86bf0b51017600383a91cae028c6ba805d1c4a098c72890ef04b24a32034c0070042000c3b281dd112a07b405b8069041207e42dc4209800e0084001850f02ba1ed43ae81fb20f5057600181ef18da05720f7cad5226e22fa034c0070042000c3b28bcb00d21c642dc8a2503bd07b644a81dd0042000c0f68043034a07bc0fec04b03f3289404a41ef800e19cc2878d75178224a46338c970dea13ac1a193c10aea20f413e41a58042069456d866f053a05720f6c1dd000607b400386730f7a0ebc0428e570d8a13742f58bf901a616a411587d71a6d01fe339807e83db000c15d81a483d701c40e981e3211609ec55f8d9714e1078e53f8d971599077e010851f15c62b5489b8ab915ae2b749448d2d1ade1e7c27641dd800e000c1d481cf112a03ec0ecc7b51d5a52ba07dc02100061d9403489ff01f616e2034c0690559073e003800319ee010c1d48021021222540df81cd0ce6073c851806f25a645dc36280810c4a102494685090a9e1c6c38e8258839f001c3398109075216bc03792d3010218942848552839b2b6c5128b3c837f2f044ff81031f6a1b5a0b2ca25163103ee01588a10d4603ea015ca25226d008601580210fb6228c0df8d9480eb050c450406ba946444c0e14021800601ac015802102ca12f4003802b0006)))) (q (q (q (ReplayFast.packedGroup 6 0x57c8bb89d7282d057e00384e321de057c7f0910f03f2055a0afc00709c643bc26d80df0c46020403381fb231e0d4424484871e2d057600394730eb61d8ca3491770c5e189c0408d4906960d342b6815c81d7001c0a180050056008400195010c1a05b407587db1c8e2284451815f100616940c4415f800e00ac00280210006540407587db1142228c1ea814302da391c35b860d0c4e19b40b287552516066c1f2815f05b9066e0028ae315a62a1c53580af15ad05963b0845f03b615fc16e83e505422b4c5438e5314d503ae00381430d6e00840b6859501d605920c4c067052a0b74570815f82be2a145348acd057a2af20b2c0070c5e18ac3ab8ba681d7001c0018021028605b42ca802b2a022254075947309c64a5c5658ae102bf3a6402f80f114f903ae00386b7010203ac5018bd91a920d2c1a6856b02bb3cd439c414f8fc62d3a0a1c22500560732095cafb0f622a32072c7db01c900ae0018021004a12f4015410586b22c32015c0070042001400187b300563344012814f1142228c34f83d502ba232405c81050cee06ac61b881503721c9c39686db10e62ec2082c0770f661bb472e810502861a740238814817302e4095415d804200140018adb02ba2b148128f4f16e105760038b0111460f543d980770752443c8628a77017e076c5e98a92829f00ac0018005004200943d987db0eb64bd40a18b3a828f068c67941438f661d6c0e488c9186e1bc40db813d297a019a03bc0070f66529a015c003000a0084015804f804a12f2015c0070b0643bc3d981c900ce037c09b950102be1b0c317862b09b6011c33c80bd18ea192477d40258f66072479b8f230e3d0086010802b24ee365401080ad0056228401280a9005600840128005167649dc57080ad114205841ea80030eca01dc08d805d00e2013a02ec245001251640568b43162e2c1c8f0805c80ef001c00186330dda017c56583a900ee1f3c2d780b1a3d6027e00383a906f62fb432a84491b3d01de00391fd08462f7c0584025813e18340158021000a49dc57083e5015a0f5445082dd0afe04d40388077168600945654135810a001a015c02b0042051a095c007075243fc97286f10dde36da082c8c91cba532c2f7859b0e5206dc6c940b9800e1bb446483a921fe1ca40db883901623ef4ab08567218502c69058eb6813f008425e402b909200ac03bc005004202b44518ae107aa01c401080030eca00345654071800e0ea402dd28b221e076c05f8b0714fa2f4c54c402b800e00140228003075e043c929820f00422b848128aca804300140108071112a000c05893a90d3e1a8c06c80750eca016c512802b026a2a1a015c007000601c40028765112a008405893a90d3e1a8c06c807500b600ac45183d5048a041411891fd0756308c22e81a122d64dac14840758cda3f8423e862680e30084002889500ea027c42480030eca01dc038803906b2113a038c0390d4e1b3c511828915d62c84547842907ba01c203bcad300ee2b5a04fc8490006341c72280030eca302405c8ad680eb2254010800500ea024c04f884900061d94095927117f628fc5738ae9022a13da095c0390d460fe444f92810852315423085bb058e1c82049d0b115a62b544a98adc80eb000c0108849112a1d9403a8e45012619b40958db31b62304c04d86db0e42193c16782c701ce0dac1f08460812721240494075800a000c68380750217001c418866d0c4213ac3048c811f12145459582850a5e2b0a03ac021112a4f8c53b8adb00722a4c5f586a7113e4df45778b3700e3304c12383a0804301d40388895021607e4010413580120b0c56e410b800e0024038800502161f3c03a800308b222543b283a90b5e288c0ab82fb0056228445186a907aa0d441038295144a292a085c075000a01c400188950eca0914085806b144a16e2085c00300ea03cc1228071112a0084082ca250012000c3b28add05a22ae2079c007010637548a28085107601942b487d902320a2a03ac00300e2001403a87cf01f6225408280f303dd03ee00383a90b5e47dc5f68fbd01f60402082c00300ea01c400287cf112a183408280210012289456e82c3150d041600383a90b5e47dc9698fbd010203ee41d94de80eb000c0028071048a1bec03a806b01e7225404aca25004101d6002807100061bec44a80750042025434f802b11410256003866d09d6034c31083af0c4e01148848d25002208bc919402180061d940108ae280eb2254001876515b628940104071912a00140018765109201c403a87db012a22fc0704095800e01d43fb90ef1902037c887809480eb01c40018849112a00143b28075023618dc14480e115fa1c2c59040e195f601dc586407580ea025600280711092225451180030eca0a2404a80b9801a2b0203ac00300e601c40518071000a000c42488950eca01d2051c0070752395c41888c921fe428c9a2890925a60a2c03380810ada1f6203acb1f00ee2c02039c0070f76478a038c849112a01c403987db00ea228435180b880eb001c03987f721de32040388003109222541d480a3119206e4ab08ce1089221bc66c4073912a21240018071000a01d405c85fd0d4601cc00386a30bfa21243b2800d016e2af467a8ac680e701cc5698cf515b902e6001876515aa003455f4075800e0014001807500e220c442488950752) (ReplayFast.packedGroup 6 0x17440db930908ae3084172826d20e6076c6c38b17168633bc58340279192009a02cc6ed119219b435b8059241e184c622862680bf001c0aa8311092e017c2b3869d02ce44d4036d10f08da2fb202fc00721de4ec40334047800e008c00e8311146a0374023804d914222fc3548ad51626078458a4047800e007451a831101ba033444a8d87162e4d745a14039947e284a017c56b096500ae0018029958a0e4c53b40238006002c0038adb146a00a2006c007280233ca005ca77074e2a4a002d54d1571000e00281630006002c810800d005e008c12f82f9065a04c40048c13207200e4470896d11de247448388bb103e26641918249204a3a64636820f09de490473e82130056405417b8a531d4a0f647ea402b800e002431987ab0eca1164240809d007603a46b98ebf11aa213c25b8fd5009a0352011c007005e00140059021001a09240b180030eca0d6c3a28e7d0056008c80a82af05ee1eac81c8c13007201e4497841b14a5008e003804703ca288c0114047800e1d14023920b084622ec40f8f8f1d5d011e00383a917da4a1c073820f084a333c261402f800a002c810800d02c6000c7449039008e097c17c83231a862dc48128e9921a2304c40f88ef00f223e448a892f127200bc1d18685141a071c1e5402f864600bc0e38277053601349f24047800a058c0059021001a09243d5903900061d941ad802b11ae00e403c892f008e405433f8d4f103e008473e848105ee106a023c005001600340158377000600940f2805f1811009607d86fb0f9d008600383ab0462308c911804504d60402006c00502c6000c015800d04be0be45b890251812207c1078f2d03c900360158005000600341bb8025004219fa012c007004207941b480238e023022010c9ff1d5d00360038003005600141bb81bf03ca19fc604842317da039c09090d480170014001800b004a0dda005c849000a058c00187651d12002c80a82af004209243d28d4f18aa207c0118ed907d61994015902d007217f46c88e4b001a26ac340825f059e0b1c165831708c20f2c73e8c0b111229644694023800a058c005802100063abc015867f0cda0a7412f810b09790086002800b055e058c001802b1d5e30240f28787144e2daa005c0051092058c001876500423b64036800b008e3a2412487a507d619942fe8e4b07ee40b41f582491d12212424080450186043c73e802312ea25dc51480ed12160a9c767400b90921d947578047000e23241d480b920ca1a7c005406d800a000c1968eaf00da0be4239813080db06341bb4021800a058c001802100be0cb46048eaf03ca11c400e829d04bd017e003842305f210841d4928717da08dc0738a0f017e1092015c0050659008600380030042020c0158053919201b2015c0051092058c00187650056011e006825e8057001c3dc83a91e1a0514851804321de1524183924f0315008600280031d5e15ec1b34005800e000c0028021008e017c04f80d90d46228401587db02fa480c3f18de70552289404a8052813f00ac04f80ef1145027e023805f00562254979814f15c2227c58b8e1515ea10a4230898f01f2118a02fc0030042009425e805f1146000c01080250056365202fc0070042001402380030f66334401281c900561f6c0be8d4d25ea013c02f8e45000e35340be87b31176207c8b69167184a42f411d405f8f6607244b08eef1a9a3694378813d0d3a019c26c84c8809f098490b8e68808f00ac0028047009e027c02f88a10d3e4f8c03a90f8813f0014015805f009e000c01080a9274e228434f804727c601d404f40a9800e1edc1008fb12a49017e003804f0042000c3ed817d008e00ac02f889f0552480c1b78095805628945688a872a5e0bdc7a8809b0395017e0038005009e008400187db02fa017c04a804700561d94452869f00ea055c04fca2503350256003804f0042000c3ed817d00562a4c04a889f17d5025659e937d1d4a2bba02fc00700420274001404f808e00840278002808f011c44a802b268d011e44a8b3b000e000c0108047112a00ac00287db02fa4bcc34f8b0700ea29f45928b4f015e2a6202dc09d000d011e0038003004200143d981c9004a160c03380df0d8618bc26d804703f604dc7cb8eee808f011c05e94cb0d3a50f4a7a81a3289500ae01580eb00b61f6c45080a9000a03ac02d80950fb6228444a88a310ee050c57083e502c22c5c5658d41013e017a0a1c89500562d3a06dc0070f6e529a04ac0070fb6050c075802b000600841d48803236e258445183d5221e0d440b38fd70eaa22541c3839521be1a749b58a1717d9016e075802b08b2001402d815d01b21a8c6f388a10552025485880da82bb016c00180eb0eca22545708acb267e2dc4191805f1b521b9c58b8df904f61c8204fc5fb0801016e003800500560084001817d01d60ea40898895013e228c1ea805a813f001401580eb0286044c0018ae1169e4af40a784590fca40e45838a99162e385446f891d2aaa0574376809f108a29f20aecb2525fa074c12e4113800e03646f383d5221e02fc87e8113144a42c208bc1cd112903ae08b8021028600ac075815d097a001c01087db11421a7c72380df1fc207f20aec0070752395c72384bc81ab347c06a4117800e00840a18003013a0014015950101d61d940ae811715c10576003815d09c6)) (q (ReplayFast.packedGroup 6 0x9148a2800d011216ac718803504a23a24124843d094a0e7420f90ad0026063c448403586fa16ac2068035112a227498292770d56278201ac6a30bfa28946c88b448053001c001801b003a2d541c08e57010a019436283430f8e01146448bf90cda00a4003801b16aa021400e86c500060e0472b806506861f1c24e804519122fe433683db0c1a103401a93031b0e0c845a1889d24ee38340c140358cae22547108a25051100a6128843d08ce0eb200ec0030052001c00e91fd243e108c45d881f005e340c112402fa41648ea00ec003003a00a2015c0070f86529a013c38f072610da00ec01b048a0d6c00e9481004e00f421e81172605009e003803527aa43bc9db8201003a006c1318003070245140068089251e009c33d813319fa108c5f44027801a006c07a86bf0ace1bdc34e401d800e351c01a401b803a009c00e80031caa001c017801d0036000c3dd8311005623240238049008a461444188851072025404185a7036e19dc4ed403387262af2015c01d005500be00e80031caa001c00d800307021eec03b8311005e23242398045230a190413a8883110a325c418883904f2206ca7e402f80060074023801b00ee0e0401983110f76015c02283df24a61904017867b00f2018c008946700bd018e28b864d117e1bda02fc67b1c76362432886f70a2a47ec1fb819f2a6500be031800700e6020c18880770f76021402c805f00221df48a684d7097a00ba031c00700e6020c18880770f76021402f877d0caa12f437b405f800e0164a6f887f01022cac2cf85450c5d016641b85e310fd015e27a801a808f097c1c984808067001c1158bb8803b006c0018381003a47e4360401d800e006c001838100ae232487f801d00b200cc3d981c9033a018c0338815200621ec9728837028e20e2019c0590036000c1c08057003a487485180430046011c019805f00da024c1d38a3f022a2a3202fc05f017100ce003818d036202242248cf32ac200cc26885090ed101b608d801b0eca212411f80e080b3001c00d80030702015c00e921d01fa395c8ed8c8101450076003801d00b223f404488370a2e1bcc7b98ce70161017e44a812e80af006c02b800280b31eec9188311175d015e90e800a804739f41d384808037000c00d8023239901063978056804f473400140238036000c360801b000601040018381014e000c00d8059004e2124011806d00be0292036c00300aa0e94535915914e10156574866914d9009e00380030036009c02c838100aa387401186cf00bf0e940598ad080b329ec1d28af280ab001c336860909d6034c1a881af061a09b4114822d19f1010680a83a50901009e00d800315de0e9453b4023800622548e5401b80060e0400d8481074e0e4c73e825f004e09243358023000e28d4128824900823b6418888c90fea43fc7448377119220d444087db1951010600e81e51c42001c04286c51082007418888c90fea125c3868041210a00442b3869d251e01b2020c1070aba45ac9b585970d39009e00d800309020e9c73e839304be0c441c0802311921fd44cd883506ed008e757801b8006010472a80550082009c42480030036288c011863700be0e9c54786df1961008e020801b004e000c51180550046212407e804700b20a24591401b800601040218055004e008c4248381021a006c6e780a5074e2a5c54a81e9150d006e00390ff0ce6006c8bb86c508125584946910f2ac607dc31294bf0101006e00388c9213e01bc00d8e4118ce43bc94b910e80bf046c11f8cac80ab0104001804d912a476a023ca95074e29e2020c007004e008c0018a3500aa011c04e847900b215ec02087db009901660f4817e80830c4446485f113361f143398041012a4f2c04887230116211a023c007146a0c4401188c900060e0402c805f0be21f14023409d94f60e4c5644095800e43bc669934926120b9431f405f800e008c51a80590006015418888c907025214022918511460f549a485d1036e4c2422b8c2105ca09b483981db1b0e1d2c5a14059800e0c4446487db0af601148c281410de2032202ac027004601540038a350622037487f88c911460f549a485d1084622ec604881f20e62c9202ac023004e001c0018381146a0c4406e90ff1192016402a88a111461a7c1ea92e5012a174202ac8c9133615ec40f805f1c32015202fc007119237342e895630dde017a023c8a307aa011a04ac6ef2ac501660038a350622037430680850afe228445182dd07ca0a9456f8a5715b9009e00180271caa001c01380231192000c1c090ff003a01640a980950f9601343ed91db01ba21ec1848833001902560038043003a19c409692ed29fe025426685a321de12e407b932e812b001c338812d25da010ca7f88c9241e184c64b95631f4655842688ec080b3001c00e815105da03343e586ed02aa43fc464800307022284451869f07aa1ca40238309061e11dc0068067250e159c0ba823c808f220c7088490804f001c011884900060e0451a8047004e016403c8095245a024c052839303ce2b240f08ac6812b23244cd857b103e22e445d86db084601549074079957e0e4c5384059800e0c44464866d09d6034c067826d261230840db86990109009e0038047146a008c3768059004e01140a08007004601148c28a350622232400183811142228c34f83d50e52) (ReplayFast.packedGroup 6 0xdc03a8b3c804f00e401380d7026a031c023808109ae145425982671eb615942cc80b5108603a424780870cda03b2071c09b00060094044808507120f5c21180110a2e31e204cc07101361d94025810d1caa00240808a8480a347345788abb00a22bda038c00d00e2093c7ff8004811702b4451824f02c21aac1f788ed124a2b2c2178b4313f64ee2038c00d1092026c3b2800501ce038c0738061001a02b403880991142228c1ea869f013619b431384b501de022c0ed8751168503be33680b30c42000c3048f8919b200440dd85151b3e46cc22580ef264a36ba073c061000a003405680710132228c1ea88a10d3e010c04d867306523c342f384b5034e022c960810681330034056884901361d9400280610132011405180e39446034e1448b2481471eec33685f7016603bc069822b1a6e327c0f8826f192e45dc43388690e45026600188a10d3e01bc451802904560f5402492eb00ae0d0a038c09b08b201c4053800d000a038c58b408388b23704071889880e3000c01c845901360ee400680ad00b2018402980a3114601c4127869f02c20014353809d054a020c05f862f096a2b2c3a8809914f1028e04d805311920164056800300720e6431080111142090434f81a91fc202fc53e8a99085a2c1a041ca7d164a2b2c07880fe80c3003459d4059800600e43dd80d7026a028c188808300b2039c05a88c900c216f204dc005001a02b40878b430226228445186a907de026c5a4410f800a11640068d87015a000c1dc88a3049e1a9c354810e82272bc46c380ad00060ee445088a326b24adc0b0809c8137026c50941119cb61792071c6a301c62282087c09d26b22d0a071c5fd0d46000c1dc88a50c2e0aa42c780e2821b29e459087af158d01866e8806082170024546410796421b7c99a4015802a047201bc09b006d002600482c282030024168405180120142003c745000d03ee6078006802f005c00340f99a92001a07bd3d5000d03d6619800681e734bc00340ef9656001a076c1bd000d03ae629800681d32fe400340e79bfe001a070c501000d037e943800681bb044400340d99fde001a06bc3d1000d03560b4800681a3379400340cfa21e001a066c137000d0326a878006818f172400340c3a516001a05ecfd3000d02e6a9280068103020400340b784fe001a059c4eb000d02c62ca80068153334400340a7816e001a041c083000d02960be80068147533c00340a19046001a04fcde1000d02760048a4a812b0a44003409382ee001a048c573000d022e8d680068113308c0034085a3fa001a03ecfd7000d01e60048a2080ef431c003406d97ea001a035d0dd000d01a65e6800680c7355400340619896001a02fcbed000d01761d4800680af037c003404d8692001a024c357000d011e1a980068083100c003403d880a001a01cc3fb000d00d61018006806707dc003402f83f6001a015c201000d00a60f98006804f0ebc00340258756001a011ca8d0f362c52010ca930f362ce200eca8d0f4e2c4a00dcaef158a10bc681400f8856000a000c0090d56228c0b08ff70c1e50c426284bf0c2a24841528abd00022232006c8970005001644c8003800600143608007000a000c1c091cd001e00349db93d5052605cc86f801b09ca380c8e5401b800e000c00291cd1a8e0032007c007000600148e68381001a08049db8d4727aa0cc450180df008a020403e81ae801b001c0018005239a006c006823123fa308c06891330e2a0684010916b0a321e22006c411074a10da002c01b00060014006800f0046289402640158f2a47ca009ca8d074e29c2007c00314d60e9c543400d94fe0e9c54d400588b2006c0018245001a003c009804700f2001473980db08f200543ee8d310f3e147c45186ad0d560f9481c8a5d1216215442d8977104e176200ac0091ce601e4023945908f21f7469888a30d5a1aac7fb84c500660052009c007001e003400d80030c1a19740238479000a39cc3ee8d3111460f9c1f28a2513ba15fc042400f800e003400d874523fa108c068800f06ee00940988894801f001c0018381001a006c00780b701a21d14009845323fa112490f916b0142091403580e7003a289444a824f24ee2c5c356805c803b51645848b45163249fc5938a3f23c2417470a8bff18d1004e00391fd0846487c5ef802e801f001c00691fd0892375490f8745003a006c00183810c4203cc229916b06424dac1a983d50051003612284590036000c006800f002600aca408027013a01e443180051c2a42b4739882101ae42dc45d890b14ba26fc42c4005800a000a013c01b024d004e006801b004e000a007c00d003a091400d8003070202740138205018e4c0c0078ae1169e2dc4460821d1649003e003820106aa037c33680690ea50036003824500360d6c009800d001e09440b1902103ca08746a38248801f001c006803500264f5487783d502b615fc00d8113112a05c4570400d800e00d400993d5081243bc20593b70402007400d80030702003c8a2922926d2437c67e8c97001a3c8c714853d19920704237846d0b9a1ca451e811306ed00d6003801327aa43bc20583d5003a006c102806109c604943ed802991460dda009c01d0036127421b802906fa19a400983db0bf600d412880411d1100d66b78b552a0e074c13d8b4b00722d12009c37d06b6))) (q (q (ReplayFast.packedGroup 6 0x400882510f2a1e6c810808d1cf9004600580010022004c00c801516ba00ac01080050bfa1a8c0118de707aa03dc97f9304804700043c580031c4e2e5c04840218002005400580970f2a074200cc0130022002c39d8001109200640118a1f000a1a8c0068021114a0fc403640218002008c04b86690af9006600980110016001400c8877004217f435180270c3202fc8b780f2804f00043c581870015008600089b716290066002800b005600043c5801900921d8405f84b50042009c2fe861c804f002c0758011162d0086005800501d600447ff401980021e2c0018041007a0602009c0110002002c0018069018200540098005007e373c01186a30bfa003422c83b90c3229f40658fe7114a005e00b88a08027002c000800300d20082008c00b0002004c00c80112902150c00a40118016000400180710021006600580010f16000c05c803d00ae03cc0c380151f760302009c00b0002000c0348015002303040ff8020801700340008b430f1e2d22003c7b30392001c7b99149089a040c1eb86f501520dfc64984c91c4601342de40018012000400883810016004c06c8e5500ba1b02005c01107020004001800b000a009c06c8e550d82003400c402780220e040008003004e0044002800b0c1a000400180691caa110402a800d1af1009e36091cd005603dc03583d509c63232005c0110002000c0388e550d8203f40054011801a00140328027006e0042013c065004e001400680010026016c39d8849007641e4036c07b162d00ee01d8ae880cb009c002800d0002004c01a8af5006f00dc5a740358f660724424805b0eca0a240418b24804f00140068459006a009c008c00307722d3c53e8b1705f6379c00888be80bb000c01c805d00da033c03e81851855009e01a80130006000406d803908b20014006805b10921ecc01381c91622019400f8e5d18ea00fc05a80a90b7a132409f8815186d01963d981c9000600e402e8441019e01f40b385bc806b000400981090006036c22c8005001a016c1dc80850032018401a812314fa01e45924035800600e4310807f0cda02d403280350af20124740808125d608d405b8c9702b1006606d803900ba110403680cf018601d461591c5005e47949b5828d091e0f4c0c98018810b000c06d80390f66160c0e4806700da015c02480850b7e04443ac8d7e810b00e43d981c90b06019c02b80cd00da036c0a48e5d08a2035409f80a080f32a640578b068023004403c4037a0f200da02fc0070f6620c40948fb9184a1dfa01bcc59006d007e5868a710f5e2afa009c00300260034954801f209e2c9200fc00d00be004c00183b9260a4bfc22c800514fa007c58b8de7117e00440a78078803f0004001801300be003498292ff00d2001459d8459077219b403f80b3052a019400f87cd01621f6c45088a30d521a9c04e407b8d46379c45f82971fcd017e009805f001a2c94001930303ad017e009805f0002183403d800d26062bd469a800d00062d3c2518037113101ee001803900d2017403680cf00fa27c202fc01300020034982805f0846015202fc013001a4c0c57a800d000622645a79079094600da02ac00d000600e4034805d00da033c02f80df023e2c5c03a80d10b26475c01780dd01f6098c4e240319bce01ec87e40138062004c00688490006015444c407b87aa02fc079405580021cec3518de7117e0aa401d8d3514fa19a48d08fe68077183402a80268063003458b8003000201c4018800d0026212459d81ff14462bd453e8b490fd62a645838b25007613e43c9807a806300340098001000600c458b8071076a01d4041cb3b00ff19b4059859280eb019401a806a80e300ac3e0816f0a6a2054028c057012100c60068b17002600040018899167607fc3368609016600c440a85930d8a00d404889d701f1004e424800308b2004c0068a7d0cd22264013c0030772009635185fd1bce08fc4508fe71be2005e2c78078802700040018013001a2c5c00b8899004a04440ff82b703221b7c591402580060004034800d162e005c44c801301fa02ac04740178002003458b80c51675004e32b800d162e29f433589e3160d00462fe866916f500060008009801a0dda000c07100120004006824f000a1a8c0098b1302162c62000c09b001201c400680110002005c1228b17239a022c57a4017800602240428119089a45ac9b5800d24ee0f5404a4001848a0024071800d049e2d0c7ff809b0012029c12780ad167605ac0008b168023000c004809b014e020a004c60d000a009400480170022026200bc009000a0034056807101361d9445092770d522bd41f7803706750046001803900ba030c2208c2b172a4622004c025000a0034056860d00e2026c00183b900a211640138e55114249dc34f86a90d4e027414a80090cda188460b8627016602d43e7910900ce393407480112876005a004ca93166e002459e4051800a00340568071013609a445092770d3e1aa457a83ef00a219b403a8627016606642a3807e80a300dc59e4027807201b402e80c3088230ac1eb8b9507a6005c05d4025813600340568027004a001453e8b250f5e2b2a012c003004a02240428119089a45ac0408dcd008d009e122800d00e2026c00180e3004e01c4002800d015a2284354869f24ee183404d8765261e014436d83ef1aea) (ReplayFast.packedGroup 4 0x2c006805d0006017c44c80010f1607249cb8549060e01dc033844d027616f40178ce501c207546d780930a6e14e43ed8c3b05590036001800b001e000400881091d8622640068034801f00440008013001e0072009c01100021504a3c804300161e2c0018013002a0ed403086730be20ca47ed84dd00ee01ac0238057010200cc1a140158022003405680010a8251e4021800b00c219cc2f38bb5034d004e00880010a8251e400580030072014c0a28f0d02222262008c011001600043c58003002600ac05280630b4a024400a8019173e437c00683868033004c00a80030056002c05280630b4a024405f805b09aa006444c90fd162d0066001802b0016029403185a501220364000878b03ea02f200ac0030056002c05280630b4a0244084804501e9004e00880010026003c5ed4013801a00440009459000a004c00a8b430f3e012a00ac00b00021e2c337850f20d900460018011001602943ed80eb00e22c5c45f80048023000c0088dc1001f0014351800e8023003c002884900161d940008011008a101c0518a23001a034a009c00b00021e2c0ca40118d3e004400580010f16000c78681390026006c33985f100de06d47ed8029045620dc0a592eb02f22174318805100cd004e008800b027206cc00d4011801601cc02c400b8016)) (q (ReplayFast.packedGroup 3 0xc0098015000e002c007805b00620012001c013002a2124005800f00b6000c1dc8459004a001200ac00d002204ac0004013802600043c5800f001607249cb8067000601dc0038011076a027c064401380021e2c007800b03924e5c033814d000e1164002801308e6003431b800b001e016c00183b9003e1a8c30b80171bcd004e006800b001e016c15682830fb6065c588400780021e2c007800b03922124006805b0eca000c02e805f1132004c003801511421f6c6a68c83096a05ec7f38104802b002c007805b001a1cec354806d07f1004e009800f001a01740018011113200043c581c9055a1f6c0274013801e) (ReplayFast.packedGroup 1 0x9001600043c5800f00b6000c00286a301ca2282001c003001a004401680008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437828 : (runProg 6 (evenMask 217) (s2437828,get4 s2437828 0) p2437828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h48 h53 h58 h59 h60 h63 h64 h76 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437828 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2787,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z886,Z3957,Z886,Z886⟩,Z1511,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z308 71),Z2909,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,(R Z4030 u76 76),Z1037,Z1037⟩,Z1627,Z2280⟩,⟨⟨Z516,Z3412,Z516,Z516⟩,⟨Z1191,(R Z4105 u48 48),Z1191,Z1191⟩,Z1769,(R Z2433 u127 127)⟩,⟨⟨(R u7 Z694 7),Z3743,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1375,(R u6 Z1912 6),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u63 Z2811 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3975,Z916,Z916⟩,Z1533,Z2154⟩,⟨⟨Z368,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z368,Z368⟩,⟨(R u6 Z1071 6),Z4049,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1649 1),Z2334⟩,⟨⟨(R Z551 u140 140),Z3488,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u57 Z1226 57),Z4125,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1800,Z2479⟩,⟨⟨(R u71 Z729 71),Z3811,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1392,(R u70 Z1947 70),Z2659⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z2854 u127 127),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z949,Z3993,Z949,Z949⟩,Z1561,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨Z424,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z424,Z424⟩,⟨Z1110,Z4067,Z1110,Z1110⟩,Z1704,Z2361⟩,⟨⟨Z613,Z3550,Z613,Z613⟩,⟨(R (R Z1293 u58 58) u154 154),Z4147,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1832,Z2551⟩,⟨⟨(R u1 Z798 1),Z3908,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1440,(R u71 Z1993 71),Z2686⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2889,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z4011,Z984,Z984⟩,(R (R Z1609 u64 64) u160 160),Z2232⟩,⟨⟨(R Z468 u76 76),Z3328,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u71 Z1153 71),(R Z4085 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1733,Z2395⟩,⟨⟨(R u6 Z653 6),Z3637,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1336,(R (R Z1876 u5 5) u53 53),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z854,Z3941,Z854,Z854⟩,Z1487,Z2039,Z2766⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2792,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z895,Z3961,Z895,Z895⟩,Z1518,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z312 71),(R u57 Z2927 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4035,Z1048,Z1048⟩,Z1631,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R Z524 u76 76),Z3422,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1198,Z4109,Z1198,Z1198⟩,Z1775,Z2465⟩,⟨⟨(R u7 Z701 7),Z3749,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1380,(R u6 Z1920 6),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 Z2815 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3981,Z926,Z926⟩,(R u63 Z1538 63),(R Z2165 u105 105)⟩,⟨⟨(R u1 Z377 1),(R u125 Z3186 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4053,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1658 1),Z2339⟩,⟨⟨Z586,Z3498,Z586,Z586⟩,⟨(R u57 Z1234 57),Z4130,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1812,Z2485⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,Z1402,Z1952,Z2663⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2859,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,Z3997,Z954,Z954⟩,Z1566,Z2205⟩,⟨⟨Z433,Z3310,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4071,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1715 u2 2),Z2368⟩,⟨⟨(R Z628 u69 69),Z3599,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,(R Z4153 u53 53),Z1307,Z1307⟩,Z1839,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z806 1),Z3916,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z2000 71),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2895,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,(R Z4017 u76 76),Z992,Z992⟩,Z1614,(R u60 Z2239 60)⟩,⟨⟨Z477,Z3372,Z477,Z477⟩,⟨Z1163,Z4091,Z1163,Z1163⟩,Z1743,(R u63 Z2401 63)⟩,⟨⟨(R u70 Z667 70),Z3644,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1346 u59 59) u155 155),Z1881,Z2607⟩,⟨⟨Z863,Z3945,Z863,Z863⟩,Z1492,Z2045,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z3965,Z899,Z899⟩,Z1523,Z2124⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u125 (R u121 Z3137 121) 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1055 u69 69),Z4039,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1635,(R u125 Z2305 125)⟩,⟨⟨Z530,Z3441,Z530,Z530⟩,⟨Z1207,(R Z4115 u48 48),Z1207,Z1207⟩,Z1783,Z2470⟩,⟨⟨(R Z709 u143 143),Z3754,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u60 Z1384 60),(R u6 Z1925 6),Z2650⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3985,Z933,Z933⟩,(R u63 Z1543 63),(R Z2169 u122 122)⟩,⟨⟨(R u1 Z385 1),(R u125 Z3193 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1093 70),Z4057,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),(R Z2352 u48 48)⟩,⟨⟨(R Z601 u5 5),Z3506,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,(R Z4135 u53 53),Z1274,Z1274⟩,(R Z1823 u164 164),(R u57 Z2496 57)⟩,⟨⟨(R Z763 u48 48),Z3866,(R Z763 u48 48),(R Z763 u48 48)⟩,(R (R Z1424 u76 76) u124 124),(R u7 Z1968 7),(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2875,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z973 u148 148),Z4001,(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1583 u127 127),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R Z442 u2 2),Z3317,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1130 7),Z4077,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,Z2374⟩,⟨⟨(R u6 Z638 6),Z3608,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4160 u53 53),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1848,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z814 u145 145),(R Z3924 u48 48),(R Z814 u145 145),(R Z814 u145 145)⟩,(R u125 Z1470 125),Z2005,(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2899,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1001,(R Z4021 u76 76),Z1001,Z1001⟩,Z1618,Z2254⟩,⟨⟨Z484,Z3378,Z484,Z484⟩,⟨Z1174,Z4095,Z1174,Z1174⟩,Z1748,Z2412⟩,⟨⟨(R u70 Z674 70),Z3663,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1354,Z1890,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z872,Z3949,Z872,Z872⟩,Z1497,Z2054,(R Z2778 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,(R Z3969 u53 53),Z905,Z905⟩,Z1529,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u125 (R u121 Z3150 121) 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4043 u53 53),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,(R u125 Z2318 125)⟩,⟨⟨Z540,Z3470,Z540,Z540⟩,⟨Z1214,Z4119,Z1214,Z1214⟩,Z1794,Z2474⟩,⟨⟨(R u71 Z721 71),Z3769,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u60 Z1388 60),(R u70 Z1940 70),(R u60 Z2655 60)⟩⟩,⟨⟨⟨Z141,Z2839,Z141,Z141⟩,⟨Z942,Z3989,Z942,Z942⟩,(R u63 Z1550 63),Z2185⟩,⟨⟨(R u65 Z399 65),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z4063,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1696,Z2357⟩,⟨⟨Z607,Z3524,Z607,Z607⟩,⟨Z1283,(R Z4141 u48 48),Z1283,Z1283⟩,Z1827,(R Z2511 u53 53)⟩,⟨⟨Z781,Z3901,Z781,Z781⟩,Z1428,(R u7 Z1977 7),Z2679⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z2884 u64 64) u184 184),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,(R Z4005 u53 53),Z978,Z978⟩,Z1587,Z2225⟩,⟨⟨Z453,Z3321,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4081,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1725,Z2381⟩,⟨⟨(R u6 Z647 6),Z3613,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1321 u122 122),Z1852,Z2586⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3932,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1483,(R Z2033 u48 48),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2904,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1031,(R Z4025 u76 76),Z1031,Z1031⟩,Z1623,(R (R Z2274 u76 76) u124 124)⟩,⟨⟨Z496,Z3385,Z496,Z496⟩,⟨Z1184,Z4100,Z1184,Z1184⟩,Z1754,Z2421⟩,⟨⟨Z682,Z3691,Z682,Z682⟩,(R (R Z1371 u89 89) u123 123),(R Z1902 u69 69),Z2627⟩,⟨⟨Z878,Z3953,Z878,Z878⟩,Z1505,Z2063,Z2783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2788,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z3958,Z889,Z889⟩,Z1512,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z309 71),Z2910,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z4032,Z1041,Z1041⟩,Z1628,Z2283⟩,⟨⟨Z519,Z3413,Z519,Z519⟩,⟨Z1193,Z4106,Z1193,Z1193⟩,Z1772,(R Z2434 u127 127)⟩,⟨⟨(R u7 Z695 7),Z3745,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1376,(R u6 Z1914 6),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2812,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z3976,Z919,Z919⟩,Z1534,Z2158⟩,⟨⟨(R u1 Z370 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4050,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1650 1),Z2335⟩,⟨⟨(R Z552 u140 140),Z3489,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u57 Z1229 57),Z4126,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1803,Z2482⟩,⟨⟨(R u71 Z730 71),Z3813,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u60 Z1393 60),(R u70 Z1949 70),Z2660⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z2856 u127 127),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z950,Z3994,Z950,Z950⟩,Z1562,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨Z425,Z3304,Z425,Z425⟩,⟨(R u7 Z1116 7),Z4068,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1705,Z2362⟩,⟨⟨Z618,Z3559,Z618,Z618⟩,⟨(R (R Z1294 u58 58) u154 154),(R Z4148 u53 53),(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1834,Z2554⟩,⟨⟨(R u1 Z800 1),Z3910,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z1994 71),Z2689⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2890,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z4012,Z986,Z986⟩,(R (R Z1610 u64 64) u160 160),(R u60 Z2233 60)⟩,⟨⟨(R Z469 u76 76),Z3351,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u71 Z1155 71),Z4086,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1736,(R u63 Z2396 63)⟩,⟨⟨(R Z656 u142 142),Z3639,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1339,(R (R Z1878 u5 5) u53 53),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z856,Z3942,Z856,Z856⟩,Z1488,Z2040,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z3962,Z896,Z896⟩,Z1519,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z313 71),(R u57 Z2928 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4036,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1632,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R Z525 u76 76),Z3424,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1200,Z4111,Z1200,Z1200⟩,Z1777,Z2466⟩,⟨⟨(R u7 Z703 7),Z3750,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1381,(R u6 Z1921 6),Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z2823 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3982,Z928,Z928⟩,Z1539,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u1 Z379 1),(R u125 Z3187 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z4054,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1661 u161 161),Z2346⟩,⟨⟨Z590,Z3500,Z590,Z590⟩,⟨(R u57 Z1235 57),(R Z4132 u48 48),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1820 u164 164),Z2486⟩,⟨⟨Z745,Z3824,Z745,Z745⟩,Z1403,Z1958,(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2862,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z957,Z3998,Z957,Z957⟩,Z1571,Z2214⟩,⟨⟨Z434,(R (R Z3311 u124 124) u127 127),Z434,Z434⟩,⟨(R u7 Z1126 7),(R Z4072 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1716 u2 2),Z2369⟩,⟨⟨(R Z630 u69 69),Z3602,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1309,Z4154,Z1309,Z1309⟩,Z1841,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z808 1),Z3918,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z2002 71),(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2896,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,(R Z4018 u76 76),Z998,Z998⟩,Z1615,(R u60 Z2243 60)⟩,⟨⟨Z478,Z3373,Z478,Z478⟩,⟨Z1168,Z4092,Z1168,Z1168⟩,Z1744,(R Z2404 u48 48)⟩,⟨⟨(R u70 Z668 70),Z3645,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1347 u59 59) u155 155),Z1883,Z2610⟩,⟨⟨(R Z866 u2 2),Z3946,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1493,Z2048,(R Z2775 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,Z3966,Z900,Z900⟩,Z1525,Z2126⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u125 (R u121 Z3138 121) 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),(R Z4040 u48 48),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1636,(R u125 Z2310 125)⟩,⟨⟨Z532,Z3443,Z532,Z532⟩,⟨Z1210,Z4116,Z1210,Z1210⟩,Z1784,Z2471⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u60 Z1385 60),(R Z1926 u166 166),Z2651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3986,Z935,Z935⟩,(R u63 Z1544 63),Z2170⟩,⟨⟨(R u1 Z386 1),(R u125 Z3194 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),(R Z4058 u53 53),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1687 u105 105) u113 113),(R Z2353 u48 48)⟩,⟨⟨(R Z602 u5 5),Z3517,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1275,Z4136,Z1275,Z1275⟩,(R Z1824 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z768,Z3868,Z768,Z768⟩,(R (R Z1425 u76 76) u124 124),(R u7 Z1973 7),Z2674⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R (R Z2880 u64 64) u184 184),(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨(R Z975 u148 148),Z4002,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1584 u127 127),(R Z2221 u123 123)⟩,⟨⟨(R Z443 u2 2),Z3318,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u71 Z1139 71),Z4078,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1721,Z2377⟩,⟨⟨(R u6 Z641 6),Z3609,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4163,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1849,Z2579⟩,⟨⟨(R u65 Z821 65),Z3926,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1475 u89 89),Z2011,Z2729⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2901,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1002,(R Z4022 u76 76),Z1002,Z1002⟩,Z1619,Z2260⟩,⟨⟨Z490,Z3380,Z490,Z490⟩,⟨Z1176,Z4096,Z1176,Z1176⟩,Z1749,Z2413⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1356,Z1892,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z873,Z3950,Z873,Z873⟩,Z1499,Z2059,Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2804,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,(R Z3970 u53 53),Z907,Z907⟩,Z1530,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R u125 Z3155 125) u127 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z4044,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1640,(R u125 Z2322 125)⟩,⟨⟨(R Z548 u140 140),Z3471,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨(R u57 Z1220 57),Z4121,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1795,Z2475⟩,⟨⟨(R u71 Z723 71),Z3773,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1389,(R u70 Z1941 70),(R u60 Z2656 60)⟩⟩,⟨⟨⟨Z161,Z2844,Z161,Z161⟩,⟨Z945,Z3990,Z945,Z945⟩,(R u63 Z1552 63),Z2188⟩,⟨⟨(R u65 Z405 65),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z4064,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1698,Z2358⟩,⟨⟨Z609,Z3545,Z609,Z609⟩,⟨Z1286,(R (R Z4142 u48 48) u53 53),Z1286,Z1286⟩,Z1828,Z2541⟩,⟨⟨(R Z786 u76 76),Z3902,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1430,(R u7 Z1978 7),Z2680⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z2885 u64 64) u184 184),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z979,(R Z4006 u53 53),Z979,Z979⟩,Z1589,(R u60 Z2226 60)⟩,⟨⟨Z454,Z3323,Z454,Z454⟩,⟨(R u71 Z1148 71),(R Z4082 u48 48),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1727,Z2382⟩,⟨⟨(R u6 Z648 6),Z3632,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1322,Z1857,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z845,Z3936,Z845,Z845⟩,Z1484,(R Z2035 u48 48),Z2753⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2906,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,(R Z4026 u76 76),Z1032,Z1032⟩,Z1624,(R (R Z2275 u76 76) u124 124)⟩,⟨⟨Z500,Z3386,Z500,Z500⟩,⟨Z1186,Z4102,Z1186,Z1186⟩,Z1760,(R Z2429 u127 127)⟩,⟨⟨Z686,Z3694,Z686,Z686⟩,(R (R Z1372 u89 89) u123 123),(R Z1903 u69 69),Z2630⟩,⟨⟨Z880,Z3954,Z880,Z880⟩,Z1508,(R u57 Z2067 57),Z2784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2790,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z892,Z3959,Z892,Z892⟩,Z1513,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z310 71),Z2911,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z4033,Z1043,Z1043⟩,Z1629,Z2289⟩,⟨⟨(R Z521 u76 76),Z3415,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1194,Z4107,Z1194,Z1194⟩,Z1773,Z2463⟩,⟨⟨(R u7 Z697 7),Z3746,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1378,(R u6 Z1915 6),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2813,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,(R Z3979 u76 76),Z921,Z921⟩,Z1535,Z2161⟩,⟨⟨(R u1 Z373 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4051,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),Z2336⟩,⟨⟨(R Z553 u140 140),Z3491,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u57 Z1231 57),(R Z4127 u53 53),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1804,Z2483⟩,⟨⟨(R u71 Z732 71),Z3816,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u60 Z1394 60),(R u70 Z1950 70),(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z2857 u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z951,Z3995,Z951,Z951⟩,Z1563,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z428,Z3305,Z428,Z428⟩,⟨(R u7 Z1118 7),(R Z4069 u48 48),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1707,Z2366⟩,⟨⟨Z619,Z3560,Z619,Z619⟩,⟨(R (R Z1295 u58 58) u154 154),Z4149,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1836,Z2557⟩,⟨⟨(R u1 Z802 1),Z3912,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z1997 71),Z2692⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2891,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,(R Z4015 u76 76),Z988,Z988⟩,(R (R Z1612 u64 64) u160 160),(R u60 Z2237 60)⟩,⟨⟨(R Z473 u76 76),Z3352,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1741,(R u63 Z2398 63)⟩,⟨⟨(R u70 Z661 70),Z3641,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1344 u59 59) u155 155),Z1879,Z2594⟩,⟨⟨Z858,(R Z3943 u76 76),Z858,Z858⟩,Z1490,Z2042,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R Z3963 u48 48),Z897,Z897⟩,Z1520,Z2117⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4037,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1633,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z528,Z3425,Z528,Z528⟩,⟨Z1202,Z4113,Z1202,Z1202⟩,Z1778,Z2468⟩,⟨⟨(R u7 Z704 7),Z3752,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u60 Z1382 60),(R u6 Z1923 6),Z2648⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z2824 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3983,Z929,Z929⟩,Z1540,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u1 Z382 1),(R u125 Z3188 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),(R Z4055 u48 48),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),Z2348⟩,⟨⟨Z596,Z3501,Z596,Z596⟩,⟨Z1237,Z4133,Z1237,Z1237⟩,(R Z1821 u164 164),Z2487⟩,⟨⟨Z751,Z3825,Z751,Z751⟩,Z1406,(R u7 Z1965 7),(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2863,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z963,(R Z3999 u48 48),Z963,Z963⟩,Z1572,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z437,(R (R Z3312 u124 124) u127 127),Z437,Z437⟩,⟨(R u7 Z1127 7),Z4073,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1717 u2 2),Z2371⟩,⟨⟨Z633,Z3603,Z633,Z633⟩,⟨Z1312,Z4156,Z1312,Z1312⟩,Z1846,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z809 1),Z3920,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u125 Z1458 125),(R u71 Z2003 71),(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2897,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,(R Z4019 u76 76),Z999,Z999⟩,Z1616,Z2250⟩,⟨⟨Z480,Z3375,Z480,Z480⟩,⟨Z1170,Z4093,Z1170,Z1170⟩,Z1745,Z2409⟩,⟨⟨(R u70 Z670 70),Z3651,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1348 u59 59) u155 155),Z1884,Z2613⟩,⟨⟨(R Z868 u2 2),Z3947,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1494,Z2049,(R Z2776 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z3967,Z902,Z902⟩,Z1526,Z2135⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u125 (R u121 Z3148 121) 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4041,Z1057,Z1057⟩,Z1637,(R u125 Z2312 125)⟩,⟨⟨Z535,Z3446,Z535,Z535⟩,⟨Z1212,Z4117,Z1212,Z1212⟩,Z1786,Z2472⟩,⟨⟨(R u71 Z717 71),Z3757,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1386,(R u70 Z1935 70),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2836,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3987,Z937,Z937⟩,(R u63 Z1547 63),Z2181⟩,⟨⟨(R Z391 u137 137),(R Z3210 u122 122),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1097 70),Z4059,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,(R Z2355 u48 48)⟩,⟨⟨(R Z604 u5 5),Z3519,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1277,Z4138,Z1277,Z1277⟩,(R Z1825 u164 164),(R u57 Z2502 57)⟩,⟨⟨Z769,Z3897,Z769,Z769⟩,(R (R Z1426 u76 76) u124 124),(R u7 Z1974 7),Z2676⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z2881 u64 64) u184 184),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z976 u148 148),Z4003,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1585 u127 127),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R Z446 u2 2),Z3319,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u71 Z1142 71),Z4079,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1722,Z2379⟩,⟨⟨(R u6 Z642 6),Z3610,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1319 u89 89) u122 122),Z1850,Z2580⟩,⟨⟨(R u65 Z824 65),Z3928,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,Z2017,(R u125 Z2735 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2902,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,(R Z4023 u76 76),Z1003,Z1003⟩,Z1620,(R (R Z2272 u76 76) u124 124)⟩,⟨⟨Z493,Z3382,Z493,Z493⟩,⟨Z1178,(R Z4097 u53 53),Z1178,Z1178⟩,Z1751,Z2415⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1365,(R Z1900 u69 69),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z875,Z3951,Z875,Z875⟩,Z1500,Z2060,Z2781⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2805,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z3971,Z911,Z911⟩,Z1531,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3158,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z4046,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),(R Z2324 u105 105)⟩,⟨⟨(R Z549 u140 140),Z3472,(R Z549 u140 140),(R Z549 u140 140)⟩,⟨(R u57 Z1223 57),Z4123,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1798,Z2476⟩,⟨⟨(R u71 Z726 71),Z3774,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u60 Z1390 60),(R u70 Z1944 70),Z2657⟩⟩,⟨⟨⟨(R Z162 u2 2),Z2845,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z947,Z3991,Z947,Z947⟩,(R u63 Z1553 63),(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1103 70),Z4065,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1699,Z2359⟩,⟨⟨Z610,Z3546,Z610,Z610⟩,⟨(R (R Z1291 u58 58) u154 154),(R Z4143 u48 48),(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1830,Z2547⟩,⟨⟨(R Z787 u76 76),(R Z3904 u76 76),(R Z787 u76 76),(R Z787 u76 76)⟩,Z1431,(R u71 Z1988 71),Z2683⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2887,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z980,Z4007,Z980,Z980⟩,Z1595,Z2227⟩,⟨⟨Z457,Z3325,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1730,Z2393⟩,⟨⟨(R u6 Z650 6),Z3633,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1333,Z1863,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z847,Z3939,Z847,Z847⟩,Z1485,(R Z2036 u48 48),Z2764⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2907,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,(R (R Z4027 u53 53) u76 76),Z1034,Z1034⟩,Z1625,Z2276⟩,⟨⟨Z512,Z3388,Z512,Z512⟩,⟨Z1187,Z4103,Z1187,Z1187⟩,Z1763,(R Z2431 u127 127)⟩,⟨⟨(R u7 Z688 7),Z3696,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1373 u123 123),(R Z1904 u69 69),Z2639⟩,⟨⟨Z882,Z3955,Z882,Z882⟩,Z1509,(R u57 Z2070 57),Z2785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2791,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,Z3960,Z894,Z894⟩,Z1514,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z311 71),(R u57 Z2926 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z4034,Z1045,Z1045⟩,Z1630,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R Z522 u76 76),Z3417,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1196,(R Z4108 u53 53),Z1196,Z1196⟩,Z1774,Z2464⟩,⟨⟨(R u7 Z700 7),Z3747,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u60 Z1379 60),(R u6 Z1918 6),(R Z2645 u123 123)⟩⟩,⟨⟨⟨Z88,(R u63 Z2814 63),Z88,Z88⟩,⟨Z924,(R Z3980 u76 76),Z924,Z924⟩,Z1537,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4052,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1656 1),Z2337⟩,⟨⟨Z580,Z3495,Z580,Z580⟩,⟨(R u57 Z1232 57),Z4128,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1806,Z2484⟩,⟨⟨Z735,Z3817,Z735,Z735⟩,(R u60 Z1395 60),(R u70 Z1951 70),(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2858 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z3996,Z952,Z952⟩,Z1565,Z2203⟩,⟨⟨Z431,Z3306,Z431,Z431⟩,⟨(R u7 Z1120 7),Z4070,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1710,Z2367⟩,⟨⟨(R Z627 u69 69),Z3598,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1306,Z4151,Z1306,Z1306⟩,Z1837,Z2560⟩,⟨⟨(R u1 Z804 1),Z3914,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z1999 71),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2894,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,(R Z4016 u76 76),Z990,Z990⟩,(R (R Z1613 u64 64) u160 160),Z2238⟩,⟨⟨Z474,Z3353,Z474,Z474⟩,⟨Z1158,Z4090,Z1158,Z1158⟩,Z1742,(R u63 Z2399 63)⟩,⟨⟨(R u70 Z664 70),Z3642,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1345 u59 59) u155 155),Z1880,Z2606⟩,⟨⟨Z860,(R Z3944 u76 76),Z860,Z860⟩,Z1491,Z2043,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2796,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,(R Z3964 u48 48),Z898,Z898⟩,Z1522,Z2122⟩,⟨⟨Z315,(R u125 (R u121 Z3136 121) 125),Z315,Z315⟩,⟨(R Z1054 u69 69),Z4038,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1634,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z529,Z3427,Z529,Z529⟩,⟨Z1204,Z4114,Z1204,Z1204⟩,Z1780,Z2469⟩,⟨⟨(R u7 Z706 7),Z3753,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1383,(R u6 Z1924 6),(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2829 u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3984,Z931,Z931⟩,(R u63 Z1541 63),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u1 Z383 1),(R u125 Z3192 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1091 70),Z4056,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),(R Z2351 u48 48)⟩,⟨⟨Z599,Z3505,Z599,Z599⟩,⟨Z1269,Z4134,Z1269,Z1269⟩,(R Z1822 u164 164),(R u57 Z2490 57)⟩,⟨⟨(R Z761 u48 48),Z3854,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1412,(R u7 Z1967 7),Z2666⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2869,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z972 u148 148),(R Z4000 u48 48),(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1582 u127 127),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z440,(R (R Z3313 u124 124) u127 127),Z440,Z440⟩,⟨(R u7 Z1129 7),Z4075,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1718 u2 2),Z2372⟩,⟨⟨(R u6 Z635 6),Z3606,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1316 u89 89),(R Z4158 u53 53),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1847,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u1 Z811 1),Z3922,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u125 Z1469 125),(R u71 Z2004 71),(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2898,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1000,(R Z4020 u76 76),Z1000,Z1000⟩,Z1617,Z2251⟩,⟨⟨Z481,Z3376,Z481,Z481⟩,⟨Z1172,(R Z4094 u48 48),Z1172,Z1172⟩,Z1746,Z2410⟩,⟨⟨(R u70 Z673 70),Z3661,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1353,Z1889,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z870 u2 2),Z3948,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1496,Z2051,(R Z2777 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2802,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z3968,Z903,Z903⟩,Z1528,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u125 (R u121 Z3149 121) 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z4042,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1638,(R u125 Z2316 125)⟩,⟨⟨Z538,Z3469,Z538,Z538⟩,⟨Z1213,(R Z4118 u53 53),Z1213,Z1213⟩,Z1789,Z2473⟩,⟨⟨(R u71 Z720 71),Z3767,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1387,(R u70 Z1938 70),Z2654⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2838,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3988,Z939,Z939⟩,(R u63 Z1549 63),Z2183⟩,⟨⟨(R u65 Z396 65),(R u63 Z3231 63),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z4061,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1695,Z2356⟩,⟨⟨(R Z605 u5 5),Z3521,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1280,(R Z4140 u48 48),Z1280,Z1280⟩,Z1826,(R u57 Z2503 57)⟩,⟨⟨Z775,Z3898,Z775,Z775⟩,(R (R Z1427 u76 76) u124 124),(R u7 Z1976 7),Z2677⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z2883 u64 64) u184 184),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z977 u148 148),Z4004,(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1586 u127 127),Z2223⟩,⟨⟨(R Z447 u2 2),Z3320,(R Z447 u2 2),(R Z447 u2 2)⟩,⟨(R u71 Z1144 71),Z4080,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1724,Z2380⟩,⟨⟨(R u6 Z644 6),Z3611,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1320 u89 89) u122 122),Z1851,Z2583⟩,⟨⟨(R u65 Z830 65),(R Z3930 u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1482,Z2023,Z2742⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2903,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z4024 u48 48) u76 76),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1621,(R (R Z2273 u76 76) u124 124)⟩,⟨⟨Z495,Z3384,Z495,Z495⟩,⟨Z1181,Z4098,Z1181,Z1181⟩,Z1752,Z2419⟩,⟨⟨(R u70 Z679 70),Z3690,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1370 u89 89) u123 123),(R Z1901 u69 69),Z2626⟩,⟨⟨Z876,Z3952,Z876,Z876⟩,Z1502,Z2061,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2806,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3972,Z913,Z913⟩,Z1532,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3178,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4048,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),Z2329⟩,⟨⟨(R Z550 u140 140),Z3475,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u57 Z1225 57),(R Z4124 u48 48),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1799,Z2478⟩,⟨⟨(R u71 Z727 71),Z3810,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u60 Z1391 60),(R u70 Z1946 70),(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z2853 u127 127),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z948,Z3992,Z948,Z948⟩,Z1555,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨Z421,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z421,Z421⟩,⟨Z1105,Z4066,Z1105,Z1105⟩,Z1701,Z2360⟩,⟨⟨Z612,Z3547,Z612,Z612⟩,⟨(R (R Z1292 u58 58) u154 154),(R Z4145 u48 48),(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1831,Z2548⟩,⟨⟨(R u1 Z795 1),Z3906,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1434,(R u71 Z1991 71),Z2685⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2888,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z981,Z4008,Z981,Z981⟩,Z1601,(R u60 Z2231 60)⟩,⟨⟨Z466,Z3327,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4084,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1731,(R u63 Z2394 63)⟩,⟨⟨(R u6 Z651 6),Z3635,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1334,(R (R Z1875 u5 5) u53 53),(R Z2590 u113 113)⟩,⟨⟨Z849,Z3940,Z849,Z849⟩,Z1486,Z2038,Z2765⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2908,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,(R Z4028 u76 76),Z1035,Z1035⟩,Z1626,Z2277⟩,⟨⟨Z513,Z3390,Z513,Z513⟩,⟨Z1189,Z4104,Z1189,Z1189⟩,Z1768,(R Z2432 u127 127)⟩,⟨⟨(R u7 Z691 7),Z3742,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1374 u89 89) u123 123),Z1905,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z884,Z3956,Z884,Z884⟩,Z1510,(R u57 Z2072 57),Z2786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437828 ok2437828)
