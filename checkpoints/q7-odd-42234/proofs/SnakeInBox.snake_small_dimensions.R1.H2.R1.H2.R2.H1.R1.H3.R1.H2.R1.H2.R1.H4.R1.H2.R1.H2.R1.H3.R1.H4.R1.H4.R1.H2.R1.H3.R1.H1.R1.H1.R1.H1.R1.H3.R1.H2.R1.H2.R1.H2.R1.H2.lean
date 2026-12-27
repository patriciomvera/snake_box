import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2407798 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506487) (lf 155653) (lf 155653)) (node (lf 792726454291169416) (lf 16913318012) (lf 792726454291169416) (lf 792726454291169416)) (lf 11806208975238779568160) (lf 69825364418591)) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 13356277897) (lf 130857387475110)) (node (node (lf 972878685320413320) (lf 1785863) (lf 972878685320413320) (lf 972878685320413320)) (lf 828762948696850582) (lf 1712209) (lf 7449747505)) (node (node (lf 123705863954589) (lf 128654940913716) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 6510288983) (lf 3260675))) (node (node (node (lf 1220741) (lf 3178821) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 7121298999747529801888) (lf 140202699579599)) (node (node (lf 7748434236364146507923) (lf 139269) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 129207314784459) (lf 130857723322570)) (node (node (lf 2214830107) (lf 12080021521) (lf 2214830107) (lf 2214830107)) (lf 12953526453) (lf 14698586323) (lf 8523833451)) (node (node (lf 6644129827) (lf 117660227125306) (lf 6644129827) (lf 6644129827)) (lf 9298010295745849426076) (lf 121510733439131) (lf 3162383))) (node (node (node (lf 1286289) (lf 3424599) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 14161600707) (lf 12986944728738332016672)) (node (node (lf 47832446984211) (lf 14362386518) (lf 47832446984211) (lf 47832446984211)) (lf 33538930286643) (lf 7315628109) (lf 139104127639757)) (node (node (lf 14832378013) (lf 1867793) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 119311307530389) (lf 140754468831420)) (node (node (lf 99517413531813) (lf 139650862661696) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 68725987057693) (lf 3195163))) (node (node (node (lf 1302663) (lf 3441009) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 8412670172895966150788) (lf 8302034753247350751392)) (node (node (lf 10805764233) (lf 1187847) (lf 10805764233) (lf 10805764233)) (lf 828761849185206420) (lf 5302214727) (lf 69826438324271)) (node (node (lf 10805829787) (lf 1786024) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 12617996333166656897094) (lf 1153061708313116862)) (node (node (lf 100617059360931) (lf 15034171488) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 123709890928797) (lf 3162411)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (lf 106115691421873) (lf 140202833862875)) (node (node (lf 5570224147) (lf 3473789) (lf 5570224147) (lf 5570224147)) (lf 11215908654132681342992) (lf 972891882010476680) (lf 1925227)) (node (node (lf 120407194837147) (lf 1867783) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558581) (lf 14027448525) (lf 1007699)) (node (node (lf 12953329821) (lf 105565330604086) (lf 12953329821) (lf 12953329821)) (lf 139100906021045) (lf 14564384981) (lf 3350935))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (lf 1053944579064422562) (lf 9445602264933327044768) (lf 9371954918371161194654)) (node (node (lf 10182836931262867980292) (lf 1376389) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3959840787) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 2214830101) (lf 12482723857) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 14430134467) (lf 68727732019293)) (node (node (lf 11476983971) (lf 15436562490) (lf 11476983971) (lf 11476983971)) (lf 35738356244527) (lf 122610245001371) (lf 3293455))) (node (node (node (lf 1679517) (lf 3277151) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 46734412128323) (lf 123710025212065)) (node (node (lf 10671546515) (lf 15033475168) (lf 10671546515) (lf 10671546515)) (lf 33538930286613) (lf 15906480331) (lf 1135037413930598604)) (node (node (lf 8117414157133615939732) (lf 15704342545) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 121510599237829) (lf 2089087)) (node (node (lf 6641602578041397330052) (lf 15302557780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405487) (lf 12839492374438441746460) (lf 3211553))) (node (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 13893165251) (lf 9445746396616225063072)) (node (node (lf 10805747849) (lf 12080021511) (lf 10805747849) (lf 10805747849)) (lf 31339772796951) (lf 7449862223) (lf 140203773485263)) (node (node (lf 10671579287) (lf 15704850538) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 119311441748167) (lf 141304358772929)) (node (node (lf 6715398561535624495238) (lf 16913219708) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751483038) (lf 139103053717661) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3211583) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 106115691323553) (lf 123710025162911)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 118761216049288) (lf 109412288176133265261609002)) (node (node (lf 102815008776339) (lf 15704342535) (lf 102815008776339) (lf 102815008776339)) (lf 1405158271937331252) (lf 1008921229322190992) (lf 679987)) (node (node (lf 8265006124671624773776) (lf 123157516910646) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 15101272277) (lf 3547567))) (node (node (node (lf 1368199) (lf 3211601) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 5033730115) (lf 1843297)) (node (node (lf 14295408787) (lf 12214902838) (lf 14295408787) (lf 14295408787)) (lf 12148170899) (lf 5167996997) (lf 7315742765)) (node (node (lf 6241361941) (lf 14227767313) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550665754) (lf 8043744303020015894674) (lf 1711436586065559612)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 999920078253801626) (lf 3195157))) (node (node (node (lf 385041) (lf 3440993) (lf 385041) (lf 385041)) (lf 15906349229) (lf 15369543875) (lf 141302345490593)) (node (node (lf 14429708439) (lf 1884293) (lf 14429708439) (lf 14429708439)) (lf 11363446580124630417428) (lf 14832738501) (lf 1135037413527748780)) (node (node (lf 4228128799) (lf 17046683665) (lf 4228128799) (lf 4228128799)) (lf 846779546229620890) (lf 990910679573217428) (lf 1720444884831944766)) (node (node (lf 30239724199971) (lf 139652204838996) (lf 30239724199971) (lf 30239724199971)) (lf 106115691372703) (lf 123709890977949) (lf 3326241))) (node (node (node (lf 270353) (lf 3408249) (lf 270353) (lf 270353)) (lf 12819243183) (lf 15503843527) (lf 15839568068)) (node (node (lf 14563844233) (lf 12482723847) (lf 14563844233) (lf 14563844233)) (lf 11437233557518980268054) (lf 16040730831) (lf 1144045712696983758)) (node (node (lf 14966579351) (lf 102266661453876) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 999917878962176198) (lf 141304291655872)) (node (node (lf 97318121824421) (lf 128657893703776) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260921) (lf 9298167940976408625308) (lf 3375413)))) (node (node (node (node (lf 172037) (lf 3408193) (lf 172037) (lf 172037)) (lf 129205167038635) (lf 106115557105825) (lf 140202699612375)) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 120410416455883) (lf 131407546245323)) (node (node (lf 837756402579759250) (lf 17046683655) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719529) (lf 5704933395) (lf 25233653816)) (node (node (lf 6644080675) (lf 138550679928886) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 122610379350227) (lf 3244301))) (node (node (node (lf 368657) (lf 3424597) (lf 368657) (lf 368657)) (lf 4094009381) (lf 13356277955) (lf 53332555800609)) (node (node (lf 14295670933) (lf 12885991488) (lf 14295670933) (lf 14295670933)) (lf 12550824099) (lf 6241787981) (lf 8389500973)) (node (node (lf 12684861595) (lf 1785873) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 12544200349672429731908) (lf 141304224653501)) (node (node (lf 125905424130211) (lf 15302393920) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148511) (lf 53332555767885) (lf 3211543))) (node (node (node (lf 9961593105864873607174) (lf 3457387) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 14295867589) (lf 141302345474209)) (node (node (lf 7896026205551422750854) (lf 16912523388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 99517816152213) (lf 1695823) (lf 7449960495)) (node (node (lf 6375596059) (lf 12483625018) (lf 6375596059) (lf 6375596059)) (lf 35738222026797) (lf 1761367) (lf 141304358756543)) (node (node (lf 127004935774371) (lf 15436791894) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 139103053766861) (lf 3162407))) (node (node (node (lf 1319057) (lf 3506553) (lf 1319057) (lf 1319057)) (lf 16040452267) (lf 127008023109831) (lf 129757741613220)) (node (node (lf 972865490509791368) (lf 14227767303) (lf 972865490509791368) (lf 972865490509791368)) (lf 105015642841239) (lf 14966972615) (lf 1144045712428351662)) (node (node (lf 53330676293663) (lf 14631206964) (lf 53330676293663) (lf 53330676293663)) (lf 95509714830349899919622172) (lf 999917328870719638) (lf 3195139)) (node (node (lf 97318121824393) (lf 15705342058) (lf 97318121824393) (lf 97318121824393)) (lf 35738356162593) (lf 53332690001951) (lf 3522869))))) (node (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 828755251310133384) (lf 17047535742) (lf 828755251310133384) (lf 828755251310133384)) (lf 11806208975238511067168) (lf 12913153249393488019486)) (node (node (lf 1812111379) (lf 3391869) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 14027382921) (lf 15503769766)) (node (node (lf 1269787) (lf 1785991) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 6510223439) (lf 892977)) (node (node (lf 12953329823) (lf 138550545711156) (lf 12953329823) (lf 12953329823)) (lf 139101174472891) (lf 6510288981) (lf 3285391))) (node (node (node (lf 1351813) (lf 3342661) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 9445602264933595545776) (lf 140202699579551)) (node (node (lf 1220629) (lf 1187845) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 120410416439491) (lf 130857723322538)) (node (node (lf 1946378261) (lf 12080783412) (lf 1946378261) (lf 1946378261)) (lf 12416622761) (lf 14295916739) (lf 8523833403)) (node (node (lf 11208532131) (lf 14631256122) (lf 11208532131) (lf 11208532131)) (lf 9298023808193998979228) (lf 121510733373595) (lf 3211535))) (node (node (node (lf 1417361) (lf 3490135) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 14161633475) (lf 12986944727638820388896)) (node (node (lf 47832447049751) (lf 1785861) (lf 47832447049751) (lf 47832447049751)) (lf 31339638579221) (lf 14027432139) (lf 139104127639725)) (node (node (lf 12684861589) (lf 1867921) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 121510330785989) (lf 140754468700348)) (node (node (lf 125905692598437) (lf 117661971955796) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 68725718556749) (lf 3244315))) (node (node (node (lf 1433735) (lf 3457393) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 14563942551) (lf 1187975) (lf 14563942551) (lf 14563942551)) (lf 846776247694688404) (lf 6375989323) (lf 140203773485287)) (node (node (lf 10805829783) (lf 15033761888) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 12617996333166656897046) (lf 140203706269886)) (node (node (lf 127005338427555) (lf 1867994) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 139103322218701) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 106115691421857) (lf 123710025195679)) (node (node (lf 5570256915) (lf 3506557) (lf 5570256915) (lf 5570256915)) (lf 97318524526761) (lf 114362498449544) (lf 59930565173291)) (node (node (lf 102814874558611) (lf 1867911) (lf 102814874558611) (lf 102814874558611)) (lf 3825655861) (lf 123709085573325) (lf 1007667)) (node (node (lf 15100813469) (lf 116560447045686) (lf 15100813469) (lf 15100813469)) (lf 139100906021037) (lf 15101272279) (lf 3416479))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (lf 3288703019) (lf 9445602263833815416992) (lf 9371954918371161129118)) (node (node (lf 10182981046450943836164) (lf 12080021509) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12282405043) (lf 981897982156300482) (lf 1941613)) (node (node (lf 4093911069) (lf 12483436602) (lf 4093911069) (lf 4093911069)) (lf 34638710399003) (lf 14430134419) (lf 68726792364093)) (node (node (lf 12013854883) (lf 128655343566906) (lf 12013854883) (lf 12013854883)) (lf 35738356244511) (lf 120410684874907) (lf 3326223))) (node (node (node (lf 1679533) (lf 3318163) (lf 1679533) (lf 1679533)) (lf 15906250925) (lf 1459208065340948484) (lf 141302345490649)) (node (node (lf 12282159251) (lf 1867781) (lf 12282159251) (lf 12282159251)) (lf 33538661720085) (lf 14027432133) (lf 1135037413930598572)) (node (node (lf 1302559) (lf 15704662122) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 119311307415701) (lf 69826438225983)) (node (node (lf 8412526040113556504708) (lf 15436775508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405471) (lf 123709890978005) (lf 3244321))) (node (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 91277957943850287122169894) (lf 14430036163) (lf 7181459523)) (node (node (lf 12416458901) (lf 12080701492) (lf 12416458901) (lf 12416458901)) (lf 34638441930775) (lf 14027448523) (lf 140203773485231)) (node (node (lf 12819095707) (lf 16912810108) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 122610110881991) (lf 141304224555201)) (node (node (lf 8486285992611741450374) (lf 17047437438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588483047582) (lf 8265136760400524181660) (lf 3440943)))) (node (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 141300197744817) (lf 140202833862863)) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (lf 797232803100295312) (lf 1663051) (lf 109411845445267746617638954)) (node (node (lf 120407194820755) (lf 15704580202) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719541) (lf 1728595) (lf 1666398938913718322)) (node (node (lf 1335331) (lf 15302311990) (lf 1335331) (lf 1335331)) (lf 139101174472885) (lf 15101272277) (lf 3383707))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 6644342851) (lf 53332690051161)) (node (node (lf 99516339626131) (lf 12482723845) (lf 99516339626131) (lf 99516339626131)) (lf 12550856883) (lf 6241755211) (lf 68726792478797)) (node (node (lf 6241624093) (lf 14228267092) (lf 6241624093) (lf 6241624093)) (lf 94905178124558541550600218) (lf 1744981) (lf 14020088513050138345532)) (node (node (lf 1315075282931302404) (lf 117660629778496) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 69823350956087) (lf 990912328639266970) (lf 3227925))) (node (node (node (lf 647185) (lf 3490145) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 117111747289283) (lf 141302345474265)) (node (node (lf 14429905047) (lf 15704342533) (lf 14429905047) (lf 14429905047)) (lf 11363464594523139899412) (lf 15906480325) (lf 1957999)) (node (node (lf 6375612447) (lf 17046839422) (lf 6375612447) (lf 6375612447)) (lf 855786745484361882) (lf 972894631594852500) (lf 1720444884026638398)) (node (node (lf 1324083581831888902) (lf 14631485526) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 140200686117047) (lf 121510733455565) (lf 3178789))) (node (node (node (lf 401425) (lf 3424633) (lf 401425) (lf 401425)) (lf 16040468655) (lf 15503909063) (lf 15839568036)) (node (node (lf 14564139157) (lf 12483354682) (lf 14564139157) (lf 14564139157)) (lf 11437260579666835849238) (lf 13893198023) (lf 1144045712696983726)) (node (node (lf 14966841503) (lf 105565196386356) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 999917878962176150) (lf 141304157438144)) (node (node (lf 101716168335525) (lf 138553498501216) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260913) (lf 1826911) (lf 3391797)))) (node (node (node (node (lf 303109) (lf 3440961) (lf 303109) (lf 303109)) (lf 102816082649251) (lf 141300197728433) (lf 122610245099679)) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (lf 3691421747) (lf 129206509478091) (lf 131407546245291)) (node (node (lf 981871590655615122) (lf 17046757502) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526455) (lf 5839151171) (lf 8523849851)) (node (node (lf 2886000675) (lf 139650191573046) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 122610379350219) (lf 3260685))) (node (node (node (lf 630801) (lf 3490133) (lf 630801) (lf 630801)) (lf 7315234853) (lf 13624713411) (lf 53332555735073)) (node (node (lf 117110136348821) (lf 14227767301) (lf 117110136348821) (lf 117110136348821)) (lf 12550824083) (lf 7315529805) (lf 139104127639781)) (node (node (lf 14832345243) (lf 1786001) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 12544200349672429731860) (lf 141304224522429)) (node (node (lf 99517413499043) (lf 15436611648) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 68725987057749) (lf 3227927))) (node (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 15369609413) (lf 141302345441489)) (node (node (lf 10805764245) (lf 17046683653) (lf 10805764245) (lf 10805764245)) (lf 103915996881045) (lf 5436465223) (lf 8523735119)) (node (node (lf 4228112407) (lf 12886278208) (lf 4228112407) (lf 4228112407)) (lf 35738222026781) (lf 48934106587159) (lf 140754603065566)) (node (node (lf 100617059377319) (lf 128657222615126) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 139103053766813) (lf 3211559))) (node (node (node (lf 1450129) (lf 3539321) (lf 1450129) (lf 1450129)) (lf 12819226791) (lf 8486466157489704943750) (lf 131407143297191)) (node (node (lf 972878685320429716) (lf 14228185172) (lf 972878685320429716) (lf 972878685320429716)) (lf 105015642742935) (lf 16040714439) (lf 909421)) (node (node (lf 53330676293661) (lf 123157382692916) (lf 53330676293661) (lf 53330676293661)) (lf 95509714816837451367415836) (lf 1777753) (lf 3219847)) (node (node (lf 101716168335497) (lf 16913301628) (lf 101716168335497) (lf 101716168335497)) (lf 35738222010401) (lf 69825498701903) (lf 3359031))))) (node (node (node (node (node (lf 548883) (lf 3178809) (lf 548883) (lf 548883)) (node (lf 828759099802173576) (lf 138554169589866) (lf 828759099802173576) (lf 828759099802173576)) (lf 11806208974138999439392) (lf 123710025195735)) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (lf 4362477615) (lf 14564253833) (lf 130857387475110)) (node (node (lf 1270031589472165906) (lf 15033171975) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 855784546461073558) (lf 6510223437) (lf 1657385143260282928)) (node (node (lf 15100813471) (lf 139650057355316) (lf 15100813471) (lf 15100813471)) (lf 103916399665325) (lf 123709622509781) (lf 3293443))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 9445602264933595545760) (lf 9371954918371161194702)) (node (node (lf 46732801122323) (lf 1187973) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 129206509461699) (lf 1071986469458493610)) (node (node (lf 4093878299) (lf 12214255633) (lf 4093878299) (lf 4093878299)) (lf 12953526441) (lf 14295916691) (lf 8255266875)) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 122610245066955) (lf 3244303))) (node (node (node (lf 1679505) (lf 3539287) (lf 1679505) (lf 1679505)) (lf 15906218155) (lf 945866985711370435) (lf 123710025212121)) (node (node (lf 10256632915856606773254) (lf 1785989) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 33538661834773) (lf 13758980293) (lf 139104127590605)) (node (node (lf 14832345237) (lf 1884177) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 121510330785941) (lf 139104060407996)) (node (node (lf 125906229469349) (lf 14631469140) (lf 125906229469349) (lf 125906229469349)) (lf 96111964126363120197550110) (lf 68725718556701) (lf 3277083))) (node (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 47834057990211) (lf 9445746397716005126304)) (node (node (lf 14563860617) (lf 1376263) (lf 14563860617) (lf 14563860617)) (lf 846777897163456660) (lf 6375989319) (lf 131407411994831)) (node (node (lf 12819112095) (lf 1867944) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 12617969311018801217558) (lf 141304359002337)) (node (node (lf 127005875298467) (lf 1884378) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 139103322218653) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (lf 58827831894059) (lf 141300197744829) (lf 123710025162959)) (node (node (lf 82814444134824463330082835) (lf 3539325) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783085) (lf 118760544960648) (lf 61030076801067)) (node (node (lf 120407060603027) (lf 1884167) (lf 120407060603027) (lf 120407060603027)) (lf 4362543159) (lf 15101206735) (lf 811091)) (node (node (lf 123708011454621) (lf 117659958689846) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 15101272279) (lf 3449251))) (node (node (node (lf 1122439) (lf 3162443) (lf 1122439) (lf 1122439)) (lf 3020251173) (lf 1597507) (lf 9371954918370892693662)) (node (node (lf 10537312403) (lf 12080685108) (lf 10537312403) (lf 10537312403)) (lf 12550840499) (lf 1053955576194228418) (lf 8389501035)) (node (node (lf 6241394717) (lf 12885426193) (lf 6241394717) (lf 6241394717)) (lf 94902964506261946789871642) (lf 14698569923) (lf 1711436586065690716)) (node (node (lf 12013887651) (lf 138550948364346) (lf 12013887651) (lf 12013887651)) (lf 69823350956091) (lf 999920078253867210) (lf 3391763))) (node (node (node (lf 918828892453732484) (lf 3375457) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992677) (lf 13758931139) (lf 141302345490641)) (node (node (lf 14429642899) (lf 1867909) (lf 14429642899) (lf 14429642899)) (lf 11363464596172608782372) (lf 14832771277) (lf 1067481769849749676)) (node (node (lf 2214846491) (lf 16912449553) (lf 2214846491) (lf 2214846491)) (lf 855787295844221082) (lf 121510330671253) (lf 1720444884832075870)) (node (node (lf 8412526040113757855876) (lf 128657088397396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117051) (lf 123709890977997) (lf 3277089))) (node (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 15503777987) (lf 7181459491)) (node (node (lf 14563942549) (lf 12214255623) (lf 14563942549) (lf 14563942549)) (lf 11437260579666835947558) (lf 14027448519) (lf 140203773452495)) (node (node (lf 14966579355) (lf 17047027838) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 118211661586583) (lf 141304291885280)) (node (node (lf 8486322021408760414342) (lf 15302656096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371806279240076607646) (lf 9298167940976811278492) (lf 3178801)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 141300197744801) (lf 140202833862815)) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (lf 864788446912544912) (lf 1486230763086635074) (lf 109412288176133265261412394)) (node (node (lf 120409073901723) (lf 16912449543) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974313) (lf 5839167571) (lf 1728691)) (node (node (lf 2617548835) (lf 15436529718) (lf 2617548835) (lf 2617548835)) (lf 139101174472877) (lf 1777877) (lf 3178765))) (node (node (node (lf 1384585) (lf 3375445) (lf 1384585) (lf 1384585)) (lf 4094042157) (lf 5033746499) (lf 53332690051105)) (node (node (lf 12147990677) (lf 12483338298) (lf 12147990677) (lf 12147990677)) (lf 12282388643) (lf 7315497035) (lf 68726792478765)) (node (node (lf 10805813403) (lf 14362001425) (lf 10805813403) (lf 10805813403)) (lf 94905178115550791936065562) (lf 51132995624981) (lf 1711436585126035516)) (node (node (lf 95119098552483) (lf 14631305280) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956079) (lf 999919527894007962) (lf 3277077))) (node (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (lf 1433647) (lf 125907840311491) (lf 141302345474257)) (node (node (lf 118209782145171) (lf 15704563818) (lf 118209782145171) (lf 118209782145171)) (lf 11363464596172608667668) (lf 15906611405) (lf 8523735147)) (node (node (lf 2080595991) (lf 12080971828) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 990909030104334484) (lf 141304358887647)) (node (node (lf 96218610196643) (lf 123159664394326) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 139103053766869) (lf 3227941))) (node (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (lf 11745452199) (lf 127007486173379) (lf 15369535652)) (node (node (lf 14564139145) (lf 12885426183) (lf 14564139145) (lf 14564139145)) (lf 11437260579116744491030) (lf 14966972619) (lf 1076488969238724782)) (node (node (lf 8191210140627843104918) (lf 116560312827956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 972895731106496662) (lf 3162371)) (node (node (lf 92919941079177) (lf 139653010145376) (lf 92919941079177) (lf 92919941079177)) (lf 35738356260897) (lf 53332690001999) (lf 3424565)))) (node (node (node (node (lf 565253) (lf 3522881) (lf 565253) (lf 565253)) (lf 129204361715875) (lf 141300197728417) (lf 140202699612367)) (node (node (lf 12013756563) (lf 57349) (lf 12013756563) (lf 12013756563)) (lf 3959857203) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 981886983818403986) (lf 1376273) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416639145) (lf 5839151123) (lf 8389615723)) (node (node (lf 3422871587) (lf 105565599039546) (lf 3422871587) (lf 3422871587)) (lf 7084401006900703232156) (lf 122610379350171) (lf 3293453))) (node (node (node (lf 630829) (lf 3359063) (lf 630829) (lf 630829)) (lf 7315365933) (lf 14161584323) (lf 12986944728738600517712)) (node (node (lf 7822230220957683957892) (lf 14228168788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 6863008549520194945170) (lf 6241755205) (lf 130307900350669)) (node (node (lf 10805813397) (lf 15033171985) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 12544182333624451366932) (lf 139104127525053)) (node (node (lf 125905692565667) (lf 128655746220096) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 53332555767837) (lf 3277079))) (node (node (node (lf 1433745) (lf 3375473) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 15369674949) (lf 141302345375905)) (node (node (lf 12416376981) (lf 17046741118) (lf 12416376981) (lf 12416376981)) (lf 846777897163571364) (lf 6376005711) (lf 8523735087)) (node (node (lf 6375596055) (lf 14228455508) (lf 6375596055) (lf 6375596055)) (lf 68723839311931) (lf 52232775720983) (lf 140754603065534)) (node (node (lf 127005338443943) (lf 138552827412566) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 123709890928845) (lf 3227943))) (node (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (lf 16040452263) (lf 14027382981) (lf 15973802182)) (node (node (lf 972878684649324680) (lf 14362001415) (lf 972878684649324680) (lf 972878684649324680)) (lf 855785096552530086) (lf 16040845519) (lf 909393)) (node (node (lf 10625612834976808796176) (lf 15302295604) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115557187765) (lf 53332287348821) (lf 3227907)) (node (node (lf 6789194545579406164104) (lf 17047519358) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738221944865) (lf 69825498701855) (lf 3408183))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828759099802157192) (lf 139653681234026) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691421881) (lf 123710025195727)) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (lf 4362477613) (lf 118761216065732) (lf 130857387475110)) (node (node (lf 102815008792731) (lf 15033491552) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 12396644407632502292496) (lf 1007715)) (node (node (lf 123708011454623) (lf 102266795671606) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665309) (lf 14564384981) (lf 3326211))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 9445602264933595480224) (lf 8265145767599913156766)) (node (node (lf 46732801187861) (lf 1376261) (lf 46732801187861) (lf 46732801187861)) (lf 3691405331) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 6241361947) (lf 12215001142) (lf 6241361947) (lf 6241361947)) (lf 864792845495992488) (lf 14698602707) (lf 2072701)) (node (node (lf 12013838499) (lf 15302344762) (lf 12013838499) (lf 12013838499)) (lf 35738356244535) (lf 122610245066907) (lf 3260687))) (node (node (node (lf 1417373) (lf 3277149) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 1613893) (lf 141302345490653)) (node (node (lf 10256777031044682629126) (lf 15033171973) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 29140480991253) (lf 14832738507) (lf 139104127590573)) (node (node (lf 14832607389) (lf 1884305) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 117112149942421) (lf 1153060608667254972)) (node (node (lf 125906229502117) (lf 123159530176596) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405495) (lf 12839366271999003951132) (lf 3178785))) (node (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 1468216364241534982) (lf 9445746397715736690848)) (node (node (lf 14564139159) (lf 1376391) (lf 14564139159) (lf 14564139159)) (lf 1499191) (lf 7449731143) (lf 131407411994799)) (node (node (lf 14966595743) (lf 1884328) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 12617996333166656798742) (lf 141304359002305)) (node (node (lf 127005875364007) (lf 15705260138) (lf 127005875364007) (lf 127005875364007)) (lf 7084410014100092207262) (lf 139103053717709) (lf 3260715)))) (node (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 141300197744825) (lf 140202833862871)) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 118761216065672) (lf 109412288176133265261609034)) (node (node (lf 120409073885339) (lf 1884295) (lf 120409073885339) (lf 120409073885339)) (lf 4362543157) (lf 15101206733) (lf 811059)) (node (node (lf 15101075617) (lf 14631223350) (lf 15101075617) (lf 15101075617)) (lf 106115557138605) (lf 1777879) (lf 3514795))) (node (node (node (lf 1237127) (lf 3195211) (lf 1237127) (lf 1237127)) (lf 4094009387) (lf 4765294659) (lf 9371950412022486253726)) (node (node (lf 12147925139) (lf 12214255621) (lf 12147925139) (lf 12147925139)) (lf 12148170915) (lf 1679437) (lf 7315742797)) (node (node (lf 4093878293) (lf 12886089792) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665770) (lf 14698569875) (lf 1711436586065690684)) (node (node (lf 801734203301724323) (lf 139650460008506) (lf 801734203301724323) (lf 801734203301724323)) (lf 35738356211759) (lf 999920078253867162) (lf 3178773))) (node (node (node (lf 253969) (lf 3408225) (lf 253969) (lf 253969)) (lf 15906218149) (lf 14295802051) (lf 123710025113761)) (node (node (lf 12282224791) (lf 1884165) (lf 12282224791) (lf 12282224791)) (lf 11363464596172608782356) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 2214846487) (lf 16912621692) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 990910679573217476) (lf 1720444884832075838)) (node (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (lf 106115691372719) (lf 139103322218715) (lf 3293473))) (node (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 14430101703) (lf 130307497435301)) (node (node (lf 12416360585) (lf 12214919222) (lf 12416360585) (lf 12416360585)) (lf 11437260579666835947542) (lf 14966989007) (lf 140203773452463)) (node (node (lf 12819095703) (lf 100067638165556) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 122609976533143) (lf 141304291885248)) (node (node (lf 8486322024707295297670) (lf 15436873824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1581121) (lf 9298154428528259072156) (lf 3211569)))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 141300197728441) (lf 122610245099727)) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (lf 864788446778294416) (lf 113813212455107) (lf 109412288176132714901618730)) (node (node (lf 120409073868947) (lf 16912539772) (lf 120409073868947) (lf 120409073868947)) (lf 12416639157) (lf 5704933443) (lf 1720498)) (node (node (lf 2885984291) (lf 128655075131446) (lf 2885984291) (lf 2885984291)) (lf 139101174472861) (lf 1843417) (lf 3195149))) (node (node (node (lf 237585) (lf 3391829) (lf 237585) (lf 237585)) (lf 7315267629) (lf 6644359235) (lf 53332690018337)) (node (node (lf 14295474325) (lf 12885426181) (lf 14295474325) (lf 14295474325)) (lf 12282388627) (lf 5436448837) (lf 8389501005)) (node (node (lf 10537361557) (lf 14362484822) (lf 10537361557) (lf 10537361557)) (lf 94905178124557991190806554) (lf 51133264076821) (lf 141304224653533)) (node (node (lf 99517145063587) (lf 123158187999296) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956063) (lf 1810525) (lf 3162391))) (node (node (node (lf 647215) (lf 3391851) (lf 647215) (lf 647215)) (lf 3288719403) (lf 125908377182403) (lf 123709890896033)) (node (node (lf 118209782210711) (lf 16912449541) (lf 118209782210711) (lf 118209782210711)) (lf 103915996995733) (lf 8707854109071898132676) (lf 7449960527)) (node (node (lf 4228112411) (lf 12215189558) (lf 4228112411) (lf 4228112411)) (lf 35738222026805) (lf 990910679573102740) (lf 141304358887615)) (node (node (lf 100616656707747) (lf 15302574166) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117023) (lf 121510733455517) (lf 3309861))) (node (node (node (lf 1187977) (lf 3473785) (lf 1187977) (lf 1187977)) (lf 12819226795) (lf 127008023044291) (lf 129757741613220)) (node (node (lf 828750302433935496) (lf 12886007872) (lf 828750302433935496) (lf 828750302433935496)) (lf 101717107859607) (lf 16040714443) (lf 1144045712696787118)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (lf 95507501207548606221221916) (lf 999917878962077846) (lf 3187075)) (node (node (lf 101716705222823) (lf 1884388) (lf 101716705222823) (lf 101716705222823)) (lf 35738356228129) (lf 69825498701911) (lf 3506485)))) (node (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 141300197630113) (lf 140202699612319)) (node (node (lf 14161240211) (lf 1105925) (lf 14161240211) (lf 14161240211)) (lf 3557187619) (lf 129206375243971) (lf 131407411765419)) (node (node (lf 1286173) (lf 1376401) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 14430150867) (lf 8389615675)) (node (node (lf 6644097059) (lf 116560715481146) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401632412) (lf 121510733439179) (lf 3326221))) (node (node (node (lf 9887797121271134814212) (lf 3408215) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686315) (lf 13624729795) (lf 12986944728738600517664)) (node (node (lf 1237015) (lf 14362001413) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 7315497029) (lf 130307900350637)) (node (node (lf 12684894365) (lf 15033573472) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 12544200349672429617172) (lf 140754468831452)) (node (node (lf 125906229436579) (lf 138551351017536) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 68725987057741) (lf 3162395))) (node (node (node (lf 1695889) (lf 3408241) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 125908377247941) (lf 9445746397716005191888)) (node (node (lf 14563860629) (lf 139271) (lf 14563860629) (lf 14563860629)) (lf 846777897163571348) (lf 7449747535) (lf 69826438324303)) (node (node (lf 6375858207) (lf 14362673238) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 52232641470487) (lf 140754602934462)) (node (node (lf 127005875314855) (lf 139652339056726) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 139103322218709) (lf 3309863))) (node (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 14564253893) (lf 15973802150)) (node (node (lf 972878685320429704) (lf 14362402902) (lf 972878685320429704) (lf 972878685320429704)) (lf 855785096552530070) (lf 8781650092566125297862) (lf 909361)) (node (node (lf 10625756950164884652048) (lf 15436513332) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115557187757) (lf 5973401685) (lf 3252619)) (node (node (lf 828759099802173604) (lf 15705358442) (lf 828759099802173604) (lf 828759099802173604)) (lf 11806208975238779568176) (lf 69825364418639) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p2407798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd341088a8f822a01b2531ca31067a27c438e89f313c21c543a283490b5d28c619e89f10e4227d438e89f313c224fc48388c90bb2176c026838b14622a0c547875f14c61d8a547ca7f0b3a2a36108834e95070f841ef806c94c70cf44f889e10e3a27cc531872113ea1c5439b82bb120e232415c80150bb224fc2ed804d07161d5c3aa8a83069e16d4120843b151319dc4f64a83867a27c44f0872113ea28c453ec907127e04540368a6f8dde27ba518ca630576241c46482b9002a1c5419e89f113c21c744f985d5138e16dc39089f50e12187425185b5068a1d8c3af84fb146211142238a8294c70cf44f8871d13e627842ec893f1192176c026838b14c629bc1a64a658a72118c223844494c7298c19e89f10e3a27cc4f085d9127e23242ed804d07161c844fa890707be29fc532835114df168438b4a69910a21c2532c215068e29dc2da4a6393c2167c38b433d94d227d449f890714ca087c547806d07c22a244f98a63152627544f6869f0d3a1c2c3b1875d14fe05c43b389b7142e21c43c587f3151a1d141aa8a6f067a0e24255897b098a29f454cc2cd036219da54bc539152b111c3384a8f951227cc5328a630d3a086449f88c9093601341c68a8e95271a7c10f8221127e241c4648a39152601b427984a509ea15e400a80990e2d2a4e1f086230ec52a46292871694d32a244f98a6314ca087c1108219127e241c4648a6913c212a425384a114ee0054036804d022e0aec2ed8a8a951f1d14546ca6514c62a2454689f29513298c532821f0442086449f890711921c6c4fa89e10952129c2508a77002a01b40268a89022e0aec1f0814706992a3610c893f1192131c02685db13c128c641b878b10e228c2545c34d02e616ba544ca6314ca087c110893f120e232438d89f513c212a453f8015150f045c2d74a6394ca088448388c914c629dc4f04a7b8ac614ec53cca7b1079298e532821f043224fc48388c914f2298c4fa871b13e6278408a810f00da294c02686a10bb213f42d64a6394f2299410f8219127e241c46489e1022a043c53f8a63009a16b4542c4d50d4129e653c85b513c12a0e29c8a818af615c45064a7994ca087c110821913c224fc48388c90b6629fc4fa871b13e629e42ed804c94ff187c30e806c94fb0c1c18482ff132129ee3c9883494f317642d98a778a5e14b400a4a6d8bb20132532c907127e29b44fa8a7714c61aa453288c914de2784253806d07be29cc1a94a7794da27d4532890711920f841a9871505720aec00a8a6f13c2187c2da4a75871a294a536ca65127e241c464871b13e6278453684a914d20d44539c2b905760052534c71b13e60e345344a6d8d4e294c1c685db06a21c542d94a65927e241c4648a650272278408a8a6714c627d438d8a6913e6294c3534a678d461aa412884c90099299653388c9120e29b415c801513c224fc48388c9022a043c52e84a914a61aa44f9871b14c929b64648907127e0d2c0b58a6d0d461aa42648a6f002a278408784a7009a01b41278a7184f606ba537c4a913c129b60b5893f120e232413f806d0dd213dc4fa86a70e3627cc4f0810f14a529ae0e781b1035d29a649f88c90e3627cc4f0838b09420132533c11713c129964fa8a638dd61ba40364a618f46297e01f877b0f2d1dd63ba800694bb12a43534a5b91221fea52ac93f1192093c52a43498e4227d40878115127e241c464834900da18742d6849914b50d2639089f5021e24fc46483df069213242d4804d0d8e1d8c52cc6ef13ed0d2639089f507be0d24384810f022e24fc48388c90b5a17cc30c89d514ba0d2c15c8743002a1d9c4db8a0d142e21bc3c9883d0ac22964231804d09a6111252ec93f1192084452ac04d0d8a27b21a4c72113ea043c08b8115127e241c2908a5500da1d0c1ef8767136e29742d685f30c32275450b886f0f2620f452f83490e2d297e384893f120e23241a582b9002a29640268453088a153c231857b0ac1297649f810f1192132452dc04d14b31b1c4f64a558a42241c4648a55094e13d425189f10b5e1c944d28117002a295e15c871694ab148449f88c90b6616b430e84fd13ea1c8c390871b134a27c44f9810f14a61d141a086a494a71b0c360804c94a3129c30e85ac949f0ab41be834c949b0eec3a74a4b86da1cba524c4730ae1291e23484a3088929163d180589487028c0504a418e5a28fe3c68886947b076c036807700f228ee18e80fe94631d9c3b289b7142e27545188307061a0c3c4c8896312f6034c155830103be27ba51cc5290a560052518c7650ece26dc50b89d5120e23244f78a310a5214ac00a8963146f11cc51ac1d90d0528c63b289ef0ece26dc50b8a3113a928ce069857494631c642bd84730ae21d5433e4a2f88e628a60ef8682942f241c4648559142e28a451085230a4a00544f68963145b06e4515c45d0ce928a6183830d061e26444b1897b13de27b40ef81c5006a080a513c7150a46149405c8015036e0b8250bca17061a0c3c4c8897b144b0aac38b4a178ab227b438c8a0d142e117439b8670944702e42a94a21941a1c6250fc30d0e31287618689949437071433a4a19861e262250bc57b141a285622e854e942728444c4830f12dd2846185830d12e5283e4eb858113d9283650689c30b02271a506c5830afe2752505c021012204dc08c805b0099) (ReplayFast.packedGroup 6 0x22bc14d82d10fe21e4c4478afa8c93007400c86490e1219642bd871910e21e2c41b853d16bd19663248709003a006432c871910e21e2c41b853d117602e459c8b6588ba232a5b1c2ad0e2d2d860e786869673154c29088c28c9319242bd8b390e3221c43c5883715ca2d7e2ca88ba96b719fc1d381cf05d92d5e1dd8b209673163c45f489d957e21c23c4c5830afe231c59c88be8c932d5c05f86590e3221c43c5883710de1e4c44788730f1a21443248ae5117602e407e877f806a229a324c0bf003a0064000889d117e192445d853d0a26230c2b986190be6236c3a8874d02b6031c3dd877f0f4a1e22324c0bf0172147c07d85510ae605dc2db86490be618fc463465996ae02fc451801716b622fc2c0857f118e22ec05c80fb0cb2062c2a885570e2a116417082df16bb09340264b5b96ae02fc5a980bf0172147c07e8553090215d25acc03501f92d5e19188a696ab073c33f4b539176160c5a14b518f2620f42b04b4f8e5a2d3655c888096970a6c4598ae9115d2d263558704968f17dc5a04b45853622ba5a1cb39118d2ab600d801905a22aa414c88b3155a0bfa57dcb4115f6236a5a0c3b30ea1210643a8840967f07141014a7994f2158258ac8911079204e02c83c50f4e216c4094b0b8baa1d12565c01b00320a6c5654add89ba2c2a424c01d00322b723d5c2ad06fa0b723c4c8a1113a2c523c1c0590f121eaa301c7a70f06212430147018e02190259ec3d311b60e945904b3b86c60cc259cc8c3160f149c5834b37906e22144274b3585360b42599c3890e892cc608b8352965f0e4c3a14b2d947e1cc2595c5fb0ea52ca622e8670947f28fc3fa4b27947e20e2574c3c715d12c960ef867e96470acc1ee834c964317dc3a84b1f8dda1d6a58ec4730cf92c6e0ef8ac296332ae44264b1784f601b258ac6db0dba0162589c83b0e621e3c4454b1196122062587c8790e312c362fd86411617137c3a64b09910a1fca583c6050ae52a4e549874e960b1e3443947bf90fa1efa581c87310ea206a580c17307d52bfe3a884e90e9d2bf6156834c8f8321fc3e04afb8c32230a57acaf507a60f1c46d872311652bd6451889f15f6235c38f871b118622cc46d82b306a62bd43af830504ea29fa57dc8a3113e2bcc45987230e4a236c46988c30ece1d743af86eb14fd2bce1598af295f317dc5784af7895216ca57ac2b305fe105c1a64af387060d32578c71915761d42577c56109ce1d32576c6db0e992bae1c4834c95d30acc17f4ae5803a00645724ae7838a19ca572c5150a792b8e1ae873095c3185c25385b495bf1b1c0264add8b7614fa56dc87115b322144414ad785560c4c17f4ad58c3615e2567c521159d2b4e56482cc95a312a42da4acf8b9616ba566c7910ff12b2e1688ac98fe61e2c563c8710e312b161ca804c95870aac18a830095831e3c41d4abf910a20da55ec31f038a07fa55dc86f157322444474ab7913e005c0e282dd05620abc33a845100292ad630c85789567223c3c9886f0e312ac644f8017155f0adc15a80148fbb21b43ee48078f26201a556c8a3113e0f6c1ec806c95571d9c39f4aa9853a2a9e00d801905a12a962398a7c95471174248477b80b21dec3d14aa18eee1efc0824a9f8d761d023bdc77b0f82041254ec841152721d444a482990da20a2547c56108c61a0a53ec51f0b0e15d2534ca690fe529be23986828fcf1f1442d87e694c70a741b182cc94ab1344026454b88be152c171839114630e3c02644b1898e2a4a218c43109621254225882d10fa20821a4c4fb0691285e37784fb00d91fee11086a8869309fc036433f89920914026433d867a27c438e89e113e628c45478a7d06920cf44f889e114fa043c38e89f30e4227d419f8a6f14622a3c3a18767136e298c3858907119229dc29387450ec627541d283dd068e285c4c8886f061a1e4c3fd82ed14aa073c0d74a7d867a27c439089f5067e29bc5188a8f14c6278449f8907119216bc2d8834d06a229dc54181a909e629f2547c33f14de28c419e89f10e4227d438e89f313c224fc48388c9071a0e2c0268a8f0b6212645418762951f0cf44f8833f14de1c844fa833b0ec5298e19f8a3113c22a24531433f951e2a7c19f8a9c953f278454785a70e2d2a7619e89f113c22a3c2d38a310e3a27cc1a4c3490e892a3e19e89f10e4227d4483893f13c229fc1ef88c9151e1c5453b8a9b84360d4a547c33d13e21c744f9872113ea232449f89e1146229bc4838a7f07be1d743b389b70c32275450b88710f161fcc4378793107a17cc38587090b662a3c3a28355071a0e241c5897b009a0c3c24e84c5059e028c2aa8a0d0ac602fc53983530142086c00a4a8f867a27c438e89f30e4227d44f08907127e29fc1ef861d14de1ce4264834f095a09d421f8a7d8d0e27ba537c33d13e21c844fa8907127e278453e8a6f14fd29f6518833d13e21c844fa871d13e6278449f890714fa1d5c54184f70b620cec3a14a7d867a27c439089f514fa1bb44f74a7d946227845478a8914f92a4e264873e95131c5419f85ae94fb0cf44f8872113ea1c744f9875f151e1ce4549893f11920e340268a3113c2241c53e85af06a616c453b84c5034a2a2253ec33d13e21c844fa8a7d13c12a3e4f0893f120e298c1a5834d04f22a3a549c33d13e21c744f989e1127e241c1c58a630696)) (q (ReplayFast.packedGroup 6 0x2d161b687309687111c2454ae18a4e2b82416c87d10592cf621d84c508c12bd629085ae958b0c6455bc1df04092ac61cb8ac4955b133c26586709553078c3414a8f83c619fa536c31905f91fde3fb8a3d8bc61b1439f47f795be1cfc3a085e515891e3e3c786c50d8e1fda41dc67511991fde3bf804d072e1d0a3c7c73f0e820e543bfc5db14d919761e9875e8caf0c940c780fe8c9f0e4c16f441f88e219f2075cb4505a1005e453801b0032193c455865d117e005c2ca88bb0fe620ec3c787f7017e107c075857b0b2e231c41b878b10e2289c45b877f061622bc57488b3053a0b4c1aa88350f26223c32b830305fe108c0ef81f1156227dc44fc4510ce9195e1d283d311b61c8c5904017883e193c455865d117e03ac01a80bf002e03fc07e813d0cae22ec05e857f0fe6024c0488835106e20ec3c9878b0f1e223c43887f7144e22dc0c7889e944f0c3c38c489f817e231c51388b70efe0c2c45782ff15ea2cf23bfc0bf003600641688aa91695195e05f8035083e193c455865d117e03ac07e80b1113e005c3bf830b115e195c246844f002a2ac45b346578c9e22ac01a80bf083e197445f80eb01fe03f409e8657144e22dc0c18a3d119d1dfe01a80bf083e193c455865d117e03ac07f80fd027a195c51388b7118e16043bf88af15d222cc5648aa88eff22fc3bf88c68caf02fc01a841f0c9e22ac32e88bf01d603fc0c288cf0cae28f6451889f08e201b40ee820504e619fa513c30f07de228c46381910b021dfc0348719115e21ec5668aac81d7006c00c8307063a22bc14d82d10fee1e3c41d877f118e1fcc45d859701d51fce2bf8ae481d700d4075865796ca1232075c0350fe603ac465845d0922195c2ab47f3806a233c23680bf1146227c00b80f9016202dc00a87f308fa143c02681b50cea232a3f9c6690a9a12423bfc581159519763278035017e005c2c7877f01fe03f409e8b5f017a14ac32e85748f130a3c102477f8b1e193c45580bf060e0c744578b5f11762d0c2c18aca8c9f1dfc2ca88bb0c9e22fc1918035083e289c4578a3d116e1fcc0c48789156d1fce1918035017e03dc05a878908560b6c10347899146005c148804d0fe6116c465477f8efe02fc01a832301fa02e445d80ff027a193c45f88a3002e289c247848d115e132c51e804d116e070414882068eff193c45f80bf006a0c8c07e80b9117615fc57288350f2620f428a80af01fe107c451889f002e118c2b0877f116e1e2451ec57f15ca20dc3c58871143d1dfe2f988a3113e060c0c788c70bee236c3ad83490ebd193e32780bf006a163c451865d091e12342bb84cb09de144232ec473119d193e05f80350646163c07e80af01fe061432e848f0c9e15da32ec8a3113e005c237846b00da00540db864983aa080a20fc8a70efe22ec324841f060e02fc51e88ab061e0c2c45b88af15d222cc547865d117d2d9e0eb8300951f0a7400d801915ca145441a883b0f261e3c41e87f705a60d8c46b876b0ece231c46d85f7119e077c547465d806a107c51e88ab061622bc18788b7060e02fc2c780ff0cba10542ba8ac38e2a0bfa51ec41f060e289c457830d116e00d451e8ab7840e07144654a3d88362adc4654a27817e2d9c56147f39436232a3c4c8af05562b0c17f878903b6059400a846900d91e260eb8ac28eff229c2ca841f0efe22ac18588af061e22dc18380bf113e00d407f8183082a0bfc1818715156228f42278469091213ac222477f860e02fc451889f002e02e451380fb0aa615440a084d1009a070417282e1083a0aac45b830d115d197620f830b115e0c3c45b8307017e00d423580ff1562105417f46498c92229a32cc60d08de15da324c649117615fc45f8583118e15ec20f8307017e228c44f8017006a03fc32c8651030a063c2b98577116e28e4237830d00da22bc0f08ac28c9315ec20f8649117e1604463877f060e02fc07f80fd031e02e445b830f1155192645380bf0af6147c2ba857309f2107c18388a3113e1924328861101f601b405c88ab061e0c2c45b88af079e28f41814649817e15ec28f85750ae613e420f83071146227c00b846b006a03fc07e813d02ce02e4058819100da22ac00a841503aa0c2c18188ae883f02fc00d80190c9222ac20f870b05a21fcc3c588710e3215ec32e878911751976453841f0c9222ac00d80190e160b443f9878b10e21c642bd80bf113e005c5af88bf0b02231c01a88cf11961174248848d0cea197423681b901f202c400a4b5f817e2a94467441f914e2d7c32488ab083e2b2c45780bf0036006438c88710f161fcc168829906022d9e0ef88ce955b02fc5564b5f8c9222ac20f8acb115e0c74453441f8c9222ac05f88a3113e005c2bd841f117e15fc2c0855d1176231c453803516be03fc07e813d030a197405888cf0922123c21c845908e20054026806d03b20a2c1024b5f80360064192831d116e22bc14d82d10fe21fd43c9878d111e221c5a088db0eca235c1b688cb0e5e2d4e22e8b398d5619c220fc57b017e107c5a9465981fe03f409e8651017a14ac2b9441f8af602fc28f8573114e196420f865115f700d407f441f817e15ec28f85750ae613e445386591146227c00b846b006a03fc07e813d02ce02c40c8806d002a107c0ea82048cb302fc2bd851f0ae6192445585f300360064192831d116e) (q (ReplayFast.packedGroup 6 0x1a8c3508671098e0864228804d14e604ec1a64c9f88e211b40368a7302c20d3264ec8fb126622f44e587630cfe19f40ee847108da01b45398c9b82da0d3264cca530e81325e10c834a8f431e8402c4c95848a0892649c60f0ebd32462e083750e61323e397872d06ea0dcc2df803e991b09a413382ec99170f0c644c5fd0ea1321e09882ce990701b45398c828c07180c02c4c8399060d323cec03f10961e72642c1450cc1320e088801499031c7463fc6ad0e5d31f66258974813f29cc00a834d013e1c5a63dc83718f32d345e74c77817e0bc263ac71b0e5d1de63bc800698e716dc2d64c45843e0d2a620c035188a165c0c7810118821092638c4630acd31be0488137017931b60d281ca98d700d407b4c69809a1af461e4c67835606a41a54c65844a0d2a631c4630cf929fe53f89c498c300d42484c5f94e63176236867c91072214441872e9883023c6204c5b8da619f251cca35147131661a6834f0572089262bc4730b1e00d41038205091e068c0ee8a390aea15c406884ef00d9315649988bd06aa0e0c1c0837f059a273c02681b10e36116c39786ab0cf1314e287866098a308841a54c4f86aa31360d882cc98930d5420d8c48989707143d54c49859a06c40ff4c478c321d8a622c035031e165c07f4c438af6283401a865694ef0c6415982fd03ae0acc47d88bd14ee2712620c37d070202f25ddc75d0ebe13f40b8806c907b21bc448883d10e621d444a8bbb0e9930fe085834c987b116c3384c3b86a60d2c09c8a668d970c1c185897506fa1082364c6c900961b2a412c87d104930e60ef82fc986f0a8c1dd8330986b29343a78c33875a2622618c1e5060930be02480470d9930b62d68251027212c40264c2b88e21a0a614c88710a21704398812b0c7d309e1e18c258c021d42611c3db069130863858ad2983f17a42f3804c983b178c2f2804c983717d432084db0ac1306620b840d05f9305e024804b073930562be8b9298270f44608c0cf05fd303e4d5835d137930361518c0b874e0bb2434c8690e2530260dc8672962f00c458b4903920601b2603c3e50ebd3016124839c98070a7414d8986950701b454186230ebd110e2d785b1088612b23d0c87d0f41300621d84ac97ff0084012855497fb1d8c3ad83cd0ee52fee07c8bf588c62fd25fcc059018a1e9c42d87bc97ef0a741664bf5817e15925f9c3dd06092df638d8b7c97e31c6c3964b75914a238c5ba4b278e5a2c9c29c483990ea20e25f7c6e30eb529de53b871697db149c38b4bd18b0e2f425f5c93f0b9624ca5f4c0d30ae52f061d28bc097cf1ffc49b4803903e200a5f2c7210e9d2f8e02d804117c3027408c4aaf914a238c5574bdf914a238c5ba871697bb076433f486390ca218a5edc89d0a712136426856097b30ac438b4bd7875a1d3a298c00f002614c25eac357053a0b3a3d2c7a500b12c6658c863e97a71d9c32e485390aa214a5e8c51f14912f3e38e86ad0e592f36008811717012f2e227855297930b345e3c1b10ce92f1656d8734978711443384bc1817e0bba5dfc4570ce12ef6289871697771c242b14bb98d5619ca5dacbb5123d2ede38f83630e612ed6562894685af0b5c5d9cbb112852b8e38f8ae2976301f403b845d0b2a1242426cb1510992ebe4a18aa380fa01dc5514bad911a2eae56682cc97530c9448f4ba7969a1cc25d2c72d169a1d325d1c92b17430acc38b4b9f8c7e1cc45cecad9109d2e4615a871696f30a6c1664b4b85660d2a53dc3f50c7d29960e2820685af1ffc16b48378e422e423ffc94708e601f403b858f091d1e4e44a878b90ea1ffa322c0d3063603fa2ccc0d301fd0b5e02f805b05ae191431642d7808a010416b85f10c1217ba16bc05b00be1914313859b126624dc49f857d0b3217cc2db88e3114a2de45ce879305560ac400a80d90f161c64155892700f601e403b8307061a03dc49782d70ece10aa3c9c57d0be616dc47188a5124629ec49382b7002a1e2c5138719125e0c1c3b38b4a8f17145443788710f261e2c41e883714ca158253dc923061615f42f985b714f52e763228933126e24fc2be85f30b6e0abc15a8923124e0c2c53dca7b0e312e6e2318b5096f3166438b4a7b8afa145403e807710de21c43c9878b107a20dc2b087770a71191649989370b6e01e403b864514f615fc5bc871910e21e2c41b8b891733028c07c4b7980f201dc18380fe94f329e45c44a7b817e24cc49b85150be616dc03c80770afe158c53d883d01461e4c4378b79020129ee28a8a7a972f2c5443745998b3224ea5cac67112852e4e28a853897231b543a64b8f8da61d325c6c52f02312e2e1aa87449713145429d4b8783ca1a1a5c2c1e50d052e0e2e78742970312b42da4b7f95920b5240ec4010f231e4440e4b7d8bee1d32399c5150b7614ec593873296f70a8c1774b79860e1c625bbc3a705dd2dd615782b100292a4e1768a930ffd2dce00387db0ef321fc3bc4a6194c201625b8c2390466101234bc29b05dd12d634b8691096a12525b7c1790762100a5a5c07b00f20c3c1858b4b125d2db62ea893a96d70c3c14e835705991e563ca803e96d301ec03c8307061610841e3892696cb0db4187878d0e612906520887296870f34213477788c62d0a3bac7770ee92d2e5a58926958321e4560853a8f1b221c3c68b5f90e61c625a5c3d30851) (ReplayFast.packedGroup 6 0x52031c063002901860308014806700cc00a403180620052016c02d002901960328014805f00bc00a403f902a00fa003c815000d1f4640a87d080b3212c02c478590961e123e7c84b0f9d1e6e42d879a8f0f216c3c3478190b61e023bec86d0ef91f5643687d48f7721b43dd47b390da1eca404c87f105d1f8e43f87e28f6321fc3d847e190fa1f823ecc87d0fb11ede43e87b68e2721d438947eb910a21a2046c88501191eb644288088f3f22443cf47a9903e20323d3c85510851c4e43587128f3f219c389426b8fd609aa046c7ad011901663d480588f371e9c02c403f8f3e00fa3ccc799007d1e1e3cd803e800f1e1c00347858f0a001a3c0c781000d1df63be80068a9700942a54bbb8a5e2f325abc72316ad2eae0198c2296bf0ad46184aeb8636304a565c2ad15d529361858aca944f16045134a178066285a063c027018d05f6038817c82ff01c40bf40ab803202aa233c72314990a2603982888367006c0d940c5804e03120e9c02903a5112e0158466803b00742254431803a10c2283c0750a0d02a600c80a8967b1c6c5254a838e361d3a53fc24118d9220e03d88828a230c7c625447b806611ea05ec07d0a21008601080bc852701ec149429780f60a5a1a4c033069107a601881e881b300bc06c429580f60a520e6c0230399064603c819083db00c40f641ef806207ba0f5c03103d5118601284608397008c0e541c98046072253bc02118dd29ce2628c00911f009459e4883847e0a52439c2b3187121960a385f10f27012c1d1409f864a027a340c4790d0d027e4e5809f078e262c1e689d111f624cc1e483cb00da0e943c989c9189629fc4ba829b0d011e4e04f89cb11f624cc1e483cb0f2601b23fcc4a70d411e4e2388c5a8d0311c433e86830dca073c4e682ed0f262f920fcc035091d07de293857082c310e4341409f8d02027c20c828f06fa25d41c189cf14ee262c14d837f126622f41c0804d06aa272c44781f71392116c3fc830b13a2058427d84730dee327435e850f0cf221cc0d88baa82c3116c34181f903e2058242cc86510b1027e192809e82c319e4267848a813f058445e809f188105864e587f913a21a041be897514ee262c1858383139e07dc47d8933117a05823fcc68106fa25d453b898b06160e0c4e78355013e272c44788fb12661bb437186ef17762a0c4e68c430e3a1fd635686cb91061c62340c325013e22f4620888f1396027c2128423051e27241488681126622f43a087430f1e1b140a085ea8d0323ec49988bd0d01027e4e5888f14ee262c04f837d0706107420d89750d961fe43fa4a3983ea122a3fcc09f070224cc45e837f009a07dc44789cb06aa105c20d8383139e29dc4c5841d0d96272422d837d12ea0a6c3b4850f13a221cc40f87f91892315433d8887090e21d42bd8b5e90e71c6c446887b11361cc438c874d0b6e15ec2f986608feb0a6c4e7841706aa23ec45e876d0dc61d544e6871d0d5a1cbc44388750fea21cc62487190cf615ec5068a390ae1058662b8c9c813f272c4e4888f11f624cc45e81610ed21dac04f8ca3051e0a44340c681187e320c63e409f9392272c44788fb126622f45398c3f19061bdc61581d903e6227c04f4c838d7e1a6c35e86e5191e0d3a539c27d04f21a0c1a5846d14e505864e489cb111e23ec49988bd064a05841478c830eda30fc35d86f70d0230ac33a81d908a2027a641c8bd126623ec44789cb13920c940b08291051e1d9c371868118fb30fc63e86748d0306e40f88c830d05058621081610eda30fc36286c70d01058637686e30dde01b464f81610d060d3c0ec8c95187d313601a8100987f19c43398c3f08b6070c0264bad8d3619ca447cc4d0706273c1be897514ee262c14d837f126622f41c0804d06aa223c3ae89d10e360c2c4e4845b0ce219d43558bac993b271c4e18a0d16fb2acc5be4c8f80da041c026488f9952223a63ec45b0d9d31a64378ab9106d30fe338867308a206e45398c3f002929fe183830b18f9223e53b898b03ee24cc45e8a7f189a0df41c18381083a0dfc4ba86cb111e01325d6c72f03622eb262fc8750fe9223e4e889cf0e360a6c1aa876d0a1e272422d8ca1139a1ab43978887110221d444887f510e6223c16687190e9a06c42bd85f30cf213543304c4d939622f447d89330cfe07746534857838619ca3d1c88510ad1a060c4804c83ef23ec49988bd0da632743d1829113961d744e489d10daa27340fb838118d107de62f8c3b04420a441478c83069a32ac34086bd03ee013409a84248f47327436987a3070224cc45e837f009a1bec1be89750706273c53b898b05360d5418589c908b61d744e8871b0daa1cbc4e688870d7a21d433c87f518991e8e64e832508451e5e38d8c910dbe01643d1887f0f2e323c35a86b3007d32be01a8204993b1b4c64e8ca9851e106c65489ca995b11442224cab8d4619cc11081f119061a02654c8fb126622f4653c67f0cfa319c641c47108da320a64ec6fb0da629dc4c58933117a32741aa837d07060e0420e837f12ea273c026829b14fe274436a871b139a1cbc44388750fea1b2c16689c903621af4652c45b0cf1328635e86a1098a19c253fc8fb1266272c3b1867f03ba29fa441c88310e1327619286d3193a274436a89cd1942328e0c784209943327447d8933117a1db44e486bb0e8a)))) (q (q (ReplayFast.packedGroup 6 0x2474369879712d2350e69b8964998317cc2fb8cc112bd342e1dd8957075a0ef41df83a512b6239445488a7123a0ca418d8d4314fb16044af80d314fa342c17f4d4386c61c64438886f10f22b645848ab910a62edc648872f17ee16fc11d8adc9a830b4c05580810a3a158a56eca5f15ba291269fc6411836136c28e80c50acd34f606982ff14fa0c0c15a82b70a9e10e40184add8bf633cc56e85bf18961902345c68b041d34ee22e86789a7311742a94d378d4621fc3394d3388ae153a695c96d17fe0ca44738d2b12c616ec5db8881157234cc3a8468d8d1a083a69ac0a705a534ce2dd8bb7110e2c146788d11188534c605281049a5f1464052853a9a570ca45ff88e71a552bbe2ff8aee9a5b139c2b04d2b875a0ef41dd83bf074a1c9c1948963123a23944ab895b0b76160c5db88871102222c5828ab910a61c641838d1109bf18fc3a6863d02ee137c21284290f4209243e383a1023e05f2679c5fb19e52ffe5ff895491f7175439f87430a4223ec6164d298daa2602693c7430e821b1c3bf4d25849a19ca691c5f719d52ffe5ff89629a431f1c0bf4d1f971212f429e4d1d8daa27c25ffcbff12d5346e28b85190ef111263d08a450f4a1df43ca8ccd089133960d4822299b71df40aa87c30209315e1df8c5697ff2ffc4b08cdb19c934660d88d178d7619ca672cce512d9345628a89de9a0327041d3899a99cb339448f88a91a023122689c0d31a1934462f985f719f6257a687c5271a0607942bc861719b134362c784730ae9340e0f2847919b133966818ce49a170ad415b846b1169342608185ae9a0f163c2b84d0584c6298267fc5830e3221c455f8cfe9a07247c4548d018f1e259267fc7a10f4a29143ca8ccd08921df467ec519014a2b02224c517089214e262ac2ef191a31540634cfb8a4e33e60698cf78b1e15ca67ac539088e19da679cadd0c7933c62c1871899cb0a7448e88e512b6160c1d6835719ca1c643a7875110e217f42fd8b090f5a337c1678331065e02943bd47e7820a1f9c1074cef8daa27e2676c6d5137920ee01180251075339e28b866b0e25339644d879111261eb444a8c5f06ae0eb45fb8ce919ce3392675c5150ac533a61ab81790801339e1af88a9123e0a741168965065e1e3c1d6895a99cb225462f8cdf11261eb414e83ad06ae0cc41978bf7059e020c0cb8ce3820a1f0c670c7d50365337e14e836119bb029c1674bff97fe336e391896c97ff25845ff896a99b30034004803099af0b3c091833099571afc33b4bff92da25742ea874306aa1cfc2908bff053a0ca448f8c2d1956225466b8c4911f70e5c55884b109a616cc47d8554995717542908bff123e30b42f98caa99af317c58282cf0e32028c2bd85508ef7098c3bd4c2d8e861cfc61685ae991f31b42ec85db191d335627a8a7299a3334419848fb812223ea560cac10e31334e36a846699a31ea444d4ccf888e14f2666c5bd0b72297a665c83713cd332615b871686570cac1674cc7834a19da662c0d301f5330e4a2890d14c1330628f858917d132fe0d88b6a997b1b1c3a04cbb836219ca65ccbd1154a2c7427e81710c5532de33a8671049e072265ac0d305fd320e2be8515112a226441c884119061c4a5a8cb5110dd2f1e2238bc699671e4444d4cb187760bba655c751075a256c64e883712d132a66318560994f0efc1de8a60993f01d40388640993b31b42f485e7191f294c5588740920724ec4814c8390a6158462d863c800f0074003882298b710dc26d8539096e316a63ec77d0f8531be39189ea98db1cfc3a1839714a5316e00e8821104b20942254c57877a2fe262ac7bb0f49312e0be87870f99138601584e10896001c4154c4992b60c3c4aa4c4392aa0c2c4ab4c4191e6263a61fc723134530ce4f589e1186317dc4e94c2385460bb2609c6210c460032277c4ef09f2123a600c3a706ba0ffa5e6c22118752bce282850314c12a4605d839105bd29fe22f8676941709e413e81ae9237078c34349178d52220c11149138e3e1c744d5490f806600bc2ba49078e3a279a47bc90711ed242e1d683bb1311241e3a888f3186523fe4798837132d23ee0b6811891ef26745a0898691e70eec3a848ef9352265415183bb065d23ae27e86f90c53019c31646258c5201a431248e78e3e1c6c4d748e3889e122246ec2af0e2d236635689f891ab148422b84a90aaa1a8444185b30d7a282a460c8bd1182268a468c02508ae22d2466c553028a153a448c2b115210b5e16b85d31121232606a82fe91831cbc1b18978917b1c7c4d148b992f616044bb48b5857a00bc0188302916316cc4528049023122b601980310d0d229635088830da121fe0d2887e9123166c2eb888300992216254844491071a8412286a890ff09040e447338afa1cca3fbc76b0fed0056460801490eb22f443a486d917221b2435c8b110d521a646c886890cf2324433485b91ba216a42ac8d510a9212e456884a90872344421482f919a20ba40fc8a9103d205645a8814901b0f1c579402d914a203200fc01f005921f60118a7e80db09b4441400d801a01b2005c00b00d90026004806c802b23fc00a487591f60052436c8f7002921ae477801490d3245c00a4867920e005242dc91b002921564898014909723ac00a4843921e0052417c90b0029207e4738014902b23cc00a480d91c6) (ReplayFast.packedGroup 6 0x25745158307176e25942db83bb12ae0e9419488b512c128ae1d6895b0776255c47288a7123a0d8c14e8a2b12ba234416780a30636063c66280fb12be02fc6c6c57f0a2a158c5cb871894570d8c14e8d8d110e317c16681b1145625926c6c3630e460a7439786ab12ca1bec3a6889518be32ec1664bb983622ee26c5c2490525359e28a80a50a6e359a6c4c723176e35bc653c5c50b86329a3dfc7bf02a91ea63d4888c998b0c6c6624d878a2a257269bc251073922a629085cb0aa11f3e2f2874282471c8c6b0863112d622a44ad8c49075a048c3a786d30daa25a469b896482470d5c14e88951126226c62f87ad0f222dac167832f066210040cb822d024605340d9817f0f9e1f5a454c96b1ac222a44b24d7d98da17946be4d858c22183466c48a98ed622a448f878f12c1360e22380a30a7935e639183bd15bf1b743a740258d8a2b7a011cd790d76008c01286769b03147c2a84d7f831e198a6becc6d19320e5460e4d7b8056009c2b24d358a0e00fc4194361853a0d8469a4d79953e0e5c3fb4d778b2235d62e58521142929262c58a489ae335bc6b887951ae716fc35b872c9ae317041b387309a1f0ad46874d6f86ca35b635c872e9ad715f42b04d69957633c26b3c0c50ac535962db8b8a9ac335844aa4d378d7634da6b1c1bd0ce5147628e8bb69ac302744b64d5f8cd61e7a6aec45d1ab1356e05185549ab3147c2c3854e9aaf02040634d558b1215426a9c5210baa1542345c7c50fd219cc0d882d3014a14d4082871300aa06860d0868a9aa3317c1674d4191262b643d68bb70e5e350419886b7024e171a566c5070e0923461b187230fe22b3455c888d0e9a2edc39786db0b86171435c8ca6916b14842a8854f0e2e02c415a88d0903f1484454874d106e1b4c4b48717056e0ad440f88b4947f28fc1674d4f8a3e14846194d4d8a3615825cecbb7173a18f2620c72318812bce03a8af29a9714542b04437886e112a6a4c3ad0ea133ee27680bc91ab2d5417648b189e612b240fc8d5095222c426fcd490b59027626f809d0e4e1db2090c5bb19e22b6c5db409d92c602740908895160a21044ae85830e32310c4b3896512c2342c4af85f70a2a15842318b85196e114440f8cc98a5e33223f0c7e1041d04864b0896b0baa14846958964813b258c26f876d19f602740904d4982da16ca04ec723106e25a43a6896711e6255c36983291a92258429085d50b5a2bd438b84a9013a0ad440f4d499a92189428f8717056e0ad440f84770cf935262908717056e0ad440f84a90d52220c1118d1183ce19fa3e6c17d0f361f32687c1e105f9098e131871899f704842fb85f312be2f444b3480b853a202a090c12112c52b0e18d884d81a62b0c5f4477b853a0b3c198832f014a05643bd412182422582131c87910a6327a090c12104c625742de87230e9a259c4798957123a1d441de83bf11ca1b6c3cd87cd0b060eb44ad88a9123e1b4c1d2832902fa0c6c687895f0a2a1bf433e864108c62132643c6bb0e89202e1b08c8684c716dc14e85f30bee25744af85270b5e040c2fb895f11ca229c48e86330bf617f42f987231a221d3c131880b160a1c6467d8c4284c70cdc198822f04c633345224d11877634444ab4d478982297a090c7230242351c47989569a8f0a742fe85fb0bee2474472895d12ae160c62187190776119c67e886f14b63152090c2e70e460ca44b5891d123e22a4472895d0b0634443a8874d074a0efc1de83ad0da6256c18d88370db625a43d089670f8e343c090895f1072210428a8d2f18ae158a687c52701a60bfc1818b5f056e079c45a8d0f08ee2b52090c29d1016214431f817d023e0d840908a53066a082610486a29a8b149c5f44d4186ca1cbc118832e9a7b0efc1de8a4499630a8c65844df89be2552199c751077a0efc398872d0c7a33cc1b284bb14c10aa6197833305520412695c5951429342e2938d129247248c004800d0016212a682c58113bd137e26f896099af16ec4e24bff8a3e154a53ec14102011ec618d8cb489bf137c4b6415582aa021c08244df89be258a2e3c5c70f0e211a26fcd2b053a2ffc1b1832911ce137c4ae891d114e1ec453e8751112a224c62f8ad90f5a2edc648872f06620cbc2df82310f321ecc3ea823119ae02ac16981970365335e0018083198306cc1694a7d9982310a3d8c8a7123a0a741b187b114fa1d4444a889318be2b643d68bf7176e0cbc11681970b7e2c36670879894fb1ec4472891d053a0d8c2fe85fb14fa221c4408c5f100e2ae41678331065e1d3c041877a94fb17ec2fe87b111ca229c48e8363176e1cbc2df86330e320a74438886f16121eb455c8bf7065e1d3c11d8d048f630a741b187b0949b293445747b19922221c4408c5f100e335a26fcd2b06522ffc47384de8a3b222c429863e89bf0eec4ab88a912ba0e941948d0b060e29f44ae83bb12ae330429083ad12b62394454891d077a0efc1d2872706521ec444388811116210455c88530e9a137c2db85c11a7a257c6a08b0d09ce05f42b385610f8e14743db80c49a830eb41de83bf0f361f340be8d3f8dfa19023d8c95d12ae330429088e51152229c48e829d06c62edc648872f0b6e16fc6a2874d112a226462f884110a634f44af8d3f0f62297c11d8d409a7f1ee43e48a4502fa34fa69ec5891a79351635588e5114e)) (q (ReplayFast.packedGroup 6 0x50c7234e4d855a0b74725c385070e0132724c2af05c20b7433986750286134c723c251009922d64a386730cea22d41578e45856211447064a718d32093c5388c3a9c870ae415d886a9c83096c56f4e3f8e5a1cc435b83670f2938f61c0810f029138ee297852d10d538e626a8147009938de1c587409c6b294c1cd87429c67077433f4e3187ae1d7a717c7671c5b1bbc1ea875c9c57249c0058009001a21aa714ca1b12ad18de31b87311c4f18d43198dc08c6f221c4468b050f221c6431b84009c4b1d3c57f815304ba2912711c9bf135a302c4cc4e21887e19f270ec67f0cfa11b40f280329a8314846a08af4966f15f40538e1d166e2e2270fc29b06120bb2703c5050b72381a70ec17b0b7a18fa662c491198a123270dc28714c135362178d4c94ab017402d805f0a42240a41dc83b14a9315e41d8c568d1720ec3454ca79076329a6c2c83b1b090d8641d8360804b20ec0124d35907634d264cc83b1931327641d8c9c916b20ec45a4b5d90762d72616c83b1859349e41d8d26991f20ec6474d039076340a66cc83b19b123ee41d88fa98db20ec6364bcd90762f32031c83b00c50b5e41d82d680c320ec030402f907600ba032c83b00c900c641d8030921f20ec4874033907600ca456c83b1159307e41d8c1e987720ec61d478f90761e3a3fbc83b0fed2ac641d8ab08eff20ec3bf433f90760cfa026c83b0099299e41d8a6694a720ec5294a75907629d270cc14702760d3a70bc4591c2b16542a74e13898a12aa708c1390231383e12082229c1b20ec01880330d06210a6bec83b1af9382e0cd81d29c1318041db87529c0f17dc31e4e058eca1cfa701c36d0e6913962b284e50ac535f63b58d7c9c030c641e388729bff0f4c6fec3190605363e3738d8e9bf71b8c3ae4df9817e0c126fbc501091537d62e7873e9be705dc6354df187ba1d726f7c6e313ed37b61db8a609bd714542b24de98b5a379e27e86a09bcb1ba430e876282a705440a987509bc709c414a4de18636034c5744ddf81a637762c68b069bb72b6440c4ca38636328a132c1870cc109661328258833b06740ca82cc84b309641ff4dd98e3a1b2a6ebc2a70a321faa6eac38905c508ce1b482cd04660ffa6e9c1dd0d0937462dd8bb697ff16245ff4dcf843e0d4a6e6c19f0fba074a6e5c27f07d5372610f83df06a5371e1b683fe9b8b0a6c18483b11b87030c1774cdd86d633726e0c71916061002423c6d517c917263c388470b91180e301875095b72b6c50f4dbf947e1cba6dec1e90cfd1b7e36f87a087870f0c177815d0ea135b61b98d6c972f2e5c2b24dbb8baa36e6290855486f30de4407c787101d36de2bf87189b6b170c3964db3831e0c94080440785c2101c1714db1861604826d7cadb19e136b6061856286ef1e1c40783769ae31c7c6b84dab8f3e21ba6d4c273052533a61d58ce89b4f1c8c1df8c8896571b6c5954da58db617fc3a94da38afe2e22095c40302560ffa6d0c7650eb5367e6cf8401025a04a45c44d9f826604bc5c44d9d8db617ec3a64d9b851e0a026ccc76b0e85365e1b186ca9b2b076c1e783029b2716342b94d91878232343a74d8f843e1a8a301caff0c0536261d982ec97af1c8c5eb4d758be216b26b3c17302da0d3a6a2c10101fa058c0c84cfb891a33ec2484d438f3e22026a0c4f50b6534f60b583e68b0b16146c04d358d7e1af40264d3181720b7a662c44109da11ea653c3990736013252ac7410e7e0e641cd8a5496bb1d0439f8673028e2d7262bc38b071a307c02684d30e7d307608785b2958710e423d4a91869a090c1a94a3195fa0d4413b8c9494570bbc42683b10f4112e6397872d06e20dbc25c8d3491a31c3c16648c587ba0d2a45ac1c50d7e1af416e82e102860132433c93f00160024433488986421eaa426c2ef04ca0bc2345ca911461141e01a848c886711646ac43618016003401741598b9e24ec4628c1c82473584091843311ca24741b18723053a141c34587511af21d3c57f86d30daa25a442688871102317c403832f066205641b0484d86c61c8c39786ab1a851a2e453891d06c60a7444a889318be2b643d68bb70e5e35bc19783310b86171435587870f3a1a2c4b24361948a1f043f1881f05a60d8469848338afe33aa40fc197045a083a283c95d114e24741b18723053a18c428387510e9e17cc40f8881100e0cc40818acf12c1207e1b187230df61cba283c363053a3502219c81f0b2e1d2c2f983bb12ae0ef41df83a511ca229c48e8723053a18c445a8307109a257c2ff878312c220ac468895d0afe14546c488871072210438985071a5e2e4c62b843308961592283cd891102201c4448863110e317c1de83bf0f0620cc69e87c106c61c8c14e85c30b8a329c28386b90e0a08cc11582d31a620cd2468cd7512c922d62f983ad12b60eec4ab83a5116a23444438b050e3215fc561895e91a317cc1dd895711ca229c48e8d890bfe25846a2895e916b25744b28d7512c1207e2cb8723103e22d4443888110822ae43a686d312ce2c7433e895f08c615fc6a548b591ca247445388d10776255c1df83630e460a745db8d6f1b12170c2e286db12c2297c3ce874d0f721f5c44a88b512be18146a248b5908214546b3871305a606660cc81b2903f28ac18383bb12ae0e9439387230652257445a8881157225842e5881e916b) (q (ReplayFast.packedGroup 6 0x1e40218045152a19c45ca86cf07261d9c190842a952b15a449b82d9125e2fac4a1845d12662fd4755894f152a22745b44bf5928611742238e670082011476285f0976724cc49b82d9125e2fac733893f00f201dc38c886f064202bc58a8bf501ed15a64a18bb300fa01dc2b44bdf8776308a16cc2d9126e01f403b8e770ad31244245856908d62f7a73bc2d9126e250c5d9c45116ea2eca6fcc5bb182924ee74e894285b3250c73b894f127624cc22e8df916da19d438a82d90aa924ee4a18e9d1276249c5f5871910de296c4388abf0a2a39dc4a7894300ba016c021805f088e114429e8b750146240c38b8e99037e19cc1718b95071224ac11383a7035e3b2e0e78c229cef2fac38c8871157e2a5617c86ab128619c454a845d126524ee5f582ab127637e64a1845d0e2e2244291802d1b0706fc33a4be39bf2159249dc2ab00ba016c02f893b1cee24da49dc2ab062e24cc38c8871157e24ec4378b150a2a250c03e807900ee3b240df8be30ac220cc23180bf0916360c07b4ec9928619d46c182e09277250c733893f0b6e24ec60a84470e2e19d40df8e98952b250c733893f05f216ec3558a9518293b1e1b68b7986122de25c5cb8b05993b16733893f0b6e2f9c5b68719126621c455f8c149d870c3c1b68c2116892f8e02e805b00be17cc4818e9917c53b062fb8836972b250c35586bb17293ac615983dd05f92f262b38a9d16412ea615580d3062e0c025cac2f9129d2d0e2c784909297017c02e805b1cce24fc4388abf12860be44a78c15088e252c4a98b43123e19d40dc8eb09297111c44a89431cce24fc2fb883712961aec5ca4b4385f2253c02f805d00b6248c4388abf1cce24fc60a8b43125e2ea4495891f10e22afc733893f182a111c4a1807d00ee19d40dc89470e2e0aec016846d09152ea6584835717912d0e733893f10e22afc60a8b0900f601e43b38b4312562f241aa8ba908552f2614e84471792250a5a1c76707062d0a6d7c5bb1b5e2fc274eca1b123d2ece02e805b00be39da5b4ce6719e224fa17ccbb31266399c49f8b691b5e0be274dcb0519e139a602e805b00be3a721d0c71b168d0be65b48e67127e0e8417c8bb3126616ec02e805b00be1cb439a870912060d54733893f0b76250c2c18ac1014639a41714b6996d20e82734c1bf1d352da6183894300f601dc76143a196d20e825fac0bf1a452da6183805f00ba016c4918bb31266399c49f85bb00fa01e403b85831d122da444388391082163c49b851517123054051844701ee2fd42454b69861e24bc733893f176624cc2dd8bb70e6a24ac1aa8b688743017c02e805b12462ecc4998e67127e160c1d0892b1b2f1c7c6cb43a1976624cc733893f0b06017c02e805b124616ec7608e67127e0be45d989330b76017402d805f0e361c7467889531296240c4388ad91c061cd44978355079a0d2c1108e9a85f32ecc4998e67127e16ec02280410e4e17c402e805b00be1c542c18ec512460be449582b905760acc016892706161c64438886f157e2b6458a872d17e21c2438e890312a614e44a584a90b5a111c222861908da39a217cc05f00ba016c7628923176624cc733893f0b061c9c021804106521c7c1d08d9700be017402d892300f601e403b8041060e0c2c1878927125e0adc210802105f203da762cbb31266399c49f85830b76250c03d8077055a24ac38f872d110e2c1438c83071d87299448f4ec194821c6275fc94300f601dc0dc81ab04013af605c832305c13aee1b1872e901f0ecc70f437b901e0dea75cc5950aa13ade05c85549b0308843514beb9cce24fc2bd85830b022fac49989370172360255ac52715693ad60eb82fc9d67003c0104eb19d32240a757c3a716f53ab6191859501723132755c767165d39a649b851508c6017402d805f126e11ec2b08441087e39a2754c29b05e13a9e15c834a9d4b2e9c3a74ea38b762fc2750c237047a101274fc31705b9348e2be8d229d3b240c74dc7171d3314bc296802c9d2f024c38b4e95825a1002749c36d05360b3a748c75102b6158a747c71b106a20e455c88870e9a1bec5f84e8d86e23a2e2e287309d1301e403b8041020203fc04780209d0f0c341794e8591c201bc4518e1b850a386a733cbe70b2e251c5cb8e67124d3a0e33e89469d0314b438b4e7f8dba0f045414e7d86de1ae43654e7b863230e25dac07b00ee2ed2696c4e91a592bbe58a8ab915dd2a1e2978a869cf306fc1714be38b5e1c5c1568be29cef2fb44814e758e3e0d743974e738daa2f5a738c4a90b592e3e55c8b8e9ccf399c48f4e6f8eca1d0a736c11706a12fae49d8be70b0215fc5f54b278d5a2c9a734c5f31cd139ae2dd8bce9cd316b44814baf822e16ca5ccc1ef04012d0e03d807916852e5e48f805f00ba016c2ac82e71cd20c8c491829b060e01e403b8b97017e03e40518baf0afe36dc4388abf16122e641688447036219d44a14e6980f201dc02d8e5e972f01f403b830712862a8c247893308c615fc28a8b971b6d2ebe5d789329ccf01ec03b81df063a0812732c3c10dba1d4a699c5231a65398e28a8ca8973301e403b8515173214f2730c1cf0d05397e08080ff011e036272ec44716721cb272dc0b90aa139660ec82009caf1af422a86a109f6111272ac1f10841394e1ae89869ca30ab41a54e4f84421a9a723c2e105ba) (ReplayFast.packedGroup 6 0x19d446684d5049e01325cbc4f3087e12aa5cac013094a08925c5c0d506092dd60dc8a0a90970aec15c884a96e31bbc3b14b6d8b16198a4a3c169128d2da6087835096b300d424547d98fb21f4a143c36f050e0ffa3f0c87b0f2221bc52d88710f5a2b6438f835d05462b8c73a82f918460cc419784c1024e1ab43ca825903361f823dfc7bf0f292c9e0b780a0962f224c2334b0d87760a8c17a4add81920182561c71b17492abe5eb8b4d1ce92a8e0ec8202839b068c6cd81cc94e300b425484a1021e045c0268a7100c52a565a6841e94cb25c4151896e94ab131c256495382de0f9a4a7c5b50b5a04ec08c494b808e17c24a3c09702310d86016800906c1250e66b89e0927f24dc2da85ad027613342f8493789d6130c05e493381a215ca497c1db05f906460c8813d16b124ae0a183a2924f0f8c48f49238dd21d6a48fc6eb0eb923fe13f86f491e700b4005800d001221a2230c48d091e132c23048e182de0d22464c035040d231613e8041805a0102451ccd70e5921b63868c5a82471d24091409d857e02723ffc2b711911bce016813700991bc6378806b0de51f3638d8adc8adb1c745934123857e048a04ec749013915a639188fe892f125c72b44ed80e21f32270c8cf198510d63918c34883f1c8c6a442f98e3e35ba16cc43509c10b5638f8eba85971c8c47942c78e4630da162c6e30d0d08c618c8d9483430acc462407d8462068203dc27519c901e60d28e0e80ef1234276849080df00b40058009001a210a02fc02d00160024006886c80bb107c022405b805a1bb450b80430d0501160168009001a002c4564043805a2c5a020c00b19b100b6497805f00ba016c0228923061e01bc016892f00be017402d80451246399c49f804112661ffc49b8a2710e22c245b58a5517450106733893f00be017402d8045124601bc016807900ee160c020807b05321c4414e8719125621c44378b09162a010c16a80a3058a24dc03e82c701ee0c7448f42c79cce24fc02e805b00be02fc0738d2312a6240c758871703463a6203ec07d00f201dc5fd848e858b01e403b80d30b1e03e203dce67127e160c02f805d00b60114491806f15a6010e021802d125e017c02e805b008a248c1ab892b056639a2021c041128606e448f40419cce24bc02f805d00b60114491806f005a0be44a783ef128601ec03b80430ce619d42b685690d562e542288b6b05b22abc4958041059a0d543a18771118a08940d48201123d010602f805d00b60114491892f0ad221ec3c8887910a621bc58a8871157e00b44a1867508a22abc2238e67127e160c388853d0a72029c16285b912062fb449b87171d3201046e0894b0bf2056c419406f80be017402d80451246250c733893f036219d422e89330ada0b2c38882c70b0601bc2de8ac08adb2c244388569928619d422e8b6912650b2e4a181b10cea1174499892f00be017402d804512463374037c943036219d422e89331cce24fc0168451155e111c2c1871910e22afc44e805f00ba016c4a181b10cea11744998e67127e160c38c8871157e00b42288aaf088e240c5f689370a2a14f44a181b10cea017c02e805b08ba24cc733893f125e160c38c89030b7221bc43d8791162a00b42288aaf00de228c38b8e99032601045b88b0c808314d4733893f0c6a15842318b85128d00b617c894f125e0fbc02f805d00b6011449189431cce24fc03d807900ee249c184829b005a15ec38c887110ee21bc43c887b157e2c244318a5b162a214c3c88041126633742c789370a2a37142b4844708fe14f460a80a30b6e16e42b686730d562384165894b0c6a18ec41980bf01ee0c9c10081cf1c3e0fe438286d31d05252e4978e67127e306c742840491c3017c02e805b008a248c49783091cce24fc38c886f14b6371428a829b10e22c2443c8853162a238403d807700de228c1668369199a247c10081cf1c3e0ebc1fa8c1b148915b602f805d00b601144918943036219bc5c5456980be017402d80451246249c49783091cce24fc016857b0e3221bc52d80411266163c49b8dc50a2a0a6c4388b0919ba21ec3c88b15160a250c470807d00ee01bc45186750ce2122c0d886ab08c60b344a5856106d216e466685f50c6a3a1452283af08050106497805f00ba016c0228923124e0c24016857b0e3221c4584829b05f2253c4a1845d16da19d40d88a551ab60b42016c92700fa01dc247802d08e62e5c49b402d92862a8c03e8077092215a4493892f00be017402d804512460c24733893f1266160c38c887116121144247829b00f601e40208ac3005a03e4051802105a2003c0d88b98805b03342b6802d1d7e1c5a2b4c92f008a0fbc1938e8885f30be435585691266250c33981b11cce24fc2dd805f00ba016c0228923125e0c3c2c1878d1d8524ee1c18742925f250c4978bb1126524be497805f00ba016c022892312760c2c532493b925e247c49d8a65976a249a49dce67127e160c03d80770e3221c44378a5b127606c4192820692772c2402f805d00b60114491829b00f601e416882cd01460d541928c6b1782108244ecbbd0a7115a6594894285b32c1402285b712962f9a022c91f008a0c1c4a1807b00ee2992022c2d9125e2fac4a18569126e01144a9893b08ba11444998bb316ea145401683210e3206fc44e8ec8808b0b64497894300f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3e5e4d0812312ed3e563568a069f270a741ab83309f2335844d74f8f80d60f9a7c6ca73087601927c5c2ab05c13e264cd830b13093e1e19182de9433284450c4f858c3a16b47c1c52d0a5e01927c0cf810e461c844d54f81935e1c945034f6381223d8a7bfc913135a1c945024f7d812e3d8c0804f7b8a5a14bc0314f7991b21cba7bbc36d0d953dd60b9816b15e93dce46c89fa9ee3086c0d74f6f87be0f840054f519e963d427b6c8e70e4626b27b5cf4d0ea13da613f82770d453d467a88a089e6f3cdc4e84f6782e605ac2d84f6587ca0f8c0054f63826e046259dc29d16753d8634381ab0e2d3d7e07e80ff027a00827aec98d1b6225da7adc3d31dad3d6653a87449eaf3b4c18982dc9eab268428a899e9e873d0c4e44f538c3a16c27a8c71b0e422812698c3211a613d3e50489dd0bee27ca7a2cf4513ad3d364f785f713b13d267a489de9e971c6c38e8a069e9327d46fc89d09a0b34144fa4f478e8a1cfc1c187709e8b17dc4f64f438b7627b27a0c32305b93cfe2dd89b69e7b0e340264f3b821e050c1a84b699b2a2da279cc169012e036279bc5830afe27d430289de9ce314b473847f7838a0c7c17247cf8ed61f3c3fb4ef380163bca79ac28f079e10a26eac2ad1ba935062908d4114e616ca799c5550a9e028c2bd8ac995920b3a798c5d50a42340c39f86bb004a04e40a18d410b6629cc2aa4f2f889a122c261844487ef013476983f69e5b06dc5514f2b8b222e62794c6e30ec53c9e38b82af056200ca792c6e316393c8e2238a1a9e433aec2c48e5a9e3f16245ff80b90aa2134460f8ca71e3b07041724bff81722ffa78dc4730d093c66447848a9e2f0adc15a8e0c9e2b0f9430a87629e27033c5af4f1182da0acc1a98c35048608923d4c7a906613c3e15a806095572aac3a1839700493c36069831b06053c2e1f183e500193c260ed83029e0b192c7824f0788da28a2780c31d1e013c16323854e9e070a3c0fe4e678dda399a780c3e51dff033c1814efd88f22eac1ec83db00893bee46286829dc711e41e883cf1dc53be623b86869def0f1c1a64ef591c239ea779c009001a216a778c4fd02e609fc0054eef81aa14ac2bc4eed86c20c02771c00b1dc53bae37386e506c13ba63ea87989dcf12a41114ee585560c5461c4ee388ee11e4770c00900650056006800900160052684cae3066216dc6844edf840a080c1238294925f0aac18a892e9dbb013422f854e9db7164c2f085509db306fc1704ed78ee61d6a609cc130a5215e276ac96d130a286c4fe47d987ba1d8a116c19504be08b43ec4b1985620abc42d4a7b84de0a4a36fc6e10dbd0fee18d8ae887ef02d416f43f18b0217dc38d85bb07ee1cc41f88db710de21e455c885314f62c821f8c5f707e20fec58c8b2087ef16ec38d85f7110e22044458b051572214c6db8b2107ee18fa32cc59705562ea40698cb515d619640214ed387220e3c0264ed18b5e16b408784a10099351e1b68259059a08cc3ecc1d30fb206ca11bc36d0e36206c44388951b8e100459e8b45046e38940968d469d9f14b4297884296230ffc58882cc992f0e2c64b4e6f8bbe39ba766c72513453b263a0873f0bce329a762c1b90ce93b0e0df86769d5708740054a7f9d560e641cd8a7e9d571c541718eab0a8a3afe01287449d77147c29089d29d571c5405d82e29d3b0e041bf804c9d331d14744c38d1d0b0e2c0264e838e861cfc73bc38d004929fe026802514fd29ae53582ec9cd30f1c17e4e4d823601340b5838b042a0d2a1a3c347176538e60588eb8805b00b471c4e49805a39326c2c02d1c9135f60168d7c907700b441d4c57805a315a653c02d194d34d60168d84804b00b40124d27805a34d264cc02d193132760168c9c804700b40114b5d805a2d72616c02d1859340e0168d26991f00b46474c6d805a340a47dc02d11f530ee0168c6c979b00b45e6400b805a002a004c02d00110036016800c982700b46094c1f805a307a5d5c02d17552ac60168c3a8f1f00b43c747f7805a1fda53ac02d15611dfe016877e8a9700b42a54a17805a285a19fc02d067d0d260168348809b00b40264a67805a299a529c02d14a50dde0168a74847b08f41bb4dab8a2a36ac6db4e6788e21a122ccc31d0b31395e01685d70ba60132725c7150a46149417081b7005d1a2e05c868a9c8f09340e54e35849e0b8a707c02d183e1b3a6cdc02d038a2b9c33a84d31c8d36560168e4a8d1700b469882e10d1635be1268147073d356e50f87e1874e1f826a4c02d14a61a8a672c02d071a0e2c19d804d0efe12842d848e1805a0c0434188e10cfd1cce2bd89bb143e26542c789d90e320c1c187896712fe27dc15581c505ba0b8445a85950b2e0d5405189ff139627bc38e86ad0e65336627b8cc38a4e16d455a85ad193704ec4a34c5b8af61c6261bc3df069609e43b14c3582e6326a5fdc6830cfa09f40f445e1805a17742f0804c97eb174c2d94beb87661d4a5f3c9eb17631c6c4f4473d97462e9439e86bb13c5088e35386a104f2088a39ec02d0e7a1d041c48ba3174a30fc4d78ca7098e1a8437189a8902b00b40058009001a205239ec02d17462e946378bb1194e1cf426386a117831b8c4f24bb59bf627925d9c27704452ec65d18ba5153e278a5d2c02d0bb2176c6538c98974700b471a873e973300b422e8a150ce2) (ReplayFast.packedGroup 6 0x2d45294f03817a12225d2cba5174507560ea8f02a1f70c2c34b50f98d6e16fc5f8413d827a04fc16f50f78b9a143c32f4e5b8b2a396a87acb0916f1419615c9064a1e70ae41a8427784ee0d32878c29d0f3d2e362d68b8d0b6143be28a898a90cf003443350ed82063e4a875c07500e2190a75ac2b51d6943a615983c721cf3a7486250e58a42153a871c0650959438639682d520613b9e0098ee6a1bf0c2c4bd50dd864a063c21550db8952220a86cc9a915c626ea86bc4a11c9d4266250814500992c9e15d9099164e002286acb6909421a9a5b4c2ad16d20132869cca70e85434610c877e979b0ae45e650cf9c9e3144866c4a11d39432e15d9098a1931c6c44382371bdb0ed46f6509d8952427279ec07100e6100a64bd0c5192e3cf2863cca70e89405e80b89310b0624f2862c34d0696043c86145c18e3617ec2fe8a4514be17041b88730a18708640264e9590f61e444388ad906e23a5439850c18efe3b42745c3751d1542562908591212937b67468dec94d329a45b550bfa17e071c3bf8c86a17f093435d81bf194e128411150bd933e2f5c4d8503fa07e25c244bc0690c16110a42cc859112d42ee2e285c30f2942e62da813b1a4d288e2ca8a22a16f15ec5118a0ca16b02d41724a238a42288a859c9750616262a858c52714492f662978bd8a13f148484f486b9c762f64435509f8176427a857c363053a0cba77bce9d1ded42b67f0874e9def0acc77b50919cae2bd27c2d0911f0942ae3c58e1ea1530e2c3bf50a787b60f6400550a5822a002a736c2bb1cd9428e59981c70efd42865a7874ea13f395c2aa509d88d6111284dc52d0b5e16b4087849d0099426608b8a8715220d342da8e571f9e051c26385f0a12f148472b8e14948f291c03243f786420fda721c2b31c8531167b48c449f9f17347e750958b96153a849ca911cad42462518064a11f128c006494b8096252a57ecafd06a209dc112508d849a0e8a845c52d001a04542da50898b1a15c2485c90b1a01421e38a85a11521421612186a6a1073a741a7508184f209d43434a8d87162a3283fc6170c36003283ec4fd0ded41ee303860b00193f8e4c885bb1315300e7088c029d0b3f8c4d344538e8a114c7425073906e41ca83cc9b91682264a83bc95720eb0c344ad5073937a2d044cb50718a5a137c6f4900f0019314615c8c50a0df0d04353505f8572417a836cfe10e9941ae4cb83b313790c0e0178031060e0c2c181886aa0d30ae47b8906783c6002a832c215035d3e7615c806300ca01847ce506393760ecc4ca50618e3a26ec63fc36d18fd417638a905ca0bf08841a9505d801607547b8505b822a182c2d85059939627fc808856c9ee33dc400550578d42403c37c50559a462762314c06b0c51414e0f382fca0a314847fb8d4114e6413e0348f62a09b26ec1d38994a09740444e55015a02a2772808d01114013a7e1cc8e9e952b2a545714fc98e2a3f2280fcfb7203e25c2824c0cf06c1411e398872d0d5a303a74fc2ab1d3d411629389a0a087149c30285aca083107c4dd503f97ae25ca81ec2fd01ba0c1281dc5931cb540e60968404a06f01041b083028ad315a441b89aaa06b26ac0918980a067025c0174d019a0226ba56ac52715a940c64d689a50b76267a817c9a9075a26ea7cac9af141227047ca8e749a2b34544e8502d816e15426f4c4a71bd1379e2538de6a05726942fb89a0a053261418789c0a04f0aac18a82dca04b129c30385ac82af0cbc0ab8104a0470cd41988261041d3fee38f8ffaa043002408681fd0099407e1b6899ca03b2a9c455501b8d5a365a80cc71514163dea80bcc9f127940564ea85bb1385404e809898a9237011448d88ac811f023c0175013874e26c2808c5bb13dd403e35082790d4d40364d384671325402e4d482cb132940260ea81aea00f3aac031500580ce1be2109c7310e3e269a0fec6eb04261a8a0dac11300c106ae14881ad036a06ac129841703f93c3e15b8f0ea0071bbc6e950018ec616b47ffc4f714e53ff64ce83b3130d3fee1b18334921f15d4047890e9d573aac3514ff9819600ba7fbc5ad1fde16ca601cf6305c529966018a649feb0c5c17e4fe993b627c47f48b209fe70bfc17e802f03c20d827f8cd411aa63fbe0b68f629fdb26b41dd89989fd7269c1d689b89fd326ac1d689bc9fcf002408c4fe580d229ca7f1c3a713713f8636a89fe9fbf264c185897c9fbb08643534fdb97a22a9430b83609f5705cc7d54fd98e2e0aec15c890e9faf018c1f54fd58c3207dc1a4875a83ef18640fb4fa5855a3e927e9c16f06c13e5e7cb89de9f5b14b47d64fd18e2e237415880609f5b00442548fac9f9f17440264fcd82e6185c021800d04fe1a1a7e5c9cf0a2a27727e4c2af0562243a7e3cbb7179e26027e2c145028e0b8a7c5c3151f153f0e15788ac9f832f3c4d54fbf9da61fda7dec27f0eb53d5e1558f569f77267c4e8812312e91e3e3b3878e880f0ac42034fb9856e02827dbc36306ba25ca7dac9a715c626e27d9ced305bd3ec615a82b700c93ebe4f9858113b93eb67d385b49f5701a40b58a730b693ea61518daa9f4f04ec0b581189f4b36541714fa3950e3e342d64fa1801213d45d7c52f175d351e0ce8d469f3f26bc50489851f2a0b527cec6f700893e667cc89ac9a5334a44c24f9b935a28247ccc1231305)) (q (ReplayFast.packedGroup 6 0x9de13b8350a387035c1b051c1a0c61d428dfc48f091a132c05e51bd80823b7a52ac5b514aa16ba34bc3090d2d46ee1f5834aa373090433c51afa0c646ba42bc5db0efe009442b51b784e608128dac25107452d9e0698b66988b093462251b3805e00c41804e439c863f7251fca3f0e6146c62538f830b6546be7f08752a3531d3438d91a894f3145453c51a9937e46a44cc51219b92002c7b79120a35b012402386ce90b72ebc42d4e49855a365472482df038e02d40264b698d7a2da2518c3891666009436286c7021e2da45658a3104360fac0b980690885428e35d90a30ce5390e2d1834e969337246f2912100dd0a7e6978c831a9a0a7c003463b8b6e0ffc20183550c762d243a24bf3808200341b08e2b1c862fca1a3c6a91f060d1a8d5ca9104490ebe1d78285080546a65048f4f17d5469e55680bca34b030475451a38d561ab44f88dc90ff2444c43351a18c3e0f843af510595b2380a681cd03220a3a22854c73f21521d02889c3e12241372688982bb022e3722890c11520be019c30f9121233f12a484551138dd6087c88984a90d5145464a59150a33b1c7c3918a089cbb16ec55f8ad91cba37e28cdc77122a909be0e28d8504dd46663bf85aea32f07141918d85006a09be103820304de07ba8cac8951082348a497c3e3125d3cfe38f8e751e7e1cb2784c31d1e11464e35d8d1700f21a8a48fc3d5123d4646004800d001621d28c7c4cf017946368c48fcea317165c33151898522070c46451858b2e0614331517d88b6013226ec4e909ba1c12660c7950f321dd43ea80a5198120863ba87c7104245fc25b801ca08f029c2de853a9fe31e3c4fb47978dc21e5a71fc2f91c7d3f362c0917c823b003c08e41cd839a072a7cec52923093c7e15d8f9c9e2317547f84f0382e63c4264fc4771f992e2e1918f1e947b0adc5c547cf8ed61f3c51e8a748667327c199477b89d21dea6f6c71b1bd912e603a84b89c7f1c7c71f4b27822e2c9a712c0731c49393600f8f029227244c823411d9c9a04726adc30d1ab5073643e81cc916b071445a51878baa441a8c2c477211131fe38e8c7e95fb0ab457e4f7d82d23df27f8cff121c93c460338f1094e31a745384b378b7a2cda703c57d1c0d28c61568a30a26b182c89a4a479f06291a828c54d20a13dc615c8f708cb30c5c32c4f1f8a3e3c7a8c1c01317f5330e30c8cc2a207164c88151138dd6444a718c6151c614276296909c9ff70a747fd4fa19f422a1a7d6cfad1ce12cee38f8b3a9c73149471c4f3586323cd2790c5591e41383e26a8e0e97eb14845fa4c6d83ce31b2485c329121546063048da0a1cb17548724a19857e286276cc2af1db12e560358b9480471dac0114f6d8e923db2425c2ad1095384e21d8e12805b09440164d43853a16ec38f8d43176d232619288c8a2ff18f432185f902f945f61d581791b8145ee05385bd1b4545e60388073080945de75a81d707c63b7a8bac5f902f218fa811c083204545ce1ab8b78a2e31aec85f867291df08b44774ca58e723294653516f838e19ca8b6c02516b945ae6c281c5040e080c14781eea2d313243385167982a14f43d785bd015145960e290269b0b06fc6c25163838a366c33a8451163145862688670a2bf19cc0d88b78a2bb403c8adc0790d4d45667c787629aa3354411b5157802214bc8a385b4a2ab340c8828ca6a2a735844d4500580d240128a8c4d50da1453e030806500c62e02781c03300ca3c0a8a6d00d13f9446e004911a98f327e44f68f4313ae31e4760514b834600c26c3cd8712bd2e3603480490b9a12645c64c2d8a42175461651498eb645243af51058d8a44128a4ccd911fd2c1e8218b07193716b464d85b48f530a8c38f835d1cea0e9c3d441bd8d8e06f433b514789ee12b28a2c0250e8a19dc126839c9f1707147c551438eca173c6d09139228a14bc5c1875f1c22450c47f51458b9e1d94616514389ee16c27c7c0691f1d45061f18762a27f0f943b1513d80d2004425181190b6904e664385af049a04e402647e78d32381212bc3ff0802095c0a687e6991f1d9c647459f8efe167c441513b89f613dc2228064a27301a403386f4a26f1da432e4e318ed238c289acd270d32174489a4b078ca62c1a3fcc6e90ff144d608485b099b313ec66c50b9895239c485c8ee6a0433aac8108062a26706fc0304fc78bae395c6938cab04821a8a7e0cfc71f8144c625388829eb73d6c3b151198ebe09fc88c512f94ce090c1cf512d82ca05bc07f512b863e06dc1724fb3863e3eca542c4a1150944a61ea83d711e5449e1488420a24b1cb44fd5123809213545c6512187c20184865c52f219543664e5901121b1447e26385b4a15f1c7c85750938576424a104c35d0e3e2b643d68e75065e1aac10450f18e4a43c288ec9cf0afe277288dc00b001a20ba849c59d21252e067f3800d170144661f288f2a22f3d0c7da5115864a10a2889c3df179a018a838c4a920e1427e023909e910b14b4442475993ba40544d98ae313410336066802e868f1d641a385b49ebf00d4192858f1ebd442e10c910b14ba216a888c14f02fd23ee49d88faa21f175429087430e7e0e2465384d3099236e67fb8db8a21b1dc439f510b843239b2884c11700c9441e2908e14a20b176439f4eb98a423ae2881c0b7115144065298744a1ff26ec187897ea1fb) (q (ReplayFast.packedGroup 6 0x38d689c816b0ec537661928afa91c7012424e8061023103be65b80ee8b53441c8e68e5689130f8408a8a9081df16a42ea81cd01de15244fb8521240a2ff47ff86ed0b6a429490b40ef8b52073429085950aa627dc2ca85d50ba6395c2908bfd0dda02f424483e1022a46842da8a550ee610fc47190831d3a060c077823f084112269028a170016485424445a98a4207342d691071f4629cc7ff84f30b5107360e68cb78a4231862ca8b9894b33bbc4d446958cea19fc0d18a588d271a4c34a4a598cfe32dc02e468ba18e30bc3668be11c69073630f861d223629640e6428b8baa1cfc3a1918704a21b320e6c61f0c3a446c14581cd0baa174c2db861924523dfc63082b10d160c1c6ec88711f73283c38c4dd99ee64492630d259039a0a2c2cd852113ee38e47e18716851707342ea861d0ba602f42ce8e570b6e187c30c852124ae003c00880092126318482889f7141e3ee47bf8f7324aa0a2c0ee8685090208144fd897d060e3762630cc6124a627da630c57b016231847dcc0cb1f71494e7bf8f7324b60f8c15b81e705fa0c1c929525b8b2a318292bc61f0c3a446c0e685d50c3a174c05e859b0c321484914925724b3113c0318a8f13ed495e2db859518c20f8c3ae87730636343c0318e3913ed31865078f7f1ee6318492acc4324a71c64438912595b24492914c3df24521d720e6c61f0c3a073488d4e35a18e329c71a5251897a12dc31e5097940a26b487889829c7311b422241cd9c7207326eccd97134d1a1e60b8744839b07342909107089e4144031855108fe16a67b089f6839b187c30e911b039a086e2908b62839b27dc84b83df0c3e187430c875d0ee616a40e684ad1d3a086a0e6c7731ee614840258459039a41a403182bb022e2cc413b827504da0d5420b8c1903fe1a1c4c088b91bb11a1e6218f7313f6153c799857b0e161b2a2d4c521089e11b4343844504ea16a284bd2510e8a3a241c58459212d4946364861f0c3a49448c384ad1d12086e5d7821b00c5461e22c9186a4a3113c8c3524f838e32aa926c75b07ae1dca887c9a9221e26526b8c7a11ae132763b38c9ca49726ec50089a90f5226526edc2f91bb60a1a924c9a900de443c4938994a48f0c5c17f52458baa187c2908dc91f42295c90c8e0c9aff164c6bf52438ee64522692c9bb12fe3e4c4d44341804a01346928744867f0d0419f874483430acc60c81a09edf0f7c3af421b8572002c10d8f6f06954906185878ca47f0c8c6cd510f919e25144dd8d5b1401423e4ff901b92fe2804185901a9ddf25fc1b18a009a6f1cfc3a1910f185e34da62bcc570e8537666218dd913f51c1e30c806b08f24564777908e8d271c1c349523d8dc61d6c7948e570baa44c491b877324770f5c0224ea79d4e29cc33891ad23a548e67538a72a43701a490d52378dde2dc491ac75b07aa1dca919c765185948c63778e32a45f187430f8044a1270f7c8498062a45b0ae4706522b86fe0a3421052299cae174c2ea859d0422420c3b9522788ae295c38b82bb23d1485e2908bbb1c9b3934227801f242d3936290854f0ba6393405e922588da121a911cc9b095a29540248946a443024c15e521f82f6100290ec2ad1f4a0e141208350a4371d8c0b58a551c4216d28acc6ed22b1423e4a7908f23de438a8dec3e507c646f290cc61d0c3e003290bc033237d4856004800d003d46de8de88c5236d484e30e8b1ea4231b9c719520f91c230e2906cea7087e4792905c6ab0ce23dca904c6e70d5132de0ee8cb6a40f1bbc62e8062a40b0f7c5b852038dda0172900d1e9240247ac5b8800ca4031bb423ac4750cf947fe0338061057646aa5d3c71b174e1d322d4c5a9093a420a8fec9bf076626628fdc98d21de15828fcc983101e26fa2b5c56b08ee3f628d5d1ab06a547de13a82790cfd47d627c84fd0cf947ce8438fce99df33bc4fe4bbb822e2eec543479380921e4a8f8c4a70dca1fea8f7c4f709e62e1a88fc21506a12eee88f8bbaa3db14b429791e8a3d7479402183490cfd2c9e13b8b2690b309fc37b468f8e421a3c42c8be4a3d300c40198682a38f003400591c6a18301ac034852d211e16b2837c97d0536264a48dc00b0066246a77dc6830cfa09f437b491b9df6246a721c46d2305347636a89cc992f34744fa4a898bb23a243bf85db14a6086472146c195121c5464b86c109421d1483785b095131c5c8608a890d861d128f3c9c913ae27f47a28d4aa3cb1a0c462867ca3c711b422888849d4f13dc279867c9cef3a9c73b8670a3c345a408780250ce247768ee8744a3bf19c48eec45b1d1145a62d88443098a45a21a2c5b5068a1c5a89dc4f714ae16d408b913a9cdb09dc73682b900c54176033806b1ef606e482e506192fe41844ff51db98120196523845100c92cc615d8b309d4f19d465b887f1d4d47661aa91d78e361d445a68c749d4b1c6c752509b9f9e426a1c7ced3071e128435e8222a3ab086469386a6a3a7473433884c9009943be877898ca1431c6c8504ed19f9e3b428e8c02d0ce5473633a824f0ce1416e08a91cd20b5473e8cf81152196417c030519f80ce01a48cf51cd8cc2130c44b4eed879a1d7a530c0411dd924464698911129229828e5c8cb1212250453051c989aa1b3a8e3c033005e15e2845c06900ce0454030908b044a131c84151c583b6081286cd0d91401) (ReplayFast.packedGroup 6 0x27dc183830b12fe361472e8ca1071e20fc4278d4b106635ec31e863f0186136c0bb84ed0842047c146804c8d2b16ec28a886f10f22c1458a88531852352c4198d7b0c7a18fc26d869490d7079c4f7442f81de079c4e541ed85563fd20f3c1190132323c30c86eb1b92187c30e842f10d627544d089dd0cfe07b40f38f5c90d702643758d11013203bc30c8a0d0dd6187c30e886b0e32479490891f718861aa42d284a91e4d21ae468842f813203bc217411981de186404c8dc90c3e187408c886b11091d664d9875915b62632456d0d915b62652442ca0d0ee64922435c0991b9218640778119141a1bac30f861d13ee1aec8b88d171d5607f4773897f03623dec3bf80630e2e321c664829906aa284c5694827888e221208cc09901de186450686eb104e1c6490891f70cfe046483a86a903ce078c254886a904f21bc58a809901de1864506861f0c3a17cc8f292111b0e118c2b0895e885f48444ae40998c32026421789d88133186421780ef141a17cc2d3809913fe27bc500901112ce39ac443888b107221045828853171220cc6db863f014602fc1838df2813302642178ff08b4f03bc4e5442f8c321bbc217867f03ba257a217c5a701de1bbc30c8a0d104e36dc217867f03ce077462148278c3e18742f988ac8b4f026471785a701de1bbc30c8a0d139a267c4e788270e3210bc68890b2904f1ab407786ef0c3e18744388ad905aa07b44ba45a7904e02641ea85a7125e36dc37792310cfe079c5b18c42925f209c468c0ef0c32187c30e85f3141a22b64378b151a96229623191e4904f03bc04c87d3813e257234ac14f09d91a2e4388ad921b1120680a8bcf13b9026634584810132259c49791968d1727dc240c099085f1bbc30f861d03db19fc0f191e51ef611b479340998c3202644ec80ef013207b44e585f30a2a27bc4bf88cf121a27fc4dd90ff13520d5c5138fcd053a1c94438886f10f61fac5848b150f2219ac33688d1059e20cc05287750ef21f4c3dc81b3018a0e9c11941ed81de17cc30c809913ee28341ef85a7139625fc467894513b224344ff89ef137643fc4b38a270a2a2cdc438887710de21e443d8abf15b22c244318a5b162a214c3c890611a9620cc5008463017e1a2c0f68a570d2a120421785030dae306c31e85b91e122654060882704660bb431d879507fa06743ba482787ea0fe45bc870503621aac8ee8678885f10b4217882683db295c13a8b3110861c5c22882b3088a07b449b8b588d2b02fc6a585151af62b9412a8a5709021a54225842d1a9a209e031853d022e0aec5214695904e20ac3c1917502b608cc666448185320a6c182899481331bbc30f861d114a19fc0f381dd03c647941938f7b240e1a5438b848108fe024c04c80fc914b1bbc71989648d171dfc2ce8a8c8b4f1c542d38a9b1ef516a64e3883313a91526033806b23d63ca2203c1df1ccd0b1611485b485170f843b141f58b2a141a0d5c03504010466624871881df06ac3048acf0b2203bc04888a881df03bc0d58609159e35dc91985210b962944738811903ea3dd479481ab1aee27da0fac04100160b1208cc0670dd607d408c41ab8356117420380ef051606ac22e89f70c3a187c00486eb0a421c5c16b80930aa211fc33e428b83561174145840793ee03bc290923d1e5229447ba91ea851706ac22e80ef089e27dc371922f151e22b20d5d1071cae473488380ef035648f44fb4253a46a1d8a08cc0671b9204620d5c0ef0c3a187c0d591070b36094c14592190082002c00482c580660b144fb428b81de1bac16b42539cae175c7e38d2719561bac8ad41f58092011c45286d10952401a0e6ca0112fe365c4d441ab8356187c30e80ef1b92448490c8041001200cc162806e8357187c30e80ef0a4217546dd92451fee12a425081ab039a427c52990c6839b32744fb91450286321a0d5c7170dc6024c70681a7951e0112089cf31051503be29080ef0b9618242c885ad022629cc28684f30cc2123c07488a882274254077c1ab08ba073407781a713ee1484512845d08b2094c91b9051089e14842d485d70a92044c49b85a31ffe29cc72682290ec645647338f8d091e101c0fa81e8822714842da868b02262374030468b8a4216d44a78fe717c2003c8ac8e671f6607a22d4d2390b590af615882de84a7414429085d50b5e16b47f2868a8357288c0d3c1a708ba27dc15e85d704a6069c22c844f01de0734290923703563d6c3768b8114aa488c7d5811316be453a0d5c1cd17a2094c91b81a7057a395c2eb85b708ba1b240778f7f08b2113c2908a0f0b521bb45c08a551f56044c3af914f0ee61c5c0ec81ab09021a0a2d4c1a708ba0af42db825301de3dfc0e68bd1141e48dc2a490510a42486c3b1875b07ce103c20a8c4c857b069c22e89f70a4207342d69239034d094e0d385d501de414475c41a78b52069c4fb422989e610fc52a41a7839a14840d385b5126e2f4488385d5246e03bc7bf86c90ba6395c2db8e4d04520af40089157095a1d6c7ad876309e61dcc5078413081a399c51c82529c9b004c256914709e63d8215ec1cd0a42069c2da80ef220e174c2eb90e3227a165472641a78a42069c04885950aa5069e88385a3039a2f4407785d51efe395c2db8521129e3e9c38b8e390ebe3c3c15e8773034e283c777c2911191283e7b98a0f24a9)))) (q (q (ReplayFast.packedGroup 6 0x111c1a2893709e6122a145c6f5051601ba244d1db021e0092113c29b1b55079e4fb80178342026400b87670ebe2c7c1eb81e682c301040f640c5855623fa00bc0170912026406289b9044e256c5148b2509f61a1c50b40c5802e058411380c512363122113c0171992122404c81a1144a14b41138f8300c22312113c2ab03ca06fc0d78e9f044d031600b80c5151b25a448dca2903be2c947808a16818b03bc5068161002e0b9c24480990342246c034814b07ca1a1c4ae80c512aa1c6443887ad12b21c941ab8f931b82040c067817702e903164aa871910de21c45848b1503a225644af8d87114e247414e83570752031248dd2031189221618387630dda40dc43ac8750556304243ac8751891058600b81a102c2221488d48ff819e491a442c96510eb077c78041d18056009c6f588fc818b43c4167866b0cda02943be87790f4a1ee406284e482c3005c2038964802f02640d0848922b207444628017142621d483b401781320684244915903a2231400b816110ea256a435c7a10eea030427241618d0e256a00bc88501320684244915903a2231400b82a31236299200bc099034212248ac81d1118a23fc0778a0d0912074404c81a122b223140b08885151a1c644378a5b18160bbc0e780170cfe2a6c8aa88750eae257c38c886f14b60bbc05f8c0b005221ec3c888710f5a14544b4892f0e4a083443583ae95371a1c38c886f14b6302c43887ad161225a439287d912a92a3604c9159074e23fe47f891b90ea255a47fc68712ad2316004800b240122160d084890132456440a81d1110a256443ac85715ce21d48b4488592b21a1e42b916902120094343834090eb0424012416181de26c44c5830d0912267c15189cd0e4a404c0d0809922b246444e188f911760744506871910e221bc43d8b090f5a296c3c882ef05da02fc0e787d912ea45540b08513125e19fc10683af0eae21ae19b8177020605d20b0c1cf01de1c5c46e82b110ea25740b08a1a8fb30d5c5b5822d845a0cba0e8c0ef091227244fc89b903a20c344c941d181de283438c887110de21ec55f87ad14b61e444eb89a71212264c46587d90a2a367c39282a305de0bb44978dab018208340e8866b19b60cda3ecce8513251efe90d8bdd23d9122604c81a109120b9c3ec83dd05661bb45f981151e2646aa244c1a109120f843df8d030eae01723dfc48907c206843df848907c2068402e448981321d8c376886b09124784843877e891321ac296871501321d8c0d087bf022a47fc2448353052a06940d481ab12c921ae04c87630dda2eec4428a5716c621ac8f484511ced221604c87630dda03bc0d087bf022a16d452a82291236460a3dfc6ed22351d663b9875e8d6b267c2c189a484a72b643d686b483fb28343ac41a18132068437581fd04a51ad61ae8d088c3b26b44ce898715b6445a30ccf7f117624c44e7899f139a26c44c5835d143e0a8c186887110de3a5436587ad14b61acc35a83310f7e0bba0d0c09900d6068444281fd0c32019c91b8253248623fc4628f0d034207f404c92371352221430c924304a609cc0358067118a2a344ca908f13ee2af44b34619a46e27620fec1a10132186430e81fd13ed246e01a886c8c3b02642a4861980d602640d0891b0c3a2a3430c91490ece2a6c38c90b121fd2a6e03580670132068448d85270c3a0f8c8a088c5147a253c539861922921d9c4388b09135226ec4fb90b10cea32fc4bf461d8c3227fc04c806b0342246c546861922921d9c30e89950e320c344dd461d8342246c04c861922921d9c4d48725209a21bc52d88710f5a149c033806b13762654151830d05de02fc55a861d14aa040c7938d248c3b004430e4a8d8a4e15ec0fb857308d6488a48dc88501320e3c4ec41a187be026448d80ef240a3724442806700d6272c4ec89ef0a4e311c2c1875f118a09e43b98a390342221c4ca8b051a0e2a3438c8f27151f0c2c4bf4a8d88d6341a528c03504dd22160778099110a18644e5855914a21bac1294a51941a019c0358a39110e2c1438c830712ce094c4628273195d22b645689ba94870c344dc4a3993de280473589fe8bf317e46d64a0f861a255a468c20910e1221630c888511a21e3c4dd48858132246c468888503fb019c03586eb0d76328475581fd1dce40847bd9198910b1864442891b11a2026428a8255119e24344ff89a912ce283c8aa81c5194a409c4ca830d125e36da507c90d119e0fbc28a825500ce01ac87f8db7125e265418e8035236e4502497c86f14b621c4392830d074e0a8c60582ef0fd60304335866d0ef21f6c0e9491b9b921864035809911a221ac4b348d18c3227da442c0ef0c32272a436c9371e3121ae42b91e0865b0d641ff822b065920ce79e8e1b14be0d641ff427b84f619fa30ec52d087e253a30cc099071d10be377867e871f2dc4033806b23d5026604c861d0c3e01bc04c861d0c3e4864146c0091235079e3c7911a8233009c5fc40998c32079c4ec811901320a342178dc90c3203bc0f383d507de283412a85f30a2a27bc1c785bb10661c641838d0f1ef628944bf89a9176e350c5ce8887107221044368d4a90671a5438f89a8871f026408c8c8f03ce2802146c61903ce276421780991b92186407781e70232323c1ea8a0d0dd617cc435851507de095450085bb13521c7c34a8719132a) (ReplayFast.packedGroup 6 0x2340f380ef141a0ee414687f5092612044af47f587a60312249c515029616ec1f78fc1110e2204445883910822c1440388531092368c0e88719090225644aa82c31a8645ec4b488391a5e43ac673866d06be1dd428287c722fd12061e98e7b03be28a438a8f0f1bfe10fc64d43b99236258a105c2e704162fca19ac0ef141a005c0b081e7011a0cd424980990772276c4eb8481110e2c147538719060e36144af91ed15ce16b44a591c8877303bc506801702c2079c046833509261fd47bf893f14820c1c04c80ef153625a450d83b9247d2a6e28a85bb1cd615b444384471072368c0518ea7239a3b6433886cf239247b426f91229483283438c8e5d10e124fe28a8f7f0b7602640d080ef134e3dcc4c989f91212232c4a0872d06ce15b44438307088e20e44b28da3006a028c30e8f2d0dda47b4146893f0306122c635846d15b91fd67bf809901de231c482893d13aa26944c889f113da0d9c18389631436366c1dccae71d4e1c548d684d31ae90d9e35682a30a2a1c646d586cb10e221bc335866d06ce0d9456c8a5b162a2f3c2e1886b0772370a249cf7f092616ec7e088871072210458287191042310c0d080990fea187447fc6ed051920864c6830b12ed1fd662183070b7614546fc8da3088e028c0778183006a31ac05f856508c628d424591ed127d18763df805c892726944c889f112f60d8c18587f4866b02340f3809902c203bc00b8a0d03422ff4376833506fa0ab40fe828c866b0cd44ea898d13b625dc9208e6a866b02641e690cb034203bc19a84931042265c4c0828d0616045438c916910e2252c8e48abf211618746fc48218b7614542b6844710420454146c00d051920868b48671239a4722249c1a101320cf44c8886712f6045418591a322d21c642db8a40866b3dcc4f689f90b761c743968887160a3f7c38c42278616089a046c017011a0cae48d896a84170f4c159811503fa46ac0f28c18811b079c00b89dd0132058450289f301de28340d08999011a0cac7bf89ad13f623fc2db85b90b7a208436986ed11e644a4105830712d6286c6cd87152001082e0a582a30a2a245446b894d0e3236ac438886f0cd619b43d687a314b62c54435820b0d621a4c24984df0b621c54296852f020621a419a81bf06aa0c8416e4821813205840d0882091ff03bc5068017013205840f389dd011a27ec0d088210dda44a447f830712d6286c6cd8ae70e2a46b426985f1200123fe38c8871157e2e4c2238a1b12d521ae3cc87950efa21ac060884c90431d8c1eb805c865702640d08bfd06fa0ab437681fd11e502364cc8515140a27cc48a88d7129a0fbc4c1830b05361c64438886f157e2c243d68a5b162a45ec2fc88ff1efe26b484b866b0cda20842dc835f01820294046832b21f50d7e3ba877d0f2a1f0c105835f125f041419a48218e3221c455f917b10f2214c67e8821172523fe4cc80ef13060c2c38c8871157e02640d083cd17fa432c37688f3022a27ec8b485b7129647245c9908b0c3b111c15c8cc706a5079e0b080ef002e28340f380ef123625720f3c0ef139e27340d081e70c3a1a2e03492028c3b03bc4e789cd034246444e4861d0b6e3a9c26f91ed0642361230ec6ad0e3a1cb44438b050e320c1c6c2895d1436169e7228d9a83cf1ab44ba90b31b2e1f4c4cf41618c3a079c0778a0d0342169c38c830702c21a2c4fb8d851f0628920b0ca0d0e320c1c4fb868b0556361446280c502c123161f28f0b001246ca345d0ff0e311a1e03783e50189169e2d3861d002e03bc345463b944a19d40df8f828c3b005c0f381a101321dcc58f875f1e160f941464619855648fa218cb1f08621d7a2d3c1e7002e02641ee87588913267c809861883fb04541f0834c83cf03bc00b8a0d03ce272c4dd899515b628e20f3c0170ee603bc50680990ebe079c0fe84890b4e234c4a48a05137a265c6ad89aa8b4f169c07783a50c32145430e89bf131226744ad8db10b7625cc791856c8c3b169c0d083e701de0e9430c8f7f0c3a18ec38c830714260c345078d85143638ec7d5463b90e221bc56c8b090f5a296c735899912d60c341518c0b006a073c3ec8edf0646260a30ec9ad130e2b6c73545a7918e24f44f989a51322356c4db44898c3a27ec4c988cb137225046ad41e7802e1dcc04c8b1f034246844624017802e3fc40f3443187ca46420f3c0170862079a15bc2b5056e0192218c099034210c44fb8967063a00d4664917700c910c637a913f00dd0d16120822483cf005c4ff801701de28340f389d913961454467890d135226ec4ca904d0e4a0a8c1868dab1b6e19ac336887110de21ec4978abf0f5a296c3c88055041a21346cf8337018231f408241e7802e276400b81e7055a0e244fb896704bf07147a041e7802e26ec00b8a13013203bc506871910ee21bc52d81e70b4e27bc58a81d110e22afc572851510f61e4443187a3161206844bf899512ce45ec2fc829b051613641a28489074a387c1198687050a096412f863b06aa2e4c22384310d261aac3a2867903861dfa343c9450e3221e4429887710c621c45848a4519fe13845798ccd033a1abc38283fd0c8512263b184f7091216dc3bf8b93210e111c89d4489950e12242d8434589b20a6c4b3894515ca026436986d90ec629143d283a50fba387c11981d3199a00d40c98b931d9e)) (q (ReplayFast.packedGroup 6 0xf8408a81fd129627e20fec3e1022a0cac0fe894b13250cae00b83e1022a1da44a589b883fb287c4388ad9022a005c3048c81179e0d542db81fd0e2a16ba0f3c0170c120cac0f38c93056e0cee2c68fd483cf018c195833b140203bc88e89dd139e005c30492130eb61d7c479911922520f840f3433b802e182422191430886225c031806f002e18243af85cf230213dc7a9833b1705110e44b80170b9e018c30492130fea00245c18e110b6212c42214897802e18243af85cf02d63d9c25888968feb484c03191a11a06446a195c0170eca280400b80630c121fd41958a398a4e2922195c0170eca03bc4e787690c12277488e832b03cd253e592896a83cf14544d68f7f140a245446b894d137e26648ac830d05460e9c4798db71b56052c438886f10f619ac3368abf16121eb452d8b150f222ddc7118d9f01821f640f387750f5e02a468f47f5802e1d9403187f50eae1bb4479811513f6252e00b86090eca45a475391f30b691fd603180170c121d8c1f0805c83ef005c304918104fe1d7a031c0170c12018c3fa865303ed1fd61f1875e8ca73ef464941f780c6005c30487f50ca61c9c07781f7115a0f543af4653802e182403187f503ee194c50047f58dde1d6a329c0170c124604377914283ef018c00b86091edd07b629380170c1216bc16286530ae1018e0f680171bbe07b400b87650ed2018c3fa894b13fe1ab429380170c12443c925857b02060b140fb494b8a4e01ac00b86091f3a488c6ee48e39f6e25c23faca010a4e005c3048a4880c7005c3b487650c1248140f683df21962804623827d04e6149c4ca87f5055a30dc1c2909b11ba018a3fac9bb12fe41841b6888718be2de40d881ab12cd0e3e29380170c1242220f6c0170eca1da41c787f511c607b40778a0113fe24fe35689cb13b215fc0e641ed802e18248a0827d07c607b2471c0170c121fd48a0827d07c60e3c3b287691d6207b41838a0113b203bc4e58db710e22b6483047f5871e03bc00b87650ed21fd4456c9d9139615fc88748499ab626f23fac38f13b203bc00b8769071e272c2bf87f513ee22b4509871910e22b648308848915b2d8c7bd81bf2031212600b8765071e28023fac3df002e18243b1438f802e18241c7478f939215fc4eb478193263dcc7bf89fb0eb31c1c52186ca8e0f269c1ae89b88cbb060c88a461f8c3e301a2f8c00914aa253c00488e30959068637e8642813301a429384790e0e126466140178132005c2938d07002e11bc0d0440f99b23e3c62341a18132068400b85270452034467b42b78a4e05bc0b582c5156908a600491c681cb16d411480d115a9005e00b8099056e19743748de50eb603941e98772839b43fc0e640e58132005c07282b70cba1d6437481a10eb63794209840f0be2129c0778a0d0f0244c43fc86a90d5601e403d8bb303fe361462181cc8f0327dc2f8c01701ca197425386e90be11d667c78de48cbb03bc15b80e5002e068404c865d0f020d1c3ac89d9141a272c28a89ef1402412c4d4806f0e3e1e3c4388719060e259c45a8a590e62221c41c80cf030614ec0518c6a8f1f1c7c72e47598132068400b8781068e0adc3ac83e500dd1e0600b81a101321e043c789d901de283400b80e5056e19743fa8780900f0be485d8e3e8feb02640d0878f01de272c4f78a011352265438f8db112fe39744388719060e22d44b3478f9e521b8c91d478181de0adc0728a0d115a005c15b80990dc63b5a32ec9f7056e005c0d080991e521b8c926804483d306a40f442b7802e0adc32e86bb0ff1197632e89f68d83300c7a9465d802e0adc37480e5094e17c689883b98d5201ec33f42b7856e005c04c81a107720d1c4ec43b981de0adc07289a1002e28344c683b90f1e26cc186871910e22c248b88d1712ee167e0d8917289271b8c33f43b993ae0ade00b809901ca03bc50681a1056e2f4c1a383b922e2345c0d88481937626a487f897f14d21c621dcc017056e02640d089f7068f3ca4371832d87ca011215bc017013203940778a0d03420adc371832d0f1e1aec8b88d170ce2299450981b1088e114422d871900de21c455f8b0913962e4c2db8c8702720d5429782cd00c206e44aa432d802e37bc15bc0e5002e068415b919313ed0ade07280170342464c00b832d01320adc64781a101ca0f9c69e834709423eb41d28993191e26e41868db710de296c33f81cf1c3e308c17689710532329c7e8852f0b3e452c3a290fd05c50cb600b8c8f01ca03bc506832d13950d1e7b3859f0b690cb6077898b133e0a8c4d8830d0e3221bc52d8b5a856f02643b141e785460bbc060878110d61f14082832c81eb0b9c1ee8de5239e2fca072c0e5002e026407a86e917f903d607a83e10132068400b808d00dd058654285f081eb039404c8017034202345a440e58132005c07a80e51a061d5c54486c081eb026400b80e50ec61aec67286a321a2321a072c099002e06844fb808d9e521b8c1f0875b008a129c8f89131068d005e0b080ef002e068404c808d03ce0f4c3b186f509f613c44ec8a0d13961454500905913ee111c243848b056e03d407282fe83cf023400b80ef1396283450089ef13ee079c4ff8a0d1cd6221c5828719060e29444b341e783ce0cd638c820b951e26520f3c87115b228e2046c0170342058419a80990cba3d6c376820b1efe) (q (ReplayFast.packedGroup 6 0x1c7c15183a716ee094c3fe41fd802e1d9403189a883cf377400b41698d1228044ca89bb02d20a8c4d4416993960c34146887b0f2221bc52d88710f5a26a438f835d074e376c6058b771d2a0cbc198819b010e095a04cc8711b6d023600b86091472007c00b87690eca03bc03186091e520e94371808d013226344c48987131605a44388ad9041239d453289570d562b9c4c941698ed236dc2a484b8813303bc00b801f0ed21d9403186091e520e9404686e3013226744d88169060e41d4794854923d6254c0b2859715f505a64d98db710de296c0f34099802e182479483a501de0c3404c870b0e220a8c14d82a714ca267c4598929134215fc6db8e7d10e23a5455f8ad906561e643d980a90a7a111c4ac8a1b134d026618680170c123ca41d286e3013205a44d082090ffa079e5aa8c2282d30c3400b86091e520e943718db710de296c46a4099861a005c3048f29074a1b8c077899f0412124c3fe8eca811b1b8c4cc89dd137e273c4d6830d054636dc4378a5b16aa388a031c0170c123724046911300dd007e00b8609013205a4031801f19b21d6a00fc01f013207f4031401f8132018c90989d903ce02640b4806305161c9c7bf9213002e182489b8b8d0e4e03bc4678945139624344d489950afe406c1b3830713ee259c6c28fbf22d63e0c05780b5227a007a145c169002e182404c80632426079c3ad84f109f626ec4d4835d1902221c58289670e6607e2031c09900c6005c304828b0a4e324c15b82288517079c0b4809900c6005c14589db088626ac30f8e31132e03bc4e6857f1292234c424428b8516018c04c832c8517018c04c828b081e005c19d8406881f005c30491370c3e017a203c0151c6226ca19dc0ef002e018c19d860901321d7c0f38169080e38c48f544078afe1c9c7bf805f133a24b447a88b713121e041b38307142641d450d8d8523da3eaa19dd1911c6226c2145c09900c60a2c196c0170c120cb2129c0170c12094a196c6f50eb50a2e0f381690132018c00b86090ebe0e9414588bf126a00544d0861f02ca0d744c68c81061a356c443888d0af61e2c3c8866312be275c6118c011f9e073c14181c303550a2e03181e701de02640b4832d002e18243af83ef0c6215fc19d861f1e163d9414585f1060e1c54462433b8afe0fbc31884b905150cb600b86090eb61d7c1f7872701de4644218848902d605bc0b2857b21ee198c4ae803522ae174407f80f9064600820b4c099002e46840b4833b192505a60b4809900c6468422181fda42627fa0b4c06303ce02640b480170c1207f477689ba83fb03bc00b8609234205a4037838f03fa0cb21c7c3dd0ebd0cb64e58a1d051b36dc4ec41fd802e18244388ad9179e16dc3ad80170c1213c40f6c5970cbd05a68d09213051902660fe8063065a07b429380170ed2182404c8e350452377c207409983da149c00b87690c12026411481691bb90cb60fe80170c12018c29381ed022a08a4237838e83fb079c0fe832d13b6101c4ff4443801a00240058854880f005c07789cd0ed226f44d588d3129215fc6ad8a8d132d0cb60fe80170ed2079c031832d134226cc1ae86ad1902221c3c589d9002e1da44d98443060e0c3c1868977131a257c7728407006a46f2221c0170ed226cc4d0860912be246c30e9159131a1d5c00a82a30f520614221432d802e1da419689bb00c6079c07781fd065a12c400b8769136215fc28a856d0e0e017c3768b2512b51c1e18383e510e915b618380170ed21ab407789b10e4e3dfc3048a13131241d43ac8a1b1d4e361422391ed18e615b2258c0ef002e1da44d8857f0d5a22dc47a899d125a1c9c7bf8db70d960d9c4388fb713122b6448985b70e0e26ec00b876909621c7402f47078e4e3dfc35687070d9512c63b483e51dca256a196c1fd002e1da407781e70e4e018c2588307065a22b449f82ab13ee1a2e6cd8966865b1a2c19644b180c6079c0fe832d0d5a1c9c7bf80170ed212c42bf8db70d9621c41ae836d11c62b6448985b7134e26a438ec069002e18248ac8a25055633247c181bf23de1b02258c0ef0d16272a196c0170c1203bc2588307065a1da439386f5115a24fc78a82ab14c10cb63b484b9110a1d5c19644b9861a0c1c7158a13141e264c0c280350b2e286c6c280ff0202114404744b18d5a005c3b486090c6203bc145857f133e464473a8185110e1e2c4e5895d0f7e246c3ab898b05461ea4221cb77020602fc0ba428b8d5a1c9c7bf86cb0e3239f41aa837106ba0db4438887710de267c45988f1125220547aa88e3157e2b644318b1502960cac3cc87950f660a2c2728959134e071422190271159110e05f8b1b1436261c22380c1015214f2145c6ad1c361e8436c84b90e0907f614581fd13fd0cae35b8db483fb0a2c0fe89d901de15fc4e541fd8516005c3b489bb051607f4187830d132a0acc4fb897f247e259a0fec06303fa01a40f3871910e22b645e785b71f423e14356871d0d960db400b86092182212c145835513ee25fc4b381bf1e810a2e031868b03fb005c03186090516005c07781e700c6182414683e1022a07f42bd818520b647cc2da872706563a9c4eb432b8e4e15fc75389c883fb018c0f3828d0e4e005c30483e1022a07f41598b2317420d4c8d5835523e606a48b48eb11ee60c1c365871d13f107f60f38063051a) (ReplayFast.packedGroup 6 0x8a40038c2d0baa2bd429085ad003e08244fb8bd102263d1441b8895160a3ee200fc0170ee2175400b8591212a354c53984c5089e414409b809100d201ac744922d067e46ea003c0f5003e17cc00b80070c0a181c3058d770f9e282450289cf13ba447441b88951082352c4528a00800f03d42f9801703fa001c5048a05133227cc4e788370b0622545828719060e0c2c4b58983247e286c6c282b108a221a2003c1fd01ea007c2f98017000e266c4c889971316265441b858303ee2254314898d10820a2a003c257000e0e4c19681f7141a0be2196c967038a0c7c3fb82dd1b0a024c44f884285f317cc00b81f70c5241f4196871910de2ae458a883705f10cb61838d851b7a0e4c50d85110fee215c6cd8cd50e2a3fda003c007141a07dc4f782b78b06272a003c2570be6001c4ff8c690669001e2f981f7000e27344c089db061636dc4378b15056d001e3908837112a226441c8841160a214c38c90b3061620840e888ab12f614546918e0701820ba43898ce70cda1dd4003916684af005c501896d04ae0c7c8b14257802e07dc4ef89d11f1236dc4378b1504ad0be64e682b78be6005c0fb862913b60a2e83e8e6284af005c79b85f303ee18a468a89df20fa32a20fbc01703ed094e68a85f913bd05460a8814f05dd07f665b80f593f603d40fe89f681eb007c10485cf0ed62cbc30285f3045227e44e489d71fbe03d441b4229802e27f2104c76b0b9e23ea0fec1fd0be6005c4b289fd13f220dc44a80350412185c239858f237d082642089c913da160c31491e720fa318a0fec5d50a4217cc00b89fd13f220dc44a8b0502263ee430d84730b0e3f6c6ac8aa91aa6113c48741139cb63f7a02fcc270e1217e200fc05f003e28042f98017132a280c4dd91af061a225458281130c0a35dc0b4c9d91b6e272a089c0170ee227bc7988cf11395017e4fb801f803e17cc00b805f14123d444cc89bf20e60c3444a8b0502d218144ee8db7022505a618689f319e2044e4e785210e32018e2bd8b9880bf007c089806302d21814303860b002e3e042f981fd0ad22254420805f0412262c4c6857f114a47ea02fcb05136626c402f895b1b6e077401a8307167e284a104c8930f5a2254582878b18be0ecc1868719045215fc00a895f1342077401a82a318461f64104897684530c3444987ad112a1e2c62f9191133e25740ee82a3184600d43ec897504130714191820283fb005c7c089d111b624644cd8d01140e27044d78f3713be3bcc18682a30e3236ac12a886f0cda19ac52d82ed05de074c0608b7282d3005c7c080630be61dc48aa8a1302d215a444a8b050e3228340fbc61708e63bea0b4ca1314ca27444cd8d01138227d44d7898519e221c44378b090f5a296c0b441e7936615fc4d841698fb20bb2089c01f00c6005c68187710ca2192c32686470c0a181c3058a310be6284c0898169112a20dc83989cd132e26f44ed844312d21c245f5857f1b6e1b4c4378b9b1ba505a65098113160a05a44c58db7131905a6582878b03ce36dc4d9801512be05a44bb41e7936246444ba895d02d30ecc82e80350d2e124405f8cd501f229dc2d941138be6005c79b8d1513be25b438c886f162a158423181f880c7005c2908f310baa1dc43258f051e22117c6a0810f0681007e4fd801f0be6005c031860513fa27e44dc89931392275c41b830d01eb22545828db680c7005c0318cef229a27b44dc8993139222541868e9a81df05e43808b6e80c7005c3b885f32152018c3a1838913f227f44f689c91fbe35a441b4063802e16743bf802d048a0d446b3834f1e3e0fac64f8628803f007c4fd80171e22018c325877080c7175469b401f803e27ec2e5806318ae02362c990e480c7182c30385cb0a42005c782864b19aa35044548baf089e116478f8e890de61d14122824f069641a47eb401f93f6005c3b88112802f007c00b8609011a248c00f808d01de005c3048bef00c603d40fb81e703fa05a448f8e3100dd07f6493840e83ef005c30485271926194c114816f1bb9079e07a806307de005c3048bef01de05a4493861f00dd018e03180f5802e18248c081f70dc61d7c03780170b9e46043f38f66811b007c04684a701ea005c0fe876903ce08244dd41fd802e18242938b0683cf007c04680f5002e1da40f3820900d601a46f283e713522764129829d03fa25fa129c0ef1396007c04680f51352005c3b4806b00d21ba46f283e7074a094c87f81fd83fa27da129c8d11b6d082603580690dd201720f3c0170eca1da403580f500d237941f381e7140107f607a80170c121ba46f28fad1f62129c0348a250ff244c431d852f0cde3f3c36041e78dd2253a07ac4a70dd2005c30487fb1f063b442da90db2211023600f808d03ce005c30481fd0ed203d44dd41e7802e1824104852703ce035c11440f5802e182400f808d0eca03d43b482530516005c304820903fa03bc4e5806f13b214542bf82f910e20adc56c829d1cea25fc355825713ed0be66db868721fd0ade4a288cf0e3e21c456c87eb1cea0be41958e8d0d561e644fb87d504ae0664240428b802e18243b281fd1401095e512852d0a5e44cc339425383fa26a2104c6eb228107f679483e3068d03d600b86091b9203d2046c01f011a265400b8769137603bc00b87690eca018c0b481e7017e149c1868a0103fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x160431f46f5839600942f2838d0e851b0e35d86c18e7e19c42688b5c87cb0f9400446b38e86179464c468780d60faa32fc2ad0a521c5a329c2ad07121d043a18a9f004a1b1c09d8fc5037e2bf2328ca030c9f005c4f2464d8b861acc5f8429584960a52324c0250d8e1aec1c68c64845308a40e5406f861e08da020c5f7107900ce276863e8013002c006800900660104341806e84530ddc114463b87660c2414d80da8c4f1e2c40d84028c3f177c2a8461d8b22177c50a4609808e08646a445f98b2622a228dc51b0cd61faa2eec5dd18a517c61868cf08b3b27442dd8a088adf15bc0b891e48adb28a423b81df18562c9451e91e9056a2d7c5ba91c28a9300b40a384d10876421402644ff8a46115c2aa802d0ced132e838885a898b24e400b8950897317dc258c99b002e263a249c9c1002e26d2244c20d065d12067f1899888c317dc5908a9d1a95112e68a80170829110e4c48e53133110761a8834b02d6372a20ccd0112163ff220ac0c91389103e4858c22881313440264367952224ac1a6433f886a3ff43a7433b8e42279a17cc9b50766263a15ec2b9223d08a63a186c302b1084e0e3804c83971d0439f838b02b103b633687ea81b70db46a840d999de4532030c17106c101163c1882b0a2a33ac2b08bf9000a112a018d18922f9005601a832508ca00c42bd85950b1e165c00a4031891e44b42368ee0802b00bc00a8035064a1194022804102de060c07b80a302d605cc1eb80ed03be0e9406c8031028a11b433e886d09163bec36985b1088e30cc61d8213157e036c4ba8213157e01843a98895160a1c6418590b321de14f2030c9d11a2a14f2022c20504060a440e54015802a0f5c8f54015a312037c01a832508ca005402283cb00c100568c480df006a0824076832508ca2164114848b088e116c0268031040a10240308a9f0796027c4798867002a3bcc2dd8df90bee3a3a018c041012e00c2114c0df064a00d433d8349040a0f2c148806081bf2c9451483d10691018601a8209064a119401783ed030605bc0b9816b01ee028c03080ad009a07f406f421390e2224c3a9821281bf116c33891d31a4e13542d88c3301be21c4449856904273e2438c40ed806a0c94232802f0826105410288c9008244b40b783d70b2e165407b876d01da072c0fe8097229608262368451091507f60268025187903b602380d98042025474b4097864a02b4104402f81b2165419f82f9067601340178367163600d419284650b2e025c15880af041200241f38c6b0a1211c4203886d09a603b410281fd06aa0df4205841d00f6084c35284ff1efe17cc3ae89fb04523de45a68568842700d41b3832508ca025c057820900120f9c06c8597067e16542c786ed0dca08a463c89fa83fb0c9404b80af057903b620c82de812f0be419d804d06ce0c9401a8f2d01da286c04b846d105d03b622d844d105d025e17c833b009a0d9c19280351e5a11940178a1b105e025c0fe80d901da028c17c833b009a00d41b3848b099e14042ca8597143621b419f832508ca025c71c84430a5a19f434186d304260b6c0f8842108560f5c3b6421381b215ec2ca833f0b2e0cec1b38325006a3cb42c788c90f560b74141822306aa3dcc382886110be20e456c80db0426273a19fc2f9067601341b38325006a3cb4232833f081e02bc706846d089a122a221c715088910c63b383d70849103e1c9802f064a00d43278c6b22560ac40c180971c190cfe1c984cd099e1d1204bc44d001a11a404b42f9805e0c9405a818918d507561558d9a81b300bc01a865705f246fc0178dd9006a0c9407e80af05f2060c0ea803308da003411880d885f30d9c17c803508e2123c284833e86cf00d419289f70c3245aa0eac1b703aa002a1b0c627002e18b219fc04d0677070477742fb89aa17aa17cc325016a0a2e0c48c4c81bf2afc4e280db81920cd429d40c98a2a274a017c02f064a00d406480cf01b345ac4fb402f81920c9401a833b019200bc1928035017202bc05a80db0516023c06f848d08d211ac1b080d9051e4712145c013036e3614324800b051611bc23040df811e1134769804d05220bea064c02f064a00d423280c906c211c417c848f015e13c45928b1d01b1032619280351e5a00bc064816f03060184626846d016a123c24684cb1da6449c026402f864a00d406f833f1e5a0f9c01780690862110c769402f806a0c9419f846506ce037c071858f0b2e0d84238802f1da6120420782e489033b4c56280d90562193c3b6842a805f0cfc01a802f080d11960ee878888870324030846d1e5e14b44f1443181be0cfc19280351e5a038c172832d06c203240b78061084211b4207c1f10d05101e23880978a12122a017c0df067e0f9c19280351e5a165422684d1005e026c04b888f0b66278a1f3c3e71f7d0d9e06f8325002e0d9c1728ed313c60f9e22d8a1a86cf07141a3c01713c5084e4a18212867f00d419280df067727dc7c5916a866b250c4f442fb865a081421082fb03dd0cb60358067051e0814021842085f30c9401a8c4d091e12340c484cb1da63c74026428b805e03640db81d70405095e00880d884530c948b189fc841303240fec18318d507de0e987db0fbe1de402c851b0bea11942b041378f1608da089c7550eae05d207acd270cee071c0df8223098e013200fc9fb13f2) (ReplayFast.packedGroup 6 0xdb41a7834d1362087c38a809f0b660a4c0a084268fa7005c4e8897523ae0db43e989b0948f417c77887fa94231aac254869d05760d4c1a883a523b120d6693810f0d7e20d2077cb490d761214693810f0d7e1af44f980ef139e20d62908e570b6612a41bcc2bb0e2d03be4a68915002e28244c188d70be6047c2c18a11148e2664185871910e221bc43c887b16122ae452d88530f22399459385b70b720de41d9836917d62cac66680ef14890de64a688d70652047c4df883504720de241ac98313320c2c14d82d1014620d2593c29b0c7e18f40a8850315e60da42764a47821e28441aa88b30be6291a508c5f3021e28445938999148f3bdc1598849137e3e0c57091b1061e27742db81451b1a2cbc05f84470142291a593c583129a245400b8a0911ae047c14d830b164e1c644df887110de21e45848ab914b6214c1678e65014620d42db863f0c7a054428184ec9093043c15988fb001230d41ed814706a61a744178baf10912c9e1878cf110f61e444378a5b157221c458483b305362de47328e1f16561004119819502f233fa508d05f1166088477881731d3a1aa44df84f5061e33c485380431ee221c44cc81b121e912165a48d27021e005c35f86bd0d761aac84888c505762c9c82f88b304420e941aa8e9d028e050c09f85af0b62149c2538699214e2d345088999137e273c4ee8f4f061a363405f8b3f09092d36693810f164e22cc0a380170d761af474e876f027e462a242ca1101f603dc242867d140128465068a111f1227d438c859d1789284638d91d7073a28443654b3f860e0c9c0dc81af039e07ec07c86750af6165c223871910e221bc52d8b3f133247e45044b3f95b22afc63a8f48964f349c08788c505761afc35d88c9167e383401681450a5e2c9a5a4cd27021e1afc35e8d95169a22cc34e8b490b6a23142978e0c9693349c08786bd1b2a22cc1568277186a2d240044b4d96d243525a4c2ad1f061c5a59fc8c91f06129c2da813b022e013424b8e0c966f14542bf8aee9663170c43d8791160a43243d08d211d412cbe2bf851517b636da15dc2b90575209622892248607063c18147e78fce002229dc7110b0614ea380c4d5084a108c0a0824b0099136e2c08d4b182a1c0431e8d4d02fa136c41287c68d2b16044378695157209a241ac1891c7904de09b8e1e86ef20d41c58377183e1cfa41ac7430bd23262019c5f7106a2afc41c8ab915de213c6148c2704d200ca596cb2d05992c8e0b991ea897302e46a2439d932212e44c642db8286093416d839c963726f439089c0960f2604390898495f7241c4f44adb9d06307c3638e3695ab0cec4f546eb801203442bb46e98dd21bac00444b5824626920cdc19b09692b4e2f18a7495a326d41d689a2958b258c590895e957b02847064ab5935e0a744c243fb9d9a279a1e9c75f07ae0022124cb57163a257a0f5c01712c1032e22b867680cb07ac1838c43189225544b0801707a635844ac82b312ce414c57583fb05fa002406581e500ca25920f5c95518920c1c62182490ed225b4091895907a60acc0c78a7b06fe3a741c08aeb07f60bf406581eb02362ad41598e811fe52ad67e7850b0c0e0c0e2cb866083d70d4c0d4827503d646ac18180091dd611d253dc2b3084229ec11f834a94f70acc53d82fc8493063c4aa83d3085210941e98249052636a455a875d12d92ad61e9812312b20acc829896687a70f4c1e38a9d92da2a6e0918958951f063c2cb8668951b2564739896895130c8c85a4a87802e466a17dc74305f61d021a3c34713f92a164bb89790bee005c4c24a7da32a3b02534cbcd0a55298605a8a7c94ab14c446e4a51855e29061588e0c947b29041cc839b004a28f2520c7651471194e05a8652947b05647024653862e0b7a2f5c0170eca17aa07ac6530d762e8c54f883b028e03d251cc7410e861b1c0ac4a318166383230ac6c722dd184e3098614945b14c452b4a1d89fa0d824a9c21305b910ae212842b04e20a4a30ac615001106b67368277035a0aee15d8e0c929f05c4004494b863a3bfa4a1ce1309ee1a8a007c013001e452c339493f801e2e1470e84fb0ded24ae29587168d0f01a43434927855a0d42491c6a309ee1a9a340c6e50d01247e2948527121f1a8c35484c9095514ae29585291c19242e0b9800891f70f646e743e980d201ac1f448f386a20d2c0b583ea91c7188c00448d587060d2a468c5fd1ae123267388a871c1923162968ad09167088487948ad9dbe019c8db48a58a4a148c5168e0c84cb184413241e383c6282c33f489788ee223e2b8860d0adf15d42b78570911b178476e416382c61982442d1f523c921d63968a0890db22f4397486982e2397a433c3cb0695217e37286e70011216e1e5800890ab19fc61586f6909714bc424c52d1c1920f661f874c8d371a6c33f482f821216ca40ace9d0796109a3fcc18f0b2e37623fbc76b14ea10923fac06b00d21f9e372805c8fb31da471647bf847e0a4a3d5cab305951ea64d082a313191e062c88a148eb302e42ccc5930c3d09be1918035038a48fc6c2826f0cea0ac422891e8832300d45f480d30b32059c0c84349964a15b40ef8a29069205bc18084771e1d1cce00b87330d461a845d9804b172d1cce00b86bd0d7e2e5c5d986a88e3b395c6dc4707804e00a475488ec84d31d3413487508e03)) (q (ReplayFast.packedGroup 6 0x43629690b88167025c00b86bb008a0d0c69386ab0e5e1cb41aa85b70166478c70640b3821a0ac4059813d0291169e7148d850b4e255a27dc0170d7604d402283430e3221c44378ad9157213ec4c8892511da22bc6ce8d791b4e35c227dc6ab002e1aec09a804506861c644388ad910de296c55c80971a4e0a8c1dd87ab08ce0f0c6588aff191a009c18884fb118e24f44e387a1100d13ee6d788bb126223420e6c017012e1aec09a80450d7e28244f989ad133207344e78583140213ec3d58f4f090b149c24244fb861a25ac01789be890b121425490b908ee41fc8409208890b2fb446e8a408623117484f4097812e073635f8e57090a349a0d0d2110fcd025e0e680170d7604d402283431a4e047c3558097130a260c4bd897111d225d445589211ac23a8c2dd85831b5e22044458ab910a635e46d38d9d0f42201401a831112de356c23384ed03410c4618382e703be0c4490883ef1dbd025e00b81350d7607340228343012e28244f989cf1f36160c2d48a29164a484427d80091452118c0ef831d0692277423083a5129516a64d68a0906863fb44cc830b0e3221bc55c8a5b0e9e308c2cdc6d316a9025e00b81350d761db40e680450686349c3558097206226bc4cf89a50d6a2d946d7899d061625640c4859b130d025e0e68017026a358404b857b141a00d458e84730dca46fa04bc1cd002e1aec09a8d610d5601141a190e11116214c4408ab90eda349c6cb830706160c3c2d481890b36266c18581890b3626447f18d7919e6025a2d4c9890a3b2c940ef8035185622b204bcda7061e0c2c183811f0312166c47687f5006a13b4232851d00120e7404b80d11ebd166e06f81df1e6a252c3f341cd802e1aec09a80450d7e349c2cd83430d5626a44e58a01140624344a2901113de25fc8a98ea30b0636c44438881039a265441c8841157206246978d791b3a369c01a8bf91a4627642c786448b37395c242c0b71d71056e3ff8eb51c1904d60ad8134884f0504290889111ba383209ac427060e04d400586bb008a349c35589a9139628044ec85150afe259c45a897f039a0b540c68887107221042cb8dd9189a02fc05185650a7a118c2238506826b1afc7e78d270a4e410c30281350b5e12a4241c10d1c19109e00586bf1f9e349c4e58427110e2c146db89d90a4e410c30281350b5e12a40868842884f005c00586bb140201144d483430d561cbc73a8a591376259c18f88b487730aac3294343a33a239c4d641a79892407c365413580161afc7e78045002e349c35d85270c0a16bc09a8b6d034e1dba19ec1b92011069e29386050b5e005c46e8d930b1a15c433084831efa0c940c0ca030143256409189548017028400584a70d32069c005869901421afc7e78d270302182c33f81a30cea19f410ec47d08fe1982005c0a10d7e011410e83b901421b9489a800a843b0874904415ba206349a050cd770141050629084a908ae1c72050c6bf1f9e05047068e7120f612a405041418d7e3f3c29790251a4e04342d98699008a04347e7852f0b5e182c30285f30012005c2978cc90e2e479471982b108c63eec7cb8c4301df14542bf8b511b6d02868fb9208808b12142f98b491a4e043c00b86bf008a18147e7860b0c0e002410f80ef0b4a12a434c82bb156223ec79d80430282277c7c4815b1c1a028405f8d8d0bf227420adcf71037225b20a0c485008a182c3038d27021e1afc7e7800901de12a415d821f0d322ac402186bd035a3a7479d88fb0b4a18145a486bb0be628444c18a19028202847068f71037225aa0a0c9dd017e36342fc89ce81df291c7bd85b2808b20d407780170d761db45a484850be61afc69386bd0d560504022815b23ae0a4c79b8887160a1c64501896d1f123804814415b802e17cc08786ab06aa22cc0ad833d1f121c6c3a8889315b22fc475190df09010cf62f9810f002e1aac77b8849205246c438d87510b6e2d3a0adc10f06aa22cc00b811f0d56056c77b884915c246c450685b70e3221c456c8bf1130a0db44e0415b86aa22cc00b86ab02b605cc19e91b10c5a00242938af703590cf60b983550be6005c2db834304ee0024570833c8687166c2db85f3002e0aec1a1833d0d5209fc83f415b86aa17cc00b86ab069e0d3410f869d0e2a0aec2d9907f0b6e0cf2022c6bd1a4e1afc5a484850be61aec00b876d01de20d40a0810f023e1aac1d2804506aa0d3c1a6869d0e2a0acc15d85b30b6e056c19e821f20fd0cf6506871910e221bc43c8abf15b22c544298bf1130a27d44cd89df04a60db426d415b860e1c0450940458d7a349c35f8b49090a17cc35d80170eda03bc41a81410d560a4c443888111162c1455c8853008a26144bd871b0b76160c0ad874c85271cbc63a87350b3a0cf2022c6bd1a4e1afc5a484850be61aec00b876d01de20d40a086ab008a280c1498daf13dd0a4e187830b137643a44ca4045874a17cc149871b18ea221c440888b10822ae4429874d0da60112149c0171e6e1c641838f8910e625b2022c71b0e9a09a480b86db008a16ec2c1815b8dfa18f2022c905163a283451089d50b520c2c0ad80448283043c00b86ab12ea274438d8a110fa60e940a08c75110e22045828ab90e9a1b4c35489cb043e271c1d2801713a20a4c4d883b3144e262c68589c285273a7404f81890526109a0a0c10f06aa) (q (ReplayFast.packedGroup 6 0x9ae0ca89f50d5627f4135858316522742135ca0913fa1aac4fa826b13a204341d4c9c112da2b9c4c2902906da2d946788709184221c40d88abf19e909ae5a989fc83ff025c33940cb8e3a032c75b419593d6065454389fc832b2d444fa8771130a3e448148ab5032a27444fe8f3113d506564d789c119e221c45848b6b13fa280c4d789c106ae21c458482cf014a06c443d879119d221bc52d887710c614cc361867305a2281c355826b03fe19b40ca90f1081e112c517899a83ff296c46d89190a0607fa135c87b0f222c14142825907521b64106826a8a071de468d8d5e83ff254448c87db148a074c28186d7081e1c144cd8283063a077c0ff4b518ee227f468189ea95330a6454c482f9096051c0a1882f09522af25a7d05320920bfa5a6c5cb022a182c57a4b2b965626ba572c24d028601324a1c50f08b612422bec67112861a9a14fc89910a622544208839182a15f45728e07053d01e668b86bb22ba19c4709845b08a201ac03c84f696931aec5944b3f8556390c52844538a4615442a780b714a6114a595cbb713092c9e53388b289ef1a8c35384f7095506a634181a917f509ee1a5841d04f623ca1ecc34b07b60f640044b1980d6019c3174af780d6019c1b0920495db02bc55e468589f21a1254fc1eb12d92a2e295867d0cfe11e48334a7f8daa279a52cc99113ea325c2334a41948209dc2d785b309ea0022520c115151517a638a854e89ff32541a742e185c213fc17244938bee124a055c0ab0006408a27fc4ff14a1032e60f83990bd2307c01281c714820b8c0658a509483307c0e385e9004a153433b48bd9a1a163c45e477b856a1dea51dc27f1fa51d6e3ae875b07be184a51ac12312e52866237848e89730c8c25c43b7876e3222508c01713cd238e05880fc8c43188447149c78bc235fa40ec6130eb504b61b88a831d4a226c096881c930f045452744f389f213cc2d649178c1a184400448fb8b022df246ec473170a14ac68946178c36185c00440ed854a03b22bac8b50ae9234645a88c78aea22f62b880d1110922d651a852a87a3180474843cf879e0f4400448ad8c261d8244bc57f143d224647082fc90930c2c14d83c290870ecc0374835839e3622402c8a5173107260d181c88fff294438b43fb8bfe2bb209cc7ff02720b4616883fa8fff26b41a18017117904e609c89af0eca1ffc0ac89a7153e09348e847ff827226bc4028e04827335f44028727187e173c41a808d0e8a04e44b89171134d04e64cf899d187e0afc1878c170ffe411409c4835900a37d461f48058d76269a3ffc9ad1b6e21c4584870b1346005c2e78f81134e345c6278c8682731c8c61f8f6d0b9e431c4b8899f0e923e043b5899d061e269c2e78d17190e06c409c83551842181409ac57f1341023639187491f0230fc7b685210baa1ffc4d28d7d026a1d1439f808d134e345c22f813905b6192c30f4135826a269a3ffc631187e3db42ea87491f023ae42ea8521016e3fdc52984a11eb2443202fcb151572017a3fac1df090a0c123e9c4e904ba1e823e8c49f04451dee2958ba90c52076c69a47258386056238eca7f037e026a380c0a315791bf66db887115b2170c59784bf17e11936746864d0f2a37b436f874e8d6b0edc612469b8dba0ed43a7468b8bfa054c31f466f81be39ea168c0171f01064618e858f03210a8615080a505a1194e3ef81d28c8b161c5cc462d838e116c1fb46298b1a2fa21afc72506bd0cce38d83328bf3337c3bd4137861204da2d4c749235111862be84608b4f17dc5e444cb802e132a2cec0172215103e173840e856b0ad45b3454b822247fa297c84b1f4502ce15780b28a5314a444b4525856623ea27dc6e30d4112167838f168137148c04d410b82163832088c1111c19035606a8e0c815b02b470640b181623832057c0af1c19045e08b8e0c8127024c7064095812a383204dc5251c1902460488e0c80ff026c706402180fe3832008c0110041046e008811a884f26d41ae89a2862300d451d417d82fa1f4441142b192f2048c4d14249a08226a20e6d1fd14110506009847a81770aec1a940b3837e06ba04bc09701660aac05d8a250a5e14b470681bf03ca1a6c0d740bb8d76280409a8097016642c40a082ab002e1aec02283430d7e1aac124887115b21cb405d8427039a40c205dcd27008a04d404b80b321621aac00b86bb06860aac0a0824910e22b6439783550e5a21bc55c876d062602ec09e8f6b074a10920e6ce751e7e26c2059c097026a02cc0a0857b17da07347e442498e320c1c34540b38166149c04b8bd911ba38340e6c451213904362ce89f4816702cc0e68097002e1aec09a804506861afc3558427021a06fc6c28675060e111c38c887110de2afc56c8ab91e921cb47b5903107761202086c09717b204d402280170d7e3834254810d11d618a448b40b3839a025c09a80450d7e12140598141941a117485b40b3812e005c35d804506861aac05989af098a236c4cd8d5b138202ec3968887160a1c64183916312d902ee09a801713ea025c02286bf1a4e1aec2db859d0a42050484f80bb163219bc2a585508167025c09a80451a4e1aac05989a5049236bc188899e8493261c4ac830d005e2672059c09709f60c1c2d38097026a011435f8d850166220455c846705961b4c2f9810d1c1a0ac46cd824912c5) (ReplayFast.packedGroup 6 0x24c44968db7076617a2011c3e7123a008c5948ae7129a24c44908db710e201f449c81311251132e3ce89450996217c4a444cb8f3a1e1c49686d3128a01cc03a89410d0629bc50b893512a21c8426587050d5a1f3c4a644cb87ce218442e8b05157236dc3a684cb126217cc56789388f0f1b4c4a2805300a2013c01d803700721ed40048e670dca1e1a3dac6d300a60144027803b006e00e437786e70f0f25443c389108f3b19fc4a24787898a24941f383b31e7a32cc5f2466f914a285232ec1c505ba227c528464f806a0c940c787f91cbe05c40b789c7052219722f4cb031e79132e262891d0ab23ce43fc410b821601320e5c7650395131648e831d128a0f560ef8485241d098e1ea83e704c513060c783190b2e1fe401a8c4d2312033c4a1804d0286051419680090a1a13bc18143d58bee13120dbc1b707a90f9e260892d061e24841868925060e0f9c48e44c18996248418584c11249167649684cb805e2472260c91d081e25121f3c1d5128106de75e81b701350f5605c8ebd03823b6a1d5cf17089e17a21b1c2b31cd10b4e1b691788573115c065428f889e153a10dc21b0e2d01e668b8079214642fa144c74f0e9a057c11d89011272291211dc5ff13a506d67208288815725b40ab80ab181227f2055c0ab02ae19cc4fe40ab8a06055c4258de9015625b4838872722ba128408681b51de63da4147823b009a120c0c480ad0b5e0c94214864b189908ee0e189fc836b06d430585ae836727d42c189d0815702ac0abc09713f902ae05582b9219e393c1f383cb094e3bca055c727021a055c42581271f9e0aec08b80ab219a29020abc37f0b3904c630583cb239d049e25490711fba3f3a082c291009902ae72784ca8117165c07d407d95b21c7c6b6836319021cc43d6807d0116049c7fd87db032e33843f2408b80362b6416a871f06c61cc42608d6d190219bc3d6829d0f0e1e740cc87c50fae1fa43f581b30fb6022c0cb815680fb2b6438f8363020a1c9c39885b705aa13043558d6d190219bc3d68b09053a0afc1948bf705a60c1c00c813100ca1e1c3ce87c50f6a1fa40558535014a1fac11d83a500fa3e7c4f58f8920e23c5c61c8a0280fb0ef41df807d125d08ee8578b3b0f8601f2082c66f0f5a2c2456c871f06c60a7400b83d505aa1cc4260864f154e298c167880b04761e1c3ce87c50fd226d464087db0106041402a83ab103e42ba3edc71f06c60a741988ffb04c2207a327c30f13690f563ed876907aa184c43a8bef0c9d21d643a8a1087ab21d400b89e707aa1f6c3b48017176921d61b18ad9190120763ae83d510391f6e00b82bf0fb60c2c032898f10af246c4f247db95b21c7c00b89e11922230c39383630e620cd429982d5098219bc3d68b09053a298c167823b0f3a1e643f487b3190202aa0ccc23b1dd206623ead1f516451f0e02a81048cdf00ec01b805100a600e402791cb0cde24c45848ad90e3e0d8c14e893905aa1cc435585b71d72028c65d82d28cdf2b645db89390b7624f45848363053a19bc28a8535126a0b3c6ef830b124919be14e836315b20b5435589390b7624f42db8b09157e19bc05282cf05a60c2c0d889251282377c49a86790afe333a337c71f053a1fac56c82d51272014402780370f5a19bc3e187e5020a01f47fd466f8e3e0a743f5891d0d56237c450803916120d8c3ea819917ee2dac185892d124a1f6c3be866d129225148388f170cdd1f6e2168f170cde25123bfc0171201140e4fe82e5802e280c00b8503032a005c2e589d11f9e0b942db8017239a111c59789df0a4e1814524471d9b1e0022281c01712da005c42b91890a5d0b9600b82e5130a25b442b85028a5f3f3c08642e5860e005c3ed82e5038e1dfc297871d005a4582172d1d105c91f6e0a287db038e013426a91608fb70514183801723a20b7415586731336025c01291c9061a25b48c489c08e3b005c2978d95005a3b4c6b786728a5f0c1c17281c512d9140e00b82bf205225b48c68017021909ae425852f19aa16ca10dc7151cf214aa086c9fd04d62d4c4fe8a0904d61aac0ca89f513a2043410d88870a0621c455f8671140625b4223845115ce3d245958473116a0de2281ccf1060e280c4b69163165638047c4421b93ea2c1410d871c87cf0f2480784a121cd0a4e55f8ad91d161c24823426b93fa06544fa826b07ce0a4c4e88a090e3a21c456c85028e3b33c4501896d14363e24207c4850cdd0a4e4f589fd04d6148459482930ba63852149c26b012e0a4a1f3c10d13fa09ac2db910713d50ea63388293a39a1b3a135c26b08ba0432135c447141206544fa821b110e1cb44f5870911ce3d2c04b845d13a2160c29c8abf10e2116c4b6871921d22b9c7c4421b888e1174582883913ea27447a485830a7e33c40518a0312da0f9c5178f88832b27d44e0819504d6103c4fe87db043611744e8810d0526221c41c8b050a7233c450f851313362894814429393a2282443a89eb1e96025c1d4421b93fa282438e887115b239d44d789eb05262614281821b02190a4e18782928fb7103c50489c1088e1c744388ad91cea26bc4f587db130a40a4149c36d1c06292c14985b70e16148479947db93fa2824223871d10e22b644f585031446043238ec719061e3b52281c72d13d63d2c04b8670881f27d42bd85831a0a27444fe851f1731)))) (q (q (ReplayFast.packedGroup 6 0x1a429085b514e60dfc0ba842101ce03742a9426b900e0f2c4c387e90026045429081671016137c135849d0aaa153c3f28e9d210608fc07984209017059c1e58115169a175472b85d3210608fc40a80170ed9201e1e587e9022a148425484df17ea395c400c21921050c9e46c872c83f704540338a91069a46ac41783a281f703ec07c81fb064d1fa629083788a9b14841bc854d008a297483882191cad153622b80130a9a045403391ab055a473484887e58026019c2908e57044a137c2aa8d67093a3a240a18e9d0745153608a8173212215348e6811502e642440b785211f56115c02282bb1ac62af22a6c11502e62bd4848854d23991f8629086070b2616b427586608fb7212c08b85b28faf06fc444417982f605e4550849e86d70dac90f47d38bce307c53a8cbc8f9b1a3424f41998ace127a005c00b03311f160058c4a804f009c0058842853f009c14f4603804e002c30147c38016009c59847bf8016009c3e947b5804e002c4094137804e002c09b4033804e00ca326c02700161932037c00b004e01ba0fbc027001607da31dc027001618ea06dc0270016036a1afc00b004e0d7a3d2c027001621aa3d0c02710651126013800b08911e7600588068233002c08c479b804e002c6604799804e002c70d45c9801617223cbc027001643223cac027001637b22e0c00b004e170211bc00b004e08da36fc02700161b7a3c3c00b0fc108f6005823c86f7002c1bd4785804e38923c1c00b004e28aa3bfc0271a351df60058ccc8bf3002c01385f88ef3009c0058cfe8b8f002c2e34775804e002c3e644ed804e13b239ec02715e50cce01383328e3f009c0058c548e0f009c3c246c1804e1de234ac0270ef91a3601387748c5f009c0058a448b0b009c00587a48acf002c01387a08a23009c00587828997009c005879a80b3009c0058058807f002c01f44c580161e62258c00b14bd127e00587948927002c0138796874326dc24989b2866f13f431742d38bc21612163c9a101de267a117ca6916c5022600580270f5a0a8c23382cb077632c46c883c309d2315402c8089010e1fa43f582c7066e08bc346426d84da1efa0f5cb3f07ed055639e833a80c716540314125865e0cdc092815483a3257c6db895c836f3944136842080c7018c69841a38e3612c2078c71b0d2900ae015802f167e259a031ca510e2a02e45e5402b805e2594017802b06420b7416f81bf038e02bc1fb896700832ab410480f1104900ae0148ed308b600bc1c9896b06fa256438f839106aa255c15f802b11022ae461e8d2712d2334c0f58ed48057116c59c872e805300bc4b24027804e23d4014802f11c900a60148307004e23d448688e906162394476848503be3bd2014c02900822422014c063120a00a44378b150b0200aa031c8e503a21644484880503a100a60e8890d00521c62020c1d11d76191447e4029921211740d1402791ca0b4c0e8806311d202e402088ed0052009c1d98e8710021e9c0db890512020e8448a8b8b1aa623f42bd802a874306dc482804111da00a401383b31d0e1e2c44a890d07420f9c47e41b7808223b4014802707663a1c3fe8ad903a2018c474849f036e1d6481d82ad122a16dc57188f080c7127c02088ed061a1c1c401887b03a21c640318908893f0744290890080830b4c472890d03a2242459286d3063a28bc0ea88fd11d2010448284878b262012020c0270b02010451341d1890e23e448688e510de2c541f381d0890f239447c890d07ce23f40e88db7108a2424401849f11ea103c24388ec893f0c1c187830d11d20754476448791ca1dfc48c8029004e2c3418588f10a2223a20e8c8fd0afe074220dc473116a29221f3c4730b1e2342015c0270056159c2fb82d2862b0c7415a42f194ce088489742d38efe2462131c1c5107619e212bcd3b0386307a0e5c0b91d5a06dc01a8323030a2944155825701f9068e2bd813111fa15fc2c088f9120a3cac45288e4826311cc58e8683090e19d40d184f10a5615ba03ac98b0afe2632039c9d31ad62712038c84b09062af2029c2ab03be3b9418a88e080a32a144bd404f8ce227da01dc22104320444083849f009900e6033806907b223ca01bc18315ba3762011c41b040a081c0ec8e46801700e401d804f00a2014c01b91cb00a60144027803b006e00e427084c5124a24740118ae712420a6c00581d9039e0f9c313893504c604c449e886f10f6296c3c882f1017e1fe449684cb181a0b4c4a8892903962532011c00b039e131449283e7123a01cc03a86ab00e2248414d894503ba008c38c887710de21ec4318a5b0f221c1417886d3017e2c7449a8263127a1fe449684cb05a625444a686131b41008e005891d128a07642bd8627126a15fc01146278a56167623988bc80e3167400581cf098a24941f3807300e21b0449483a70c4e3032360c2ad247e2472265c00b039e131449284cb076642ac40d45e98b0e117445288cc801f003c29544cb898a24941f3807300e20ecc201400b801624f44a28a6f126a098e2c0826280172514039805300a2013c01d803700ea00e43ce86d3099601a403389410016244437b8a6f126a04c443b88630e0a1aac356894d0eca1b02098c3e7123a1c646db857b00472014498400b8f3a250426589450dc6254453789350046002c49c4023898a24941f38b290046) (ReplayFast.packedGroup 6 0x11cc05ec52b0af10106049805b07c20f5c0b2816f0dda0e945098041017a05ac0e441ab939e2d944d8416b806a0f84079840502d61c5a05ec05b07ae005c3ea875702de059401a80bd01d20f9c506874908960f84376827f225a46fc0de867b03560a5433940bd81d246142cb894301f205148b685ee808300d41f3801701d214c40e48095087a110410480410a0e165c05e41c98e9203a41f3844b142600d4532801701ee03e42bd8597037a19d423f8683039e1c644378a5b05da263a0dec1b103e61a0c23189a30e3221c458481bd00a22dac1d041bd90de2c544388b09058e15844bb8b6b1365024e33f867d1c6601740ec846d02de05941eb8093012a09bc01a81bc812719f42368f270cfe19f4719805d02de05941eb803508da076438b8093037b03dc07d81f308fe19d20d3c6e3034219fc33e83e103b21cca074c0e918c105ae2429220822747dc11240e988ba473433a8b29114a12ec29081c910fe19fc36980e90b2a06f42ab85e11c1e13542f686e30e2a1aac2db85e1005a04ec6a78d6106a226bc56189ac81d3229422e91cd0cea12ec0e4867f18561c5459480e9016e40f469381f510b103a62a0845d16521d6c452845d0cea12ec43f851f0a421c5459486ab01d202dc0898d2702d503a645284bb0a82147c29087151652044c0d380e9016e349a074c541114a11748e686750976072433f8c2b0a3e148437b83a91632250c07485dc834f117433a887f239a072459486ab03d210bc1d48aad092203a40b586130bb905ae57d8c4312d60ed438c86cb10e20d5456c834b1181044e2a085450146229422e91cd0cea12ec0e4867f1856310c28f852103622ca435587d523d609fc0b281130cc21d6c05b8d2715f61bdc1eb83e102d626fc4c18faf135a0d5c5bf416b876a069a089c16502d628ec43f8aad017a2b943318351022602844b646d788e614ac06b80d508a2483422244bb88ba360c04d440583722a8a0b1c17102c50cce69686d90c5d0b161628a98847b1c6c4288887112a30a431e872d0e620ccc25d823c8197117c065403f838a00946538a8880030014000803e8763230c4e285c30961054643d879110de296c1d88151080101be39589e50dae27142e288c30b861ae425887c90d5a279c394896119ae278c3558ae712f21c0c037898f05363b1c5888b0907622064202406f918628bc59289d30dc601bc4f546d79772278a307c9c50b8a170c56c88c30fd6002c39744e980fa0c2c04c437186e240e2273c9c50e4e0cd427486db09ce1b5c4f289eb01de279c794860f13a510160bf84048fcb21c403e89788fc30c341d986391c4e2d0231cc89511362c143c887190c7210023e1c29b10991d6e01280b703791c1e7448c870e4a345a0c8c1910d4b0c54295468b90f2214c4378ab90d1509d613a86a48cbb020417746538022033201fc03f0039151e32e8a1b08b63b4a180c2690c5d09d62538008808713e41808173008507a600b86e30cfe19f4238846d121e09d40f445099b161092279c51f1df23f62266d07703a110ee21d8670855f0abc73c448f8e0e194a23ecc6f187e26ba15ec0b70515092e5e884730c36221200fc4cd003e2c2c4f1401f899a0ed400f909513c5007e00f80b714a5007e22784d30a8e0ed42668e6f0af630bc36687590162092c127824508fa007c4d3897d13ee27f4091811d806a396200fc0b10bbe1c9c15e82bb023a007c1ec84f30fc203a4247447d9cde143423e8efb13ed13361da84cd0286187401285470ce113361da85df0e8a02dc01243b5876a1604266896285170c9414544cd8af628341da8581100a27b21daca0d0af60ed225cc0350646298425c43b593ae3aec5cc41db806a0c7403b800903b6091c0268459092213342a74311819e0c4203bc035063a0ed40268077089e091c0eb8ff911c5091e101824704090ed622c8509092101be6db886f15721ad44388ad91d1a14542bf8aef160a2d940378b3d076a1f0a2f4c75b17cd16a636d862e8b4f0f0456f455588c6169a2a6c23b0acd137e5f787d51bf500fe01f882288af11746628b9887cb20b424f42579aba17a4012825687c7147c6aa437b8dca1aa217bc737205a294a170c3931b310b1622b82ba837b155c2a98c1f037a026a07ec0b90646165401a8e5b1c9603f2147c0b906460714170426b8da62c9211fcf1705ee2af211ac0cd01f1084e1098f5683eb0f8c1f241759d86026a072c403046a0dea06ec5950aad036e3698b251fc1001e2908b6301ba1fa4009811501b61c9c2ea8af51e06001a06dc0dd022a019c29080db0c2e039206ec7e90a42467c25484df1cae08647ee82511acd036e3f48013022a019c06d82b307b646aa06dc0171ea203745a6854d0fd2004c08a80670a42284c06d91ab074a05cc7d58af5058a16dc0ba8f4f04d505d60ba8327110e2c1438c8d0503ea2b1206dc017169a153406e8a131ea21fa408a80690a420a6411f85f31e9e0e741d08af50b6a16dc5398327110e317c582901d0e3215ec68288b90aa60ecc05180da847f3d4413588d9047d09ae4c181cd137e277450489f30ea22aec513423f94263d440ba823f1a0a26147bb89c0847f3d442d491c10da631720bac89511262c1456c8719064e15ec2db828e81bb060c06e40e793020c2c4cb40dd879604541358af50ba6420c848823f100e)) (q (ReplayFast.packedGroup 6 0x39fc439898e858b09bc6db896113ca106c4e94299938a1714395831f12f200ec13786ad13ce1b4c0da821b10e221bc5848ab915061d340af8299059e14d418f897904de2c2430782cc853300ec3698a8311861ae435b84b110220c7c35689e7036a0ca43a4897907de0a6414d898f078a095413284f109862d3c82b421b88221b944f241b592f2268c158807d1126119c4f2840f131d069e02b876b0e7e1dac02b8159072a1d020c6c1df1295015e3558057030f0c7c4bc88c304de1c6c4f1896113ca103c20d80e9131e274c20a89c5053636dc2bf818f0b2e00d43fc83251cbe21bc36580bf0296296c1ba8373109a024a08dc27f02e613f4004410b8536364201dc03b00af086c4f4403b834e0c7c4bc8727031a12444f58be7030e21c43f28ad91612268c5e680571ada00ea02bc26f06ea1cbc74586ab138a278c04d82c50e2d00ee0c687270236069c18f89791762061c438887710de1f9456c88631572296c4d18bcd00ae1aac4f186a10d46087c0da82650e620d5401d834d08760aea01dc21f043200ec004849b172a042a132c8c30d6e12c43938bb10b6e099413485f30605099631784d90db60024144858d04c906d610f821902962124004898f09362e540858ef680af2b643938bb107de18c4397872d00ae1b6c36e89e5036a170c12d89c4836b0d543938bb1063e25e4461849f0ace21244c782b31c020d2c1368ca280af1c9c5d888c30e9a2a0c20584b1036a20c402b8e411599102e2e183e5938a09864f2825b81d2278a0c6c727063e25e41f788c313ce2bec356825b030e29fc438887710de2b643d18863157235b46408bcf108e20dc1ba83b104c206d42e189c50b6e16440c641b582be127c25885670fde06d426e43b18d221a4c33584b309c60f9424a425b834e11fc4f5418d93ce046c0c3886f157220dc2f9818f0cc1046e18f897907de140410d89e9092227ac5f3818710e221dc437811b15b2218c55c865b0caa35b40c689e714fe1ab46408bcf0e0a0dd44f181b512c21fbc33783b0831b0c7c4bc821b13d212444f581870fca268c4f28be710e22b646b6886f162a2ae425c872f0e5a0dd44f18961163a03a470089d3138a0ec420a898f07f615fc1e88e7f0c5d061e137840a8237086c2488be713d627a4280831f12f20fbc438887710de2b644318ab91ada279408d89e714fe1ab442388370e0a17cc0af825b12c206d420d854d0fd9046e4f28491043627a418f87e5134621c456c8be7034e12e43978355099606340c3811b0a16133c38e411b809a220c10c84eb0956046c1a744cb843627a42488be710e22b643978355034e109425dc32512c112e635586a113c613ac70986708923069c23fc769115a09c6138847b93ca07744b0421b8f9e278a082c76b14ea1fdc211818d0209069e18f821b034d102e0fa89e4834f0e7c4f581a713d22f9c1d2831f12f218c44f281f510e221bc3f28ab914b6268c541875115fe0f1c36e898f05360f0c87d82ed0b0a180c3ee855f0fd60f2e0cf81d283eb278c4b08b1d231207d20d3c3cb073e27ac0d3840b0ed643744b0440b8ed60e941c18a75081611f42f186690cca15ec2f98af087970e7c4f583a50a1a0f3c4c783cb085f143c53a43cb87962792208c3c910b50f2e18f897905360f2c36a872116aa2a4a1e5c76b08210e7e1cf89e484e319fc4f241a793c61f3c0d389e304e20c7c4bc89e913ca2584592898f0a1a2c74074800913a627141e584e91345069e0d389e288231acc4f341a7834e1f3c4f441a7882209c4209831f12f2069c1e686131346199c03e857b158d069e393841104e2104c1d2831f12f227ac5f389610522069c0b983cb0cce268c2bd87e50e31069e4f28b25131e002426c81a7112a1e2c58290fb0e3207d405f857b122e2a2c2b941a78536230c73f87510be6199c332857b0bc21c644e2887110de2b6452d8d6d1d1643ec1e181a6875327ac1cfc769103a1f6471888fe863f278c4b08311863e151a171c50f151d0b1e6bc85670f3909be4b0821b058e09bc4c742c784360a5630c89e284df0c3401789b481fb00bc2ca84b901f9086e10d897883b7165415e826f006a076c03b85230a3e46fc207847a84df060c188421b8616263c4b0830f136a103c4f241d583aa09ba0fac9d30e3236dc2bd83b5138a1784337419789fa077c373894f0609020e1f7832901062b441d389eb131e053642b8960825306441da408383d221c45848b6b036201f44f4832901060b4468b89e281070d5c18781e910f61e44200829d10e22c24167812904662dac3d6832f1f26065c0a6808319c507a618787190393278c4f2896101d227142bf83e713a506f607489c4834f14cc2b3862f0996127c1d887bd0dfa33f4063419987ce27920b5c3ef02d6221c5828719143e0c1c187898f12c225e43bd819082d7170c0b58979061e2d9470187190e1212fc5ed416b8b862b8c4d184af02d60c1c72489e282d7170c57189a3055a1c644388abf02d627ac5f884bf113905ae2e181991582028c0b54199855a2ef20b5c749095e3654156821b068d02562bf85c3061e2cbc38c84bf220a21c2049c71910de1c6c57786fd0331016e19280ad01ed010607480170faa069c049805b02de0f5c1f0816b0082286c0e28ae714aa116c2288a510e2e02541718ca704a246b41cf416b946e) (q (ReplayFast.packedGroup 6 0x1ad4704847d0da62ccc3048158819303d44f4806f07ca274c2bf80c9007626d4461830f010636dc4d1887110de21ec55f8ab9162a1e446cf817f13c6044c37a85e30d8a1d943a289eb06aa36946e083ff0f3218040a7856282ff12bc4f18113807626d404189a301ea27a47448113131e0acc1f289d3061e36dc4378ab900de28e43b289eb108e279c64386bb0bca0564132821923aa12941ec4113807626d418783e500de274c6db886f157203d44f480831346044c2578e8913c628e43b289eb108e279c383896082270f9401d89b513a60c3c6db8871161221ec3c8806f053608cc4378a5b1b8a15fc55f8d9f157203d44f48631118612c43e4817f08061e646d2819681eb03d41f288c304de00ec4da89d30afe1c64089898f0f0e268c4388ad913c614cc02b896113ca01045b88f290ec6279c3768c7f001225e450d8a5508a2152a089c14d01eb01bc137803b136a0f944e9857f0e3221ec3c8828710de2ae44388ad90e4e27ac5f386b50d36069a037c9e300de00ec07a876f13d20f944da89d304de36dc4388ad9074a14cc02b896113ca3ca44f38c7f190225e41aa8427055a2b9c52a834b186e325207ac3e50076274c037826f074a1d944f582f915a20acc4f180f50b6e056439d8737165e0d2c22391b881eb00ec037876513d62b4407a838b071a07f44f140f5807601bc3b289eb05f22b4415983e5074a14cc1a58745048a27944f18c87145a044a037c26f007626d403789e903f206340ac838b073203d20c6c06f13d207b40c689ea83db01bc4f4803b03d907e603789e91472278a0f6cad11d06278a037c3e5007626d44e98db710e22b641d2853300ae230c0fc836f07e6086c2db806f0b8607b436984e70ec21e544f541ed90ee218c02b87050a0207b210dc72707ca36dc4388ad9074a015c597821b0e5a1d7c5f3421b888e1aac33889e283f31c9c1f289d31b6e21c456c80571902279c0fc8b2f0e621cd42238be70d562fbc02741f987ca32044f38727007626d4299806f0e5e21b45f38bc10bd106d63528628834f09bc4e988c3019215fc74680928333165c0fc405780ae27ac0cc8612832f27ac3b2818c80af279401d89b5034e274c0cb80570be608a40da896104e2086c4e2427197ba026a10dcc6301dd06d601d89b5032e08a40da821b13d108a6186830f131e25847728978843700ec4da81a713a6015c2f9821b10de2ae452d841f106e268c4f38229138a03bc2318ba1131e2d043858b611b1108a601d89b50be62ae420f89a300ae18240ac8197179a08a4325861f08a602c210dc9d31b6e271430e89e2836b069c4e9826f036a36dc4e289e3090e25820dac71b04de00ec4da81a713a6065c02b85f3118621c44378ad91572107c41b875107f6268c4f382f905662f3438b809b138a15fc37e8e7d0f29069e48b847b030d065e0cb819980ae09c20c6c18d13c5065e0b9803b0c260fac02b8961164a27920afc1c513c5015e27e821b00ae057c4f5418d807626d451e86f501eb25e404189a280af258401d89b50da617cc0cb89a3107a2b4444d879100ae27a4137835d155e1c0c1ff40578da617cc01d89b5032e20f444a878b1346020c4bc874900ae278c07a818d131e0c3460681cf20fa061c58c419780ae065c4c785f30da600ec4da82f90ea6225444d879118be06644f489e3061a230c09b8979055a48fa09bc36d026e0a6c6a341998dea278a0cbc749056606640cb89e483331bc483e89e30ada2c620c6cee50de1015e3aa805717ce27ac19d847d13c6258438386bb1879015e369875513d617cc3a68895160a191c32584fd007626d40d389d316320cdc37c80571b6e278c4b0866f1389015e186818c807700ec36980570be60e7c4f5811b036a1dac3258647176209bc3a6889513c62c144b0866f138a36dc0cc89d2843709fc48541b5873e27ac01d805709fa17cc369831f12f206d44e98b19066e1bdc37c821b0e9a2254582823b0e3236dc4f189610af620144e2423b861606364c7818d12c1086e23e822917cd06d602b803b034f245c13e818794de27920afc6130dde279202bc9e5075200ec369831f12f2230c02b81a713d22ec413781870d5a1ae435b89e313ce06d410d818f02be09cc4f286e50816263c14d8289096208ec54188950f162c1487d8719017e15ec6ec89608513047c1ba804d165a3f740d88e130cf108ee18f803b0da6069c4f4818713c61ab44f381b504de086c02b82731d3a2794372840b131e0f0437380090296314431789610ff22ca431380bf138a274c11d8d8c84e7057c02b81a713d22ec40c3818f063e25e401d86ad13ce1b4c4f181b504361adc35c88c304e62714162887110de2b6455c8e8b0e622a0c258835518a20a241e284c7201e279436986e50012102c4c783c105310a264378ab90076086c369858d0512279473f86e5131e102e18d82b3169d0f160c78c5285330a24295893284e7012c02485930bc209cc330415f80ae069c4f48187031e0c7c01d86d313c61ab44f381b50d6e1ae431888c30b6e057c29985930b8e1984699811f04ca012c139c4c3111a393c04d4265a18613da0afc057034e27a45d88187031e0c7c01d86ad13ce1b4c0da821b0d6e1ae43a488c3138a171425882c510de2ae4541874d02be12ec14c8e9d18a21084139826509e21be4313828912c2) (ReplayFast.packedGroup 6 0x2e5a06bc6ab00ce26d404189a301ae279c37184fb0d460884710802081af278c355814d131e0a6c03389b50076278418788c30d621abc04e887116120f94002c00500060c3c2c18cdd19fa35943cd409d8076278467881bc80df27ac037809d13ce019c4da80d710e22b6452586ab1652278a06bc03b13c2019c4da8a2713a63c944f2406f93ca019c4da836d061e01ba04ec7270076278403389b5138a0cd42c18b6480df00ec4f086ad0d96278c2c181bc80cf00ec4f089e501ae27a4137806700de1c644388ad9013a279c48386ad04b6228a04ec9e500ce0c7c4bc80d713d209bc037871910e201f44d180df01ae2f9c4f4803b04de2794033806f0e3221c456c89e11ae6279401d809d13c227ac2fe80d713d20c7c4bc826f00ce01bc38c887115b22f9c6b6886f15723674648807d1346230c258862f1cfe07b44c7409d81ae00ec13789e500ce01bc38c8be713c227ac43c885310de2ae43a6809d02a634fa04ec03b01ae27a45f3826f13ca019c037871910de2ae44f58269063e25e44388ad91ada2784648887910a6230c04e873d096216fc31e40df879a3ca204ec0d7007609bc4f2806700de1c644378ab913c227ac5f38d9d0601019e4b0806713d6279406b89e9007609bc06f8623076a1c644388ad913c6278404e89e7120e1ab407488a2813b27944f18067063e25e406b89e9007609bc06f89eb0c460ed438c887100fa268c4378b1513a6059c0b985f30dc619f433f846301de15844e28513064a489c65086751d3a3952033c9e301be05cc2f9803b01ae27a44f2831f12f21d243128067134601f404e88930ada3102033c03b0e92189406f817302da019c82f862713c9019e06b8bb10e92037c0a580670be600ec4f4826f13ca0c7c4bc89e11186279c83e81f510e221bc56c8ab909261d3206fc03b01be18ac8fa89e481bf279406f86210dde2c7206fc03b143a0d8427c867d13c9035e4f280df0226274c0c689eb01ae0c7c4bc89e3032e05cc0b8823b033615b44c781f10f56069c4d141f18af611cc2ba41a782ce05cc034818d070630d415d84770d063bec68b81f103e610820cdc0df032e279408989d3031a0c7c01d8d6113460e0c61a8715057611dc45e419793ca037c08989d3031a00ec8fa862a831b38bc310411393c6037c01d85590c4a1d9c0c683a50eba28740a5831f12f227842c0814d131e0c2c38c887910a621bc58a8871157e035c1f78197022627142db917b09b506364f2803b01be1564312814d063e25e44c789e10b020c2c38c886f14b643ec06080c305360bb458a88710f5a2c243b388c312c20c940c6875d1bf628744f3818308620d541c1819d13460b4424481f6831b279401d85590c4a05344c7831f12f227842c0830b0e3221bc52d829b05da073c1eb811b0d0a0d8206fc0d713ca00ec4f0806f045227ac0cd89d3034e25847008c3f031a037c0ef8dfd145202fc2aa418d83f2225442089e503be063405f8c71145107e64f28e0104d620f20f6ce0112c1069e4c7826101ae0c7c4bc89e500de0c2c38c886f157208a44f5883713ce21e4429819b13a600ec4f0805f162a21c455f87ab13460e0c1f789c522f6278c64385b709b5066e4f2822913d601bc06b819b0e3221bc55c81a7131e1eac4d181ed1995069e01d89e5063e08a406b89eb034e35844d183c7070601bc0cd871910de2ae441b81f913cd069e4f283190692278a06bc9e5007617cc1148c3301ae066e4f2831f12f20c1c185898f12c2077c06982b51e1a14ac771857881af279401d85f3045230cc5e889e50be600ec1148c3313c227ac2fd85fd01ae279c56a81a713c6066c4c7856d12c1066e4e2831f12f227942f9806f0e3221bc52d8ab910e22c2455f803b13c217ec2fe88c30536364431785850f76066c386866d0cd6411c3bc86c1014a0a8411c82ce8337202418f8979053627143d1803b13c217ec2fe85f71186375c3f585170efe031c1778ea90e96066a138c3e712c1069e56a89e713ca01bc38c886f14b62ae443887ad13d60e943a786d30dc218bc2c287c10fba069c1d2831f12f20f3c208898f14ca268c87d82ed04cb382c09242298ece38bc58f83d281af17cc4f2803b01ae09c461940d78be6279418f8979007609c44f582650452263c4d180d7013909c63b38bee84cb27942f9806f0e3221bc52d8ab913d607b44d184670b362f7a037c03b13c2160c03789c481af077c34083cf1cf637f478b80d71dd63be2114c03b13c230c42f9838303da263c10dc3c703f30acc628892a83db0e0c4f2831f12f207b410d847908ee07e210dcc510a560c2c2b885790af602fc38c886f14b6398475441f998a20aec1a6834b0222087c48141ed88221b940d3c4790cf9065e3b387d3022506361d283051bfa2b5c15982b082ff09bc38c41138ece2aaa07aca5713450326137803b13c2274c1da8af880df00ec5e883b480af0aac5b1852b03ca088434083d8807700ec02b89610836279201dc0f513d203244bc89e312c200ec3638ae6807703244bc80f513d200ec2578ca712c2278c0e28a8903f900ee4f180c912f200ec4da806f061a263c30c896080df03244bc80f513d228f44f5806f07ca274c2bf803b136a230c6db887110de21ec55f8ab90f2236944238d9f13ce1aec089879907fe0d5464385b702b22cbc223924e8227))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce01d800313d200040338072800b00ec00189e90002019c002807393d61dc40aa40058002028c01d89e104c227142c1870900ce26d40a6898f0be221c455f853d088e258450d89e280072794000872717ce019c01d89070ee6137a000c9e5000a25e4044886f162a2ae404089a300021d2401d89e100ce000c17c80a918661d343698ba10a26098463180728153019c000800305f202044d182b3074a034c5af892a800700ec4f08001000a25e4044886f157202044d18b210ea21d3c4e985f30da6000c4c780d3015214ac5af8efd170d02a606982b317d215e423b8efd196a0c145af80f3047e044463640038002019c4da800512f202244378a5b101e073c43d8791061e21c4584803b13c20a6c1198ab902162c844e9874f0da62bfc1b583b70102268c461871f00061de44e2858909e5022603381e91369001604089a3055a0afc00080670112263c17c80c90e4e0e240028067136a0c3404080010076278446189c50b0617c4437887b1572296c3c883b716822d1c3a78aff0196021456085bd0c6a16e407287e0810b03d43d78085015204bc90f4085810a197207ac7b70ace355c13382f281971c4406540d78b062b0429d80cb8a321c7a064c067136a02244c7830d00020be401d89e1118627a406480d7138a0cd42c185f10f1a05ac437873115720dbc0658b4081af019c000808905f2032404089a3055a3c845ff84d11b2a00160028960811302244b040cb8d361702044c15f0076019c09483170112221c582817e811302044d182ad1d7a0b7404089a300760d541c489e9066a1cc2040c067136a020c4bc8081061a263c14a8960810300ec4f080810b060f92040c0cb00ce26d401d89e1010625e404089e900020eb419487491186035c4e2871910e221bc43c887b0d162afc3d68ab914b6214c3c88bd7083e2c843698c3313c602244c782ab062e2ea407a817b02a2012402584af00f605b41ff8359093e1b7c6a489e682db0eb43c283fd0f8212c411582a882a30c5c1558ca70772254a07ac4010806190c1aa835906b61efc16f849f014612dc29f408995fe0a8c04480030e3d035e04089e900ce26d401d808312f200043a4871910de2ae420f8c3317162582065c5b700ce26d401d89e1010625e400083ad01961d4444a8b0519e21c644e28f210769032e03389b50076278404383590b6e020c4bc83ad0e92230c61985fd0bf618cc31a871910de21ec55c879117ae100c12e862f0efa3c844e24087875a18e4713841e8103019c4da8001075a00ec4f0826f06ba18dc3a8863915290006000814d13d5000604089e30002032c4bc4081931e021c4f4826f000225e44f1803b13c2019c4da88c3138a0cd42c18cf110e221bc55f8ad914b62c547468ae30e621cb44d1835506de0ab406b80a3055e2ef429c84bf093e13143d980a9010a0084040865f0f0613944e940d784de00ec4f08583177a2b02065c28f12c1021e4f5800112f2278c06b89a3013a329c25783550076278403389b51186032c4e2814d131e0c342f882a3074e21c4437887b0f5a296c3c88eaf065e0cc420083ff0456021c0bc409d93d60274528803b057225840e28a89004a0bec3a2867708aa17aa06bc00112f2278c1c482ad013b097c4b0406f88de0022002c0b91f0d00064f589e500de27a403389b50106278c06b800501ea278c07489e3004a047c35d89e700ce26d4187803b0106268c04e887b0f2221e4429886f14b621dc431887116122afc0a6898f053627140b68b7902a206c40c38001046609c41d28af70c92227c15d41878536019c4da830f059e029401d89e10b0600f428285b90c7a190c2f981871c3e0e941fc87630da61c120c3c03b13c2160c03389b5061e230c0e7819d04b211242fa818713a505b601d89e1138a160c03389b5061e278c04e887910a621bc52d887710c605344c78369000214142dc864307ea0ff470f859b0e0900064e28067136a0c3c4f1809d10de2c5452d8871157e05344c7829b00762784461849f032e10b4000868d01da105423b89610d06400c0e78c77182500062c180a50a32000429e400580ce26d418789e513c627ac01d89e100de27a404e8871161205344c7829b1186064c0c684af033627140d38369000a05b20d3c067136a0c3c04e8871161205348af898e8337012c60f809b08be1d141aa8f32831b019c4da808313460c3c04e80df022621c45848e890e821d1409d80e90bd504ee3a287411c3204ec1ef875706a2063415d419380ce26d404189e513c603d607a80e904e214c206bc067136a0c3c4f289e313d6020c03789e9013a21c4584814d131e0a6c46186ab01ae037c4f386b10d5e05b40c980f50a2609843f589c50cd633743e6416d80ce26d401d80831346037c4f3830f013a21bc58a8a5b10e22c24089816d032e063458e8af6831b063433e4197961205344c7829b00ce26d401d808313460c3c46182bb06f224ac289809b13a60ed407689c50a36371466e87a4831b11d4220843900121c5c54c83e106aa359c3b1416d93ce019c4da830f013a21c4584814d131e0a6c04189a311861bb4377800907c2152c2168bbf138a3374262869501da144c20a84770c4203442bc41138076044c112804b008e0e2c12087410e8a19dc2f58543177e0de2089caf7240a4204295856a81bf1b8c27d867d1942) (ReplayFast.packedGroup 6 0xd1a002c017000a003438d852d0952140c2d94005802e0d0c15d8005000e06b41a68351116608644258a411f9e395c030800915c22834008807080c3212c0b9816f0b6a426455e4011802e0d0c15d80071166212c0888a40800f001400b8343000e1c6c0338011002e0d0c00280070e3601840ab8d8080c3005c1a18005000e1c6c033879300c20aec04b88c9236202ac292800902e605c40fd40aba362232442580170e3626144e0835505761c2c0d180ab009a050c55e80bf02e2002410f8353074a1a5c3fe8b09059a06c40ff83468157086412886a2812f001c38d812680cf005c0554061802e001c38d8061015640a2030c017000e1c6c002834306fa00461c28d95070e1284178852f0fb5001e002801706860aec00889bf000e0c3c186898313320184033884b15d9001e00b8011000a0d0c15d8709000e0e146ca838709422fd417887db139e212c2db81070b6a01c456081710e010046002801706860dfc74e84a10ff61f6c0838010800f001400b83430576001c29280611096019c55e814306ce46d419c83db04e9019e00b8343000a3fe4030c7fb20be129c8534007937e1e4c4c18005002e0d0c15d81cd1332001c03082f11b02011c04b86d080c3005c1a182bb10962af405f8697100621ec38c857b019a44744548fae800f050c1b391b506721a8a002c01706860aec03084a1094e1a7c34c835306a23da41d284111476046c1aa8d950012001c0b283db00ce16bc2db814710ca001484680fb157a049c38d8d930225049e00b850281f7005c1a18eb320ca03ec088c71b0a0503ee0e78a130e1628244df89991b12200c43d8c5b01f5019e50980170e16149c42581111306273c4ee911d1332019c6db411194261c2c38d81a313a2277c4e08985112e15fc033c86f1842296c5354061802e0d0c03085b50b62212c11086a7005a22ca030c01706860aec03384fd148e212c3ed85b71f9e395c08d8353069a087c30b8061157a044c38d80ab015e2192033c21906a20944353400d802e0d0c254852d118a16cc0338107001a436a083cfcf1cae27cc2c189ce801b13f410c8fdd04a20d3c6b3827f001903d600b834301ea041c08b40f58b46005c1a182210d4e025c4fd407180ce005c1a18071022e168c3fd4071802e0d0c03382bb022201240a381450bae09dc86288b300e203d40048ff90d0d044600b8343022208845934111802e0d0c03382bb0b6e1c244258011137e04442538ae10b6a27742f98127157a02fc7fc856313321e9c1868b0e824f02c4089411180ce005c1a18009043e299c0d64067802e0d0c083806713ba14b425485b7002e0d0c46285f30222001c0b9816702e2273c09d834d0a9211142318a7901de028c18380f7006a25aa088c8c5002e0d0c08890db05ae3f3c0948360822328747e7907b024e0864128827f069d019e2548013002e0d0c0888011118a186c30b821f0a4a403c354802d00ce0d3a088c0170686041e4fd8041822a043c29684a9008a4754807804d092e0022008c01706860044083804101e9041e42591b10b66104425084a90576439a07ac9cf017e212c00b834301ea041c20883c7094e2b844cc85b513ba17cc6c6830b0056260a083c01706860aec05f884b149e0d4c8738983043e131c2da85f30c2e3fe44ee89990616363207ac017068612a4462812902e210440a6800c8023005c1a181070082004407a40419cae01042e988008023028c2db801706861c244e7801115822b842088a4f022103d64258017068603d408385b7139e005c1a184a9118a04a4208812f029a185c09d89dc829b087c80784d5210504be00b8343020e04a420888c5025e0d4c10f861682770ab415982bb13062664462830b0be603bc5978463104d04be083884b13ba273c00b8343157a12a446285f3025210441a68a4f0a921114231811101dd04a646286071bce025c8a84011802e0d0c0a28113118a004452784110236181c0b04113939e028c88e8709158202bc088c34313060c3c18589bf00ca26647008a00820f212c00b83430e1616cc25084a905762af452080a306aa3a746ca89bf13060c3c56440f585762af2079c59508ad0396284842881bf175400040cb974a0002064c1a5068902a62eb80008077005c01d409d983a0002044c4fd09e21982041c11700010206290826080cf1ba46e540418a4210448d884a71cae16d408d9130800b051c1d1400393de41544e540018392000401d8ad500ce26d4002897913c6000c4f4808910e22c24187870b008201ce1aa8d1905990106000803b15aa019c4da800512f2020c4d189e30082086400189e90d7602244388abf0e12321c2db8c1f152e2712020c00313d2000401d8ad50d7615f201dc9e3000627a401d86bb01be279201dc9e500ce26d400289790106268c00189e9029a258401d86c50d8e0094744804100e61bb43778903020e3162039c67f1c6601cc0ec8c9480e70d2c1a782bb020e11d4004403b80ce26d400289790106268c00189e912c202244388b09061e000438586710ce606c40dc81c3059a044c1aa813b08121d12002c96100e605344c7803b000a000c4f48067136a0e9c4d1815f1ba900ee13089c500ce26d401d89e1131e17c443d879110de296c186800500021c2c17780bf01020d542008177064631aa040c0730e92000c4f4809d13c5)) (q (ReplayFast.packedGroup 6 0x1094196876d02f2002212bc0350076261485085b70b7625ec2cb87f912fe397c79c8171080a057c0de40e780220c2c4558c430076261435580e7050e095c387871105d20a9415388470d1e2254420897f05b20f9c4bb857f0ac90a1e008830b18860a1c41083e712fd0a1e5098c43231200d4008830b0076261417580e714fa25ec2cb89430f9e1b3a12bcc4300220c2c01d8b0701ce26140228a13060e211c44a88390f16210401a82570e1a25fc1f38465080a25dc00486f70afe060c14380bf15ba0bd42368b60850f0f9c4bb87f918d625ec02880a3029e14f212bc01106161c4c2898515104216744bf41018b1e00d414382890202002400a8143065905e60bc825685130344143c58f1bb1094601a8b42808b00ec02241dd8522094486e4045850e047c008830b03ba3e2426c86ab14260fbc62181112166160c02286bb000a260c2dd8ea31102222c55c88531cfe322c4bf84ed07ce2a1431f404583ba284c1438c43022242cc01a818900220c2c7c4830701ce25fc23883e7080a25dc53e805d017e0114245428780220c2c6218a1312fe00d48c48031080e01320eec3071426310c008830b12f6063c0ee80e71a4e07be01a850d0b2e31342778c8483bb00441858a1312f61f3c34491ad02fe077462191891425077602691c90a160c0a0eac25902be05ac0dcc17f038503fe44680b705a500de07f88690cc500467ef8037188626541f3839d10420ed40088355132200ec7c4896f14260fbc8c480e921660504002899909023a3c5d38b9f053e45ec36e86db02a613b20a0c39703f9004650980110312060c6218035060e3f7c8c48031009a05044ca40118022265200aceb30ca50046008803b006e2644621803514260c1c1f388211fbe4624018840501d2013420381fd00ba1db400a84248023264c5098c43006a0c1c1968011132a284c6218111216600dc4c8803b1f1200d418383e7080a208402e820900b602fc56e8a7d0012039c775816382d61a82008cc43006a0c1c3558995080a00dc4c88a13188604448598583006a0f9c410839d21de017410480ad00b602fc79c8563029220fc0d18ad90021050623281d4806f058c2868c43006a284c2cb8657060e050401b80d10f12002201bc141006e1a0c4ca4037988600d42cb83071426063c72f8203132606e44ca846d006d05066218a13060e058c28680350b2e195c0ee800901a20a1c140814103dd0a1e62180351426165c0b1850d03ba00244ca81d9091a00dc228899282c7310c5098307050e058a0eec1dd13290a1e0cc89950503165c0c7803507ce076423680371cbd058e2cb8035031e195c4ca83e7048e397c12c816284fb1dac0ac866880bb42cc7ef820b0c6224dc2808c43006a0104183840504fa05f402e427d8b02156431880bf1e720a04185839d04f90a062ac8f39017e2a1413ecceb1082214431e815f0b6e00020bec03508a2016c018405d806a1194318867100ba463a0a7c03508ca111c6a584630916053c02ec06909e201720a7c631234d0076928863d0c8200742de814f02f909d60b680810f0109ce15f806484e303ec079426f8ee21d0a079c0e9006a03ca133c0810c3907861598353022a020c0048ec503c20a5c140426182ee1d1211cc177047102f65af80bc84bb020c0de425b8be6070a12cc17302f2013212bc115030e092e1a68715037909060bb8b32847f10fc458423b88a207f402dc18900b508e60af81c28457077c42a41ff83fe3a0a0fcc1a303f108a65099197141d08960ab871683ff1d040c68e8883f706343a241f9831a0132064c92704ee03220fbc57b17d228320fac7410e7e063453a41f383863fbc00041f199aa29cc82781bc83db277407789ce83d318c438c8cf1117225f44aa825712e907562038008839b0f544aa41cb83ca22420dac17b036903c62fb80f0825f0f1c097411b85a23fa207ec11b01f9072602391d4800316cc00041c38b5a00020dec5af000106b624180008357128c00041a78ba600020d1c5db000106762d1800082130424000410f821e000208ac1150001066e2d28000832f16840004193893a00020c6c5d90001061e305800082ff181c000417b8c0a00020bcc5d1000105de2e7800082e71734000416d8b9600020b5c4a70001059e24c800082cb12a40004161894200020afc84b0001055e293800082ab1c9c0028c90829b1c9c0028730828f1c9c0028b44828b0a741af410b8616042a09dc5950c9d008e20b8022825f0c6c53d4129800a06aa093c24b197101de2ca80768237165c0e5403990ce00e208bc04b2439044e1e7840a8223165415e410786123a4a005c01b001503ee28f864481eb16442ee40cd879248aa055c32303a9025e2f3843280e31afc8b7406788a2141a020cc4914260c1c020830f0a3a26ea030c5b1000101066248a13060e00d4020897e808b11440568c6a8083077c2428ab7048e378c61c40178e461d42008c00513323f8c396400d859601f444940078a1e122a002c00515f6005c7a840058002005c1a18005022a003415d81170442001c3548ab11b0229c42538411214e0faa003c01706860014020800d0576045c38d8007022a043c17280108083001400b8343001a045c15d8115021e03d44fd8011808a393c2d590d71bd201340048c451415003600b8343000a0104003c9fb0e36) (q (ReplayFast.packedGroup 6 0x1b4c4dc89c913ae27dc10b8895160a36dc4b2830d164a264a10bc9f70a2a15fc36e86db134e3fac4dc86d3045a18c410b85670a221f1c41589650dfe2c944c9830d054636dc6d5887110de21ec21b8abf162a1e442b28d9f2222100a12ec16109ad096e00f89c88203001c08089f6800f001c12bc58b13ee259423988d0849b0f9c4b2400793fa27dc003801f139225944dc8cef134e275c5eb8895160a36dc125c30d016e264a003c00713ee2594122c4730b16106c51b8611122e14a42ba8dd3057640cc06a82791b960d4a003c007003e08be4fb89d7139215fc020871910de2ae4046821f816e2592064c389055a3d02003c9f7048225941c482ad06463e1c01a82dd1e5a032412780af0de611b4226800683e31aec0f84057855a0e2402b8b63045e14ac110841c820305dc0808245030e05fc304803300120e34087821f04ee1aa40b282ba83e305dc0f8810280af0e2402b42458dce1b941228187001104e65eb874f01ea04e20c1c6bb030600cc0af81ad037904060bb82450c120402122c6e70dca002408a806102c21a6474c422f96c608bc29586870442247a116c7230271085e30086b5083e04e2061c60101863632019ca53006504060bb810102c20594744804d0122082e08788b283e3058486341018ff608e207ac6bb01ea05dc130810102c23a220f4cb250ada09fc11541d994362b9c269803e823b0aac112410982be2892081c17b02ee055c0e140b1821e3afa050c0250e72043c12540979742057c15981770dea009439c810f069a429c0bf91ef00c100e601c82408123057c12e408d937227e44fe82571325007e01d801e80a326844c6835716d60e9c1168c22803f082c00f8051032a1dc456d82710141014601d89fd01020474046809100a2161c06f8551023a025c44a8c5f160a26e4105801f0082028c08e89ed03d22f544d340978be6037c6ac844f0b0e154447b8b910161024602880df1ab2113c2c38551023a07c404b820b003e06f40818f6301221bcc0848be9042e09bc53284191a920d5436989a70e46334421a4051823a0234105801f00820ed438c8871023a21bc55c87ad01be01447f5875083ab05940ea4051a0561c8c2f98051074240ac0de83ad21d90476040801f01be385c744826e803f020400f40b7863a147200fc01f0bbe16441d587168073043c012401f8076164c2ef801f0a3e0f8c04b8d59016e113c058811d0bbe0f8c6ac844f016202dc04b804d0a3e164c01c8a53042e1a8c0bd8bd1037a40147b1411d83e2013415d8e89042a0d2c0bd8687095a070a00fc01f04ce27f200fc5930bbe099c00f81d90102164c2ef820b0b32385c2a780b7009a113c880824d016230144fb811d12c90766040803986ee385c17b8e98803f164c2ef81f10102082c2c980110bbe166470b854f1d1207642278745003e093c12282bb01621c6401c88f310de01ac55c906914e6096c8d7420b8076082a0f8c08103e215420f9d1ef06f507c604081f303e2153a140c9a5192e2f5a13ec41f19da1d320dcce73134106ae0d581b884af0ecc423423d80761dc206ec45901b9082e04080df0eb21dc475b8ec909a6434a0ebc71503ae29b20ecc6cd009a307c2a881430e8907562278e38833305ac0e1418382ca1a820bec07d162d05c60c182888047165408883e7006a063c01187f882df248c0b1413b8ed604ec569842f151d058e10c8fdd08220674841414f831e03d4208814f06fe449a0a7c18f04b204040b08e9d00020132080d00f1c9e00240af8187038503d60b581c91c9e0752056c6dd0b5101762d38c8b0b521d32022c6e502c500ce07a86a080230044185805d12e2310c10580ad06aa284c183803507ce00cc4bd818f0b2e1fe40ee82571cbe3ce42128171069e21f410181d905022b740cc848d087a19540de403384160044185803302de42ca019c0110616310c10583e712ee16045428a13007626140228983000a22ac1f783070a2a16ec019823d1fbe2e4c420814e80bb310c008830b007626140228983000a082c50983ef077605f4859803507ce25dc28a857f020225ec2dd805d08c200cc3bb8c1484af00d41f38597225a397a0eec18f0b2e019a0b7c0e912f904ee3b590dd0e8e0a440ac40f582c20132011ce5f02e205bc07a804d0276008c89340ad815a05f6008830b1fbe03a44bf40ad80220c2c0ee8983008b310c01a801106160114509830712fe25f412b83e7231210140a081890ce211440be80ad1e72068c0a4425780220c2c6218a1312fa46240fe41dd80220c2c0ee810112f507be55c8b37184e18ba080ca13031e310c008830b060e165c4bf806712f900560c78597189a1fe400a81ef020107766218011061600ec4c2871b2166284c18386310b0616ec3988fdf110e20e4420897f07ce25dc028814f1bf105e6127820681cf183423c86810ae20764295408f831e023c3644045808a3f7a047c76b03ba1b34267827c8003043c459814902be02b40b28000808b310c008830b01ce25fc5098d27008a0c1c047805b806a165c2328405231e00241048add00b5023e6218a1303120c1c033c035189a3764202808f08da019a073c0e700220c2c01d8d2881cf310c07382712165039e008830b188600ec4c280450d56284c183853301ce1af469386bb0312260c01a810104ae0e941dd89711d3a) (ReplayFast.packedGroup 6 0x96c2c1803f0ee221c4437887910f62afc58488530f22264c4eb83b3061a2d1c02f8e071b3e032c38591cb046625f204bc7f3117d01fe01f80070ee21b0c00389ec807f00fc4dd801f000e00fc05d89ef012e272c2f88cf1132a259c03f8040817700fc4dd886f1572025c0038195007e3f843b88bd7019226a204bc9f7007f001c00f809701ea00fc4d889b70b0602ec44a8b050e320104055895a81772674003819519da0b4405d833f03d204746b0403f807e03060ab859c809f347485e403f81ea025c003801f076a030444a8b050e320104186803f15ce013c266403f804a1b141cd83b9007e255a07ac007012e09344dc83b501822254582824b0e3103060ca828102363b040dc4097800e1dc404b81ff000e1dc404b80c11d05025e12680070ee2025c064ce8303fe03060d18024812f001c3b88097034606347448741003e08bc026824f0192259204bc01f012e08ba05dc19519da2c6c1d0874c812f001c1c4826e80f305ec0ab862880db0c1c0088d9b20ed00e61688fa9135d004e08a81870379001e01c800700da01e40098097030101b62c585291e2e01b204bc0790072001c155806d12cd01e600381b50071001e0098039011202ec0c080bb0026001c01c80790d76162c60480971a2e1b0c3388c170e760b6c2288341027e00d411a40bb800e00e40f880788113162c239810080f3004c20c8039000e01e44b380891406004453282d11fc21d3c44a889318be1eb44bf89bb132a26a45498b6b06ae23ba044c0ab000d01e62c58b1d08e61a0c4478efb001e1b1c012815903160222009c00701ea00e40098157174101b62398b851255004e009806d12cd004e0368a0300da26ec0368fe1002600e4003858b13fe26544bf90630e421d3c44a878b0d2e02fc01a894300f1025e3a287250ce501e60bd8103047e15da036c0390b16001c098852908b60aec744806c8027004c003406d88e609140d4827a8073001c01c806d009f010403c81510d8a116c027407f9f1607148b28143194a00941314079860e0f54624861502a201240fe406d80da280c0368039016e25b2036c079045a001c03686bb007205dc130805106aa329c03f8097051a21c44378b090f5a2ae412480bb207e03044ce8d1917ed0306146886f15722f5c4d440bb8e9625fc2fc89a8812f05dc35d805104c219c468b834108a2457409f8f170e2e057c0cd821d170901fe35d801f1f7630240af89cb090a1c5a03cc00701ea01b601c800700da01e44ce89bb016e02ec51a4079807201b400f807f13b6268436a8bd7112a2764582807880ff001c01c806d045a007c04b8db710de2ae403f902f215901fe05d807f206a26ac06d8bd680ff211c1d28a8d090a2c94514822b0fea1c5c13c846d067a01fa05dc2ab021206fc0f1893e812f347485e8895160a272c03cc0b703a101b6003803900f201b4378828d10de2ae404b872113fd025e03681770dea41b485685f3074a0284130838b1d12143c22d84d70326059c0488cc703c101e600f89cb00db025c05d4039800e00e400880ab20ed0146287845b04b900e6003801f0072014403689c113a2277c4cd8db710e22c244d780791a2e167c4c2406d80a2106401c8007003e08b40608895160a1c640f3803d00d90306028822d000e00e419f88f70da617cc35d86a302ee09841218183034a345a036c99f13160a8c03c8d1712ea06c41ab8b6b16221fc437f8ab90271014600380f50073001c00f8039136227046768b1b137a26cc6db886f15720cfc423883702ee1bd41d285f3014202ea01cc0070c62007c03682d1083200e446d8a0713a2112c4ef899b135e36dc151887110de21ec28d80ed14b61e447578c0d018204aa01cc2d1003e03e401e8039067d00f644a889318be1e2c58287ad03a236dc3d48051015625da01cc2d1003e106407c86d50db61b7401c88d313b6265c4d586150a2a36dc06182a303fa21c4437887b015a1e7c08f87ad14b61e443e087e30f423abc6068125007a067c10740f985a234740e080ab12b901b600f806d13a2277c6db887116122afc2bf844b01f1080636c8d2d066616143608829018210dc2b240f9800e266c00f89d10dea05dc05d8013004a1ce44c2810f031605240518b35178e14f2036c0070dea18c400f872702ee004c05d80250e72047c087806d0e121c2c3908b0711a627344ed906b0afe36dc438887b157e2c243c88233031605240518da30a7a12f42e4406d800e02ec00981770dea18c400f8039038201b44cb898d1b6e21bc55c8847106e0e942f980a08177477c130406d82ee007c1d9874f112a317c3c58b051b6e1c640e889770af600d440790fb1286073c05f8341008e043c0c580f901462cd40d88675040211440368de30175070645d89cd138625d44c5829b07662a4c3a788951126226c3c58b050a361e4487d87190182156c076812b891e1a543e5812a8073347436a86db0dba34a44ed8997044e36dc061886f0b0a296c3ee83cb101d004e0bb82ad0712185401c824115962bf413b86c516021a1c00984ad00c104060ab817b0ae1001e003810101cf162c4fb896508e6039c45a856e820304044fe407b80da081410381c100f504ae14283af0256444210bcb2512c904060808217137208b400f89c91fd6275c3a78895160a36dc4fb824b8496259210bc101003e)))) (q (q (ReplayFast.packedGroup 6 0x39fc03f899280e72724039897d008227dc1a38965013a36dc047409d800e00144dc89fb119621c44378b0515b22ae411b80311ada0cac3ca80e707f6275a048c00713f501fe5d0815f18a208840f990a680e700ec4fb800712fa01a44fd89fd00fe264c837805b00e636dc4b2808f87ce275a039c007000a27ec465887110de2b6455c8d6d065639fc25881ef00e501fe03f857f11ba275a03fc00713f61c64438807d023a269a039c08913ad01a6008840f04e5019e00285bb05860b04589853a80b700141ba85c5014e28fa029c0050e3221bc58a8ab907a2024a021c0391366009c4c64039800a2c5452d8ab90a2a1bf459b83d109621e5c317810b131100ce0e18165012100c60038005137227ec46c8a4a804b2a4412c4005800e0012010c57b03ee28cc069831b00861ec200ec5f701de36dc231886f171e19f2003c03b003a25b401281d9003a023c0128021000e050c7c8400780420074003840f1405008600e896d003a280c008801d130a023c01981b30e3221bc58a887710c621c43d689d1000e0c940188a0713360a6c01289f511b6462401a83e703fa05040fc840508ca277c2258253023e06243a2815f00ce1aac02d806900a626bc168803907da146c076820108420a0c38285010a0a0824010814480a7027427a80b0806709c40124031804a0074047803102063e42018c025003a26144cd829b0022023c0038b4903661c644388b09231201cc082402593fa00760038053003a0e4c01281510d8a07ea012c01d0056001a00ec02500a6023c095813f011e014c06f8025006200cc44a807f108204ac168889910a620e4003831b07de462420780351396160c4d4897f13fe0a74673806f1e9a276400185151a9602fc23181fd031203dc051853d088e37dc00e407f800e1aec081807f02b2454a019c02500a6023c0958033027d01fe18d80450ce20f3c5a784511e2d00ce0478053004a04ac0039189081e07e401980db05a21d342f98f4d02ae33e2019c0070d7607d42078103190e04ec53a8395072e10340b080330446415c8028a1d03ae0662018c031011e001c012840f13dd00c60128053011e050c0ad40258022037c012803100fe225458287190b06257203fc08f004a3584092807f135215a4060902a80ff00c4012812500a6032405081f90e6e25a4760895f1ac601fc49540a1811e009409280531e8e02844b44031804a023c4b14025824a004406f8053011e001c065918903f200940188895160a1c64506858307ce272a018c5690be617dc09c81570b1e06f40e18a77126e0a2c0188250827326344ed8cd3134100960038053231207e401a80cb064a049400880df011e0e0c064809f1e8e160c01287190312043c438886f065a05245848ab9014602844cb8981166a06c410382030826319c27f40cb824a004406f8053011e001c4f8918903f204e44378ab9019602847a3413994420f9c4f740a1819220dc42385f3074a0282092c0530206023c092813e82071aec003810303f2063409c4125800e462409240df80a6020406f8d2a82b712d44bd4159800e462401a8c090ce208ec2288ff88257001c40682b30256043c08a80251e8e07e40ce819704220854004808308d232b20a1c007101a0acc095810f10fe0094339413f9ac22562092c1f9024904ee09d800706321aec61d8c8714ea0e54206815b1d6a1f4209dc0070706086a09cc16302d60722092c141190d02c60038383016206f2050c737014104160fc8c8680a72594082812500a627da098c3cf169d04ae00383c711a90496082808f000e04944d38d61081e27da092c9f7023b38044b2406f81a604740b8823100dd047618a858f0a5628ca082c0070056264c08289a7011e00446b089f707ce0ed47a287aa820b001c0158105002225944fc808f13da001c08e809f0b061c644378ab9106e3d141f389f6823b001c192838301be02043a280351c2e1b34148817882371c8c5ef8cb105460eec1324105820a040e003838302064404105815e820b001c0d1818d14a6013410c816e8207001c1c18745220202740b2816b0d3a0aec20888d4820302040ea40cb94b22692047c0070f9e259408080cb0af6023c00340cb800e1f3c06540f5864a077206cc3cb17bd032e06589f6811f023c09d40cb93fa036407a817701960c1c080897d04e6077c003876b05c600d409d82470d99032e06c80f5000e1c644378ab91afa25f40bb80070ed633bc4fc8be5106e0e942f9810301960c640828eb50e7e132411c410992ea14544bb40d982ee001c6be80f5000e1dac00880070e3221bc55c893b01b1040e49d8006820335f400340f582ee0b8400340cb8246269a003c03b000d031e3dc862f018e1f0a05dc98b0b06264203fcbc30575015e1148cf0807f0f9c4ad401f8396057a003c0070ee200fc36189f7007e001c3b886c3137201fc00f8057112a2c144e48cf101ea259418383d480af01fc01f8007032a096c05d8bd70196269c02b804119e221bc52d8965145e29bc4c9906f1069032e003819501762f5c12d803f0ee204044eb8f45134e1d4c15980cb074a01046c680bf060a077c4b24101800e06544c98f4517d502ee3698217000e0654369807f04b600fc3b880f510de02ec52d8993019625f440781cf1e3503e652688aa81eb17c44c940bb800e065436e86db00fe) (q (ReplayFast.packedGroup 6 0x44c09783631d3a07940b98ff902be06aa00dc003004603d40024007883611cc3088884800b00ec00180050022008c00d80ef01a6039c0868067076a032c0bb871910de2ae402f815b03e6161441480cb01d2037c00384370345001600d80e7000601a4001801b01a6008c46e80e90196037c002806e803700ec00d407d8c4e2c74239858f15521bb431086ea803701f400d8011060e0734001407d803601a4001401b80ce0ed4086800307de008c38c801b12f625dc07880e912e9006e0338003021a0fbc03e809f12c60ed438c88711612006401180e910de296c55c887115b2006c4c680f11315027e001810d01ee019c01183b50e3201f418d83ef01d2068415983c715d2044c82981cb1ff2039422880e301c2101c67d407d80ce0ed438c886f157221c45848ad90006008c08683ef01d2103c0d0809f003201f44c889d500f239fc0f7407d80ce0ed438c88711612000c011840f00320fbc08680e90342027c03e886f14b62ae456c8abf01e216ec03c815b014e07c469780c6803739fc0ec801a814711cc5c286d70179019e0608002803704e40aa801582b618bc87c84b0801b0f9c001c0db00060034008897f01fe09ca006c97f12ce000c0188067132a0a6c08c8651002a276400680cd003618042ff80eb0242138435c8373026e05042bd80a3006a36ca08cc05b0231048632880310dfa046613a89ca81d739fc1e088950f162c1487d855d0e31033632880011fc1019e4b38003098200c200dc03103ae019a00cc019003603aa00ac967001a00c400183250b1a033400a4079827206940c184b0801b25fc4b380790062000c2608995135219444ec807d03f20eec00687fd0aba43ea03cc559000618c401d80791406265409f89a880f301e400140ff898227da000c325031e053c35f8d2704b20e040004015864a005200bc601077e005a066c15702f6063c0b680ff002619840e180cd09d60022037c03b019d000e4b3803b01b625fc4f783ef000601bc0868011023203e438c887110de21e456c8ab910a60554090813b013e03c475185bb131a1adc0f881391cfe1dd209dc003021a01bc090801101e600c2090c01102321c644388ad902aa21e4429886f157203e401883ef006a163c1388171013e16ec0a681f106e606943ba87c504aa190c004850114310466018858304e2027a037c97f01b627bc008806f03f226a2037c0110062160c033c2711395000e01d897f13de036c0018de113ee076c08682e7076a0ca41f780f3013e16ec03389d91e9a0484747816302b607046d187b5059204ec0ee400393ee0434173806f01e627bc1da89cb135216ec03e8dd1107e213c4498887024a369c0b18839077a34bc08c800282f33d340bc41db821a036c0fa8de1076a1c641f781db013e27bc07889d883eb0fbc0ed806f141a1c640d0c87100fa07d44d240bb93123f8c05d81a083ff11ac65641fd964a28a418e8bab10e5026604c8984829b1e340a641fb936222ec013898a83af36dc55d81108133033c4d789d113be01f404c417d83921e5a09fc07d11261ff414e83bb02fa04fc64681d683f301f45634129834204a40fbc0f1136507d64cf805d01e2268200ec3c716950016002801c807b001401e41ef800a07ba0f9c0050b4d07b6002827c800f001c0f641f1800a1a2a0f4c0050fc1078e00283b083c300141fd4129800e04a20eec005173d0436003810c83b3001442441d7800a180a0eac0050d3507260028b36838b001432641c1800a09a20dec0071f9506e600384428367001428d41b1800e12020d4c005067d0696002832a8347001411341a1800a2d920cfc005215906760028a928337001c7534199800e482a0cbc0071f310636003911c8313001483c4187800a3a520c1c0051d150606002907282f300148364177800e3d3a0b7c0071ee505ae0038f9482cb001c7f64163800a3daa0aec0051ef1056e0028d9c82b300146d54153800a3a320a8c0051cf905160028aee8287001431b4141800a36fa09fc005078504ee0028152827300146b64137800a1b2a095c0051495049e0028afe824b00146794121800a320a08ec00711ad0446002874c821700143a74105800e1dba081c007140903de003876c81df001c4cc40ed800e26fa073c0071305037e00389ce81b7001c50040d3800e27ca067c0071411032e00389dc8193001c36440b1800a1cb204ec0050e5d01ce003896a80bb001c4d6403193ee008e01d89fd000a25f403980910046232c4f6812701620ed44eb871911f621c44378b050da61bec56c8ab91852085c5f88d6d132616fc258805c80472594048897d00e600c404e89a700fa008c44980c8813b01cc0b680810139008e4658965012225f403e82d51032221c01180b718be26e403b8992819300140b680810d561bec3a780a11fd6103c806403192ca25f4064889315b2008c01840c992ca008c05b808c816317cc5e88f44814f2684700898c8143004c022c0450e39027600981a0811f2ae400283b316821d3c57f815d0aba1c7a03bc3b3026d008e039832502221fe401a802308ca033c03b800880ff103c4b2407393ee2724003800500e627ec7a189ed12fa160c5b289b900d2001c00289fb1e8627b42c18cf1024221c44d38ad9052635b41958347000e00144fd887115b21cc41aa832710de2ae46ce868b2396) (ReplayFast.packedGroup 6 0x2b640b58abf0036244c02785c5001607b42f985b7006e00fc0cd8060806f00e4001801701d200a401881d110de2ae44388abf0036008c56c891302d6013c2e28036807f000435581990ce6116c22881c7037e06b402640398006005c014802308e63bec1f48b1d09fa028c36980e90112055c0868a81156606a2011c0010006005c03880e90052030401684190062074459f887110de2afc56c8ab914b6006c4ab80230d56349c08f8037801639d44ad40238002005c338867308b611440df804d02be28c40d6811f157a002c05f8b7a8017000c00b80e9135e008c0054031800202ac00b402d800200440af81e5037e19fc5d680b2802f00ec014803711b200c401c804110e22b647da816b02ba00b400b8c0e8073000401880fd12c900c601b88d9000602240868031139236bc4f64031806e236401480310832000c5e88aa50be602fc0c091d7112a06e43c58cb1134d00de01c803f0082010c01b8964808700e401f8029008221c456c89a71cea26e2020c78f0e3100de355803f007200c40148105000621c456c8fb50b6e3d0c0008597006a0c8c03d80370d46061442f403f849a000a01cc0010006020408087fe806300a410f8002801700a44ce899f13423d540a8800a805b079c73a8022805300040148003005a00ac00080c906222cfc018402d800200a4001802d06221afc35e81ea80630004189801f803e2892016c001005601fc0014029800200ac1558027000219c43168672804f00a40004023826a267a003c0070001005e09b81330e3221c455f801b10de2ae43d18ad9134e39d41b289b31362005c28a809303821b8410681e2801f07240e240038076000a006c00108ba02e42ca8d390aae026c0ba802d055d000e06d8a03000227dc001919712cd000e00189f7119e26a44dd902f001e376c00689d904ea272c14685150afe21c44378187028a014c56c8ab900aa0b1a00cc0ab0001001e0408006801f26a44dd902f13de0d740438143152900360ab80108007280c007800100060e441dc4003800227dc0068019042605cc13a80030a1e3f8418185f3022222544e58b050519006600689a9076a1c644378ab902c60eec00c839d20150066000800d076a1c644378ab901ee27dc1898023042605e4693801902c21a847618ed9200a23ac2688f6300c1008602383f68037025c45d400d800200ac00089f701f6055c1558313001a00846c280f70e32008c4378ab90035008e00083130556011c1c8813d22ca10aa00dc00106260aac0ab82130032067c1d282ff01aa064c0ff40198096349c0b0822280232894000400f80560002006c6590001001e0b6903a800b0afc000c0050002001c00880b71891001e003803b130a00044b980e7115600144be80e912ea00344bb81091b6e15fc438886f02a22b6455c8153001707540294007800e01bc00380730046037c0008041001a032c6db886f162a296c55c818d037a03b400580ef0032068a005c005001e002a00ccdc503c207544078dcd0b09003e1598b2503be28a45d5846317c50036060800480170004076800500ba065c1358bd6800f0004020800d0036008c003800f00760db44e889df133615fc6db809503460a6c09b887100b62c240058ec6801f001c011801b001a0004020800f103221c4449871900ea0ecc54186ff1b8d003e003802300360034000804115b22c240a3812b02721adc37d800f000e008c006800115b204ac381804100362c2400c8139028e1c64437887b160a1e440fd83710085003e00c836d00ea0ecc08381e9025a14dc2e34007800e00340028001008200c4239800f0e3215ec46388b500fa25b2007c00508e61a0c4388ad902561aac007859c800f0014011801b001a00040208b1d08e61b4c34181cf004e02ec0038956804f0a6c1d9819c803700ec013896d00020104011801b004e0744582886f001a00e44af88a70afe02540e481510f2d009e01381fd000900e60118027000a07f44ae40278046006c01d80010082001404c80b71535008e0028001008203a4018401b8076055c5d08a9d145e0012006c01b000200340208031000a03a44d8805b116e00ec4e080231366079c6db887110de2c1456c81390071008e000803f0009006e0008005016e256a006c001000a0a7414d899d131207f44ad40058076280c00d800d000a000450980db12fe233c4e5899520c60a6c013863b18be1e2c58280a500ee1a5c38c808f102d006e00089ba800b280c06d800100820034002816912fe0004438886f160a2b6409c88cf1376272c4ec81a502f900164b381b5000900360008041006209d4002c9ef021a0004020800512fe036c00680bb056e1c6407c8b05004e26ea006c967000201041388030800b259c00080410062043400280f301b625fc0008041076a1c644f781290b76272a002c0010321000e0b986bd00a1000601d80030036039c034801b00e6000c011801b019e039c08e8005081e03bc14d800d0196017c0c680df0e320564061887110de2ae452d81c903e618bc02c87df01b2017403280010205019614d81b30cda1b040e991a480bf03a4001401b80360044032840f0005006e00d8955003625b402f801b0006008c03380e903a221c44378ad916122ae452d801912ae07640f9895f03c218bc03c895c80bf006c0918003000a256418d818f15d2))) (q (ReplayFast.packedGroup 5 0xbc355816f0042028408a912d0049004600a800d801a27da005c0050112002c006c01912cd002e12b8005800600bc0028225001200ec0ca8013007e002a002c013002200340048005003a02c44438b0512ca0f9c00b401d80263d0a002c009007606540018013001a27b4010814b1e8600140ab80d11a190016009801100122724002801780520102002c3b500220024438886f10f221ec00e8abf1572296c429879107e20494002898c802300340138003005e005c008815f0056079401881af06720bf200bc01712c90086355804502dd005e0068015801202da006c017002600341da8009007606540109077099a272c4378015003a2ae41d98162804300ec00c8020802f000c004823d001a010c010801712cd010e1ee838f1be2010c50e402180120654009800d139227b44eb83f11375004e0098002801b27dc0ab8011001200ec0ca8021001a15644f79063139626ec4ab858300ae16ec438886f10f607c455f8ab914b61e440938004802b21bc55c887115b200244c488af1322262c0d881f102a207540a98014801b00344fb4005861a0ecc08580d7000a0212000cd9b0001010e0628000807f48fc000403d9e5a000201ccd95000100de05a800080630b74000402f855a0002016c1c7000100ae0df8000804f0c5c00040238646000200fc001062e007a007c36f0186003a005c00b12bd00760fb89b68027000405c80810b2a396c2a980a9034e113c0268fa50376020c08b4009807600041908003055a0df401382df0fae02bc724815f003a063c0b98013035610440db8008803b000400182ad06fa009c12f80f700560004190837d078e108c136801c800700ec00140178c320002001c0370062000c00b802320ee00bc039896d12b60d7401c889315b232040168968807300b4546403780462562018c02312cd00be4b28023800202ac0018017004600a652189928047005c05b8021800202ac4fb4017800200ac010801700e500860008027004201241558003060e00a40988aeb0046063c017817302fe059c030402f9ec6251c045402380020aac0018307005204c40358aeb0046005c08688dd12be258c3f385f712ba25a42dd8c7a804300041558021042500a600b89668047000405c80631da6069c06e400b92b6258c1f8895c800700ec0058003004603a406f80cf00ba00a40778165005e03b40188895007a2c140448cf101a500c607480df1af22f5c09380c1019636dc061887110de02b402c87ad14b61f043ef811a805f0004188807280530004011800b0c3201ca011c00b0121005e0178000801700ec001801701d200a401c803103a221bc55c802310e2) (q (ReplayFast.packedGroup 2 0x21c44378abf15b22ae400d80130d5602c404e85b706aa0044693895b12ba255c54f800f12d1004e338867308b600b401c8259009a0046087803703160522000c005000e00ec006800b0012000c0178023000200440148597006a010401e887110de057c56c8ab9002602c42db8347011a06242f980328027) (ReplayFast.packedGroup 1 0xc0178001012200fc0394001801a002c0028009000600bc003800112ca257c00f806d099a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2407798 : (runProg 6 (evenMask 217) (s2407798,get4 s2407798 0) p2407798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h45 h52 h56 h58 h59 h60 h64 h76 h100 h113 h120 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z527 76)
  have u36 := (R u100 Z1799 100)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2407798 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1000 u116 116),(R Z4156 u51 51),(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1610 u64 64),Z2401⟩,⟨⟨(R u1 Z370 1),Z3873,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1158,(R u100 Z1829 100),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u76 Z579 76),(R Z3961 u45 45),(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1372 u123 123),Z2011,(R u56 Z2869 56)⟩,⟨⟨Z769,Z4058,Z769,Z769⟩,Z1510,(R u60 Z2229 60),Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3632,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,Z1634,Z2425⟩,⟨⟨Z417,Z3899,Z417,Z417⟩,(R u57 Z1226 57),Z1886,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3983,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u76 Z1413 76),(R u121 Z2096 121),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z811 1),Z4080,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1532,Z2309,Z3382⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3719,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),(R u65 Z1681 65),(R Z2460 u64 64)⟩,⟨⟨Z490,Z3920,Z490,Z490⟩,Z1270,(R u6 Z1925 6),Z2787⟩,⟨⟨(R u70 Z674 70),(R Z4001 u50 50),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,Z2147,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z882,Z4101,Z882,Z882⟩,Z1552,Z2345,Z3443⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3828,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1124 7),Z1744,Z2483⟩,⟨⟨(R u76 Z558 76),Z3940,(R u76 Z558 76),(R u76 Z558 76)⟩,(R Z1319 u122 122),(R u7 Z1971 7),Z2821⟩,⟨⟨(R u71 Z714 71),(R (R Z4039 u20 20) u45 45),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,(R Z2191 u59 59),(R Z3262 u123 123)⟩,⟨⟨Z935,(R Z4132 u45 45),Z935,Z935⟩,Z1576,Z2368,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z4167,Z1004,Z1004⟩,Z1615,Z2411⟩,⟨⟨(R u1 Z383 1),Z3877,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1184 u20 20),(R u100 Z1847 100),Z2700⟩,⟨⟨Z610,(R Z3965 u50 50),Z610,Z610⟩,Z1376,(R u100 Z2038 100),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z777 76),Z4064,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1514,(R u76 Z2253 76),Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1056 u69 69),Z1638,Z2431⟩,⟨⟨(R Z442 u12 12),(R Z3906 u20 20),(R Z442 u12 12),(R Z442 u12 12)⟩,(R u57 Z1235 57),Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3987,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,(R u121 Z2104 121),Z3166⟩,⟨⟨(R u65 Z830 65),(R Z4084 u51 51),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1536,Z2317,Z3388⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3754,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),Z1698,Z2465⟩,⟨⟨(R u76 Z501 76),Z3924,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1281,(R u70 Z1941 70),(R Z2800 u120 120)⟩,⟨⟨Z682,Z4005,Z682,Z682⟩,Z1471,Z2154,Z3211⟩,⟨⟨Z892,(R Z4116 u50 50),Z892,Z892⟩,Z1562,(R Z2353 u45 45),Z3470⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3835,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),(R u100 Z1773 100),Z2487⟩,⟨⟨(R u76 Z564 76),Z3947,(R u76 Z564 76),(R u76 Z564 76)⟩,Z1325,(R u7 Z1978 7),Z2846⟩,⟨⟨(R u71 Z723 71),(R Z4043 u20 20),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,Z2198,Z3300⟩,⟨⟨Z945,(R Z4138 u45 45),Z945,Z945⟩,Z1584,Z2374,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3608,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,Z1621,Z2415⟩,⟨⟨(R u65 Z399 65),Z3881,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1200,(R (R u100 Z1851 100) u116 116),Z2722⟩,⟨⟨Z618,Z3969,Z618,Z618⟩,(R (R Z1396 u12 12) u20 20),(R Z2061 u120 120),(R u57 Z2928 57)⟩,⟨⟨Z789,Z4069,Z789,Z789⟩,Z1519,(R u100 Z2260 100),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1067 6),(R u1 Z1647 1),Z2435⟩,⟨⟨(R u76 Z451 76),Z3910,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u121 Z1252 121),(R u6 Z1912 6),(R u56 Z2757 56)⟩,⟨⟨(R u6 Z651 6),Z3993,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1451,Z2112,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z845,Z4091,Z845,Z845⟩,Z1540,(R Z2326 u125 125),Z3413⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3760,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1103 70),(R u100 Z1722 100),Z2471⟩,⟨⟨(R u76 Z507 76),(R Z3928 u51 51),(R u76 Z507 76),(R u76 Z507 76)⟩,(R Z1293 u58 58),(R u70 Z1949 70),(R Z2805 u120 120)⟩,⟨⟨(R u7 Z694 7),Z4013,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1479 u125 125),(R Z2166 u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z909,Z4122,Z909,Z909⟩,Z1566,Z2359,Z3475⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3859,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1144 71),(R u100 Z1778 100),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u76 Z568 76),Z3951,(R u76 Z568 76),(R u76 Z568 76)⟩,(R Z1346 u59 59),(R u71 Z1994 71),(R Z2853 u120 120)⟩,⟨⟨(R u71 Z730 71),Z4049,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,(R Z2217 u123 123),(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z978,Z4142,Z978,Z978⟩,Z1588,Z2381,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3615,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1039,Z1627,Z2420⟩,⟨⟨(R u65 Z408 65),Z3885,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1216,Z1880,Z2729⟩,⟨⟨(R Z627 u69 69),Z3977,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1406,(R u57 Z2074 57),(R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4075,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,Z2303,Z3375⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3710,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1074 6),(R u65 Z1670 65),Z2448⟩,⟨⟨(R u76 Z463 76),Z3914,(R u76 Z463 76),(R u76 Z463 76)⟩,(R u121 Z1260 121),(R u6 Z1920 6),(R u56 Z2768 56)⟩,⟨⟨(R u70 Z667 70),(R Z3997 u45 45),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R Z2138 u58 58),Z3199⟩,⟨⟨Z875,(R Z4095 u50 50),Z875,Z875⟩,Z1546,Z2340,Z3424⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3806,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1116 7),(R u100 Z1730 100),Z2477⟩,⟨⟨Z526,Z3936,Z526,Z526⟩,Z1303,Z1958,(R u56 Z2810 56)⟩,⟨⟨(R u7 Z701 7),(R Z4034 u20 20),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1483,Z2170,Z3247⟩,⟨⟨Z928,(R Z4126 u51 51),Z928,Z928⟩,Z1571,Z2363,Z3498⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3863,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1152 71),Z1789,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u76 Z575 76),Z3957,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1360,(R u71 Z2002 71),(R Z2857 u120 120)⟩,⟨⟨Z749,(R Z4054 u45 45),Z749,Z749⟩,Z1505,(R Z2222 u123 123),Z3319⟩,⟨⟨Z983,(R Z4148 u50 50),Z983,Z983⟩,Z1595,Z2389,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1001 u116 116),(R Z4157 u51 51),(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1612 u64 64),(R Z2404 u45 45)⟩,⟨⟨(R u1 Z373 1),Z3874,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,(R u100 Z1832 100),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z580,(R Z3962 u45 45),Z580,Z580⟩,(R Z1373 u123 123),(R u56 Z2019 56),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R u76 Z771 76),Z4061,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1511,(R u60 Z2235 60),Z3324⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3641,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),Z1635,Z2427⟩,⟨⟨Z421,Z3900,Z421,Z421⟩,(R u57 Z1229 57),Z1889,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3984,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u76 Z1415 76),(R u121 Z2098 121),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z821 65),(R Z4081 u45 45),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1533,Z2311,Z3384⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3722,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R u65 Z1684 65),(R Z2461 u64 64)⟩,⟨⟨Z493,(R Z3921 u45 45),Z493,Z493⟩,Z1272,(R u70 Z1935 70),Z2788⟩,⟨⟨(R u70 Z676 70),(R Z4002 u50 50),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,Z2148,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z884,Z4113,Z884,Z884⟩,Z1553,Z2346,Z3445⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3829,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1126 7),Z1746,Z2484⟩,⟨⟨(R u76 Z560 76),Z3942,(R u76 Z560 76),(R u76 Z560 76)⟩,(R Z1320 u122 122),(R u7 Z1973 7),Z2843⟩,⟨⟨(R u71 Z717 71),(R Z4040 u20 20),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,(R Z2193 u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z937,(R (R Z4133 u45 45) u50 50),Z937,Z937⟩,Z1578,Z2369,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1013,Z1616,Z2412⟩,⟨⟨(R u1 Z386 1),Z3878,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1190,(R (R u100 Z1848 100) u116 116),Z2707⟩,⟨⟨Z612,(R Z3966 u50 50),Z612,Z612⟩,(R u60 Z1379 60),Z2039,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z778 76),Z4066,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1516,(R u100 Z2254 100),Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1060 6),Z1639,Z2432⟩,⟨⟨(R Z443 u12 12),Z3907,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u121 Z1246 121),(R Z1900 u69 69),Z2753⟩,⟨⟨(R u6 Z647 6),Z3988,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1431,(R u121 Z2106 121),Z3178⟩,⟨⟨(R u65 Z832 65),Z4085,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1537,Z2320,Z3390⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3756,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1099 70),(R (R Z1716 u36 36) u50 50),Z2467⟩,⟨⟨(R u76 Z503 76),(R Z3925 u50 50),(R u76 Z503 76),(R u76 Z503 76)⟩,Z1286,(R u70 Z1944 70),(R Z2801 u120 120)⟩,⟨⟨Z686,Z4006,Z686,Z686⟩,(R Z1476 u125 125),Z2158,Z3231⟩,⟨⟨Z896,(R Z4117 u51 51),Z896,Z896⟩,Z1563,Z2356,Z3471⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3837,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1132,(R u100 Z1774 100),(R u57 Z2505 57)⟩,⟨⟨(R u76 Z565 76),Z3948,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1328,(R u71 Z1988 71),Z2847⟩,⟨⟨(R u71 Z726 71),(R Z4046 u20 20),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,Z2201,Z3306⟩,⟨⟨Z947,(R Z4139 u45 45),Z947,Z947⟩,Z1585,Z2377,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1034,Z1622,Z2416⟩,⟨⟨(R u65 Z402 65),Z3882,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1212 u120 120),Z1852,Z2723⟩,⟨⟨Z619,Z3970,Z619,Z619⟩,Z1402,Z2064,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z792,(R Z4070 u50 50),Z792,Z792⟩,Z1520,(R u76 Z2262 76),Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1069 6),(R u1 Z1650 1),Z2436⟩,⟨⟨Z453,Z3911,Z453,Z453⟩,(R u121 Z1255 121),(R u6 Z1914 6),Z2761⟩,⟨⟨(R u6 Z653 6),Z3994,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1452,Z2117,(R Z3183 u58 58)⟩,⟨⟨(R (R Z868 u20 20) u50 50),Z4092,(R (R Z868 u20 20) u50 50),(R (R Z868 u20 20) u50 50)⟩,Z1541,(R Z2327 u125 125),Z3415⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3762,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1105,Z1724,Z2473⟩,⟨⟨(R u76 Z510 76),Z3929,(R u76 Z510 76),(R u76 Z510 76)⟩,(R Z1294 u58 58),(R u70 Z1950 70),Z2806⟩,⟨⟨(R u7 Z695 7),Z4014,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1480 u125 125),(R Z2167 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z921 u20 20) u51 51),(R Z4123 u45 45),(R (R Z921 u20 20) u51 51),(R (R Z921 u20 20) u51 51)⟩,Z1567,Z2360,Z3488⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3860,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1146 71),(R u100 Z1780 100),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u76 Z569 76),Z3952,(R u76 Z569 76),(R u76 Z569 76)⟩,(R Z1347 u59 59),(R u71 Z1997 71),(R Z2854 u120 120)⟩,⟨⟨(R u71 Z732 71),Z4050,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,(R Z2219 u123 123),(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z979,Z4145,Z979,Z979⟩,Z1589,Z2382,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3616,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1041,Z1628,Z2421⟩,⟨⟨(R u65 Z409 65),Z3886,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1220 57),Z1881,Z2730⟩,⟨⟨(R Z628 u69 69),Z3978,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u76 Z1407 76),(R u57 Z2078 57),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z804 1),Z4076,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2304,Z3376⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3713,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1076 6),(R u65 Z1673 65),Z2450⟩,⟨⟨Z466,Z3917,Z466,Z466⟩,(R u121 Z1261 121),(R u6 Z1921 6),Z2784⟩,⟨⟨(R u70 Z668 70),(R Z3998 u45 45),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R Z2140 u58 58),Z3200⟩,⟨⟨Z876,(R Z4096 u51 51),Z876,Z876⟩,Z1547,Z2341,Z3425⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3823,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1118 7),(R u100 Z1731 100),Z2478⟩,⟨⟨(R u76 Z554 76),Z3937,(R u76 Z554 76),(R u76 Z554 76)⟩,Z1312,(R u7 Z1965 7),(R u56 Z2814 56)⟩,⟨⟨(R u7 Z703 7),(R Z4035 u20 20),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1484,Z2174,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z929,Z4127,Z929,Z929⟩,Z1572,Z2365,Z3500⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3864,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1153 71),Z1798,Z2639⟩,⟨⟨(R u76 Z576 76),Z3958,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1365,(R u71 Z2003 71),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z755,Z4055,Z755,Z755⟩,Z1506,Z2223,Z3320⟩,⟨⟨Z985,(R Z4151 u50 50),Z985,Z985⟩,Z1599,Z2390,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3581,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1002 u116 116),Z4160,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R Z1613 u64 64),Z2409⟩,⟨⟨(R u1 Z376 1),Z3875,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u56 Z1172 56),(R u100 Z1834 100),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3963,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1374 u123 123),(R u56 Z2025 56),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u76 Z772 76),Z4062,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1512,Z2250,Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3642,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),Z1636,Z2429⟩,⟨⟨Z431,Z3902,Z431,Z431⟩,(R u57 Z1231 57),Z1890,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z641 6),Z3985,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u76 Z1418 76),(R u121 Z2100 121),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z824 65),Z4082,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2313,Z3385⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3724,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1093 70),(R Z1687 u113 113),Z2462⟩,⟨⟨(R Z495 u12 12),(R Z3922 u45 45),(R Z495 u12 12),(R Z495 u12 12)⟩,Z1275,(R u70 Z1938 70),Z2796⟩,⟨⟨(R u70 Z677 70),(R Z4003 u51 51),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,Z2150,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z886,(R Z4114 u45 45),Z886,Z886⟩,Z1555,Z2348,Z3446⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3830,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1127 7),Z1757,Z2485⟩,⟨⟨(R u76 Z562 76),(R Z3945 u20 20),(R u76 Z562 76),(R u76 Z562 76)⟩,(R Z1321 u122 122),(R u7 Z1976 7),Z2844⟩,⟨⟨(R u71 Z720 71),(R (R Z4041 u20 20) u50 50),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R Z2194 u59 59),Z3293⟩,⟨⟨Z939,(R (R Z4134 u45 45) u51 51),Z939,Z939⟩,Z1579,Z2371,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,Z1617,Z2413⟩,⟨⟨Z391,Z3879,Z391,Z391⟩,Z1191,(R (R u100 Z1849 100) u116 116),Z2713⟩,⟨⟨Z613,(R Z3967 u51 51),Z613,Z613⟩,(R u60 Z1382 60),(R u100 Z2042 100),(R u57 Z2926 57)⟩,⟨⟨Z781,Z4067,Z781,Z781⟩,Z1517,(R u76 Z2256 76),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1063 6),Z1640,Z2433⟩,⟨⟨(R u76 Z448 76),Z3908,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u121 Z1249 121),(R Z1901 u69 69),(R u56 Z2755 56)⟩,⟨⟨(R u6 Z648 6),Z3989,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1449,(R u121 Z2107 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z835 65),Z4088,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1538,(R Z2323 u125 125),Z3403⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3758,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1100 70),(R u100 Z1720 100),Z2469⟩,⟨⟨(R u76 Z504 76),(R Z3926 u50 50),(R u76 Z504 76),(R u76 Z504 76)⟩,(R Z1291 u58 58),(R u70 Z1946 70),(R Z2802 u120 120)⟩,⟨⟨(R u7 Z688 7),Z4011,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1477 u125 125),Z2161,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z897,Z4118,Z897,Z897⟩,Z1564,Z2357,Z3472⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3854,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),(R u100 Z1775 100),(R u57 Z2506 57)⟩,⟨⟨(R u76 Z566 76),Z3949,(R u76 Z566 76),(R u76 Z566 76)⟩,(R Z1344 u59 59),(R u71 Z1991 71),Z2849⟩,⟨⟨(R u71 Z727 71),(R Z4047 u20 20),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,Z2211,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z948,(R Z4140 u50 50),Z948,Z948⟩,Z1586,Z2379,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1035,Z1623,Z2418⟩,⟨⟨(R u65 Z403 65),Z3883,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1213 u120 120),(R (R Z1874 u5 5) u45 45),Z2724⟩,⟨⟨Z622,Z3975,Z622,Z622⟩,Z1403,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z795 1),(R Z4071 u51 51),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1522,(R u100 (R u76 Z2264 76) 100),Z3372⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3707,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u6 Z1071 6),(R u1 Z1653 1),Z2439⟩,⟨⟨(R u76 Z459 76),Z3912,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u121 Z1257 121),(R u6 Z1915 6),Z2762⟩,⟨⟨(R u70 Z661 70),Z3995,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1453,Z2124,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z872,(R Z4093 u45 45),Z872,Z872⟩,Z1543,(R Z2328 u125 125),Z3417⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3763,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1110,Z1725,Z2475⟩,⟨⟨Z516,Z3930,Z516,Z516⟩,(R Z1295 u58 58),(R u70 Z1951 70),(R u56 Z2808 56)⟩,⟨⟨(R u7 Z697 7),(R Z4032 u20 20),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,(R Z2168 u122 122),Z3245⟩,⟨⟨Z925,Z4124,Z925,Z925⟩,Z1569,Z2361,Z3491⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3861,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1148 71),Z1784,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u76 Z573 76),Z3953,(R u76 Z573 76),(R u76 Z573 76)⟩,(R Z1348 u59 59),(R u71 Z1999 71),(R Z2855 u120 120)⟩,⟨⟨Z735,Z4052,Z735,Z735⟩,Z1500,(R Z2220 u123 123),Z3317⟩,⟨⟨Z980,Z4146,Z980,Z980⟩,Z1590,Z2387,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3619,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1043,Z1629,Z2422⟩,⟨⟨(R u65 Z411 65),Z3895,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1223 57),Z1883,Z2736⟩,⟨⟨(R Z631 u69 69),(R Z3981 u20 20),(R Z631 u69 69),(R Z631 u69 69)⟩,(R u76 Z1409 76),(R u57 Z2080 57),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z806 1),Z4077,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1528,Z2306,Z3378⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3716,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R u65 Z1675 65),(R Z2456 u64 64)⟩,⟨⟨Z472,Z3918,Z472,Z472⟩,Z1263,(R u6 Z1923 6),Z2785⟩,⟨⟨(R u70 Z670 70),Z3999,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,(R Z2141 u58 58),Z3204⟩,⟨⟨Z878,Z4097,Z878,Z878⟩,Z1549,Z2342,Z3427⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3826,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1120 7),(R u100 Z1733 100),Z2481⟩,⟨⟨(R u76 Z556 76),Z3938,(R u76 Z556 76),(R u76 Z556 76)⟩,(R Z1317 u122 122),(R u7 Z1967 7),(R u56 Z2815 56)⟩,⟨⟨(R u7 Z704 7),(R Z4037 u20 20),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1485,Z2177,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z931,Z4130,Z931,Z931⟩,Z1573,Z2366,Z3501⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3866,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1155 71),(R u100 Z1826 100),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u76 Z577 76),Z3959,(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1370 u123 123),(R u71 Z2004 71),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨(R Z760 u12 12),(R Z4056 u50 50),(R Z760 u12 12),(R Z760 u12 12)⟩,Z1508,Z2224,Z3321⟩,⟨⟨Z998,(R Z4152 u50 50),Z998,Z998⟩,Z1601,Z2392,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3589,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1003 u116 116),Z4161,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1614,Z2410⟩,⟨⟨(R u1 Z379 1),Z3876,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u56 Z1178 56),(R (R u100 Z1846 100) u116 116),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z609,Z3964,Z609,Z609⟩,Z1375,(R Z2033 u36 36),(R u57 Z2923 57)⟩,⟨⟨Z775,Z4063,Z775,Z775⟩,Z1513,(R u100 Z2251 100),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1054 u69 69),Z1637,Z2430⟩,⟨⟨Z440,(R Z3905 u20 20),Z440,Z440⟩,(R u57 Z1232 57),Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z642 6),Z3986,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1423 u124 124),(R u121 Z2102 121),Z3158⟩,⟨⟨(R u65 Z826 65),(R Z4083 u50 50),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1535,Z2315,Z3386⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3746,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),Z1693,Z2464⟩,⟨⟨(R Z496 u12 12),Z3923,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1277,(R u70 Z1940 70),Z2797⟩,⟨⟨(R u70 Z679 70),(R Z4004 u51 51),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2152,(R Z3210 u122 122)⟩,⟨⟨Z889,Z4115,Z889,Z889⟩,Z1561,(R Z2351 u45 45),Z3469⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3833,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),(R (R Z1769 u36 36) u51 51),Z2486⟩,⟨⟨(R u76 Z563 76),(R Z3946 u20 20),(R u76 Z563 76),(R u76 Z563 76)⟩,Z1322,(R u7 Z1977 7),Z2845⟩,⟨⟨(R u71 Z721 71),(R (R Z4042 u20 20) u51 51),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R Z2195 u59 59),Z3294⟩,⟨⟨Z942,(R Z4135 u45 45),Z942,Z942⟩,Z1581,Z2372,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1027 u5 5),Z1620,Z2414⟩,⟨⟨(R u65 Z396 65),Z3880,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1194,(R (R u100 Z1850 100) u116 116),Z2721⟩,⟨⟨Z616,(R Z3968 u51 51),Z616,Z616⟩,(R u60 Z1388 60),(R u100 Z2048 100),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z784 76),(R Z4068 u45 45),(R u76 Z784 76),(R u76 Z784 76)⟩,Z1518,(R u100 (R u76 Z2258 76) 100),Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1065 6),(R u1 Z1644 1),Z2434⟩,⟨⟨(R u76 Z450 76),Z3909,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u121 Z1251 121),Z1905,(R u56 Z2756 56)⟩,⟨⟨(R u6 Z650 6),Z3990,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1450,(R u121 Z2109 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z840 u113 113),Z4089,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1539,(R Z2325 u125 125),Z3412⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3759,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1102 70),(R u100 Z1721 100),Z2470⟩,⟨⟨(R u76 Z506 76),(R Z3927 u51 51),(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1292 u58 58),(R u70 Z1947 70),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z691 7),Z4012,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),(R Z2164 u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z898,Z4121,Z898,Z898⟩,Z1565,Z2358,Z3473⟩⟩,⟨⟨⟨Z315,Z3858,Z315,Z315⟩,(R u71 Z1142 71),(R u100 Z1777 100),Z2586⟩,⟨⟨(R u76 Z567 76),Z3950,(R u76 Z567 76),(R u76 Z567 76)⟩,(R Z1345 u59 59),(R u71 Z1993 71),Z2850⟩,⟨⟨(R u71 Z729 71),Z4048,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,Z2214,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z950,(R Z4141 u51 51),Z950,Z950⟩,Z1587,Z2380,Z3546⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,Z35,Z35⟩,Z1037,Z1626,Z2419⟩,⟨⟨(R u65 Z405 65),Z3884,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1215 u120 120),Z1879,Z2726⟩,⟨⟨Z625,Z3976,Z625,Z625⟩,(R u76 Z1404 76),(R u57 Z2072 57),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4072,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1523,(R u100 (R u76 Z2267 76) 100),Z3373⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3708,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1073 6),(R u1 Z1656 1),Z2442⟩,⟨⟨(R u76 Z460 76),Z3913,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u121 Z1258 121),(R u6 Z1918 6),(R u56 Z2767 56)⟩,⟨⟨(R u70 Z664 70),Z3996,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1454,Z2130,Z3198⟩,⟨⟨Z873,Z4094,Z873,Z873⟩,Z1544,Z2329,Z3422⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3803,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1113 7),Z1727,Z2476⟩,⟨⟨Z519,Z3935,Z519,Z519⟩,Z1301,Z1952,(R u56 Z2809 56)⟩,⟨⟨(R u7 Z700 7),(R Z4033 u20 20),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1482,(R Z2169 u122 122),Z3246⟩,⟨⟨Z926,(R Z4125 u50 50),Z926,Z926⟩,Z1570,Z2362,Z3495⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3862,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1150 71),Z1786,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u76 Z574 76),Z3954,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1356,(R u71 Z2000 71),(R Z2856 u120 120)⟩,⟨⟨Z739,Z4053,Z739,Z739⟩,Z1502,(R Z2221 u123 123),Z3318⟩,⟨⟨Z982,(R (R Z4147 u50 50) u51 51),Z982,Z982⟩,Z1593,Z2388,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3620,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,Z1633,Z2424⟩,⟨⟨(R u65 Z412 65),Z3896,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1225 57),Z1884,Z2742⟩,⟨⟨Z633,(R Z3982 u20 20),Z633,Z633⟩,Z1412,(R u121 Z2093 121),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z808 1),Z4079,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1531,Z2307,Z3380⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3718,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1086 70),(R u65 Z1679 65),(R Z2458 u64 64)⟩,⟨⟨Z474,Z3919,Z474,Z474⟩,Z1269,(R u6 Z1924 6),Z2786⟩,⟨⟨(R u70 Z673 70),Z4000,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,(R Z2143 u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z880,Z4100,Z880,Z880⟩,Z1550,Z2343,Z3441⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3827,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1122 7),Z1736,Z2482⟩,⟨⟨(R u76 Z557 76),Z3939,(R u76 Z557 76),(R u76 Z557 76)⟩,(R Z1318 u122 122),(R u7 Z1968 7),Z2820⟩,⟨⟨(R u7 Z706 7),(R Z4038 u20 20),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2183,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z933,Z4131,Z933,Z933⟩,Z1575,Z2367,Z3505⟩⟩,⟨⟨⟨Z368,Z3868,Z368,Z368⟩,(R u71 Z1156 71),(R u100 Z1827 100),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u76 Z578 76),Z3960,(R u76 Z578 76),(R u76 Z578 76)⟩,(R Z1371 u123 123),Z2005,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨(R Z761 u12 12),(R Z4057 u51 51),(R Z761 u12 12),(R Z761 u12 12)⟩,Z1509,(R u60 Z2226 60),Z3322⟩,⟨⟨(R Z999 u116 116),(R Z4153 u51 51),(R Z999 u116 116),(R Z999 u116 116)⟩,(R Z1609 u64 64),Z2399,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2407798 ok2407798)
