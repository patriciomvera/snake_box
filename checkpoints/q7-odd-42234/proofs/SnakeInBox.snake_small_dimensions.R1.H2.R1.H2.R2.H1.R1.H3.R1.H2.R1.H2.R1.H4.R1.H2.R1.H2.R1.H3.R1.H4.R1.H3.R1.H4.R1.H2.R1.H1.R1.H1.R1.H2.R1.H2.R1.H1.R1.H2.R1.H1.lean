import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2314263 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (lf 6789194545579406164104) (lf 129206375243971) (lf 8523735087)) (node (node (lf 1695903) (lf 442373) (lf 1695903) (lf 1695903)) (lf 106114751783081) (lf 186922681647124) (lf 141304224653501)) (node (node (lf 6789122479188201341064) (lf 1187912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389140541) (lf 140202699612375) (lf 3293455)) (node (node (lf 864779649745649808) (lf 139650862661696) (lf 864779649745649808) (lf 864779649745649808)) (lf 13624713411) (lf 136355080093924) (lf 3277117))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (lf 3020251173) (lf 7315497029) (lf 1144045712696983758)) (node (node (lf 1220629) (lf 15704342533) (lf 1220629) (lf 1220629)) (lf 11437260579666835849238) (lf 1540278906820018198) (lf 141304358887647)) (node (node (lf 2214830107) (lf 16912621692) (lf 2214830107) (lf 2214830107)) (lf 69823350956087) (lf 6913040483) (lf 3195163)) (node (node (lf 3020234789) (lf 138552693194836) (lf 3020234789) (lf 3020234789)) (lf 117111747289283) (lf 131407546245323) (lf 3293509))) (node (node (node (lf 237585) (lf 3473785) (lf 237585) (lf 237585)) (lf 15906349229) (lf 7449731143) (lf 1007699)) (node (node (lf 47830433718291) (lf 1105974) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136281) (lf 119311374647448) (lf 141304291852480)) (node (node (lf 8117414157133615939732) (lf 11274731560) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1581121) (lf 1603336999258325028) (lf 3211559)) (node (node (lf 56628003266595) (lf 128658162139236) (lf 56628003266595) (lf 56628003266595)) (lf 56630687883331) (lf 59930565189677) (lf 3260747))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 663629) (lf 140754200232120)) (node (node (lf 18143619768341) (lf 15704580202) (lf 18143619768341) (lf 18143619768341)) (lf 136352328261800) (lf 122060556427418) (lf 3547567)) (node (node (lf 12819095703) (lf 14630469686) (lf 12819095703) (lf 12819095703)) (lf 141300197695665) (lf 61029808136231) (lf 3309873)) (node (lf 10920724719606218129416) (lf 1477224663142154308) (lf 139104127590605) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 129207314800843) (lf 69826438324303)) (node (node (lf 139273) (lf 589829) (lf 139273) (lf 139273)) (lf 864788446912512144) (lf 121510599237829) (lf 140754468831420)) (node (node (lf 7969822190145161576584) (lf 14362484822) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11658900736126696652828) (lf 140202699579599) (lf 3277077)) (node (node (lf 2885984291) (lf 15301640264) (lf 2885984291) (lf 2885984291)) (lf 46734143692867) (lf 136355080077480) (lf 3309887))) (node (node (node (lf 581639) (lf 3539313) (lf 581639) (lf 581639)) (lf 4094009381) (lf 14027432133) (lf 1144045712428351662)) (node (node (lf 5704425491) (lf 16912449541) (lf 5704425491) (lf 5704425491)) (lf 11437260579666835849238) (lf 119311441649815) (lf 140754603065566)) (node (node (lf 4093911069) (lf 10200989720) (lf 4093911069) (lf 4093911069)) (lf 69823216672799) (lf 7181492323) (lf 3440927)) (node (node (lf 88255274378863047984037892) (lf 126458199326806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 954875284410613892) (lf 130857723322570) (lf 3227975))) (node (node (node (lf 368669) (lf 3187075) (lf 368669) (lf 368669)) (lf 3288719399) (lf 14966972619) (lf 3080313)) (node (node (lf 30238650327059) (lf 1105992) (lf 30238650327059) (lf 30238650327059)) (lf 3825541145) (lf 50033349713947) (lf 3195139)) (node (node (lf 4228128799) (lf 117659019165736) (lf 4228128799) (lf 4228128799)) (lf 35738356162593) (lf 130307766132901) (lf 3408169)) (node (node (lf 88859811084653856798556166) (lf 128658296356966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 98531217821735768159698950) (lf 7315693645) (lf 3391829))) (node (node (node (lf 647185) (lf 3506559) (lf 647185) (lf 647185)) (lf 16040452263) (lf 5839167571) (lf 8389615723)) (node (node (lf 10330428900450345598996) (lf 16912539772) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819341483) (lf 139103053766869) (lf 3227913)) (node (node (lf 1318945) (lf 16643981366) (lf 1318945) (lf 1318945)) (lf 9445602264933595480224) (lf 1612349146650951718) (lf 3424565)) (node (lf 101716705222823) (lf 1477224663142154248) (lf 1067481769849749676) (lf 3375457)))) (node (node (node (node (lf 73733) (lf 3391851) (lf 73733) (lf 73733)) (lf 1342097980676988962) (lf 1053962173398221003) (lf 110621361574202983892762670)) (node (node (lf 1187977) (lf 14362001413) (lf 1187977) (lf 1187977)) (lf 4093943829) (lf 120960776315076) (lf 2089087)) (node (node (lf 50029859676187) (lf 15302008932) (lf 50029859676187) (lf 50029859676187)) (lf 16980091053) (lf 1144036915530088606) (lf 3277079)) (node (node (lf 6644129827) (lf 16912449608) (lf 6644129827) (lf 6644129827)) (lf 55531042021443) (lf 61030211084363) (lf 3440961))) (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 15906611405) (lf 7315529777)) (node (node (lf 83418980732527781374738436) (lf 1187847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3825655849) (lf 118761685827734) (lf 140203706269886)) (node (node (lf 12684861595) (lf 117657945423896) (lf 12684861595) (lf 12684861595)) (lf 12953575599) (lf 7181459491) (lf 3359011)) (node (node (lf 125355869642884) (lf 139652339056726) (lf 125355869642884) (lf 125355869642884)) (lf 1026937276964839556) (lf 130857655943338) (lf 3408201))) (node (node (node (lf 1286289) (lf 3375485) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 16040845519) (lf 25233924152)) (node (node (lf 84022336846697872777953286) (lf 14362402902) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524816023593) (lf 1558312547386998810) (lf 3260675)) (node (node (lf 10551816850933027127318) (lf 128654135607336) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 11806208975238779502624) (lf 129757943210148) (lf 3522857)) (node (node (lf 126455515504774) (lf 136355146301546) (lf 126455515504774) (lf 126455515504774)) (lf 127008023109831) (lf 68726792429645) (lf 3539285))) (node (node (node (lf 9961593105864873607174) (lf 1106053) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719401) (lf 6107619411) (lf 8255266907)) (node (node (lf 88520954929301) (lf 10201735192) (lf 88520954929301) (lf 88520954929301)) (lf 1564843) (lf 139103053717709) (lf 3244301)) (node (node (lf 2214830105) (lf 116561118134336) (lf 2214830105) (lf 2214830105)) (lf 4765294659) (lf 130857454854310) (lf 3359031)) (node (lf 128104447402121) (lf 58829979639883) (lf 7449960551) (lf 3490145)))) (node (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (lf 15772016811) (lf 5167996997) (lf 140203773485263)) (node (node (lf 1543675923) (lf 15301640197) (lf 1543675923) (lf 1543675923)) (lf 169328549068820) (lf 1761367) (lf 210015244730430)) (node (node (lf 14698127515) (lf 15704662122) (lf 14698127515) (lf 14698127515)) (lf 1135012671898615964) (lf 2883616) (lf 3473689)) (node (node (lf 55528088969251) (lf 125358553464916) (lf 55528088969251) (lf 55528088969251)) (lf 55531042086981) (lf 109411845445267746617638954) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12685025453) (lf 5436465223) (lf 1657385143260282928)) (node (node (lf 116558702747780) (lf 10201653272) (lf 116558702747780) (lf 116558702747780)) (lf 35737953558553) (lf 119311441764505) (lf 141304224751809)) (node (node (lf 14832378013) (lf 128653061865496) (lf 14832378013) (lf 14832378013)) (lf 140200686117023) (lf 55531981545509) (lf 3178789)) (node (node (lf 30239724216359) (lf 136354072559706) (lf 30239724216359) (lf 30239724216359)) (lf 47834058006599) (lf 7315742797) (lf 3539273))) (node (node (node (lf 1417349) (lf 3473789) (lf 1417349) (lf 1417349)) (lf 11879702699) (lf 5436465225) (lf 141303956054201)) (node (node (lf 117657945956486) (lf 15301927012) (lf 117657945956486) (lf 117657945956486)) (lf 136902151184553) (lf 122610379350171) (lf 3416479)) (node (node (lf 14966595743) (lf 12885426230) (lf 14966595743) (lf 14966595743)) (lf 141300197744825) (lf 1892455) (lf 3457327)) (node (node (lf 31339370061833) (lf 139654620758136) (lf 31339370061833) (lf 31339370061833)) (lf 1035945575865442438) (lf 130307900350669) (lf 3473751))) (node (node (node (lf 1302663) (lf 10200743941) (lf 1302663) (lf 1302663)) (lf 4362477609) (lf 6107586579) (lf 1711436586065690684)) (node (node (lf 119309428007063) (lf 1187894) (lf 119309428007063) (lf 119309428007063)) (lf 104466222497946) (lf 1135028616763703452) (lf 3162383)) (node (node (lf 106113677910173) (lf 126456722931776) (lf 106113677910173) (lf 106113677910173)) (lf 5033746499) (lf 136904835916005) (lf 3506487)) (node (lf 128104447385737) (lf 113813212455107) (lf 8523735143) (lf 3391845))))) (node (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 129207314784459) (lf 69826438324327)) (node (node (lf 1695919) (lf 1089590) (lf 1695919) (lf 1695919)) (lf 106114751766697) (lf 1531270608053633044) (lf 141304224522429)) (node (node (lf 7969714099905612644488) (lf 14227767313) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311917) (lf 122610245099679) (lf 3326223)) (node (node (lf 864779649745617040) (lf 14227767368) (lf 864779649745617040) (lf 864779649745617040)) (lf 13624729795) (lf 1117020816129425576) (lf 3309885))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (lf 3288703013) (lf 13758980293) (lf 1144045712696983726)) (node (node (lf 1677893651) (lf 15704563818) (lf 1677893651) (lf 1677893651)) (lf 1396149973103861798) (lf 188022327394326) (lf 141304358887615)) (node (node (lf 1946378261) (lf 17046683665) (lf 1946378261) (lf 1946378261)) (lf 69823350956079) (lf 7181475939) (lf 3244315)) (node (node (lf 55528357437477) (lf 139652204838996) (lf 55528357437477) (lf 55528357437477)) (lf 125907840311491) (lf 131407546245291) (lf 3342661))) (node (node (node (lf 368657) (lf 3506553) (lf 368657) (lf 368657)) (lf 8707709976289488486564) (lf 12322920481182758551622) (lf 811091)) (node (node (lf 30238650343447) (lf 12885426183) (lf 30238650343447) (lf 30238650343447)) (lf 4362543145) (lf 136354006220952) (lf 141304157634752)) (node (node (lf 1302559) (lf 105564391079976) (lf 1302559) (lf 1302559)) (lf 35738356260913) (lf 13134568224772871192612) (lf 3227943)) (node (node (lf 56628540137507) (lf 136354743648356) (lf 56628540137507) (lf 56628540137507)) (lf 56630687948871) (lf 68726792478797) (lf 3342667))) (node (node (node (lf 918828892453732484) (lf 3408255) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226795) (lf 663625) (lf 136904768684216)) (node (node (lf 18143619768329) (lf 16643981319) (lf 18143619768329) (lf 18143619768329)) (lf 136352328261784) (lf 120960977551514) (lf 3383707)) (node (node (lf 14966579351) (lf 15301640246) (lf 14966579351) (lf 14966579351)) (lf 7121298999747529801888) (lf 1612349146651181126) (lf 3326257)) (node (lf 97318121824421) (lf 12101424440460528091144) (lf 139104127590573) (lf 3440987)))) (node (node (node (node (lf 1597575) (lf 3506535) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 129207314768067) (lf 69826438324271)) (node (node (lf 270353) (lf 1089608) (lf 270353) (lf 270353)) (lf 864788446778294416) (lf 121510599237781) (lf 140754468700348)) (node (node (lf 7969822190145161560200) (lf 14630469649) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953559213) (lf 140202699579551) (lf 3162391)) (node (node (lf 6644080675) (lf 15435874376) (lf 6644080675) (lf 6644080675)) (lf 55530236715075) (lf 1925227) (lf 3350935))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (lf 7315234853) (lf 15906513101) (lf 7449976913)) (node (node (lf 1946361877) (lf 16912523388) (lf 1946361877) (lf 1946361877)) (lf 1396149973036613654) (lf 122609976533143) (lf 140754603065534)) (node (node (lf 4093878293) (lf 105563317338136) (lf 4093878293) (lf 4093878293)) (lf 11732417495893667069982) (lf 6913024067) (lf 3178785)) (node (node (lf 125905692598437) (lf 128657222615126) (lf 125905692598437) (lf 125905692598437)) (lf 1026932878448541828) (lf 130857723322538) (lf 3293511))) (node (node (node (lf 630813) (lf 3195259) (lf 630813) (lf 630813)) (lf 4228259887) (lf 16040714443) (lf 25233924152)) (node (node (lf 47830836371475) (lf 14227767303) (lf 47830836371475) (lf 47830836371475)) (lf 8120639529) (lf 1558312547387064394) (lf 3219847)) (node (node (lf 2080595991) (lf 119858042454056) (lf 2080595991) (lf 2080595991)) (lf 35738221944865) (lf 128108474179749) (lf 3424553)) (node (node (lf 127005338443943) (lf 136354877866086) (lf 127005338443943) (lf 127005338443943)) (lf 118211393151171) (lf 7315693613) (lf 3424597))) (node (node (node (lf 385055) (lf 3539327) (lf 385055) (lf 385055)) (lf 16040583343) (lf 6107603027) (lf 8389615707)) (node (node (lf 10330428896601853558792) (lf 17046683655) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1548459) (lf 121510733455517) (lf 3293449)) (node (node (lf 2214846489) (lf 16912449590) (lf 2214846489) (lf 2214846489)) (lf 9445602264933327044768) (lf 131407277777095) (lf 3473717)) (node (lf 97318121824393) (lf 1477224663142137864) (lf 1135037413930401964) (lf 3408225)))) (node (node (node (node (lf 172037) (lf 3441003) (lf 172037) (lf 172037)) (lf 1342130966160048171) (lf 1053962173398212802) (lf 140203773485287)) (node (node (lf 1319057) (lf 14362386518) (lf 1319057) (lf 1319057)) (lf 1387141674337337364) (lf 120960776315028) (lf 69827243663423)) (node (node (lf 50029725442067) (lf 15435874321) (lf 50029725442067) (lf 50029725442067)) (lf 16980091037) (lf 1144036915530023070) (lf 3375385)) (node (node (lf 10699552938607316860963) (lf 17046683720) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 46734412161093) (lf 61030076801099) (lf 3473729))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (lf 12684992683) (lf 8707854109071898132676) (lf 202317522370640)) (node (node (lf 117108525703317) (lf 1105937) (lf 117108525703317) (lf 117108525703317)) (lf 3825655833) (lf 999917878962077846) (lf 141304359002361)) (node (node (lf 14832345243) (lf 119856968712216) (lf 14832345243) (lf 14832345243)) (lf 12953575583) (lf 1876069) (lf 3391779)) (node (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (lf 1630279) (lf 1941613) (lf 3424585))) (node (node (node (lf 1417361) (lf 3391869) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 8781650092566125297862) (lf 25233924152)) (node (node (lf 84023517438318590189256710) (lf 14630469639) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524816023577) (lf 12765696388194831515674) (lf 3293443)) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (lf 11806208975238511067168) (lf 1062977070777794724) (lf 3162411)) (node (node (lf 1384489) (lf 138554169589866) (lf 1384489) (lf 1384489)) (lf 963883583311200390) (lf 68726792429613) (lf 3359063))) (node (node (node (lf 1302673) (lf 1187845) (lf 1302673) (lf 1302673)) (lf 4362477615) (lf 5839151171) (lf 13946306041455445885018)) (node (node (lf 101715094462613) (lf 11274616849) (lf 101715094462613) (lf 101715094462613)) (lf 1564827) (lf 139103053717661) (lf 3260685)) (node (node (lf 4362346525) (lf 117660629778496) (lf 4362346525) (lf 4362346525)) (lf 5033730115) (lf 1071984270166769830) (lf 3408183)) (node (lf 101716705222821) (lf 58829979607107) (lf 8523735147) (lf 3514795)))) (node (node (node (node (lf 1220741) (lf 3342703) (lf 1220741) (lf 1220741)) (lf 128654538801323) (lf 7315497035) (lf 140203773485231)) (node (node (lf 1812111379) (lf 15301910628) (lf 1812111379) (lf 1812111379)) (lf 169328817504276) (lf 47834326425623) (lf 1720444884832075838)) (node (node (lf 14698143899) (lf 16643981329) (lf 14698143899) (lf 14698143899)) (lf 1564735) (lf 23622975520) (lf 3490073)) (node (node (lf 3020202019) (lf 126458065109076) (lf 3020202019) (lf 3020202019)) (lf 97926090784102505085681668) (lf 109412288176133265261412394) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906250925) (lf 7449747535) (lf 202317522141232)) (node (node (lf 954848893111279748) (lf 11274616839) (lf 954848893111279748) (lf 954848893111279748)) (lf 66524816023607) (lf 136903762043033) (lf 141304291885304)) (node (node (lf 12684861589) (lf 136349643374616) (lf 12684861589) (lf 12684861589)) (lf 17114325167) (lf 59930162274341) (lf 3227941)) (node (node (lf 56628003282983) (lf 138553095848026) (lf 56628003282983) (lf 56628003282983)) (lf 56630151028807) (lf 7315742765) (lf 3162443))) (node (node (node (lf 1679493) (lf 3506557) (lf 1679493) (lf 1679493)) (lf 11879702695) (lf 663631) (lf 136904835801273)) (node (node (lf 963857191877664902) (lf 15435874311) (lf 963857191877664902) (lf 963857191877664902)) (lf 136902151184537) (lf 121510733373595) (lf 3449251)) (node (node (lf 10671579287) (lf 589878) (lf 10671579287) (lf 10671579287)) (lf 141300197744817) (lf 61029808365639) (lf 3178801)) (node (node (lf 10920724719606218145828) (lf 139654889193596) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 44535120453701) (lf 130307900350637) (lf 3490135))) (node (node (node (lf 1433735) (lf 10201636888) (lf 1433735) (lf 1433735)) (lf 91880723694654925561987088) (lf 1744981) (lf 208915598884924)) (node (node (lf 119307817394325) (lf 12885426193) (lf 119307817394325) (lf 119307817394325)) (lf 1548349) (lf 1135028616763637916) (lf 3211535)) (node (node (lf 106113677910169) (lf 128655746220096) (lf 106113677910169) (lf 106113677910169)) (lf 6644359235) (lf 128108608659625) (lf 3522871)) (node (lf 128105521225897) (lf 120410416455883) (lf 7449927759) (lf 3424613))))) (node (node (node (node (node (lf 548899) (lf 3408231) (lf 548899) (lf 548899)) (lf 8560081976655523119240) (lf 120410416439491) (lf 61030076833871)) (node (node (lf 927837191354318982) (lf 12885426181) (lf 927837191354318982) (lf 927837191354318982)) (lf 797232803100295312) (lf 1531270608053633044) (lf 139104127525053)) (node (node (lf 7969822190145161576596) (lf 14228267092) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8389107757) (lf 140202699612367) (lf 3178773)) (node (node (lf 864779649611399312) (lf 14362001480) (lf 864779649611399312) (lf 864779649611399312)) (lf 111063963566275) (lf 128108541542568) (lf 3244351))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (lf 4094042157) (lf 14832738507) (lf 1076488969238724782)) (node (node (lf 1946329107) (lf 16643981317) (lf 1946329107) (lf 1946329107)) (lf 1396149973103861782) (lf 1540278906820018198) (lf 141304358756543)) (node (node (lf 4093878299) (lf 17046839422) (lf 4093878299) (lf 4093878299)) (lf 69823350956063) (lf 6778806339) (lf 3277083)) (node (node (lf 6778331173) (lf 119861129461846) (lf 6778331173) (lf 6778331173)) (lf 125908377182403) (lf 130307900137643) (lf 3162439))) (node (node (node (lf 630801) (lf 3539321) (lf 630801) (lf 630801)) (lf 1433647) (lf 14966989007) (lf 203417839222866)) (node (node (lf 47830836387863) (lf 12886007872) (lf 47830836387863) (lf 47830836387863)) (lf 4362543129) (lf 136354006204568) (lf 3162371)) (node (node (lf 2214846491) (lf 11274879016) (lf 2214846491) (lf 2214846491)) (lf 35738356260897) (lf 1603340847750348836) (lf 3309863)) (node (node (lf 56628540203047) (lf 138553766936676) (lf 56628540203047) (lf 56628540203047)) (lf 98530627489893313900199942) (lf 68726792478765) (lf 3490127))) (node (node (node (lf 253969) (lf 3441023) (lf 253969) (lf 253969)) (lf 16040452267) (lf 14027440272) (lf 1153058409375531192)) (node (node (lf 31338296188951) (lf 16644104312) (lf 31338296188951) (lf 31338296188951)) (lf 136351858360472) (lf 122060489179290) (lf 3178761)) (node (node (lf 14966841503) (lf 15435874358) (lf 14966841503) (lf 14966841503)) (lf 9445602264933595545776) (lf 1612349146651181094) (lf 3375413)) (node (lf 101716168335525) (lf 12101424440460528091144) (lf 1135037413930598604) (lf 3490139)))) (node (node (node (node (lf 13020217476) (lf 3539303) (lf 13020217476) (lf 13020217476)) (lf 1400875) (lf 981897982156300482) (lf 69826438291535)) (node (node (lf 401425) (lf 14227767301) (lf 401425) (lf 401425)) (lf 4094107685) (lf 119311307415701) (lf 139104060407996)) (node (node (lf 1269787) (lf 14630920282) (lf 1269787) (lf 1269787)) (lf 12953559197) (lf 1144036915530088654) (lf 3211543)) (node (node (lf 2886000675) (lf 15704342600) (lf 2886000675) (lf 2886000675)) (lf 46734412128323) (lf 61030211084387) (lf 3375425))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (lf 7315365933) (lf 14832738501) (lf 7449976881)) (node (node (lf 5704458261) (lf 17046683653) (lf 5704458261) (lf 5704458261)) (lf 1515577) (lf 122060287959238) (lf 140754602934462)) (node (node (lf 10805813403) (lf 10201137176) (lf 10805813403) (lf 10805813403)) (lf 11732696719620923834398) (lf 6913024035) (lf 3211553)) (node (node (lf 94569275629700) (lf 136353804124246) (lf 94569275629700) (lf 94569275629700)) (lf 1026937276495052932) (lf 1071986469458493610) (lf 3342663))) (node (node (node (lf 630829) (lf 3219847) (lf 630829) (lf 630829)) (lf 7449485359) (lf 14966972615) (lf 25233924152)) (node (node (lf 47832446984211) (lf 14228185172) (lf 47832446984211) (lf 47832446984211)) (lf 8120639513) (lf 1558295504352788506) (lf 3227907)) (node (node (lf 4228112411) (lf 125355600674856) (lf 4228112411) (lf 4228112411)) (lf 11806208975238779568176) (lf 130307497435301) (lf 3457321)) (node (node (lf 95668787273862) (lf 138553901154406) (lf 95668787273862) (lf 95668787273862)) (lf 127007486173379) (lf 8389501005) (lf 3473749))) (node (node (node (lf 647199) (lf 1105925) (lf 647199) (lf 647199)) (lf 8781505959783715651750) (lf 5704933443) (lf 8523833451)) (node (node (lf 10330428900450345598984) (lf 17046757502) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1548443) (lf 139103053766861) (lf 3178765)) (node (node (lf 4362346527) (lf 17046683702) (lf 4362346527) (lf 4362346527)) (lf 9445602263833815416992) (lf 128108608413863) (lf 3506485)) (node (lf 128104984289447) (lf 1663051) (lf 1135037413527748780) (lf 3440993)))) (node (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (lf 11745468587) (lf 1679437) (lf 131407411994831)) (node (node (lf 1450129) (lf 14630469637) (lf 1450129) (lf 1450129)) (lf 169328817668132) (lf 118761551593620) (lf 210015244730478)) (node (node (lf 1270031589472165906) (lf 15436226662) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 139101174472877) (lf 1144036915261587614) (lf 3408153)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 109412288176133265261609034) (lf 3506497))) (node (node (node (lf 40134926082057) (lf 3539315) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 1695823) (lf 202317522370608)) (node (node (lf 85772108734596) (lf 1187975) (lf 85772108734596) (lf 85772108734596)) (lf 8120639543) (lf 122060220711062) (lf 141304359002305)) (node (node (lf 10805813397) (lf 125354526933016) (lf 10805813397) (lf 10805813397)) (lf 17114341567) (lf 59930162520133) (lf 3424547)) (node (node (lf 30239321546787) (lf 126458467762266) (lf 30239321546787) (lf 30239321546787)) (lf 47833655337027) (lf 7315742821) (lf 3457353))) (node (node (node (lf 1679505) (lf 3416479) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 5436465229) (lf 141303956185305)) (node (node (lf 118208171548823) (lf 14630838362) (lf 118208171548823) (lf 118208171548823)) (lf 66524279021593) (lf 12765696388194831515674) (lf 3326211)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (lf 11806208974138999439392) (lf 127558718357668) (lf 3244331)) (node (node (lf 26940786663461) (lf 139653681234026) (lf 26940786663461) (lf 26940786663461)) (lf 1035941177349128326) (lf 110016824868412175078228012) (lf 3408215))) (node (node (node (lf 1433745) (lf 1089553) (lf 1433745) (lf 1433745)) (lf 3288703017) (lf 5839151123) (lf 2072701)) (node (node (lf 119307817394327) (lf 11275477032) (lf 119307817394327) (lf 119307817394327)) (lf 12819194011) (lf 1135028616763703500) (lf 3293453)) (node (node (lf 4362346521) (lf 119859653066816) (lf 4362346521) (lf 4362346521)) (lf 5570601027) (lf 127558852591782) (lf 3424567)) (node (lf 128104984289445) (lf 12175256455500821782594) (lf 7449960527) (lf 3539297)))) (node (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 5436448837) (lf 140203773452495)) (node (node (lf 5570207763) (lf 15435874309) (lf 5570207763) (lf 5570207763)) (lf 34638441930775) (lf 188022327492678) (lf 210015244632126)) (node (node (lf 119857371906203) (lf 16644186232) (lf 119857371906203) (lf 119857371906203)) (lf 35738356211759) (lf 23622975520) (lf 3522841)) (node (node (lf 55528357404707) (lf 128657088397396) (lf 55528357404707) (lf 55528357404707)) (lf 97926681079912863791333380) (lf 109412288167125515646877738) (lf 3195205))) (node (node (node (lf 684626317392527492) (lf 3424633) (lf 684626317392527492) (lf 684626317392527492)) (lf 12684992677) (lf 5302214727) (lf 202317387923504)) (node (node (lf 1237015) (lf 11275395112) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 136903762026649) (lf 1157564759124410560)) (node (node (lf 14832345237) (lf 138548666662936) (lf 14832345237) (lf 14832345237)) (lf 17114325151) (lf 1603340847750594628) (lf 3309861)) (node (node (lf 56628540153895) (lf 139652607492186) (lf 56628540153895) (lf 56628540153895)) (lf 56630687899719) (lf 68726792478821) (lf 3195211))) (node (node (node (lf 1417373) (lf 3539325) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 5436448841) (lf 140754200363224)) (node (node (lf 117658348609670) (lf 15436144742) (lf 117658348609670) (lf 117658348609670)) (lf 136901614182553) (lf 122610245001371) (lf 3482023)) (node (node (lf 12819095707) (lf 14227767350) (lf 12819095707) (lf 12819095707)) (lf 141300197728441) (lf 61029808365607) (lf 3211569)) (node (lf 10920724715757726105608) (lf 40136939708425) (lf 139104127639757) (lf 3539287))) (node (node (node (lf 1695879) (lf 11274616837) (lf 1695879) (lf 1695879)) (lf 97318524526761) (lf 46734814781461) (lf 208915598770236)) (node (node (lf 119307280490633) (lf 12886089792) (lf 119307280490633) (lf 119307280490633)) (lf 4362575917) (lf 1135028616360984732) (lf 3244303)) (node (node (lf 106113677893785) (lf 136352327729216) (lf 106113677893785) (lf 106113677893785)) (lf 6644392003) (lf 136904835915945) (lf 3178813)) (node (lf 128104984289417) (lf 129206509478091) (lf 7449927727) (lf 3457381))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 129206509461699) (lf 61030076833839)) (node (node (lf 1187857) (lf 12885991488) (lf 1187857) (lf 1187857)) (lf 864788446912544912) (lf 186922681532436) (lf 140754468831452)) (node (node (lf 7969822186296669536392) (lf 14362001425) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389107741) (lf 140202699612319) (lf 3227925)) (node (node (lf 2617548835) (lf 14630469704) (lf 2617548835) (lf 2617548835)) (lf 1613893) (lf 136355080093864) (lf 3277119))) (node (node (node (lf 319495) (lf 3506545) (lf 319495) (lf 319495)) (lf 7315267629) (lf 15906480331) (lf 1144045712696787118)) (node (node (lf 46731190509587) (lf 16644087928) (lf 46731190509587) (lf 46731190509587)) (lf 1396146674501730326) (lf 122610110881991) (lf 140203773386943)) (node (node (lf 2214830101) (lf 92369177608216) (lf 2214830101) (lf 2214830101)) (lf 69823216672815) (lf 6778806307) (lf 3359007)) (node (node (lf 6778363941) (lf 125358687682646) (lf 6778363941) (lf 6778363941)) (lf 125908377247941) (lf 131407411765419) (lf 3211591))) (node (node (node (lf 368645) (lf 3162491) (lf 368645) (lf 368645)) (lf 3288719403) (lf 13893198023) (lf 2039929)) (node (node (lf 47832447000599) (lf 589831) (lf 47832447000599) (lf 47832447000599)) (lf 8120705081) (lf 1794139) (lf 3187075)) (node (node (lf 2214846487) (lf 116559507521576) (lf 2214846487) (lf 2214846487)) (lf 35738356228145) (lf 130307766132933) (lf 3375401)) (node (node (lf 88858040197222780681601030) (lf 139653278580836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 98531217785703672605851654) (lf 8389501029) (lf 3375445))) (node (node (node (lf 385041) (lf 3473791) (lf 385041) (lf 385041)) (lf 12819226791) (lf 14027423888) (lf 8523849851)) (node (node (lf 18143619751945) (lf 16912449543) (lf 18143619751945) (lf 18143619751945)) (lf 1564861) (lf 121510733455565) (lf 3211529)) (node (node (lf 8191210140627843104918) (lf 15704342582) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9445602264933595545760) (lf 1612345298024710182) (lf 3391797)) (node (lf 128104447402149) (lf 1477220814650114056) (lf 1135037413930598572) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (lf 58827026554915) (lf 1053955576194228418) (lf 69826438291503)) (node (node (lf 663569) (lf 14228168788) (lf 663569) (lf 663569)) (lf 3825508373) (lf 121510330671253) (lf 1153060608667254972)) (node (node (lf 17044376608787) (lf 15301640209) (lf 17044376608787) (lf 17044376608787)) (lf 16980123837) (lf 1004422578034032798) (lf 3227927)) (node (node (lf 6644097059) (lf 16643981384) (lf 6644097059) (lf 6644097059)) (lf 55530505150531) (lf 67627415085163) (lf 3408193))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 15906480325) (lf 7449747505)) (node (node (lf 5704491029) (lf 17046741118) (lf 5704491029) (lf 5704491029)) (lf 4362543159) (lf 122060287959190) (lf 1153061708313116862)) (node (node (lf 10537361557) (lf 116558433779736) (lf 10537361557) (lf 10537361557)) (lf 11732696719070564040734) (lf 7181459523) (lf 3277089)) (node (node (lf 125355601207428) (lf 138552827412566) (lf 125355601207428) (lf 125355601207428)) (lf 8412670172895966150788) (lf 129758144315562) (lf 3375433))) (node (node (node (lf 9887797121271134814212) (lf 3342715) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3154468903) (lf 16040714439) (lf 25233924152)) (node (node (lf 47832447049751) (lf 14362001415) (lf 47832447049751) (lf 47832447049751)) (lf 35737953443865) (lf 1558312547387064346) (lf 3252619)) (node (node (lf 4228112407) (lf 126455112319016) (lf 4228112407) (lf 4228112407)) (lf 11806208975238779568160) (lf 129757943210180) (lf 3506473)) (node (node (lf 126455112851590) (lf 139653412798566) (lf 126455112851590) (lf 126455112851590)) (lf 127008023044291) (lf 8389500973) (lf 3490133))) (node (node (node (lf 647215) (lf 1089543) (lf 647215) (lf 647215)) (lf 1450033) (lf 5704933395) (lf 8523833435)) (node (node (lf 10330428900450345582600) (lf 10200743953) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12684976283) (lf 139103053766813) (lf 3195149)) (node (node (lf 35736342732825) (lf 12885491776) (lf 35736342732825) (lf 35736342732825)) (lf 1597507) (lf 130857454854342) (lf 3522869)) (node (lf 128105521160359) (lf 58829979623499) (lf 1957999) (lf 3473761)))) (node (node (node (node (lf 565253) (lf 3309933) (lf 565253) (lf 565253)) (lf 15772000427) (lf 5436448843) (lf 131407411994799)) (node (node (lf 1712273) (lf 14630821978) (lf 1712273) (lf 1712273)) (lf 169328817668116) (lf 120960574849172) (lf 1720444884832075838)) (node (node (lf 10671595675) (lf 15704342545) (lf 10671595675) (lf 10671595675)) (lf 139101174472861) (lf 2883664) (lf 3424537)) (node (node (lf 2751766563) (lf 119860995244116) (lf 2751766563) (lf 2751766563)) (lf 55531042054213) (lf 109412288176133265261609002) (lf 3522881))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686309) (lf 5436465227) (lf 1657385143260282928)) (node (node (lf 116558434312324) (lf 10200743943) (lf 116558434312324) (lf 116558434312324)) (lf 35737953558569) (lf 136903762043093) (lf 141304358969537)) (node (node (lf 12684894365) (lf 126454038577176) (lf 12684894365) (lf 12684894365)) (lf 140200686117039) (lf 59930162520101) (lf 3522851)) (node (node (lf 56627600613411) (lf 128657491050586) (lf 56627600613411) (lf 56627600613411)) (lf 56629748359235) (lf 8389501035) (lf 3490121))) (node (node (node (lf 1286277) (lf 3441021) (lf 1286277) (lf 1286277)) (lf 91277957943850287122169894) (lf 5436465225) (lf 141303956185273)) (node (node (lf 86871620378758) (lf 15301640199) (lf 86871620378758) (lf 86871620378758)) (lf 106115288604825) (lf 122610379350219) (lf 3350935)) (node (node (lf 12819112095) (lf 139649252048936) (lf 12819112095) (lf 12819112095)) (lf 106115691421881) (lf 129757741613220) (lf 3309867)) (node (node (lf 26940786663433) (lf 138555109113976) (lf 26940786663433) (lf 26940786663433)) (lf 1035945575395639430) (lf 139104127639781) (lf 3424599))) (node (node (node (lf 1695889) (lf 1187973) (lf 1695889) (lf 1695889)) (lf 4362477613) (lf 6107586627) (lf 208915598884972)) (node (node (lf 119307280507017) (lf 442385) (lf 119307280507017) (lf 119307280507017)) (lf 1400987) (lf 995415378645057692) (lf 3326221)) (node (node (lf 87045020344130017658339344) (lf 125357211287616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 6644342851) (lf 130857387475110) (lf 3473719)) (node (lf 128105521160357) (lf 12175328513094859710530) (lf 7449960495) (lf 3375461)))) (node (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (lf 3288703019) (lf 7315529805) (lf 140203773452463)) (node (node (lf 1812127763) (lf 15436128358) (lf 1812127763) (lf 1812127763)) (lf 34638307581975) (lf 188022327492630) (lf 1720444884832075838)) (node (node (lf 1286173) (lf 16912449553) (lf 1286173) (lf 1286173)) (lf 35738356211743) (lf 23622975520) (lf 3162395)) (node (node (lf 6778298403) (lf 136353669906516) (lf 6778298403) (lf 6778298403)) (lf 97926681115943859833552900) (lf 109412288176132714901618730) (lf 3227973))) (node (node (node (lf 756683911430455428) (lf 3449251) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218149) (lf 7449731147) (lf 1007715)) (node (node (lf 30238247673875) (lf 442375) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136297) (lf 136354006221012) (lf 141304291885248)) (node (node (lf 14832607389) (lf 139648178307096) (lf 14832607389) (lf 14832607389)) (lf 1144019871287591070) (lf 1603340847750594596) (lf 3162407)) (node (node (lf 30239724199971) (lf 126459138850916) (lf 30239724199971) (lf 30239724199971)) (lf 47834057990211) (lf 59930565189709) (lf 3244363))) (node (node (node (lf 1679517) (lf 3359103) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 5436448841) (lf 140754200363192)) (node (node (lf 1253401) (lf 15704342535) (lf 1253401) (lf 1253401)) (lf 105565532782744) (lf 122060556427466) (lf 3514795)) (node (node (lf 14966579355) (lf 14362001462) (lf 14966579355) (lf 14966579355)) (lf 141300197728433) (lf 56631493189671) (lf 3244337)) (node (lf 10920724719606218145800) (lf 44535120437257) (lf 139104127639725) (lf 3359067))) (node (node (node (lf 1433759) (lf 11275378728) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 186922681647172) (lf 141304224653533)) (node (node (lf 119309428007061) (lf 589841) (lf 119309428007061) (lf 119309428007061)) (lf 4362575901) (lf 122610245099727) (lf 3260687)) (node (node (lf 725166411895472272) (lf 138551351017536) (lf 725166411895472272) (lf 725166411895472272)) (lf 13356277955) (lf 136904835899561) (lf 3195197)) (node (lf 128105521160329) (lf 120410282221763) (lf 8523735119) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p2314263 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bec14c87670ed61b6436e87490ffa150444c857f161b2c3443e4afb868e190445280e510f2005c00a801316520a643b686df0f9e198c25e8afa965322941a38a9f110a039443c80150026004416e887d05321d9c36c874916150d1e4528b29068e039443c8b71164f005c00884bd097622344448891164e2c0256ec6e30fa612721a3cb29114a2e0c1a388850d6e22b444082b115ba21f21a3c2c310fa15fc2be8899113a222455287f90ff61b6436d881f10ae27c445486b3115a17e4231863b068e2df25c1c2ad01ca21e45ce88911706198a5cec2ad01ca21e45cdc4bb0cc52e665ca8676972f0abc4404b9595622142593c7c90db21ec45934b938a9e19fc2484b29965222225c8c8550e912ca600a8013152a2ca25c7c3010cf52e36190869897172a1c24e4b89907e1f5a5c3ca2909392e1643087d2970712f4446888916022d662318b5895bb15fc2be8b7d1132227414f85210bf22b745524b8194ea1fda5bfcb7b11392df62bf857d1132227455285f90ffa1a5c36e886696f72a9444c432b80e20cac3c3c6ff10321e1a3bfc84d0efd2de62948a9b877a158a072c0e5114a0b3400a801305321d9c36c883b01ca19344524703802e004c24346d780e21b5c38140e5953603925bbc35316eb18bc28e4b7396a61a525b2c80310c21eba5afc471099d039644880bd16be03945b24b71855a19825b2cb65096e2234444801700262dbe2318b399672121a5b6c7c910aa1faa5b5c48716d31f2436c87eb0a312d9600b801109620ecc444846307ce147459a87b296bf22445b284b7111a005c0098b5e96531ec45944b67861e1a2a5b2c891017a2d9436e876b151d2d9625883b3002e00443da83e711112d8e1bf83d496c31b643e4848696bf121c3e786df0eda2a3a1f1c46307c61ecc36d8b5d8fda145a5adc60d0d292d663e486d916af1fac28b4b5588c61472436c86d001e00323a8c6e10ea11d2e41f874a96a72ac43fb4b51969e19ea552c017002a2a925a7c9e50ed12d364f287ca969717e45a4c5210ac52d1e2908566968b2c8c3a44b438a122d0630e86a8967f1a5459ecab10fd12cee133808496731f2c59bc51f166b1b6c3f64b338766158a598cb2b0f1d2cbe21d8694965b1df41844b2b90aa1d9a594c01700222c9e23183ea964b1ec4591c8550ff12c864fe8746963f1fcc38d4b1d94ea1fa258dc8650db61dd41514b198ee221843c64b178db620f238fc8490e3d2c5641e883f0f212c4e17d868a96230c841514b0f86020d3a390c84d0e412c3600a8011161709e40f04b098816138a583c49d08821a52582c5ff0d292c0e371885f0d312c0600b801315f92bfe4208a3d0ac92bf6234848295f7120c4464af98ed607743a6c6dd0e992bde322876510c220aa57ac4ff08121392579c5e300c52bc635b8aef8afa2bb616c865e95d719ec574c83b15cf21544294ae5896e198a571c4b70cc129fe00b801314fd2b8625b865c95bf27f43b24add8ff2159456dc6d910092a86550874c95b3140c25a4ad78bde15c256ac40b09c91dbe370876e95a70c540314ad195661932567ca9510752b3636f87ce95971ae43304ac9876612c2563c483158b1ff441287cc953f1adc35c8a9e95870a64560c7cf157f1fcc3b64abd8f622aee42a87c8957328cc3b54ab7874a124255ac5f90ca61a5c559c8391563218442f4a958db22a52557ca7510712ab631d8aab907a20fc4104aa98a0212d2553c3bb0ac52a96290854095471ed4550c82510812a7e456866711512a7641b87429537031c4404a998d6a1a1a54bca8b0e9d2a563b38298952701c437d8a918d961c8408a4a8f802a004c14c4a8d8af21972545c6df0f6d2a262eb8688950f1f5c41f88648f5320dc3d44a8588e22a0e1e1849c95030ecc2ba4a7f88d6120a53eca430ecd29ee235888c94f30ac40de82990ace29de3b28a7590c2200a539c3970a8129c6290853e94df04fc27d8425086216ba536c67108d61912527c425149d29ae25b84ae94d3217c43286e30db61d943c68775052e0d3c07082a4848f091c1084a678f7621243cd4a658aaa154421783a894b7113c52d4a638c3e113c0424a618a4616d42cb4a5f8a4616f42ca4a5d90a2203e430880e94b709ac0424a59884e08d40314a5785da138a52ac2af0c7e09e40de81a50aca294e0ed8a51900621843a34a4f884e1a1a526c2ed09c1292e10a82f894930cf419d8084948f11fc1d98387070929163fc8a4390aa20ea520c0cf019a28ea51fc777147b20944044a3b838607144f5c9eb000d28e614a81950aad28de19e850b0d6128d6175868c94671b743fe4a31818e0a92517c641145b0e5c23f4a2b837a0a8a514ca210fa5289e21885a8944b168c350868894470bc43554a218dc61f1a50fc5570a9e15fc0d64a01800e069c5004a1d89da018a50dc31313e92866205800c942f13bc2714a158b5616c4120842700c5284e30d86190109284637d8a0f809e283636586ee941717c42b24a098d8e02a4503c6c5000d281620585ae9407001c500c04f0d8a212437649ff907227f6430877093f71acc35549f9907219224fbc8030ac527d62ef85dd00c527ce28284de93e3171c4f7c3010cf127b6202838493d701c4364884d0df527a637d807093cf19dc4f2c6db10ad278e41589e190c220e24efc3810b51277615a82c712b1) (ReplayFast.packedGroup 6 0x318c6324b87970e30c2631c46918c531a60de8c6784f2077a632c8f10172040a631c0ad18621f1c37187d31875318603988b501b9317e5c2883898bb153c4884c5b818e127a62cc6ab0d120ba42d54c5784f218d25b9c925123219b40538b7298ab17bc34a4c51814e24642918c511865314e234847e98a31fe4627c6d9189b1fac625c9011893118c28b4c4788fe31161cb8900988717bc2b14c41970a1d9261fc4e909bd2dce29185b50be62dcc29f4c3d96a614fa61dc49f018e23e261cc66d183d30de29f882b8fee1ff6371882b0c891e5e05389190a4602843cb88f1186e241461c84bb12122404234839709061f3436e87fd0b6a150a61cc91d1232029c61ac523186a192261bc523097a24745e58c3590761b643fc8c338b6a14fa618c469090130be5e0853e985b2e9429f4c2b948a14fa4f1c64513c6193a613c05500a2309a614c17516a9309e24584f6984b1b8c42f8c23971a23e23cbc0df18411b8637087969843014443b80b49837103c2714a218c06158a389c33506d5029e48c8523032a029c36c8805182a247460d871311fa305448e80a70db21dcc510891897eb05d40744a218cb6196415681950a46025404881a511ea0b7410288f911e206cc15382a3018e0c6c1908909124a12dc5fa89050d5a02b4280890d08d629b42418a2110551c4e60a891d18420b643894c21982a247405386d9100a065448c85231837306c3894c1f8be61a5260ec0c711e1306e04a80910402082c0d9857d141624524f2c9e50ff530662318632982f118c31e4c15814e1b64609c83b0c9130463278c0f857623e2606c31b18170c3c1b44c098c0615925fbc66917ed301e0ea834c980b0e5429e4c0387160ed41f34bfd88e6281a5fcc387092d2fde2de867897e706f42b34b7588da11bc50145bf8a4616fc1cc853c814f029c389c1a511e91b1e3b888610e25043e3598686814f20b40ca89190a4614cc4588873012a0244043805500a6029c48a810f123a15f4102820b03660ab432c82d905ba23e447e88f1033e069c2f485b516ea2fd448480c717e60a9c1ba84750ee2001c37186c50e262404363816f072a2f6a5fac4b712020e5c4824bf38932191433486711242243434384e909812dd63fc853c8e870c8438dc2a30eea1b6c4328696821f043c48c87f90d9d1bb62f7856e8d9f148c365c5b50a79043e0538919021e23e20b7c16f015603a2087c53b0ff2192441e86db1042043c365890108c61b3c31e46c9909a1b22367c2230c9220f436d88210fda14ec29188b110e6021c5ea839508c6241431984b90bea17dc47880c300e21be436386ed009e05c45ba46cb8c92210c36f871b107a1b6c41088390dc61dc429d87f90a461b2c4808bd5120a12e45f988f08d9714ec0e98195116221cc04a8091010e06cc0c38201055a24045ea839508c6241431e86330972088c12688f103921cfc36386ed009e02ac0b880e8821f192441e86db104220e437187270a76191c0e98195116221cc04a8091010e24245fa81b3030e080448084c3072a0e2c23182d70c7a18cc47e8223049a17d40e4873f0e821d0c36386cb0d9e1bb436486fd009e001c0388173019a043c18f815097eb0ad4484853b0c9220e4371877117ea031c47880cf017a20f436d88210fda1e443b388b110e6021c1518bf705ae23f40d3831d17f22ff41a48b75180318cc5ffc46312012ff631a863d06aa17d420e8bfb82e62846508807097f30d1428c4bf78636025404980910202028448084630c7a0a5c17d834306c623f25fac2b5054d2fce16082a697e3031c2504bef818e0a9a053c9190a4616d42f880a697db0c3c3444beb89d2143a5f4cb6507c1029e3fc81950a7a2fa448e8649107220f437186db100620842b28635030e088c0534be992020e5c48284b712122f9e1de89f788c618cc40e886113ed029e0e987c9116221cc04a8091010e192441c883d0dc61b6c3b88803104215942b186330c6a06cc1b8841d07b610e410082ad17ce1b2c36486ef0f3a001c027839b014e11bc2404be7849222c404386fb0e821d743d38071038e09ec1e28be5863e033c1524be382da0c7c1a94afd815a2bf25f0c075116a07425efc1750a392f76235847e97b71bb402749e793ce20f25ecc46917af02b42404bd5872e14f2503c6c7140d2f4e18d82fb06d12f461de849c979f0db447e4bcd90862b342404bcb8c9e2f2615a88f8978f0cd41b44bc5815a0a5a5e1c53d1783279c3fd4bbf872e2ef629e8bbb958a11fa569cab90a7d1eee42487ba875f0e0421183ae88570c5c5694429885610a42a74bb9949e10325dbc42d07512ed65d885e10bc628740318bb3862e1a2a5d8c6870d120c5450e4baf859200d40774bad936212dc4d14a1d89de28725c8cb910ecd2eae25c84b09487290c3274ba98c9e2c9c5804ba7858e19325d2ca450c912e8e3378b8c974321945cfcb170c912e7641287b4972f2e5c1a382b511012e5e1a38b83802a004c5674b7d8b66153a5b8c3cf00192b3e567864a965306cc1514b27957620ea57dc23d00c52a7e1908696868f039443c88a515f60ab41a38a9e961b1a2c34484ef13e92a7e5938660868f22941a38afb153e2e5c4424afb914a039443c8afb002a004c59382990ece1b64330874905b60b74586888495f722941a38a9f110a18fc00b80150026)) (q (ReplayFast.packedGroup 6 0xa543b287670ed21b8c36c86db0fa61d243c7885703b60d3433d829f1a17190424f4d07916221cc043857f0afa244448a89010b8e0ef4290867d10a21b8c3e98803093a128c2b3856308e617ec52046dd834a24444808579122a06f41de8d07093a1f4c3ec86e30dba2144404867b1a1318fc2b34d078c82190c33d8ceb0acd341625e88f11a0705d462d8d0199f2146267fc6df066a33fa60ec2ad05b630741524cff8d7a242436f8c9f123a23e435b809501260dac1b482ad05b20b6c17d88f511e21aac06385ef19fe214442988570dc61b6436d8771103e1da41538295037a06540d281d5122a244431a85790b66154267fc2fb17d6248433d867d0cd219ac2d98919121a135c67ec2eb0b5d33ee180867c98c319f433485b318c133e65c287e899c70c6c6574cdb837a0a9a521ca4310a5335636c88530ced1c4e04a80930e252fae35e8a4700ee01cc5f54cc7900a319636c882d0c891b7e35e807700e6145235eca470d7a336c36f8ae312391b7e66d86bd11f21b7c6638921124a291c15a8ce319aa12e463288fc99b71af436f8cc7124224945238cdb1941338e3338cf519c6244267bc5f90d2933d63258cf38b8e279a671c667012a024c45a887719c61b8c42f8699171a0c6c47e836905f619ec42b86db0ed20a5c050849519e30e940064ce39072192a66dc8f90cce12dc32e8cdb09620ecc67189110af215fc48a88f50bf206f4677c695191a15a2671c66719c633b642f86e310a2171c33b4cdb91f2199c56482db19b533ae53a885099d32194673c6db0eea0a9a672c073116a03cc06b4ce3855a199c04a80930d322e3418d88fd06d20b6417d88f50cf60694653c85d0ede0a5235ec6df198e291c03b80730a26135c35e891d096e329a670c63319bb217c666c8611039329e49289210cce3374653865705b2333442f86e310a219dc2d985c7122231e42a84ccd80ea22d434a85ef0bf224540e68570994f249449086670cc6329c33b88510dc6217c6664ca780ee01d42d985c70b6e2444653891899bf18a42d44cdd91f224943338cdb91fa33665c68cd790be1b8c4288b8e8d7b1b7c03b80730a26136426b88f9198e248449286470d7a0ad466b835906ba1934333807500a620e441d86e30db2217c42986950cee17bc2d982f90b52086a66bc8f9056a1b7c6638921124a19343338095012620e441d86e30db2217c42986990cf60c6c17d836299ab199c04a809306d60db418d82fb0d32334e5ca867a99a319dc667cb950d2933364908667012a024c34a8699187217bc18d891906c60bac2d84ccb8a3219ec664cae70fd5331e523807700e613a42894cc58afa23d236fc05100aa140427d8a470dbe3282661c919197317c4294856298cb31944784c7f8c56145a36fc077116a014443b86b3096e198432e86df11ea0b742be8ac909622d8c6614ac980e622d406b46df8d6612dc33082ad00a221dc63f8915198e24444808463199223f416d88f911e206f401a86df03ba065456486e30f5e3312564c91500ee22d43b88cb9054e14a405e89190962175c5b185568dbf1d1c3a786e30dbe1dc43db82a707d202f45644cc99202118c13c8cc11979331e0e986b30cba14cc2c24cbb8b661a22621c3b3188531fe35984b70cba1984156805110ee15e4480891108c632ec47e82db11e2069401a8c7f0ece1b643d88cc587d60e1c661c0b5092931fe04a809300aa014c43b829505320bec050868906d212542f486a707560e0463f4cb3814232ca65dc90108c6244413c8cbb1983208c36e87ef0a2d32ee359863d0c7616cc2da85ef197532fe18d8cb70c6932f6359863d0c7616cc2f785f11977316448c4cb98ee2200c1518565063632de2f786aa996b05d44784cb3870e1252658c1a514e132be40486dd0eee0a8a64dc3350d55291e02a8051148e326c28084f6995b02540498c0d0d3932ae34e8ca9864223e264dc05500a213dc26b8add11f22494482807700ea326c320866d1232327c48e890118921fac36c87c908fe0e1c1cb89110bae153c653c5a9194b15e43144ca38b6614f264dcc9b1943247464fc901193b312459a864899370254049890118921fa4371885f171a1a6447e831b0d72302a64cc6951897217c37187e91895325e0ba8518992b02b414c4c93837a159256dc1bd0c8a159456d882c99230c8458d8b8c991f20fc3ba4c8d90ca322e41f88069913069414a8ab914e5321e4348acd08fd32161cb8bbb0a89320e18d86989903290c3e44c7d907619325e6cbcd0c9d31862d4891895bb015402884fc948f01dc039851500aa014427e807300ee143c26b89051212318456e88f9123a22d443b82b50c9a0034234883910761b8c36c87d30f92291c24e4add920a2b74359865f121211a463e891118a231fc309891518de240263fc6ab05e216c263ec90900ee22d443b8579122a0f6448083bd08c612743e986e30f5e0f841c3838500192b76482890908d201d445a865b09820b6c16e88fd120223d463c81cd15ba24442aa8551070e16cc23f827918f71f3c60b86df104d2b762348c6f072e245423f85750f8e0ecc56e4c7980a621dc0d64c778fb631d63f9877898e71f5442a882c98e306f447a4c6f88d231b61de839718d71274514847e98cb0b4c0ba8c638c9a146459acb35107931866308909120a024c048805110ee) (ReplayFast.packedGroup 6 0xc6c19088fd061e0d8c56482a710ee22d416b88f5037a35da6bfc6bd0c9220e44308771095e02f447c8d7d11fa0aec152831b196935f635a8d268eeb014402a877509ed35ee41f883d182135de5b889148eeb1dd46504d5d8bf232a2678c1a505312a4e12a8a92995319bc6004c27877a308e24e8563183b28f43ec46518ca2200a606cab30d2930065d086948eeb35dc6788c270d7a308c3ba89250d521ab43308c010bde30342d98d5c981b197433089010b0a118c16c82dd0c6623f4478882302ea20943f7851e980317bc18d891100a601543098901123217a423185b50d120bec1ab88fd184a18cc6b387928eeb35dc6118c270d7a24343378c0111fa198415688f9181a1a64432883f0eea0a9460e80bd14d62422606c09501263032600c90d0cde300417d88f906422e3442f88610f1a1984612c2ad069e0d340ba827911e20b7447a4c01921a19bc34485b31952309448a85f90d32219c41288231801309632e857d120223d413c8c17184a2072611cd77121a1acc492866f0d7223f448084630a2e1fc43f98869184535e664686949aef014402a84fa99e3014402a8cf109f535d62568d73879e35c643b88b5001935be2bc85709adb1b644924d6b893a317c3294cf199e232826b2c5f31ac3338461c4d2987661272678ccf1121a1af469489190ce235842bc857f1202245447a85290be2118c6b586a90af22454492869510ca20fc4038d6511f135ae35986b9124a23f434a827910ce35a631d8d67904a208a6b0ccf11a52246461386bd00a621dc331865d0d6619fc492854f1ac215c42a881e50359358645a8077122a2d8c2568c391ac224226b2c57f18e215926b1c3871abe24026b0c865070e20fc48087b31abf0ef46adc46307c134a6029887700ee01542eb85a9081a0e0450f4cf1984e1af403a805110ee22d403b80551a5224746ad8d5d0c5215e42a78cf109ed3576359868905ce1ab26adc07500ee19fc2eb8a8d0c4934a62f78d290b6624046abc463173f18cc5cf88209a5317bc4868d291aae24926acc649164e11fa6abc66f193134a669488fd0d6a2fb2694cd291201355643b88b519e134a66948c109aa711c46a8c3bd1a9f31246a6ccf90939352e2408abf8f9e2afc14b4d49870e11fa6a3c6a9124935161de8b489a87184c48c80a71a8316d469b4d3f8bf20ef469ecb8b0d2934ee06382b918b60c8463b82a49a730bec3444c15923216d460a8d378a4614fa69ac57b0a9d34ce14f85689a630a9452082a28dfb1bf403849e793ce1922697c3bd094134b63718d2395d2192268bc1230229309e48680930122014402a84f7184e345c6918101097a0ab448089e1123934a641e8b35907e347a4f0cb35189119464f086509a4723c4691891d096e240469489089a57083418d82f89a5311c423185170fda20fc3eb8c3a9a4f0cd43564d25866a23f2691c8f11202347c690c83f107a33fa68fc7ed1891345e05e8d17097224244808d1d88e2127c68dc7d310c234663f48c489a2f01cc45a80db096e328268acc9d1239341659e851899ff0b343264b35966a194a65ac6df0d592cce28f8a5d8fe61fc236cc05500a21b6427d46e38cd21b6e2db86768db3248436f88f9066a23f418d86bd116a0154028887709fa003417984e506020abc2058381123219a433d885310ae1b6436d878f10761da41a7829702ea02844788495097a193448e46df8d7a01dc03a805500a6014436f86e30d661adc49086b111fa13ec27e8a5d0bd6189448c85b700ea22d40298877001a23e410d82af05f20c0426d867d10ae1b6c3b487fb052e0a540508beb1222148c0538495070e14f252ec9210d7a22d402a805310ee003447c8c61055e16cc2f68301074a19f442b86db0ed20a5c14a80a1032a125432a85548ff329742cb476795d219f2371c91d11f20ad445a8877001a1af435885ef0dbe01dc03a807300aa014c0288b330d6a19fc47e87f909ee047417c821b0b4e184c0e8864b107220ec41e86e30db21b6c40187670fda33fc1d283850aae065414c80a112020f6424a8463097232d428f4cff922a0254048805310ee24440d885210aca06f447a858104091fe647c82b5116a21dc00686bd00ee01d402984e9120a193441d86d90ff2318448c862504360be426d8cff122231143674cff8c9a20f436d88210fda20ec36c87c910721b8c3b885ef0d7a291c1c3837f08fe240423484631212147c31d84b50692327e05e82a498c3102c50282f709c92cce47c82b5116a21dc00685ef0d7a01540298051124213f427d8c610c26102c48a84e50c960bdc41c883b140a1b8c36c85b30bda200c42983a50cee0e1431f8b3298c3248447c82b5116a21dc006807700ea015402989190c4a17ac10d866905f233d426d891117d70e94523c54f0ad60e1236fc6bd00ee01d445a805500a6014443b86831242003417686b111f20c6435b891d09f60ad4272840b0702246431285eb0cd233d448885570a9e15ec0d646dd8b8e14f235ec8f919fe2fac36f86bd00ee01cc36e86a10a1e135c47e89210602291c6278852948f318433d46dd8d7a242467f88fd193e24745238beb12421b7432e84bd1a0a23c43208d1382ea344628c8d0f8fd6343636c8853171d1b7635e890917d6248464f891d19fe1b7447e4d0788e2316a36ec301055e341c47a82790dba))) (q (q (ReplayFast.packedGroup 6 0x24842b1863f189a21544298677179e368c2d98adc8db324843bd89150a42158c6c98805124a215442986d911692dce1de89009433148436e48b58ee21dec48a8921143222d45b98bcf9ac6240459acb350f6522d649087750d7a21dc45a86670cd2249448c86ad001a0bcc56a4b738cba19dc2d985c712222b762bf8c790aad28664908add0ee21dec48a86bd012a024c24484bd11e2240423183bd143219043218b730fe2158c402880310aa218442987e90cf6313c28f82fb0cb605d45e74b73812a024432c8655189e215c41f87b3100e0fa42b3803503662dca627c6770b66171c62e4a198ef6245456e89010ee20ef423184bd11e2122449086bd189e21544298a191b1a19546d185630bf235b26d1c63f0a4219dc5be89109b1b0ef43f88d8d0ac52866401880910c220943f487af0fb228626c6c63f0a42244433b8d878b66351e2ab854f196b15fc63c4c4f8f621f543f58a1987d21284071c0e30a3d1fc62f785f91a8d1dee3ba877b09d21fc43b88911120a11a465a89008ef71fc43bd87750d7a21dc45a800d00a601542f68c608fe31dec6c387750ee21fc449084e90bae24142a78469070e11fc62787c88fe31dec3ba86bd10ee22d433a89010fe2363449247f18cce31243f587f110aa1fcc42988690cee1a542d985ef143136862e383971b3b19dc6cdcb4d08fd1f2e41f87ca9b0f15e44888d871242171c02980550bda24043bd877510ee22d42318a190bde184c3198925103e365e3338cd49b0f24042bc89110ee21dd427489051a8711a465ac39719332d6423f4c758fd631223bdc7710eea24643bd85790afa244447a89010a4616d463a84e9120a11a45df4c758b6a148c4908669034a30ba3bdc77b0cba24643bd8c750db224842db8669124a2e6461c4c758cba1acc49285f3183f19b464c4b73841223d23bdc77b183e31d436c8b7298eb307c48c86bd00a601542f58b730d522484028805509fa12242a789110dc627946a14c51907e1fea5b9c05500a6307c2f5805109fa12242a78b731221307e3b8877509d224143bd8469123201d403b8c1f0d66249431385f30cda15bc34a83b31715307e3b8877509d224143bd8c1f1222197c234849918a21a242d98c75098132160ca829898eb014c43b82db05ba240447e88f504f2305c410883f0f9611fc1c381ad0aa9314615687710eea13a4482846905f61a142a78551070e06543e7c47f0f9e1fcc3b68294983f11a448c80a70b6a3214480477b8af2314448847718d7a01cc45a89090ee224743bd84bb1b0e0ecc3ba89090d7a01d443b88b500ee1ed427282f305ee003465a83cf122a307c31485b0983f246449286030a5219b42b18807107e219460f47b590ee22d41c1800c8ef71dc448e8d970eea242435e8877116a12b43bd86b30d5a0bcc3da800c8e2f20fc38b477b924a1af43ba89090ee224746cb84ad095e13a4049809100e6014443b88b511f2366c47e832118ea19fc3bd8d9c9b3f2f4c4334d9d81ae02e408547b5870613923bdc92511f202f403a8877116a01dc1568657054a1dec3cc886b0f6a245431485f914321a5c33689188f6b0ecc482887700aa0f3c48083a908c61ddc41287b507c20e5c62e4c7591f21af44848771123a365c25784ad1b3623f419086611ae636723dbcc750f6d367615688f9076602f403988b5122a035c16e88f5037a0a943bb8825101217e42b44d9b80e622d435c8d9c9b2f366c6cb4d9d8cc20b6c06b4d9b8ee22474484805100aa12dc27e4d979242365c56e4d998d6e19826cbc77511f21af448484af017a12b404a809310ee22d4006838306fe139424a82ed05e6339465a8363124a23f433383211b1d365616f86629b1f2e3c1578d8e9b27199c2e38b4b19d619da6c8c83f0f65363e42b8c8f05491dc63b889089b171e643bd4a19943216a25e9ca3d0ac52b2636c86a88ee31dd43b884e912422b24696891895931dd43b88ac91202118c2748921097223c42448647012a024c5e989151b1e249435d86670c9220ec41e8855107e214c3f686770cf6147c2d985c705f605d448888fd0a9e362c1b64d8f97a624543ba877109d21af46c6c6d91b092f4e3ba87711592240423184e9097223c4324883b107a215441f88530fda219428f817511fa2f4c19a8cb497a7248432380950126249435d86670bf219ec5e98696998719b434b477199861af425a80bd11f22b745648095012601cc45a80d701f2192441c88610ee20ad4152831b196a249419088fd061e0d8a65ac6bd1969330e43b88b516e20ecc3ba8add120a1af448a8649108220943da88091b1a240423183e1072e244466185d718c1363645a807707a92a8e55183e093cf199c4f34d8b8af60b926c4c3cf1b0f035c25a4d858c261aa26bfc5210b8e2f526bbc5ef0c6535d601a88f495931af45648d7512292b2647c8d7f017a35dc49087750d7a12b45648925056a192c41c8d8510c217bc3b886b106360a926c2c3b30ab220ec4208855104a214c40486e30ac6246431f86770b6622d403b8c6107a92b261d988f9012a024c33385f91b0220ec420883d10aa209441f88531012219433d85690d2e0bec0de831b064223d456488fd1b070b5c1b14d81856a192a6bfc6bd095d35de35e84af11f235fc49286bd0c9220e44308771095a0ad447c80bd054a23e405e80950126) (ReplayFast.packedGroup 6 0x204614a8769907e1da237dc83b0ddf2154408460994fa19322e2c1e30ae1170e3338e370c1201c437d884d0dde19dc2e285c3009d39162ec85a90846153a721c9f50d11349669280709c8305a428e4e3f846a086a685c3bd1a1538f62318649166f2cdc41e4e3b8fda147271cc3e907d60dc41cf4e37860e19ea71ac25504a60a8a719c0ab060e0a5a718c327142138be31e85b30d191bd602787e70de938b6238849c9c57190c29e4e29877a389e2b186430939387e3348dd58b6e19e237cc6f915db267c64e89829493118c6708bce93ef09bc1054803904620943f746f990061be45764803911e241416c86f91c3e26845248995130615fc2be899913360ef44fb89a316962014401885510c2214c40e8dd493ef0ef4290888f120a387c4d085c70d5617bc4fb46f993061adc35c89a31342118c37c8bcf1ba7217c43087e90a2d1be635b89a3149226544c1895d05b2074c2f786010bf217fc2f9899b133a15f42b78571076606cc0e58e19125e374c37c4e19818e0acc1538c770945374e482888f061a0bac50a4b7195ce1f5237cc463119a240c44688cb120a223c00680df07660f341c180850b52050c0bd85b300e20d8c37c826f109218f43728821006e20fc3d983e894932414447898316e2374c52489a305b2387c4d08dcf1332118c70c4e1f861e1a24345836506ce08ec218813900c529266e982d9119a24145248e1d897619826e2cdc50c65374e5b882d91306257435b86b91346268433384631c3a12ec32a892f0566387c6e9899a9c4b30e45ca86e29ba72334482888f007a260c2318dd305f60c34185835f00c6082c0ca81b1052a1dac412800d10460e8c5be86329ba72334482888f007a260c2318dd304de388e70b863a9c4306cc6edc0bd054d374e1048363039600346e983cf0ade12d40ac8dda9c3f260c23188cd120a223c2ac8e1d0976195401e8e1f0c7618cc6d6826f0b66171c4ce8209041626640d58a1f03a2003413489de9c3f199c70b4e1d9c32266470dc57f0cc5386633385c70c66385e40e886110be1a525b8cb710bde1aac4d185f915de266a5b8c5ef119a223c35b89a30bf2266c2be8b710add385633386789c2714844cc4e0f86e2383a3c3c78700e1384637386c98d92001a707c6350c6609ec20e876107361e863f387a09c1b18fc34a4e0b8dc62672506c27b009e28343ae4e098c8219da3cfc8370f3d381e0e585749c0b092c12482a29c07028414b479d909a1e72700c5b30b8e2fb44d04dff8b6a26726fdc5ef1bf537f609780b89bf7128c1d985729bf305a41b14df7876615ba6faccdd0c6937ce335867695bf2b7c1534df1818e24ba6f7c5c70cf937b630986b09bd717bc35847d38fa619226f4c21b05f1379e0e1852d0ac9379661c899c9bc717ec2fe80710f0e0cb26ebc4270bd5292635586ad08a2142c524828106ca375c1b54de18c061a526efc21705f1377611881b09bb711440424dd9832a0a526ebc30d02fd37562fc86670b8e18d433c826f05f60d926e9c15501ad3606432883f107a36026e8c5010d6104b60a9812d02fd2abe55786489a17342c2b14dcf8afe197a6e6c633199b33344014dcb880e0e12404c8250bde20242b44dc988e2265a685c64309411f4e41c88610fa620f441f88651a161a526e3c6351b8b19e46e1cae7103d37060388d250dc9179e2d9863c8bcb179403085e6942717bc18d88cd120a284c34e89a29b7f0ad44ae4a13867a284a3d2c8490f4936f629085f90ac930f661e8c389b77017c02e85e89b73137c1208131149e018a6dbc16102ca29aa6dac8570fda19ec09485189b670ca434c4db18c9a29f414a4daf89e613c40314dad88c617c42db86329b5714a43224a6594ca36a600f8554977f14845df4bbd88d62ef2657c1bd195e158a59dc02f1675369e19d86aa9b4b006c00f8494945b11ac5164da3896e124a536c39714da14f4519883094930214524850b0d59364e0d28cf31961363647280849b0f058425a4d6d8a42148c4e44d63968a0772692c8490df133ce55c8294997b0e042074b818ac62e0429e4c738c8a31cc24e4cad8036007c24b4c4b922a312c4928c450db21af4490891d0c9220ec42a88530dc624643098cab8d621aa419a86c29897311449086670db224744888c4799e61922622c9110ee21dd4274890508d21b6448e8c451ab130960d08c1f85fa0a52068c07101a21bfc40c87108fe311fc56285408faf0bcc272477b983a127236cc6d90d7a312c35986ad0ef634923e4cabd08fd1dee36c8c4b0d661dd435e86ad06361dec48a877109d2241460f84690fae20144038855107e1f246128c4712211f5e3ba86d918961acc35e86ad06361dec48a87f10ee213a44828c1f08d232ac41f87d716e61272655cc25122214845b98562984b20843c886b30bae1a2417d8c250cbe15fc48088f508c609e465e4c4b8db2249465686b911fa312c3bd8cab122932b63bd8915124a17e436c8d6311fa312c6564d6398961dec48a8925195717e46554c1f922a01d403b89190c4a17c46278c1f124931760708c30989f1acc3544c4d8cd216f433b4bcf8cce1a5256ec6670ced1b663bd89150d7a1b642fc8d6d0fe122d613c863c8db31dc43bd89151202118c1de86d9122222d44018861103a1ebc3198d631b0d22d63bd89150ee224041de86d91222)) (q (ReplayFast.packedGroup 6 0x22f6018802f0aed126e24d82a6917316a443085ec916721542ab48ab8816100c26b83ab0921225e0d2829490ef0e94438c40b070921862d482350b61217e0ba82cf06a9215611881ac909f2c641a6484d856e06f40ef8c5b0071212e0d18a70801b224c006483f911e20fa41bc887106d20d64418834906722ac4194831914e20c2417c8af105d209645188249033222c40c47f390f61fca3f3c89f0fcd1f9644d87e48fc321fc3f047df912e1f7a042c87701091e2e43a878a80570064015402190de0082424c01d1bb9211e12c885e807f006401f403d803200f201cc089007100de04480368077022401d4039804600e201bc023006d00ee011803a810b21c4042400b80160212006c8d1001920fe466800c906f2314006483591820032419c8e9001920c6472800c905f23b4006482591c2003240cc8c900191fce45c800c8fcf237400647e591b200323f0c8bd00191f7e46a800c8f1722cc006407b80f6003203cc079001900c6018800c805f00bc006402b80560032010c021001901f603e800c805b00b4006404f8f16013a003c78b000d1d8e3c5876280e31f9c03846d38fce1b4a3d5c7e70f551bae3f386ea8de7206437946d590321b52368c8190da11f0640c87c08d9b20dc366473b906e1cea387c8370e1d1c1e41b87068dd320dc3744673909a19ca3dec84d0f791cde42487368ea721243a9473f90921cfa385c8490e151cc641f87308e4f20fc393419390aa064a3edc8550fc11bfe43086fe82a321840a8479990c21f7a380c7990e011c763cc871c88871fcc22147c58fe61f923acc7f30fb5095e41282568ce7212c3394737908e19ca39ac84f0ce5191641a86448e6720cc3224731905e1912394c8310c89110e3e2844284af1d6412b41938e66064a393c73503251c0639b81928dff1cc40c941518e4e054237bc72902a101c638080708de71bfc038404f8dee013a378c6f1009d1b56379804e800f1b5400346d38da6001a368c6d1000d1b36366800694db148c5364a69856629a26c0c5f91bc530be2e38c2e970314845c04a41804a290251dc027147532f60058d888d8b0054362416f858a05ba62cc6b318b12de62f88b7897070ad45c14c8385761932531c03114c5034e01280d282ef022c0bb40b1802602c213dc08d04f506a600a81a88393009c0e441c7804e071a1e2c02907890f2601483c8878f00a41e3439d802e0e721cdc01707350e7e00b839e8073004401c4037802200da01dc01100752ede33389ee96c7199c34b4a5f8cd2297a586c6b917d9217e04a885e956b00c45b14465803e2eda04bc09708c90f4e01883d287af00c41eb43d980620f621eac03107a90eb600f83ac807f00ac01f4467812e119a05ac01b016902de00d80b68173006c05c4285812a0a12144c09505110a2e04a828a8307024c0c141858126061201ec02b0079091e10f824682ff024c0bf4a5b8062296a06bc02d01ad036e01680da81b300b406c41cd805e073206ec02d01b90ea600f83a88177006c05d4287812a0a1a0c0c0930301073e01781ce83a300bc0e843ab803e0eaa1d8c01f076106c600e81b0835f00740d741ad803a06b2096c0930259285e00d8dfc9427108c65e43af803e0eba362c5210a5614b400381a90d8a212439c485f845e0a1a41ec175058a0d3a37cc13f09fa018418c435987a215da1abc359133e0d5c37c895d066a268c466890506620ccc042883d1342284c15a8ad1063624144478697198619bc4ce89970c2a217a509c905111e17bc2f9899d10be265c3378d811905217e20485a90b6227d417a8a16907b267c37c83351346199c5d08c8286b30d5c1ac8aee905b337434b482390aa20b46d54807881216a21abc99b100e267c37c8335134617e41ac89050636223c41182ad06ae32a455a89970cce19b44d08b0d1339208e4cd8807133e1be419a89a30bf20d6418d882313420c3c42f89991c021a243458a13107e20f46df864a94272414447882110ca18d4661826f133a0db409c89f490bf1be419a89a3119a24141988333010a257418d8e0e90471be419a89a30bf2257418d86671b021a5a403c98306b20b646e789990df2380419a89a30bf2118c72b883f100e2d2c1de89950c662074430885f066a268c466890506620ccc042831b0d2e330c337899d132e102457a8a131045395e4108e010c6539560d98e0b854627fe4ff864c95db102426f4853881218542d4435995da0d6437c83351346233448283310666021418d888f0d7226843338e570d2e218c42a88531caa15f42b786151c15395e37c88cd120a0cc4199808506b215f444786ed1cab0f340064e0f856a266c482888f0bf2192c41e883f10ca1a5c66186670cde26744d089970bae10242d7868d042e2872411c2f50b611fee20484528f67085c2d7435993361be419a89a30bf20d644cf895d06360ad4325883d107e219434e435993361be41ac835b12ba0cd44d1833106360d040e988cd1206223435c89a10bf2199c34b886510c6219c41f8855104a1fec3d9880710a6208c70789990afe260c23186330b66153c1c383eb03a200cc1044e53856628c2707c6670bf236f429085c714e22d2c0e286330a7a19e411484631c1d39461bf8574902b209440a4e4f948619e2540c1b3150139360d5820a9c972b445e74e4985b2373a723cab11871) (ReplayFast.packedGroup 6 0x6940ee4fef811e023431d4fed8c021a5a579c5e115e53fae7a081a5121d3fa640f86329fcf00a401284a09fcb1b9401c4a0994122f6a7f1c3990b923c027f0c7ed1b6a11745ed4fdf8b9e19e262ecb890f9631747894fdd870e314a7edccc90ced3f661678fd782ea0d4a7eac5cb0c6906de29681b70ac93f4e1c0842307553f467c284969f9f332428f4fcd877a0f827e5c5c90b963f2637486f09f8f0d547e2c6e10fe93f0e23084210c653cd60ca8f349f8314bc3664fbf876a3eaa7dec1730a313eee05084969f7302640694fb78a42273a7dac4b909253ece12581de9f6313a42494d2988d234a27d7c46312893eb61d48556969f2d3c14b4d9f8c1a0eec6cf8b5a9f5711cc24e4fa9811e39c27d3c4a31f4b2e143d74fa3820e042409a81809f4302f47894f9f88d212727cec4630bf218ca7c5cf8b09bd3e6e2ab8f9990aa16ba7cbc4610a2d3e562d98f349f27274429189c29d0f146428b814702ee11847434f9188be16e43194f8f806a0f9a7c6cf8509c53e2e0af84e29f1305dc379872e9f0f0e1c7824f85825e02d27c1c44107c13e0609784969eff00a40118e9f118d3df62eb868c9ef70ecc1f44f798bae155a7bbc03707d139fe74e8f330a3234940938e7e9eeb17e44cd4f738ed63dc65ce83e097072e0c4404ea19d4202c27b7c85b14ba14627b6c9e50cf13dae04c8475093d3da625b84bd12610396009801101ca03aa7b3c76d163e03aa7b2c19714053d8e23a809f093d3d860a485189ebf11bc05484809ebb110424e4f5b8d161a242f18a1c9eb30e5c1f34f578a4e14943644f5597ae3d4e236846f0d913d463b68acd0ed628cc79f4f4f870e15527a6ceab079e29927a5cd250dfa1b341c68bda9e93218c34c4f478e92076a5d9cbb313ea2ec27a2c46913613d0e55f8c309e83022404681e09e7f0e5c23f864314e5094e126825303b53ce6326883b15763ce279ec37718c93cee6928bdb0732121a79ccd250dfa2f6c1c686cd1e6f11bc0548bcc871b11b41c6847e8e1f0a9471a870f01a53cd61c385569e672cbc28b4f318152120a797c9ab1c3a24e2796c3970a893cae2fc89789e53226c2eb85f311453c9e2f989c09e4b17cc4bd4f238a4626aa790c2db12513c7e1cb84869e3b12ec43d4bb389de2eca78dc89310f6387616d8e1c9e333a7474485189e2f18d431982711ce13c56236852f0e612cc6056883d16620a5a789c469093d3c4623487309e1f02bc14b4f0d82b20da2785c00b005d3c262cb841b0b3d3c1e2ed85569e0b00d41f54f038b9211843194f01834a151277fc0b10e0e1bf26dcc68b0d0e36e42704efd8892284a23ec2990c8611f42a04efb832e06845ba4ef995720a6277bc7310fb6164c2654ac3815a2b0c5eb4ef5886e0fda779c46d08de281a778c9770af225e2777c5b3182d3bb623c86cc9dd716d4774c4631ac93b9e23185f30c653b9648988db14210f6e1ed85169dc72c8c595854119660a62770c52f1dbf11dc6324edd837606dc4f54edb9a4a1e6a76cc4b909213036606864a88bb117428b4ed78596193276ac5550a9e08fc0d64ed38f4a1e6a768c27910bd2ee62eb8bb91b5e1a1a767c1bd18113b36231898c9773178c344823d0466155c2d585af074a112c5dc4ecb88c63aca74cc46910ca21a43e58b891d321cc2764cb6d08fd3b1e52e85169d8b17e4761cb3f18913b061c38ebf832a155275ec5d70d0e1a242a7842d1d7704fc27b47118da21c4275cca870d293ade370886a9d6b14a46134eb38af2262a758c5290c06319443186949d5f113c1e94ead931a222c4808e9a9d5715e42b74ea984f2305a753c3a507093a962dd8a0e9d4709c431d48a7914e247474d89d08e1302c436887089d2f12f474b4ea18e0e1bc274fc46307d13a76047808b0a393a6e74784f309e227d421586889d271f6c74984ca921b243400587de9d33297424e837b0a2d3a361ce80070f450dee1bd8439090211fc05483db083a3a3274acb0108d23a5274bc2db0cc13a56265843d1d053a4e24e8e8518c93a460a3809f02420452742c5210a4e3a12747c6870d160c5c4fa4e8d873a1e6c3d28a070a5a0f1a387c70f0df93a2e63288629d07149c2928521005211fc618839701523a0a744c1771d0f1b543974e85805210f4741c3c7000e1eb2740c39908fd39fe39581769cfb27a473dc7bd07ed39e6238849e9cef0b1c16589429ceb0b2c15a89409ce71424285800a9ce3118422d8a109cdf1904334849f1272031c4b34e6d906220dc3f28835104a320c5748bf69cd7031c25142d59cd6250416a89289cd70b0415f89269cd3259c2de89629ccf05640bf4e65889a11241c24e6380f201f42874e61806200b42584445888a025a72fc8b5124d39763358669136d30262948c089caf395c72dc9d50b7a271a72cc5f10b29395e4ea8dfd138d1e5e3cb89109c1f35b42de853c9c0320943f28dfd8a4614f26d4c01d1b51378e231803507d1377628684510a2601fc0b186290ad612c26d5c4510c52144603f85148a1b1444040850c9b1301f403c851481b7058c06d48ed8c82127c474cc77054d23960b180dc807f024401f48e191ba250415c892691bb0b3c15b892891b316dc2e389c091ab229c48e806291a324cc0638960919b232427d84909193125409e8490918b0a1411d822f0b5523061c083a11171)))) (q (q (q (ReplayFast.packedGroup 6 0x226a7d0ce41055a224c4418c1b0012288c4198caf0d6613a46d284bd0fbe196c44587f308e236a40638c5b11361f746c582a7054a06cc18d86ab0bde11441e985750fce0ef42908c229c83224c4418c1b0012288c4198caf11ca1acc3308e410fce3e8427484bd0fbe222c3f98471077a2f4415980c71c321f740de8d8b10fe0a946e7831b11361aac29085ef18453e8644180570036006402d888f09ee41a4282850709b221ec042810106760604355830f04ca0be2720c009144620cc35986610cbe224c60d8caf11ca220c00d80190af215f444d888b0fc2118c848888f09823e8408087ed1c81424615886b3001213a425e87df0fe611c40638c5b0faa1f745918d8b1a820a94412831b211f184c3554caf8d661ab419a8887189e09ac18d85ef00b2007c004805b003a0cf41738883010a1a24157861d0c321f9c45185e90a5215542bf888b0fc20ef4657508d8d6e20da842c17521030c0428f8cc90cf93a5619a86b70d59288e4498c1b00ae016c33a84fb09fa369400484bd0fe6288c4458e951136006400e90810fce0ef4290908f0bde423484286410cce2f4445787d90fba28f46c588830ace0acc06381b3037a0a9443f831b040e1964355508d8012215c5c4908ca10b148400c801d110639ac3ec8a3d0ace06cc0de887f040e0b64842508f8a420ef4004856310161d64846ce6b106942165c78886a103222c84088af210a17bc845cbcf211321a4843ca5d1891421644985710ade06cc1d990839c32220a840c88b001242042b783d30a0a111c3eb86b0a103184c45188d90cd23f6e7ed8c489447222c74a889b0cea0164004805b0caa17b42e3846318921fac3f78ae71ace1b8c33b8633104a199c2f785ab144622ba83fc3bd20fb171c83dcc490fda1fac5c48ae71c12127274ac01f001200742aa85790afe1f9c3f08cad877a00d42318b3507d1306e65680091d2a20cc44988831836221c180888f20fa41ec44d507d8012016c00e8fad20ea16cc40f8ae70cf941ee2e3846910ea21bc00782af060219f442b87cb102230c423f90799ebe069c0cf80af20ef0e641c88a02a0eb007c004805b003a3eb42aa85b30afe222c60b82790fc139fe00f801d060241d433e4c1b910632b444780091d2a20cc449886f003e00741a08c1b0d6e22bc3338e7f0cee41d62d985c70aae226a73fc66708d2215c428885b0f962e245588a5d1862316c6d98bcf0c0239fa7d0c46900121f2c5c4847f072e226c2bc8bd10fcd38c63fe8850983732b444780091d2a20cc83a82fb1106224c17682e71c6222bc60d82db20d21fca718c6670cf641a442b887b17123e847184c1b910632b4447889300360064004805b0d5a1aac472845120d221ec080817b010a143c30d8c1aa0eb220c449801b003241d445783350d5a1aac472845120d221ec16d810106ca05ec12f8084a0eb224c441906910f60b6c71880dd02aa0ccc1b3506988d228a662d8a2917ad38c6333846910ea21bc00d8019001e0b6c0808169111614643f687eb0fd21f2c5c48ae7156211fc24e867b0cee38dc34c8db307260ee41168e309d2b3a54833c6b916cd3a5683388af112632b4447888308d2221c69d887b00ae006c00c8009055e3a543ef907320ea040408186590d0e1a2c2d982fb20d141d647280dd02b61382839c18102a6418c270507188d221bc0078b8d10ca21a474c87cb17121cc452e849d0a2e10e47414e9588d221bc007866f171a3a6443288630f962e2439887db1d2a1272837c1690a3141b6004889b1e5215e42eb87e71d6a228a835c44909c5419e359868b05f61a1c2d98893195a223c23480570012220c187888705ce1ab415788e520c641a43f980c702ea316c83387dca0d3006c00c80090206040432d82dd1b52222c3f0889b034a0e5c14a8ab90a89419e15c871d015a03a2832c4b71b49418e0ac8180a0c317c42b1505f834e34da82ec5db0bb2018a82dc1bd0a560a9c06686cca0b3128460e8566a0af0ef401a856720ab2d941f442a9837a031c1de803517e21f643ee874d0e3a362c0ef80ed06920aa2829c3bd006a2fc47d283e8a0a30f041e189ea95f71a243438551027e2bea827c311062636bc031842f0d0d4136274868b0d0e0c44189842f00c5412e08c84e2a09302842495047818e24fa822c5211962364c0de87f7060229d44fe8565054e410e151814f1b014106319903f9556192a81ec24f031a084281dc2790c7540e618082c3034a204281bc5230be614f481acc5720672c8c40f482b8a4620ac6a05031854a406c18f8d24a05f10641cd502d905614f2815c5270e6128060cf8a008ba70c142e98678a053149c63250278bf233b633386950cce33b2812c4b70959408e6668634a043142430e86b0a03f1adc70e501d82b6035a80dc2a504a20a9a1dac473076a128280cc0a3052d282e2948a0aa02f002c01650158962113455a5013889e2ad2808c08f01120fac47f500f88d6133a53ec0ad19fe29f414b4d3d8bfe0ee469e500d831606a27b3c01300220d1c5478f6710f1402e38e87dca01314ac39850078b8e18ca802c8510f32132a801cacd0e6540062918730978b0b145e24fff86fe0eaa7fec383088e0f4a7fdcc8b171238a26a0c1a51a812b0656084829ff31a5461c85f913913fde3678ff596a630e27f9cd670c653fc6011802711ae) (ReplayFast.packedGroup 6 0x13a424b453595ce19dc55d8c650a6a11fa3cac1710a3d1c3e004800f0c9a20c2042c667171d016e13081d080af0ad441a401f834a0076615864a803705940af82f880332a2c3ca400f803e002404288330f9e1ae400e887b0976006432b800f1115006602b801b0032042c08380d50301003e00f9065111e002404288330f9e118c00e887b09761acc45786b9110e126443a886f1b52198c44d82ad05ba1f8444181a504f20c8402d80a9015e21fc14a82fd001e1fdc4008b2313fa1b8440f82a506a618ec0a385ff0e1d003e0d2887510de003c7f18fa114e52afe2928527140d21fe3b58b2b14663d2431f8a7280b7069477c8abe803b002440c887f0012021441987cf003e419444786b9110e05d435988af00b600741cb846311363eb42d98f290c662fb65998826975f0694560cf51053121fe00f9065111e002404288330f9e02b435c888702ea2dbc44547cf803e1f3c32e800909761fcc32f9065111e36a444d82ad015a222c1cb8da5157e21fc16c888702ea2dba55fc88b1147069455f47cf80121f3c44d857f0fc22b04443801f0af21f9c0428833003a016c8328fad0bae228c2f885290b6620d45b0c279037a408c2b24ac1803e126400487cf113615fc3f08ac10af21f9c0428833003a016c8328fad0bae228c2f885291116223c78d8b61072602b443a886f001e220c0de8565100a202c55d8b2b163e120414b8299175e04a477d4b61803e419444784991e3602b400487cf113615e43f380851066007402d8fad0bae228c2f885290afe1f8444181bd0aca2d844024ac180120b0c1648f1b106d1f3e004801f09321f3c78d8caf1116007c832888f09321f3c78d80ad072e002404288331b4a2afc0d2887f0afa1f9c290853d0b662fb255fc39714e60a643218ac08f9f221c3e7801f055a0b1478e86608f9f222c00f9065111e0e5c004808510661f3c2be87e70a4233cc3f980ad1b4a14f42d9868905f62afc2434da58ffe2b342434cf3897631ee16e86608f9f221c445801f20ca223c004808510661f840d282790f9e2004591876f103e0a5417d8eef0d111f3e0d283971e0229cc2d986430d120bec3e74085801220647048da518f6007c832888f00ae006c00c8085113633cc32b8e7d015a21ec085810702d205540c086b7115e199c2e384631f9e19da679c01f20ca223c042889b1c12369463d8499001219846798301106e3c6c0568e7c99e7007c832888f010a226c1cb8da518f600242e390910afa1f840d28cf31e014246004801f20ca223c042889b072e31ec3f385851afe0b743ff87f3159a02b4848509381ae41d604083d4810b002463d85790fce007402d801f20ca3eb42d984631cfe41d43198085106e17e435b88ae9cff421c4134e099b4a31ec00f9065111e002402d801d0caa12ec44587f3015a39f444d8fad0af216cc3f38463010a208440f87cb15ce382424040858012007402d801f20ca3eb42d990750c6620dc2f785f9115e1aa4355850b0a120cdc0424e7d80120e5c24387cd0fa228cc3b78299034a21fc2be8d7f0fcd369673f82ad18f6007c00486611b4a21ec44182af056220dc43f901f0afe15f473e88ae9b4b0b246d2887f0afe226a6d2c009058a0b2441b887f0d6e15f46d288ae9cff007c0048e7e98f7007c0048c7b055a198c73fc4bb195e1fca63dcda91136007c832888f11160e5c63d876d159a39fc2435091803e4194243888ea10716ac2b8906d84c2073273fc88b18f61da442b801f20ca223c056887b0976198c16d8e7f110d3e862928527140531ee6d4889b003e4194447800918f602b443d84bb0cc60b6c16e88870fc20c0444b4c7b9b52226c00f9065111e0e5c00c8009003a0a5c14c8301034a20dc43f82d9041609bc24385c718f534260de8d089cfb226c6d2d0270fcd32be15988349447069413c889390221e441a640598cde324200fc89300ae007c00d80190012288c4198da500b2198424a86b9111e221c838887b113f042c0838155030101664498caf115e0024511883300b2223c2348e7d113e222c62487ed0f962e2424e83b31f4241b46a1889a9f4336a47d08a2f113539f6004888f18372064601c4691aa1016665788af112600245118833183613a425e87df11161fcc2388059180635443f34c0388e219bc43a886f00123e842bc857d11361f842318c491a7a00d43f687eb0fd236445c487db15623c14601849f09961a6434a8c39072a031412a8e7c9f4315bc2f78ec280b3224c0048c1b144620cc27487df08e232bc45787f31b4a015c1e983d70102020c227817f00b2002402d88831a7620dc35c8aef061e197c344836d0af223142f44da5912632bc4578009144620cc60d8fa109d2369425e87df0cb61fcc33784711b52226c84887d50fba31946c585210a46227c412909307660f4c30a85710366420a849c65b055a15d40d98bef110542460048c5b106941c60ba8b6917b13e8644780091f421fcc8348882a0db223c234800900b600742998fad20da222a7d0c88f08d2002402d801d05b60b7444188870fc241c433688251f42226c2eb8fac9f4318fc00481a50fe20e5c40c4e41872e06943f84caf9126002451188331836015c00d801900b61acc657888311ca39047d0888f09ee41a4282850710f6021416d833b20c61aac081861f0cb61f9c6d4888b18de)) (q (ReplayFast.packedGroup 6 0x2ee203dc00900f536260048d8880f3002403c402d801200b203ec00900f900be004802e9cc300247304031801200c245ec009117936be0048dae976b00245da442b801210aa50ec009143929660048a58943f002450f40638012018a50ac009142927d600489f49437002450d403b815a05d443f80ef1eaa1b9c01d510389c61af427248d587060ecc35e807300a6014403b8055079e2404287890909c60bb417b910312421a2c3598c9d11a9440e83d85b30b5e16dc48c5079827e04cc17c50459d2e02d26bbc2b12089221e83c8c308fbf002401780311aee15d43f391030fbe1f948828819222e1a2c4438831221212f435c86b3001a1fcc41b882f077a118c0ba8b4b163b2c7428e48878012441488b868b110e1f7c01780311aee15d43f387e50b6601ec015864910762c8c53881952232017465887e1040a081c1b08286a233002401780311aee15d43f386491082359c40c88870b6635c44fa91111049445e0049105110e1f7c7318497103200bc0188d770aea1f9c881802d1ae204ec4fa80b5104a2eac25e800d10622abe5578b789aef440c3ef9105110e35dc25e86551cc61a2c88ac497221b04ec05a4d77801220c43ef88870b6600bc01886491082359c40c858108c635dc2bb51038fbe441444384911cc710bc1d547df80124414443802f006201f42eb85e1104a103c88188312212003440c910d0922398c2a384df0aea1f7c3f3911388e23ad62f88eb4a21b0024882910310622064884800d110e175c4128d7115e6178c017803100f600ac231910d092e0e1c2a385750fce418629483bd17d24182886c48d02761a2c35c86590caa0a1c1048ed4a20744348818e63801201f444385d70bc2103c6b88af3220a3984249812f09c6398a881c0091032441444385d7104a16cc01780310c9221046b39103092e151c2ba87e7222317c460c51038012441444385e10c92210c52e910d0c8e01f42eb840f1ae22bcc03c812f016604ec271868b0986144c88186b5106d44360049105110e175c4128d7115e600bc0168031096a003440c8649108228f45bc87e70aea151c24b8491001200b401884b50c8e442e05984c2a20f19bc34a5105a20a2062777ceef0c91441644384e90fbe16cc883800d08e20024231802f0062145c3f687ef1712359c5e891050c65441e8848c9d1061221e4439109220e0032884c0092211441e40c8009220e13a43ef8471005e00c46b8846318921fb43f78b891ace2f443f385750aee15e42be85ef0c7618cc3f287e10b6a09e441288370d723a6a883c009005a00c4343868d061e20dc88687df110e1acc417910b21ea441c33784b50d360034432886908e22e2452e8819093a0024017802d006200ac1de84630fce14742ba816902ea195432b81090fe5221e41888870c91443e211840ca21b1a345268687061e20dc6b8910b0d6620c4324883b1656443424b800906220bb418984e30846018a886c2fb01420b1c14b510b801201e403e86c10a2a442625b8e60962b0b4c0ba8b14a20f0c8441a51058fce17bc2bb5103801200b40188bab0fe630a440c51018b8e29c287ac00921e943fe09a8368a1fb04e40bf50fb856a36c287cc6130aed43d62f785f9117a1f9a500c3250d39212e1cc83911401066629090f50332094c87c419994e2212c0cc50f99dba27a40ed8227141d094e0dd82530ac943de062849ea1eb068c0ccc199140543ce06380e8964f2c9c24150f1815a228a877c61710dd43b633c863f0a7d2b1e1828db091470e5c56388a285270bf40d38292a1d7140c257478787aa12d2197c787065d43a635d8366a1cf0e2c2928540a1cb19046ac50e385f620f2870c2731f51437e3378698a1bb1ae432f50db88d2128286cc52b0a5a1b3286bc4df21ab11442d450d38c32141435850d182921a62867c2790602371a866cae70f1d432e0c38294a19311bc63250c7953a1d7a862c39717aa190c24146318c620d52861c66910454306335867aa17f11ac24050bd84f242ee231863aa17302f485550b785fa0a5485ac22306991c0638082fd04253f263358b8e980f3f2401b42a1855e215c42e8769191e1b8414a8c0705413436686878ea16708642d850b184d60cfa857c769191e1b8414a82a303aa0c041a64be5855e2f927b2c1a11ec93c3e17f8f0e962b193458a834ea15b0ee424e50ab82d2040a854c5f31985429e2be8662a14b19c42948732a1470c0405682970eda1da45668857090219045c750a18cc219742bf82de945311ac5144baf815a2eba617c1a5185d1b1e07586c7054d427e5a78678a13b07342b8509b839a15da84cc5d10ced3f7e1828fdea12f0ca406182a498bf317c2504dfb836637ea3c0c3090daa1e0284ac57b0aa942462908c72a0cb0dcc1fa50239b160a9a7a8c7a9078d3ca6067849e9e3b27f41534f1b85b60402777c7fd10712bfe0de82bf15fe192a73ec5f10a522b6a704c25f050936a6558869c9b4b118c702863a995f17fc34e4c2b86a604a41a64c1f84e638d431d48af883a314a44dc89b069e049c618489b825630c2447c17305fe0d3a445c84314ba21046b3863b0692147a443c84311072974624881890ff067c14c487b85fa3ea2387c16d0a31003e1398e350c69002600488350012003c41882b500122064231870f1d8e210a43ac1a7183d21be10c85aa8f9f) (ReplayFast.packedGroup 6 0x23d448e857d2099328601a852308c6314438b8d91162e44fc782864b120a0e1c48e913d1212031c7dd80ea96c7183c5b1825123a531c60d88200979710843c0482d905a328253bcbcb12391e863d08760905b29dc48286d9105a23f40288c710926411435c8921016a171c8f3849905b6458a8f3c5330db224246d1913d01420e1c47c8ce511ea069478091e585623be2638ca77120a12dc48484bd11e231c4480882d11fa025404991e50766479c57788f5034a0b2401a88f9018e47a40d985750cb60dac1b6831b05f6461c3b28294a3d30a9c59081dca3cf240441688fd0d721954490856f0b8e17bc52451e594ee241425b8909120220b447e91e50d7241f449051e594ee241425b8909097a23c46388901105a23f457788f5006a118c47c83e9229f3e947354c7194ee241441688fd0a6624548a791e5097a478448a890912020ef447880530362245403a88f903a2386488c8c70a3cb20b447e8a77120a453c36c805123c7411424951e18db201446d18e1d0169453e41688fd0d72453a8efce1d01ad4776646869c94ef29dc49085c715ba215c62887cb12020e5c715ce2b08fd29de53b8915105a23f435c8aef11ea025404991dd055a0b6c4788baf120129de41688fd0bf2477c15682d905b623e447a88f1037a069453b51df905a23f481389210d72025404991dd861e0db253bcc9514ee474a8edccd30d2d476601a82cf02ea09e4231851d0fda1fbc3a58d911ace0784782853b182d475e6648adca3ab11a424e8b7115b93e0e20f851e88af115c7c151d38a4215928e7c2c5214546a62e58bda9b530adc29081bd0aca28d64068d8b162120b651a88f9064220b46d4878c905b46a447a8279146a14cc8e78c4511f20adc190834d05f61a342d98635105a208431f918198a2069429f4a35a39e23e48d488f5056e28d443586e110ce359c2998c45064222c443982790c0246046158353069a22d40b6887a946b23e451a863f171928d62f785f31232473c2998c45235223d40d291d3146a16aa8e9c8f504f216cc29f8b23103e305c48051cf9242171c49091a911ea473c47c51d18be620b64168c56a39f0adc0d28301194e2eda826c0950122014c82651cd8362082a8e3c38307a9470e190869ca353328429991c3238e46a447882dd097646b28d4d1c7235223e28e5c0d7096946a615c81750642472c432886910d6323c52e86e11f7a14741a9846108b6425c8d451cb86421a742f785f9122a15f48e4cd730add471e29991c3120a242423488f9064224041cb91c70f8e11fa8e3cab1170a1a745e8849d0bde24541d9857d0add4716300863aa38723e4480846319ca24248e188f1097a0b748b151c3864205d415c91870fd21472672c6d9012a024403a805300aa44f425b8da307560dfc2588ce50cc606c48e0c57d03a208028dfca3118ee39aa8dec2af11f146ee180829691830e9446051b98c5216aa8dbc699236b053c24f51b39576304a8d8c4691ab146be1c9847ea35b024c04880510172042a8d5c57b11e946a6458808710e6445e1399116a34f173c13b8634a34b153c2ab81f70b0d4676265867707da46728d1c0a1020146862bc865ea33f18041938b62960f2e145588b06961700d41678b0aa33b16cc2d4519b90ca218c3e58ae708fe466633b8b7d870e2df28cbcb4d217d46560ca81dca3270c8451851918816137a65fccbf0699463e13c8354a31b15f488c856f11f206cc1d98e18a31715dc2b781ef0b11462605a8496a30f27f451846318c62147253ec2cd14f94616061816b01d9460e0b5851886a318b41a851818b6618b434682fb069945fe3248a450a8145f62748774a2f716f429f4bc38b8e2f0a6cec5b71b3945e651e8867179d45de2348c26a2eb19641044c338cb2195410540a79232029c6195173a19a0d3a8b8c1751a0945be6d6881f22db2b9c371516b88c60e5c31990330a7945a66468696a2cf0e5c5df853d0c822f025e3c09501262f1a8b2c4711d16437a710c64b107227f441d8b2b012a024c04890fb052e065405082051c42040a8b1c093012201cc8a8516189d23df28afc3270c021a728aecb85156242b42ff915b8c821a528accdf70939455e1c3854ea2ab30e448c5153877a17e4713515181ba04228a7d027124145362ec83a30b52113c1c2514b8b6a165240dc6d71035452634a849d08820f1a8a3c24b1fd9389e53a8b851c4d451608c81409e432f6479051438f8a21a28a0c2790c962aac31a513f8b6a2f5289ec4b7092144ee218813f00c53bb623b8eec95271f6c33784cb201e1a6421f814d0136048c549513986221a2289bc1cb0ae144d62e88c04a267117428b851908ae04a4508513186721ab2897c6b5225b187c19b86aa964b00d46a08b2507d144ae47c800b106944a60b180d6a24f10042d75125802e00542a251238c962914367506ba0d61382890c0af1f7a2db461847c187ee1f04392511f91e2002c3f9511d855e0a8a88dc30f11f9446604a8091040a196c100511784ee2842563c1a7158d441626f840b1ae13eae1b88faaa0bb16cc316868d05f60d52826c1b104090026004904ca09f002482750178012405a579c00915e53d6e004905c9c8700247214e9b80123a6a57dc00915f536e60048db89eab00247ad4bb380122eca5d8c00917613c2e0048f0a9d1f00247474bb98012))) (q (q (ReplayFast.packedGroup 6 0x20b4492863118661ad417081d3055a247447e8c11107227f44208b9d1ace20ec5958b230a66311405388f11162021c40d82fb21f6380c2498c15097224244808be508c6307c22b853b07c20fac1dc8dc1006d206e619882d124a18c435a82e1055a247447e8c11107227f44208d6710762c8c2998c45014e23c4458805310e6015434685b30bd2003c22b8c4b036607bc88e8e21063e0bf417f83431f5218f222bc58b186620e44fe8841173a359c41d8b23105a249431886b511fa14cc62280a711e212e407f890912022f942318633092e0e1c29e84570a42206a625c0530c6220b44928c3300aa14cc622868d0bd2312c351849105e21f7c1c085b0989714cc6198c450d1a014c41689251866015429985e90b66311424883870a7a148448a86130aee00c446a86b0986718c448e80a711e224842e386c318660ab416b88f5003e18fc67a4c338c621b0c49085c7105a249404a8093066a0d8c17d876714ed18c648e86311242171c61988fd182220ec5738cfa986720b44928bc91242029c478871305ae23d463e8ae71646171c4168925034a312c87646318c6224025f0c2fb0dbd2f5655d8b231c5518c62998c45123a1a2c17d805300aa1a1c2f485b30c6224145e4864b10762c8c5958bd5122a148429e83871c06125a5eac82d124a14cc622868b05ce423a318c533188a1a1c2d9839708c62f24325883b10822c8c55d8b9d07d6092e1cb80a7116221cc5ea8f01218a149c292803701523842053c8f9056631644168925014e24543188a33108230cc4908649123a1b645f088010dc21dbc3fb88b1010e21cc5e388fd02ea0c04851883d06aa406414a8297120a0c6c125831f033e02846d186ab121217bc8288e2698b320b449280a7122a18c4519884118662484324891d17c222c404a8093010e014c0288319066a23e41b582d911ea30ee2e38d7698672f843188a331082192448e88010dc230cc47e81750a663114345876305f60d3c1aa824b0ede0a5431888010ede40643fb8b85014e2454458808710e6067c47c831f052e028405689051b4624248288e6a98672f842998c4516cd2f863188a33108220b44928be10d6629da5f0c63114662104400876f014e245441689251242192448e86d90d6e23f42e382c50602364c8518295052e23d44828195014230cc24946dfa1f623e2318c0a7122a148431889210b8e14f41c39101032a2f8436f86c30db2069447a8c33092224148b38900986702540488c328dbf2f843188921105a249403a807300ee1adc48e864910762b9c6238c4d0c8219ac48c890d066a1b7c61d8501220930ee48e864910722e1461d890897c32f8448e86311242192441d8ae70b8e33ec31889210c9220ec57385c7105a249447e867d18970bec5e34be1814e245429086311242171c29e9101032a037c36c8cb117c223d2318c82d124a14cc6228631123a1acc34385b3014e245429080df196229c429e88f5032a2f865f08051223224041cb8905016a124a5f0c0a717c11d8e15988f88c632f2432488450dc220b44928533188a18c43b185b30d0e1ad447e817520b91d8e62580a7122a148429e83870a66311406f8051231118c6625847b014e24543248843163e210451e8d670a4222c4043887323a6158c7818631196229c429e86330c6a3eec0d3837108c6116c124839b0f361e8c39f8a071a4a1d8c02781c7019205bc13d46318c922114370884314ba20b44928533188a16cc346868705f61ad447e81750c61312e482864910762aec0568f1f12012c9648484690766127448449ff834a2b3a3dac7db09951e5e4ff82a6814f029c48040e399ce215a053c5330ab2312c416892500a6015423180e3123a2c9447e817523b223d42be88f9056631646b189210bda1ed448c85230cd2458c4828ce51212031c3cb856f0bde18cc4108c510e2e029c82480e88f2f01dc1e9837f09221e5c24b5163872e2f0a3dac6130b521ed42b74d6381c6247459288fd23b223d42be85330ab2312c416892500a60154359865d0cbe1a1c2f486130d5215c42b784a703ca46344844c59905a24942d985c70b6a248448c861318b12c96071891d164a20b449288f90566458c47a8035066a458c47a882d124a1adc8478919034a358c6a05163905a2bc449240e388c620b449280e322c623f45e486b50ca621046b391850c6647862f78c9aa30b20b449285330ab2312c35a85b3061e1a3a8b1c46302ea0b4c59bcb370ca5038e47c80e312322484159864d209b20ec822cae71899038e49085c708c623e4159864d1082359c820863d049a162c2318b250ab220b4159864d108220e44218b9d13fa2c7c52e904501c60a9a822c3e90882461440d4ca19162021c43980c3017e27aa592c1b3194215dc1d988f905662c9448e864b10722e147358d7312113eee29381870a7d206e45880870c23206c3084cc58d6a2d9a592ccc51042240423181b3194215dc1d985710afa23d401a83e90f622c8c5928fbb105a24942d985c718b224827ddc82d124a06cc2b8857d11ea2404231857700ee18f445a81d511fa3cb435b890523c21aa446a83d2964b118c5928918998b240423181b3194215dc1d9857111f20acc6c88b1707d2192c01a8cc512393286416892511f20acc48081b30a66156462585ef0c26246423185b50c66208458b8ca10c96) (ReplayFast.packedGroup 6 0x30842ab85b30ec624642f586250be22de4359880b101a322c3558a8b1b16208418d83e90c6e23e40eb81d9054530860538cb512212f8632d81028eeb0ef42fc8e271a31152605389110a9215ec63c8774979321542d547758a92029c488857b11ea014c02a85570b661d8c48c85eb08c60b2c76b9041108217cc6b38925116a1af447e4549903624240538911122a15244fc8a7516f224642ab8763814e24442d985d717c115265e4881b121224541de8463014e244432385870c9221045ce83e9155e24640fb8549032a308449288f90c92210c52e883b1656191c04a809321f60bec14c876312420c0447e833506c51d8e05389111efa1dd4274851f0ec6039c4784c218ca6454c41c481b814e244464e891d0af2206c410891508c6029c4888c210b66092c49085d7123217c43194c21814e351c4884af9806a2be464a481b89321dc464e891d227a029c48885790afe323c48a88f5012602440288c2111f206f440d82a711e202f425d80b90205308615888f897c3092c4904b25832a2f823b1c0a71222153c2ab81f7097e46b235ec6b5061e2f1a254c6671719092e254890500aa014433a84fd00ea01cc03b824b123a35c447c82b50c9a20ec41c8abb15ce2e1433b8df315ba1904334890d124a11fc48c840b09be0e1c1c2850116490a8605682b3052d092e35e88f5049623c425489050542347c48042a1859202b4458808710e61f2c3b48bd7090e1d8c7198efb07262402125c4a9049623f467d88570f961da4150424b85b6092a150c4a900a202e435e8c7911ea241405389110126024447c82b104960b6c47e830119f630947878295052e065c05482a1020612ec32d89091fba1552150c85b14ba23e4458808710e602f4150831d063e35c41b786c9140e27a45ed845588aa145a5ffc38309bd092e02880b901260244039824a8d7b12a4482805500a219d427e80a712220254048857f1ae21af45ff88fd05b2082c0ca867710ae1da43b18ac911e11d8e3b18c9497ff029c488857f0952241418089ef10ae1da45ff82ad05ba428c4784bff812a02441058195237a0a52564c0510172024c048807305ba092e8d6824b02011af603b807500e6029c48886670cd219ac4928919121a102c88184df11f20bdc28085b112121a848348dcf05ba23c2254c0a712221af448e86d9188a1af448e84a91842029c48888778afe305235ecd71014e244402883a50d7a12643b88c588d7b029c48889090d7a245403a807300ee24041ec8ea70c920fb441d88410fb628f45bc891910ee24343358471099529de69088568d7b12a405389110cea29dc6b883a5183e247456786bd11f22ffc5644acf923a029c488857b0aaa065424b80a111f20ad45674c598922125c25c80b498970c046534bff856a2ffa53bc92509522b7442b8b1714ee307e05389110db2307c622cd55092d307e0288c1f186712f405a4c1f814e2444028882d05ba02d260ac4bd05ba198a46ac321223912a6254891d11aa245447a88f9057e192c4208a3d10762b9c33b80a7122201d403980770cd219ac6848919121a0ecc43b8d7091ab12a448e88f511f20afc325883b15ce30544928bff0cfa19dc334891911aa0c0447e4bff8bde2ffc82048d580ea0cd40e686b11ae2235487c4c158952247447a88f9057e192c6cb883a8c63126c62d44a9814e244447a8631182a24542bc84a9076615d403a81cc895323d43188c15122a029c4888579120212a4478803500ea118c1f48d91104218cc2f7909c982b12dc4848901095232b44784b73a0462032318c0a7122223d4318882d122a240425488f1006a1b642318d1f1b223c141f4838716e644f4484482d8af2198a318c8f5095223c4053891112020ab43188579122a23e468f881b837a118c01a874b191e36440ef81dd054e3c141f48271032e0dc41dd8ca08c63240447a84a911e2118c31888fd02ea2fb445a46318c621adc32e463180ea249431885ef0bf2427448a463194922402254c4bd014e244448086d90126024423184a911fa14ec16d8925021202f43318579122a17e4319882111f2323c1588cda8a771adc74b44a986020b0c45a88210ed2380c24944578a42459a125c4bb01b9029e416892504961b6405386b30d16446c053824b0db220b449286b30d160bec34385b311f214cc0298055055e0b9c0d8845711ea364c48a908f0bd1029e125882d124a248405386b711fa171c25440a79242092c05388f1105a24942e384a911fa0b6c38944a991f214cc02982af060206c422b88f5034a0a543b587691466215c87644578496029c4788095012201d416e91c10415092e47c882d124a18c461986b511fa115c47a8279123a0aec1258c1110821d3441d8b2b1646029c4788093012201cc0d28d4103b60a6448c81b3037a028448a81010216184c2bb84a901b9115e41689250c6230cc35a88fd123a0aec608883913fa115c0d982a3105a24943188c330d6a23f418f831d08ae06cc48e82bb0496304441c89fd1082359c41d8b2b0a66311405388f11162024c048808710e60a9c05e810101420a4c14b82fb05fe0d0c7388e2e88af092c29980950122014c638424b91f20ab448e882d124a18c461986b511fa304441d8b2b05c2074c22b89051e1e24044208b9d10762aec59180a7010e21cc1cb846307d6092c7e5803688af)) (q (ReplayFast.packedGroup 6 0x1032728c57d0ae138be30f86b09c5705940ae84e086070c0c13b834c9c432f6c0078d249c2311a46d04cd18cce3342707c66715ba2e545c64dc182da3ea25c0c3971701367663288630d3d366e3348ccf189935ee3018da89aef2f543d84d75872e35ce1de8b809ae310942074d6588d2358e71886769ac30abc16189409ab7017427e4d55872e356a6a3c051202d3486607899a9a2b148429e4cfd9b220f82673c3af09ca137c099842d09f933963388cb5998e32e25b4c17516d22f5a5fac0ad058a2fd2380c2af08d2148484886450e52319465683c307821dbc51e87d5063a0c7c78986fd00e2033452086cd0eae474c0cf85f10e020a52656c46918e619141e183c11b1634c2653c5090c321aa2650c61b0d553266135862498f30144005883298e316cc2d488d898d7473c4934c59934e25cc4a483010b8e0b0c6c94c2584d23042610c959239e24a2608c0511e15303e49b91cf12f10dee321837a97f711a47414baf85922eba5e3c5b5206d2cee15c9192964b15e47a646238b16383a2e0c5c120bd1886028812f00c513e631080830c4513d627a805f09f12b3e2388e9294473a747434a218586288a492c5c71b8d24863348d9c9097005442542a9856e0aa248ec02920a124663368eb0922b009c76e43f987f2453200fc2cb003d24460458f889213227477249058a46452a480c2c3184923f61be8e8491f319c477048f58a522882478c523227d22c63018cc290e70dcc8174771888e471a3b1c05100161f9a389cda112b51b7e028800b106d1b66028800b11791af60288b3a8a93268478989ae83af06b42ab410f8e3a1f42053c46918d501460288900812b074410440938c96021e723883880ef0c0403ac2af052901ce72883a880ab0c84029c1bd22390146053891103ae35540eb805507520e04482808700a60144231838700ea01cc03b8093121a025448c88f91242043c1769102821f1a3434486d90d810256039807500ee075c1c38463120a014c02a83a90702024c48685af05ee440a049c46b01233b2428b408780a6014447e81d7070e01d4039807700aa021c48c8091123a1b640878921012624141d483810b5e0bdc271890d060211ac6cd90c08123024c0298087123202440eb805507520e0467e409180a6021c48c8091122a014447e846303ae0e1c04989050c9220ec4208ae7173a0f841de87710d1a24848728b8e8127075c0538d55122102460eb86130a91021e02988f91242043c48e808718e21a32043c05311f22484087891d012616e42dd80a71222014447e846305f6024448a808711ea15ec2a881950dbd021e458808710e609e41688653108221146b386e120760d542fb85f502da2fea048c0a71222014447e846303ae0e1c2f88529182221046b38b9d147a40ec1f585650366355447a805111fa304441d8b2b05f60254048808710e624145928201055a29f47878c06821f1b64087409380a223f42318093122a17c43198d7b1041024e47c892100a631c4346846300a2029c48888fd182221045928d670aa222d48d5405380a223f423181d7070e029c48887630a8e2464029891d1822303c4208c59173a17bc2f883e11bee2452029c05300aa1d8c2f586bd0d66024a35ec6d900a601543b185eb014e24440eb868b1aaa075c03b876314260e1c03a8073120a0bb4271890d049711ac64c40938ec624642d98463159d01466b88051014e244468a81d7012a024c03a805300ee0e0438986bd0d72248412585b71232277c2d7862905d615e41788551035a0b641b1471383ae0dfc0288d15014e244403a80770b661d8c48c862708c63aac61089148d7b014405389111a2a075c03a805300ee1af44ef86290af2154457781ac8d7b345423180a71222075c1bf8051070e01d403b86271d56245435e83e107d60ef44848e1d1c9235d447846bd80a224943d78ab122a9014668a81d700a20e0435b805300aa1c4c5e387630d7a17aa5e3c6d9153216bc490891911f316dc125471385d62f1a028cd15014e244435b8e4911ea23e436c81d700ea014402a83a90a7623c40e68c7919421c4c32d91e29943075c02a83a9014e244403b8ae10aa224241e987630aea246448a8463037a14a482b4c718ee245f4482846903ae0e1c6ac4c598b66311623190409883028c14c4ac9a28e47122a4c9df1ae1075e2a4890918822454053891103ae153c564891d08c616cc32488411ace18cc2f791c89883029c48881d70a9e2b2448e84630ec624642d985f1173d2b26053891103ae153c231805300aa1d8c2f589190b66152403a807715922454312877118421acc34582e70d5530862f88d611249307e723881c95931524484805300aa029c48881d70a9e1d8c2f58555159235cc6104ac9814e3b54488481b806a0b3c0f0454983ae152448a80a71222155440d805300aa153c3b185eb032a3b5447c8c210766307c4828ac908d223c405682b317e2310414c4c21814e244403a80770aea3aac0f286270d66373a567cd651249206e053891103ae153c2318549122a206c0298055014e24442a787630bd645f45678ed4903724742d9890508d2192442088391ace2e1431985ef22b115260eb80a71222153c2d987631232076623185f11b9a2de20ebc549123a206c48480a7122215fc47a8579122a1dd449283bd08c601d4029807700aa) (ReplayFast.packedGroup 6 0x4ae62338452a56f189c36c52b588460e041d452b39a8e2ad425a52b193aa264c4d889cf077a11a429485f118454abe4c7916f13953e3e1de8f8e81cb039443c52ad8b6e2752955c99d132a25744c1899b24ee24ba954c97312de2de44bc52a7a546137a952c2f324194a8e509838100f9490692089daa543262477389c0a53f0ad44b6529d86fe0f4a94dc9d30c06273294cc98912c627044df89a724ee24d294bcab1170a1a64320866d131a27245e889aaa52b15f484d5293837a282a948c9dd12d20abc4be528f991e2c5c32582a512d14a364e389a313aa264c4ed852322c549be93789d8a45f267c4eb89ad08d248ba941d23325061a64945c86510c6314457386cb2513236433b46cb938a1b2c4e9528791b219e2941c9c71346264c4ed89cf1cb6115a72bce5713b548ae9199231250627144ed89d30d3216d4915528598a214f2941c8d924fe1a64432886318a22b9c29e867925030c044bb527f938e260472b89e513e149f61808e4ea4f72d4c81152799322274c4e689af127a25ac93bc0c7183949d625383d2a4e726444e989cd155e26ba938c27912ed49be4e389d512da0ad4891526d91b227142da89d285830b04325526b93b2271c4ea898112da0aec8915269929a26fc4e0896324a722c46468ece978f27245e38978a46348c4929526784d6098c2d55253a4a6276a932ce7d12d9498e4ed89d31af22732930c9c50d9e274a830c46320c1497e5bc8ccd1b592c9e5938648a4bb041c08481350171496e2948564a4b32674294899aa4af275c4e9895512d627342f8852915fd48de91b89b0a4ab10ac3464f1d9e3a1fda929c6670cda274a7ebc97b1fae24e2928c9d913b619245228e56a49f270430189be8ca739dc329524d93b235644d1524b8c92272a924c1bd1af148ee91d8990a48f48cc46c923124823fe44328c511916491629e89c12487269c4df8b79131149064c989d5139e395c8198dac84a72714473891f139a2554129896aa47f248c4758957138e273c61d896ca47b0ef44d55235a46a26c275bc9cf12f2253c4e4893718723adc7ec523b93b626bc4e989cd24733a0c5bc52379326268c60189cea46b264c4ea8eb5139d48ce6b689c10a5226fa918c6670cd22752917c9d11242267a916cba10d3148ae5a9853ca4531a34343830f0d81489e8e78934a44b276c4e98ff71389488e6a08946a443269c36789aaa43f265449089aaa43b256c4b38dad12c9486e46c8b2315ce19dc31f86690a7a270290cca3b0545485e81387e4a42b056c06e52138216386c01f5211834a0b0c0ee46518ca2474a65ac5291969483e2e38c2c8c631f543b98630a41b41ac50984e2a417125c05086098c120a5a098c4e91eaa1a1c2eb8af3026204ec83584e31426125a904cc5308fe11ac4d2444188c61102903c2d104f240fa5becd67173a18cc5be83e0a40b1874901c5770ade15ec0e65201895a12bc1e880d51a8d301e0b98175180d47fe73a8652a3fb049c4884dc19b820d4a81fd03f182d47ee2bd8570a3f3099c0e651f78a16142460850359a8216d481a51f59bc624f254cca990d160c5c57951f382fe0daa8f8c495119202d28f7c00b079646328f6cc250ae947ae3d486f0a3cf0f3c2bb51e3870a399420851dd82ca114413591c9801620ba8e3c6170c2a351a8e2c73b0de147061e78030a37b002c00651ad8d861ab28d5c209040e08dc14351938c3a187c6a3518d9ce612d28c2c03f097e041a59fcb3f0a3545f62348c72a2f710c435c917b06d20d9409c82db00c608d409682f8a2f710c411d806320f20964142516785b20d941b382830272018a8adc3390d55317e2348c5f0c9145563259153856a258a8a6cda3227a04ec2178062a297138426f81190806018a169c66710ca1a62160c2c112560aec49442c185a60b044ac4091872e024289fcbe31f5135e63018d79181144ee35c8e9a9fb309e47ec4eaf8ae23abc2ba511b8b66306288cc61f0d554416186830b00c5440e18990ed8622018a872c68b0d0e0c4c57950c587de284285ac0c92061428e1de8c72a0bf08a485a505d856e06d4588405180a244ea004c0510011413e028904e95e701445794f5b80a23d6a721c0511c853a6e0288e9a95f7014457d4db980a236e27aac0511ea92ece0288bb2976301445d84e8f80a23a3a5dcc0511771002e028800a9ce701447394daf80a236ba5dac051176910ae028842a943b014450e4a6380a2298a52cc05114b100f6028803c94b7014452d406380a2018a50ac051142927d602889f49437014450d505788d2278a705c1bd1c1541460288c11001600c42b9504980a213ac2738062a06f11c45e8502f89721252811c52322f5405e11e81b09b1b01446c64fdd80a214142838d8c9fab24045074fcb8b7a115a7c4c0511ce620c27a6c0511b5e17aa785ccb9147e0a9277dc05113ea16aa596c05100161f82220c5b70dc60d0e6e1863284a70ac40de8521034a15043fb880114ea27f43a8876f23a6159c15182a704a6076c14a82990882053c1128343025634945964ee58aea15bc770c26903993b762fc91dd1b793b5e27384e29d93190469d4eb19d62276c33589bc9d63199c33789ba9d2726e433789d89d0f18fc00e4e8584ee3f52698c2bb1a613a0e51e886710161d642fc915b17a130761de8b79183a128a738c4470706))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26bc6af8990a6a326848d889aea69b4d34925864913a2263c4cf89ad0c064d3e2949176a69b20ec41c8abb15621a549a586031352314c4cd534b9356314c4ce5349a5fa30329a3ca8b104d49369268f459e8a268a9a2c0b30925435e20490d6a68709fc12150d5881243529a0c2c713014cfe4b88c5312e548f64e4898d1d9a48f41f0533d89c2138c2828a12a67700f41718200a67326a462d8936a66f26ac62d8938a66b39f449342278c76089c3195333925e251c7688970a66325e48c7894ea65f263c4e589ad08c60ef45f4cbe90ad14cb64ad896512ce2abc4af4aa38c92118c1de8aa29f9b256c4af84631f9907b60f68362a6571a841b4532985c20402993c95b17a225927e6c95b1f9a2592992c99b132a2f444c150ff827643fa991c99b12ba336c4a352cf8a0a4b3a990c36506d20b5c0965271a4e2253298fc1c5263b033448e52178b5209942d74fb7856a0b3449446dd938e3edc36e4ba598f21d8c90b91c894332e9463c876314321f9298dc07f0c514c666f68853211e141c35090f90b56098436c53178c3e072c2bb530d8d624b6426f5309a04e258a96dc28106c94b662258a12a5af26bc4e68bd1132147761e0849c9caf271c4ea89db1cae3f5e4f28c4c9e373f4c1d5842d09bd0ba6282850725ad07fe1c382e9085a07fc7eb838125b63c8c8ee854b074a15e42bf93151e36017496c833f161a13f297ec5f90be6272296cc25d25e53c6e01f831b143a018c9188119027a04e427292bf0d32219443187cb19162b9c9608b8f24a60cc400584ff01ba3c6c9558c5325c9494e4348a5d245731244b751dd9fae4b6c791837f070207fc174831b070e4c2424484e924da4c54918922b00162c5492991dd2475494e94a84510fad48ae13582670aee0cc418d922a9faf07fc174842d1fae4c342a585790afe3eb4824930b26053f5e174842d03fe0c6c986854b0af215fc7d690492616494a58ad0251fae12c20ffc2e9085a07fc1c0837f25b63c8c58a854b25b228741888f55262e002c23392fd0ff61a8c22952d983fe2c541d292db1e460e04174842d25b14c5e131825d04854c563fd87d6a5b30c6c27e811909ca1fec96c530f89ca4bae09984fc962b07fc96d8f2306fe0e04174842d06360e1c98484e908ce16049758b14a5b70e042d7926713be0bd4272816525b54c261749305885a0ec2952d2a5260a2664367899ca60b4a9491092c923621b3c4e852eb8676002c282861d08a548b629e8b23103e18d23fdc33b0a0a002a2c1c9a3190226c20ffc2e906364bbc98284e9209207fc2c1930d0a9615ec981922d00f61fec14192f2a45b48c4989922d25751b764e386dd13b5160e174930509d207fc18d858306620ccc2c392d910a6472463c88310cce4baa96cd23125764bac96ac9d1131e275c83ac5f30b6e29227ebc4ff1a8d160e0ff82e9260a41242c1854b0b0e3f5c87793089faf01ec19f8f2382ca4b522c1c2e9260a07fc274831b070e160c58a90ef00f20cfa64fcf23134d2c5691892d88ff71fec83a833e8ff70cfc0b08165096507fe174930509d2123c27592ef085a0c6c19d8335067a0604986854b261e15ec23386c326220f5c0ff87fb0dbe351c63c883100562c520ffd3130c92210441c8fd71ace28f44fe803d03fe4b7c082921d2522327a989c9d1131e272c4d6925f13ad3f5e41d8841107221145738d67147a27f437092df243a4a4415282a3017a06cc08182e3040209bc3718fd6a62314049838a5b0d514c3e982930d0a960cd419d82e926124122986c2e9085a0eaa3fdc5050c321fea58ac30102062c52985c33506764c2614492f2a60f1404256530588ca0ba2981d267042e16ac2d784090c514c068d8883ea5ff0bd427252fd8d820d6c97952fb8b6e259a97cca1d06223d5297bc6690b6e4bd62f890cea5e70bc41738242a5e3135c2d484510c514bbe2448464a137214c2bd8613253a426a58acb15223d382e15f8e0a976b1ae45da52ed934626045b4893ea5d7192441c8ab10d324ba664e8992a5cf059427f86bd001609ac2bb52e5930a26ac8b789a8a59f01ec96752e3933a268c458899aa5c3370c6d652df93a626444d78b7913994b7635a8bb49903320462952db88a2002a73bce7711c225f296cd26d244a19dc42b885118a22ac434c8e56a5af31e47ee800b104a1f942de8ba51bf94b4e2bb923298274b4c6098ca5a4da329296ac08102ba284c27252d393862f0c4eb52d18d723872964c9992362270a952c7ff14662b34420924f8c92267c62989ac978f253c5e389bea3bb48cc33b885710a231445588e570a7a493c34b4ca596462b9c33b86ca85d30c6c95292d124ce0ba465283a523ba01f4419882f0cce4b242bc862925ad477696c92d285d33df4188831305d2018c21185ae994b4b540b292a525a2499c96d831b256a16a422891dd001631e43338ca525914b6e95292d525b31a9c96bc2f10b554b5695a84dea5a34a947e992d0a5a70bcc27052d18b5e0bd427152cf9b1a002c41f8501259b46c400652cb938627644eb902713954b26417922d1061494e41a882f104a1f8492987e6a58f323445852c593b24b0e94f864a9f1f26344a889c913563e3c49c52c193a625ac4e68ecf12a94afe4ea89db132645bc4e752bd896a12b425d901ca55f274495789d6a577276c4ea8d2d13b1) (ReplayFast.packedGroup 6 0x4a5495f92311ff22194431886919162b9c52e92c11d6649b456e4eb3870e30246248eb2a7470eb41c084e302323e2c21189e506fe07fc1c383a50d96002c22884ff252a491a9d0d23124ff4e7c9a6927f13b54e7e936886510c63144573939d138a27049b789768d970dfc1c383a50742018c9b6857d04fa13e40f382fb0d954db610a858505da06bc121825f26d94e766fe8f0112a14e6e4c689511356267449c846921e14e1e2a583a324df44149378062a6871a543018efc93cb0eb41c089e509bd4cae9a1828126552fbe4ae8bef125d4d0e140836303de09b296ac5230be645aa935c1a5128d3fd64e889c30b6a3fd2876c68d074243b24f2c3ad0702138c17689e4a4d34e1c4c649e58d1a27926eac99d12f62fd449c49e5875a0e0421184e302323e2c1bf89e50a0a14040058dd50b024c5c2c44dd586fe0e1c2a583a50746018c10a8dd50c3e0bb42bb915584b6090a6ead22f0c9220ec55d934b15ce49a42c393530c8209f46ea82fb048527961d683810846138c08c8f8b070e455496a89e5244a49b4918939d24fd2796176838702324b5493589e5001607fc2c48281268549ae08c92d507420e1c912926d246249ac17d91050cf249fc9ccd39b10a149ae08c83a100c64b542c4838724da48c40ff939924d64e769ce8ff593a2270c7fa8dfca73b192441c939b95624d329ccc28326871aec99052d5870e152c1d2857b0746018c95d934325a94e5e2f98cd0a68748c48ff883b10722aec558934d26864e4e185926ea687002c27f9342a69b30e477e534398724d2a937c215268545561d6838108460e1c9a692cb246649b4918915510ca3fe4937515598a22c5c29e9154a69b0eb41c0842309f2138c08c8f8b03fe0e1c1d283a30b0e4d34031800b04fa0bb40f3539192d20c844be538d92ee2e344b15387933a27244d5938588d22f420f3c21503ce090a9b6c25b0aed498e0e69386a4932ac477ec97b171a259a211cf8b21ae485c00543ad88464a9c1d684231dfa295a711c9d51d9a4bf4711508d939227544c689ab25fa38067418a9a8d9748c4919939125fa1a54432886318a22b9c94386ca943348c493143ad88460eb40ff868d254e0e1c50c8505104a20cc3348e010fca148c5e14e01904a16dc334807b0af215fc3f386250fc217c435590cf211928669188387104a20cc41785b7143238045918819103e3b9a50cc82f0af215fc3f387e1249220d2211ca190846293250cc3ad03fe1a3421184df09c2452c016807b00f200ac03e80311066046410b85ab096a286474a86ad106e41cc32a865722a202d43f98493239e20fa50cc6290af23f4a211c3ad08464e1428087e7001a2864967c3870afe1f8440c883508c60ef40de83e10f5e29d45c292cf0acd108e2118a199fa64e2c2714423875a15e486b8cdf256a442403c8514875b4e341d68a1927260e1c177842322064db29c9c3ad14320e1c346936c954739846c44a1994324e341d6838727262a8c86b939585d601ec8dc53939efa4c34551c501001a20c43f38aa310314c36418882f1066015c98652cf8c862f4284dc2eb106220bc967883285df138c17785ae94334e341d6838709be138484d840902364e4c418807b14314e4e9c6909b2296085c270811b09be10241d6854b0b5617bc9c98a4d048609bc141827d256620c43f38833103220d49488837001a192c18083bd108220e44228a3d170a1b842b48d0b053e0d329c9c3ad0b0d4e464e389d50c46276a4f2c4ff13c94d3691884ff269a49329c7c967064225ea9c6c83100ae20941d687e7271a20bc2f8866d18194e3695383ad0a02003441887e7104a2abc40c509ba2960ebe188868c875b0ebc84d83ad1fa60eac76b938b85ee16ba9c2c85303fe4c643098dd107a5426e1d790ef213648a41d790ef213615ec418882f106639d4986d0f51c954b3e8ff85ab107217bc5588bcea13707fc3098dd121350ebe9c281ff075e4b3c9865389987217cc6fa5387889a11442bb530d870e4e1a967c387261a01ec3ef82e8875f4e141c383af1f16137c96793878fca20947fb882ea70b15ec90682ed0d1a20c440c88bd104a20cc73a85ef0b6e31129c1cd4112813ade75b89cea7034bf46674be9837a2fa275bd3731d6d49964e78957132626c44b68981055224fa7c7d26512ad2af67c78abd26951fe633485b70ff237529a9d35316ca4b7a9bfc53306023bc48b7896ea6fb496429489211399079e0f3826ca6f706944aa53798fc2209441b92c98bde40d24f2c9e525914dde03d807d00f24ada7e0cfc10df94dd62f989da97532ea4446537392f20c844b253718cd225e49b7c3011ba949a695786491076210455d8b9d26964d4c90f91b11336463e5578982982725ec8c7895097ef258c4bb832124d12796918922f18261924291883b15764d2a311c62313ca2fda964d2c9134d4db6418807b00fa01e450c4d7b935225244b989ab1af6257a9b5c99b124227229b4c07d26cf16a490b8628a65b4cb44b44511810614429b2c0f106c5491e923923aa6c701ec03e807917494d864e689c512aa25fc4b5935f8bf236a27e6cee310c530266c88c8b247a23d46048c8b1b223f349ab81bd077a2522958d2b113454d7667586e299bf485c86b8cdea6b711a4972535993ca14f29abc98d252625129aad3071ba2113c1ea5353939a)) (q (ReplayFast.packedGroup 6 0x13a40ff8387248e412436592d487af0eb4824848905d210b40ff83a508ce49fc84d84db023612cc03d84f907ae114c8e48763237a4bf440c88250a52380298cc7b320914b3e2c092cf075a13a424482e9085a07fc1c383a526aa4c649a99313267f34b4412531989d2412410b87b309b649048d652cfa59e160296ad27f20914b3e1d684e92092122417481ff070e0e9493f882509664c4c6969352a4ff1ecc10b84db08124e5417c44b3806200b4259522587021eca84dd2a309c93ace10b84e90b5e136c84d82f89cdf15e41d848dd846616ba174ce6f11ba140c27f850105d20eb426c84d7085a07fc1d883a90af2002c9b38eb3149628728efcc4913053ace2bf857909fa04fc09c9231257e41e412c928b1ff221944318c8b15ce4b045c792529cdf0eb4274848905d22374281850109b2135c21681ff070e3acc7ff8e6f0962485c912857d249a477c35f9241a20a0be28efd23123be49fa912d241246648c49124eb389fe0ba42bc83a5156a01ec73748dd85d20eb475988dd143a1acc89c52b1928e26744cc903512e14aae4c2894912e64a166248abd88c609e46b487ee91cb26344e48c03133923761d6842d11ba0ec41d6842d03fe0ba475988dd09fa141c28284d7070e152c2bc857f1f5a002c90b9353007e04e409e907904ca2394355865502062af4955935b124123767598505253a141c0ff82e9075a13642168387091213ac2479285256215f498c83ab007e002c8aa861f0d6e15dc83181b304c22394081926d05f20bec967939d11b94b3e3ff8a3314ba216433e92cc91bb25344e28989134e25dc4b1893511ba19f483d8ae70c614ac67599285075a412424784eb09120ba4283850503fe136426b842d0f6623941c383ab0b0a002c10a82f905f6441483192b105ba0412958d26d246649e494c93590cf94a161748579074a003496787e69d670eb42168eb309d24a141d84bb18d722ec2942c3ad1d6613a41748579143a144497892b10afe00fc277838706222c347aa80b911ca195432b81071d6e30244328ff9187218fc8464eb3875a10b475983b10a220eb42168eb31ffe0ba494292d52643279494a52d5875a41243658d88a59b31244c8528b86d2195c1b15285875a412475983871b56491c1d684d724a3085c2d65225a5163fe2759c2e9075a135c21685791b5614442d492251d660ea2912c3a51b111b2e10b8a0485d30ba40ff83ad09b2489450e92510d95493613282610aed48e65d08ff8a2ab1414283911900150ba6174924d070e4a941d69225143a0ba492686cb06fe07fc1c3854b24721414283800b250a187c88c85770d0609848aa5285a50a267c4d689cb1806263a942d28523624aa664e8984a50b26744c1899520c2266a91cc6cb075a4894174924d06fe07fc1c38a1d09b20c445258f5513ca1b0490192b10b0e4bf41ab932d250a27444d689cb2472263a942cd59056a19046065251a436292e1888a4aa44b0ba492686cb075a136421681ff070e13f409c813f244a140490d86bb24620dfc95d82f904c20964132857706d24a449a492aea44b48bc9a8864910762aec57386e326953fd6834893a85d30eb427486cb074a49341bf83870b0216244f3931705d1279e9369251244a279c7fa524fa072215a926c6cb075a135c1c389df140a435490b85ef2436002c9428507042e287492692a90cce1a5443287cb162e493a954d35113ad4a1636583ad140a4a0e10b90488d970eb41c392ef0d9648f4274883f10623984966523d904a20c469688328d970eb497784d7070e20d42d788311cc20ad410b800d2092320441f43ad875a0e0452b86cb09bd295e52b868ca43f49b496a521b89fe140c0054e6f8a062c5625b8b1493cb114431346cb875a0e0427181191f16108c4f281ff070e4a1483186cb0a0a14040059283255239bc2be935324361ec490f86692479487e9a9921b100a48cc936867710ae31443e5853d24864d2a737d2a9070e49b42c2803f2232195432b91512656486c99087d50c8239bc90f532b932226844aa89c5175e24f2990c67710ae31443e5939d267e489c4cc52a9870e152c2bc857f074600fc03182ed05ee4d4c121825f0d56195432b915125562af497286690b6e11a433b937d1c614a0e1bf8387074a0e84936806305da0bdc9b6827d0afa079c12192330d4206540fb8661097a4d4c94c853d0fee20045918a750ede207c90e80771c474aa44bd46cba50a0eb41c084e30232108c4f281ff070e4c843658e23265615f4918928d24da4a0c9b992d5204e4e5a995d231070e4a34918939f2699388e91885790afe13e495f81cf05ee09b49a6826f10ca218c7118c8b15ce4b049bf867aa6430e047c583870016114427f8eb3274a0e047c5800b08a213fc759838727413ace2bf8eb2a50b0eb41c084e302323e2c21189e503fe0e1c94285050a021adc355800b223217bc12f938724664cac9d1835726420bec9a992e508d24dac61183bd1312188c4c653a3a70e1612995c6b70d5609941d0853b0b0a4414096932aa50b0eb41c084e302323e2c21189e5070e48c49d193a7270e49b49d4857d257e48cc7fc92d510ca4a149cb53a9a70e49b49188387251a4ea496ac9d31322268496a89c4a7534e5c9ce8a3310b22b729cbd39713814e9e1c3800b08a213fc759857f274b15f49234eb386fe) (ReplayFast.packedGroup 6 0x37829d4d1030d194e9e50e84d70f654e962748490a74729044b453a19482258a9cbc08f0112241c1de83e896eb121c23f80af16e94e5603e840ea72300dc1f55387881621829bfd0d10a35183630683c30ac54df601c81e0a29741248a5536d811602341a9536ba6e61a629adc4390ac54d66190895ca6a702f4074535195ce17462e88adca69700a40138566994728748a543d7870e328c1eb52cf8732174429e4e57929a324c4b14d2ba59e4d2c69589d9139e27542f88e570b664a7c820846313254d2e2eb8e56a693287434652a19d9a18ca91cd08d0c6534ae9678e5715e60c4c08c85d70b664bf491c89cb131e2744336852908c618cc40f881d0dde2ac42cb8d2b0d2d48e697e92390cda26349508966a65f205443353298a56158a7bbc6e91eed34ce1de8d331a154c3e93f90491fa14c3615a895a9f6706ec7d953018a8e0f5a967d2cf1cad4be62fc8cd0a59f16cc96789cb13b2275c4c785f914913fce2318ff2a59f16cc324883b15ce4ba456e92cf056a25aa977cab125d74b5433389cd12d625fc2fc91c2a5ab1a6434a85f926e54b3e325883b15ce2b744e689910bf2311295dd2fd0d2d4ace6b38daca5430ad4622528fa722276293fd04909c149961de8bd10ace11a46524d8f8cd2363a5b8cb71171d279e4f389f2a45b26441de89aea1d30bcc20284e4a1ab4be43434e579cae07fc2ab8587035628749144a35837a28d47674e5783fe395c87490d5236220ba874d1b11061435672b90e921aa4d9c205930ca1d3395c0ff864921d2199c8d88832a1d3395c0ff91b1106607fc72b855710722ac441d8ae703fe46c403e807b26d21f9c31484030bf216ac34b821710aa0c6c8a5806303ee04fc09c8b8f21d220da8d8c40b070a16a48c2c44f26cd3d2e13486289caf395c95d4eb797321a5a759c1ab0aad395e9188ff910ca219c58b8d670c92272c4c789d71b5a27426b9c4e109be04641ff80629ab732e44e942e990aa0ba40d64be9a0f213f257cc77109691e1e0058d470f0d279e202807c8b3f1014005458380c2356a1d6c2b1037a2be2174c23d05f107fe1eb81ff075a10b473785791fa60ba427283ab09d241247ff857d070e4e2c9b681af05da0bdc936929507ea090c2f7861d04de48c472b83610cee274c4e2852324590d8642b885918a2359c9ce92a083ff0d8417481ff07ae160c1d684e91bda1ac496c861d1c5e0fd4232458383fe0f5c17483611bda1ac496c861d1c5e0fd4272811b0a9731e499f8d8c87eb002c08d84e486c30eb42cf84e9085a0ec41d6859f143a0c4410e84e909de19d41eb82e9085a0e1c26385330a9615ec7aa8467256a0ea436084e50f660dfc1a093870236002c05c843508a617bc17b824304de0d841fa8be9242a46142c1899f135a3fd44b44583a3fe39d4043858287eb0dbc25a8cbd017a037c1fa88e3133e254c4c789d912d2118c158863b1042209c3e58c8f251e2974243901b0652147c057891087eb49948ff8841173a404473a883b16562a3c41c89fd1ace1bbc55d86350c7646c48468643090e118c4ad82a7015e107c1fa459f8b3e3f4c6b983ad0b3e41241c387b313cd35ce75b859f87ae0ba41d681ff0af635cc82483a50b3e136c759909a8b3f0eb46b983d7074a41243d9937687af0f5c2cf930507593ade1748ce69ad30c044be4c09807e4ca2556c949135226ac4af81bd24b5167e1eb82e9075a10b40ff8c090b3e1ab495a86b3261d167e75b83ad143a0c4410e8c0925ba19d42a5853307ae0ba421681ff070e131c95a83a90b0e1ecc1b7837f09ca046c7a582f70d62090c2f7826f04fa002c21a8d69172e2ab4996859f123626b4520932e8b3f167c932c64123613d2e95a84e502361ecc10e83110cea0e1c2638aa9017a1ac417b85ef048609bc13e92b3086a35a65568f4b0c8246c44cf898f08fe118c6b487cca36319246ac8841211a35a2556c98b2496118c5564f4b8b3e2294471891b133e263c4e8897d12d214a494884630c76208440f87cb0ed2323c645928f21923c3c80d8de7063e3d2a2cfc649252220ec4208abb16561bbc6b38a3d151e18d431d8fef083e42346ac84870c86159405783f58dea013c3ab88170f8640f42ea83f50b3d423623189829d6f0f5c6b9c2e9075a10b495a930e97d32fa44d54c098a960f5c17483ad085a0e1c6b9857f1f5a00fc95a837f09ca04cc08d80630f664bac5d8831103023d5432a8657257a454475b91b1181218fc336908ca3633d149324c09981221949a64d738a960f5c17483ad085a35cc50e84ef06223d54360926f256a0ea423387b306fe13e427284530236002a6b9c3d705d20eb421681ff070e35cc031811920f21394951840b081208649778e6100f2363498091bc9ae70f5c1d6842d1ab532964a381bd12b92fa64e891b113391b2e92d8569077a26321ebd2cf05d20eb421686cb1ffe40941eb81ff0d6217bc35686b709d241241c38fd309ca4e2c17682f724da2fa41378243032a49fc65289af132227346b989c4994b19a4652527f938226344e48d73135532969369233194a19dc402881f10ae388c90e92478ed201da5f4d26d246648b44c489a7137e2a6c6668c168d970ba41eb81ff259e1ac42f783ad09120e1c2bf83a526aa20d400688190fce1f8423183bd17d10f5e96782e9075a10b41eb8fff204a))) (q (q (ReplayFast.packedGroup 6 0x247436685630bf61bf298fc2af191e2e245f2911d054a4c7c24e54e7a7c60a52a72d2311e8a276c72d8d62895325c44d0895d134612a45ca8084a9c74ecc4d354e1a61225aaa6fc0cf26394ed69da89a2a9bb409c4bb519995762b9c8cc8c52a9b7082c103825b03a15326a6489cd0c7e141428386b7291a1d8c19b86ab0bde186c4e492330b6e3b2c1a154d98b6a2d82a6bc94325262562a6accc91891534e8ab89c69ee31f641c38f70a9a3271c2eb89d4a99f25dc5e28934a99b190c31f89db1a7e2642a65cc771ca553265da94632465328619b8ca0a98f24fc62d896ca98b17c4a4754c380162062a60c2c5125152fe16e8dce8e130abc03a8297033e1c22a5ec5f1133952ee7af93d898e711cc1e08c72a9732f6c3788a070e7602a414b829b058606a2a5bce8123a2283ca04c0af090147462e581a714e12a4e2358a928c17190ca0445c38c16170a82dc52d20b545062da91d085a30b448a051658cde4592603c08b180d35e63368d788d0b1a1458652e78bbe1eca8a6c3cf25cd2ee6028914c826304c45dc42638c264fd48478b430d52142c35e85770db2098c2d89267084e39c290cc2a5019e033490c4e21a24a388201dc2c500754f3e0b98b54a2673a748994f179fde3c5a426cbd11099221e00b8886812311a40484ce58a5233928e8c66d23a12cc61628b3086f700a41bd484f855e213a946d23125194c5619e9314a6df01449e74a35858628d28bdc66926dd2e960058ba4980f004460346858d0a45ea0e0c52d03814ff600593fc9d7b2ee475e54498ab251223fdc1650ff54536120914ca96b11ac5eb4f4d88623d32a59c34128f949d62269274a0cb1064832510f8702443a028c24100a152c65078bdb13d2070450354af9f860e72a56c0af186152ae045808d06a952a62eb8550a94f02bc7a141c18bfa07042b254a58bf627a2a51c759093952862da93d8a93f0c8c307869c8c0f181c0e2925aa93b26fc4cd949b9392523c4c55499818e3c4aa4bd33912c9525621385e8a92725c4497899d22e230e2636cc6d134552464bd948f12dd31b64e389b1139e3d146368992a8cb51944e3548f8b6a45aa6f8cdf11329375e2a78dd707092ff623a8bfc9c5317e4714548d8d6e197aa45d2ad13aa14a46b2548985662b0aa43d2b51f31199616e8664a90b215450254838b6618caa40cec118a53c8ea0586b102ba3c8c27084e50b0610942f5854ea8ff04e40b350f1859243c2a3ec2af056624aaa3dc9cd097650faa3cc9cf113a26a42348d65093a3ccc5fd5477a2c6190c6d053b5a76a2662a3ad471130151ce4b78fcb12f551c68e7893ea8df14841cb9460a8db25dc4b9895912e2250c49581a508d20ac4561546b934e25cc4a49035135551a633081010981519e713881d0c7551964c98957175e24fa5d9cbb10d722ecc2d9923325fa45aaa31c6b917655186801847ea8bf264c4ab8f451c8151764c9916b1345516e2fc896f12e63a0c6a2513fa27e22d2a2cc99b1c222732a2bc0a91f415156410863a90bf0ac41648928909f213c88e401984f224f48fa801910bd331e6638a9aa8a707fc24854518eba09eaa21c4e109be1dc495e52b3a4da4afc90f8add288621644c492b31381513e2fc89daa89b17e44e3531b81024c6aa25c4310bd9512697e85f113a9511e1b186bea88b26744c1925f1329415682a85629c53322c5c48e291329510e81392bea8830e5c4c94343868619daa1fc9af287b31bc4c8543b930a26542e38456a87338944e054379dc62012a1ac7590e6550ce42b8e148c07267430189a2a86313a46dc53cb8bc24f2a9f9d40b27e550be6638bf2a85b031c15e82a6a85706ac1215429939617c429491771359509e29586cca84b12049f1c0af27c5508e19b83391b193c4678889aca84309cc2fe8924a83f25c464a892aa83b251c4a18bf5124d506e4d58a31127150660ba8938a82f25ec15d8966a82b269c48294138be226a2a08c45b0a2d503e4ae8bd712515036227844b070a01f2a05c08100fe1892403c619100d3c1e0d58f06a81314b448e849c9cb314a472c540789d641247ad8f07046216aa430c40910c1501667591d2a807102445c5401878229029ffc15702c204229fec5c70fc9289e2018a26a21723248858496a78710249e1539792264e5c47f53fb80161f929fbd3f713114fe625a91ef00614fde4df8999270a269a211c40b08454fd628086a8a7e70ce428386aea7e30cf49f7c00b107d4bfe35292fea7db28f46b385fd23a6092431a53eb94463c4a9f4c217140a20ba9f3c73f1a4a2f940e353e5a7ba4f429f1c0a910954f469e88686a7c3470c4b153df8a421cc29ecc52127b14f764fa84ef27b7286c34553d994e2212c29e53d79f52145a9eac49309223e1490653d38d821a1a9e8c4ed22061a229e7ca1d0cfe0a0c1b253cd810e19229e5c4ed0d0d4f26271840b00f54f1e4fa868ca78b0b1c4bc48478bbe211c13e8efb0b5e112c31453c390c2452a907c5c70c92311c907883b0c822aec5738481052219f29e0d19f12c534ae6958580a77f171c56e53bda20a0d8a9ddc2b505494ee62e68adca76f0c844b553b5a04e26829d9d027135d4ec604e80b0a75f150455c80749e1b05947864ecf8cda14840d282b11d9e11f440253ad88d225729d5d10506620da223ecb23165611f46324de18cda) (ReplayFast.packedGroup 6 0x276a500c3011da1011ea888ebf00660a4c02388652a19011e33a886510421fb402390711251011e7f784690a66037c4a0896d0586315c13c8de114021a54a4f8f970c76448431f845b20b201c469288170baa011c5c8c90117224c7aa8ac31d04e60d4aa89c96d179e25aaa88c29300665444a87550b88c6542aa88c57f077a4e143ec846316f938367069176aa1f0a4c75f885710ca201c4ad950da386264aa85d1170c7554268e189da900f52dc4c8830119f6387c2d9898d29e6201ca83d4f529853afe0198b891d7e4e144b7532987824ca298fc6e517b600e40d081e09d7f00cc5c4938500663afc4ad84690f962c046458d911bce4e5c4c98321263d378e1de8de297db281c3cd8e8d295e11845f655058a9e53f62d983429d7f0a4ca5b80331d7e2e2423492d69d7f0a4c01987cb1ebe11a45c48fe718a61c0c1808c8b1d7e43dca829507077a53f2a83c5331d1a06dc6f38940aa0b0f041bb85629d7f0e1c2bf8ebf08d22e249934ebf8ed23afc03a54fd97123e7a36ec5070a930cf435640338526266c4b8803310ae219436e85f90a91499660b8e29aa02445a36ec9710dba15264d194b7134253f467d40338526323c6c88b8919161524019898313364c943219264806715fc4cd85f9134617c44ce94f312e238a416e8983211a0ef41f480332a0707448d54e29925e0b14497895d1cd615845f745498526266c2a489a31c52260aa7fc4610a2e332467d4549a96e53f44b889a1191615244a390cf0c7e32942b254fd934216cc2db94fe8a9352dc4d0830129fa15240b985190fd62b9c67d917b0b6653fe4ce94f3100e53d49f754fd99162e24481888d04ee173c8d38dc7103a18fc3208e270aca127c54183c114822572a5bc6b328b73d549e5d3cb22051526180854921ef173423086330c1b370c67d454983a6240c44685330dea1cf44ae8c8b0ed201d46f381a8852715243068293138e26fc4bb944d21ee21949f050f7934e11a44878899137e323c5c4849d07860f046f7896285270a4c4bc854928b626020b8c1710a3133c65208958852718342a482931122241c46789a9136214842fc8cf108c645ac2e485cb21ee0d2643288210fda0d2428e50f7872e1484742cc510f9629cc0cf8b7499e32614149c60d0a923a1444e88db139e4484a5b894f04f20a4c67887ed104253f47cb8c170c0217fca814cf1834a31443e58f3e8527253c13c81a50586273c890891311b622742348cf10f221fb44328f9729fa18042ff94ff2a0614fc3fb87ff10022e1456687510ede0784a828039015a43dc1498f3aaa0b253c161891311b6227437286e71a4a283c0b682fd2661540e2e5862b121254060b6851ca9ff273c31f92d4a9fb2194410827914021a7431d8c570646172c7d44cf184f206941618c510e961da47f18cf103c202b401c8fd50dcd52de4e7912111b622740e9898b08c62bf43f6882110ca3e5c28e816d069218042ff890904ee172c60b43498d3a0d2431d4afd872e11a462887cb1b222e2457e848307d63efc05480370dca2afc503819f14e54f765808ac515493a16290860d08d241642a493dd0fda52dc2fc912118de3a744448e84a96f31bc4c953dd88d231446c88b8919162a949cb8a8327ba264c7898b4b1b7a0f04520895aa7bb0ef46aa53d196462aeca5b500b97ea402c789460d8a9226544cd8999134617e429089711206223436e8865191e322c5a5860d078225746f7c321055e486236ed1c312b915262a486b327a216cc9ee86dd138226fc4d381d913111b762a486b327a24f742d986dd1bde25cc4bc897b0be235d44b753d992b241a44954def8dba48cc6f789a9135653144c24def8dba37bc3f6882127b253de624898aa87f22d431985f112a150961398634a0b300a4012802720b14f66637870f1112231c4c685f10c6a18cc13b827327b137be9198c510f9636445c48469281214f47f3853f1ebe4e5c42546dd933626742f886dd104248e236ecc8b132a26745bc89828a9337bc36e89af139a26844bf88a911ce247ca2789c513b611a4290912118463a141e183c11712322c2a48dbd1482538236ec6dd284a26fc4bb944d010a2e545e74def9bde27344d0943f13894f668908fa89bdf37bc9ec89a712ee11a4a7d88d919f653dc42b54fba9da53e2a7bc9c10cd253daa7cd4f529e64feaa7bd2330e614f666f793d911b6244c4d489790602171c33e88570f961da46298c3127c601d44b253d98b8e4f6442b86770cd233ec4bd94ed29ea53cc36f54f580fe141ca108078a8770cec19e86dea7b3171c2908c510f96440429e93d912e6230c47d8886a7b350ec5c487cb18a211a424094091ebe3f9c9ec542188160fd26f7c97113320c04a1088571bdd53ce30d94f1843201eca77c40b0b6150864cd94210c822e2499254ed8a0a434c204861913e613942c1944b29d30bd42d653e78a42158c2b2945907864f9c3cd53f186764fc2a2cc5211536158c78183c1073550861808521132a232c481888d13e2508442b8c512202067ca74895c9d0b14842348c2307861fb441088651f2e527c5008d251d0a2f6aa12c667204e26a4a2c898a8dbb273c4d188eb12463d144c089c70602171c33e885718a21f2c36e942522014f6618085c71bde44049ec885d051e1b84a5554eb8b06512aa74cc8b191e2f94398847308ea)) (q (ReplayFast.packedGroup 6 0x2d3462652ff92d641a449e5237a4da1adc19a86ab0bde48cc6cc836506d60c340bf917725fe26348dcc6691ac931b619a86b7061e2d9c2768c5da2ce1a121fcc55b0a6a48cc1fc926d260648dc9188d6487f300cc29a83f92372266a1fcc0330d722d9c5d88a1d047614d42ad8c6d08d21ae45b3944505b20b6c342831b26920fe44328b89292d0fe616d82d908d24d24a1e88650f962e246458c5d07f23c82a22c6b9061e0d941b6831b02d250f668293488a6b156c01994630a6a1adc19a94ed29e61b74a7d842127de31bca6145358ab600cca319303246e31b42348667287a26fc2e3853515ba1f543f5886310ae1f2ca3c543d8cce17e48138bcf1132235c74c52378ab64c0c4e6943d1389306e20484e296371974472c2db0981156e0198bb50ab63c240198b1b0ab61adc19a86ad176a23944e489cd12ca41a42db8669126e359416d94c891cb00cc5da855b16361adc19a86ab0bde306c47291d78cd214a42db8d649837274c294917713212c6e2ad8033176a306c58d91b986ae26744d18ca51af1306e91889cf1392273461c85b717312c6e0198bb50ab648c458d948b13b52c6e234853325fa1a5443287cb17122c047f38e988ab700cc2ad86b7066a53cc30586dd21a64fbc0058c1a8ab700cc5da855b1336223448183571342251c4d1895d194a17e41588667179e2c6c4328329064e323c64582a7036e4c742b4455b80662ed4299855b113a236c4e789cd0cce3a645e790f5131636ac62485b323ad156e299944528f6156c45688eb105e0dbc6d585b31aca19dc296885710b61f2c52e8c531ebe300c28b841d1d192c6e58d86988ab75114a3d92370526156c2d98dab2a1201f403d88552371156e6b291d50ab63342a84cdab1f5948de91b947b2a125112a87c1191eb554262bf8469233617e45e7547ba88a199c91b544580662ed49ebcc03132136ae2058c611b5616a29dac963129a27144e0935d25254da64df8977129a27144e082790cd217c46e35361937e27144c4916f13812fde5fb89c6a6934bf434e53378d2a199c99b4b8788d22e1a99bc97f2a1225aa981d3b513354bfea3d89c4a5e34d844ed4a27944e018a838c40b19be46c490b92f119cd402e02f900aa0b326440ec89d2a01701742f54f09933651144d04e0d83b225ba5c8c3bd17e52c1e13c938891634a4c6668c5687f34cdc949892685271764201936707f24da2023c55703fe1542019c2930066011ca5b89af25ca21eea798807067a543c8de4807a9e6434c1a8d4f52379011e0198973135226c402385f9135e02144288ab10cce1a5c190895e808f00cc4d88293132a25cc4d488cf120e224475f804706420abc1a889ab0a5219b4458886510c621ac3b48c8f1e2a1bbc86486e11e1e447485b81c503861b343aa86f104223c221a8c5d706a243543418735943a085c3d993030daf136c17c43518bae108c006404792be00ce149803308d2011c44e88db122625e41a894b7139a0c0430589c90cd2387c42b885b0f961da452e8f5f0e1e1b5c2fb85f513d2259403a87311e2a062c36446d7808e0a4c0198351296e27344bc83010c16272470f88570f96314c1c388591ace1da42db896500ea06542aa8ecb0c65182ea798421067a543c3b14421a9e6434ca7a876286a325e423489cf06a210844e68667171e21445588b070d32095483844218bde4bf42eb85a90b56100c10b8e0c86a3273c4b291211226236c44e846923860c84157886510d221ac3e58769191e2e2452e86e117ca4474152849d1f2e42dc06686f106a206fc366837118a50d4644e88db27ad011e0238351084254442f8897a88433cac4c043518526011c75f80332692182c299842106a1128620492fe884317ec2fe8301055e12843e58c8f17121084047808b29563f1428f442188d23f9c5f28c530dfa1e7c6018fab073a1084a7f44a18fda215c63f8cfa86a311a436b87cb239e3d7c47b86d717123f9c2fd85fd06a212841de895a86a30c04068816d0e1e053c3f587f515ce1b841a88cfa8daf17ec2fe87ed10ae1c3c67d8b8f0c56173c2e6863f0a3e4164045817313d22204507460b91ce247c454869108d2131c2f885fd0bf625ac4038c8f17122f9436b87350e62156c30580cd0941201e4b5900b11ce247c45487910fda201c4aa870f1806448428b887b1721201e80588570fda074c4038463077a4e1428e87d902da3dde5ce8f770df9402e063900aa69300cc14980471d7e4d22838c66708d20214838885710a2216c3e58b89156229747af8fe71e262e343878e9d01a14d2623485fd0bf617e4a2788ad11d6248c18093490f961da4647940918a60e1c4b6807517ca06544f485550afe264c4ab91af1fa94d26180892311d622b43f688570e1e25b467d89e9055e173c2e694a7141d3afea5b85ef0a6617c42fc944929a216a42d592b5042e287a023c03305263afc42b8865008e4d244bf8bcf13025444371897aaa235434a1d950f8a0a186420486a925ff4bfc2d8550da9e6434ca7a86dea69352dc4c086950c7e45dc4b74e0da2064d22023c293008e544475f8857104200cca878e0d296e42f44aa4e0d860219ec31f91769723116c23082af04f22f8ca53834d063a34945c88fa8808f54440198ebf10ca208402384631c1a18ec13c8956808f3afc43280472a1a2194a895471a8e2) (ReplayFast.packedGroup 6 0x25dc4b183210c0507e626f845309da119a01dc6d7016e48cc01981f91766140c06b84b1076600ec5fb923725fa0eb443288671916359c5a4897921aa272201dd23303a648e44e789a31302271c45688eb127e2754a2494c50ac620144058abb16562c7c01d5239875a21946459239258f266c5a58998a4734bf491992390ac6526a91cc563137d2ece2578bb3203a035c27284e1010235c2838d035129d23d696388f48c0726fc4e088f5191a330a0fcc0b70dae07e44cd89711332268c4ce86030b6a257419092e310ce359c91c41f98dae02dc91981f917ee41c491bc9cf130225b44ab89d528925362838d2fd17ee3afc9f982af20e143564a785b518ad41c65fb92fd1d7e48cc1d688631b5219b4864886b0dc20c849b688671ace21943b48c510b6a315c29f8dfd1e1e22ec4254da9939236a44a84ebf92ce256481a894089f348cc75f896683f31b5c05b8cdf09f207e27aac68d0866440a75fc96312ca53144ad4b13a92225da51ac9630b6a259a0fcd2fd00660b745cd8c7b2466398451a850324360eb443188670dde359c0fc85b31b7619fc58992a1017241cc1f6866d0b2e042c271820d03fa07c4179826c83f30b7452b84ef143a136405c8181149609f497981f90215337e91989cf138e264ca6289d496274bf41d6886310ce1bbc6b392a10cda165251ace61095a12bc7428383079603546a384ed143a440c33f84e504fa0bcc0f345538356154a458c51d167a378241bc0ad0d8d20d64ac8bf512510eb69a49373269237849c740b78dae02dc4cd8971134620fc4ce860312ba0c84157866d19861c6c4338ca51ace15fc6d58f4b0b6648e205bc0330dae2c4c45884bb016e337c2818183106a486c1d68af309de41c21d6d0d514ae195450e84d90aa2292c0ca831b075920d641288350fc220bc41b8a350fcd337ea2184ed22063d5432a8ed525460ea4272837f257922c658980330dae398466f921b116213bc50e84d915e6292c75f831b04ba4bcc0ca83ada46e273c4b6895713260eb449f5237a692219443487691916297491b92f198924d5c4c5523792b224a46b08c949d7f00cc36b8b13246e22c6730853314ae16cc579811909c60e0c25880bd25e2273c4c0896d12ae534475f88b0a76b333494952f1a5fa4bc49da93f392f2250c4bd81bd1af14ed68e193b386424e9e4328c8f25ff0abc15252f192ce25645838940a46f2c4c01f80331cc2337c90d86d709da13bc50e910309b202e4831821505f2484c081831b055a02f491b9349139e26044b6895713263afc15290bd25df359c3bb523790ca21a46478a5d054a31244ad4a5794ae1a348a2c3ff2205337e73084ad095e2ecc1bf838301aa3b5426f84e509da13bc8818a1703023d5432b9212962700cc2bf8cdf097602dc5898dab2886140c0c18f4b15e641c618991449e97153c34683a3220536ae2778a1d15e62cc60d58550962700f42bf8a65106a00bc417883700f61fcc0d5832123562cc450e86591625337e2bf8e1b0cba398416e80b71766140c0c180d709620dfc2a78af30d0219fc8a24bb3895a12bc1c18847a03a139236bc0330dae2ecc4cd897113324c0c4d185f919be211c4a38da912b92ece36b8bb30cea36ac9b14e85895a1dc426f4dab9d0a1b5c5d9867520e216cc6d5923e9d0b2ecc36b86751d0a3d2c9b151d784be08227a5c67520e216cc6d594748633090418c4e85976619d435f8cf3006536ae33a8add25de2142635c42f07612ece36b803318d64bc466f93e528ca2ecc41a87e1106e1f9c3f290f51b51337e9f284bb181d31ae36b803318d6211c4e2897f127a02b40ba899116df0e5c5b74847a7ca00cc36b8c0f0caa196401e94db109206c402e85df0f66211c77d84091e960822635cc6b138a25fc4e688a913b6247c4738521289e26441cb846322d617242e58e85069131ae25d8c7b181f39845d9c40b176627d433f904a9767108c9d38c608daf1b5c35f8bb3133625c44d089a312ba17e41808321055e199c38d8697194a29a4a5f892e97672ecc36b86bf0066337c6d582df0cbe4c04a3a8c2128fa31ac60786670bf206f438d8321106e25bc8d8846329f931ae63589429b5712ec01f865d1cc24c04205838523621cd47ad8139023204f427284ab0205337e5d986d70d7e00cc32381d3297e373c2bf82ad28ea303c33386d705263d9c2fc8c2119be0c8441b896f0816118c39a834309fa16cc08c8af526cd337e2fc86670a661c6c34b802703862194431919b1de61da45738739171e3f7c0d4941e97671b5c35f8033052625fc41989cd13b6102ca27873509fa04642728af517664d9c97594bf0b66219c4aa8d6718ad2ece4bf90a1127a02b40ba899108c62ce41c384a707091cd666f950f09c51b5e14985d722061cd434643f98dae1eca019c03307f22ecc19a8c6d135e201c9724bb387f236ac4d389b11352265401993b3176626128dcc36d066643f26d5c3f91b5600ca801cb4f0cf53c868018bd69b5726c45da89af1b5638944d54e479c8e21426d5cbb5135e26c44d485f9001a36ac2adc5b319a114d64e3944d179d0fe62ad80330a6a0fe435b83350d5a4fcc35585050c4a097c6368f211336240c4658357133226844a38c3b12b93c8693692331e4227248dc89cc9e4348dc16d82d9276a4bfc79091d720d224e2790c9671e42)))) (q (q (q (ReplayFast.packedGroup 6 0x5302a76c44b0fad528619e833b063650ec895876318f252845965443a8864a0254fca9f2885538e2948596991b48c44e689db12fe25544b589d3153e323494954e193b627144bf89552282274aa6ec3ff086553664e7898112da255ca50c30104f206f44274055939a276c4bf896b00aa2554a2782af0eee06f451e85650c7e1c6aa39c00b0dbe45ec4125443a04e25e29fcc97312b252644955371a6e2272218cd00b06314f2e0de85f90e354eb6106826ca737269c4c489bf12c62e444a65381a73627025cac6670d322e5470a4ecf92f2250c4bd8ecf12b14dbe4d789a1138a26444aa893d08d243c28edc66723b54d8e11f81b0a6c3031c49552db85b24b6a9aac2171eb616ba983c76500e94bc69e5868aa57f363c2a7842700c546e69d6895e9f1f3e3c4ea517580c2109c50f4eb78cce3ada822d4e313513f2e9b9832129b93c8ea6e89789b1f155411f854e953f4bf454f4d2192da53844b24bb1855e400a154c9af139a264449e8955055225aa57ac079118b01fc040942084a70b7470d403ba4da4da2019c0330076140474a803300762bd45d78bb1118a53b47919045246648dc9b0926d04a645d425d80d715520ecc2278dd10636363c0128d211f96240c61d89469f973f2c8e794729e4700cc01d8bb1175e3c8c25d865501ae4fd42278aa8a2eb140498384af07660f2c05e93550636363e8dc917512f227346c789c8a37325c44ce8d8f134145d68ba845712de26341578f0aa2eb2644a6289d2a08b020c280947501ae4fe25d8c0330076140457a8baf288623143c3833b29e63744936923326c217bc13292f320f213f4212948b0766158c4028c8b10424a8482294d913412ebe0408a3729ea502a57ac5010d66313c9f286ad0dba326452d844b29152316019803b0a0252dca218583175e2ec44628af529ea1e1a462c03300761404a5b94430b06231257ad0d305e62bd2791c501260e12bc1e5802c976352dca7988c4975f00cc01d8501296e15fca3a9479007a2ebc5d8808303a246ac32c93f50896113ca454bb18a021e1c19d8dd10d5a309412f9174975f0204a7a8f229433017c02e85ec816f4e0456e4095939a25544b581bd143100ee04a80b7007648c495f8ff910ca219c4348c8b1ace297496092f124392e9625d84ac9703228446f8917142123d644c88d7121e2842462c735035a15449808a1e8e6b10c42f5460380620d6e01684b4852720fc3f088190fca2ebc3f9403b816e00ec0199303052613fc2818ba4852700ec05b94a0807702dc01d80330526180c27f8503118a1cd4198835b0016196c5514735806602dc14986030a0600ec46282db01ae02545d893010cb612c47308771243646c439a82191701231601980b70526180c28184ff012a00fc01d88f5118a0c6c1988c7922564724596800b0ec6199c42f81bd21ea1c6a462c033016e0a4c301850309fe00ec88280951762231410c807b05f2102c26c8734918b18a400588c5154619541b24bb189fe0a4c76a835b256a08649b38735170341e47ad48f589762e6c92e8e61260212ac438460380664dbca2140b7806600ec35c8e1d012a1a141998bb528c6035c19880b7076612d427f921b27de44ac8e48b2d27f61d8c7678824816f00ec04a86850636518c05b899b134623d44ce40b780760254342831b176216cc5da946319be4bf430192f3170223d44c64095806600ec8dc82d906ae02549b19231016e4afc7fc8e1b0afe219425d84a70ed200f4a6d819503565414a7e94faaa0b486c1989504a9fb53f43f35505a436375c14083a304124414031826102320be2a7ec81922de2092a7dc96b127a52761598c94a6c700cc01d850309fe46e41ab949d174b2e9410c9363081628142d885b30bde53ec4e78cd1139953eea6c8cd1138e1484a2e54d9938a2644290916aa93b00cc01d82d92372386c2bf84bb052600f488294db0356018c08c835b0662086417c435b8a0613fc90d91c918f2530c1d4866708c643d4a824095806600ec8dc949d016e00cc16c94432372392470d857f097600f4a6c833106b60252a6cc0330b06532406b8af9096a1394018811906fe13f4218854ea993020403f811b00f20fd410d842524815276019803b23725274a50c03319ce510ca7591b126c55276019803b2372510c149936f89fa04642728af9081600b28dcc2d90d722ec41878b671c3a28749b7828323711a1635c868516cd01564e6897f12aa01544b5549b92de24ac4a18baf12ed52460d28c4a84a726844e28991072e094aa45d2bd09c94dae5738f489f9724b449c8fcb12694d0e9a1936aa8f702b40774a69860229a2a3cc4ad095e1dc4423547585ba2e6aa22c971125e0ae44ae543da1aa25eaa0fcc070a394fce60891aa8daf25bc8b7897a80771b5c01d92bf25d6219c6b393f312f225fc4b78dad12f54fce95f923125d6218c4348ae714ba2e3c9664d7189ca35c427052b38862287a91cc9d312fe40d44aa40b7a60648cc946936125664bf4a4d403b8dae02dc01d8cdf00664bf497984bb075a2194431886918a2322c52e9238a69316d4a628c5712894bce919949ca4734bf491992e324724d2c86a92f3125e42340ba88b0a5e719b474e90c91f7a5282971c977138224d44c4817508c622c266fccdf134548e6a488970a46f13e44ae50d5a8323b3428f4bb3a5fa) (ReplayFast.packedGroup 6 0x48e691c89c4976f49b4431939f15ce0e5c5db896ea9c306944a24bef97de2652a67d4cf133147b681191ec9ba7276c6e9896aa8d317cc4c650e99e4e271a6e9c97f0642538237cc6f909c13186a8d897695fb27544e3852329c9099e29185f328d102e605c82f504cd0cfe0418081067d0bd6874807c84cf02e41798033017254a417a951909ca1384212840f0706099c6e942f5806615e463080b92a56046c17a8afd232253ac502552b806615e463084e5081601e457ec60315f954a605c80332a3e2bd45ff811b006613941c19376aa3f545c35e8a5b0ae1318605c8c61006554661358626a8d319b4a34546d8be63afaa34c595265e330a630d46905e6138427284ef18c24ddc1c18dd304d6099e133857698c30bc4a318c611df601e485854699b7234ec17984ef09ca31841c18bfea72703640c281669b7300bc01885749a77137c270811b2a2e0e0c01842038df20be205cc033040602e404083d115db12b425a84bb01ad0d86a8f89c0817300cc05c9523040651b42bc9519238213846dc8bfe840700cc05c952315da080c1b094691a7537969189393251934ee019937719ce2fa61e689ec86c3020c2c1857906c21cd42a7842d04362fa21b0c6151d560f3445e42039a7600cc05c952315da160c39a952724da4ddca64800b040615f4946921f2872379456e4203a4da2ffc1d9928d2136487ca1c8c4d10a2080c55891d48407215c62881b104060d84811839724d5080e16c81cb0502080aa93c5790a9e2ffc1bf93769a772bb401980b92a462bd46dc94eb1a7536e62bc8db91eb6046483c85a509c9548e3428f4b8d722bba576c03315da3d2aa90c9c5105625529c9d21f287249b417d867b1bcb21441b08ab123aa0e5c6f251d59872263284dd1d513393d2e05c803309be138408d8f4b256e426c9bb51d5935647544e9509ba0ce35cc1c18bff1c0e15e40d785e527253d2e270811b0172419c0199191005e00c42ba857915f902e60198f4b0172548484d94eb19ce549c4299522aa4f00cc05c909b1e9651b6673952129d651b4a91c58326ee47041c2842509fa41e4926821aa8db2bd4877945d8016180a84dc033017254847a5946d07f24ddca8c91c1213651745ff552189c254668e092bc8e8752cc3a154939332269c44c88d71d324e3290ad51309bd02e605c8033242a524c1e68030a9273d2ca36803328d2020c04093770b3e339c1c2546d806651a4041808109da0ec49bb940d079a167c0fc546990a60fe4a755215817200cc576caed20e64dda8f6cf2d131941ce04180810b3e137a800c9a31326255c49f90f1138d36e657a90ef17c3002c6dc40b99e9602e45f094eb200248c4936928d243e4e6456e50019e9600cc57a8d3ba1de002c57e4bff8aea15bc134862697c32f845ff83d297c302e47a5900124da1afc01991ed1ae6138402e90730236485450b800b1c0e00fc7728d3b17c251a2703c57d1c0d47b69bb8032a0033d2c0198af523222bf26dcc0311aef47b445e4afd917a185c9f794c3239246f463c93fb08d2199c6d040b99b720fe40198a1d26ee13bc2768f4b15fa440c05c8647007e0ec46bb945d076615b42b5838307ea139403f8215242a0604136823b0d121954081949b1a7628d4a3e8f6728da4004a4989a2a8db51b451a949b2a4240d4a91545d943a0fe41c284db1496374e31392949aef36e41fc8033143a4ddc7a58afd035e13b48818dd31dca0fd41d982151aee15c42f7825f2562090c2d9945c9aef085412d82430b6654646bb89a32a4b17cc4ce4d779aee17cca2fc9c70a46517a6bbc98d13820e5c6bb8d54aa334ac4a2ed45d12e626044a1897712f611a4336882aa8bb4ac4a35952508d22e2ca9389d50a4651726dcd17d15fa3d2c01f80331b721384a8c8a4d0caa046490a865701721a3408385b31a7734eca4d90010be6268aa4dc97b11c24e02800c5f328c934ee958949b11c24e04a32866d28d654942348b8d1a76400443243f989da440c50e84ef13ea085c1fc551b934e271c5c589629a77269c4e389631a7624d2a8cc4df09c254649bb517d994629342ef868c95fb00cc2be8f4b2a3613bc27683b129fa318457e8dd3943a0e0c26d856f1496189a57ec0330afa074c1fa838503960ecc2b885ef15fa25c4589c97712f6148c5894afdaa425494a938afd134642346e991c295fb2bf4291948f28ba2614336917c95fb26ac4508afcaa4f2264a91552592ba256c4b389630a4645aaa90d52114692e2e5c591c2aa430abca908a8f2a4616d44ce89ab15fb237c4ea898d1d9a470c57e8864aa4726644d389c711ae27048e1866d1d3154863b58765173a2e14a8e85b5133a547e6aa898caa3b26647cf89a698c327d4630551b8afa522c26f84e12a330e0c08d95178aea30942b7548b8afa53f27a5c0330af23d2c30191c10aea15bca458ee50396112c20586269e9700cc2bc8f4b0d7e545c041950f00662a3426094bf0399545e7a586bf2a1300cc2bc8a8d098252fca848ed4aa0b46449534f4b806615e47a5950f010654140e655138896111c2b7550f8ae2113c2ba55059b56138426f811908124a8c95f4f4b806615e4a828f4b006615e450e8d8f2a134a7477254878bae52a4a43854eaa0b00cc2bc8dab1e9753f46b985e31e9553f61e9802f0ae953ee410885718ae1b8c4a854c1a966)) (q (ReplayFast.packedGroup 6 0x4dc93c8fa500f6375c2f292990a8607fc8f883850cb61374100901705f1150e6e9926d246600f432f8205055a06540d8901700ba0be405a84d9092e0e1c2a187f7100229d43b78e2306020a526ebc57f074a363c6eb4fa59f4a01ec75383a509ba135c24b8e0da21a0be26e9c4e90d16002488a4c6d92f238344b941378d6e374c09b912d21fe002c6088c6d006243e287fc505168131b635b8137225a31b46e9800b117a002c63c88250b6e19a42f78e6f29853fa659184631fd1426e84d84631b89426e2db92fb135625445b9893899c717940ff4137826e141474a41379ba61adc09b8e9b1942002c3b18c792212003467187e11c924fec9fe85212986118c8f08e679b9a2a6a671d12b0a76447c0059109001a031c15e81bd054e1ddc3bc8a3d0eb2338a6f2cb73077a190c5f84ce3a25614ec88f800b2212003406386b7066a1aaca6185ef1a1504de6e9853b19c60b646cc84b7026e002c88f8763225646f4a619277104904de16c86b7066e4b6c14086ad06d604dc7334ce39ba614ec35b8ce3066e01ec35686ab0a0217bc12f83d91bca31b47d283a51da93e9693c9233253249b47d2894f20fb25444a281d912913e967d28fd7196240cc90e4fa59f4a262a7ebcc93100a2c8c6584fa59392387e2318d41206618ca6f2c5851d4e4c0426b8497092243fc32d91f299c72cb4005911f0ec61894895882525261aac0de82bd19c52dce1de81bd057a031c5b98bf29ba71adc28391309b37185c89b4cd38c2a500a5d2c3d32a2d0ea65328ed5035a01841d44b87aa260e0ca8b4a57879e2e9465e48e5a7f225c2441c5b30a9e49b237cc6170b61080e01980b90406141c19e86dd1d2a37b4359811b067a141c03f84e10df2160c6f44203840602e401986b7066a31b474a911922aa423c282882518f21b8c441885a840702e4472850101ba00cc101857d007e15e42828a57067653cc88c86b30caa195c92e936f29362e1c4b88947130626648ec892e970f49b466992811fae2e1a669ce1f10ae31443b494cf170f23c4a7091ec94af002c60893ef0dbe4feca618b2d0062118c87c88250b6a23c481988b4840702e447285050066080c3598a1797c20cec88c42038172239428080dd0a0a00cc5f0861f067601ec2b786ab070615c4a8c81cb007e080c50b8a568407080c2714a178232285c57e9063170d239647280330af200cc05c8c6119a6002c36c93ef27f6530c2f786131b132094673c523291d334e05c80330c3a01f45f48c4f19cd318619d8e2e803325fc4aa801913212e1e32c810095fb046450b81810205295e2608d9491cb02e401985c59b720d84a8f8e2f00150d8630e83cd0add07ae472865e817302e452b816515fa00cc1b095230a0607ac2bc92871b1107ae05c836114ae059457e815902c6140c0198b871b12102c7c581eb06fe15542a78ed51eb6014416c907906c6168c2e241ebaa4615d4772838505b20e8c70d910509fa13041b1813d03d604025c3c0b914ae140c1b08afd00660594a91815902c6020463083b307a60e0c7c58583289616a42f78d9b170d318652b8afd2a6201e2607c66719a61a525c3c03f181e31844d089af26de2e1c16d91a29b370d5c6078c61138a264459a8d5498c3199c34a886510c62e2457393bf2a39303e4d889db132641f44e34afd80660d8405c8a5702ca548c0ac807f15fa15f42bc8de500364a2c117821a95fb02e452b8503006605949bb83612a4602045ff83b307063e2c2c187352a4e49b457e921f213650e42f98d9a94af00cc05c8361181e518c52b85791ba6318436c91c918f2530c2f793fd149139be231834298c3374c2be9262981f0d8405c8033181e548c19892b713ca113494a84a8981f00cc60785790bca07fc1b080b926ee2fa40058c6123821452630c331249a0e1426e83ff2481303e0198a5701712ede9db897e9613257c8dc849c94af54b4254c44d08a215ba1b0c0330952539405c8a5700fe140c08d816500f22c243138bb7252a15f42bc83b307063e2c2769103003608341b089a328be2752584c3f916112ede25480b929ca295c281803300f201fc3138bff0ae20ecc1c181cd1f1636ac2769103003608341b089b11e8a353c4c94361976e190433689ab06c23e9424e4bb7a69a524c43288631b221bbc1b085f314c10d861b0899c94af00cc05c952d14ae4f9428a8655181d295e01980b92a5a4ddc95b8515238245349268a5714960be450e8bb72205295e01984d909ba295c1c2842f1cdd2ede1ff84e2895300cca7284a90afa15e45db8dd318c201e4943c40b1f1653ac2d481ff0ad621c26e9c61729e1318636f86d9239231e459685ef0cce4ff48674bb7806612a42bc857d1ba648c4a8d9287250249b44f7897113022edc9a644a9a9ca02e401986bf095254b428195088953539405c80332a5a54ac01980b91b72102c7c594eb0b5217bc35f865d0cbe140c25495310766130416e92ab08d2127463087d517122aec432847f266e5102a98c40b10e24c147c5552f8cf6171c940552d8a2a4704a8b552ba9ca02e40198bff2a564704288552ba46200cca7280b9256e140c57e934d10c62b9c9368add243d54a612f825b0ae1546e42b885118a22ac49a689a313aa271c4788992aa3309841328570a9cb00cc05c844d08a215bc0419294a73f26c44b68e53127d) (ReplayFast.packedGroup 6 0xbe01d8c61026e15f48d5802f18b20d842758d3a98b3171419e8bd382364e4a492c3011249288601d8559026e12f48538663274a49b401f8a2127fe1ac42f792390c1a3bc45d8c97b1286148c3348c2e8c1b53ec628860d10f5288687b915090f74a84319863524e235047d7460b989225122a1c2c3124d11062828507001500ee2a186b3026e00ec4bf860b0882140425b9025076627344e985f1132251e42318cb91916208431990bd24da094c4aa44418a861acc01d84410c1753cc659927718f111062a186b30076264423189cd135e0ef409b897f25be41644e9880b191616e42dd85290be229744109055031342f4a0f403b8076140453585430d662ebc43d9025076612dc09b94790ee206241298e61074a4c548178dd1014203cc2f7860b12de11044bd460b8c1627244b285b71441182e1808d61052e400c3b5863f17a506268128189205e0284305487ba9e649dc6a3460ba4da182c4bc896f12f6118c33485f10685182e30589c912ca19a43f9c3011761182e305830119f60abc5a7460b92b6259c231830123ad06261bf8f1a807700ec2a18137031253cca88860b10f632cc93b81d12256530c90f83bd0602118c3f9857f10ee46ac88f865923e20e1c8a783e0900f2e1473547f3996653cc93b800b08c621ec1de81372a2244ac157921f01ba2cb413c88070fe612f487b91510206195c0508ed5052e0e1c7b94189807604dc63681891392262c9b885b708c621646b386cb10ee421449b46cb916a253a0c4c03b026e31b471d86cb10ee06242db89ab131a24e41de909a8313062486a89848313062486a898c83130abc18086690a5217c48bd81d9213e1fe442b888911fe24b40518769191e2e24063829517ca406c0c4891d1cd5304e5fe8bda8d9738ec09b8c6d055e0c0401f8c59097a38842db85cf1142237c48b89ab131a25441de8279037a213c18e831f18262fcc3658d090bf61bf4692905b191e3f82609c805101a2cac6c586e1052e0a9c60980a12171388683e8279163226ac4c68c17077a208440f8c8b15ce34244f74c599c7631642db89ab131a3b348f6893920a6254262cce3b20fa2c644d5898d1d9a47b48298938963319a497a4a21855e0c043319301163123864b18ebf0be2259a311cc51220100ee2a18137007631b4a8686a50d464f0ca1d403b8a861acc09b88e1097a00eca798cb321ee4a1c2a186b311c204dc01d8301097a037c2c2866323e60ab431189bf0842253c18d8a208c470c0409b8c591c42171c3118d9312893886a7c9271129a434c0de831b109d188e23183bd0a42171c3118be7117623cc710528785ba454490f92778a0a18649e1521f801600aa87bc181026a399e09c849299670204a7a46238a422fcc0d29436807712f49368301007627244b289bf0cd20abc311403b9c760abc18085e524da12f401d82dd0cc607fc58cc495014224965a78cfa807749b462c803b1b2625140ec89508c47188c659909e91c323840e98925163224dc4d489650842530493b4b19a9e64a1ca598e67125a26140ba80c716320c6c86995069ccf4a1ca59846321ee23bc45b8931126a0ef429085c71cce38862fd85fd2102171c290846302da05cc37e86e9006e0fa43d887af1b222c8c4fe882123a244d471050f788c605d490f90f7134d487e0ba80c72556171ca7c921f21a54aae0ba929988c64202943c92912b6258c0ba846321ef171c8404925826e249449b898b02ea371457393709b8b118c3f5851c924b150c359926d1c7652cc18090d51112231c47f892d130a26344c48175018e19a42f88b19213e43dc4928dc5063e02ac22d9116a1ab0c0423191d7127243544d551d78cd217c46e250d5877a076484dd0d519f239aa71dc95b1c76257a470c8e1213647cc8eb89371352108493bc175018e487e18d8b18a3af475c90f8927129225344a28175018e14842e38b1917ce0c6c6f5521f84f2487c40388c711fe30ec4c4521f91de22dc61d8934900f06f401a81df0e8e1d3c4fe8a8b0546378c18d8806a3e7256c4b1894108c6171c81c88211169475ea7985050a0e53e489591bd223e530c8eb8b2ca137150c3598137246649b418093692136253c9279370a1370c0447091ed1b2619a42f8909b128947b649c8967135626345b98950a3af14845b950538c86414a8a6d3f3184a475a71dd2fb03b2259a318c85715ce2e243188e6a98db25ec2db8c6c8a87453488a8543026e1b74a7991ed0d5a1aac869950d084214042f7911f298605d48de84631ff638ea8f6c54329e61b748a69115026e0c6c8f686a90bde18648958763223e530c0058787001a031c72987770ef228f43ac8d0aa3db1404282943b22561d8c88f91bd298605d41de84631cd6478667c851ca29b150c09b86dd29e6453435686ab21a6543421085010bde2cb440382792986468e1de846328cd45362a193e5026e453435486192941453628294a0a2633f4c2d845438a86141435694ed0d51445625e8c7a98db31b44bd4dd7999a42f22a1c1370a86189435486ab27ea141c00591bd104a375c25e8c7b1f4a52826ebd12b0ec6002c88f80c7183a206258cc2a516322c3a2a1cda704d61ab42808dd70a853e9600493a49baf12f432e8c7b07b21614980849109ae3a9c03d454380fe17bc1358c2504be0994356850107b200f46e986ad0a02))) (q (q (ReplayFast.packedGroup 6 0x275a4f3c64910762b9c33b854b993a264201dc5b5173d006600c803a83cf2fa40054057870a138c2b682f704d900ee01d800900ae31840f3857b0a96412427384e91956187491e860d80120e9400586dd067a046c36182e9248208d42ab454b98c2002495384df09c2125c24889e7149a046c08c82f3016a002c20786d90d5a03fc07d87df00c21b0c704836283cf015c01d81e703fe3f4c61f85e483cf00ec004858900ae31840f3854b09d232ac2f7861d144235c408d860c8a97002402b8c6109be13841f6811b0fbe32ac2f7861d0a9620920f3c05718c200245f483f500160ffc36e833d0236138493f84e90d8644141418b4e80af00ec00485050a0e079c2bd80571fba1104a6186d91cea1f7c41284630bde31e42db904080af079c004803b0af6111430f833b223201ec02b83a5092e124405084c301fe02cc07d8c450d8609fc03181ad07fe155c1c285b318260ecc4c789ad20f6275a13fc30b04fe0d8a609c5b3182613741ff8a592481304e8ff884314ba3a7473a883b165620e45c288411ace2c5c1c284e3076615b417b826d04de09fc0318415182e2a3c4c888c7130a26344a28669093a0a640cb81a11b6a304a622caf30d1a45147aa41e78a0a00ec004858903ce4a740ff8e63262e11020f3c0090a0e14140f38bb19fba297e64e94c283cf01ec004833b2232015c01d85890396187c0e9844506de4c5c1d9838309c604640f3912f274a3d5426182f70b66037c136826f04fa17a420a86fb0c9227744208d671762297c81f89889763305c4b74a5f8c92210c52e8e9d10762cac5478841173a359c591847b24160bfc52f8c171319297e6fe85c10de21ba43cf80371d3e0e6a37dc98f13a2270c4be8463182e20844138c511b2229742e085c5a83e0fa20f3c5e50d8610cc882828103ce018a02bd04909ce13a426c821524821b0a01dc03b17a6015c1b0cc611e363f4c1b040578b8a00ee01d813700ad152e9fd8d8d18f2297c37d8648826f153c6c78f4d1ae636e202bc03b18c2002402b84e928624e9427087cf09be1ad4261811b01fe03f42cf951320a24fec36f93f31966209202bc03b001204dc655861d0bde49b4630854b09c2046ca61800b1b1a015c622454b866a00ec0048cab0c3a318482484e70616152c08d92411ae2139411783831dca2d3e5a784c323e12d3e0bd8d82944349b44c789d113ae19a4737454b8016152a306d33f18f104de0048cab0c3a318436186dd2256002c6c693fb18f21b7c641904d104900ee09b803a8b7b27444e185bd13ad04de28385051b1e155409b9517035a110453181a3839647ea01dc03b034633140d1833524da00242838505092e124426180ff01f618347ee84412986414423185ef00ae4102306c07b170e54a427182ed06c5068e19a85052092139c26c9241042a1104a7e403b8012068c9d287cf098603fc01d41a38012141428386c31442187c22086df18f20c04736403b8012130c01d84e90a0a141c004849701fa068c51086a7229a338a0d1c4450d424144122807b170e15c47aa81cb0b66068c4be897712f6250c0d28c3485a3270c4c492071299068e4928ad70a460b4430682770a4646040d18821186a305c4c74ad793a2285e64e898c924b270c45ecc9d13110b461688017002a45fc45242d185a218364a9843b993a2512168c27923021fb44108e9d0a2e146462b8c17087611840b68173118e284201dc5050a0e1b0c9368a210bde187c7ee84410dbe487c9f982d10fc10026004803b0a0240941e791088013002401d80198c2653cc93b88bd08825082004c019001104de28285071749006601d8579296e36e41d28d8f0a9e3b548248877092e402c05a4009826e3f4c00c803b001218346308f1b06c30d841fa460d803204dc004803b0b8b141428385c48013195c0ff80090bc9171694e9516826f00ec00c82ad026e249463085c5274a49b450b82dd18b2073432b860d12fe26444aa89d3138a4dec23188b50a463b8c40f460d8c1a2ec44bb460d95ae183250bc92523e2171601d80190cb2196c36e85c4924b00ec00c82ad026e285c9d28491092a49b405091f105ba2d3c67187fb124a20ca671d1550d564de43f24cb3a5921f82492c505124a50ea5a7c4d924da141c2828019055a00ec32b86a50d424144a8c82f905f62d3c33e899113a627149bd8c490a463b8c3f54a178a0e141401d86590cb6285a510cda720a1006601d8019144215e45e9c3a51b71288600c8fd3007632cc2448f8b097a00f409b92a713e62f4c94e8a209967198433186b319c5288601d81371966187c19d807b22aa19542b7460b983225ba017c1751269006601d8137003215e44168d8f0cbe12f476a9049261e1a8401e91fb13ce141c0e593f28033288401791f1026e00ec01e85050a0e2f4c01d81af0a0e04dc659861f0676446403d86b30caa2e1c2b795192a520ecc00c8f8d092d00662f2926d2092090c17d80190cfa215c42d8c5114ba50f46848d410c15342662489889967141c28293fb223e1b7c59691d929852f4e2be865f0d424fcc0e58e50805f288401e802f007604dc9878bd318b1288601d8137097a288485388c90a0e00fc831915097a71acc2f2805d035e4c2c9368c610d6217bc30e923917a6183436f4c598076318409b90ff0dba1aa49fd800b0dbe2cb42f790351049) (ReplayFast.packedGroup 6 0x28c60b58fa8944321cc533906493ef10f483247879f0a3832328c41d0a2d02664e985231389003636186aa8013003404c800929e649dc1dad4f51b190ebe7e884e08033118c11390bb0a421944781856304922f6c1dd8d24801b27dc1da8099003200248a583af15ea49dc3b1800b2256530c15a8cab0f0e003432685ef077a389c41c43af89d2177c1d749f7a9e60262423c52b18e51fee35a8e9a876b002404c83b529e63f72301c463077a1ebc5ce8a75170a389c3f78bd11f7e128c2fd851d0c8611d40a381750ace290406843b58132141c28294f314bd06264df89891536269a09bc3bd018e2fc41da8d0b0c8611d42fd856714620c7c51d40998032002404c898f13a2272c09b916f13ad04de04c81370032002427484e11442137c4be877113ee263c4e589d10be2118c29489ad18260ef45bc85bb0b7241544058c8b14ba20840c440fb8506393204cc7fb001203ec274809909ce4124275813700320cd41858dd1175e17bc42385ef173e180c1d2940d1b1e1e1c2c38649035620ec420926f15ce359c2d98b90908f26444e984630c9200ec4208843138a359c52e90bb0c66147c301826f0b6605a41d291a506c51fee07d84e9013204dc00c80090d8632ac5d786ad1932296c988844b096a12e442340998012006407d9049013213a419a87fa973f49b4324883b10822b9c6b38b918cee19a495047fb86160d049968b9124e62e7c3fd8d8e973f0ad4326884314ba20e44fe883b0682161c1418b9f22da3b34a0d851f05ae37e25cfc2b50c9a21045ce93971086297441c8b85147a20ec57386e31392237c4d5898d1ec236046994b91a46649b4324883b108220e44218ae7147a2e1452e92df172219dc33e934b0c8219a418389ab131a27047668d2f15060ef45f893ed0a3e033c4884b91939231344df47e7935626346a289c08133002407d84e9003211ec36187e706360cec19e821513ba2e44996864d004e20ec4208839108a2b9c5958a3d13fa1b8496f936d26e20c0458792ff28e6071414b883d024e05b404c84351dfd1f9e09b86ac81fb00fc08040fb803204dc26f877109c227dc00c80fd01f604dc26f84e10236167c3f34b91a65a2916326883913fa447213fcaf300c61a3411e855081fb04dc07d84e109be046c2cf87de81f7006409b84df0ee213844fb813701fa137c0418a13003228842708337092e12447c280ff01f609fc6b987e694431ad4a1849f79d0a12d425c901c91c30cec35840fd801203f4361813708830cec35640fd8106025c09b84df1426138400c80090f9e4e9409780b5097203fc07e8441188a01ea220c33b00fe020c91985810c9221046b38a3d1c460b1c4fb86b10bde45344708653273616d422049f7931627244df85b5186a118c81f86cb032a27da4fccc9d1315279e3248a451a29206671389f8888327244d5898d1722254210acc6d12fd04de00c85010a0a0f6409b821509ae3a9c27487e6842b04dc2808019088208543fdc3a50fcf209400688190fce497c4194215826e00242208019042a1fec7ee4215892e14040048491098603f405980ff003214141ec8507067601ec10a838507fe4afc36180630b0e1aac0d5827d184a08023fdc5070a0a14045104441826e11142808019001211041c383a5104a003440c90610fcd110624b8491098602cc62287de826f002400c8501026e13a41b089e70c9221044218a3d14ba4b7c28b86691d990d864e889c30b6a304a09bc00900321104919850106c217bc3508137070e18349368c130c9220ec4208b231ace14f491092a1137e2abc4c4460da09e1a2a09bc009003211041b085050c4a17bc28083d9026e49b46098649107621045738d67147a4a8496f866913de085463644418a0e141428087fb067618347ee43618012006491985010d560d841c3844124da304c324883b10822c8c51e924488831aac1b0920d02320e1c00480190a021f7c87682f708820e842d985e9047609b40d98b9f1827263c4d689d103b2272a5cfd2330c9220ec4208b23147a14f44df8a0b13810d8600480190a02141c28283611fba2886220860d8ec646f4a618649077a209441c85f11c4d0d8600481370d86140400c850507b2085603d838509ba0ffc92082152216018a09bc0190a0214141ec80090f9e4e9426187df016611041c284dd07fe292c0314019803204dc309850118c24f0c51b86d8826f0d8400c8a210c3a187c28091c10c0612d41d283f507fe002c06a8137261e15ec62c84e90c19288600c8501001232ac2748c5886c300645cf8501001231841b08c130bde187469d904909ce13a45108cb30dba0cf408d86c3220a49048e0822f096a15d405e815503660d8c156864d107227f4153896b1a5a259a659c61d03ce298c6bb4c138a0231840048a37195641442749214973f002465984e9003214045cf926d09ce32ac2f7861d0ad6288425a8d470dba0cf408d86490d86139441d884124820fb43778d67041a304c95085998c7e1662659c01918b3140427084df18c2046c2cf860290f7544c509854f20164afa329c87b0ca627444e18953206a25f243dc83b10822c8c6b3887a9827304c324898f1cde275a609c83b10822b9c6b38c12987f151c0ff4c138cee30644c84b9f8c3e38bc35483370d852d3e4e989051389293630f913693cf49b44f3898f1fb6)) (q (ReplayFast.packedGroup 6 0x1ab20cec4690c9220ec41c8abb170a2c047f38c6d150631cc48b89c1295a127c24e819d12cd31ce234864910722e1441d8abb160227f44208a3d1ace17c450593291fde31cc24f915312c60a7c90c4c738c9221046b38fef10762aec5918c350b6a16fc31a81d5044652b45064c6d9226272410a89be888b31645d88445139653cc4e885290be245dc4c748e1a52624044058fa91d8d1cde7c8950a888b2ec462c84690c9220e45c28fe710762aec580884314ba27f44208a3d001a23842f794f3048a127c24e8e9d088a1cdc4b38be51bce4c7239bc49918b219244218a5d176253cc41d8841147a2aec5808839170a3a741a08d67048a1cda222c6491086297474e883913fa25945f28649108629744e4883b15762c044208d67048a111262cc0091762266c4cf800929e6463c4ce4c2d933626742f8899f1196240c4cc8649186a16d44208839206a067c4f38d67147a27f49f34bb1801a3182283c27926f900360048203001914162bc9516801b141c282800d17611e863b1800927de1e2c43680210f422c262348649193a20ec42088391086356455d8a3d170a29747d5865118623c4c7cf8c5b1ed6146406783c3024e24440ce81c11d191e863b1878b10da008423482bb19062f3441d88411072210c55d8a3d170a29746298f13270a3e7c7b58fbd0e1e3eac32883c3033a3a341ce81c11db5067606683c30782033c51d8649108228f441d8abb08d21484740819d0bfa474a006d4f30019034601280d08a0315f46cd42d188d220ec41c8c65170a14b47cf94df1e250036004800d05a200cc35b912c85a30034280800916121e844e582d106c327444eb899f135a1b8c57383608f4314043d089ab001a192441d8ae705a2221a3d0cb09001a09143d08c2d01c30d0462c88df1392192441d883910862aec5c28a5d18623c4c7cf851901c20f0c0a391fc98b3192441d88411072210c51e8b8514ba3c4c7cf8e9d0df72aec5808ae708d21b8c4e686fb12d530b600682d18d6a0cdc18782d10d151e861a08009133a266c3d092dd1a5a26823d0c5f1133219242da8c35107621045918d67147a1b3c31a8a0b28b2088c0ea87a104f520661de8818982726ac6918886961300348978b0913a2275c2db86690cee2fbe42d8b8794ba31244c74b098c9200348978ad710762b9c3718afd908629749664aa593ae14a43348b8f1e22215a526c9dd0c99003600482030019292e8198c1693ef3ea445a49259a8225da443c6e3135d1f9e7de846308ba42ec1dd8e288e6f11a47f38f9f093e388c99680cf088a1bee5419401141511167de898b08ba0ee422285bb121106761e080cf019a52c448e85cb033a30b226ecfc506a512fe2bd8a4c888b118c1dc926487630f041e18469055e40c40e18be50f362474a578f3086c317c4234852918460f041e1891b114a1f544028f132746282a130c19529b506264bc8a0b07860f0467840cb8c92210c52e8e9d10722e1441d8abb164648cc3488189133a228446f89ab1382272490794ad08d23e7c78991d107863a041e08bdb17021cdc0659029140d0626324884314ba3a7441c8b8513fa210451e8d6710762c8c0c482611132269c4df8f9f1e26282c1e183c127410986324884314ba210451e883b164616d436785c10b7e44941c882151352504c4b98cb900763ef422d8bdb0f4a0f1210acc35033e192441d8b230b6a44942df85c10d9e20e45c286ef157611a47f38f9f1e264f8ca56884b17b6032c3a987bb1e7608442fa82148313232c4ca89711332266c16385b5196230d489185f1033e4f9a02bc649254a210c52e8e9d0a2e3b3484689250312148c02b41898b6a249202bc64910822e7441d8abb124a32747bf8c2d110e2612006c2450a02002419d800d0bde1a8430f805705a2131c34592f105f6440c1b092330c924bcc20a883b1082210c5918b2b0dde2e7451e8a5d272e388c3f385650312158c16390cb154a17047de8bdb0ea61eec10885b5042b16644fb8dfc80af3c249898215265a49cc64192e5107620e42348ae7170a4dc48619268801b0cec35586c305a2015c006826085a3287426c8a4a84c31b0c13084e3267a0cec525850100f60ffc8818063275217a42d98555182606544ee864d1076210c5958a5d16120a62130c5010a0a0f64361800909ba0464176807b0d1a0e145798c6a80af14142808507001a293401f833b0d561b0c00484bf088a01ec2b78571170e4a740d984e301ba2bf473b8ed51eaa4e042d98057131e25f44e1895323b224ea02bce770c9220ec41c8b2313fa2e145f788e505a223c4a708c34801b0cec006844500ae07fc9d494dd00f507ee4ca898316f2266a02bc33b0d561a04004807b04c22bcc0fd858100c2292c11d83b109ba015a130c5b306760024280811909c60be41f68383041a09842bb8c130c9220ec41c884315761bbc5c28a5d24d21664a0986fb18622c26050906f02811bee4c181d9133507ee2d98501001212fc19d850715e6018c2c48581292a105421781d3070a037402b83b304de07ec0fe86fb24ba192442088391ace2e14584863d211a118c4c290691259313603f80832a3e37b2622ca6709c92ebe19e86b0973f3fac4794b9193a639644e64a67888e0e0c6b8415da81605743584a5fa1f625aa52dcd310be24ca22cdc175057243ca2ccc5990b35) (q (ReplayFast.packedGroup 6 0x163418d889b0606163c2fe8b81071a34c22c7d3291a61163600686ac83f7192441d8ae70dc607ec4b540f580ae1b0c00686a90bde2d0400480e10dba20c407a4057801a35f402b40cb9856370202bc05701962744004899f2852263a168c625175e3632065c0570012032c4ce89ab12ce505c4e4864d10722e1416883b187863e7a168c009133a193441c89fd139225ec33a8691098e0b44197c1c5063a0a8a168c46910722e1479489c9122e237c45089e90ce60b4210ad23318c907ee32488411ace17c47f7846910722e1451e8a832652282c41d8abb160207ea065c05701c20034065895f135219244208a3d14160714197843512e6504c4d48009132a19244208d67033a28f46f3883b16560aec467890711223c3c10a8f38865f18945d791bc842b1634324419d84ee16ec31a40cb80ae2774326883b108220e455d8a3d170a06742348b01019625e447d89590be24ca45058a8303f7290478940cb80ae2774006864d108228f441c89fd019606745c28cc510762aec2998d6701c21a440fd8435042a0cbc326883b15762114370889b1082359c7f78435160220e45c289fd147a2cac1d889650a524ca42c7834b0b7216ec79b94b08b1f19342c6c84314ba1c3a1d8c89b1fde2c042348f29223a1cdc1a590b70b72283c02789e90f4606fc5ba8fab295d0cbe234832f28120ec2197cfef12ca282c1288f13029e0cba1d8cfef160211a4794831d13d20d2c2dc8ea486973fbc58086350c6622bc88b4215801a038402b89dd0c9a20ec55d88411ace28f441c89fd170a032c299819d198a07ec21a8b01108a1b844218a5d165617bc2f885f7122625945f294ad0dfa2a7410a83b10d620c6c88e90b703923ea4865851f069618f21d8c90113ed08562c7858d20ad07ee58084690c4a2ebc895800b0ec61e2c55785f119724ca45058a83038a0ec20cec00903f5032e00489dd0c9a210451e8057098e30b40658979033a25646918976819700244ee864d10722e1466284c7175227f44208a3d1ace20ec55d8b2301c200345d88435042a296c7f780cb137e258c5578cb92652282c18e83b194820ec2065c9dd0c9a21046b3883b164616d4478863504e6032a52dc2550be231b210ac64d108a1b8441c89fd108228f49b68215137e296c4b142158c9a2114370936d184a01ac10a4bb18c4a2ebc234912b27f61d8c79485c10be252b45d84c2d933625c44ae8999185a348e2f88d0b838a474a02bc00d1afa015a678c5f71d453316014802521b6233a659c5bb04ea18d2639ca0718bf033424f48318db217bc4184c258c9a21143708c3520be20ec59185b5224a16fc9b68839170a21046b38abb08d2226c5d88a0f0bee3d744f44bb18b6a00ec870863495af00a40128c5f119d06260c4897a94bf05d4496459f94be01f202bc0e1001a015c19e82f309c21394276859f2729297e0049073260a079a02bc00d0d6218742f786ad01c2015c418811b00f2138427286cf070219fc341855704620be2418cd8d0dbe002ca618ba50c92118c2bd8841165a359c81d405780124a94418805711c3263c1cb89c29063267c4ce908d0076266207ad3ef0016530c6c493fa81c30024101800d01ea038441883371c5e1ac430d92ae906303840068cc484bf0ecc6aa40e1801203d44cf800d06761ac412f826518e625f463089cb29e6274447188a5048a25a494880e10ed61fbc7878a5f10621b3c18885e30486263c0d5846312a654044704a5f98c200244cf89cb29e6274429489c309f353144c740e1801a318407a896901c20cec358825f04ca272ca7989d118e626b4004899f1ace28f427c929312a620c436783110bc650aa222c96f1aaa25da0c4c96f11e225da07ac189001a0cec07094f3088a304c35686c31ba2097c041807f184a318456b8649108228f441d8ae70dc632e492b83b3155212b406b80f705ae03d41008363032a0bec52f46fb86ae2bfc4a34445801a062463094f319c6215c58b924a831311140c4800d18c231cc19d89dd0c9a21046b38a3d0df637442f7826504be13e403d86cf0622178c12181ab0b0e3b541c38d590c8610ec64987e792b242f44ad44f9867637442f78083001a53cc630807f2466158c1d98aa9095a035c27c8b130b0203dc07c8c93229a25449a48e568df7003463989dd01c23184222864d108629744208a3d1ace53cc4488907119e26ac4b985292826158c3f38984888b06240068c6118e60ceca7980e1135225e49e28dd10c9a17bc132825f1076210441c8b231656359c4fe89c9048a2594787844500f6262c23186330b661b3c85e8311048606ac4a746cf943a35ca222c8db122622744df8c350d9e170401d8f0310962f6c22d90b51f510626004800d18c231cca7980e1132a266c4ce925912e22e9c2f88841147a158c1d98aa9017a17c45d38841147a158c4218a5d107227f46b382c71196240c446895d054a260c18f83bb279e1cda070c00903122ec407089cb29e612641b040e183122ec4a798cb3088a1bec4bd94f3048a038237dc64910762b9c6718649108228f42f88cb908d2192441c8b851076210451e8d671fde1bec24f4ce3939a1b8c4e44cc5867646b2659c18929e6002462cc9a11a5a26720c4c00d1762111462c94f318e625e447d888512fa25ec3248841107228f45c28cb903123c4a639c33b0d6a) (ReplayFast.packedGroup 6 0xedc1dd89ea976318bc22c8565284e1bf25d7c9b3175311ac5b44b878a62319257ac57d0cbd103e1c19513081d2b5e1048207050606c2557cb4d1be5143e28780090a292aa621884f6954b272c50589d094cf19ac6234a63801234aa52dc48114a711ac23489a4944f072c140820893ef215c3e5920893e741144d849ed8012143c35748e1859a3102457ccf9093d209615b81bd14a6324a3ebcc0313611e8623589bc8dbb1f3455d8b9d0fd6507c1f546d9834a1fc445180a9015e3e82367c2dd214d19ce05c82dd05b226f44d1859f88d64bb22c7c1870492088c0e490c704f50efe0e487410e8a1b240388473077e12722c1c30104f234341a642d386020c8404282d3215e217227ec3211676323c16944f98d421a8c0b344a1805a12c21fcc3f913a200244ec8c39170e21a221dcf451e5226c20a3c149028e0a92210c5b324510fe61fc83fb87f64f344b343fb856a192c41c8843156229741fd44059b66190479443fb989247521fcc00925d10ed6624899286c3268ca2089c6860723844cf42d199062acc8e142c185f6482a0fdc23b04820da20fcc00b104903de2e68676801b187c35440098012080c00640e1a48e215a02bc38307a500360fc80e1001a015c07b83f9076903de02b81f9001a32ac07b861d255d03de0068cab01c20c0a02bc1f900ae038400681fb1afa274416082d10b06272c29485f101ee0fec202939481ef160c4e5858f095a2aa44be896909ca1f5c80e8dd101ee03e4a06898f187e540c4a982f59bae324a168c057001a03840fc81fb0012363416891c108422aa2160c1fb13a2270c2918009133e16d41608aa906c20bd42508d8c86c302f46be897d0012267c19e8a3702361b7406a85ef09ca138449d83ed0d060be45fa820d0e2a1bbc2cc42c183f627442918009133e0b0417ac4f913950b061e883cf1b1a046c6b841f9801207e41608057001a0bd419a8dd10896137c272811909fa10b4a0642f5801a07e416091ad001a0bd20fcc057001a0b041b0858f095a2aa405e80e10b064b74004859f01ee03e403e840513da27740fc8387187e19342f79503107227f49918d590c8627743268841147a359c3298565087606f4334cc9d12b5194e4bc898b217a253a2c7c44f088e1f5c6e8458387a248121b0c2c1001a0d842c18057001a163c2cfc009098a51e22c7c2c100ae160c00492370c9220e44fe858f0636167c55480bd2775167e00684470fad163e1608057001a160c0048649108228f42c08d7d246603846e885ef089e4bcc2b28aa9095a324c0d980f701f246ac32989510b6a25322c1c00d05820384250c0810b3d0b0602b80e1001a5174a7a805701c200342508dd105820c0e3128057001a03842508dd1001246b4181858289430cf4a2e42c1801a038402b8dd10c4a160c08d86ad09c219fc27292d91ae21b3c34182f90462155c1068a6715b2035405e83ed001217bc6be82c1094220ec42186ef163e37542cc85b512ee2fd449a45839a8e298c55444a1801a015c070800927de046c2728a6715b2108625680d509890ec655d8b2b29ce11fa1a8c5fd1a1503d60de81de80af015c070800d001203d40fd8421076907ee1b083b11b1903d602b80e1001a00240fd80f506a2108630c840913e613942c18119144d03d60fd8057001a03d41fcc619195503d61fc833d001a038402b80f52256002c3d043f983f6003402b8af50012038407a842121a61ac49f7912b001617bc43680210c92210451e93291bce0fe429982b50b1d0fe600493ef18f253e4290920e83f7015c070800d06c207ec8de83b1867a0ec21b0c61906c21aa20fdc00d00ae12840fd945b0d460ec61fc917c83f7015c25086190bde07ec3248ad71076210441c8a3d170a003433a80e101ea162c34884c70cd22bd49948abb160211a4895800b27f60ec4794878b0a42474c0e28a3b13d219cc864466995ea1d8a250c00d175e015c0fd80e10c9220ec55d8b0110722e144fe884315ae11a46be86b10d520c6c25083610dbe44ac00583b10f1634c41e094a289432ebc07a876306c310244f98ca30cfe49420fdc0e1001a00240fd861915ea4fba0fdc00d01c200245d786b10d524fbc20489f309ca19fca7440f59bda184c19e86a909421b6202bc1fb00ae002407a8361139503d602b800d01ea0cd40fd89d713a219a44d68009133e11a447188a506820384358922f0bde18742db86e31b1a215c42d81430f9629745eb94091ebe359478a85310a46281c39581770a2e118c5f6458da4b6274a0fdc0571826002402b80f50b1a31640fd83410c9220ec41c8843115e2aec5738b8514ba19a43818ce3198a3a745848966915f11a441d883910862aec5738b8514ba1c0c61886e319c638dc7ef8677198a3a740548967056a17344f190d90de107ee4e981fb1399226e51e8c92910f148c777458d8b1a003407a805719561874006833501c20024181800b267d163602b858d01e920c66398bda8b1f193441d8abb1086297479b8c530a2e22bc2318e8c8b1b002400680e1066a32ac30e8c790607046c2708583299103d600480f50606267c02b897d13962a944e8430380ae192441d8ae70606221c4d543038012015c32488450dc2210c52e8839170a27f44208a3d10762b9c55d80f50d8631646718ad7160207ec48b89d312f6259ca0b83b10e1e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1415089589b1b10bc2484d47872e24b269fc5f90d3934ce49c89b71bfa259a63ccfbd0a2e1c3c26784cb087204541bc87230f5231241e34c11926e30a44c546218922124c2178620817313a405c4be198922db45164bcb8b8e37ca40dc81b1e6a3c125d8c9890b6a26325aecdff13311e0614c8295025608b43c04b2d8c7e36c429f917f053204ac1168bca921b194423f486d80c206b2411c671104520fe2eb8f9a906720e44fe81bd057e210451e8565054e0a8c0a7852b0ad206dc5c2874d1a66031c066891d140e3f947d947e584760a1a3f0c66d0d291e2e79989110a311dee2358ac28eeb530c0058c9d1b191d8e2bd85748dbf06f438d46c7877a3c2a149c77b0ad107e675c8e78805711c43378d3e8017002ca614021834a3b8a005c021237a002c3b1802b0eea4722015c00b0ec6118c01091bd0012243481b8b8916b9002e00580210056522c3f040318fde3122015c03100564722018c021237a002c01885050fca304400490f9121a07e42388f108057002c015883f21ea42245e78f088057002c01885050fca118c01080912379008600580312212351c25d802b004214142be82928043351c01586552256002ca6184bb223e442441f87630066243423580210fc215fc3f28397177e11fc2d993fd0fa220cc3b7868905f60a82010cd470016442441f8033121a11ac89587630976447ca61878b10da008401a82bd037a02b4a5a8ac30d8e1f1c3e6819714ea27f43a68b9d0546077c7d98bb080573c548958d470976447ca61800b221220fc5f0876300662434235802b165a0af42b086df21ba31e43358da127f6466ca4691c921ea1a52015cd470016442441f8be1006624342358f15225612ec88f802b29b60654a444f159a8e002ca6184630976447c884883f0cb63c5436f817517c200cc486851f1e631fb478dc7cb29693c566a3865b0976002c88482d907520a4a643c46b190e2e8a6f2c1bd0562031c4748de49e2319c44154f098fbe20ca77fc05d042e3bea6a3c00b0062351c2584ef18922135c1c24ee1a38e53ba76dc6bf0cc13a0e1de8e8316953b2635f8c7a9d7f12542168da29bf337e44d74ea59b4e2f744dd426392de24b45dd80090d66261c4c894b50cd62d345c7418992de062425d892d177600241314189951a06244c444ab8956058ca8b418988f6062444488ff118e25bc4c98bbb097619742be894512b602e44c3846b1d4719bc504c2c304f206941908b8d1922219444981b518a21da439882fd05fe3f8c14c852514112eee4b7847b125a02e4131cba9130d0626131800903122eec131898d206a17bc3558a3706762d0ca614bbb928a15f4004898708d651d45b4892c831325d44b7818908d60e5c5dd4a938cde2a4c34a4e9f932e26ec75894769d0b3aac7708574980317e460047678ece19222cac3f10c0a1652575caeb0c952376028813f0aae10b41c088dd00c520be211882e9cef242c00489229cdb19ac4b6800912c139a64b2896d1cb717e48834c25984a378a2b0c27908c600d40ba851f0fda1fbc3a58d911ace319c1f4856121752a6e33385f91536190c69f4e51a5f60d0a54dd1791535393673285129c772044a194e2f9d560f3c2bc8b2503ca0ea2714c05d09f5388668389349c1b39c42d44df99bf224f26fec4711a0537e64bf896b13b6375e7648b8d10ca323c59d4aa395464a9a6e8cd911e093736291897a9b133d140048a539b12294c4ca4dc99cd225aa6e0ce5b13b536e646889a49b4f26441cb89c49b37258419089749b13294c6e44c979262325c4b9410f821e03ba6c1ceb113b6513c34a4d7d837a0eec2fd85689aef4ecc5c64d2b875a343625b866305b2154e35f8ae0875b34b435983ad28ea34342a98d2b09e213a425b8d7d0952144c0b18d77096135f625b90251aef0f3c1d591f09a57154c1d69475096e44f46d18d3106fe34ac1d54d31896244a42564d2b80be02d22a9c4b70aa60e947304553875a34b489e8daf0cfe154a686c3ad28ea2ece25b8d0c875b34b42bf857d1a5612dc1d68daf227a368c059806307b70e8473043ad8d661ae425b8bb3096212b405e80d51a620f6c97e83ad10ca219c6478d671b0635dc4bb8d7d12c535de6bb8c189b0725bc4ad8d7d86424bfa6bbc5b5146a4e3c97f897a87b7271c4c983db139d34c602e89f51a6235c60ff93a49a63144c22492e687b7148423189d5289216d43198821104e31446458a5d1bfa0f6c2b14bb380c21acc35c84b707661dc47ff913d274a19fc3d992331766271c4c989cf13aa118ca2485630b6a37325d9d23325fa2ecc69886951a7719b433789b69a6321944338c8b1ace158c4c589c908c616d43194d2b896e34aa697cfb109d23e32691c4b71a4534b625b8ae1222a34ae2be8d0da3e23434691d01514d5343606b8d0b8102058c55a9024988721c4621938699b72afc655c5c92351328e4d1846b040626f2639c361138e31444d187cb124623ac4568c731e5a29cc2e485cb0c865024a2b848298e71f2c628892311d622b40cf81a718e614f4321940909063a04a2b4c738f96248c47588ad0b922dd2636c7cb08fd04de6458b89191e04da62cd037137931064e7896d037a0ac449188eb0cee0d0c42b8c8f208630b64b68cdb139d30963d78c13970a40da5f6c47b097a411c5d64bb1818602fc5d883e9076f) (ReplayFast.packedGroup 6 0x19bc890886510c621a43e58b890fb629746298f5f1f56403c2658f97086d1c46101869b04ca13d43598a530cfe1c4444a890b12ea26944de82af22420c848528abb1656314c1c38d3f10ca21a44358c8f17122974370849d1f5631247cb8517216e10e46f791eb078d34fe19090a515762e3469f89b50afa153c4c38a2f136542963f587c19892261a388c2030d36099427a86b301be1c443f5886324562e8c1da479f92e62e8c4d84711840613d413286b314a61a6c3ed879f1122233c4b989b1055e19bc6bb8c65201e132c648809f0296034c1be818f0e211e7e3ed8abb04061a6c13284f50d66294c33f8b0118a63d7ca0483870f82230c4c0897b0cde132c1f684190b521ecc2f78a1f03f225dc06783970f3d1f06101826509ea1acc5298abb18a60e1ca048f5f16021f6c33f87c10cde248c4ea90a505fa353426690b5022a1c9436a84151d0213dc4e3805d143d42d621d8cf90e1d353620c837317b61eec1fb845b087a353428b50a5924623ac1578abb09022cac1d88075138e06542bf94a88f830abc55d94091ebe314c58087db18ca403c2658377083210dc3f68c8f17122f94785849d022a1e7c1dc87c0886f1c3c28b8115086e1f0269ccb69126130c63378ba3190e35dc43288631d320e440668b89072e2b3a5e2d3d912e5099634d820304ca06245e28cf3177725645d7c961175224a25b5cbaf16d62eea5d7c935175e25da5b5c39718622dac5f0897498632f844994b6b815a05d45b54bc5978a15f457a865d05ba13025e2c18912ca0624132895b1806257a0c4c2650d36080c27a8189178a33cc529870199e60b7485288ff118e22244c5898712de261438082af13264484a5f898918621dcc3f58be50a2e42d428c4c319576418469c8c30a16b118422d91170f1e201440f906f06a20d147d485cb197d42966e790a5072e42be5ac9208a14b269c60189be978b0624132869b040613d483e80ad28fa426c2358975130e26d40ba8c2908c61fb459c87170ed2322c1cb80ef178a2ebc1ee82fb151232e44db509b97ae2aec3f58b69245541f6499892d08d631243f68a5d0f963dcc51689350afe3af2839cc0312591c065d1866f0e023a6269cc5b31a720ec2837c7730faa477490c506196462aeca5d4a25944a006a0c4c57d15ea197416e818909811e7e3ed8c65201e0ddc08a87230f3e1b34814839c8313080c57a82dd04ca1a6c7c8859f0312366c190896f12563cc67988c4883134184832866f0d3221a452e8c49031141964ba8b6912654186320846b0d3242244c3459f8b3e26f27c8cb430886354619e833b0ee9110e5a1844284cb1a6c1018971132e09942be8af50cba0b744ae84c123be1fa45588ba313462d0c9f884438d5a4464285877484cb080c4cd826512ba110c312c983132a294c6a8444384061a6c4b8899723be1fa45588ba31346329c9f886ad0d560a7e30d8f3484cb2574101869b12e2266c92c8443063652f44c1888d1206232c190831f13461ab4355845128161894287826519e641e449791df09ee1fb43f784150e2e322c6b385650ac642ec14f83bb02de445a221d4bd133a265c4ae8f9107e2116c4c183bb0886202c2b14f91932e19c47c8892f19e6260c4ca8a5321453e4644689031196260c8ef87ed0fde1fd46478d670dc24bfc85d8f91107a030c82cc2ff222d3dce4998937214a24e278dcc2913011a6e10184f505b20c3c58686b90862459c57784f706360cd409c836d04de416434d89bd0bf234fc4338d672176261a34dc3570d36080c27a86b915de2c34218830f22ce0c6c19a82d920b23c6c43290611ee6373c4e3506188d619bc8398f2f8a423c8234dc35708d6080c27a86b915de2c34218830f22ce0c6c19a90591e5e24fc2fc866f0d36246443289390e622a2429089349e5f0d5c10184f50d722bbc5868431061e459c18d833520b23874797886520c241bc3ec8a3d20ca31bc8398b7929a141ce337869f289a2a2497e506fa06e419669f8992a0c334fc4d84f2f84062e24797846b161a1cc433786711ee65342797c6b90a4214a49fb8a891e5e40dc4c65059936a273c337869910d22974a7b4c5da20a1ae462e5053861e419c58686b90d0a17748b35051956e01ea827d19100f541361809442a08f48c47fc4d839b06273252dcb890f96294c52d9324a00b40146f94edf8a563b7a822c339066e1dd2821d1ab00fe4532255c4b1095612b280ec93f0be624e280ad2630ee9402e25495169f43109c7388fa09fc319dc4ed4fdda24a22627e8c6150c2e1dd27e2c3330ee92ffe2b7940d17fd3ece2b8950f0c4d361e26284ae80fb05946c3407b80f201f403d87749f4316842b74f9ba20a0ccc1b44ac1815a06941588ac09ee7148429989bd08d611ec4c98361177e51842d98b0d1d613d8600489a49e9b24c44a48985132a43c44d34f4593ae303c4ec4f3b935e269449889490cd62e3c8668a0099a708bc142442f9fa6137c7c5850f21ae10bc6694ea19b6609548994dcd9b9a25da43fd0df150e39e2001c19f000621fc14a812b1d413cd628585090ee93c561d291f09e17009401382a7117d095634a82550d313c262bf948c998f11c46634a81866a1a121f3d10712d907963a68b9d18ce2a041f340738aa2153c0f28489085a01ca75cc5d715f71a1c2a7842d15f537fe3168354978b)) (q (ReplayFast.packedGroup 6 0xb144a14faf98ae3ebca1f51a9a35219c449989870ac2252a8d4c951127215844c651a58ce226ea8cdc97117ae24aa8c8c97f127a30a44c84e6f8cd639ba8bbc971128e24bc4c194450ac145d649e909b134144268b78938a1b7186430d877487bb25fc49e89a12656264405683dca0fb45d44ce501392724cd449b4f738312175c1d18579167200cc46e86b30caa37765be85d70ee220fc80985a896fb12b425881631bba144c22485a8967312dc8f8859f874a44221d1c18907461f7ca4343a38bae153ca5483a5074506261d6857f00f606242eb94a90a9e0e8e1d1838121b506261d68429006622c42bf94752302167ca5e81891339167e1d6857f28ea22c4214803323022ea42cf916708d645dc4ba80ad0be20b141eec17508c630a459c87ed0fde1c5c5be83dd01dd167e2bf9475075a22c42148033175246047b991911266167c83e5191a96a25d4a5a80ad058a261c24185f108c60e1c2aa854f032a16cc31988210ed232528c7c3b319713dce56684290afe51d41d680331ee622c484d518192f224dc4cd91791316381c5b68c288b3f0eb4019846b0ce252d4703859f1d8a24b22cfc3ad0d66167a5d4c97b12722ea44db5175927252d44db4e0797ae24da313c99b29c62672214c07b1f320eb42bf826528ea0f3c2b785751c0e10a43134f998d663e42214cf990bae0e8c21491750865189e8c08627010232f28c0d1f713c943161f890c4a2ff1c5c076517d88f60e5c6a394b5130d45e64da846b133545de4c3846b130545b64a5846b128d459e497846b126544a689484b0a2c7190c2388987129624cc4b08b731369455e4af847112c145564d884711379453e4a2894917a2253a8a6c31b0d09452e1cb8c86958326cc4c3894b12662b044cb5145834a1dea89bc6ab02ca1aa2895d46513451e863d089a2a23f259c4bd8ba3136d03f607e84c0a2331adc64d510b8d5a0ce43ba428f851e120a6a3cd47125d28c628c8a310a2d435e3d98eff0896443a554c68b15521a2246ed0d711b944061d9910094bf297c4b751018bde3aaa87fc1650a1d3aee3438ebb0d1143d60e68bf2a1e73b5474283a9079a4a72878c6b30d5a4386355940b1f5b114428748b18d7239220c4c971133624bc84681751162268c359892f12e205d428e895d0fde359c31985b303121a1a63bcc771a0d09761b3836d04ba0a1246ec5d715121a1c09f8063047a23747d650db8b5e215488182651ef93e662bc94a90bae440c2a7868d256a09947cc50d98afa51d286bc5dd0d0e293c216883e9ba337443f650d58a9e434e1d1807aa19b11340b18774a197276c4de90c9a9aa37ca863d10f089616aa78ac9c71e2a430a620c46318813c564e3847b10ee0b6449f896d130201ec1d28f150a9e2eb47ad8b6b09d6102c82550c39daa42d61d2807a97e7543c2ba929d1da92ed61878bb5137a126423d86b9151227544c98e4912ae07ac4e78529206e0ef43ec8a3d17e625b20f5c57903d62a32852c5fb26b618ca1c7c6c9071e283a832c5ab089616ba1acc61506b1109e2d585b1084e103282cce8b1719367e1e884a9204934fe4d18c31897a0b6c3314bbba17a260240dc279116a16cc40d4baf9326273c5d787d713452ebe4d88993139e118c16e84bd0cc6094c4e38baf139e14841de838707c21ec43d78b23170a0f5c71689bc975f26c49d28d5313792dae6fe89bc955f1484235866f0e6129ce320864308d626ec4c3916313651a6e23f85b3155d13d64c88989204e262a132cbbb040613d413286b30d3629cc2cf8b6b12ea24cc83281750c8214643f48ab1175d2dae10184f50d36099433f8bbb14e61acc2358c3116d611fc2bf915698632aec3f58c4904c52ebe5c68bae94e72eec1f3820309ea0994359869b05ba12ec70d90a714e52dd62e486dc94e7080c539899318e6347a539cc31112a242c4698975130e26d44d985f908c60e5c290916b0692172c2e48c510f96322c5ba8a73030e36f2618c66f18624b5263cc98b17c226fa618c46b0cde21a452e8865189226249ef898a97770f9c10184f504ca1acc34d88cb120622344b88997134619bc5dd82dd0976260c8468e1b214e26644cd85210bf2367c59f869502da05cc4338d671e06542a5ddc203132e13d413286b313461a6c4b88bbb125e0b140ba866f111a240c4658bdf08c2116c4ae8321174635dc43580c30dc220f482c83529777080c4cb89710fd22ac45d1895c87cf080c27a82650d661a6c52983e725da2eec4b88995125e340c4ae4bbba0ca2eec69c8972977719bc5dd886510c621a43e58b890fb629745ec8f5f093a24ac63c89191a7d2eee86f8bbb06422f121f3c20309ea099435983e7186242d44d190a5130542d62be820309ea0994359867f0d3642d4861879f934a1e7c8448984a187431c861896ea18f31243f687e918a21f2c55888f118a630e4a6950b592da256c852d0a5189130c61f3820309ea0994359869b21721c4485a90c31806227446d89b512ca30c44e750c3918e22244c3895b1862264a85cc625133542d62c589a51362261433890891ff1429659e8c388e2325cc4b78c0312f10f9e10184f504ca1acc34d83e712e2265c4ae89a3174621a452e91de87cf080c27a82650d66294c33f869b0e2225644b0895f12da259c69f8e6907ce15f42f785a90ade37be2128e709a7f) (ReplayFast.packedGroup 6 0x3eca071cb1d04061b3c0d98009075e12dc6fc80b90e86038c54a86471ece2a8c4c088c311f625ec4958973018e18c415385c3191e21946d94aa3875e002405c8b530ee6323c5738865171a2a8a5a9c2a716222fb254ac96b1b9224a44ac81751ede27ba3a1d47d12520b144ac40e3875e002425b80b901c625ac6e48959152a27ba071c4b700120ebc05c874313b62a8c5f680e28e871d0c4bf892b12e6031c6748bce963b15f432e90a705b20ebc583c0090d7d2a8e4c08dc113dd2a564288ab1266e24fc4d8863112d9279627292a323e11c0690684908d9f12f436746c789760354875436d86da0d940ab90fc875f0ebc10145739302255c75489928a2b27544e3882b12ad14461e7856e881f264c0ec89ce875f13a400486c720ce0ebc4bd89810a2230e44328c8b0a2a4e943e784bd0caa3e1405a8e2309c6017c2078bfe8a2b13a483383af12f600244c08387241a04647c68ff712ed1446274906700120ebc4c0897b075a12dc89e8da31286145405080b31f1a25dca3681a523ca35021d7c4e920ce002405c83af13aa15cc25e84911f6202840598f8d138214441d68951058606949c78a951e9114461d784e90ae612f42488fb101663e344e0800913aa26ac7d284e90ae612f4248920d0236002403d92a706fe1444990900a8ae70ebc00489d509d2419c05c94191d9a147492487e88a2b13a49ea43af89d2002438084b7097a15cc3e783af1f0a144483585151c5602d4886805d1bd115ce36387010caa12f425b857309d2419c00480b9070e483408c811b1f1a3f4c26f85110a1e2794226856f1ff221a452e8c111fee4b8a380c57309d2419c00480b909220e1c90681191f1a1c0455183ad1ff221946458ff724852a8e5fb85b528da2f1c1908d1516a64aea380c4e90922483408c811b20ce1b1c0c08fb11f0a15cc00480b9254e2a8c876837f0b66402c32b857d007e042405e8b071aee25022b9c4e9001215cc2488fb1241a04647c28f8d138e1c044ab8a4b13251c061d682dd214e2eba2b9c0090d8e13a423d84bd0caa2eb449f899302ea15cc38089ce8ae7118c58e8b78817319042b980092462080c05c90671ba63be425b84bd17523fec33692349ff727544d589c9131a3b3497e8ffb06913be62b98009246202e48338dd3040612447d88387241a028408c8f851f1a3be41d682dd214e2ebc33689c113563e964e48e8313193be631f8fa5138225440d2854105863be27d2c66d12ae271c16185b5034a3be49ce4f8d874e2bcc9d44dd392f619b44c04ba98ae60024101923101724f542b98009040648c436380b90caa1c0603d870106fe4a8ca828f8b20151c0603d80090f9e2ffc1c18f8c8d8f080c7d284bd1ba515ce3208d3b0e021acc8a586c71f3215cc4db8975134a2ea472e8961126605d46968463130d15ce69d87010d8e3e648a586410ce225ec4d58573127250644b38ecd1a5915ce69d87010d661b1c2b9914b0ce225ec35585ef131a397494289509cbb0b7457a45739a761c0435986c7001a3e648a5863f06360cf419d86a70eea113475585730ce2259c4bd89ab13820abc63b898d1d9a02444ce911512a209e40d2889305f61a242d99033116931de4d5893918ee506a2b9cd3b0e021acc363800d06760cf43ba844d0d4e3e648a589b712ea26944b08ba9055e2bd42be82dd0ae636e40d988ec801b1ab45a0800d067a1dd2696c51d19f2316a5d4d14b1f321acc4a58975130e292c4d991391751292e13c85b5149635025d4c57921e51c0672e91a513a51b1e69d86410d66452c36389c912ce25ec696899d0e020f9c5d490ab131a12ec751cc0313552ea64b3897b055e46a2380c6c71a7627243598967229625ec4e08a5512a21b1c69d89c90d66259c696899d229625ec4db8701135633cc5d44d2d9a76452c4bd82af1142245c3599139138229544a891151a5a24e44d5898d026e1fb4a1e4a5584f206f41578a548d8f47ac3388d3b12c2452c4ba82af136a3a8c4b089b50d66445469686c6a3d734ec8a5867112ea1acc4b089b50c7e265c75183e7136653144c3514b8d662d9c586833508623172380c67112ce34ec35986410e0234ca52ac1a514aa076c2f787470d5627f418d8a2aa27343946d785e322711b1e6dc89a521e2261c18d86c687cf06241f390e49a7734ec4ea8671137942ae2ac803f055e00cc69d863f229626744c6895113aa09e40de86b30cc20b7c23182f518da42aca1f514b8ab200cc75150ab8bde16cc355868906360bec4274c6d9042359c6478ddb18d93a8e33885f1130e252c9da90bc99b7263485e8950990f19bc7624c6d8f9a1fbc240851f014242aa451c8a312de25d45f08976914747ac451895b12c22f844b148a3914626244d990891745228e15788a3128a452c4a548a39146231c44488ff1d46261a451c1a504f245d417f839718da228c64387f11042004c05488d31216336c60b51eb92ae25b44d18993115a23ac491898106c2271c63982b104f2069441088a30fe2305c05780a919b547764ed89931b42271a8ebc9431cfa25ea169c2c305a545d6190889293e30b0ca4889f0a00324fc577895720020b242bc8a65032a46f2819d0330a7d426e8ba91c9213624aa8e4d4d5171d465e8cb8b8ea37b268c4de877b127d351e6a389349e473c8c4bf4543a37a150c49551bd8592))) (q (q (ReplayFast.packedGroup 6 0x329c0e785490676186c10c826c8a933cd42a4800a8a171adc65090a5194e142c00550238a8e061c2ed85d90bae16cc74a90eb20462682875d02321553e363358f8ca047408c7fd50ab939a4f5c4d74e958d6e32841428e94a14b1adc65086a90d5a186419c800a9d2b1adc74a9119220a3c347d65023a0461a446c48df310ae216442e87cb1712359c370914f264a09e41619209060232fc1c386551da9041e08389a5129226144b98df3209b09e452d41079ff600fc08390239296261c13c8cfb14b7370c60b41079be6215c5c48a5b1cf2028405e81069ff71c444b84bd997b225d44958943184a25ba5ecccfb0602215c42d885d0f962974370933317b23ec6624892c9ccf25fc0ba893c99ff215c3a58c668b3f306462b896e8a8f3d6c2a384b70b3e23222a3c5d71eb6061c2a386b719fe12f4059803f1cce042c32b90c29ccf175c7ad81870a8e1adc67f84bd0166399a67fc5b319fe3cee79d897299ff458c67f82a9855225fa67fd163198a35ac5c487ed19fe3044700c3bd20f533fe4bc892b128637944ac4cc5925a256c681896e8a8f3d6c2a38cff0d5618642d083d91989365e05984bd020533fe19a8cfe9ad7525c993849f17a2031c4964cff8bae528430c86a908921134662cea700f52fbe8bb899a8a8f12dc570854711912c2618d8366890f1f2c3b484871d825272318d0a70c622a3256accff126d27762fc89af1322533470044d788d235aa0c3c1872046080a0c3c0090b66061c26b89d917de2b7226bd023030e00242eb86bb15aa176c7ad85d90b663fec4ee84d7172a19f442b8b172585135e00485b309ae4a7c33386991b2e218a26bc119023e16cc662816509ae306c9e4877489af135c004807b05e22c242d8826b2435331617d80090b660be410c807b24362c224eec5d91eb6176c56a85d700121aec0c390231ff6046408f85b30636413417d82f90b4a01ec27189dd1612086490d4b098c9a20ec41c884315762b9c5958b8514ba2b745478cc51d3a25b44d8843b193a0c0458490691f6127761568ff713b941360c385b30ecd3fee00485b31346199c7fd904d0636429470a885710a22c5c55886950bde16c410c831b0012268c67f892f21564d644b850aba20a0d5c0be828506d1429608c82fb06020be44b8821906ae138c142813906d1413600489a30cce2e5434c830110ca25c458b835723fd408e7ad81190bb6408a0c3c5d71eb604642ed89d7030e2684811d0492017138c7fdc40b00f5061e473800913b622a408f818712d60ad4326883b1072210c5958ab113fa29748af85190a2e051c22d8fa905fa08a4a4e8910830f25ac48f88e70012276c454811f056a061c53e864d1072210c55889fd14ba457c28c8517028e116c4884187858e193442286e1107227f4558883b16560c8403a915f223a32bc1a790b7030e05b479c4ad59eb6046456a807a9fef10c41b38365027208ec0314fcb864e38d434e4fb19f3e314c28c85171f5605dc21c872b0f4a0f1a219c5e1074e13c42194fa58bde44627c6c2b708d60c045c7919716a2215c05780a90f961cc48d7852b1ec93db635991389e3b348c6478dda9df302cc27584929de312f43314e2b9fa638aa770c1ff1182398a715c8c11cc616a26f4c4fb084a10c42d4918516f9008629082b1004137266e08311143636bc3434dc18d1613cc7214c4b8cde416261fc579218530f625e83af09d23ec405993c6986f11c42918bec97ff06943fe930697db069461b4bc78c26423c6c29137067640525ded2950add2ebe54694bf0af212f48794ba98d66197252bc4bb05b6198c4168acb0d8e39848e08a5709622c54778924d03fe3b842f24b5196a20a52255cd9f1cc20f3c2554b79879e3a125a9cc4b171d2c760b2951e8e5f0e5c5de42478f361d4c12340b7875e002405c80b713aa276c4e789930b6e118ca248342816f198c1d780090cc21afc70d92fd006630fc2489049043a12540508341075e02e405b89171142274c4e489511d9a259c15881bd20061c6c1a191f1060e0ca42e680df0daa1cbc0bb8b3e816f02e405b8a3d10ce3fe205bc3af01724b042db80b6954709f42c24a9582e6147213ec099040600241d7926d017209f433b88591ace2a544ea89cf2222264a54ad26d25fa306427a440fa4da103c97e8a4909e909f61d7926d246609f44e2440f881e2752510cfcb209a2e52318c2d90d7d09f61d7800913b611ec26380b9139a4a6c4e98ff91fee2194431886719161bbc6b390a5172218cc2318a2081c73db42a240998afa080c58e86cf007a038c16c8ad703660ebc004827d0416065404c89d5127e271c4ed896d17da0acc78e902281330ebc93680990c6226244c6927b23a918c655184b7017224e44d5896716a618c433b4099a4da274c4e28099187909f61018b1d001215f4367803d01c60b6456b81b3075e49b4137827d152a4e244e94a9580120ebc936827d152a2d4e5a982b312722a8c4964a95896e0ebc9368b53152a4e2449c4b5392ce256c551c5f314912a5654a82a7018e4e244d54a958eee323c6b38865182e475213ec93f132625b45f68c1705664bbc15340e384061b3c58e84b70afa0ebc05c80e3007a09f4102819524da00246fc85710bde19dc42b8c51152a275481189c6952b49b433b885115624cda13ec27d2a520a1a13ec00904fa) (ReplayFast.packedGroup 6 0x12dc8f85205a16a47c2126c6330c7a088c1268a0ca3fb03ac07680ab02d643128fbc66f0bfe30328f9c3bd1cd547be1d285568fcf1f9c4a041d780c217840eb51ed8af22de403d51eb8d521aac19d8f34a3cb06cc8ead1c10aed471e2bb91b1879e39828d4c4631a59469651f8a2a99b7254413c898d19b6305c2fd85fd0b9a173c5c04205835608125ccc9db1302271c4f8895696330dfc03d4a9f97322a7a029c05312b225044b2896725f62c62029c05326e60c849c7935d29ad014e97e92bb1d6e21942db8c8f12f627240298950a30b27c44a05177846a0be28bac5fd2949141687a808300fe2e94282917386fe3b528b1c933015a265a66eccdd220d164e23890050b26358a84dc989128a426c4b7514fa2e619ea57bcaf7054144fe288807a96e311c45b8849ca223140c27f8774a21b02b408750ff82b6047287ecbdb1956069c2a250f38af6298a574c64915d238da875c30715d543462d9868ea08b411479a86aca17302b48cb50b3889243fa855c2d9214d38be7178d6ea14330a4760c1e50fdd0b3e67c8d0683cb0b3c01a874d03ca3b045854d01832a52723bbc5f90eed2abe68090369137396c55788648eef0b0c19081bd14561c6c3bb863f1135426e92789eea127067c23e9028a08f19041cc8d58a04713a492a93d2880b2e14558840497ab0e5c2e5827717aa207c60b4b63a6a22d8c5084ffb864a1a627e0c60106461a5a7d8d0d10a313e76054829888fb1904321847c871f3d5c29f853d033e0e3a065c27917c630ac0658d25195622d22ccc5990b3a17dc2fa8fc09f1b3eac1ce4f3b82c6471a765c5b70be639ba087c10f09013aa69a594b0953f199c54f49dd93ba276a09bc2b9026d3a56348933697f72c045fd4d6b893235aa739c2af22e9397e3489046905f00244174b618a422d8270bc00927d12dae00491b089fb13f45b545838586160a0aec15f02b9353629194c495472a8c53145958a52165262ecc5d20cd33de30985a89883518c1d74561859e15825f7ccdd18312bf657e8710940719f42eb89d70c92210c52e85d725991c4632489d68cfb16cc2eb8187020e0aa44fb867d0e22280c5ecc9b5134a300c4c34a038cd642aa388c9a10cd6265a33ed0b90cfa19dc855467da1561c4442d8a5d10ae14cc6248b890f963fec4c2867d1112262c46394ff1aca3d7c7d5852d1d191c4616c8f091d621c446a649f78552041c2bf81870bae51d44fb8a028a8f151c4de4a039376268449e846b296a1f1c5588d830a162da44bf49f7820e15fca3a85b30bae061c15489f70a16280c4978971211a4212501cbb7140624b48e7896e976f25d48e78932940711ac335909a93ef15fca3a8eb10cee215c42c885b0f96359c52e91df13ee26f4a5a893e93ef3ec4a5a85468553041c2bf82a928ea12dc8f883a51a46424c25042a9820e21dc1544711906a37cc428885b1562297428b8463131633dc4c942a9830e175c2d982a913ee1c444dd898712ea4aac49949f7935e261449892ab12e51c462388d6b17121fb46248cc48553175c0c3810705b23c243888eb10b6620d46f9885717120aa44d89155298d0aa62d982a8906b26f44da898715362692388c9db139a26ec4c8802b135d1b7e4a593cb1369151e4da8f9d130d09b6703899a820f01541a08107030e175c2d98eb104da276c4e6944f0a8e2642136ceb1055209b22a3ce1718310aa67ed92f9131509b675889571882264a02ac5d7030e041c75885b300aa073c136898113de21646b3857284db175c08385b3030e01540e792f926e50156758805529b209b479589791286256415886de84db53641808b94839f2edc4ed4107839e175c0c385471eb6047c2d9826d020e142c15485db106a11ac38889a0906b1c444dd45db92ea11ac4b842a98552176c41a891392f23b2c67d8dc30d9520d601f871112ea25c446188fb110a250c4ac896f1be619ac15881bd08c6215c6b18c6d0c7a1f2c296852b04ea46bc7af8a028e2333ec42b885910b621743b48c8f1b22359c52e86e11efe1c441578a8f1892003c4a2890104f244fa2edc03f139a26844b58955132225fc15889f6855342842a19181055225544c8897f0ac224f2154cbef04c6118c15489751be62d348cd42a999f6473c42c8d671cbd041e13681cf0a8e1a440c38f5b023e176c2ec85d70b66162c6c48e95106a195c489810705522f648c04107820e353685589a0922726bc0838f3a906b3fec33090a1055a20d44d789a51352257c4ca89491122241c4678f8d130920d67fd803f106a252c4cb89b512c227dc4c348359ff619f400b8e73139a244c4a788350cd635348024e73802e18948558e73180619ac802894511fe35360d08d4c81c326ec4b0897501c233ea739c03f106a27344b58955132227de0de827908c631b460b48359be6215c42c87691ace01dc388c9411d52256a136c1cf0cba1adc2eb81870a8e16cc03d8ed506fe0e1c136828b0cfb19f44e6899b12f227dc67d467d8c4a42ac90487110f960f7642b8cfa851739cc25641cf830e151c81184bb0a1646045f781cf0caa09b403d828b01ae47ba145c26d1e6a142c2a185d71eb616cc03d8a37067a045c76a837f0bde168c1c384b507ba0be405e82fb0cfa215c3e58717191611fca0e88350c86324a136c61b07523b541c090b2839f408c28585db0516)) (q (ReplayFast.packedGroup 6 0x6cc54b47199146264c69489570f6e31dc4d88463087626044ea8ea30d9617bc4b68719127e12f432e86bf14960ebc4e391551d560ecc76a8f7109391c6615b827918ee228c4d8846302ea00d40638b1b01da0ebc38c89db1ace4ab460b4d298f6e228c4c98c7708c610ec4c08ea30d9e24fc0ba896d16360ebc88f4b1b9362455469647b79146264c63b89b108c63a8c2f789a3189202443f689c7171234a4755443b98ee228c36580b90f6e2c6c4d189b10876264c5da89db1e4f466463a443b88763dea58dc6b71636523221dc7b711461b2c16c90dd1e4e3a8c36582d921ba31dc3db88a31b120d0405c8f09105a25b44ea88eb1326268c4d889db098217dc2fa84630dc6466406f88570faa1fac3e5843b0a3e502448847b79d46228c3658c310f6e2bc416c8993127e437488fc8a313b64ab463b89b11d4617bc865827d1d5647ec1d9896d036638623dbc6cb1d4630c463b88a30bde3dec7558571076606cc88f82ad1f4a1eda8a6c44d189d1ede4c9893f12ae26c44b68463006a031c15387b707d1447e3658ea30bde30c47bd857103663aac1d98c77114652344c9893f12ae118c01a83e90f5e27f47ed4f7ba23e228c2f78f7b2232255a88fcc77114602e44c98009186d3f6e4d8942d12d93dee45185ef1ef644644e34f7b914617bc88c89d5245e3502793d48d25193bde55d87cb0fd6215c33b9190952f0fa454b8c6698ef31dc751c8a30bde490c79392350d6647ac7518ef70be2228c92185ef1e4e48d44fd831b0d961acc32f800913563f6c16c8f7a9fb73bdc2f88ea31146490c0048d33248d3a8e77b88a324863c9c36592350d66197425d84bd1d4648da77bc8a324863c9c91a86cb0d66197400480b9139226d47ed84bd22f248dc62487ed1dee1faa7edc9371146490c00489b50bde3c9c91a89fb06361acc8f58965244226a2793c8a3248617bc88c8f269f9b37f44b24f27a48e02e45c7885b14ba312491b4c778d9617bc89f4a298f8e2e1473c491785b61afa451c5f31146274c05c89170fda1fac6c88ae70cee17cc45189d325fa17bc2d988d90c563744755838707660f84a3449178be63b3428b491384ea173c60b48a3875e228c2f9911f211251a2451c3af1fb617cc97e86910d9617bc35c90dd15de0ab416d8951203a228ca928913135645143bd8f27032a2c92489ca2912cd228e36586b912ce4bf486e82db055a2bbc1d78fdb15c2453463b46cb8d964bf47e688a31226245c792857d0be6492435c8e97075e548c18d8f7aa493244c36589171e4a3f34451924b25f9245e36585f30d9617fc30092fd0afa254448983af0d2215e487482c3034a09e448b88a111be0d0488f8967271e219c4358e731ace1b8417e80ca9f9b244c1d786cb1fb61a4497e857921d215f4321846b08e254949248951135612dc9258f25223e35840d28fcca49712dc96891b11a6149262f986ca9fb717cc4db48a392263f6c35c88a29fb71b2c97e857912260ebc4518b0d061e30be6dd8aa891471b2c97e857d0af254943488913075e228a365c913075e17bc61786b313f60c6c7ed9249249626d44d4896508e2493492787731ca624dc36589c9017244e488a8cdb1056253a927cfdb2496244c61786b3249226a41d789b508e202e492791390429493e7ed924b1226492492689a9075e26d423886caa49b244c8a58c2ea49730bc4898fdb2496452c923524b985e17bc48986b324923f6c4fd831b075e0d042f889b71356259c23882af18ee492c5158951222a1b2a925c91324920ebc2f889ab136e11c43bc875917a22632924c9130bde30bc35991eaa48f25ec2f889789fb7244c2f78c2f0d6647ac7ed5221a996341a61bc987131a25144c48985176230da7edc913185e17bc3599137189e143c041844d25293dee4a889b712ce0ac463b436d9b5e014411d836c8d97244c1d780b9246e118c75189c9136a25e47bd8517137e1fac3f7857f0fb6359c26585910d953a8e2f88ea329793dee23189a90122266a66dc9bf0be22702617c9d5248615e487485230b6a264c2be895712260ebc4de80b90e5e268c617915517d930be4c9846312ae12dc6a08a4b0ffe260454592d1127e34c401a8f7a9227244c2bc8c2f244217cc489857913a6263493680b91fb530be489857924da336c61789d3131a17bc88c89d5248b535456e4c2f99b617bc617911926e948f66288d40985f17bc66d9119185d48e6683895aa09b3b1c42d4c2f8be6244c2bc90e90a4615f405c8c2f12ad336e489857924da15f466d89d3138226344a889b712f641345e54cdb922615e4936857d0172336c4aa894b2192251266dccdb12ee25fc2918c2e99b709e466d89c51496264266dd09b14b7296c3714913a46a48e42bf923d19b627242db891299b702e42f8897b12a209e45c783010586216442e8d670dc20d540b9816d19b5490ea2489cea47b4bf42f7923d2232273a91ec5ef2232512291cd237246a2a8c91e85f1138248e44db523da46e26fc4da9239a9aa2f2a91bc98b0be2263291ac9cd0be2274a917d0870ffd488600490e913aa148c13e8957075e276c05c8c2ea43f513c4e651df889216c25bcc57916f137462bc854e8497092c497908d128e37448ef4f1b9e36264a90dc0090b6a148c49188eb05fe0b1c00e8f371095485633685f3120931f64118c7ca41f) (ReplayFast.packedGroup 6 0x2026249849101661dae4fa90ec85df12f42748ef9187a4e944fa82ef070201ea1fac0c507c612f412589932276276c3b589c7247e171c865807b08161f5c40484e72092014445c82170c2a185c1fa801b0ee9202621784908faf4c64417476b87c603144b689570562092c16d8993097a26c441689cf020e06f41de807b074a12542ab80a1032a215414c85ab10121daa1f1c9a30496264c4d88b7d018a118c1f18bb507461f5a5dac99307c636244d186bf04fe2ebc8ee4b7d84962d4e6c489a31362264c2318b5313b609fc8ee83e316f315e479343e387c6268a5a9cbb50faf02444e346d9939e00cc62c43e38fae273a1d1c579290d092e4b6803f04960f8c4d184bb12ae1b644ed92d1018a260413c858b16a6273c01089c729a20e8c6b88ca2804306f415881a500423d1a5a9c0c525a212ec6e48e61079e40945d58ee502c6195c87b9015021643bc3b8c0b313e91b6612583e3134612ec4c986750db21dc44c082db105a03144e385c714ae39844de83cf1cde40945d585ef02c6230472647718db2092c25d877116f239823b8c3410cea1b7c4b646d992da48fc33a824b07c6268c4ab89cf037a0ac43b88b530db226025a9c675134612ec69f80c5055201ec1d28ab711922dac6f4477181723ac4154807b290a011a36cc7f3171e028442b8f1d205d0f8e4c98957124622b4475847b07c6276c36c85330ee226044b682030f423ac45a989cf056e1fcc5c7830116a202bc42b819703421f2c3b48731235e14aca5c4b5387c611ec1018eb10ee226044ab896d056e1b644ed857916f229940ca8b528ee31b6412584bb05b620b423d80c5020e00cc5cd807b16fa1dc41bf87b3143d1b664ab847b07c60d844e389db1326248c45688eb12da080c4de87a11d6228b43e588572132174c15886d887c7092c23d80c509760f8c1d185790066328e1d185790bae37721f1c47b06c20f8c651847e87c72d644c9424b87c644ac4c9893f040601ec4de8b7904960e1c062895712da0af401a89cf020e06f42ab819503ba421c3a74c2d8af242821f1c4b7185a255c49f8993006a483c1d98993070e0f8a66ec4b7185b44a48124b9980422012397c72f139d2dce4e385791e2a20b2569c42300f51cbe4b689b10e5e190c5b948a385be4682397c9b112da0ef40de8bf10fba362c7ed46df9302276c4ab89c7173206942e3863f15a601da225c5ab0b5e112c20645db92f2176c8eb46cb8bde228c706856e8a2b337431d427f84063ac213acd9b0dbd03164c98515075e09d442b8c5113aa03144ab8d41138e1b2c2bc827e8d97275413a8857018a255c64589cf252625b2062c6cb0a2a09d442b8c5113aa271c47880c48d9714541d7857f04fd14564ea89db0b6e09d442c8d67059e30644c9427f99be031213ac6cb13aa03144ed80b90db503164d189d5059e0ebc06289cf0a5209d413f851512ad09fe4ea89cf0a520ebc167827f139e14a49688981139e40044c9427593aa03144e78529075e268c167851512ae09d416783af13aa14a428a89bd08e23a8a28ac3ad04ff264c4d89155184d09d649f82c9139e268c4d8896d252620346c58c2d241e02f469140c5875e26f44d18923115a23ac4ea82cf017209fc2be857912ae264c4e384630b6a145435c8e97127e00d4397881310422984482863707e60fc41388275059235040d287ff10022c7c545875123fa0fa40ee80bd0766063406089b1175a12c2060c0c5018227aa397d23d12ad145613f89930af2271c2be895713aa292c4c0427f875e275416785150e5e4554695827f15c11cbe4c0872f1a561b3c4c989b1127e118c0ba8d2d12d9365e54b882684ff2b9425b895713020b7c81a89c7007e2de45c98d9f005a0e9c25b8a6b0a2605640818d97091e09fa397c98112ae4a144c94515875e02e435c8c3115de2b8449f895713624554a6385150fba362c5f981b31fb51b2e4ea872f0d963dec66fcf8f139e11ec3d0899319be1f5c0c48ea2a0030bd44b64f8f88f61e844ea82cf1f1e271c4c991590312447c4ab893f2142260435c8b792001456662487ed0fde1f2c6b39209070e446c6e8511f88f643641d4cb79075141361c38dd09f1f339c4c94f7b8dc6276a365c9d50dc61b2a397c47b1ef61cbc1d7928c8e5f27547bd89c70a4616d44de872f13253dee23d80b90af215fc4e780330f423e3a751c0b91f1d1c66041807f0a1e3182365c009075e276a2c9cc4f163a27ea21dc985135e26546d089a6859f10ec2f786cb1d4631dc38c8f7b059e26142318973135e02e48268b8e859f447c2f786cb1d4631dc38c8f7b01720b3c2c989d31322118c8ac8eab0766353a8acc9c52a42024436789a08b271c6400480b922b226344c385b70b2545662f78ea30d96447c62487ed17124562167d11f08761c640048cc5239225d44ac892b059e31228e4d11f08761c6463b85ef0d963a8c7bd91c9235326444b5893d1cce46a28e4d11f087602e48e48cc4a23f10ec2f786cb1d4631dc38c8f7b0012228c6c4911f08e225d44c389bb136e118c910893302ea3f3c8bd5221936e16dc4c3846301721b3c4a588b51b862e3a88fc9ab130a26bc4b984630b6e1b8c42c885b1ace297445a8c2912921b3c4984f7b989e27ec0b284a90a1d3dc64c389331a5330a44ba4a5b8b6e296a54bca5d18511ede2b785710766)))) (q (q (q (ReplayFast.packedGroup 6 0x268c4ed827f16a6276c4c99477138d1b6640384bb0db21fb41da46d99362264c4d180210f962e2463986d916a6276c06282030bae413490448079302264c4d180210982201c3f68c73031251c2403cf1b127d13f64e7893f12da11ec5d6899309fa34623b2c4971f0a402a27ecb8523e5011e5a984bd127e25b4159847b175a264c33a857f0a66260418084fd0d7e031478a8187008e2bd40ca89cf052a0ef4403876496a719d42bf89a304fe25b465189b116a626041808b8f055e215c5a887cb2901328e4b6867504fe268c2bf9475127e02b41598ca3137a46f485f81950f96154442b85b31fc135c629089a693d7238c45289ea963b118c71c45378456471429b49ed89522c72142c369050a3824041807f13d934fe16c8e1a90bf217c4a082b3124d337e3318493055a380a29bc53720190dd61ba8f3c81df151429f8395052a2afc077822517b532ee1bb84cb1f3e106447e843d18870e7476983c6987b290c33b423f8c9220ec55d8f5f1ab2502483b407380e60024010827d040608fc27489c70d9e273c4ed85c7187a314468a8387191614848248c4300f530f60048073138e008410184e913b6171c824827d1042264c60c85ef120b4e1c03d423f801201cc4e3820309d2276c2e3823f139e24144d88e0113252416004802100e6080c82484e7047e271c4e7852104fa12dc4c9947919ba118c27f8fff0a2e0f543f68c8b188508fe004893f00e6271c10184e913b6171c11f898102ea4a644c9423f80e60024010827d040615f482482d9050600f4105823f1c2d18c6502807a80e700240398631187a00cc0628905209118c60048cde80e7002465d846f001200842bf8dab0d7e031431891a1030e01ca65dc0091976328c82489d5004215fc16c803d01f534ee87787749977002465d8cdf8042275265dc00919461b3c4ea4ca38012080c4ea49058356241256cd1c115b1316623d8202987b00244ea4bbb88c617aa585c37307ed2aae55d8ae71c6e1904a0449d5a5d2276226fcf8b0a1e137a2f5c649155618f22cec54f1b1e17aa237c46f130216744e389d50b662764324883b1656276c16383011bb22764324883b15ce276c1808047161527562ce89c713b211bc324883b15ce276c4c08df3137a4d04180917b1b6227540ca8905830e011a2cec9d908de192441d8ae713b626042b9c5c719f500ee22d85f5007511be4ec8573138e11bc4ea86c1124623ac9f28dc913461e846ac864910762aec9a084810b3a0ec49f182fb19763a1a2cec6c108de27549f28dc90f42268c4ec85730c9220ec55d8481120a4d044c080a90b3924166e480af134516769f28dc90f42271c4d18d59137a248c45688eb0c9620ec55d8b2b0fb63a0443a90930f0515ce23789d50d8227648728a8905f6440c9a0864d085a20ec7bc8b2b1bb111be360898113b2248c45688eb0b1611bc4e3945b227226f469d89a30f424d043268f37179a20ec41c80af15761f6c23f857305fa1ff429887830832132a2b9d1391346516c3d089812682193441d8abb08fe0e1c4208d670fb62f340578f370b1634ec4de8923115a23ac2b99103082a16743c185311ddd167613b85bb182e264a2b9cb2b28b644e43d089bd0d1216cc14a8823032a273c2aa857b0ae511be4c085230b6a162c49188eb058e192c891801d10760e1c595846f1a76167414b80a10f9e4f8c4d1459d85f6486c48289a288df0b1c325883b165620e42918923115a23ac3fe859d013a11e42378297137a268c17d890589d21a2a2cec2c72246148c32588390ffa0dd44218a5d1082359c41d86ef165616d400e819f034e1b4c00387570f4616744828f0f279e0e6a2cecfc308321672482c5230dea1bc43ab86cd06e624142cec59d0bee08425bed3db0d0d1e0e37886cd06e6132a283c6f50de21e0c374850706112c2e758867b13b503be094812b01dd2a5e274868c90e304ec031472f8b8e2b744288ab110ae1f2c34a869904aa17fc0a689e90f7a1cbc20c839107ed1cbe5e1848501363d5a36fc46b12aa274c73e896a8c4752a42eb88550a9e431c2d743f590ca1f2c5808e9884970694087cbcb0c46215a010c9571326008449f803504960b241fa89a31b1202b45a9898102ea043a1fac0c512ae008449f82c9132600d41fa86df13b644ec2eb898110e205d43dc871d0ea21b840778b0b05223b4236fc3f512ae008449f82c9132600d412586df0b6621c43dc87510e5e15e45f9855103664652438c021127e264c12589b112ae118c6f188711e091b7e33a83f512ae264c010893f049626c436f8a8b08c6432c6f18f05030e21c682689ce8dbf19d41fa8993104e432c60c81870bde2f2402343f59326255c010893f138e06941fa89db006a248c45688eb08c6171c865860315160fac1f48387076621c403d46038b8e069416487ff104e1db4873853f1e02244c7198527072a1bc414c80a30d990fd689d898116160f8e54b874e80ab42d42a7402192da0f8c4ab82b1097a092c4c989b1124622b447580c508c60fd44c082790dbe273c0de83bd0042271c5dd805513b62df4a6c8557063a0e1c30183e09777271c2c594d116fa42d47bc4b7d92ae260413c819510aa076c2d5874b0bde20845dd46df87ea2604062896d07c6255c25e899316e614cc36f8b7d176b202403d4b7d9b5e4a14417c5ef1dfd) (ReplayFast.packedGroup 6 0x1272032c613227d011679a920080870104008802314210106046890700ca019c02180690082011404489090116023c55788fe811f179c73b408d81121b6448d80f511e6023415682dd11de023c48f83ad006618dc485408f811a0ab43e488fb060213f43c78ae70cf602142a6408d8f921b6448d80f511e60234034806700ca01140208043011e2b941d684b70afe247c76d88ff11ea1a442e38e770f42305a047c7c911f6022436c891b01ea23cc4818033121623fc0478e9d121e1fac0c48ae71f92247a047c3970086011407a808f0dba28b23e4c06500ce010c0348041008a1b6448d80f511e60b642f389231cee3c2435b88f511fe2b8c481839708d61f2480845e780ca019c0218069008201140448909011a17e447f8e9d100642ea044c8f7115a241c07a88f30db2246c044808b0bce1b3c4778e9d018e0acc8bf87ec8bcf1b6448d85e7115a241c403891f0fae199c07a88f30db2246c2be808b011e145c59f87ed0bde2e246fb8e2c915b1f5c403891f0cce03d447986d9123615f445688fb05b22b9447b8903127e3a7425d87ed0fd623bc47f876915ce2b742d99477121e34042a8493f8db2246c07a88f3115a42ac47d48ad8fae201c48f8667011623dc19082af0602453a403c6d91236201c07a88f30afa437447d88ad055e23da456c0f511e61b6448d88070afa437447d87d70116023c28e87f50dc24db419088f6900f1f5c07a88f30db2246c046808901160ab416e82d911de23ec47b832106a61e4438b8c8f1676241c1d6947b12051f5e07a88f30db2246c2be808b011e248c73b87d7123e1acc72e865f11de0ab431b88f715c2241c2388d2c8faf39dc33587d711f6022c0478d0f0a3d1f5e49186d9123603d457888f28ecb0b64a46474f8b6a410236cc6d90116023c59b46d9856a23da07ace9d01ea1fb231bc0890116240c235910c8c631acc6e440f58e9603d227ec301295503d647b806500ce010c0348041008a13f4484808d01120ac407a44fd8c6e246c36c804300d20114033804100ca13f45c0808d011e18c4325874f108206546b38b9d0c7a3e5480846378db2010c034804500ce010403284fd1702023404782cf0c6215e43b28f41032a15542a883870b6640449a386368ecb0234047874b28a918c6034806700ca0114020804311ea3fac5a28d408bcf080c485454d8cd639da27ec5e7123e0234034806700ca0114020808f008613f447a85c70c7a13f4410874b0db23faa27ec6310a9a179c48f84fd011a023c3b285510bde16cc0c3890b0c721e8640f876b95ce37ca3b2c54d09fa15440c38fa10b6118c627e81d32a3242742a684fd0b4615422a6c1d3035e074c42a854d09fa3b522a6c54d0c6216ac2d78615221d1d3e3258aa11e81179e0e984fd0bce243c339c5d72952188c42a86308bcf13f42f3891b0ce623ec16184fd0bce246c33988fb0a66074c046808f173e1d343a58793104252ac31e8fef05f616cc2f78eff0d1a15bc2d48a1d1bdd19ce86e913b18820ab416d89031216451447745e78a66074c33985e689fb13f436cc2b111ed19ce15f88f689fb13f40e98b9f0e9e297474e45e78c9621043a68b9e8a030f3c2bb84ad1e7612c227ec8ff0af2246c165891b011a0224047864f1082359c3a68b9d1e820fac0ca83870bce155a26fd1731dc910be8a3827a86c300844ea42238232402a0f1c07b08161f5a062d04909bd011e010929f13b100860108047018a0d840f186cf0afa429c5b9865d127e34ac4b682d90a66260435f81751326118c58d93a51fa634ba0f1c361018a00840f189c70afe0156154805483c7078c4e78361018a011c01081d30a661484111913b132610bc03993a51fa6138c08c876b00f510be4d883bd08c626044758923137a45545a99037184605b40ba87d90bfa17ec7bb4223939e14840f189db0b8e088c8aa8eb11ac5088e4ed85c7139e14840f189b106c2011c0398491070e14f43ff8a8b1abe264a0f1c9cf06c2031402380211a560eb42bf89db138e264c2e3852103c601cc2488ee107ae17bc7f441e380420d84695899308c615fc4e38521075a276c2e380c50b16011c0e988ad11d6248c4de8eb11796043c7378bc319aa21442fe85fb072a0e2c3f5881f0f32305c08883411852078a088c223049a09ec3ad87bb1a4a0fdc08884d086c3011c01081d31346080c4de842f0f420b7427e89cf04a6271c4038acb13260d844c08463145a2efc5ea8b7489fb008421782dd008e429a217c93f085e011c01086730cc510be02380210afe15f44e38993006631cc4de87ed10ae3c6c5e582d91596276a0f1cec9127d011e36c84bd127e078c4c0817509fa264c25b8021018a118c280865912da2c6c0398dc913b6011c21787648a0313f401080c50a021b644c984bd127e078c4c082c502ea15f401e847b175a46ac4b681b3018e0a9c3bc8d1994ba2d520f1cd1904de13f401082d90afa43744ed86d9132612f401e893f08f62eb40f189c715ae171c60b81b3104225b464780c705660a9a0f1cd1909fa1b64062802105b215f486e8993096e367c6e88551074a078c7574d9f8b66061c8654d1989fa1b6401082d90afa264c25e803d127e11ec5d6820912da06cc06382b319470a9c843877889fb1b6425e84fc96a72abc4de46d98db2008440386b9018a099474748078042)) (q (ReplayFast.packedGroup 6 0x28ee020802316c528c60208caa9453008c0209060800701040014a1d80463a82508c0231461283e020906e941b01040118f64876f008c02083b69067008c02088329413008c0208a92940f010459646118082008c30849e98046010483b43bf804601041df478180821e024d1c0410046282209bc041026d00660208023003124fe02093d09063008c02088308763010401183b08697008c1a547378046010439b492380824862068c04101a1247e0118bfc923b008c020950a8e13008c384491b80823aa248ac0231d1924460208a0c921f010498f490b8046010488b49078082008c9f1490380462afa47fc041004632b247dc0411fa923de0118eec91e7008c899484b8046010442541998082008c0cc48ef8046416a475c041004640c2473c0411239238e01180411875237e0118f5291b7008c77948d780463d5a469c0231e2d233e01180411e71232e0118910918f008c7d446d380461b4a003c023000d1b4601186d08d93008c36446cd80461b32461c023140d22fe011804113d11bf601180410df922ee02080231a491bce01180410de501c6011804100e11b5602086d48deb010437a404f8082013a378c0410de122de0208a0e915b01045ed483780463a623ebc04112291b1601186c48f93008c0208d808b87010401185c28f73010452047a1808228ea3cbc72f10c91e2e4b78dd712591cbe6458b8923e6351449a4713881e48ea36cc5210cde3a2c72d42d3929225cc4d782d312bd19960d28a788c6f161432f45678b62112421343e3a1fe12c215cc1b9038a253a12cc25919a503b601182551b6a1e2a075c6671cd900a62358bcc804f0104011846b0cce171c802867710a22ac43cc8c390e5e133a012ce79053a437a011c025107227f445f80230f92238a012c0230e26238a011c023119e00940148fa71efd008e31b88c3057222dc07688bb118e03ac46b802700460f8c90840ed8c6e0ae445b856711b603b40138023004a15f457088bf0e8620dc46546378ace236c0768aef117622fc07582b9116e0b247f8874713fa1b6215cc56711b603b407588d7004e008c01284bb117e18dc45d82b1057118de2be8664857306948f440ed8ace236c0138023004a18dc35c88c301da436445f88bb056e319c59082a681db18dc35c88c30046009445b81751efe1ee438e80ed057222fa31bc0eb11ae239c31b84b71196231c3cb800911a629cc3358da08f2f239c465827f28ed18de2b388db0c6e22ec3cb88d3118e239c335856711b615f407588d70b8e39bca3b8c77119601946864797801242ac35f46378c6e230c35b88eb11ce199c07588d70b8e3dfc66a87b08ef338ac89e463781d6235c47385c7068209e435f800911a637cc42c8d67182e231a075c0eb055a3c2c31b87788bcf16dc73740eb8ace236c2bc8ae501d6080c46940eb8ace236c2bc8b9b116e2b944658023004a52d43e8871d015a03ac15988be8acf159c46787970bce156401380290f4214a429088df11ae27dc3eb85690bde201c2fc88ea900f1aac35492671e691e869a587d711ae20346c5880b15161e844638567119e1e5c2f3802300522b8c7ac88ca8faf20346c587970bce22fc78582ad0562373c45d479791c622fc15a8027117e00943cb47c9856a1b660128027054d179e3e488e30db21f5c2f388388faf1f2432688e28f93009c3e488d70fae23ac8138dbd11ce203435c8d8b1186235445f47d78f92235c013802900121acc46988e71796215c6458b468f93009c01187c911761f5c47580090d661adc46988e7118619ac1618cff171d1f5e01380290fae239c33385f919dd1f5e3e488bb004e008c01486b9118617e4161856914a2319a3e4c567119e062447387c911d6199c76288c68f93159c467857f28ea22dc0c488e70046009400486b711a6230c3358175171e0b148bf88568f430ab478547138c9a1b6615a88be8acf009c0148f7f0f5e29d45c285670c863f9a31bca8b1efd179e4fe8f0a8b2748e44c2454d8802018a070cf5f019a28a2046c7c307ed0226044896a811754bc56e406790924d8c2d5406580ce15f43098af100ca1a443678d8900d200242b783b3011639147388cf70b6613f40ca854d011a03822a6c9af1a9e264227ec55506fe2992046c57d0012184c578806500ce1b3c034808b1c8a15bc7388cf70b6602343488d89076619ac33b885717121272046c97312be26944ca866b1be60abc180885716a21f2c0ca8f4f2411022e3488d890012184c2b783b3011a022c3488d890c2615bc1d9800901eb12743ea8b8915ce1fb46248987011f2f2c4c4408d935e26846d380a681172694335843a81131c4c4b140678afa184c034857100ca06cc2b783b30112019c4d78e1912d5019e044857d0c2615bc1d98571036601940048067134a38644b04067811215f43098af10ade0ecc2b881b300ca01a400480670116455c4ac81750a321fac57387db09960fb46f985b319ed022e044857d0c262bc42b88065036615bc1d9808b1c3225ca045c0890afa184c578856f076615c40d9806500d200240338dfd1a1e325a044c57d0c262bc42b783b30ae206cc03280690012019c495893112662dc449e406780ce24cc335893c80cf0224335806712ea0ae44b04089935e25fc4b580c7057223b2034c56f229a164a033c6410cd626946dc896111d2) (ReplayFast.packedGroup 6 0x1fdc4008b2313fa1b8440f8be3001e231c45a4285855e18fc6448986826304c45904235870a01ea0fdc08300fe143a0bfc6b50d121a2c0bf912f046a26b40fd85e915e6178c2798139133e25a435786a71fee0a1416b8ff48d5f456c287844d240517a635a817f03f644bc11a8c450d161a2421885e904763c347d68c9a83f72d040fd423596863e240fdd4230d5905fe62286b50d161a2419a817e82bb08d40ae417f8d6a3fdc00489b913a219c4218817f13862bcc279899f08d6272c29489691cfa30ea0bfc9d1139617c429485b30a6636ec2f4823b03f625a4357817f05ae3f5c4a946afa8163c34357415d801249040ae811c988b1ad434586891c860cd483c85a30d5530ee790895305ae24ea604c6b5066a423a5fec2eb2206449c03d4bf18fb61f525edc2d91e112eb64da85e713911ea63d486fc974b013c3d14b9f903a2ac46f04b959a16348a5bac42d16e73ffc66e4b639b4644f405093531a452d4e16782f4902f17bc2fc89fb0041175637a88170ba92d1e8d29292968b3da44b9898515b3365c60c480390063062568c5b512ed2ace10b8dae9487006c2894a13a1e21acc2208c99226d27960b9816d148123165f78de090e3018471443ff88c60ffa389ced5074a0734041807f17491c068e084b08b8719fc9a289f484871a341218dae8b7b118c6608c1889d7020c0e6950e89cf258c4ac8929128247644ad44e1936638844b143f987f201ea245c36f00f5110628784410ee90ffe4bb81751a590fe61e78ea6866742d424a430b926e3f344da420584760812170c8210fda2d540d08c16839f02cc0a041a182da242a082c2cf05c103fe0d0830521f501e61858079075e0fe203cc30b010a01e408d807f001203fc19983ff02b2058c24584e110c62b9c3809231251237e40e7848f0206041416e803e89c3002401092312699122e185811b00fe002407f8333004248c40428079097a37e49cc928887ff01fc08d830b01fe0ccc004808500f202042728a13039e0024918928910a22ac4004934d0041073e01089d31bf2073c4bf896b138a42a415784bd10ca12543b480a105323b249bd4333a222311481240ff81fe0c2e03d88c508163e2c82482170f66090400d40ff801201e4042814301fd08be521928881ff03fc918830b11b208ba185c1cf12fe276c34c8ab3174d08be07f929124622b44117927d130108be94892311d2a3bf43268e4f10760c0457388850b8503fe4ec89d70b7a4a3c6b48b94810b01e408d80090666122c04284e124fe311427484e70616490411780ff02f605544f284b507fe0d9427586ba8be7274415a896689d7002432a827d09d50ffe0b482ad07fe0b6432d84eb9dca1c4c4f943ffa4620ffc7b7928887ff318c4eb40ff8666046c04284e109ce490493f822f09160024274808109ca284c18581671f360d8c07c85f313c903e607c80f309290216245833300f6046c0ac84eb1f1648341ff849709220214882924100ba08bc05a80ff06c513ae004848b02b20ccc08d807f00f213a482484e7061649041178f9b06c613ac0e682d90d7517ce32c86ba89d705641b180090a0601fc27586bb25163eca275c00909d60b6c4f9840f24f113ae00486ba89170ccc03d811b08163e2c76b9049042e4902170c5f313a101e603d8079030e05865029283084501e61d2807902c2046c170808524fd0b866c790f305c1021603f904904363e2c24b801b07fe21c203cc11b00fe0214824927f1f1642d424b807907fe102c031821b0276006a042d0b5023602146c7857f05c30ba42ab824122ed0216004802102360c6c0b283331b6e13846c784e90af215fc98d940701724aec646929710ca214464580851c45058608d816524fe42d46c78a6302ca046c93f82e1216a363c8798495066605840ab8ad91812130a170c11b06660594270927f0916123c6c784eb21e600fc17093fe89d7046c27084eb01692876a2d868121aa440a43cce7512a60ac44b447079bce239c5a4429d907227f415f883311de38d437e40ed88f612f4496887901da1f545c48ae70fda219433d8fdf143903b659d84711f7e42b473c8f2901da218c4348ae714ba38dc7ef845d1e3103b6066869904aa03b414e86fd0ed21c1c366818b052a0a6418380b081db1fb40764b3b88e24594632873106521f543f588631a0e03b2046c7db15ce1b8c33b867b099e132c2e785cd024a0de421e804f01191e7e323802125aa21945c48a530f3e127c1a3873110d22974992849d282221943e58bfb106d2cde4da8bd1130d1e2e3c58984965b0df4368c6d10e492c8675e857f11b92c6e709899a95df35c44d44abf93fa28aa557c8c3115923a64a3892f132a23a44c14aa1917622b2549c9bf12ee1ddc4a648e9877a06f406382bd11d22fc242fc85f152624b449a8927077a1484a174a93818e2a4c290864518ca362c3ea82a723e606f44a24a93929a37944c44a79929e409c4a64111935226d449b80c703f101068b491d28047008c020811093d701044f54537808214da077c041004603ba11fc023008208fa539c0411d111e0e01180410f05141e020850687eb008c1fa40c180460104060424d80820932532c04121f92946011804122e9180e01180410c05166602080230b312906020802321890e3e0208023071d032e020802301950cae01180410655))) (q (q (ReplayFast.packedGroup 6 0x322c08389b31a8a115c2f782cf137627ec6e0831b21c50ea6142899702de261c08389b3222a24cc0e9889515c2197c4d282ad05b225d44b08db91bae30a401087ed18a21c5c6478b89026e166c7298be520360a9c4da80a30636423c1df89b70b6a3eea0b7c285132e041c4d9816f13760eb435986b9134a00844ba842912661b3c4c38e83136905be3b289b50afa0ea40b74765820e26cc2e38285132e409c01086b712ea33ec42b885915ce31446458d6723a234541c38987020e26cc2e38675112a36b460c8765136e17bc4d2913d0e6e21c4a258777884a16a23b2c5211b8a44d46a2816d02e622dc5284737896e44f4243c8c909f5115e083907f13650a1624389bb020e26cc2e38285136a115c4c34285850a24cc2be873728ea269239bc987090e26ec23d810713663a7c70880650171121e1428933020e26cc0e98987072e121c35986b9004225d439b89b521b242ba39bc10713662f5423183970a4217e48b585c90dba11fc2e2c6411d89121e1428933130e041c4d98e5d19e626d463789a4850b02b408389b3130e3c7c55d87eb1a52041c4d980ad130e3c7c3e68a3304ba26ec1428d7f0afa26d212ec6470d720972142c7cb10ae05be08389b30b8e2b7467d80210eca25d2083c10712ea1cdc2bf816f0d720a144cb89bb0d6e3ac401088950b8a51d4499916312c20acc8018307060a121c3f6885710ca460c07b8f33115a22ec3b6c3271fd91cde39b91ed0b891cde0b7810712ea1ae435b8ac1136917160b7810712ea1adc4d286b9050a265c4dd8eb1130e2de441a428582de041c4ba86b913761adc14285790caa20d42e286cb8af201ec55b83a51bd204f4817920e8b8b05bc08389750d721adc4dd82850af226d44c38021136e2e7c61d428582de041c4ba86b90d6e26ec14284b7106a008432c8c31007a24cc8618a270b8a25846dc89b71f660acc61c81b319d117160b7810712ea1ae435b89bb050a12dc41a90c30cb230c401e8a270a1a2694499807b12c203641d282b30a9e3d6c7d0823507660f348df87750636045c0bc8166850b041c4ba81e59a7e430a083c16f03ca008435989bb06820a1405c85c5132e2edc083857f00ca51d45ec4107820e261a27ec1cd1add041e0b781e500421acc4dd8301050a17144a586cb0172258439b8075032a154427e8e85020d1cde843876c8d970b0c0b781e5004209e435989bb06820a142e28997176e190418086550cae261c23186a902d2484c0508d4a8d533f1c28f45c582de079401082850172015486186a90caa171202ac57f00ca0152354c93302de079401086b31376252c50087910f26261c3a58d911ace118c40d45c5850a05bc0f280210d6618fc4dd8301068221dc4a582790586430c2bc8657136a261c01f896105ea06f42f7884f06361714358815921ed17169098109014202f456f91ba8883231c28b4285850a0ea642d8a5d0f810a160b781e500421acc5c789ba84eb09d44b041e583ca26ec3488eb10682366c9b58b8e83cb07940c4894b07520a144da43a983ca06248f641e583ca26d42bc83a90bde0b3c72285d70d950ea60f289b5134a0ea422086cf14a60d044b08d9b055e470c5c588650766323c5948762888324cc214cdd712c10ea60f289b50af2252c33980b90d2a219c6b390bd130d07960f2894b050b1ddc4b041e592c217e42ac89a51bae470c499886510ee2e245298b3682df191c1d4897502de00844b08321088207944da8429050a17142fc81890d2e36e49d3442982de00841d4897513763ac40f289b512c2110449983210bf229a434b41e5888224cc4b0816f00420ea44ba81e51bae26920f2c579088224cc1d4897502de00844b08321130e1aa42148673129626dc0f2886721511aa61d4857915c2265c220893312ea473c4dd44418d5211044da46a9a97e0ea40b7802112c217164ba8777129511062208a8c82df05bc2e2444189762eba0b7c00d08820b3c4b085c50af227b44db83a912ea225435584431f5a26945d7814311a224cc4c38f710fda1fbc38b8b891ace05bc73583b90e6d17164b08441136e26d429483a912ea0b3c2e2894b05ea261a2e2c9610b8a269422089b7297e36e460e89868b8b110416789b70a520ea44ba898705ea252c0c4916f137511062e2867d0882201c65385498c3615222e2c57916423612220c5c50d521ab430c833d0881171633e89b5134a0ea44ba86af0bde261c1de84632346389c13c82770fd21ebc22e85c48d5f1aac85985a88753258435783a916872d0c6934c3b936e0b3c2db8c18968715e44f685791c9244b422190f4964327b484746af930e0ea4724894b136a06f4357850b134a37941de89330a76294c7d282928d5f26dc35789b5137645bc4c346af8752392432386ae8753191c59083a913692c864dc825d15833ac44c38ec500410ea64dc825d1d623924010857923420ab416d893312c20ea457089a51b722fcc0d98e19054e0ecc6478eab10ca31521d4ce490af20ea40f546af950226e22f4c5b51c3d09764dc914b161a419c01085b30862317418d825d136e42a44338d671dce261a12ed067161a258418781312276390c2ef82650272097416d8ac0850b0a144b045e3a3c22f42142c9b9017225d415788950c7e04c44d98b7d1b92265c132894b034a09e414282fb05fa0bfc34485b30a7e) (ReplayFast.packedGroup 6 0x354c4d741079322118c1f886cf020e12f44aa89c51496274c3098e2b1cfe22d42d98cf709220024212848687e326444d083f112aa015403289c513a60b3c67343f19322268400484630a2e05bc23587ed0fde1f2c6b3847f1d4a22d41c385b31ba10d2e02a8955132224f41a5897f185a26442b089cc8697264449e805512aa118c004816f0696273461289af0a16274c1f8920f070e25ac7828b6525250fc605c800902de1b7c4d0434b8d6e2d0a083c579020e01543898bf2820f15e425b84aa80ab15fc0839475127a01544d0800917b605bca5a8abb0fd64642083c00902de01544d0846b1322041c68d92d6820f26bc004816f00aa2684235899117b625fc2bf80650172274c1678c490fda1fac3f791210f96323c3ed8d6718a6132c1c383f112d6220c5f2834a80ab2f6c2bf805500ca21ec0834055801205bc1fc89af08e24b5c4e687d500aa208c4e943f98afe12dc60a9204820f00240838c1507f226bc23891a888430f34901435f93ae27444e585290be21fe21aec1fb0d610c562bc8613189a13f2141c67d0aa108c605480af155d078e5e981e700f503be419864e8157167c60c89448057118c60c934707d500663fd913b03c60c3c11180191d26263c76289ca803344ec74d802b03c60c3c1118649108629740558daf042e19fc4208d67147a0a0c4c389b51266225407784630bf20b348c1863b003209bc4d98243046206ac2c34283993a10a2055c30f0c9221046b382230ff644ec9148f7d0b6602ac2a3422389d2088c9e3424d88c6262a077c30f152e261c49984630f2902ae74d81e32276192441d8b2b0b0200ac01e8421059a03bc18a824d023e02ac4fa93c71b5e0a0c10b8c85048509361a0824c862b0c541af835d239910a66ae898a884319bc6008936849b19bc324883b16463f7407781d318020b348fb86491086297441c8ab11082359c4c584631832437c2f586011c7a1174488816b049a089487d832a81df0b34324883b16463f744218b1f165635744c589bf129e118c0d280350bd6238407741e3a2761fec4ea402b8ff644ec1e5802b13b2264c4e789b10c92210441c8b9d170a357c81b8387137a1f3c05989f503c500ae1e5913b084210a42fc802b131e2624654823114c6261a015d13b089626b44e1802b0462298c4dc444b8bf2300440c866f134e0c3c8b089a4885344ec2144421a2761084214c9f91395108689d83410bf210844c789851112192460087d3108220e43208a3d15622e145418dbd26521a743dc8251029e0caa210c5f90ff644ec74189ad0c9232a442089a51ace13a42108c1887bb0e9c90543d59ce20f5422785a887973a6c3fd84b90b860f2c6d784f109d21a0c10b87b3089639c42038a4309590f2e74d85c30ff644ec91443bf8796372a118c7fb2276175ca54854f074e0e94215902308963df41188dae85970b2c4ff42898b8e358a123c9af134e27cc5e58f608213054c0ad8108846f001c3d142098ce217c472c94e30c6a091c4394207840e08dc10441afa0d6143a0b7c107136605bc4a5828912ea06bc4db82c3859e40d20d7c0cb035e26ec3598dc9035e26ec06586b3077e2aa408f86890b66265c0b7894b051225d413c8107136622540d282c307ba0bf44b0842918a21d2c3b48fe31e5a52742834429835e26ec06586b3077e2aa41448975020e26cc0b7894b04f21a242d981a505860f744b082fd023e22543c8882117c6315c45a88c70bfa2f1c4da43bf82de252c144897504f2032c0d789bb0d66041c4d982fb077e16cc0d282c307bb20443c88821197d0efe08389b3019606bc4dd86b31d76293c67b89b50a420bec144897502de252c0d28961058609e441288930636205a144c0cb035e0efa12ecc2f0d1106be0d780cb04ba05bc4a581071366446430989b511c6258212ec25d12ea041c4d985c707b909764ba8107136605bc81c894a835f26dc05c81071366171c0b7894b17823502065c02102de252c08389b3058a265c12e80b91d6244ec4ba80cb136a4d7c4b040cb8172372489d816f020e032c6d7867f0d0606ba12ec25d05110ea684386028513008408389b31376261c2e3924484eb17fc45f425d84ba25840b78021129625d415b8275020e26cc1909141136e09e41628997075236bc2ef8429069a0bec0d7c21721de0a240d7824288530c843c68ab1105e1a5a1d4c16f0042252c4ba82b706420ea4581878c875325d40b7894b0042041c4d99141136e09e416289971fb20d3449982fb097a4d149e340cb820e05bc4b0894b1366225431f825d12ea366c0d282b104f239cc17d82fd0d1a16cc29f87f710022c8c55889fd0dc2207c657800f01950b1601082c5020e05bc33a89611366252c44a83a90c7e190412e8975034a0ac45618e4104f2069473982ff05fa0ac43f883990a0e1d243a38abb13fa3d7c82e89e887530084162825d1b360ea44b0816f12960ac408389b3034a11f47a443a992c205bc4a58021058a041c4d9825d12ea22544d142c5937611ec13f8107136651dc4c342858dd21bf20b7c3a90afa26d4142899702de261c08389b3058a25d416c8ae3134a3a0c22b8021077f452c4dd42c5850a265c0b791151266261c1d4857d136a041c4d982c5185205d43f687170852269474183bf004110a62be9115096e47c45ba8b62877f30a43fa86e10fda)) (q (ReplayFast.packedGroup 6 0x536013850708d605342d98d491ba10536010867508f609fc12a86950d3211ac6f9900510a210fc3cc84cf029a22fc39084810a83026c68b4507804211ac33a847b04fe1f1c3e5879910ae2b7433d822d099e04942d984cb08360fb434c869504aa05342f78591087e16a45c0402798b2009c0b7408f92b628b44b14027804219d423d827f011e1a5412a80270cf62b7411685ff179603dc4b18db31c6e23d2013c02110b629746248889004e2622047c86310d22b9c52e8c49011d14161678ccf25110b1610182c4895703640b344a3971e256224dccf711b111f6496892f126a459ca374185826a06121ebc96712b63ad44b242858af2141204ac7d517122aec4328a09090101567fd8255117d00c604a820300aa032c4c88095006227145f089a083cf18040dc871a812b02540f384b707ae46c466e41e7935e0f5c04a893d0062079c4aa857d050a0b644c8803d12d6031c56b82b30366328a142c0950509079e02a89af07ae276c323847d0bde041424d807900f6102c46085b10432079a24dc05513b626bc23e85ff0c0225ac4d78055019611c475881d3012a24f44ed8031138a22a415e80c71a0e21fc3ea8329165622fc9bd8c650532121e05188d688fb025449e805513b625ac063847d01963ac40fc447d812a24f44b580c7057a00c44e281d300aa276c23d88a908fa21944338c51191e2e246b384a3093e3c0c24d864308ea11cc0dc81b5212e1b2446188bf0f364dec1dc839b0a8111f64b58031138a074c04a893d00aa276c1eb8c390d2a274c31f864100f2316c03d87d526f62c8c2a0853f070e16cc87781e687af00c402a89db07ae13d222bc5211732324a1ebc055139a277404a8463006227144ed8cdd07662d2c763880a812b25ac01889c5012a1b3c4e6852100aa487c88a899103a622a435f846306820f5c0658eb11b0621944338c8b0e62359c1a88de711ee42ec113844b8ebe09ea1ebc095182a2644367803100aa27344ee89c50a42487c25e827d0d8e112c5a483b3095a2c5445592170b663064410823518a20f5a225c9cd0a4220146458b2310420f5c60c85b316d601ea15bc8cb0a3902564b58955056200c44e2937b012a12f42258b2b052a0a6409582b6889731d44c842b78062271402a88a916462cac3ed8ee3053218fc32180a1092a0e1c78085b3146207fc48180cb03c7026c2674095897a197461880550d7d00c604a803100aa37e404a803100aa0adc4e686bf175d02560188055012a01540f180cb13b600c44d78991069731240f2c7ed0fd22e245588e2d2202441a0f1c203056e27340f28c31007a0d2c16c8a27010a078a1a5c20303ca430a15bc03100aa27720f2c03100aa15e404ac9dd139900c604a8203132202540f28579006251d449e805513423cc416241e580aa09fc4ed8ec5139900c602a8579006212ec5cd8917151900c64c8895508c624f401a80311ace2e748fa83eb07660e1c7558dd10bde446a018c0311321025625b82b703ca15e402a84b7056e34fc04a82c980f60e942bc84b70d96061c5b542b7896e264402a89db12fe1afc32e8a8d0afe273490f8955217a20745cf8ab113a6360c03d818703fe2daa142c0551bf107762908c650e5240b4402881f102a379c1044107856e202c40687590ea21b844268be3050901564c8800902de01541a589c5020e15640ee86b70592142c93683f9134211ac5df43f995c62b8416c85848593077402a834b138a041c2908991001205bc4d784711f4a309a0eec10713220154231800902de399c16489af08e20772164c00900aa0d2c22b897f020e15644c8893d08c60fe41648d970c650b2625b926d0592186430d8775172a47c2164d26d00121de416484b70895115e4d0919116da3a921fcc2cf0bde12dc3bc83f9089710b48f843f9859e17bc00482c99c561cda0eec5e3135d041e4e6899100aa0d2c0ee82cf24da3fcc4e6810700aa24f4004816f0fb21fbc8c886b722320b2430f8ae11e6a15ac81242c992d6341c4d741dd80aa0d2c49e89910c2607743f79119232107760328955006a2714231874d173a0fa41d990f9036625549bd82c903b9041e4c880550696271449e8463001226847528da70f9a28cc5ce88f11e0a274c032895480ab2644004805512fe1adc29d82db1342041c4e691a1138a3a943e68a3311e2274c1f8c6132231041e02a897f0a7626844c886b71c3a300c4d74055932200240b78107139a0fc44d0846b089601544e28ea5177e2aec3f58c7e80ab112c2f783f9020e27344c883f11342300c4d7805513ee16ac2d492b51165112e08389cd132200240b783f11342300c4d784bb08d6118c225805512aa00fc4b590bd056e06f4636444b932227147528da7177e2f543e685c91ace42f436e43f9820e27344c883f11342274c16785291a9a112c4e243f1820e2734004816f07e2274c167852907f226bc916847118450fe608389cd07e2274c29482cf1322118c1fc844b80aa255417a896a87f3274c16780b9001205bc45489c524da18cc410881f104e314464586ef14ba2d3c5308a7104420fe479a851b048a27921fcd18f20490fc608383f107f210a62148e2b172a436a214c0090e6e44f40308425289616a490b86191e6a1dd406a8a6a87f30fc425e8107001227dc03d83a5156e21c450f43f19322041c4e6800902de) (ReplayFast.packedGroup 6 0x12ec129894f2662160c0b6831d12f2253c13c898b0ca6296ca0886108513006c0448027001205bc2358675203e142c70387cb10ae338a0f5c1450036009c004816f0cd6308425189590976216442d82531ace29744a0827912b61f9c63f8c16828b009c004816f011207ac35b836b0cd60514013800902de02240f586b705120dae335846b137e22644b18977058a0abc3f9885710a221740548c8f0e621e64370852b0a5a1b3439184cf0a82051c18f8b0e84b322fc069901a83d7006c013800902de07ac1b58259131245bc4e0850b19e6489c4bb436b83d6006c013800902de19ac235828912c6253473e89c1062b329c2a491ea8513009c004816f04b311ac290866b051107ae0448027001205bc33589bf028b51dc4c5401b8112009c004816f0cd611ac33a801b01be07ac12c866b08d6051442b885110b61f2c5c4879914ba1c0c2658c490e620a867cf8f5f11fa0dea0a2c66b171e2f2c4df88991806051212cc24715de38c207ac2b101e907ae0f58027001205bc12c89730602106c4c24259912202244d4895f004e00240b7866b08d61adc5ed898525ca2524624867d214a06f43f687eb0d5e322c04685ef0ad107ae0448027001205bc335846b03d622744c58c490fda1fac5c4808d1f3d07ae00d8c030a66037c013800902de0c5444481458cd611ac0a28abb15ce1f6c555847f1fbe03dc2658373174a0e720a2c66b08d61f543f5814509021f2c0ccc8571b6a3f7c9f541458fd61f5405793eb060a051200dc19908f60224013800902de19aca5a87c70fa21f2c5c2876f10ae2e3c47286b703d644646938fad06d6257c15082fb1e1a096400d436b801205bc2359499264d07ae013800902de0664a5a87c7170a11ec33587cb10ae2e3c4728bdb03d609fe27089a683d7009c004816f033252d43e38b850cd611ac0448f2f292d0666498808920e624da0c0c00902de11ac63287d51ad503d642385212122069463287290c8a1ff4a3083c30e921f544028a330ede1f1c1cc8f291f3a50240cc408983d609fc07a847b0302009c004816f0cd611ac33a8f4d011241a44969477126907ae0c0836b08f6009c35b81ea86d714cc07a8181004e00240b78bc5062b0c040a2427f81ea0604013800902de19ac235827f0a662f6c5e290b9171e24c442b885b0f962e2452e837b0e6109fe013806501ea11ec0c0800902de19ac235827f178a489c94488570f961da4240847f281e241c03b427f95e2009a0c0c0f5004e00240b7866b08d60604032831511b22bc433a8ef704fe11fc8be9226862b06040138bdb00ca15f407a800902de11ac23d867510f601ec28883cf070a187c1c3918d08fe02f43e887cb0e3a215c3718dd48303009c0c082638d6e3e420c0c027001205bc0c082cf06d615e41314181804e03d42ac800902de1a440c085790b1619d42a1847b0cd611ac13f8089058a215c42c885b10ba1f2c6b38a5d0dc211fc2c894110e1e1844a8a81751a8d06060138613030214442b792750b3e37b2131c181004e098c3098315094e15ba131c02701ea0b3c21b800902de10ec13185e7287a24e47608950887725bc2f3897a886f3e44013436b8cd62364944885906bb359c05541819b2a03d6013800902de19ac235836b0d6e03d42bc857d0a8e184c162885110b61e6452e84cb18920fb4638909a81eb009c0c0800901ea01943098ded0ae20d742888f352a32159a1aec35d039903d6013836b0d6e1564004816f0cd611ac07a94750876141c8cc87d50fd63124444896f131a2e3c8cb85b7124221447b58d650f3232ea07ac2cf004e0dac35b8181001205bc335847b086e03d45cd8e2f0bbd03d6013835d09fa03d221bc02706d61adc30f8437004e12ec0224437a1ea03d6013800902de19ac23588d901ea10dc13f436b8302009c004816f0cd6423c72e8443196e2ebc46c843c84730b6c1b583670472382221ec5bd186d10ee23d866b08d6002433a80f508760ecc2b7861311b24a248028d6510ae216c21e87cb171229745fd837a8303009c24d86a3001205bc335846b0302178ca3a856f076603d428391990faa1272283c0270d6e25cc4c283010a0d03d623d867501ea10ea2f1c181004e126c351859e8bbf2364737909a8b3f47e42b84181804e126c35286b7001205bc33586750af215f432b8655007e4ffc2a38c610eea167c50c8181008a45422cfccf7080e01ea2c8c0ab0b8e262485e894c8a8f15f42bc82cf2512370c2a3449b804e126c00645478af2151a24dc0270d4e44640b28e5d004e00240b7866b08d611ec33a833b1f221dd45d7844904fe10ec07a84370b66126a21bc027001205bc335846b0cee401442b885910a2216c1bc87cb1ace1e6452e848108fe02ac2678fbd01361064167858b086d151e46c80aa8a0f009c004816f0837535486041458cd611ac8608ccb10ae214442d87cb0f322974240847f0996133c3288c4906e605141ce879b0e3e15021bdcf9f16020dec28b410f92ee043c4bc42c58cd654bc6f9427f92ee51dc4b7414da21224b2013c47b058a00840a6886315ce2b7433a847b04fe11ac3ed84cb083619ec11684cf024a21a452e80270a66141c00b8373009e1e8c624839c8a0f053443287cb17b9053623580270cea11ec13f8507029a11fc1c380210d2a17bc72f867d0a9e155c2d5857f10a9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b52164c2c901960eb44af86b91d360f5a164c08f1252032c1d6895f12b205d428c87ed171235aa065c08f12522574019896108d6032c5b4895883b71fb43e5940e81972574047801b006625ac4b0846b12ca0b644588acb21ba258c065895b09822efc2858a348197256c2bf896312ca25b41d18e83075a257a048c57f05b236645658d20811f02440ed895905de195c04784bd159625ac065857912c6171c4ad853b058749144b640cb811e076c4ac80910a7625b41778657097a2b2c4b589651a42256c54d895f059202441778657011e076c4ac853b097a2b2c690895b12da25ac4b380b71d96032a0edc34101220bbc32b808f097a076c2bf90a712c6256c4b284a112d61acc1d6896d1d06257a0edc34101220bbc32b808f097a076c416896505861acc4b685f90fce20745588e6902de4c049d242c392b6118c6b08941068222044b580eb06022e3c42c885d1ace1b843f38913116a37fc21d85cd02e622da0edc94112c6076c161896a85df023c25e84e10cc5076e4a0809112c6076c13c86b312da023c25e895b08c60bbc4b085150bde3bfc6d78bb4812302444ad42c381d627c20edc2c312cd02460478e97097a44544a089590cba02444b581db0af2258c5258dc912cd076e89c85848123023c25e911512823a5c4ac865d0cea02444b281db25ee259c1a5869115360b244af434b81d625044ac896d171e160c42c831b1ace32dc3f341db8122023c25e865d222a1612048c0eb011e12f488a89411d2e256432e857913e2258a047c95d0122256c231820312c2145c5b6808e812302444ae801b12d6256c0ed86b312da0e8c2bc8b9b12be080c1a58960874725b44b28033190e25820edc09112b6257400d896b0cc24684a5f88dd097625944b382cf269e257a048c95d003625ac44082ad05b60b744ac894104f2080c4b0846b07461acc048896311ba256c16784a70fce15e4410882712ca1f2c3a58a5d1ebe11fca04870f28220e4c1c48a0d0fae076a048c53312ba006c4b583a30d660b744ad8463094e02442c28f9912bd0e8e4ae801b05b625ac16e83a312b5138616e894105b62564270896b01d627c4861896289c312f432e84e109fa141a270c4e909c1141e32382db12b20b744a084bd0cba2ea44b689630a6e141c2a385ef0bf2420c4b2454785b6256416e8941250a256a29bc967020a40d2283c4bd0b8513f64b084bd175225b433782db05ba191c31181050fce20745588c3f2685138625e83af0b862b4a1d1c96d08f631243f687ef0f96359c3f382cf0bf2259410183a3011e2582253c2dd12820b6c4ac84630cba12f425d895d12be024494289631d720b3a250c53312b6256400d895d0cea171c25089651a4200244b08bcb1cde215c42d82cf1712297481b8c2912be10a449444a192b6171c4ac80eb094224a40ba89ef09472b9c6e244a18036257407586cf2309126e4cf846b104512164a5800912ad110e53d88f6869f2114370883913fa0c7c0a3834e887718b4528834d02920d52008c011002a078221bc2b9001226d463c899a857325e4004889d086e266c8bc801b139a1acc09882cf16d224dca5f894f131609e485e8821104e1f2c3a5876914ba120423f870f2822259405480af07260e2415788fb141a22fc15c81da886f25e400489b51eda27343358b8f29aa262a20dc27b07ab01c43b042a9939a29dc6f942899086297441c8ab11f61043e55d864324b211fc2408375072608c4298852d1391014e23890a2804725e44428053130200240b7866b051225dc0878bcb0a42171c5e181a510b221446b3879912de118c7378c17072a0e2c6d685fd0bf6008a144c97900a62604004816f0512006c4b884b705510a260298981001205bc4bc8289055325cc6a9896e8513014c4c082a905110dae15682b11c36250a154c00902de006c4b8896f055225ec63b85e685530e9c1d2800905520f542504289803625c4004867509221cdc43892b280a719d400d897112f21a443338f230d7e25bc54d897315c215fc164805285072a1c7164057aa26015a11cc1a5293907ae03385a90fca082a0a6c9a7129227c44b94145859e50149444089802e004c242403987ee132a013c6b7214a19f43578fad0d4e05ec11c401b828a006c0448027001205bc1448039203e142c5ed814d296a1f1c3e68abb14ea359c3f5921d18924d5a01cc289028a006c013800902de0a0c06f84bb04a607ac01c82af0562250a01cc66b08d600e45c78e371fbe19dc07b896f110a1b5c4a185b3116e118c396836b08fe12041c383890462155c2968855285e16ac03d83b30c360a2a1b5c1bd0f8e2aec4fe87eb14560a9c28f814f02ed00e6335846b10ae21643e5874b0ed21cc46b38a8f0a5614b401c896f128646bc4898231090100e633583010fe602a436486e70836251401c8c6885070a240a28027001205bc335846b08f6191c3a1836b1ece10dc42b87cb0ed21cc414194b5233611fca048f5f00ee14ac2bf892d07262834493443788f619ac2358b8f1c6e19dc4b7892b233616cc2e684631e421dec3e681950a6e2e747c3855685070224013800902de19ac235847b0f961da439894b5233601dc2948195050624e21b5c4a3169a503a144c14500360224013800902de19ac3488965051225e45c78301055e473c42c885b10ba24dc6b38a5d0dc2) (ReplayFast.packedGroup 6 0xbc40ab8db70d9616c41c18407204a0cec289415780f60bc4173855b02ca05bc18d802b03b637243188021067e19bc34c886310ce21ac3ed8d670dc2055c0e7867f1b5e499c2d585af21ae1dd42f7862907da0e0c0a18dd10996134423884791122269c4b982af00b2223c0d981150aea1c7c2be8a310155073e31880210cde1a644348a5d10c61f6c4328769278e05040e780a10e860a5c14c82290dbe16c42f78417192d1b7e1f684cb08e2325a0abc15721ee12f40c141db85e2156c0b2816f006219ac0ed85b10b5e17bc36585b3067a008434a876b10c5076e03d82f10ab605940b7831b08020e04203833b119a0084018866b097a1d0c34c81db10d237cc52e85b30b5617bc64b8fdf082d0cee19e833b00151b763f980228ab701ec19a8021227600c4198840705e216c42d785ef0ab51b5e25b8ebe8d97436c85841658d960cc460d8409209213940b288608d9701e400490b120162414824457f8afe15f4551441788e219bc88388690f8a132c2678a5d10ca1c5c0fc80e50a32145c0908e91082e1c7c456445388a61dd2363c0210cde141218cce3f06320be2357c9a7132a2f844c242838506437a353d1031436293c2d446a39f760822340c4911866125a1aec35d10cd19ce48582af06aa545417e8aa08cbf00844ec465187e60fbc5574623832a3de2163c2c710e9180e2fb94248bd30bfc14b45e7834a007c1658295025628c21eec68d05f60f7488145e39f062b72016c02d175514e63218539164d0e6e328839a8bbf4c5c0d98ddb23190b06160868c8b3f184c67b90ef00f60e0c90145918a561574461863308c222b22b8cdc90cfe15c22c1c68d0ae32acc2d5456795ce45ea2b0c3351bd915261c3823483df01ec0f6c3cf0aee14440f781ec8a8f44bc79a416f82de26e464e89868a87231c539851c8a6f1ad48978b4122150d6618d83311caa0d62283c33521c2349a27ec30f0d6a0cd469386ab144a3eb2273c5650ad214ac1e2415d861e1fec35a833516ce1a246d784f109e60572270cca719424112260c22704f5129e35a8a9889430c142e787668877114498d8512884711642fd863287af00dc36486e682cb114413581650ee90ea602f83a723110cc61988fc487471734550434b863e22fa177c6c3211d0b267dd82a2858718d47e18910845718ec31a822b083e22da125c52d0d99088e4e780091369086e4d98009138d07ce00d803083cb0d9c0f9836883b7215c4288c8f15621a649cf40ebaa32086a065c84314ba0a24799832a818308643ba40918d6a44e2047c95b010b00ac64e89688067231c28e402b806625ac060809112da00244b0802b12ca258c042824b128100ce048896d0d6600244b080c1006600ac4b280851282023c494895b0b0a3094570895e8123032c4b580c1012200ca065c0c100564c244b240c180562594060896b019625b44ad80eb1536257a075c02b0066023c5d940cb92b603040428941005625944b5800912c203ac047892908c630942b0895f12b2142c1678e50818300cc0158965011e02144a0892912b603040048961184a2ecc4af40c18182256c231808f125202144a08035005625944b685f90c7e02e482a8f73077a257a060c95b12da00ac7628964806700ac01983a312b500ce4ae801b12d600cc8a5895880672574015803312c211ac0478b6912510246042808f12b6139c35c8e9b12ce28d4774402b811e0244015895d003625ac620896108d6256c23181db0a2d00ae048895b005602144a0808f0182258c4948881075103064ad8463011e24a42bc8085128200d476a8387166a0faa015c0851282256c0478929006a25ac35c8e9b12ce0b3c2f489630af22a3476a838709120e9c015842b21a102460488085011e139a048c579010a02444b58673059e25640478929010a03044ad4091810a023c2a18959128224a4048857912b600d423187b70bde03066cb87e6812312844b1408592b6023c4948091010a25ac7a5895902ea032c231851d0fda1f2c06091b9281d0306065808f1252257c2318091010a25ac7a5895902ea14743f48ab10afa030416186b312da079461c816f12ce287411142c3810a25ac89c80c1810a25ac4b180c11b92023c4948463012202144b58f4b12b205d428e87ef1ace0b3c51a8c1881830244065808f1252257c231808512d63d2c4ac81750a3a1fa455887ed17121fac44086b312da457461c8fbf12ce01ec161896122ae437c3378e7920520c8c06042c389d2088c3408422810b024404289630b8e256c2508af1058502164ad801b12ba024404780cb12be15f4231803d059225b417782d9144e31240f2808502dd061e5e98be900f502163f48ab1179e02141678775030e214a177c0eb1252344c4ac42c9811e24a4048806515e24bec8428958819702440478929019625b40328af112b625640ba8463059225ac97d908085930244065896d00ca0b3c4ad8967075a06244ae8ce712c5032e34880910afa34ac4ae801b12d6032c7a5895881971a44047892902ea02442be8d2b12ba006c4b5818912c602b45b7895a81230bbc065808f0122257c4ad8d1b1ad5032e164896b01d62594177895b0122455c762800912d9024616c80cb096e024457242ef811e24a44ac8175059225ac0758d108593032c0478929075a0b243209157001231044b6895922e2)) (q (ReplayFast.packedGroup 6 0x19541b1820b0d7e3b94004816f004619ac0a690cf1be6426c4a7872f10ad03e603385a10b66037417b80f10bde055c015805d2096059408b816f097a436c01085ed0cde44ec34a88671ace30643c540dd80ce055c03d80dd0b460be41208051143603e41d083a50bd903e624b8491027630ca06ec15700f6037407c8141092a125c09e84bd022104f609e8dc882830e840c28062822305840b780310cd603c406c80670bde055c24484fb10e2287c2009217046a113c1ec8613004204440b48d050d2903e60ab806700f605840b780dd06de00ac05080b5097a050401880f90cd6073c10b82190b4e018c20a83a1046a287c0c1844f076617bc0f58c310ad618a20f5c021005611c4018866b0c8e3a54432886319a2303c5c487310fb608b494084a5099e149c1a380cd024a2aba0e7c2f90b5e29bc1c0849081f3055c25e81410062019c015816f01f219ac0c1c6130a761b720a0cdc9101204f63418ddf1b5d03e60b780210cde03c403385ef02ae00c4607869505f6218c17c8ae7042e2f2c03189a70742287a06ec15700ce01ec07880dd027604f4059813505f22b4c34680d90432169c0a08387074a123407c417996220a9c9b0897281f303e4088c03102de19ac2f7802b004214340b3800b0c2a1a5408889f30f2e13d20a0c15700ce03c411a844f07b21dd4309841681bb055c033807b01ba0e042d39079092d037602e815700ce01ec078802b0b5e485c0e782eb02de037425e803d030618c467b90db0c3200c41ec866b1d4e0e144248489028205640bc86ad050e196432a820b03d5060e078815700ce01ec06e84bd01b216bc0e7816f05d6485c2f7802b00421434126868d0282125c0b483a5030605e46828e94830700c4010866f097a17bc00581830c2a0d044f980ed81da07e2126c489027208d40b3844f001503760ab80670b5e073c0b7921700ba03c42f788c909260ccc1c38daf027200c433580dd01f2008428681670016185434a908909e903e6018816f0bde33dc86d84f90cc219742c282d904990376018816f01e2019c2f780bd01ba0364040816301f2429467b824d858a215c62882c510b2216c6b38a5d1a12401c2e38d15049903e62f780f90cc6042c01f857d26cd03e601080310cd60b6c16e81f905a503c603380f101f201ec25b88c907020dfc66e9217096212b477c828b01aa114428940f980f603c407c80630dae0bcc03383a1080208d41df92171dae02d41e7877501aa29ac14f843a85e701ec200938a81f303c425b80f909220616912807a81f3055c25b80f101e60c4410b806100f6281427d40f3842e0be403d87b3140a0e0c1f140f1896e019c0ab802b05ce168c2d08bb900f60be40b2806313ea3d6c11d803101e203cc11a8495079e02847c2842910e2008426c866714d61b7407c936481e712dc1bf84ad09b221c2078c4b70922368c1bf8f85096212b407980f1053e511c330416580ba41e4310406782ca085c03d8067096e0614173806311920e941bf8cdd01663ed46d78e2a85cf10c46c641858b52277c20088c900c5019e0b282f705d601ec0ab81cf0432085c17981850b52277c50f84010706101c03380630016232425e80d90b060b9c2868167027204d424b42e782de00c4335803d00561aac32c8655050e082c2b781eb829a11c4011885f061506160b282f700f6055c0e78219067e002c0f5837f030a27ec2b889f50a1a125c1e681350955061603d81eb06fe059410c833f00160bcc17b8157039e085c1738497092212f41ec80d9016a06140b3805f0a1a1aac032844d0bd90b9e03d81eb06fe059410c833f00160bdc0ab81cf042e10c41738063097a04e41ec80d902ce143435580652896113632a84de83d705942d2807b1d4e0e140f58e2a882f14340b341eb80f605942d28ea7042e0e141d08063070e086419f800b0b660bcc17b8157039e05bc01589fb1b9215c4010850d0cde0f3406c803d02ce04d424986590caa07ac7728a9325aa21946288b890a7a34543219338879b12f4404433f867e16cc179807b02ca085c0ab802b082e0dfc22683cd092e1ac46d78021006210967078022882f05942d2807b02ae073c75383850742105c33a8e2a882f00c44fd850d25710cfe0b285a505e601ec0ab81cf02de086410b80a1067e27ec6e485710bae27d42ee82870a1a008403380b3257219bc01583b306fe0f3401e849100b64b5432c886504022e247168416867f05942d285b305e601ec0ab802b0062230473282350d620f34010867d14410bce0b282f700f6055c0e782192276446428682f3097a036419f848d016a017c09a81670eea101c2d48235079a19f445c44179352269c4a48aef0cc90cfe0ab8165042e073c03d82f3097a036488c850d05ee086419f8497082e16a4200840700c651fc005441782ae0cfc24b8165042e073c03d82f3097a036488c850d22760bdc10c85a5086208d4031813902ce1dd41e6867d28950cfe03d913b11810bce89d88c105cf124446684310eed03b633580c701d9076e2389435093d073e10c821700f241243ba82f720d505960b294ef00f505960e7816502ae01ec2d88381092212f43c341cf82ae41e40ed85ab13ea13ea0b2c1cf02ca076e21884250b5905960ab81cf20f205920e7c497216a44c20b2c07b1df6230427d849682af0bcc0b2855b00f6) (ReplayFast.packedGroup 6 0xf3c07c8aed0106405204dc00b0062006c033898300ca0d5c101816f0cd6294c4ca809b043243bc37c85b307da401204dc775039a18542bb83b3088e31c483d4073932a223433589831676149c2928073064e0ca447987eb15ce2f2a039c66b0d3221944318b8915ce1744418406580ce002c018801b00e6026c4b8888d040605bc335802b171e0c0415787f310ae214442d885d16a2323c645879914ba1b84032899b065e03c4058847903c502c6157810d01622f7c0ba846108b619ca058c107016104360b981230a360d54267845b0c5e190c23b87a10ac9041e3829411117503c60a3831f229d01960ca80650c2649ac59289988137002c018801b00ce25c4446820302de19ac0158a53132a2e3c18082af0fe6215c4288b51191e1cc43cc8be50316133c265809b165a1502039c00b0062006c0338971040605bc335802b19b20082005c067040605bc0398107004219bc0058b0d021a045c3468265022a21944348a5d00f604bc87780f0825f080c64780210056191c915812d82de037446a846b194a45e208bc00b17f9045696a869521de17bc03d81cd23cd0436033820302de01cc08380210cde002c586813116fa1a2413282fb021a1a542f786a6821b080c015864710ca21ac3b486e1021a250c4bb82b1112d04360b78321055e0d3413c916d01b9041e359831481e307341e785010caa3b92039c0670406294c0058b0d02de01cc132868d16fa440c35980210cde03d434a92d50bde03c42d440f58406294c0b7802b0c8e21a452e80dd245503c62be866f07da10041fe84cb0fb6218c34a83d30dd901ce0058b0d00ce080c03980f10d6610dc67b8a4f1d7503c6033820314a605bc015864700420374033820302de0084337802b00e6294c0058b0d12e225cc4bc894301c243bc07887d510c63e7c34a83b30bde2ef2078c8850cde2c8c55d87db18ca314ca0484cb070e0ddc20c8dd1141a25dc79f8095159d037633782af171a35dc6258c9110ca218c1a3818f0ed21f6c26784cb013e052c1be86cd0e4615042f4811480e7019c101800b161a037435986891d760bec20a802b14a60374359813100e625c44cc810d128d03762ac80dc80e71564529816f026203740158073113225dc4d3894d24e20abc0de8f43109e02a418d831f063a32dc14983c311ce041c0db40738056148403980f101be04444b9894301ea06f41588d931a9623b4a5385cb07621fac5114111855e04344a494a71e860ec43b9878f0faa207c1978be5150a22ec4858a31197d04362908a5517fd03c6290802b0ab21d0c6a58bc5015a24c40c08a55124d01ce00b8015275e2212005c9f500162df409985d7143601cc2d182f904d603c40868111010211442278aec8223168403d8067025a18a2086c067040605bc03989f500162df40998a1b0b460be407880210636168403d85d702221abc1d9828281e3186419d407380162df40338265040601cc078810d01ba1aac62782f123be0cea086c07b0d0a0bc419884070b6103c6039807b1436019c0058b7d04ca27d4099807d0bae080c2bb83830b620864178952313f603c2039c07b1436019c0058b7d04ca27d4099807d23d6479c039407da0da47e417c407380f6019c0058b7d04ca175c31b8073070616142d8865d05e212ec82982de80e727d408f85d70b66019c101807301f2050c03e9053021903e62898aec80e7019c2eb80f900f5002e2eb806704061acc35c807b00e6002c04180f101f331ac1df407380f6019c101816f0d660084337802b0d7227d408f85d7143616cc2f785a10b4601cc5218117025a4c6c57683b30d2a2194431886710d6322c3ed8d670dc203e4963412d879e044208bc06704061acc03d85a10bde05bc010866f0bae1a544328b8902220ecc71686ae822331ac1c2407381021144227861515da0372005c9f5023e175c2d9806700e60864005814300f61ae4359820301e204341e78bbc821b00840b7866f00564b54432886310ce21ac6288c8f0fb6359c37080f9111a25c44cc899b055e0cbc8e885f9118e18ca07cc76918a205bc337846b0e6231e40b7866f0a5a2dec2908977064235dc1578c91099e42dc04f859081e300840b780dd00562ef41d986af050638b419087d912e22e7422240dd82de0084337879f005501ce033820302de1acc010866f00561ae42eb89f51436109c52185b107da0e0c03982f9021a045c95e877514a6091426a87e30fb62e2439888630d2a1a649c68b8d0bfe0ca4442897112e622fc78980cd11ad01ce101816f004219bc015807300fe01f45de879e80e705bc010866f00561af42bb8aed0f3d019e03d80dd02ae0bdc03985af0702019c83c8f8080cf037417b80730b5e0e0420083ed02c20434340816f00ce17bc27d8631004219bc26891430d2901ce0ab80dd05ee03c483c89f5086216cc03385ef006213ec668807281e303740788497092204bc61940f18b66037417680f100ce055c1d083a506fe4d8c07c89f500c608ec0888493014202d4096813b18624a2c0a9813d023904ee033802b00621afc004816f0c2619ac36e412d816a019c2f781570cba3a5c63d85850c2a185c00580790275044606e82ed01e2019c2f78157097a04b40888369027601e409ecfad209d04ee018816f023a057c6f986ad10a200845588e94822300f4018802b0cb2))) (q (q (ReplayFast.packedGroup 6 0x1642d9800d004e42d46e8400d80ce01642d9800d001602e4015864711b200c41d78b0d0d120b3c0b786b300421a544328c510176009c005805911b200c403385b30d1a13c42798689161a003425b809b092a031432b8b75007e227a062c4b7092a0eac1bf8ee48137009c25b806700b216cc34684f100160ebc247807b079e478c256406780b216cc013800b018a2364018910309e21a1c06d865500ce0f6c89e4067801a036c01f800b00b2031446c80310b66009c88184f10d0e195c32a802b0d66008405c82cf161a1a54432876918a20c4c17d8067113e026c05082af052d036e0058059018a236401885b3004e440c278868700561acc01080b9059e0034586869510d61b84432876918a20bec06d80671de2026c1568321069a49c413c80ed8b6a254206dc4b719bd031602c85b3001a15e42a8823d035901660068027187e0162055c0c703b50166006800b01720b3c02c80ab075e10f205dd46b08e2037404d40ab8062016400582cf001a02e4055800902de39bc61b40ab8062002c05c85050041029e7c281ae811712f4a298c3080b301640b7808b004e01e425b8a5701ae1c02045c05902de002400583af00620084167800d017202ac40f8ae70115016600582cf001a029c7cc826300b200c2053c00b014e02c63638030814f008400582cf001a02e4053835d0d29029e92580268137250c492897a80b31dac40f80aa801b15f401386cf001600341a08f4b05b22bc457290a7004200f402c887b01f601cc0c380c480e7002c05c8031059e1a544318ae702de01cc37189aa80e7002c05c80ed005501660068af10042002c05c8f4b0a0a00c2006c059001a01cc013857d0aa501ce013800d00b200c4367800b017200ac004816f059e01cc46c8df310b2359c04c80a10fe6182a04cc4b70dae2dcc24a40698a2e14642318a5e801b002c006809900d1003602c8031004e15f404d86cf001602e4015887b001a00849a680a710c626ac2b38972801b009c0058719001a2f4c4f684a90a1e37440af8318814f00f43a18691269a21946478b8902f206cc8fd87631f663abc5f583b303f6081471687351ae605ba04dc059160e01cc034c0270d9e016400580b9005600c40b788d91be6216c52e8857171205bc13f8c97171201a2039c0590afa009c367800b17a637442ce84310751016601386cf0e8615f400580b900560eb416780590d66008434a8865191e05e40d9806723f61d8ca87803d253a410c32c8b9280cf00ac3a186b30042002c16783af01721a544328c8f02f221ac37088630dde2e243b4816f04fe019c034c4711a0e1cc4291893880cf2a3c4d589731262298490a8321216e223c84b824f1481016600582cf004e0eb436787432272016400680671356269c4c28c970b6a200a033c0270d9e191c0158f670d220eb42be800b075e05bc0e98559017211c403380c71a0e076c3ee871d1b1601a403d82a520360a9c7d6836f031e050c0e48741153a1b243c280a30b360cb2033c2cf017224d449c892d0a4616d47f9872880b3002c16780b90056008434a90890f15009e013801b006201648a58f990d66019c13283e715ea39743458687055a0bec2d98203001602e40158bc502de11ac69c816f08d6340c69989350a463d0c39494611466241c29f406780b2009c00d80310d6600347cc87192296002c101816f08d602e40e6809b04ba0c4c8318067007e30dc03980a10162040c080865b0176029c1d98ee4814f029c7cf839717121fb468440bb934e252464f8e40816311ac05e90cd02c6464c96981db134e39044a4407388d62d642404067a0c60b7c06d80bb01fa198202cc027003600c4101800b00ce0164a9186b9061e0cc412e857909d50166010800b01720164929934c80b3009c015802104060162033c0210016009c00d8031059e02e47a58067031203d434a4067804e006c0188f4b00160b3c5898027040600ac02cc16f08d6191c06e4027840605bc00580b9005622344ce802712e2019c01882cf055e01cc010832117460164432886310ce21ac0d987690dde359c37090b7111e02c4078899916ba148c1338a6118960fbc0c684430de103c60c4876314a626541d98b8a81630b3c4b88947217a260a039c00b00ce00c416780271f321acc03992b101372ebc45140738056019c0188f99132a1acc101800b133a05bc05c83e71cba26646f8852303b5019e005899d040605bc16785b71cde260a013c02704c601960108983211a002c167899d040605bc05c8ecb0d2a00c44338b0d1ace520a013c20314a60d5c4a3800b133a02e4142882b1331002e033802b001600c400d806506ae251c0398027011b238c4cc402780e6009c01085f90119009e01580730ab2002c018801b00ce01941ab82030a16294c01388e8811b002c018801b00ce01941ab8073194a00ac4a3888d040605bc335869510ca218c64585691926190c0464073801600c400d806700ca0d5c101899b07e2008403985791dca026c2f78cd10b662c646e8409b8af235bc722906d1ce216c2039c067001600c400d899b00ca0fc4033800b0062006c4cd899900ca0d5c04d807f039a02c41018a53128e00ac158926b068205bc335802116a20c1418380728163019400580310a16008403d91e70bde33b204dc00b0062006c033806506ae080c04d850b00f6) (ReplayFast.packedGroup 6 0xac5b0894912a22f9c0448031204e019c24240898016003401f8d6d00c2009c0158b6112922f9c4a8847b01720ebc0b7806788e20772030c03f001a002c4e482cf20e2009c00689a900c2088c23886470cbe00fc00589c90b6a0024006802700160b3c4d4898b175a306401888210d662e2488a8d6a80c3003401f800b139216d416780b91ff2219c6b38c19131500fe1a0800d0c8e00fc32f806100ce191c01f865f001205bc013800b011200c404589ab0b6e1dac40f8dad1309022e323803f0cbe00240b78067011200c4045800b0172023443b8471068233141de8b70811b191c01f865f001205bc6a989450c8e00fc32f8067011200c400592f71319022e013800b059e003491989a711b22f9c4c44089801205bc1a08027001a002c01590f10d660c6c89c89c1134e11c41578b47129a44544c483ff1269019e323803f0cbe0d04013800d001602e4015806100ce006c01890f1063602249198899134e0abc47f4089803600c4013800900160034878831b142610d435982cf14a605bc1a080b900560f9c1578089004e002c05c802b1292254443e852918ca283a033c00d0682191c01f865f00c2009c004862480c30ae44df403f86820034013800b017200ac348803f00620ebc3cf8027001a002c05c802b06421a6443586e110ca322c64782cf0c8e4bfc1a382af00c226a44d38aad065e223c43b8931107a425c0ba82fd118e2cfa030c02b007e00c400583af02de191c23880dc807f0d0400580b919ae003400580b92685009e04584b700ce002c1678027001a00ac046803f12f2115c4a1403f811a002c167802700ce018401883af02de0034015803f004236a45d185b506b900fe01f802700c200c4006808b096e16145d4408d807e002c167802700ce018401883af02de00340459233017200ac44c8977138225344df8bf724e20abc0de929305ea1acc4128805101a2b8c73e819711f21d4416f84791186077c06f8fe480c3002c013803f001a02e4015808d1382253403089be811b002c05c800d007e48cc04588d9011a00240b784b700ce00ac6f9885718a214f41c3849501421b72046c00b007e23640338027001a02e40158021153e2fda045c027001a002c05c802b011600c400d899d133601844a3408b80ce002c1678027007e4ac4013800d001602e4101816f08d600fc0458067059e48cc015808d0d6610dc12e866105f6440c156841515b61ca4322887d12a225345198a3d102a1dbc65a85b523a20a5c6f38e5906f208c2046c20302de11ac0068027007e019c0059233005600845fb8c4b1d9d022e03380270976026a033c00b059e00fc05c8067096e022c018926d003642341a1408b8406002c18786b904b9019e013803f0016019c1d792d1061e1ae4342825d1b6e02c2033c027007e003401580310036019c4cd808d128d019e006803f01320084005926d0bca00c41678027017200ac033816f017630c40458a7903fe4124158902f1d6e2b7410e80a10652215c42c909f18a2359c1838fdd11a502ee03c80b180f6035c258837f23e1026601f800d0d6e0fe2033c00b0161009e03383ad006200fc00588d9096e0b3c01382d91b3233440104027807e002c13e816f059e019c1d680310056003446c84b7246602e40118df3055e0c0442c8027213e359c40a80a10dae125424984fb027202641d59475222a0b741bf810b254212b414581f103fa165c35086a52759019e033803f016f00ac4cc800d1336002c4ce888d040605bc91980b9059e42345ae86331042207c6288c8b0e621bbc47c91d123a6379c23c86270da61d5c81e4067840605bc006800b007e48cc05c846b059e019c4e08c650e66207c56692a1145a2ec2033c20302de00fc0068c79003600c41328203001a002c01f9233017200ac03286b319e61a2c17d816f08d62bdc23e4065840605bc23580599232008201fc03f00ce01641ab818903e501660338059007e080c0b7800d001602e4167806508d6006c0188a810d0a008418d869f10ca218c3e5826d104641f2032c067007e003400580b9005626744cd89472526201457386db00622a04032406780ce016401f809b840605bc006800b017200ac1679181013611ac80991d71e420224294895080cf00fc006800b01720624018801b133a266c4c1897106024b8433d40618db633ac949405980b2018401890d3016d016602c805f00ce02de25d8253007e080c006800b017200ac96880b70bb6003400582cf040605bc05c802b0c8e0224329843710420084647812c81130224235809a8113026c04490bd1cfa2632044c821103e1f2c3b48c8b0112324c9ab8901021d02de00582cf04a6080c0b7800d017200ac323894312a2253c8b685290ffa319440e88631746197c3598ebb0b663eba02cc05900cd026e4cd9259128e25c417a898280cf00c4030c4bb04a6006c01f89471306018480f806480c3003400d899b001649640158b5312e1016625d8253007e2bcc1018a1f03ae0c4427b868c807f002c25b807b074a2adc464849501422ce443b8ed5007e018402c83af22722bcc58686b30cae155c0108067021236dc1744067801a002c05c802b023a3e8c17480bd06364aec4328c8f054a4bfc1b5406180c20b9c50f4059801a002c01884fb016e0b6c006800b01721b740154027801a0084212802a801b)) (q (ReplayFast.packedGroup 6 0x2f45fa417383f607cc3ba416d82e605b4550427d8a6609f213fcad112f509f608185b5014109b62db810284d719c4443426788c62a5417085f5183109964ef807a84bb10740b688bf09961ef458542539856094a006c46316aa003454a816d04b9098e528879d073631fc68a425d9176094e5188c16849f14a43028aa6849b11ac57387db233901e62d580790b51091e231863b048e0eec006424788c6089c81d83e907c23f0c6038b54801b118c28e845d001909063d380cd0d9108f66098838847718d420f863a8113190c04441a18c3a06820d1c1a32405017602e9354823b131c08e4235898e1042118c4c7081908ae26384128447131c286416f89c605ba102c4ef02dd080e26d816e823304640b7411b823605ba0ffc4e902dd07f6276816e83f7140c0b741f9881205ba0f9c4ff02dd07ae205816e83cf100c0b741e38cea002471b41dd8cea002467a41db8cea00245c7401380261e0a04ac47101290046008890e800717c446240018002000a02ac66f00a9005600a822a83ab0c9c0f340ef857e03ba0e7d125071d06de3359004835f19ac7ef41ad80122e420d0c0830841065e0098230831b2b54055418b8cde07e200bc01713d1062600b8914830f0abc8dd418580a23fda0c1cb830215060698680da82ff454c05041799b7e02e20b2c4e502dd058e97e80ab020602846f0866d265e29820b0d0bb01b5002e005849a82b7002c2f9415780164a420a9c00b10f10546005817e829b002c1af414b801611ba0a2c00b1b0d050600589ea827b002c7c9413b80163d1209cc00b060504ce00591ac8263002c947412f801635a2096c00b2589045e00592ca822b002c99d4113801648a2088c00b2315043e00588a6821b002c4a9410b80162292084c00b12f9041e00586c08207002c4e840fd80160b8a07dc00b05c903e6005896881eb002c35d40f18016275a076c00b0d85036e005898e81af002c26140c5801626b205dc00b098902e6005899e816f002c49d40b18016161a055c00b1395029e00585808143002c4e1409b8016162204cc4711ec61ccc3e284ce80af015c2b7408d87da1ccc3e284ca81170e5c6ac40898a4a149c4184079946e08643ba8f35080e111c1ad40738016322c58b864b1549019e86d833d0c3617bc31f864b108228f42b183b3070a46342d3815b05f1019631f85650ac6379c0e288e680c30d44383405993c22642004c00b001205bc3358afc807f002c177402f85762912004c00b00122754333802e8063002c388402f80162bf2015c1d50b1d009e8198c188047151c29b4021801205ba00dc02f12ed00360b981a08017008c018800b0172003400d803f00423fe44348a5d189238944c6402380360164015800d004e002c05c83af0d72452c34282cf02de008418d869f10ca21a43e58c8f1712322c52e8aad08e2394c8098d9d1d2e49646b6837a80370164015801b004e0034005897b12f2008c4a180310562535c5a38a3d0636219c8788c390041016600d800d004e002c02c820314a605bc030897b12f2208c4028e2280c30164132835720ce07ca02cc01b001a009c0058059097a00f4030803100460b6401f802100e601e413e857f01f642d48248497014e4c3a030c059097a006c013800d00160ebc0b7806105b21ae4833836d161901864b9897b12f2444c4b740598056006c0068027001602e40308031075e05bc032897312f625e4294805905ba02ac495405980160ebc0b7801b004e01944b98471001a25e44bd86610d660162032c2d91595018600d8027001a002c33a802305b234fc6cc840f13e500fe013800d00161adc283401b86820034013800b017200ac03082030112019c00d803104ca00fc03285b30d0e1acc3cf403f80ce0184101816f007e14cc0068c7880cb0184101802714a6002c006803f1ada02e40458065002e40b2045c00b00ce0b3c01f8027135635d44c640658016019c00d8031059e0184101816f004e294c006803f1ada14cc05c802b00ca43c450986b3063610d412e9103082a29b46728731205a319439483711026208440293ed14c206745058de7207a1d5c3d586d300e21bd41e280cd022605b437b406780c2080c0b7802714a600fc299800d001602e4015899d133626541678b5d00ce0772044c061007e14cc1a0808900160b3c958408981120184101816f004e294c005800d007e14cc1a0802b003600c435982cf04ba51ac17d9103086e10549ee811081130184101816f004e002c006803f1ada0d040158021064245946bd406780c200fc2998d43016d0186044800b059e009c045898518322074015802701160234157803f0a66224400589ab00c2019c13e808902de0b3c0068d6d068202e43238ab114ea203c4fe87fd0d2a474c2ca941508ee11e4264865f168a1e843598c7b028e0c7c0a880c312610236013808b001626ac01f80610a66019c13e808902de0b3c23d800d1ada02e401882470ed6215c42c8e6f028a2f0c40f8c51102a1a8a045c03f0a66002c033827d02de11c404482cf00c211ec0068d6d017200ac5f381dd1319022601f85330016019c13e816f059e01840068d6d004e02e42da89ab198e2632033c00b059e0184006803f1ada14cc1a08027017200ac033926d075e05bca35847115b603b2033c00b059e018423d800b001a00fc6b680270172) (ReplayFast.packedGroup 6 0xaae2f78105053716a4147c1eb00f509d606d846301e2002408581388487180413a413b8eda36cc13a8694827304e428d8b3f0fd61fa430085ff15ce2ac47ef8add1b660e8a09ccfcf03c5048607a80f1001205a409c830703c604844288ab10f3204ec34c85ef020a0c6c1b385a9220a0fb426881e68273002406f834101c6045e16c886881c71db46d986950bfe232a05ac6150485020e2d481e700c501fe23184c1217500ae015805b810a3edc02d402b805612641718047016a09f406d80df02fe16cc0a981d302ae020c321807f08c6038c1e58179027211b48b5853d0bf217fc3ff8a8b1aaa0fac1e480370f4a1b92071c27d01b60b8c02385b302b6041460f8c1880ff020c320802b05c602d413e80db02fe01fc0a9408380560b8c05a827d01b605fc0a98083001201fe078807f28ee12e405c408384fa036c0ab8153010a02d417180470056118c06f85b303a60ad417480830f62207c4318c191b6617fc08288bb07961b9409c93908107055c13e82e3008e0ad401580b501b605fc2d98c65027a0f2c0bc813901c501fe23185b301e2179408b807f01061dd40e585011cc1020e04183d1051e12b203fc07f01aa12bc147c2e102e50a363b587ea81c72c8c55d828f1e59012606780cd028100ae0ab827d05c6011c1a0815303a6021405a817f018a038c15a80db021616cc17482eb00920ca46d980cf10ca219c6288769191e2e246b382ab1f760bb42fc81c90e821cfc146875b0c7a09ec01582250a7e0a6c7b588d685db16cc146863285d711642ff8ce116090ba615a85b30c022fbc3b6404982ae09f417180470682054c0e98085016a05fc06280e3056a042c06f85b3117622fc382875b051a0b94174846908e611d4364819f0a7e1fdc4008b2315621dbc40f863d085e089402493b105350ba639487311466359c432853f0c7a069c21742e581be22fc062810b0682190c09e88d713ea033408f88cb05b70314457851c851b09f416d40e381b6042c2d9800901e20b945588b851b662c143b688bf01c60a340cf8e1510ae0ba4398847308ea0502174c64318be235a071c009160a22ec3ad88bf01e2036c08585b305d2038c2a28305060e2c8c21788b7103e117c31e42e981e2002406d80df0b660e541c582e90092174c46584a285d322ec08588ad060e385442b8c510ed214fc14d8527014b042c45d8141014a22b2172c7f710a220742e98679051a0c1c2a28395116e292460b875d0c0209ea171c27d0b66008416e82b7856e03c2170c76b16ad0b7613e822b02ad0ad6336866f020627d4159c205049f046403d81eb02dd04560e591c6816b021415a824f008e021415980b7022a16cc0a98157055a0b7407a80b502f605f43ba8f5b0502056c72380f1001219e417d833106c902d616e824f01ea03c400481150b66055c15682e110c62b9c33c82fb01690b8616e824f01ea011c08a8157055a0cc41b3830d1eb630e40ad42dd822a0b74198815685bb093c02385d702b6055c04282b3016e2bcc0be8105062e16cc156836304de37d43f0424f82ae093c16e42dfa2de036a16ec5b305790b6e23180da85b32974169cc4901b504562d9808502ae045415a824f059f021415a82bd81e2008415bd0c901b5093e579831702a1045613e80db010a09f415980470b66055c08a8f5b0bae00240788463023e10d41a08cd10c022b74428885b156229746d982b6822b09f404282b3008e055c156815b020a04543368463016e16cc579817d049e2fbc34b424f8bc216cc127826f183e18e213ec2b50109093e18d93bc8303035408d8166810b02140c0424383f216a20efc649186a279c41d8841033e1bbc6b38208835711ac8d9848082c304640b7415f88e219bc8838255236e45247ae87a8822b389407840eb879e0e1205ac33106cd00d601a82bd03bd016e15980b680a7036c07580ab0b6609f405082870cbe09b407881030b7616e416780531042322c0858091021203e4303824f02da346441340538122042408180ab0be214a40108671217a05840868053216a016c76c8eb31b5d016e13780910042016c0d58daf0d1a125c18980b480b747bc08a805b03a2090c041815f22050b3e08180eb0b7216ec13680f1050e197c01080db0456042405c8463015611ac338810b01f2002c65a87eb100a0eec28f860702d908ae1878150836b11ac33884cb201e0fcc1ce81231749014e02980c481d70a1c32f826d01e209f405085b3036a15ec14280eb0af6153c142822b0d1a36bc232842d0342018c6a890788457434c88141b582a603e4143865f04da03c413e80a1020616cc06d81b5041f04743469103074e075a0afc097045610ca08ed139004213cc278868300f606848f783a51aa208d442a82f9148e04740af86b0836b043401080b9036a129c0a8842b085a075a0dac4630b7216ec085810904f206d418f831d041e17d455e9410841f16e42dd816d11761aa417f81fa836b09e423181b5217a33c42fa816d09ba147a0dac27908d619c4410881f104e20a43e587db14ba1b84a048f5f08fe12043879411069a22b40098291117614c40da820f0e4d0b1609891da8573439434481fd22050ac68e08ee4855f0e942a74287820619b40828ec301b50a162bd8b308507041c89c41f3840a07ca0fdc5bb0b7222b20f9c1fd00c5051623d80b7028a)))) (q (q (q (ReplayFast.packedGroup 6 0x11600d805b0142042406d81031496043409e80530066033c25c80450c3e0452067c10901b6292c0868463007a02dc07e817515b217bc51b80cf02232ccc3ff40cf82ea118c29f81950a3a1fbc6b38c1704de080410581cb0ada3cd48e5401b819e006a05ec19f0411006e02d81570c9620ec59180bd16fe210c52e8841173a359c0198977131226fc1238cdb03e2006a067c05b02ae192c41d8b23017a2dfc4218a5d108228f401980cf12de25e417484630a420a148e881f105ea24ac4ac83510f2a22dc45f816b16a9033e05e81570066016c01081cd03e211ec067811083e312e46e485c3176a36bc2798683042e03cc1758d51077e01ea067c64b10762c8c5bf884314ba210451e8b9d1ace2c5c91982f503e2033c4e441cd82ae192c41d8b23017a2dfc4218a5d108228f459581cd12b6262c163835101990736325883b16462dfc4218a5d108228f45ce8d67039a25940f8c247050a17f400641cd8c96210c52e8841147a359c0e6828506a200320e6c64b108629746084111931a2ec40ef898a817b22f402d803302ae192c41c89fd0042060c05e896f12b2118c088861300f60f3c28891e70bbe026a088c64b107227f441d8b2312f609fc61a826b1a8217043a785eb033e23dc71a844a817b00cc02d80bd0203184c03d8a37079e14448f3809b03963cd414584b9197902f602d818302ae192c4218a5d10762cac019847b017a12e40228245058e033205ec1830c96210c52e883b004204044c69123186a02f413541018c96210c52e81010a4650f2080c1830c96210c52e88411ace20ec5918b1705ea50f4067c5b504cd033628c8517282211840b640bd91f20e6c23c819f046d01860ab864d042a20ea019c05b00421a4423d80330212036c05080c508c611c46a980ab0e32000c030863f0ce201ec07c836f017a147416d8d2d0fda1fbc3fa80cd019e31443b48b891ace1b8417a849d2a2a0ee40a08611044e000205ec0210ce2040c3098eff1b5e03e403d80c502d205d405b8809017a3ff41bf85a90ee2125a05ec61321f204442b781b3039a07c447680bd02021234059854d0709018601080c508e2028408580f918921fb43f787f5191e2e24398902b1ace1b845f28e79093a3efc06683b911ae230c0a081991c0a094a019c1570c96210c52e922b02ae0bcc0ab805b0c9620ec59582f1151e008433892a90c9620ec59582c71086297441c8b8513fa210451e8b23004211ec7168e791f7a0ecc4f0898d0066262c1e0895b17ca033413180608067008487c807b12b606cc1b78d0717ca033488e8709063a0d1401942f58b923012178c1570c96210c52e922b02ae0bc4179c9e113110bc602d81570c9620ec59182f116fe192c4218a5d107227f44208a3d10762cac179898512be26a422e8b55058e0a14197816c85e700842388eef0a4227844c542f180b6055c95482f10306192c4218a5d10722e1441d8b2b004211c473c91b520523ef403d836f058e319404780cd063a02243648455117d0bc63258839170a27f495480211c5a0ecc17890f90366447404742f1804211c44f0888713190bbe34a85ef0b050bb65c680f885c704ac14a405b820e052c6e482ed02ae193402d883905c607fa176c0db01423bac08142198b46086422942eb9fa616ba174c96f12f609fc4bc85f11aad020607582350102112465e401b9312006c5aa42e3956219bc9a642dd864242a216cd31701350a1629085fb154d09f63378c0c83d734d414283a71b5e49520ccc31d069505fe084810300a602ac05b80db0be22b6202fc4f100be05fc081830f278d05fe06d817f02f202820bfc4f10122178408941799dd60486115865e810b437c042830f024105be0b78a5905f1056e0ff815a8243437c0ff812102b74f1c0b081eb0fbd048634e8c9d28d102160ff869100b7041c34582fb02ae18349054057816e016c3bd4041864e183c0e28040808f069c29f402b8f8e2aec3e58b850fd60662012d0650405000e09080570056044c02b827d02b602e406d84630242011c001802b00b602140a981571b5e07fc142817f1dd6040c1e580c50a2e1fb43f48b89156200920adc121008e09f4001805701b600ac0428153057a05e410281fd00c60b640ad810519ce0a1405042d982ae021413e80db057a08140fe8063005602d4101c2170f660cc41019240857b19bc2358c490fda1fac3f487cb0fb62ac423f84cb18721a5409d8393071210fc73d417980ae0484015811280070484023805704fa036c055800302f219d413e810b00b6037c042815303a6055c1a082dd1a3e17e42318e7f044e42ec17187cb1b22322c16c8f5f1bce02bc15e8fc3071a0f5c1f542e38bf216f216ec66d1d89000e13e80db0156055c00c815b00a6000a16cc7cb0b8a120215ec91106a21752090c2dd00af048413e80f100ae05fc2e382bc80af04840ab827d01e2036c015805b00ae02ac16c916f02b50b66055802101b605ec167cd5301890ad610c861b0b5505ee0bd82ad9e6a0a7c437417b866a349c35890db02f6035427c8af92715015e0ab8121066a09f40158153097e15ec15680530c2633dc6f68f3500ad0ab616781208537379c14d852b0d990a6e6f385650ac607141db427591ee40243664121808e09f4042802b00b6055c156812104e90606877829b0c2a0cc43ba817b0301) (ReplayFast.packedGroup 6 0x47408380c910ca04c43b4886b0dc2000c85b8fbd1fa2050c220413fa15a247208ec0e910ca1f2c02180a1003602e408d80e910ca364438b80430142006c05c8109005a041c08e80450c2e3f4406ac17301aa051208ec0e910d61b844348a5d10ca2e243b480430142006c05c8109029603147de8f97026211a408580f90006416485b808881ab035425a825f01b5021e01681070bde01c404340e98086021c0a581310d39021e02180a10bde021c43287cb0086006c05c80e9023728b406d40e9805a041c02240878296041c01685ef0192010c0a582ed0211010e083802d008601c42f78157029609f40bf40718bae1a1c544813f0b5616a41198a4f00c5010e021814b003619d4038888512e225dc79589790c9220ec420883916462aec5958d67147a2ac40ab8dbd23a2303434e8641140e0944a04893f033e06943a0875d04f6071c31d8329118d01c6021814b0036055c325883b108220e458b8b231656359c5588b7f01d201c404389bf1e1e1a741a4949f064a046c22d88bf118e242c00a82fd1b61046e230888a810f052c021815701d2192c41d8b2316fe210c52e8839156221046b38b171e06021a074c01b029600b402181570c9620ec5918b7f10722ac408385ef1eea17e44df811d019319bc0224043805a041c0a5801b00863ae42bd80b30bde32a40bf40b38bae16ac2d48855256a3de2021c01b008625c44bb802d020e052c33a8959016632a40ab80c9008a185c30a877502e6046c1478164819319244208d671e06210c52e8839156220ec5958abb164622144b9869522be41a420294ad140e069c2a140b380862564324884314ba20e4558883b157600b4083814b0bde006c4b880450cde0444049d4b500ab038c28c40459dfe01141028b7c80872e840a5804327c2010c02a814a810f1a741a48fbd064a0c8c22d809280ab19244218a5d10762cac58b81830d3a0d247de832506460b1c4634043829618042ff85ef00aa192441d88411072210c4228b2b173a27f452e86e1010e258c19082bb11aa42dc44781b30aee26241d9846307c20fa4a8083930085021e595814b0c0217fc043888102ae04741638693208e05b45bb40878c0217fc19082bb010e172c2e4862d06a6060c0b6408785760c8459186010bfe44941648b8d1f7a18fc743853d054a417c00b8033019222ea02ac14b00360154038c2d112b9015600d899912ba006c0a586010bfe22342ac83210576320c41d88411072210c4228b231ace27f452e86e113064234a8088bb04a618b416482bb0c0217fc23192072a0201c43a281c9162100ce7de8f97115900b6016814b020a00cc4338d6700a6306406d4033805a040c0a5810501d100b65268839156200b40a58033020e05fc3378ff88067041c01690e500661a24881842d016500ce083802d02ae43940a5801b15e608140198055029500cea92827c805b052c00d8157006600b432688391562050413f864d10722ac441d8abb0b6a228408e8a2f176100b60a5803302ae193441c8ab1005a055c0a581a1010e25ea0d0c839156220ec55d8b23224a021c08e8a2f1319047659582c715763f047fd8b05212622fc46788df28110156337846b02ae19345e6883b1072210c3ed8ab114ba437c08e8f37015e0c9479980551522403a0bfd0e50572081457941419872270208ec14b1e4a374c34a41158b8222b2088c46b281104061f9814081fb10e426b40eb917e22ec45b8a3107323452074c131198500ce019899c816734d40eb40a79c6a184204bc1d30161024e45d890b146218d2041c46b1d0101164fa80828067055c049402d92ee27044e382dd12c5006e016801b008a00cc2eb859f014e01ec1d282af077e02c404b80e91eaa3df42009102814f02ac06d82cf004100ce0228021005a040c338805301b6006c08580a7015607642f8817f18320314410881f09721bbc82894e31b5e087400180f900e6070c81e80331045029e00d8045014e083c04cc57b17a634d2016c02d12de055c4f04069888e480a016c01b008a055c01680690c2603f2034ceff1b5e03aa016c0450166008464e8889131626345d392370ce214a442088391086359c51e8b8514ba067404c898519720ecc44480cd00d2091425c828b005902667de8a8526521c3c28b809908c2246a059c04502ae006c05980a7808a006c89c867f014d03f607580e901e702c486140eb8bae0f72074c5d7004236bc278821700ba3c1c83283a50461033e69a8bc8816701ec1d282c11a6a0472053caf30bc2008403d83a503422adc24b8235016603ac06b405b814602fc07440458506006a01ac521048e17f423182f5050a0112019c8f70ea9009e23b8479186a00ec89185b5033e180c461879b001a0e6a00dc05b0066009c6e48101003612e42e18035014e2ad41bf85090965029e25c802d095a0a7c4ef404582da147201ec351147e0cba01ac4b91b92170c76c807b119236bc34183bf1aa203ca00dc05b0066009c08080a70036036c2318109007a02dc07e8175022203e405080ab008a16cc61487ed0e96033c08681bd04f200d2067d4db202e06c410381d104d2160a022c0ab0a4232c429f82610219009e00d80db00b60284084810b0042014c081813d0ce2011405585f11832009c00180f91042207c6b381a7033e1ca464786ef11ee0cbc2cb87550421)) (q (ReplayFast.packedGroup 6 0x504401e882312ce0cbc030403d807a272202dc0010036003c0ab864d107621046b3884314ba2cac547895d107227f44cd832f00b6267406885d7173a28e406a85ef04c90356123898281a3006c00781570c9a20ec4218a5d16562a3c41c89fd13360cbc17e80cc80b7162c06a400f805a00840ab864d10762aec0078a7f08d6210c52e8839170a27f42ac80010a66016c4ac94b51e6e11fc0989411070e022c4bd8671170e23e4067c6c9018603260a3851881871c3412c405b805a00840ab864d10762aec0078a7f022211ac4218a5d1082359c00085330d2200a438780a908fe0e1c045805b12ce504433888f918ca14c436488c3117e07ec13985f7207e18e4230818880b700a4054864d10762aec088884314ba00f402d408b800200b42eb8613019e3de202dc64d10762aec235847f108629743878a7f107227f44208d670ab250440538fc3123a263201ec70f157629fc235867111f22e1c064401782ea016ca8a86cd0dfa116c28e400f8036055c4f089828017002c055400180020284007802d0042006c08480ab017211ac08580f9000600f401980170fd61c3ca0888bb011622b40758ac50105022e8e88ab9020d005e05c846b006600f4290810b16462aec0058a2923a23d7c23f8a31002e212c3a980458386084c0c9400f800600b4000801b017201143b987eb103e008405c846b0212003c019c0af05fe352a007c0f90172504438785590142042c0108691001e162c0538f03123a036a007c46b0142042c0298103027a003c33888bb0ffa1fdc01940458042028455d811a804f5044235847f1cf22f447d5890d01a207040c440078a5614b4364800714a21e8c7e1891d0739005655d811114fe19c4022400d933226745ae81de800300b400d8675004e055c010864d030620ec41c884315761f6c4fe8a5d00020034235801512ee258c4df80290e1e50441978f3708fe018637988bf0e4a150406682fd1b62066c3648373099900be76f824b18c90056326883b15760034088846b1656020c00a8979005211fc51489070f010056326883b1576020c088846b108629744208a3d1656022c31f82c70e1e3cdc23f823f0722504448d890912ca0c740df802e801b25c44ae89991336193441c89fd065e20ec595810710862974066400182ae19344218a5d10762cac591883903060084309800d08d625c44ae89991f7a11dc23c846b0c8650447cb810713fa22b445b88c311d60664000819f01860454164400d82ae193441d8b2b15762c8c0c180210d22003408880fd1e6e11fc00a89771096281a00ac64d10762aec010847f0222184c2ac884314ba20e45c281830e1e04744b194110262269c348858b0c9a20e44fe8559014e211437088411ace3f0c030890b0ce606641a280151b6104c6a08847f1c5a31247d5890d18850476326884314ba1c3c41d8abb08fe3cdc014863f02222cac41c8183010628bc1c8884b058e22b40cb895b003a04562d985ab2822083445d81bf0dfd03f60ab864d10762aec2ac80fd12ee28b44b740fd8c9a20ec55d8111108a1b844218a5d107227f43ed88410306162c04589630e1e319479b847f2822029c1bb8d671f86242c48e86730c76062412e818f03220c7412b408b8c9a03f441d4089832e14e414c400d8c26055c326884314ba20e45c288411ace060c4b8895d133200344ca8061063637b479a807b0a220f3c16c40618c264794017400d804238b41d990f9036600bc18e898307720032013c0892466055c01680210c9a20ec420884315762cac51e8a5d004e11ac53f811100c219c44bd89671382272479b847f0e1e041c04183912822246a030c02d00420224013846b00c102260168021004e11ac04486711382022c4c64089805a00840448027093211ac0ab864d030620ec6328dcd0c9a210c52e883913fa20ec55d846b022a27044b18029296a1c3c47c8b8728223cdc36686c90dfa1c347dc901a822b193441d846b01fb31945958abb0a4e149404182c7032e00a2013c157005a008400d888d133a25c44cc81150c9a21044218d6714ba009a044c55902ae00b401086910036362408a80890ce222844bd89c11356022c5e68c811e6e193405783990722212c42184d71b62297417e85170de203f47a84089803600b401081570d22362408a811d193e055c3268183107620e44218abb16562e1452e811106f6148c041896712f60b1c044411d803600b43488d8902ae278a08ac99d133219c429189e2820f069c17e807481d30e1c31140dd9336251c92c94bd15fd03564cd899d111a52f40ce80cc81931b44021408787da1ed2021c46b1576010a022cb230066148c84988db18c9010e3ed84810a82403a019c5bf022900b600d814b020e010c08480b9005a05fc23580dd01f100b602180330156006c05c814b0142226c0168107008a03248818087040a05842d0868e819307f45be4087a20600b40838e428067021c0218109005a041c0198eb90af6036c942810c806700b400d804301720424083814b014203a443287171b22047433780c90c2e3f4406a814b0086042c0848087014203a44328b8910ce359c08e8641005a041c0648fd10286006c06280b910d229747de87cb1d0204fc098876910d61b8400190b700661e947cf8559028a01bc24583c6828b010c08480e910d22974085802d0296) (ReplayFast.packedGroup 6 0x22c2fc8abf1bce18fc321852b01de0c9c1948b5b281200f445d877d002d004600880331331004633780010796269c606864d180218042ff883910862ac45c2840514ba016a003c003008600041a086750c9620ec5918b2b151e001c4a081a500220acc0318965140e3002008c64b10722ac400083410cde437c12a80ca800f003c021864b1086297441d8b2b15762c8c06f8001068219d45478067005a0acc03180110c82001c8238a07281201d40d3806d00de150a03ac6410c9620e45588841147a20ec5958abb164600041a08675140e50240d281a7129e17e41a880eb06521a72008c64b10762cac547883915622c143b68db3002222ec45f877d00e9018e4fa8001022602d40fe820300c501d65958abb2126237ca048eef002e235a008c64b10762cac547801080cf192c41d8b2b151e210c52e8839170a2ac406f866f23ee09f4019876d1b6617e402d80118022251a02dc66f00020c3c06f834107960bbc4fa811f00f6232c1b78b5502be2612008c64b10722ac43b688410e9a359c41d8b2300020d0433a8db3034a0b2c45d90fb02561df41848225146201340f0863d1e020f7c0084043800619a43258839004a003c000803300860d5a019c839156200cc41d4043970a2ac4000802d079619bc64e8c0100f626141b7815e806719bc6d9813b0e42010a007c05b23fe20ec5918033001e258c9c18966801f016c8ff883b164600cc4218a5d107227f45588b2b000201d4033800e80eb016c8ff883b164600cc41c8ab116560b540a08085063600041878a8f00ea07fc3468c390b6636ec0b789511e023e145fc407586520c9c33791f704fa30e409d88bb203a254416584870bcd00ce019805b00ea258c4ae8929128202b4165407580b600cc324883b16560b544218a5d00f201d2045c9bf0bf2395a03ccc49131224b411c894480eb192441c8ab122be210c58f80e510762cac5918001068219d44cc8947125e49ac4708a071b662c1409d88bb11ae179a019c05b23fe20e455880330002016c032c09b0562006202dc06500b6000c326884314ba20e44fe8ab110762cac000835700cf060c0018c3912ce24e47e58a7d192a05c41148a1080cb016c0008357004a000c3268839156220ec337828900861a543908242804b0184000820503fa27d4031821700490186000830f049e4f1a02dc00107f6000c326883915623a6c187805b03fe19fc33782ee80b70fec000801900b60c3c001864d1086297441c89fd156220ec59181830682044c9e385b3005a19bc8fb80611252256c0428e3d04aa05ac1954061a3ee19bc03d876d06b236cc45f8c0d0bde479c0f681b302d204d41538497070e019403080bf193a24b2032cb551311018646b853c80b7000c3268839156200ce06b8001061e00b4337869521be088c2f7831b1dfe15c42c186210922124c9e382e71cc60be47e9813508ce0dfc06c8167043100b6000830f02b5003e0078998804f120c53280a91205006e12d93aa802f00041a0867501523e7414b82290611003e4ce83572445001e58d895d13363dd437d4001801e001c07c801700021fac1694001805a008400d8007017211ac084800115762cac23f80e900e9005e0078003000e03e400b87730fd6207c003810905fa001c084802d0042006c05c80010b1611ac01985330cea042c28b80cd08c2381471a85d50c69005e000802d000e042400782fd0b16008400d80b908d603e40018033021614cc33a8abb1ebe11fc24083870522022c05580db07260e2445b86f50baa1bc40cb87570a5a070c0c9821300d6294460c8ccd0535003e003802d0042006c05c80f90212000c00081030ce211ac019810b0a66005c6a580ad0152003c294852f0a6202ac36686c90e46016c3b987eb0e1e50442a080c30932009a02dc46b02162aec595806108fe01d44808387032a42540864027821603145af80270fc61f543f587cb06f5003e2358103002e352c054867100a6042c39487310c8a003c40a87910fda1dbc387941100ea42dc110819b063a04042cc40178ce211ac019810b05fa003c297853100b6126403087150ee61e3c3f5870f2822005c01e8f5f0f8e1f443cc876f1f3a019423083ef0a3e134c1a2809f0549019645b86f5033222fc39e82a3037206a2030c67108d62aec3ed8f5f0ca2132a02dc46b0066042c062805b0e1e33e4794405b88d6009c3ea87eb1f2e20c2013cabb00863d7c368400f8ce211ac398873328c21f8c3f68acd08d612040858c49121a06d2003c00712b2006c01681570c9a20ec55d8021000e25c4235847f070e210c52e94111e6e003c4bc883913fa2cac0008675104625ec7bc8195052a0324013403d8d92030a013c64d107600842358abb281252d4442884314ba20e45c289fd108228f4299802701861dfc184896f045a08945dd40279c5a0dec82b83c112461f240324007805a055c326883b1576008402d846b08fe0e1c01480a91086297438794b516563c3c5478839170a27f44208a3d1ace003c00085330d2200f42c585d71ef2065414a82fb05fa5044030800718ca0344013895f00f6019c03c40d185fa1c3c197844080c319344218a5d282220ec55d846b08fe00a405494b510722e144fe88411ace259409880a701863f0c45b403d8c9a20ec55d846b08fe00a4054884314ba1c3c41c89fd0fb6))) (q (q (ReplayFast.packedGroup 6 0x28405c800b021a03e4085865f002e003c062846900320acc4fa8063055602ac0de8edd1b7a0a4c1938329100a0f0c49f88be803311a433782bd012a03847168047004a023200bc007003100460628471090202e2005c001000e04840058011000e005c01181030cda001c06280b90a66042c41b8c388047001c00b80b9004603e200bc00b000e005c143400d8a424744161853c8017001c050800d00220314000802900a6040c020865f02ba001c07c8003004219c423880ab0be2148400080b9001632d43948645205a20141e08a330ede0e646f385c1032e0a5c17d81508083001c00680ab0052040c02980f901420044062810b03a600041a0866d1af201049c481630386087c13d875b123e2462014c0070022000401484fd0cbd00a600880070142003405580c5005200b423886d88053001c00680ab014200a405c40478766001c085866f004a1524a3040258cde23f446b84cb228604ea006c0070142000406d800d02f2040a006c00701f20004033865f001a009402f842b000600b400380db00220314238866f008e319463a4047800e004406280db08c6009402384710cde34f400080a10a4e1494024818b10fe0b6c2f7814905ca160a023c66f064e180428a82490e350096003804701b50036033800701f2036c32f8011018a02dc06380470142000c0128e7903161f542f785710019011e003804701710046003800104560042021c46b1e41006632f8103000e0062008c007001e0044081401981423bac06d4011800e197c08b8c38801f003c003865f01f2004402680b88023001c32f800f006619bc00085d7061e045c177400f800e003c08680a1034a197c08580010682000c07c80110172006405581bd1b7a2014405880d16462cac52e8d8b23a208e414c82a7015e288a00cc0070cbe003c00880b901f20064021404d8032016a014c89b0049003e0078028808f0af4012402796462aec6328e812812009a014c00701f202e432f8023804a006615e80da801f000400c800700020f2c07c8003016e005c050858b021e197c06d802508c619bc011800d0cfe1a0c62487e915620bba006cb23000e197c337800d0c8611e4003865f00020c3c08993c70b66047c0078047039d008e00087eb10c6147434a869902d217bc18d830f03dd0036003865f0cde2cac63280070cbe042c00083410cea0c3c08993c70b66047c007877f11ae003480c804d0611003e09d886510ce323c6b3909704863062006c8d7116e028c0d38298800f001c000800d001e008c73a80290c9a210c52e8839170a27f441d8abb01221a446c4853300420d04032806102223d7ca5a805080cb001c011800f001a000435a80b11d7100a600080070d6a13840118e75001e0034048853300420d04030802908d602bc05680a90c9a20ec41c8843157627f45c28a5d00a301b4a08846b08fe327448680648047001c006800101221a440118d890006003c29980210c9a20ec41c8843157627f45c28a5d00a2145c2308c9d28220d041ab94b5022211fc7af806500db259c63e896480cb146406488cb02ee406c395872d0e161e747c680d280a313f400040238002001c35a80030c9a349c00080070d6a3cd419b828110862974000851902d2302a007c001000e44bc29b8051202a0ce4001864d000e0084000800d0122008c3488d890a6e003c4218a5d0a2e118428c94110306327441c8b851082359c41d8abb0d6a014403280df0ab214cc1a086ab0bde3eb40a1806d022204c45398949196626aa036c95d132a267424e8e790ce22e1c47c8241078d0196001806480a3000c00080070a6e003404886910046362489784a70d6a00842bd89ed09521dd40ac806d030a01441b481e503d215543b183870766193441d883915762e1423f8e2d132901b600086b515f5003e00086b50c2601c2006c00f00da001c001864b10762c8c5bf807524662cac010800d08d606ac6ac8c6500f219c44e0407980020d0433a8907140d00364cd8b5d001a52f46ab407580021ad4037c4e109f901b600780070002008434880231b12019c00189e1131209ac4c6406798120002007c0070002057403380df0006001c326884314ba20e44fe883b0306000435a8021193a2624756800f12b5019e00180070002008c01080658c9a210c52e8839170a31242c9892c807717bc8e081a2801f00ec59185b51a6e067c47c826b08e211e40674007800e04b44218a5d001d00460328000801f0ed4003c0030c9a20e4558800f0022001c02dc5d700b60002019c1ff0002005c7be842b074e079c41f4011802201b4001864d10722ac461c896700662672008c06d0022001c05985ef19510046008800300cd004600180070bae01b4337864d10722ac434a85ef0b524ad47bc8f071a6a0654008406d8006019c036866f000e00042eb91ff10722ac434a85ef0b5621547bc83a70856160a036c003000e005c033c66f181a2784a34406181ba257202ec07b079e02ec698405b80c207cc0fe820303f20172021c061040a018a00bc5d7000207ac00c4011800619344218a5d10722ac441d8b2b1576001c0008341052a0a6417d812b1efa07cc3378ca91cd2024c7ba4007800e0fea007cc39142d001e00389630086253415f8899001e037c8ff883b108220e455d8b2b147a2ac44fe8011005a0acc0318999137e) (ReplayFast.packedGroup 6 0xc1c06985cf0b6e00cc00484990306504402786f1116e1f0c63f80cf00fa379c05e80c911ee00f4030c3f7117e018404f901a80fb03cc4ae400b86c2054c0058965129e192c06c8017107203fc558806d010a00cc484400b82a617e400540478006011c03e80210006002429981d301be0d040c1864d1076210441c884315ce2e7451e89fd170a29740f18df3035e1b8ca0885cd009e1bc445687a30f5a1f0c3748037019e0d5c0658b1d130a03465118e78819f193441d87db157611ac23f808701a20fda065c499282214cc23d8b1d131631fc04ac95b09ce03240e288ba80fb000c1b0807d0196002a03ec3610006037c1a0864d10762b9c0f1884314ba20e45588075010a02cc4b2919f00da232c2f1890880cf329c8f58d51053e0252017c0090142009c02c85c700020082013c0090142009c084865f00b215cc4288ab100ce03e2013c009014200bc02c865f0b8e04340d28e3b060e0c140858add10ae21644288c511ace2ac478080f922be01b401388b7072a036a017c0a101f2074c02c85c70682197c06d8add10ae2164428802f1ace2ac40368c19182e457c2ff83d5019d010e03e91d4800f001c021402b800e00aa071c00701c503a6003813a81cb001c09c40e1800e09d206ec00716bd000600082b6807f000401f40d9800e075206bc00105510356000814c81a7001c61e40d1800e0dd2067c007085d004e0038012819b001c1fa40cb8002487a061c001246903060038b50817b001c76f40bb800e3b1205ac00715d502ce0038c00815f00046ad40a980021632051c00701ed026e00081ac812b00040994093800e400a048c00729c5023600383428117001c6b2408980024baa043c007099502160038b048107001c6b14079800e371a03ac0071fbd01c6003873080df001c3fe406d800e36ca033c0071719019600088a880c7001c34a4061800e134a02fc00113a5016e00080f480b300040784055800225fa029c00101d90146000893c809b00044d0404b80022732022c00113b501060008990806b00044d7401f800e19da00ec00112a9002600488bc801b28dc06085aa8017001c6064009800200c402680010062192c41d884110862c8c6b38b9d147a29745bf81dd23a200244bf8035132100260ee80310016002423d8021003a192c41d8b2316fe007c006401d8002192c41d8b231082359c377852124da48d493089d3003a355c05e401f800e0084025864b1076210c52e87db165614842c5804118ca3b7c0cf88f70f7e011430481250252007a022c0070096049c091801f8a363bd4268400d8682192c41d8b2316fe210451e8d67008a00045bf8d670a4249b491a93ed003e0032022c001000e0d0459191d10a4200842c5896b06a2319423c804508c2172400f81cf28a218f2022c5210de21bd447b8757033e0112005c0010062002c026c1dd1399002e000800706c200c4005944f1819002e003800106c2192c41c8ab1108228f441d8b2316fe2b9c2e981e3001636cc690404185c60a62018c001000e0104018804d0c2600844e2864b15d630f441d92810b6631c43ed856121de0fb479a84cb08e2269a026c001000e010411789c4808300c4010864b10762b9c5e5804680630d84020804700a20134003864b1076210441c8ae71ace2ac47ef81e3160a26242318053006230f2029c007159101460ee90e91c9500c62d985cd11ea050c018404d800e311c023c00100b1010601c80070c9620ec5738e371fbe2f2c003864b1086297441c8ab1107600cc44c88b704fa1dac121862b26fd00e6000854a8067001c2e68c3c806302d469d40098002001c00480a101e202e4a3b80da8053001c05c802900a900be18281a71021009e00388bf04862cbc80340098002009c004899913424c0c53380208013001c0008027001222644e289bf0c921284574883b15762b9c7af80f70de200bc0108030805f001c235802e806300044e28839156214d200ad0bb09cd002600a8003001100560008027006220ec4218a5d000600044548015004200b2013c0030002009c4d081dd1331009e01380030002001c4e2864d10762b9c5558fdf01ee4a2401989c70436184c12640338002001c4e2883915622c1414493c111e9009e001800900060004018884314ba20ec45480150042009a00ac00721261f6c55d846b002a020ca088f371ab20e4436687bf0071009e0038001006220ec8498839156222a41b08b0512d636cc3b688bf11be369c013400b800e002a016c001000e192c41c8ab1243e1a544ed4029a0d20312012c00f10750026326883b15762cac5638025151e001c326883b21260022012c6430a4e14947408088804700044b54019800e0c1c0579002802f001c875400f800e3192005cb5b14750026003864910762b9c2e98b2315d24b3c45688db1ddd001e0048001800e009400c80070cbe002c01185d70066003c06284710001002e003865f003203e4005810d0006028400b800f018a00b4337847103aa00a4292852700810006016866f00020c3c34682ef1b5e218c04387b280830314238866f01b634f40248d1c805300b43378001061e2fb439885b310ca0bba00cc0070032009611580008033006400380b901f2197c0268023800e0a1c32f4019800e02e4000801900421ad4235806f0042001c050800b021a3c440814019800e)) (q (ReplayFast.packedGroup 6 0x157c012400380020d840018059025e02ac2fc82c480070d8400081570c9620e455880888003000c005801900420164002826d0001001600c80050042002c02c802f01b6118c2cf85b305c100160178533001602ac00c8021021601641a0801b017211ac0078007018a354c002802b20d203e2002c0c5017211ac02c810b18a60044a048f5f000a1dac0db87d50fd60a8404540058b9a173c02787a3073a00147d58bf10025003e00e8058800f006424c83350042002c00d80b908d6016401780ab0216001c0868027016e2f5c3e387cd15761f2c53a8d670fd6215ca088df3001e16cc3d38c7f056a3cd435890db028622fc13881bb0029009e00c800b004211ac05880591daa05ec1c3869a800f0064010800b003602e42358059005e14cc05581d301f2009c05b8057000e00c45eb852d060a1f1c55d86c5035227f43f580bf0e720324a08901b1175009e005805900320cd4010802f05ae036c0bd85b30bb23d6c6f9910502fa21641b18d6704de305a00ec26d020614a4041401b805e002c00c80210156006c0628d5301b5006e00580ab00b2006c16f81028037002c00c80f300f60e941df836f066a11ec01080590a66042c06d8463003a17bc86d829f1cde006c2d985cf23de153c0ca81f503ee030417d830706c6013c0b481550f46147c25a839f0fda0ecc67e401d804228dc3ba82b5189216cc146401b8b9a117c0464019804e14cc005865f021601641a0801b0172007401d80f901d200640078cc9005100ee06680c4803b002c01d801b01720074013865f01f200f402e800b00b2197c06d8463057a02342d9826d21de05cc0c0403d801617bc08280db057a0aac7ad830d0232010a018c0ad0125006e005865f00b2036c845800b0076016401380db0cbe006c06290750206118c02d810b0bde03e4018803d016e03ec62480e50fd205a4584918680630c348828a151eb60e9c459401b8016009c00e80db08c6016c32f80310016197c07c80db08c6042c02c85ef020a01ec1e791e71d4e1004072920302d2006a01dc00b01b6197c02c908b0016009c00e803b018a03e42bd80db007a02dc0638c490fda323c5c48dfb054d00f600580590cbe118c085834101be312407287eb0fd22b9c55881e301c500ee06d84630cbe00ec018c517167a018a00ec00b0cbe02ac05d80da801b192c00b883b10722b9c5958ab100ea2a3c8af806d0079002e01c800b008e000c0c1801d0006014400580470c9a20ec5738abb006200846f985b3009a0cd481080610dc652d44ce8613001901360108df30b66008403d859f01320e948f7886d01010076326883b15ce01d401081e31086297441c8b850fb600c46f986e30b66173402688ad0e3e0072028c04700160d0406f800300a2037c02380618006193441d8ae700ea00840f1884314ba20e44fe818300160d046f986e30b9a22dc030824500d63cd4539851f0ac23b32030d411117e146464e8a2302924eec4ad40518042193441d8ae703c6210c52e8839170a00c40d78df30b661b8c0268e79172e288a026c59f1355011e00183610c9620ec41c8ae716562ac4547808f008b467c036807503c6021445f93b9116d00f68fb8033154100b611e864e801f01d405181e3116d002e007800b0096014432482cd1076002455d802d0166011401094b501e60132016c00b0046012c00786491086297441c8b8513fa210451e8d6710762cac02882cd00120d0402380211a0e02f401a802d066a00f41138463008100f60618deb14060ab2016c17103a614cc166804b00ca00b40308de7007a115411d8e05083500f637a86f10e7a00f2030c0651c6a1102023c04b01660d82016c06500d62842005c02d001e3edc004800b0042011c49b818d10762aeca5a80f31335011e007802d001600847db80090c9600cc06980b51076210441c88430b9e16dc18387db147a27f452e81832822013c37888b70f8631fc067807d1bce02f406488f700c21b3201ec1a911c21b32016c02d0042003c7db803d0306193441d88411072210c57387db147a2e1452e81e300ea37cc37194110b9a013c36a86f10f861c9400e89a912be31fc6f380bd11ee0fdc043403d805a0084348800f1f6e00f43268965126e035c41d88411072210c2e785b70b9a2b9c6b389fd14ba078ca0880c9014e242470290bb131500f60c18499005a00840e9800f1f6e002429983410c9600cc06980b51076210441c88430b9e16dc1838b2b1ace2e7451e89fd14ba504445b88ad0dea013c373875d0f4e31fc3dd873d0f46033c04a846300fe2c7428f81c1006e06a40738298805b0d840078fb70c9a20ec41c8ae71562078c03a8085016625948cf806d2772242200ec0dd1cf23a4428c400f808e00f4032804b003a39d4325883b107227f45c28023037a382c153814f005a008404f803508e22a1414e800e813f00f401180471cea012c325802d001200744208a3d2526017c501817a805b39d4016403d8682037c0238153007a22744b2894f0c96005c41c8843006603fc4fe8a5d01923c6201ec341008e037c00580210d22054c32580d3016a00cc42088391086173c1838d67147a27f45c28a5d007a060c37a804f0f121eb463f80d12822257c4a481bd1c1603242738da5065900f602381530c96210c52e883913fa210451e883b0fb6037c0058021016a) (q (ReplayFast.packedGroup 4 0x1b8c4c085b312f633dc15a8613007e01a46a840058002055c325883b15ce20e455888850042260402289588007000c00280f901560004084810b00b2055c010800b018a11c4003800f10ae21643b48c8f1b22322c0388d6700ee061c1978be50a5614b406d83bd026e004421186fd00921cec47782a7035215748d3401181b6065405080ab00b216cc2e685cf0aae004405283870e7a35f422c86eb006e0f92008c1950352025c2a8400f800a000c010805900023f2408440078a42001c2b9400b8006001407c80ab00b2000409781090216055c010800b04da040c06a8cfb0a5217c442b807100f2322c039847904ee379c81e80e10ea90016000815700060084008804b000a00d40168040800b0044007800300962e9c4208a3d0046008441d80bd0dde019400982fd05fe002c061805f000a379c23c8651118607ec04d40138002055c0088023001e012c5d3883913fa0cbc4208a3d00ca18241a780410026030c05780051bce02741db40138016000a008c00f060200040ab80b4801f000402a897912b2055c325883b0dde000c4208a3d15ce01d44428017006622b43a9801112f6002c00740118be216dc04886071bce0842007c0030002055c4bc802112e600b44b7400b8002014c033400780de2142002c841147a012c06180af0152) (ReplayFast.packedGroup 1 0x301b60004084805929aa076a001c0390002055c00183010169000e000800302ae0024325883b15ce2564002800d003e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314263 : (runProg 6 (evenMask 217) (s2314263,get4 s2314263 0) p2314263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h44 h46 h47 h48 h52 h56 h58 h59 h64 h89 h93 h100
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u90 := (R u26 Z1269 26)
  have u29 := (R u93 Z1428 93)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2314263 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,Z998,Z1884,(R u56 Z2815 56)⟩,⟨⟨(R u71 Z312 71),(R Z3909 u91 91),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1194,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3199⟩,⟨⟨Z574,(R Z3992 u100 100),Z574,Z574⟩,(R u26 Z1494 26),Z2420,Z3388⟩,⟨⟨(R Z789 u112 112),Z4101,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u65 Z1673 65),(R (R Z2694 u100 100) u120 120),Z3602⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,(R u6 Z1063 6),(R u6 Z1924 6),(R Z2853 u120 120)⟩,⟨⟨Z421,Z3929,Z421,Z421⟩,(R Z1343 u25 25),(R (R Z2194 u44 44) u59 59),Z3245⟩,⟨⟨(R u6 Z635 6),Z4012,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1541,(R u57 Z2490 57),Z3443⟩,⟨⟨(R u26 Z856 26),Z4121,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1724,Z2729,Z3639⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3862,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1103 70),(R u7 Z1977 7),(R u57 Z2924 57)⟩,⟨⟨Z478,(R Z3950 u91 91),Z478,Z478⟩,Z1385,(R (R Z2271 u100 100) u112 112),(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z682,(R Z4033 u91 91),Z682,Z682⟩,Z1587,(R (R Z2565 u52 52) u58 58),Z3500⟩,⟨⟨Z911,Z4148,Z911,Z911⟩,Z1760,Z2760,Z3666⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3881,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R u56 (R u48 Z2025 48) 56),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z528,Z3970,Z528,Z528⟩,(R (R Z1423 u90 90) u91 91),(R (R Z2325 u105 105) u125 125),Z3339⟩,⟨⟨(R u71 Z729 71),(R Z4068 u91 91),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1631,Z2613,Z3550⟩,⟨(R Z977 u52 52),(R (R Z1820 u44 44) u52 52),Z2796,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,Z1892,Z2820⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3915 u100 100),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1214 u120 120),Z2154,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z578,Z3996,Z578,Z578⟩,(R Z1505 u29 29),Z2425,Z3417⟩,⟨⟨(R u1 Z798 1),(R Z4106 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1695,(R (R Z2699 u100 100) u120 120),Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3832,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),(R u70 Z1944 70),(R Z2857 u120 120)⟩,⟨⟨(R u26 Z431 26),Z3935,(R u26 Z431 26),(R u26 Z431 26)⟩,(R Z1347 u59 59),Z2205,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u6 Z647 6),(R Z4017 u91 91),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1553,(R u57 Z2499 57),Z3463⟩,⟨⟨Z868,Z4126,Z868,Z868⟩,(R Z1741 u100 100),(R (R Z2747 u113 113) u125 125),Z3645⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3866,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),(R u71 Z1999 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z486,(R Z3956 u100 100),Z486,Z486⟩,(R u26 Z1389 26),Z2294,Z3319⟩,⟨⟨(R u7 Z694 7),Z4038,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1595,Z2580,Z3509⟩,⟨⟨Z921,Z4153,Z921,Z921⟩,Z1772,(R u56 Z2765 56),Z3708⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3885,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1155 71),(R u57 Z2067 57),(R u57 Z3110 57)⟩,⟨⟨(R Z550 u44 44),Z3976,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u93 Z1456 93),Z2361,Z3353⟩,⟨⟨Z739,(R Z4074 u91 91),Z739,Z739⟩,Z1637,(R (R Z2619 u52 52) u59 59),Z3566⟩,⟨Z982,(R (R Z1824 u44 44) u52 52),(R Z2802 u120 120),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3803,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1025 u5 5) u29 29),(R Z1902 u69 69),Z2832⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3919,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u26 Z1286 26),(R (R Z2164 u105 105) u122 122),Z3211⟩,⟨⟨Z584,Z4002,Z584,Z584⟩,(R u93 Z1516 93),(R Z2431 u112 112),Z3427⟩,⟨⟨(R u1 Z811 1),(R Z4111 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1701,Z2703,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),(R u70 Z1951 70),(R u56 Z2875 56)⟩,⟨⟨Z443,Z3940,Z443,Z443⟩,(R u26 Z1377 26),(R (R Z2220 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4022,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u93 Z1562 93),(R u57 Z2506 57),Z3477⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z4131,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,(R Z1745 u100 100),(R (R Z2752 u113 113) u125 125),Z3653⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3873,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),(R u71 Z2004 71),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z495,Z3960,Z495,Z495⟩,Z1393,(R (R Z2300 u46 46) u47 47),Z3323⟩,⟨⟨(R Z709 u47 47),Z4043,(R Z709 u47 47),(R Z709 u47 47)⟩,(R Z1611 u64 64),(R (R Z2589 u113 113) u122 122),Z3515⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z4159,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1789,Z2770,Z3715⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3898,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u56 Z1170 56),(R u57 Z2076 57),(R u57 Z3122 57)⟩,⟨⟨Z554,Z3980,Z554,Z554⟩,(R u93 (R u89 Z1465 89) 93),Z2372,Z3375⟩,⟨⟨(R u48 Z752 48),Z4091,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u1 Z1644 1),(R (R Z2642 u113 113) u123 123),Z3572⟩,⟨Z987,Z1866,(R u56 Z2807 56),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3823,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u93 Z1045 93),(R u6 Z1912 6),Z2846⟩,⟨⟨(R u1 Z370 1),Z3925,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2170,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R u93 Z616 93),Z4006,(R u93 Z616 93),(R u93 Z616 93)⟩,(R Z1533 u90 90),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3436⟩,⟨⟨Z849,Z4116,Z849,Z849⟩,Z1710,Z2723,Z3620⟩⟩,⟨⟨⟨Z163,Z3858,Z163,Z163⟩,(R u70 Z1097 70),(R u7 Z1965 7),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3944,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,Z1381,Z2253,Z3303⟩,⟨⟨(R u70 Z674 70),Z4027,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1570,Z2551,Z3488⟩,⟨⟨Z903,Z4137,Z903,Z903⟩,Z1751,(R u56 Z2756 56),Z3660⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3877,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1139 71),(R u56 Z2017 56),Z3097⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3966,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,Z1419,Z2306,Z3331⟩,⟨⟨(R u71 Z721 71),(R Z4064 u91 91),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1620,Z2594,Z3540⟩,⟨⟨Z968,Z4166,Z968,Z968⟩,(R Z1797 u100 100),Z2785,Z3721⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3903,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u56 Z1181 56),(R u57 Z2083 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z563,(R Z3986 u91 91),Z563,Z563⟩,(R (R u93 Z1478 93) u125 125),(R Z2378 u112 112),Z3382⟩,⟨⟨Z768,Z4096,Z768,Z768⟩,(R u1 Z1653 1),Z2675,Z3578⟩,⟨Z993,Z1879,(R u56 Z2811 56),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,Z1886,Z2817⟩,⟨⟨(R u71 Z313 71),(R Z3910 u91 91),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1200,(R (R Z2141 u44 44) u58 58),Z3200⟩,⟨⟨Z575,Z3993,Z575,Z575⟩,Z1496,Z2421,Z3390⟩,⟨⟨(R Z790 u112 112),(R Z4102 u100 100),(R Z790 u112 112),(R Z790 u112 112)⟩,(R u65 Z1679 65),(R Z2695 u120 120),Z3603⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),(R u70 Z1938 70),(R Z2854 u120 120)⟩,⟨⟨(R u26 Z424 26),Z3930,(R u26 Z424 26),(R u26 Z424 26)⟩,(R (R Z1344 u25 25) u59 59),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3246⟩,⟨⟨(R u6 Z638 6),Z4013,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1543,(R u57 Z2493 57),Z3445⟩,⟨⟨Z858,Z4122,Z858,Z858⟩,Z1725,Z2730,Z3641⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3863,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1105,(R Z1979 u47 47),(R u57 Z2926 57)⟩,⟨⟨Z480,Z3953,Z480,Z480⟩,(R u26 Z1386 26),(R (R Z2274 u100 100) u112 112),(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z686,Z4035,Z686,Z686⟩,Z1589,(R Z2566 u58 58),Z3501⟩,⟨⟨Z913,Z4150,Z913,Z913⟩,Z1763,Z2761,Z3670⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3882,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1150 71),(R u56 (R u48 Z2028 48) 56),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z532,Z3973,Z532,Z532⟩,(R (R Z1424 u90 90) u91 91),(R (R Z2327 u105 105) u125 125),Z3341⟩,⟨⟨(R u71 Z730 71),(R Z4070 u91 91),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1634,(R (R Z2615 u52 52) u59 59),Z3551⟩,⟨Z978,(R Z1821 u44 44),Z2797,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3791,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1003,Z1895,Z2821⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3916 u100 100),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1215 u120 120),Z2156,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z579,Z3997,Z579,Z579⟩,(R u93 Z1509 93),Z2427,Z3422⟩,⟨⟨(R u1 Z802 1),(R Z4107 u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1696,Z2700,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1076 6),(R u70 Z1947 70),(R u56 Z2862 56)⟩,⟨⟨(R u26 Z433 26),Z3936,(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R Z1348 u25 25) u59 59),Z2214,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4019,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1555 u29 29),(R u57 Z2502 57),Z3469⟩,⟨⟨Z884,Z4127,Z884,Z884⟩,(R Z1742 u100 100),(R (R Z2748 u113 113) u125 125),Z3649⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3867,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),(R u71 Z2000 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z487,Z3957,Z487,Z487⟩,(R u26 Z1390 26),(R (R Z2297 u46 46) u47 47),Z3320⟩,⟨⟨(R u7 Z697 7),Z4039,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1601,Z2583,Z3510⟩,⟨⟨Z931,Z4155,Z931,Z931⟩,Z1783,(R u56 Z2766 56),Z3710⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3886,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1156 71),(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨⟨(R Z551 u44 44),Z3977,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u93 (R u89 Z1459 89) 93),Z2362,Z3357⟩,⟨⟨(R u48 Z746 48),(R Z4075 u91 91),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1638,Z2626,Z3568⟩,⟨Z983,(R (R Z1825 u44 44) u52 52),(R Z2803 u120 120),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3805,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1028 u5 5) u29 29),(R Z1904 u69 69),Z2843⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3920,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u26 (R Z1290 u25 25) 26),(R (R Z2166 u105 105) u122 122),Z3226⟩,⟨⟨Z587,Z4003,Z587,Z587⟩,(R u93 Z1517 93),(R Z2432 u112 112),Z3432⟩,⟨⟨(R Z814 u25 25),(R Z4112 u100 100),(R Z814 u25 25),(R Z814 u25 25)⟩,Z1704,Z2712,Z3617⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,(R u70 Z1091 70),Z1952,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z460,Z3941,Z460,Z460⟩,(R u26 Z1378 26),(R Z2221 u123 123),Z3291⟩,⟨⟨(R u70 Z668 70),Z4023,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u93 Z1563 93),Z2541,Z3479⟩,⟨⟨Z898,Z4133,Z898,Z898⟩,Z1746,Z2753,Z3654⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3874,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),Z2005,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z496,Z3961,Z496,Z496⟩,Z1394,(R Z2301 u46 46),Z3325⟩,⟨⟨(R u71 Z714 71),Z4045,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1612 u64 64),(R Z2590 u113 113),Z3517⟩,⟨⟨Z951,Z4160,Z951,Z951⟩,(R Z1794 u100 100),Z2771,Z3716⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3900,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u56 Z1172 56),(R u57 Z2078 57),(R Z3129 u29 29)⟩,⟨⟨Z556,Z3981,Z556,Z556⟩,(R u93 (R u89 Z1466 89) 93),Z2374,Z3376⟩,⟨⟨(R u48 Z755 48),Z4092,(R u48 Z755 48),(R u48 Z755 48)⟩,(R u1 Z1647 1),(R Z2643 u113 113),Z3574⟩,⟨Z988,Z1869,(R u56 Z2808 56),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3825,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1053 u69 69) u81 81),(R u6 Z1915 6),Z2847⟩,⟨⟨(R u1 Z373 1),Z3926,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2185,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u93 Z622 93),Z4009,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1534,(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3437⟩,⟨⟨(R u26 Z850 26),Z4117,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1715,Z2724,Z3632⟩⟩,⟨⟨⟨Z164,Z3859,Z164,Z164⟩,(R u70 Z1099 70),(R u7 Z1968 7),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R Z473 u90 90),Z3945,(R Z473 u90 90),(R Z473 u90 90)⟩,Z1382,Z2259,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u70 Z676 70),Z4029,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u93 Z1575 93),Z2560,Z3491⟩,⟨⟨Z905,Z4138,Z905,Z905⟩,Z1752,(R u56 Z2757 56),Z3661⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3878,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1142 71),(R u56 (R u48 Z2019 48) 56),Z3098⟩,⟨⟨(R Z525 u91 91),Z3967,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1420,Z2311,Z3333⟩,⟨⟨(R u71 Z723 71),(R (R Z4065 u91 91) u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1622,Z2606,Z3545⟩,⟨⟨(R Z973 u52 52),Z4167,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1800,Z2786,Z3722⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3904,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1184,Z2117,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z566,Z3989,Z566,Z566⟩,Z1481,(R Z2379 u112 112),Z3384⟩,⟨⟨Z771,Z4097,Z771,Z771⟩,(R u1 Z1656 1),Z2677,Z3579⟩,⟨Z995,Z1880,(R u56 Z2812 56),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1000,Z1889,Z2818⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3913,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1212 u120 120),(R (R Z2142 u46 46) u58 58),Z3204⟩,⟨⟨Z576,Z3994,Z576,Z576⟩,(R u26 Z1499 26),Z2422,Z3412⟩,⟨⟨(R Z791 u112 112),(R Z4103 u100 100),(R Z791 u112 112),(R Z791 u112 112)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2696 u100 100) u120 120),Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1071 6),(R u70 Z1940 70),(R Z2855 u120 120)⟩,⟨⟨(R u26 Z427 26),Z3933,(R u26 Z427 26),(R u26 Z427 26)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2196 u47 47) u59 59),Z3247⟩,⟨⟨(R u6 Z641 6),Z4014,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1544,(R u57 Z2496 57),Z3446⟩,⟨⟨(R u26 Z860 26),Z4123,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1727,Z2736,Z3642⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3864,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1110,(R u71 Z1993 71),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨Z481,Z3954,Z481,Z481⟩,(R u26 Z1387 26),(R (R Z2275 u100 100) u112 112),Z3317⟩,⟨⟨(R u7 Z688 7),(R Z4036 u100 100),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1590,(R (R Z2567 u52 52) u58 58),Z3505⟩,⟨⟨Z916,Z4151,Z916,Z916⟩,Z1768,Z2762,Z3686⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3883,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1152 71),(R (R (R Z2062 u100 100) u112 112) u120 120),(R Z3103 u123 123)⟩,⟨⟨Z533,Z3974,Z533,Z533⟩,(R (R Z1425 u90 90) u91 91),(R (R Z2328 u105 105) u125 125),Z3351⟩,⟨⟨(R u71 Z732 71),(R Z4071 u91 91),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1635,(R (R Z2616 u52 52) u59 59),Z3563⟩,⟨Z979,(R Z1822 u52 52),(R Z2800 u120 120),Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3792,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z1004,(R Z1900 u69 69),Z2823⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3917,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u26 Z1280 26),Z2158,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z580,Z3998,Z580,Z580⟩,(R u93 Z1510 93),(R Z2429 u112 112),Z3424⟩,⟨⟨(R u1 Z804 1),(R Z4108 u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1698,Z2701,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1077 6),(R u70 Z1949 70),(R u56 Z2863 56)⟩,⟨⟨(R u26 Z437 26),Z3937,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1375,(R (R Z2217 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z661 70),(R Z4020 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1558 u29 29),(R u57 Z2503 57),Z3470⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z4129,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,(R Z1743 u100 100),(R Z2750 u125 125),Z3651⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3868,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),(R u71 Z2002 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z490,Z3958,Z490,Z490⟩,(R u26 Z1391 26),(R (R Z2298 u46 46) u47 47),Z3321⟩,⟨⟨(R u7 Z700 7),Z4041,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1609 u64 64),Z2586,Z3512⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z4156,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1784,(R u56 Z2767 56),Z3712⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3896,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1158,(R u57 Z2072 57),(R u57 Z3116 57)⟩,⟨⟨(R Z552 u44 44),Z3978,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u93 (R u89 Z1460 89) 93),Z2363,Z3372⟩,⟨⟨(R u48 Z749 48),(R Z4076 u91 91),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1639,Z2630,Z3569⟩,⟨Z984,Z1852,(R Z2805 u120 120),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u93 Z1032 93),Z1905,Z2844⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3921,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R (R Z2167 u105 105) u122 122),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z4004,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1522,(R Z2433 u112 112),Z3433⟩,⟨⟨Z845,Z4113,Z845,Z845⟩,Z1705,Z2721,Z3618⟩⟩,⟨⟨⟨Z161,Z3841,Z161,Z161⟩,(R u70 Z1093 70),Z1958,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3942,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,(R u26 Z1379 26),(R (R Z2222 u105 105) u123 123),Z3294⟩,⟨⟨(R u70 Z670 70),Z4025,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u93 Z1564 93),Z2547,Z3481⟩,⟨⟨Z900,Z4134,Z900,Z900⟩,Z1748,(R u56 Z2754 56),Z3656⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3875,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),(R u48 Z2013 48),Z3095⟩,⟨⟨Z507,Z3962,Z507,Z507⟩,Z1395,(R Z2302 u47 47),Z3327⟩,⟨⟨(R u71 Z717 71),Z4046,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1613 u64 64),(R (R Z2591 u113 113) u122 122),Z3521⟩,⟨⟨Z952,Z4161,Z952,Z952⟩,(R Z1795 u100 100),Z2778,Z3718⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3901,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u56 Z1176 56),(R u57 Z2080 57),Z3158⟩,⟨⟨Z560,Z3982,Z560,Z560⟩,(R u93 Z1468 93),(R Z2376 u112 112),Z3378⟩,⟨⟨(R u48 Z758 48),Z4093,(R u48 Z758 48),(R u48 Z758 48)⟩,(R u1 Z1649 1),(R (R Z2644 u113 113) u123 123),Z3575⟩,⟨Z990,(R Z1874 u5 5),(R u56 Z2809 56),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3826,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,(R u6 Z1918 6),Z2849⟩,⟨⟨(R u1 Z377 1),Z3927,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1328,(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4010,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1539,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3439⟩,⟨⟨Z852,Z4118,Z852,Z852⟩,Z1716,Z2725,Z3633⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3860,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1100 70),(R u7 Z1971 7),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z474,Z3946,Z474,Z474⟩,Z1383,Z2265,(R Z3313 u112 112)⟩,⟨⟨(R u70 Z677 70),Z4030,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u93 Z1576 93),(R (R Z2562 u52 52) u58 58),Z3495⟩,⟨⟨Z907,Z4139,Z907,Z907⟩,Z1754,Z2758,Z3663⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3879,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R u48 Z2022 48),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3968,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,Z1421,Z2317,Z3335⟩,⟨⟨(R u71 Z726 71),(R Z4066 u91 91),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1626,Z2607,Z3546⟩,⟨(R Z975 u52 52),Z1803,Z2787,Z3724⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3905,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1190,Z2126,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z568,Z3990,Z568,Z568⟩,(R u26 Z1492 26),(R Z2381 u112 112),Z3385⟩,⟨⟨Z777,Z4099,Z777,Z777⟩,(R u1 Z1659 1),Z2682,Z3598⟩,⟨Z996,Z1881,(R u56 Z2813 56),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,Z1890,Z2819⟩,⟨⟨Z315,Z3914,Z315,Z315⟩,(R Z1213 u120 120),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z577,Z3995,Z577,Z577⟩,(R u26 Z1500 26),Z2424,Z3415⟩,⟨⟨(R u1 Z795 1),(R Z4104 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1693,(R (R Z2698 u100 100) u120 120),Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3831,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1073 6),(R u70 Z1941 70),(R Z2856 u120 120)⟩,⟨⟨Z428,Z3934,Z428,Z428⟩,(R (R Z1346 u25 25) u59 59),Z2201,Z3257⟩,⟨⟨(R u6 Z644 6),Z4015,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1552,(R u57 Z2497 57),Z3460⟩,⟨⟨(R u26 Z863 26),Z4125,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1736,Z2742,Z3644⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3865,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1113 7),(R u71 Z1997 71),Z3052⟩,⟨⟨Z484,(R Z3955 u100 100),Z484,Z484⟩,(R u26 Z1388 26),Z2276,Z3318⟩,⟨⟨(R u7 Z691 7),Z4037,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1592,Z2579,Z3508⟩,⟨⟨Z919,Z4152,Z919,Z919⟩,Z1769,(R u56 Z2764 56),Z3707⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3884,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1153 71),(R (R (R Z2063 u100 100) u112 112) u120 120),(R u57 Z3106 57)⟩,⟨⟨Z538,Z3975,Z538,Z538⟩,(R u93 (R u89 Z1455 89) 93),Z2360,Z3352⟩,⟨⟨Z735,(R Z4072 u91 91),Z735,Z735⟩,Z1636,(R (R Z2618 u52 52) u59 59),Z3564⟩,⟨Z981,(R (R Z1823 u44 44) u52 52),(R Z2801 u120 120),Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3801,Z35,Z35⟩,Z1017,(R Z1901 u69 69),Z2824⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3918,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u26 Z1283 26),Z2161,(R Z3210 u122 122)⟩,⟨⟨Z581,Z4001,Z581,Z581⟩,(R u93 Z1511 93),(R Z2430 u112 112),Z3425⟩,⟨⟨(R u1 Z808 1),(R Z4110 u100 100),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1699,Z2702,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),(R u70 Z1950 70),(R u56 Z2869 56)⟩,⟨⟨(R u26 Z440 26),Z3938,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u26 Z1376 26),(R (R Z2219 u105 105) u123 123),(R Z3261 u125 125)⟩,⟨⟨(R u70 Z664 70),Z4021,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1560 u29 29),(R u57 Z2505 57),Z3472⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z4130,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1744,(R (R Z2751 u113 113) u125 125),Z3652⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3872,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1122 7),(R u71 Z2003 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z493,Z3959,Z493,Z493⟩,Z1392,(R (R Z2299 u46 46) u47 47),Z3322⟩,⟨⟨(R u7 Z703 7),Z4042,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1610 u64 64),(R (R Z2588 u113 113) u122 122),Z3514⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z4157,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1786,(R u56 Z2768 56),Z3713⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3897,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1163,(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨⟨(R Z553 u44 44),Z3979,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u93 Z1462 93),Z2365,Z3373⟩,⟨⟨Z751,(R Z4090 u100 100),Z751,Z751⟩,Z1640,(R (R Z2641 u113 113) u123 123),Z3570⟩,⟨Z986,Z1860,Z2806,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3816,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u93 Z1039 93),(R u6 Z1909 6),Z2845⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3922,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R (R Z2168 u105 105) u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u93 Z609 93),Z4005,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1523,(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3434⟩,⟨⟨(R u26 Z847 26),Z4114,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1707,Z2722,Z3619⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,(R u70 Z1095 70),(R u7 Z1962 7),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3943,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,Z1380,Z2252,Z3297⟩,⟨⟨(R u70 Z673 70),Z4026,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1569,Z2548,Z3486⟩,⟨⟨Z902,Z4135,Z902,Z902⟩,Z1749,(R u56 Z2755 56),Z3658⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3876,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1132,(R u48 Z2016 48),Z3096⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3965,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,Z1418,Z2304,Z3328⟩,⟨⟨(R u71 Z720 71),Z4047,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1614,(R (R Z2592 u113 113) u122 122),Z3524⟩,⟨⟨Z957,Z4165,Z957,Z957⟩,(R Z1796 u100 100),Z2784,Z3719⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3902,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u56 Z1178 56),(R u57 Z2081 57),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z562,(R Z3985 u91 91),Z562,Z562⟩,(R u93 (R u89 Z1471 89) 93),(R Z2377 u112 112),Z3380⟩,⟨⟨Z760,Z4095,Z760,Z760⟩,(R u1 Z1650 1),(R (R Z2646 u113 113) u123 123),Z3577⟩,⟨Z992,(R Z1875 u5 5),(R u56 Z2810 56),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3827,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1060 6),(R u6 Z1921 6),Z2850⟩,⟨⟨(R u1 Z379 1),Z3928,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1339,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z633,Z4011,Z633,Z633⟩,Z1540,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3441⟩,⟨⟨(R u26 Z854 26),Z4120,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1718,Z2726,Z3635⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3861,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1102 70),(R u7 Z1974 7),(R u57 Z2923 57)⟩,⟨⟨Z477,(R Z3949 u91 91),Z477,Z477⟩,Z1384,(R (R Z2270 u100 100) u112 112),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R u70 Z679 70),Z4031,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1585 u91 91),(R (R Z2563 u52 52) u58 58),Z3498⟩,⟨⟨Z909,Z4147,Z909,Z909⟩,Z1757,Z2759,Z3665⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3880,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u56 Z2023 56),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z527,Z3969,Z527,Z527⟩,(R (R Z1422 u90 90) u91 91),(R (R Z2323 u105 105) u125 125),Z3337⟩,⟨⟨(R u71 Z727 71),(R Z4067 u91 91),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1628,Z2610,Z3547⟩,⟨(R Z976 u52 52),Z1812,Z2788,Z3733⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3906,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1191,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3198⟩,⟨⟨Z569,(R Z3991 u100 100),Z569,Z569⟩,(R u26 Z1493 26),Z2419,Z3386⟩,⟨⟨(R Z787 u112 112),Z4100,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u65 Z1670 65),Z2688,Z3599⟩,⟨Z997,Z1883,(R u56 Z2814 56),Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314263 ok2314263)
