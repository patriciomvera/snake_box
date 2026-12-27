import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8389615707) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 704517) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12685107373) (lf 69825498701903)) (node (node (lf 9961593105864873607174) (lf 3293443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 1187926) (lf 102815948431523) (lf 102815948431523)) (lf 1153025970560958624) (lf 1892455)) (node (node (lf 100615985488019) (lf 3375413) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174686377) (lf 15704965174) (lf 16174686377) (lf 16174686377)) (lf 129207314800843) (lf 1071986469458690250)) (node (node (lf 6375858207) (lf 3457381) (lf 6375858207) (lf 6375858207)) (lf 66524279136309) (lf 1794259) (lf 9372026984762366017710))) (node (node (node (lf 1597603) (lf 2089087) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 16912449541) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 1008928926708908190)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 16912621692) (lf 7315365933) (lf 7315365933)) (lf 14161633475) (lf 131407143297191)) (node (node (lf 828750302635278484) (lf 3178813) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12282388643) (lf 15033172054) (lf 12282388643) (lf 12282388643)) (lf 14027432133) (lf 139104396091627)) (node (node (lf 10805829789) (lf 3457393) (lf 10805829789) (lf 10805829789)) (lf 136901614297257) (lf 52232641470535) (lf 141303419363561))) (node (node (node (lf 1122439) (lf 1153061708850118846) (lf 1122439) (lf 1122439)) (node (lf 31339370061863) (lf 12483354682) (lf 31339370061863) (lf 31339370061863)) (lf 12819292319) (lf 6913024067)) (node (node (lf 10403111059) (lf 3227927) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 139648178307096) (lf 4228243499) (lf 4228243499)) (lf 56630687883331) (lf 62129454227497)) (node (node (lf 120407194820755) (lf 3162443) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 125359358771296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448523) (lf 9298240007368016167084)) (node (node (lf 11208532131) (lf 3187075) (lf 11208532131) (lf 11208532131)) (lf 34638710399003) (lf 12765696389844702937114) (lf 1007699))) (node (node (node (lf 1417361) (lf 17249050873) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 16644104312) (lf 128105521160357) (lf 128105521160357)) (lf 12819308721) (lf 13134568226422340206628)) (node (node (lf 10537345173) (lf 3408169) (lf 10537345173) (lf 10537345173)) (node (lf 8781505959783715651750) (lf 12080300084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127557309087940) (lf 16712016101)) (node (node (lf 12684861595) (lf 3391835) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835849238) (lf 138553901154406) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 12396716465226540220432) (lf 140203907735787)) (node (node (lf 55528894308389) (lf 1105925) (lf 55528894308389) (lf 55528894308389)) (lf 855787295844221098) (lf 2072795) (lf 17114783975)))) (node (node (node (node (lf 286739) (lf 8255135803) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 15033171973) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 52232909938719)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 15033573472) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 56631493189671)) (node (node (lf 1253401) (lf 3506485) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 139650191573046) (lf 3959857203) (lf 3959857203)) (lf 1053962173398221003) (lf 1071985919098699946)) (node (node (lf 14966595743) (lf 3424615) (lf 14966595743) (lf 14966595743)) (lf 31339638497305) (lf 14698569875) (lf 9372022478413690945710))) (node (node (node (lf 172037) (lf 1720444884831944766) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 139271) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705583) (lf 1585320401457250336)) (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 98966247473176) (lf 15906218155) (lf 15906218155)) (lf 1459208065340948484) (lf 8781695141208057757862)) (node (node (lf 1269787) (lf 3244351) (lf 1269787) (lf 1269787)) (node (lf 6863008549520194945170) (lf 16107044950) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15906480325) (lf 130307900350669)) (node (node (lf 10805813401) (lf 3424627) (lf 10805813401) (lf 10805813401)) (lf 16711622837) (lf 8120967255) (lf 141303419347153))) (node (node (node (lf 1122313) (lf 141304359002361) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 14630838362) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015911309487) (lf 15772459235)) (node (node (lf 7748434236364146507923) (lf 3277083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 11274993704) (lf 7449600047) (lf 7449600047)) (lf 13893165251) (lf 136904835916005)) (node (node (lf 981871590655615122) (lf 3211601) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571364) (lf 136354475212896) (lf 846777897163571364) (lf 846777897163571364)) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (lf 94905178115550791936065562) (lf 14967070923) (lf 679987))) (node (node (node (lf 1679493) (lf 141303956250849) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 17046757502) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17248542897) (lf 130307766132963)) (node (node (lf 1237015) (lf 3162411) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 126455917625396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 127557309087880) (lf 136905372803241)) (node (node (lf 1319069) (lf 3318163) (lf 1319069) (lf 1319069)) (node (lf 101717107859607) (lf 16913350780) (lf 101717107859607) (lf 101717107859607)) (lf 132506252353743) (lf 132507192058063)) (node (node (lf 88255274414894044026257412) (lf 1089553) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 855786745484361882) (lf 1843405) (lf 2039929)))) (node (node (node (node (lf 1204357) (lf 208915598884924) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 15435874309) (lf 56628540153895) (lf 56628540153895)) (lf 12685058221) (lf 69825364418591)) (node (node (lf 1695903) (lf 3178761) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 15436226662) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 13208337187768711561254)) (node (node (lf 88520954929301) (lf 3424567) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405347) (lf 125356808634426) (lf 3691405347) (lf 3691405347)) (lf 7315497035) (lf 62129722662957)) (node (node (lf 12819095703) (lf 3309933) (lf 12819095703) (lf 12819095703)) (lf 12416639157) (lf 1613973) (lf 111225344864161882050265136))) (node (node (node (lf 1220741) (lf 141304358953183) (lf 1220741) (lf 1220741)) (node (lf 6715398561535624495238) (lf 10201653272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11732412989545260630046) (lf 17248821457)) (node (node (lf 5570207763) (lf 3358995) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 119856968712216) (lf 12684992677) (lf 12684992677)) (lf 13758931139) (lf 1908841)) (node (node (lf 50031738740763) (lf 3547567) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 123159932829786) (lf 33538661834789) (lf 33538661834789)) (lf 5436465223) (lf 139104396091621)) (node (node (lf 8264866511433774596240) (lf 3252619) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12416524441) (lf 189124053827670) (lf 132506789224625))) (node (node (node (lf 237585) (lf 141304358969585) (lf 237585) (lf 237585)) (node (lf 89464347826477860678565896) (lf 15301927012) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866527) (lf 15504007363)) (node (node (lf 29139004497941) (lf 3359011) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 126455112319016) (lf 12819243183) (lf 12819243183)) (lf 1035941177349128326) (lf 16175145191)) (node (node (lf 2214830107) (lf 3424599) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 15705342052) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714439) (lf 62129856897071)) (node (node (lf 15235113123) (lf 3539325) (lf 15235113123) (lf 15235113123)) (lf 105016045559963) (lf 122610245066907) (lf 2023603))) (node (node (node (lf 918828892453732484) (lf 9482770506747171700960) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 11275477032) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17248526513) (lf 130307766132901)) (node (node (lf 47832447000599) (lf 3309867) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702701) (lf 138550545711156) (lf 11879702701) (lf 11879702701)) (lf 50032947060803) (lf 131407546245323)) (node (node (lf 1302559) (lf 3440993) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 139654083887216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16175079633) (lf 140203773485287)) (node (node (lf 99517413499043) (lf 11274616837) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860085) (lf 16980385949) (lf 136905775456441)))) (node (node (node (node (lf 1335431) (lf 17249050861) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 16107044869) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16980091037) (lf 140202833862863)) (node (node (lf 139273) (lf 3178765) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 16107315312) (lf 3020251173) (lf 3020251173)) (lf 15235326147) (lf 131407277777095)) (node (node (lf 101715631349909) (lf 3391803) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840499) (lf 136351925076026) (lf 12550840499) (lf 12550840499)) (lf 14027432139) (lf 68726792429613)) (node (node (lf 1318945) (lf 3342703) (lf 1318945) (lf 1318945)) (lf 12416639145) (lf 5839151127) (lf 132507192107241))) (node (node (node (lf 73735) (lf 140204310388927) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 12080701492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819325103) (lf 1859683)) (node (node (lf 10134659219) (lf 3195157) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 15704719384) (lf 1433647) (lf 1433647)) (lf 15369609413) (lf 66528037642343)) (node (node (lf 102815008792731) (lf 3342661) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 131956025983066) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731147) (lf 139104396091565)) (node (node (lf 3422855203) (lf 3449251) (lf 3422855203) (lf 3422855203)) (lf 9150418326558640242840) (lf 1794139) (lf 9445818464107209818288))) (node (node (node (lf 630813) (lf 17249067249) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 1917063) (lf 128104447402149) (lf 128104447402149)) (lf 12819341497) (lf 8634112179769926238370)) (node (node (lf 10268876947) (lf 3211559) (lf 10268876947) (lf 10268876947)) (node (lf 16040452267) (lf 138549740404776) (lf 16040452267) (lf 16040452267)) (lf 14027382921) (lf 15638257833)) (node (node (lf 4093911069) (lf 3227993) (lf 4093911069) (lf 4093911069)) (node (lf 34638307581975) (lf 139653278580836) (lf 34638307581975) (lf 34638307581975)) (lf 53331750412365) (lf 69826438291503)) (node (node (lf 55528088969251) (lf 3441023) (lf 55528088969251) (lf 55528088969251)) (lf 105015911276715) (lf 15101288653) (lf 135255098540210))) (node (node (node (lf 647175) (lf 3219847) (lf 647175) (lf 647175)) (node (lf 1342104577746755618) (lf 12215001142) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 855787295642878112) (lf 1062977070778040484)) (node (node (lf 84023517438318590189256710) (lf 3244337) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686383) (lf 119858981978166) (lf 16174686383) (lf 16174686383)) (lf 129206375243971) (lf 131407411962059)) (node (node (lf 4228112411) (lf 3195235) (lf 4228112411) (lf 4228112411)) (lf 9076653868811560468630) (lf 5839151171) (lf 140203773485231)) (node (node (lf 125905692598437) (lf 12214255621) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810909) (lf 1826911) (lf 140754200477880))))) (node (node (node (node (node (lf 155655) (lf 8389615675) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 1089622) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12685107357) (lf 69825498701855)) (node (node (lf 1302673) (lf 3326211) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 14630469649) (lf 129204227498147) (lf 129204227498147)) (lf 1153024871049330848) (lf 61029942616103)) (node (node (lf 711652314142883974) (lf 3391797) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8855234388183685070992) (lf 131953610063926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314768067) (lf 1071986469458690218)) (node (node (lf 10805829787) (lf 3539301) (lf 10805829787) (lf 10805829787)) (lf 31339772715033) (lf 1728707) (lf 8855513644349823500462))) (node (node (node (lf 873787397950718084) (lf 69826438225983) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 16912523388) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148527) (lf 1144037465621381278)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 17046683665) (lf 11879686315) (lf 11879686315)) (lf 8338874188302428700867) (lf 135805189808295)) (node (node (lf 828746454143238280) (lf 3277117) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12282388627) (lf 15301640278) (lf 12282388627) (lf 12282388627)) (lf 1712333) (lf 132507057873101)) (node (node (lf 10805829785) (lf 3482023) (lf 10805829785) (lf 10805829785)) (lf 136901614297241) (lf 47834326425623) (lf 132507192074417))) (node (node (node (lf 1237127) (lf 1153061708849987774) (lf 1237127) (lf 1237127)) (node (lf 31339370061861) (lf 704519) (lf 31339370061861) (lf 31339370061861)) (lf 17114325175) (lf 6913024035)) (node (node (lf 12013723795) (lf 3277079) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 98967321215016) (lf 7449468971) (lf 7449468971)) (lf 56630687948871) (lf 66527500738601)) (node (node (lf 120409073901723) (lf 3195211) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740181) (lf 126458870415456) (lf 101716973740181) (lf 101716973740181)) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 11476967587) (lf 3219847) (lf 11476967587) (lf 11476967587)) (lf 34638576115739) (lf 12765696388194831515674) (lf 1007667))) (node (node (node (lf 1679505) (lf 141304224686305) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 16912449543) (lf 128104447385737) (lf 128104447385737)) (lf 12819308705) (lf 13134550210374361710628)) (node (node (lf 12147957909) (lf 3424553) (lf 12147957909) (lf 12147957909)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (lf 114362498449544) (lf 136904835899561)) (node (node (lf 1286299) (lf 3440987) (lf 1286299) (lf 1286299)) (node (lf 11437260579116744491030) (lf 139653412798566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027448525) (lf 132507192090831)) (node (node (lf 55528894341157) (lf 1089543) (lf 55528894341157) (lf 55528894341157)) (lf 855787295844221082) (lf 1794205) (lf 17114783927)))) (node (node (node (node (lf 548883) (lf 2072701) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 15033475168) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021045) (lf 69825364451407)) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 15301640209) (lf 129205167055019) (lf 129205167055019)) (lf 5570601027) (lf 61029808136231)) (node (node (lf 13745439023113) (lf 3522869) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187619) (lf 12482953274) (lf 3557187619) (lf 3557187619)) (lf 1679437) (lf 1941613)) (node (node (lf 10671579287) (lf 3457383) (lf 10671579287) (lf 10671579287)) (lf 66524279119913) (lf 1728709) (lf 1974385))) (node (node (node (lf 303109) (lf 1720444884026638398) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 1105937) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 17248821471)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 100065759117336) (lf 11879686309) (lf 11879686309)) (lf 13758931139) (lf 9076843046387410583718)) (node (node (lf 50029859676187) (lf 3277119) (lf 50029859676187) (lf 50029859676187)) (node (lf 1482805) (lf 16643981398) (lf 1482805) (lf 1482805)) (lf 1941709) (lf 130307900350637)) (node (node (lf 123705863938201) (lf 3473779) (lf 123705863938201) (lf 123705863938201)) (lf 101716973658265) (lf 6510272537) (lf 141303419347121))) (node (node (node (lf 9739988966106397196292) (lf 141304359002353) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89464347790445215167578120) (lf 15033171975) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 105015911309471) (lf 15369789635)) (node (node (lf 1220629) (lf 3178785) (lf 1220629) (lf 1220629)) (node (lf 91277957943850287122169894) (lf 119858042454056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15503777987) (lf 15638257893)) (node (node (lf 981886983952629915) (lf 3342673) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571348) (lf 138553498501216) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972619) (lf 1957999)) (node (node (lf 12013854883) (lf 3441021) (lf 12013854883) (lf 12013854883)) (lf 94905178124557991190806554) (lf 14967070875) (lf 1666398938913718322))) (node (node (node (lf 1417373) (lf 17249018097) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 10200743953) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17248542881) (lf 128108474425541)) (node (node (lf 30238247673875) (lf 3195179) (lf 30238247673875) (lf 30238247673875)) (node (lf 11216124826914795126800) (lf 15704948788) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 127557309071496) (lf 16175145129)) (node (node (lf 12684861589) (lf 3342687) (lf 12684861589) (lf 12684861589)) (node (lf 105015642841239) (lf 17047568510) (lf 105015642841239) (lf 105015642841239)) (lf 15101206733) (lf 132507192058031)) (node (node (lf 95119098552483) (lf 1187973) (lf 95119098552483) (lf 95119098552483)) (lf 1548349) (lf 2072801) (lf 8121032761)))) (node (node (node (node (lf 1335429) (lf 1711436586065690684) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 15436128358) (lf 56628540137507) (lf 56628540137507)) (lf 12685058205) (lf 105784551419033653416149022)) (node (node (lf 1695919) (lf 3211529) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 1916945) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 13208364209916567142438)) (node (node (lf 84122774184073) (lf 3473719) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691405331) (lf 126456320278586) (lf 3691405331) (lf 3691405331)) (lf 5436448837) (lf 68727060930637)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (lf 101717107974313) (lf 14094467220) (lf 13577312605488510795824))) (node (node (node (lf 1351813) (lf 141304358887647) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 11274616839) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11732696719070832541726) (lf 15101206689)) (node (node (lf 3422773267) (lf 3490067) (lf 3422773267) (lf 3422773267)) (node (lf 15906218149) (lf 123155503644696) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 62129454243941)) (node (node (lf 50031738707987) (lf 3178821) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 125358956118106) (lf 33538661834773) (lf 33538661834773)) (lf 6376005711) (lf 132507057823949)) (node (node (lf 1335331) (lf 3375481) (lf 1335331) (lf 1335331)) (lf 16711622825) (lf 189122443132952) (lf 9445818464107210014928))) (node (node (node (lf 368657) (lf 141304358969569) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 15435874311) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 15504007331)) (node (node (lf 10182728842672787832836) (lf 3391779) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16040468655) (lf 15704850472) (lf 16040468655) (lf 16040468655)) (lf 15637995717) (lf 132506789404841)) (node (node (lf 1946378261) (lf 3473751) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 131956697071716) (lf 1499191) (lf 1499191)) (lf 16040845519) (lf 69826572574799)) (node (node (lf 8338730055520019054755) (lf 3359103) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399648939) (lf 120410684874907) (lf 1859795))) (node (node (node (lf 253969) (lf 3162371) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 12080021521) (lf 1400875) (lf 1400875)) (lf 17248526497) (lf 128108474179749)) (node (node (lf 47832446984211) (lf 3457327) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030849709) (lf 139650057355316) (lf 132503030849709) (lf 132503030849709)) (lf 1486230763086635074) (lf 131407546245291)) (node (node (lf 4228128799) (lf 3473761) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651925142) (lf 138555109113976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8855446076609906966672) (lf 131407411994831)) (node (node (lf 125905692565667) (lf 11275378728) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860077) (lf 2072781) (lf 141303956185273)))) (node (node (node (node (lf 1597575) (lf 17249050813) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 16107217008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100905971885) (lf 140202833862815)) (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 16643981329) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 131407277777063)) (node (node (lf 101715094446217) (lf 3440955) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170915) (lf 138550948364346) (lf 12148170915) (lf 12148170915)) (lf 13758980293) (lf 13429734148748914294828)) (node (node (lf 53328528793625) (lf 3375473) (lf 53328528793625) (lf 53328528793625)) (lf 12416639129) (lf 6376054855) (lf 141303419363565))) (node (node (node (lf 188423) (lf 140204310257855) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 12214255623) (lf 1384489) (lf 1384489)) (lf 12819325087) (lf 6913040483)) (node (node (lf 10403094675) (lf 3227925) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 131951596797976) (lf 3288719399) (lf 3288719399)) (lf 1876165) (lf 62129454243881)) (node (node (lf 102814874558611) (lf 3162439) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782356) (lf 136354072559706) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989319) (lf 139104127590605)) (node (node (lf 3422871587) (lf 3473785) (lf 3422871587) (lf 3422871587)) (lf 1531963) (lf 12765696389844703002698) (lf 9445818464106941382832))) (node (node (node (lf 630829) (lf 17249067233) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 16107044871) (lf 128105521160359) (lf 128105521160359)) (lf 12819341489) (lf 1876069)) (node (node (lf 99516339626131) (lf 3227943) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 139649252048936) (lf 12819226791) (lf 12819226791)) (lf 15638077637) (lf 136905372803301)) (node (node (lf 4093878293) (lf 3277145) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947558) (lf 15705358438) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 62128917192783) (lf 13503521126143398363182)) (node (node (lf 55528894275619) (lf 3473791) (lf 55528894275619) (lf 55528894275619)) (lf 105015911276699) (lf 16980386011) (lf 17114800375))) (node (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 12482723857) (lf 96218878664867) (lf 96218878664867)) (lf 1153025970829459632) (lf 1044961022799544484)) (node (node (lf 87421443301523) (lf 3260721) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879686313) (lf 123157516910646) (lf 11879686313) (lf 11879686313)) (lf 129207314784459) (lf 131407411962027)) (node (node (lf 6375596059) (lf 3375461) (lf 6375596059) (lf 6375596059)) (lf 1515577) (lf 5839151123) (lf 140203773452495)) (node (node (lf 125906229469349) (lf 12214902838) (lf 125906229469349) (lf 125906229469349)) (lf 11658617006051033448476) (lf 53332690034775) (lf 136905708339384))))) (node (node (node (node (node (lf 286727) (lf 8523833435) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 14630469637) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16980091067) (lf 52232909938767)) (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 14630920282) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 61029808365639)) (node (node (lf 819742003801809030) (lf 3424565) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (lf 981897982156300482) (lf 1071986469458493610)) (node (node (lf 10805829783) (lf 3359079) (lf 10805829783) (lf 10805829783)) (lf 66524279136297) (lf 1728659) (lf 9372026984762365821102))) (node (node (node (lf 1089541) (lf 1720444884832075870) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 17046683653) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148511) (lf 1144036915530023070)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 17046839422) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 9076870068535266394310)) (node (node (lf 828750302635278472) (lf 3309885) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550824099) (lf 15435874390) (lf 12550824099) (lf 12550824099)) (lf 15906513101) (lf 132507057873069)) (node (node (lf 123705863954585) (lf 3359091) (lf 123705863954585) (lf 123705863954585)) (lf 12416622761) (lf 52232641372183) (lf 141303419363537))) (node (node (node (lf 1368199) (lf 1153061708313116862) (lf 1368199) (lf 1368199)) (node (lf 57728185999397) (lf 1106006) (lf 57728185999397) (lf 57728185999397)) (lf 17114325167) (lf 13060754226330580041762)) (node (node (lf 12013756563) (lf 3162395) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 100066832859176) (lf 4228243495) (lf 4228243495)) (lf 12027664488512300269574) (lf 66528037642281)) (node (node (lf 120409073868947) (lf 3342667) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995733) (lf 15705309280) (lf 103915996995733) (lf 103915996995733)) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 12013838499) (lf 3375485) (lf 12013838499) (lf 12013838499)) (lf 94905178124558541550665770) (lf 104576584825607806998102042) (lf 811091))) (node (node (node (lf 1286277) (lf 17249050865) (lf 1286277) (lf 1286277)) (node (lf 128105521225897) (lf 16912539772) (lf 128105521225897) (lf 128105521225897)) (lf 17248542905) (lf 13134568224772871192612)) (node (node (lf 12147990677) (lf 3457321) (lf 12147990677) (lf 12147990677)) (node (lf 62125695688745) (lf 123157382692916) (lf 62125695688745) (lf 62125695688745)) (lf 1044949476048404616) (lf 15638241449)) (node (node (lf 10805813397) (lf 3490139) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091735) (lf 16108044400) (lf 105015777091735) (lf 105015777091735)) (lf 15101206735) (lf 132507192090799)) (node (node (lf 88253503491431971867082756) (lf 1106053) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295844155546) (lf 16980336845) (lf 16577781943)))) (node (node (node (node (lf 548899) (lf 208915598884972) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 15301640197) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021037) (lf 69825364451359)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 15302008932) (lf 129205167022243) (lf 129205167022243)) (lf 5033746499) (lf 13208364209916567371846)) (node (node (lf 1677910037) (lf 3359031) (lf 1677910037) (lf 1677910037)) (node (lf 3557187603) (lf 119859250413626) (lf 3557187603) (lf 3557187603)) (lf 5436448843) (lf 68727060930661)) (node (node (lf 12819095707) (lf 3506535) (lf 12819095707) (lf 12819095707)) (lf 66524279119897) (lf 1728661) (lf 13577312605488510992464))) (node (node (node (lf 565253) (lf 14093884496544365527102) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 1187975) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672815) (lf 15101321377)) (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 102264782405656) (lf 12685025453) (lf 12685025453)) (lf 1614019) (lf 9076870068535266164902)) (node (node (lf 50031738724379) (lf 3309887) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286643) (lf 16912449622) (lf 33538930286643) (lf 33538930286643)) (lf 1695823) (lf 139104127639757)) (node (node (lf 15100813469) (lf 3506547) (lf 15100813469) (lf 15100813469)) (lf 136901614280873) (lf 8120885273) (lf 132507057660081))) (node (node (node (lf 11342651529) (lf 141304359002337) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826474012186542088) (lf 15033491552) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866551) (lf 15369789603)) (node (node (lf 29138736029715) (lf 3211553) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 123156577386536) (lf 11879702699) (lf 11879702699)) (lf 15503843527) (lf 128108608659625)) (node (node (lf 981886983818403986) (lf 3359063) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 828761849185206420) (lf 139653010145376) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040714443) (lf 69826572574823)) (node (node (lf 15235080355) (lf 3473789) (lf 15235080355) (lf 15235080355)) (lf 105016045559987) (lf 14698504347) (lf 2023651))) (node (node (node (lf 1679517) (lf 17249018081) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 10201735192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12685090993) (lf 128108474425509)) (node (node (lf 47830433718291) (lf 3244331) (lf 47830433718291) (lf 47830433718291)) (node (lf 11216124826914660876304) (lf 131953475846196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1663051) (lf 16712016041)) (node (node (lf 1286293) (lf 3375457) (lf 1286293) (lf 1286293)) (node (lf 105015642742935) (lf 136355548954736) (lf 105015642742935) (lf 105015642742935)) (lf 16174948557) (lf 140203907735759)) (node (node (lf 99517145063587) (lf 10200743941) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504365) (lf 1843357) (lf 206716307046456)))) (node (node (node (node (lf 1597573) (lf 1711436586065690684) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 1916933) (lf 56628540203047) (lf 56628540203047)) (lf 16980091061) (lf 123710025195727)) (node (node (lf 927837191354318982) (lf 3227913) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 1917073) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624713411) (lf 13208364209366475784230)) (node (node (lf 101715094462613) (lf 3522871) (lf 101715094462613) (lf 101715094462613)) (node (lf 92484965266054652776169490) (lf 15704997946) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7315529805) (lf 68727060930605)) (node (node (lf 14966841503) (lf 3285391) (lf 14966841503) (lf 14966841503)) (lf 101717107974297) (lf 6376054867) (lf 13577312605488242360368))) (node (node (node (lf 1613957) (lf 141304358756543) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 11275395112) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11732696719070832476190) (lf 17248821409)) (node (node (lf 5570256915) (lf 3522835) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 125354526933016) (lf 15906349229) (lf 15906349229)) (lf 15369543875) (lf 66527500755045)) (node (node (lf 10404224882845128286226) (lf 3195205) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286629) (lf 126458467762266) (lf 33538930286629) (lf 33538930286629)) (lf 7449747535) (lf 132507057823917)) (node (node (lf 2617548835) (lf 3408249) (lf 2617548835) (lf 2617548835)) (lf 16711622809) (lf 189124053745688) (lf 9445818464107210014896))) (node (node (node (lf 630801) (lf 17249067257) (lf 630801) (lf 630801)) (node (lf 101716168335525) (lf 15436144742) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833759) (lf 15772442819)) (node (node (lf 86321931657363) (lf 3178789) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 131952670539816) (lf 11745452199) (lf 11745452199)) (lf 13356277897) (lf 16712016103)) (node (node (lf 4093878299) (lf 3490135) (lf 4093878299) (lf 4093878299)) (node (lf 34638441930775) (lf 136354743648356) (lf 34638441930775) (lf 34638441930775)) (lf 8781650092566125297862) (lf 69826572574767)) (node (node (lf 1351717) (lf 3383707) (lf 1351717) (lf 1351717)) (lf 103916399648923) (lf 999919527894007962) (lf 1859763))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 1342097980676988962) (lf 12080783412) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 12416589985) (lf 130307497435301)) (node (node (lf 47832447049751) (lf 3178801) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702697) (lf 102266795671606) (lf 11879702697) (lf 11879702697)) (lf 113813212455107) (lf 130307900334251)) (node (node (lf 6375612447) (lf 3490145) (lf 6375612447) (lf 6375612447)) (node (lf 9076626847213796245654) (lf 139654620758136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1728595) (lf 131407411994799)) (node (node (lf 125906229436579) (lf 12080021509) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860061) (lf 2072733) (lf 140754200477928)))) (node (node (node (node (lf 1335443) (lf 16980484285) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 16643981317) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971869) (lf 140202699612367)) (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 16644186232) (lf 4094009381) (lf 4094009381)) (lf 14161600707) (lf 135805324288167)) (node (node (lf 6789122479188201341064) (lf 3506491) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 139650460008506) (lf 12148170899) (lf 12148170899)) (lf 1679563) (lf 13429788193594314162220)) (node (node (lf 53328528777241) (lf 3408241) (lf 53328528777241) (lf 53328528777241)) (lf 16711622839) (lf 6376054807) (lf 132507192107217))) (node (node (node (lf 319495) (lf 140203773386943) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 12214919222) (lf 26940786663461) (lf 26940786663461)) (lf 17114325179) (lf 6778806339)) (node (node (lf 12013707411) (lf 3277077) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 136349643374616) (lf 4228259887) (lf 4228259887)) (lf 15369609413) (lf 66527500754985)) (node (node (lf 120409073885339) (lf 3227975) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 138553095848026) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731143) (lf 139104127590573)) (node (node (lf 6644097059) (lf 3506553) (lf 6644097059) (lf 6644097059)) (lf 34638710399027) (lf 12765570287405265141786) (lf 9445818463007429755056))) (node (node (node (lf 9887797121271134814212) (lf 141304224751857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 16107233392) (lf 101716705222821) (lf 101716705222821)) (lf 12819341473) (lf 59930430971941)) (node (node (lf 12147925139) (lf 3309863) (lf 12147925139) (lf 12147925139)) (node (lf 16040452263) (lf 100067638165556) (lf 16040452263) (lf 16040452263)) (lf 15637979273) (lf 16175145189)) (node (node (lf 10805813403) (lf 3342681) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947542) (lf 131956831289446) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 62128917192781) (lf 13503584177088541343790)) (node (node (lf 29140078370853) (lf 3506559) (lf 29140078370853) (lf 29140078370853)) (lf 105015911211163) (lf 15101288605) (lf 16712130791))) (node (node (node (lf 647199) (lf 3260675) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 12483436602) (lf 102816082665643) (lf 102816082665643)) (lf 1153025970829459616) (lf 1062975421309026468)) (node (node (lf 100615582834835) (lf 3309873) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030833321) (lf 125356540198966) (lf 132503030833321) (lf 132503030833321)) (lf 120410416439491) (lf 131407411765419)) (node (node (lf 4228112407) (lf 3391845) (lf 4228112407) (lf 4228112407)) (lf 31339772813353) (lf 6107586627) (lf 140203773452463)) (node (node (lf 125906229502117) (lf 12482723845) (lf 125906229502117) (lf 125906229502117)) (lf 11658900734477227884572) (lf 69825498701915) (lf 140754200363192))))) (node (node (node (node (node (lf 548871) (lf 8523833403) (lf 548871) (lf 548871)) (node (lf 8412526040113757855876) (lf 14630821978) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665325) (lf 69825364451415)) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 15033171985) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 61029808365607)) (node (node (lf 819742003734659206) (lf 3473717) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421747) (lf 138550679928886) (lf 3691421747) (lf 3691421747)) (lf 1053955576194228418) (lf 1062978719843958954)) (node (node (lf 12819112095) (lf 3408231) (lf 12819112095) (lf 12819112095)) (lf 66524279136281) (lf 14698569923) (lf 9372026984762097385646))) (node (node (node (lf 73733) (lf 1720444884832075838) (lf 73733) (lf 73733)) (node (lf 127005875314855) (lf 17046741118) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705591) (lf 1843297)) (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 92369177608216) (lf 12684992683) (lf 12684992683)) (lf 55530505150531) (lf 9076870068535266394278)) (node (node (lf 828750302635262088) (lf 3211583) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550824083) (lf 1917014) (lf 12550824083) (lf 12550824083)) (lf 1679557) (lf 139104127639781)) (node (node (lf 15100813471) (lf 3391859) (lf 15100813471) (lf 15100813471)) (lf 12416622745) (lf 12617996332616565440534) (lf 132507191877809))) (node (node (node (lf 1630343) (lf 1148553160883421374) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 14630469639) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17114325151) (lf 15504023779)) (node (node (lf 14161240211) (lf 3195163) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 102265856147496) (lf 7449468967) (lf 7449468967)) (lf 12027736546106338197510) (lf 132506789404901)) (node (node (lf 837756402579759250) (lf 3178833) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 131956428636256) (lf 103916265447589) (lf 103916265447589)) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 15235063971) (lf 3391869) (lf 15235063971) (lf 15235063971)) (lf 94905178124558541550665754) (lf 14967070931) (lf 811059))) (node (node (node (lf 1417349) (lf 17249050849) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 17046683655) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819243169) (lf 13134568226422339960868)) (node (node (lf 6641530511650192507012) (lf 3522857) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 125356405981236) (lf 62125695672361) (lf 62125695672361)) (lf 127556637982856) (lf 16712081641)) (node (node (lf 12684894365) (lf 3539291) (lf 12684894365) (lf 12684894365)) (node (lf 135802505339063) (lf 16644915320) (lf 135802505339063) (lf 135802505339063)) (lf 16174948559) (lf 140203907735783)) (node (node (lf 88255274378863047984037892) (lf 1187845) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 846779546229620890) (lf 16980336797) (lf 1144050661371723958)))) (node (node (node (node (lf 9518817198302440767492) (lf 1711436586065690684) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 15301910628) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021021) (lf 69825364418639)) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 15435874321) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 13208364209916567371814)) (node (node (lf 2214797333) (lf 3408183) (lf 2214797333) (lf 2214797333)) (node (lf 3959873587) (lf 123157785346106) (lf 3959873587) (lf 3959873587)) (lf 5167996997) (lf 62129722662989)) (node (node (lf 14966579355) (lf 3539303) (lf 14966579355) (lf 14966579355)) (lf 66524279021593) (lf 14161584277) (lf 13577312605488510992432))) (node (node (node (lf 1122437) (lf 141304358953199) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 10200743943) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672799) (lf 123710025113761)) (node (node (lf 3422724115) (lf 3326223) (lf 3422724115) (lf 3422724115)) (node (lf 15906250925) (lf 10201251864) (lf 15906250925) (lf 15906250925)) (lf 15369543875) (lf 9076870067985174806694)) (node (node (lf 50029859659795) (lf 3350935) (lf 50029859659795) (lf 50029859659795)) (node (lf 31339638579237) (lf 17046683734) (lf 31339638579237) (lf 31339638579237)) (lf 5436465227) (lf 139104127639725)) (node (node (lf 15100813465) (lf 3539315) (lf 15100813465) (lf 15100813465)) (lf 136901614280857) (lf 8120967193) (lf 141303419314353))) (node (node (node (lf 6198790635083801870468) (lf 17249067261) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 15301640199) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866543) (lf 15772475619)) (node (node (lf 29139004465171) (lf 3277089) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 125355600674856) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 136905372803303)) (node (node (lf 1286173) (lf 3408215) (lf 1286173) (lf 1286173)) (node (lf 846776247694688404) (lf 126459138850916) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966972615) (lf 62129856897103)) (node (node (lf 12013887651) (lf 3506557) (lf 12013887651) (lf 12013887651)) (lf 105016045559979) (lf 122610245066955) (lf 2023635))) (node (node (node (lf 1679533) (lf 17248952545) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 11274616849) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17248526521) (lf 130307766132933)) (node (node (lf 30238650343447) (lf 3260715) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318524526761) (lf 136351522422836) (lf 97318524526761) (lf 97318524526761)) (lf 50033081294923) (lf 9150666052579048063144)) (node (node (lf 1548445) (lf 3408225) (lf 1548445) (lf 1548445)) (node (lf 7010591510958326464662) (lf 138554572243056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 125905424130211) (lf 10201636888) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504349) (lf 16980385997) (lf 141303956300009)))) (node (node (node (node (lf 1204359) (lf 208915598770236) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1917061) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16980091053) (lf 140202833862875)) (node (node (lf 1187857) (lf 3260681) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 16107044881) (lf 1417261) (lf 1417261)) (lf 14161584323) (lf 135805726957799)) (node (node (lf 101715631349911) (lf 3359035) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282405043) (lf 131953878499386) (lf 12282405043) (lf 12282405043)) (lf 7315497029) (lf 68726792429645)) (node (node (lf 8191210140627843104918) (lf 3309935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297269) (lf 5839151175) (lf 13577312604388730732592))) (node (node (node (lf 1105927) (lf 140204310388959) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447494) (lf 12080021511) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12819325111) (lf 1153045214564843680)) (node (node (lf 82814444134824463330082835) (lf 3178773) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 126454038577176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1679557) (lf 57731273498665)) (node (node (lf 10404368998033204142098) (lf 3227973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661720085) (lf 15705260122) (lf 33538661720085) (lf 33538661720085)) (lf 5302214727) (lf 139104396091597)) (node (node (lf 2885984291) (lf 3424633) (lf 2885984291) (lf 2885984291)) (lf 136901614182553) (lf 189124053827608) (lf 8892402629997261095088))) (node (node (node (lf 368669) (lf 141304358904033) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 1916935) (lf 92919941079177) (lf 92919941079177)) (lf 9371806279240076607646) (lf 15772442787)) (node (node (lf 99516071190675) (lf 3309861) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 136350717116456) (lf 12819226795) (lf 12819226795)) (lf 15638077639) (lf 136904835915945)) (node (node (lf 2214830101) (lf 3178841) (lf 2214830101) (lf 2214830101)) (node (lf 31339772698647) (lf 138553766936676) (lf 31339772698647) (lf 31339772698647)) (lf 1712209) (lf 69826438291535)) (node (node (lf 29139809902627) (lf 3408255) (lf 29139809902627) (lf 29139809902627)) (lf 103916399583387) (lf 1843419) (lf 1728691))) (node (node (node (lf 647185) (lf 3195139) (lf 647185) (lf 647185)) (node (lf 1342104577880981547) (lf 12214255633) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 17248428193) (lf 1062977070778040516)) (node (node (lf 84022336846697872777953286) (lf 3211569) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030849705) (lf 12214517814) (lf 132503030849705) (lf 132503030849705)) (lf 129206509478091) (lf 130307900137643)) (node (node (lf 2080595991) (lf 3514795) (lf 2080595991) (lf 2080595991)) (node (lf 9076653869361651826838) (lf 139654889193596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6107619411) (lf 140203773485263)) (node (node (lf 99517413531813) (lf 12080685108) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 1135030266031079580) (lf 1153058410315186360)))) (node (node (node (node (lf 1597587) (lf 140754468831420) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 16644087928) (lf 100616656707747) (lf 100616656707747)) (lf 9298010295745849426076) (lf 140202699612319)) (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 16912449553) (lf 7315234853) (lf 7315234853)) (lf 15235342531) (lf 131407143526567)) (node (node (lf 720660063086346376) (lf 3522875) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550856883) (lf 14630469718) (lf 12550856883) (lf 12550856883)) (lf 15906480331) (lf 132507057873125)) (node (node (lf 10625473221738958618640) (lf 3441009) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 101717107875993) (lf 5839052823) (lf 132507192107185))) (node (node (node (lf 581639) (lf 1153061708850118878) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 12482723847) (lf 57727112241189) (lf 57727112241189)) (lf 12819292335) (lf 6778806307)) (node (node (lf 14161191059) (lf 3211543) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 138548666662936) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 66528037642341)) (node (node (lf 102815008776339) (lf 3342663) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 139652607492186) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 9298240007368016167116)) (node (node (lf 87650737709102135901454371) (lf 3539321) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 34638710399019) (lf 12765696389844703002650) (lf 1007715))) (node (node (node (lf 1286289) (lf 141304224751841) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 16643981319) (lf 128104984289445) (lf 128104984289445)) (lf 17248542909) (lf 13134568226422340206660)) (node (node (lf 99516339658901) (lf 3375401) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (lf 15638077577) (lf 132506789388457)) (node (node (lf 10537361557) (lf 3359067) (lf 10537361557) (lf 10537361557)) (node (lf 11437233557518980268054) (lf 136354877866086) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 12396644407632502292496) (lf 132507192090855)) (node (node (lf 55528357437477) (lf 57349) (lf 55528357437477) (lf 55528357437477)) (lf 102816351084699) (lf 1794253) (lf 16712130743))) (node (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 704529) (lf 129204361732267) (lf 129204361732267)) (lf 1153025970829394080) (lf 1062977070777794724)) (node (node (lf 100615985504407) (lf 3277107) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174686381) (lf 126456051843126) (lf 16174686381) (lf 16174686381)) (lf 129206509461699) (lf 129207851638955)) (node (node (lf 6375596055) (lf 3424613) (lf 6375596055) (lf 6375596055)) (lf 31339772813337) (lf 6107586579) (lf 9372026984762366017742)) (node (node (lf 6641602578041397330052) (lf 12483338298) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12685107381) (lf 69825498701911) (lf 8523849851))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31663b3884098af204462ac9b518a727244e34c5190da1fd2627c8510fe9313621e8ba2989725f43478887130d31262fe8828988f0c5c1c88372988b15c431b4c2398462392621c3010905310628185d4987f22344854c3d882e01c261dc9b51392240c19e4c3990c21fe2610c85510c2308261bc3ad0ff530d65f0890698670e940fd82689863209c617c9b3185b27544e94c2b97fe26ca614c795184f26dc4dc899e90ff21fc09b4c258c76198a611c9a31375308651287ff1441307e19183210045236e4d888da983b0e743fb4917911e245a60dc309183300ac014833c982f0e743fc4c158dba304e25d84ea98231b243fa4c0f8e4e207a606c9b913b1302e1d4886b0fed24f64d8893c90f30204453887911d609d25f2cbe5120523be20a848290ff232443f88ef04e9302618b87df072e0dd2603c8690fe930164ca88ee98070c241f8833898030c1c1be8211067a1a444808bff93aa26125fec7d10f9e164c1a5816f0a4e01c25fdc63b0cc12fe60b785f70a3a14ac3834bf78fb6214c3fc4bf5882201c25f6c55117d92fce3be855101292fc6146870897df1d7c3844bed85be02522d2c5a516892fae32687d897d31db4425883e97cf25f45f2c9c913692ef61ad868f1777244c4c5c9a313151bd60ea867c8b4b2eec5a586f50b4a0a145448a0b0a3a17d40384bbb8dea1694145828d050a2a245268a0b0ffe20045a68b310a06140427d8023012a01c40a2832708a205bc1f14bb788760f8a37ac5a5051a29345058bbd0dea1f5c5dd8b31100a2d345db8be3887a0f8a5f0c88b13012f76078835c978708441ad4bb7941629342d2828d0dea031c2c180228deb16941428a8914161bd45db8b4d0ffe20145a58b31027a2f0a5dbc6f50b4a0a145448a4d14162f745a588011662050c0a2813d176e2ebc0388bdf8a561c025eec6f50b4a0a145448a0b02c62f662f980708deb2a2437a85d5166220045a58a0b17b22f6e2fa872c97b32ef437a85d5166220145a6880116962f4e427881e8deb2ef42d2828b050a2f4c598880510022d345a586f517b21bcc419881e8deb1f5437a881f106a0f8a5ecc70110322f5c1ec883b0fb12f5e1f187d110812f4e5448a4d14162f4c5a687ff16962f562f285e700e12ef62d2828b051a2a245268a0b07ae2ef45a68405169620045988bbb0baa2f4e30f861d01292f463f08bcf8c9e1f625e6c7cd0e012f1e37687f4978b19f433b86e303fd2ef62d282851512282c3ff880516962cc42078bc2977716242c380228b4b2a2450585a517761f541f38bbd169a1ffc4028b4b1662103c2068bc38bca01c25decbbd0b4a2eec3ea83e707d21f4c5448a4d141611442278bb7012a1c145e68b4b10022cc430e85d4977b16945dd87d507ce0fa45448a4d14162ef45a68451089e025427b850117852eee2d28a89149a282c5dd8b4d179e2edc3848bc507ce0f941928327178e008a5e2ca4d15122eec5a68bcf176e1c2438185a514162f345e28b4b10022cc42808095089e2f041f44bcf97762d342d28a89149a282c22883e507d21f5c192832700462f143838bcd16962004598861f0ba92f36207872c978b2a24505850309f22f0e59888011696103c2068070977716945448a4d14161ffc4028b4b16622eec2818bbd07ce2f06192832700452ef63ff8b4b081e2ef25ddc7071773179c39645a59512293450585a502c22ee40a18145175e2efc5db8b4d0ffe2ef45a5872d17752efe3818709056a147c0384bb9978216962d28145064e2cc41f08805087a2d32458c4a50b2516965448a4d14162ebc2d28143027a2ee4011832507c22f0c38187090e5a14045a580950ffe2f122dec43d07c116965e48b3110022d2c4028b4d177e2d245058a4d175e04a43e187c10f7e2a245438a4b141205c409c84510e5a0f845dd87030fae0c7c192831909da1d2c3b0877115f6008c5728b471686121424a83810d721fb459089b3111e22c44af89850b7a1a3c34686050b4a084c10a8081114e21e443b800f016e2f2e0658592977f282c5268baf17961f4419283db00462ee45988bc9100a20040c78b4d177e2d2a5dcca89149a282c0a1813d1762140c396870916961ffc5dc4bcb941629345d78a8907c206345e187030e12147c5e38023179204f42808071012a0acc16d81d29793058c0a44bc79512293428184ff166202544028bc5889e2d325e1c18d1512293450582df012a1ddc2a68b4d17761ffc4028b4b166204f43964bc1966220042028b4a977f21244214bbd9512282c3ff880516962cc420684fb00e12eee5448a4d14161c1c38286550cae008c0a2813f166220145dccb4d176f1de43bb8094976b229c5d9c05d113721e444d487390e6003a5d8c6550a061c1a5d7c6550cae008a5d6c00f00ba21cc4e08898975727044394ba986b626cc5d3c9d512192e9645289c1128d1cb6397872d00e12e8e18c83ff07c52e863ea87d117112e7e2138826973b132427e84a29737084c10a8b99801e020443b89c3114d2e5e4538080972b20345c9c88913952e463e58b87134a27544d94b8f893212543804b8d873e04925c5c6b90fd92e2611386aa970f1afc3f64b858d622e0e25d867a970307b41a64b7f81c6164a5becae90d722bb25bdcb7b16aa2d7c3598b6c96f72dec5a786b916a52dee35a86bf16b92de659185a91681) (q (ReplayFast.packedGroup 6 0x35326acc1290b7d355e18f83e09aab10844204d1d897e3472458c0cb1161354e486898506b61a3c210874b1081354606e834e9a9f349c3ec4d4d83c22fea6a5cc7b121935260f086629a0f0294051882b104a10844038d069a8f1bec1f44d45814e02943dd88190f6d350e1f18a7c9a8308f43c74d3f8d621b843768a8d14e218ec69ec2110d1d34ee1ad8d3993b234de4dc89109a6b2764699c9b9131134c639387008f131c843c44d2f900a257c4d289d30b761f2c41284ed0c721d2c3808a949a5b1d345488a951a57193c3804d298e422a52693c01d003e1962692c21114e1348e1f588109a4312fc2714c898fbe322268fc94d136534763a5868c9a372f9c3304d19845a1aba68bc22d0d55345628385d49a27212c40f4d118cb21f62687c5ff104934360788a6c97272e4c4bf4d0b872e0c5c1a44d098842109c683c47f080a29f2682c57910e5340e108869090ef270c43b4bb5976a0202680c30706b933e605280a3070233e267fc0d1067533f636c86a4972b226402e4875972a26da439c87510e533ee21083eb08fd33e653c8cf78886120267ac0810eb622b44b4899699e727044a0436983820da41a64cf190ca33c42f98c3c99e3207c2fa873699df1ffc40889c5111e274c5cf4c838ade320a676c22704dd30f620c8c3c99d71dac674c22b0d4d339e1cc837099cb17bc62e881f0be230f2671c83f1086111c5f64ce18a5601c42f8874699bf1dac3dd4cd599aa337639e8bd499b7284c5078cd98c8e19ea66bccd50e722f5266ac81f082e2f52669c185032211fa668c76d0ace1eea667c4431085332e1d881af0249316e20a834a984313343524bfd8fa6164a472c6d10d4d222e472888b177326ec3f6490b81c60482446c90b111a1fb24f3c1690e6d2786180847a930312bc33d49078ece1a9a46fc42719310d66158807086af279c0128a1d06ae237c1bd83590ff21f6c51288070ffe20144fe8a21140a28542028bb9103d237e1ab87c3143a325c4f6802b00520d6465b87d10fb6289440387ff13fa288450a88df13ea0cf4483888b13020ed462d87fc91bf279c01283af0816207c1a5816d0e590d661ab8c2114390d5e50e88df06ae0d644f087df13f20d543ed8a250fba2844500859d0dce316c50c897b0e9a223c4e9882c93c30dec3fc435986f61ff21abc8df06f62874015802917fa0d643e687d10fbe1f743ed87ef13f228045088a25060e0d5c1aa837d13e221b4430886b1412288450c8c990e9a274c4ec888f111224044c4833f07d60fc44fe8a11192e27b407489e10b3e1a4c359804d141a285409284bb08d611dc33d83e104de07bc145823886b30dec074802b0052332c430885510d628845128a1906b227e463489fd06120fc419f89071116260462d435986fa0d644f84ccd99622032665c37b0ff532c661689c497fb237c1bd8c9713da27d45fe88df06f62874500886d10aa21ac5048a251962286262dc6b10dc21b5466448df943a316c46f89f5192e27b40158029076a332c3ef87dd13f22844183833d120e222c4c087fd0d6232b43708a0c9997325c4f68cb7876a1fe263ec8190ced316e50e8a0118b621b45044c5b98fa237c4fa885510d6289450c85ff18b632c62ff8cb10ff5316e01580290fbe1f744fc8a11060e1d3462d4cb18d621b8436a8a0d1962284263ecc97076a27b263dc9d512f5319e4dc895091bf325c4f688df18f925364ea894c91bf280442a8a2510da28242ff8c9713da0ebc0748bfd186e1fec4f888df0daa319c63d89f898fb0ebc3fc87fd0fbe1f744fc8a110dda31f46334bfd8fa2279c01280e317fa0d2c625c2b106990d6635886e30dae332c5068a1106b218ec3a68c4b1959319e35886e10daa32dc6334cc999922842665c6b10dc61b5c5068a11195a1d344c088271116276a65bca11196e2832664ccad1419331e0408431198b22ac4ca892a998719243ec45358a6614d2660c3a518d5310e1d28c42911b22344df496b86320ffc1a448af92d622160408885115d32fe3ef87f899631d346568cb1104932f62bb85fb0b7d30263ea870291bf1ac442a8a25073a1f7c0158027188e302418b842108be0824414834913a6096444789f111be093265dc1450ba932e6183833c992f325c5004cb7992632b265ac73300e1239e44688e699671d5c41248e39372238a658cc2d12f532be6538810995b00b40158c24995712ec33b4c838e661ef239bc737190532a63f18443188d329e5c98904994b1d34651c63b0d19328631d8690993f18ec3a686b30d1d31a621b8c68993b089c3534c9b863e11341f14c998bfe20a264bc0f113f216b42d58a1d141232564368c178fbe305a649c97d11c132463bd883e991f14bc2794c8d85b60252645c6cf0fe932261cb87f88a6b14d44124c8792420ff2633c02b004e1ac43768c66990b0ea43fc49039392240a4bec9c912f9320e39c807098632e2c3a68c3099031b9c3fa4c7f911226da462c9c1118931f610889f098f708445084c378dda30da63cc8290a7e209a453c081026e229c463c9c3118d31de18f840507c531d638686b317f531ce41282c9086131c623783e298df30bc4144c6d8ea62092635c301090131a618f837298cf09344f84c659376262c3474c63897a01c2630c88b11c9317e28085d498bb1cf40384c5b867a240444789d31049) (ReplayFast.packedGroup 6 0x1ac43748d2499171f7c6404c0d8fba322a488c0a7014a34a2477ca850bfa201454688ef14ea30343fc839d14f20c1c683882913b226e448888131501341e05280a31a1130364778a75100a1f7c3ee8a7915022a4418385770c761d343e58d07181a26a26a1c7dd0daa1fd2697c6b3194a34d44144d2d90c225424e9c7dd136f1b543fd4951910e2a1411f80a70146017c03185f70c6e25444e98a9c92a32a044438a8d00be018c2fb823f014e028c31b89b710de2a645508a8510021c3440689cb137225441bd80a10aee16b45368125024e03a42c884e3097e169c3038d2e936f08fc05380a300be018c2fb8637110e2a144e989b71539274e4e98a80936f26dc358823f014e028c02f80630bee18dc5428aa11002221c54680a11aba35bc35a859115322a442748857097e2a9454086070aee34b440689cb137225442d385ad01d2047c5364d2d814e02943858d7b0f6d26de11f80a70146017c03185f70c6e2a145508801110e2a3454089d3153a1fb46b789b51532272442b89c7154a2034408870b07d626da4e9c57715422004546806100c621a44298a990e922a943868607101a27144ea895f13a616ec41284ed0e9634b2698c2210d4d2f1622f8348910f08fc05380a300be018c44385f70c6e2f14697c85b15492f1654288871a5e2f12609c6e1182534be1f58a810c0e2a844008811138a27544e9882518261b2c36e8a910e9a2a625e2ca81047e029c051805f00c6221c2fb863715422a144368a9d1aea2f143f68d7d14ea304c1c58d72978b20044da89b713921c2c6bc48879b12221c54c86dd1a89221e2f58886936f181c2bb89b5136e26cc4e489b913aa25844ec8d2e910f221c5528d89150a2a2460986b10d9634c45484887978a2a7411f80a70146363c4434d2f900a34bc2df8829060a04a421083c31a8534c63a680a7014220142fe882513b2275c4dc89c91312258425d84e3097e1a3431c87c50b762a542768d30978b36245e28a949b1b276c3ca8d8b93462682692cd250d1d2f16042806113d6021c03187270c921c0c380850500421254250828f0cee2f1418c840b0fb21fbc40f4d89847e021403089eb145a021c0318d891b22363454e8d931b2a365c3c387dd0d9219dc33c8d8b096a162c28287d90e0e2f041474d9790921f6c40f87f908b2210a6cac085010e1e143c187e1109230426c9c085010e206439387850f061f846084d91810a021c32486470f05363e42686369b1b17ac4434d8b810e018c01081c30a0a1c1a6c4c731152a19246c3c6dd1955360e32381fb0d9a19ea477c0a501460ea447748a9915202026bfc6c70ced226602e8899128327044a084f29a531d2c69487b89af71d7c54a4d738dca29c2686c77115292ebe4278cce92eb25dc4ba46ff8faa1f4c11f8a2d13d62a545d78649028a2a342ea870d0dfe205c1f583e699f3007c0a28d14975721545d54887910e2a225d5ca81153a216c6bd490d936a2e2a447c7d70a062ec41ef85d491132a74443c5a9150108fe6b98cf9153a360453c88550fb62eac5508a81047e108421e8a7d10060c3c4438d77102229d41f583a91afd221e4e2888f121a1fe4409c37b076a34341ae423f950235cc67c8a9d1b0229e442a87db10262a645d580a50146018402f848108fe0dec1d483b3076a0fac20f8a7514e229b4420830701e21d2c6c189c5138e272c4478887111224344ce890506be0ce410881d503c208fc11e8a91151a1e3c36486471b0b1c2c33c4d839ae60fac4098a9917562a84408881710021c2c3868a95150a2a3432485c9106e0f4c3834d8190aa02940518443073a120267cca811afa33e26bfc0a5014611e441a84829afb028c05085ad14da038c1d3812699f32a0453a8d7b1ae62eac5508cf9136a221c4e38d7714fa10f405280a30bae18ac542847f1002348a6bbc80307e2204267cca8110262a646b98d7706f633e43158d7a9aef2e1c3f68a8d1aeb1ac460948378b0217243ec88370e01204e6b98a81102618ac4288a890b522a72409cbab1ae6204c5404c13814e02846094d53889a2102409caa1014e02940518d7514f2354c6bb8481090620f421e83eb0f761ee453e870b1006204c4e38887136a35f43738a9c9afb1ac43f683850dd629c26bbc3a9074e2a742d68a6c9aa735d453c8aa1014e0294051806100be29d46be883d107610f43dc8a7d083e1c2c40183f1090620544e58d7711122a744bf83b31aa629c26becd7514f229d41838aa1014a028c240847f06f60fac6be89c51aee223c54e890d0fb60ecc1da884114e229b43b380f1152208441af4d7d814e02946be88169aef17e44e2888f1aee2a1430b8d7b8b522a226bac7e3088635d44204d77900215dc6bb8d7a9afb1c2c6ba87b89af7257c4d285bf0f9604a4183830f14ea313453e4d779aea029c0528d770f7535e64e3880c9aef1b4436e8a910c762a326bac76115292eae04380830bc217ac31048cb801e2eac4654d73810e020c31185d70c4935c63a688249adf2e1c38688749a0718ec6814d6d97fe27126b5c9d31ad327544cd4d6786320f8a6b2c4bb1519358e65888109ac320346afccb11049357605380a10d6213aa6adc8750fd9354e05380a50fea1ac436787b90db62a443858d4d15192fc632b8bf098f718ec1bd8849073a116453c881f04220c1c3858d5318f6))) (q (ReplayFast.packedGroup 6 0x25dc4b248d392ee2552165c9a305951f2e4d787ca91a326b43e548b593521f2a459c9a50f9522b64d587ca8c8b25e4322431591fe0c52165c8f3059506fe46981be915723440df40b7916a02da451c8b3016d02064568080913f22ac040405d9146017244ec89d00b9220e44f805c801f220c00748819102003a43ec87d001d21ee43d800e9c0f1ae454c8a1b0d621af456a81fb097619ec3258a5d0c9a008c06e87d5069e05bc33f82b50a5601c263dc6b318f533163a68cc4973700f45cd49e78146279a6a7c0c51a9d33e62c48cf899c7011c6714cd790ca335a6a2c63b1a890da6190836891bf201c46f4dbd876e36f262cc7e118b135ce3658d729aeb0c846ba4d798fca381a6a6c7e51af134fe1cd8d3e99d71adc6a64bf38ca633aa5f7c04717e503e601d80f885d702741754b9f8c9e2fba176c09d05d9067e04d819e81a700a4069455f900e2e7a174c09d05d107a601581e883cb00ac0f241e78056079a07bc03b01ed086601e8218842f00f410b421b807a086a262c03f0989131e01f84c6895300b4254404b813e157a013c0270095158604f85609c131ffc4134dbb854a36ea6dfc8611b7d368e1d4896a975f0e946d145738fc62eba268c04709a10c0e053857281cf00c407340a5814a0c0a027c041009d06c605181b097db011c5f641038086040a082c043020908de02282368463011411841078086041a103c033040d08d602282348473011411c4233808a08ca102c033040908060198200840700cc10141ff806607fa6cfc0a31b3d2a5628d8a949c0f0c7c6bc4e058a021c1a701c86b0dd21ff2700c86d1bff0ecc6de4dfd9ad6209a6fdc721103d37e63da85470f7937de280864f0ee61c026fac6d70ff537ce02684e88aab14042aa4df186fe2f726f7c25709c937b602681269bd71bcc33c4905937224126f4c15d08f9379e3f088409bcb1f6c4204de3897219fa6f0c6b10ff5377e0c783e293cf279c40f4ddd8e461c940384ddb8e5a207a6ecc28507c1229645280809baf0aa41484dd587f220426e9c2c9058e0d6a6e8c42f1b9f180c4144dcd81a20fe419d4dcb8a921c02450c05d12d222826e4cc7f0fd92686385867c92e726844d189729b8f06b423f4dc58ffe203a43bc877001d226e174805d113623da604cc0907c124de4d889369b870af415d835a9b830fac1f04935938624d26dfc405103d36f637687fc9b77070c1024db9809a04726dbc1cb03920f826dacd6b0f1d36ce02681249b6320044064daf8dca1fea4e3c3eb1392271c4074dad854a0f826d5c2130c861a3a662c74f0ea202046628434974b15845d280809b530a141f24da7851a0f826d2c31907c1368e0fd896a9b4312fc6cd4d9f830605740d84d9d809a332a6cdc55709c5366637487f69b2f1b8c3fb4d698e1a203a4c2cd691309365637687fa9b2721bc6c8c5710f75363e2b687b69b13314c4ce4d81897219da65ac3e907c205845df47418e6a32d239fc73f00de1d026a7c0c71a9d35f604088a511e924ee4e0893a9af71984333863d095135e611383709aeb08b41bc4d738c8e0dde26686aa86df0ddc3e8836e993b1f9464e4d6d885e18444144d178ca61f9468b4d6597ca0ce25ecc5f517b135762f785f100e13526237845f06e1351635a87ed18561a4269fc44101fe0dca4d3c9a70f952ef61088bbc991b01146464d2d8ede113c4204d2985ee1dbc3dd4d0f806200d42c94c4f8db619fa61ac4590ff1307e184830715e92eae0f08bab1a99304e5308094978318ec5ad48a5938222925d5cc3506712a5624a8506952310f44234889810a22242eb8a889113017c44448c3810203dc4558995118529f6184833892ff11341bc40619092018202fc0850bc2017a043c9cb1029018e3ed8c4e80bf018c54c805f0dce021a37fc7ff1a1d02863ff880c80c7017c548823f01421d3403188551549028602f8a91154229f46098087151a18ec38686ff0142129432f897b12fe27544dc8985139634fc4068a790ffe360455246ff9542017c548863b14fa1a3463d8987154a27244e38bab0dfd29f635880868143029c0508d2092a31acc32f46ff95421bfc4a8880d0e1a359237fcaa1010a160411f89eb145a1ffc4018aa514fa2a543ed88430dfe1f645e083db188125464a8880d0e1a1b845464951901a1c2c3868c1f1529204e18b834a80c71d2c3a68aa500c31f6c41f405f810a17846098d2915121b5454a864f010a1f74540823f13d628b455085810fb20c1402f8bc112a229f453c88030ff634b455288df084e276469b881280bf193c03080630a06175402f83df111e2fbc3a44d2d952a1f7411f877110aa20fa694c23f014e028c43686369a4b1dc441f4d0d937225fa684c8550ff1341e4358c0c991718ec35b8d4898f71ffc3868ca51ada203248ac9311229307e54686490ced020e210847e80bf020c02f8989818a051a4a8c9eb145a307a488c3170fb123be18f87d8910f0ec423c408592a217ac54480851111021e05380a1145a021c27484eb095a13423c4cc2f104902164a88887047e34b40428aa50fb620fc4218d0d15221f6c3fa86b10ff22a343768a71075231ec53a408592a217ac5448a850bfa20144108d2d110e2a344778a9912223034548863b104a27644dc8989010a341c6458a78810b029c0528085010e35143c487bc9a0f) (q (ReplayFast.packedGroup 6 0x190c5cc4ee98ebe1a92773c6c90db62d0c3a68b469dcb0e2c764c3091d913b8e19187d8991f1d342af450d892218fc43b800f119a25140cf86290a1a323a770c7f50ff2305c1da8ab515561b247528ab69197232c0cf4edf8afe21ea76ec663172e145c5d9499383c218ec76a471d8e3a01744c94edb951e294c5da4ed985d6094276bc1e11dab25f4481866311620cf2769c57d12a93b46107820d17311e263c487ec9d9f19ec33b8ecd856607fa765c38b0fd93b261f681dd06713b1e128824f036a086a74dc57f0afa04c45cc4e85916a16ec2df86410a1a14bc0968898950b2a147388e8d1d0a3a6c5788ad916ee1b846a18c1d16c22c1c752ce41084e0df41088d391cdd3a6e7528e9a9d8b1b6c33c4ea59d4a2a92761cc1715ed3a962d58ea50dc23b061da87fc983b1f7c60e4ebf884e0d7275ec9551d77275c4124a9996ca2a6450d8e989d732dd475bcb4d1d6b16a45974eb38b0612d42514a8d8c8e19da542ca85151a2d5a758c2e50f292a365078a8d1d322d42542ca851d0b3a14757cb4b1d5b2dcc755c5a916593a167428aa594062a92750c42b08522ed274fc7d506e539a61c58e689d0b3a6c2d48a1f153a3a645b34a859ce22a145018b2d154b2a0474c8b268fef2ca43ef839d0fee2c92542caa5140e2a1459e8e99166d1fde36787f6954b3a342bb8aa515e22ddc1848c171a862c1c7428b60954b15dc5528ae50b562aa46a18ae90c763aa45798e8d15ba3a841878e80954b15dc74d85ab154a0c247468c171d42276445a8ea5196e017c3e787dd1a1e3a7a750ce8d1d4220a274dca0b15123a6a754c7df07461fe2753c13317593a9655c8a6d13de3a62751c8bb11392a965138aa51d322daa750c4271d3b3a745804e9f9d322f0274ec9fb14f23a6274dcb451d3317d42f98e978e5a30f440f4e95950a006c00b801912c125064a089329d2718ec59a8771166d3a4618489549d1f1f6c4214e799cf204d2746c80710122cfa745c643098d230e21488c29d1323044544e87864208ca742c63b1d073904740c95513ad39fe0cf8883119d39f631d89549cf723340cf4e778c7a39da73cc8c7172d39de31f8b989ceb39d41c2838b15b939d65618381158939ce4038805161939c67388e731662181c5904e738bfa17fc58f4e71969a2cbc2fd8b3e9cdf0c3c1ad4e6d84fe1c12735c28d196939a63f68b790d86399e5668e658b522b22731c55d0ab62ed2730c0e51cbf104c1a54e5d9cba2b141c78aaa9cbb0e1c1c28aa69cb7063c0a44e5996b21b0c56d4e57831206c272ac74100e212f433e4e53851a37743814e519bba1c02727c0930a9639363848a2d051d392e36886a49c93200c58a4e4783260412722c801166d390e7208b009c4338845b24e41884e20a2681cb5915b62d8c6818b089c7f154c3c3808f0c4538f60198031069938ee32b8e3986361f6271bc08d0112188a71ac8030ffe2c72719c5830caa1f62718c193020538be25b84e29c5b12b42714c779b7631da715c193020d38a632886a49c4f1b043628b549c4b0c6c3ec81c70691388e1a5835106360802710c70d16a1387e50f8a9d00e138765a085af1569386e57e8a4515b9386655880f115f136ee6dd8b210b5a2aca70bc6550cae008a70ace0d1019384e70885f694cb00d425a8a649c2305b42c94e0f863a16143ec4a41847e177c5204e0d9002200c5864e0b814a0abc15187029b7716a42d78aae9aeb26ac2d489b099cb12542588a54947b007418e8a3c994b200c6bb880d0e1a2b9a63bcb49165616ac55e4bab95ca2b842d48aee94d30fc4401870d148a329c4074a658652010c022836e94c3011c02286ae94bb25543488a598b460d7a52ac701145a1d22528cb05135207241b84a4d8cfa28ae0e18a2a94931b143f64a4583c2300a520c5c90bc628b40384a3d81ba28e61a6834b0562080251ac503094528c637087fa945b1c04154870894570a940ff49eb83be2fea4b9c62912e61e5a4f2c6b7175527564338ce493931acc65240239436008a4d8ca03136126be4fd89ae935b288c4d649ab941626aa4d4ca1f1351269e51389a6934b285c4d249a393ee268a4cac9ef132925e6509897892ef283c4bb496993e625a24b2c9ff12c92586503896093871f946ba49c1886e31da04ac9eb0129257e4f5895e925f27a44974041805e010201bc9e3006d26e60198dba809f00bc0274027813200e4013409593ca025200dc01b0129006600c8094802f005c04a402394ba008a4d8ca45004526be51e8022935b299401149ab949a008a4d4ca610045269e5348022934b296401149a39472008a4caca31004525e652a802292ef29440114969946a008a4b2ca4100452586524802292bf28b4011492f9456008a045c08b004502260448022808f011c0114045808a008a020c041004500de01b8022811b023401140438086008a02ec92f00b9003e497800e810325a4040488192d2220244fc995113d220e4ca888290fb265443e48fb932a23ea44bc995112d21ee4d8887a92b326c44ac48c19362230245dc9b1117522564d888948c8b270c32249439386250a475c9c311d522e64e188b891d3270447448b5937222d24aac9c9134d06fe4e481be926327244b0491993922462459c9d5116522ae4ea88aa923f27544af40b7926202da47fc931123d228e4bb88a291e7) (ReplayFast.packedGroup 6 0x361414c838906fa0dec121830907762a1471a87f7118635dc4e58c171d861fe43fe85770fba22d457f86e10c762bf2461caf91d522ac23fbc29906fa0e2c1c48a8504863d2c214842b06120eec71a8b3b143a297c54d8d7713962714633891f185a20945958577116a16ec2df8539092204cc5cb88a9118621dc49e8e8b0b4d0a661218a85077638d43fb8acd15963d7c2138ac51cce0a623fbc243150a1fdc7b383bb1c6a35dc4e28c2d1ce220a27b3c42715f6305c7b1c3f107762d244468b411ec630fc4e889bf1c2a1fb438586b10d7a2d0c7b2c64719553d8e1f88b49111a2d0453e81d51aee272c63f87ed0d621af45a18f61897633623fbc24307762a1471a87f71ebe35dc4e28c2d19322c7a70dc7cf196d1fde3fb8a51987e27446bb47f794a210a4213842b06120fc460c8a7d1d920cec52281d71ec217f46bb89cb138a273c48f8c2d12ea386c79d80cd0b56043c79f8629013e14d47318b970fee21dc2be8e849c37032c5228c171dc2386c3e78e7a9ec3109c60b8af894a3109c210830907e23d846bb89cb138a241463f891f185a29f419d8a4503aa032c7348b551e562c142fe88250e962af41cd8e7b0fa615d43e787d70b0a160c2dd8a5109da1c245b34e698fda16a43588f630fa62e0c7344f639cf62c8a7b0cb3b0b522c7a7afc5fd1ea528a6658882890ff13cc4a2805d1452003a121c24315b621fc7aec37d07160e245848b751d522b0243fc2430b022b6c1848a8507e235dc4e589050676291443f8b589eb718ec35b866285830b0413a42438b720eec5428e3504862b342c08f5b114e0df41c583891b0b3d7457d48a7950e292c18483f11eb22d246bb89cb138a241448b8c2d06760f1c413882918f2054c0568d8502f6229a7adc42715f63d6c1c583891ebb2d247548ab29eb7109c57d8f59182e2d227acc30907e222345a08d771396241419d887f819639ea121ca85077638d4121887f1eaf3c147a94f55803225a243fc3bb1c6a21fc1be838b1e963d4e4148f5193ae3d3e6298d769e9b00644d44f4b8bfe3b0c7a0487f8b720c241f8887f1dfb0c241f88efc9e9316e418483f110ff35dc4e589c5120a245c6168a7d1d920cec1e383c5104e20a40eb80ad0586180c43f4efd9baa272c4e28905122e3bf279dcdd5194e3732751cea301a5090e2138243158a399414ccc1715ad06de0db829904e9090e21383bb150a38d479d837b04861fe460b87fd0fba2bfc57b8d770bfe271461686e7104a1d345814f2d8dce2c0a36dc6db1839090e54283bb1c6a3cec1c58429084e10ac18483f1143a287c54e8a5f15362c147a08d77139627344e289cf1a1a24146c58917185a25d42ef85e3048601c402c8f2d110a24e44a58f310cb6078419f81570c521584713870d1af53cc65aa8f310976032c19f81d51df62d9a7a2c6490cf9090e1c58427160a10a421583bb04863d0454d8a5f153a287c50e85df0bc601c414b8bb31e5a2e5a121c50b00b60e2c2138b0507123d044828a9b14be2a7450f8429085610842dc83090776178c0388f2d113e0914467833f033e0784314851504853cb6412875316ce2db43928f44848b227c79688bd0012034a121c38b06f62d5479880cb067e09141218f490c521e5c0cc8b6d05fe12027a4ca9b14be2a7450f8a1d0aae398c5b687410dba3d1e17f87bc9e8b2094659874b16be1f94368864f0f6a1a9c38182cf05fe08b41474f4383ba0cfa7a0c5ff16553cee2ac8f3b1e693cfe51d8a4f1e7b0e743ef8a309e770fc418489050676032c21385810b26305c25d8e1a8fef1fdc5818c0d15fd3ce60eb82749e6f28ec7548a2e9e6b272c6bb45598ab22a6c5d2c5a914fd15661f883091aee272c482833b019629f40eb8a451d92273c4ba89c5185a245c63f8429085616e479887ed0b521564362805902ae054c1e48a431e6a18a429a8ba49e6b180443c4f33897619fa798cb550b0239ee25d85928ab316a452183f11396241453e81d706120cec7648c19139e25d44e28c2d122e16bc214842b0ab22ecc4668b97033e180429a86288ab316bc214842b06120fc47978f2d0ab218a44638e7a9e5f10a4215830907e21804796c8c7172d3cae0848c769e5316a452f4f278c222c826c2c30907e21d543ac82c3168e2d145a183c50c9e1b3c48d88ff120a274453e8a45101e07546c28b409d2f305c5554a85950a3a5c2f08af09e4b17fc5704f2395da1d345744cdd99ba207a790c63f0c7a21da74bca851d2e2d2c5448a0b0bca2d1278fc2e309013c762ff8d709e37192433c4f1983920a3a461c42b11853c5e47082489e2b22cc4bd86609e272f8433042c78132027412842bf857e0b1c1244e8986ba374c74480f89e231c9c5934f0f876a0e745554f0d8dc21fd2785c67d1e13192450b4f07941e1c9c50b4f058bfe2b22781c65705061c0a74bca851d2e201c2f08b769d2f2a1474b8ead8bc23ab2780c18908fd3bfe00d801700893bf619d8153078d3b3633d867703823b32463c8c711d609d41e480ad026d3be6323871f1df13bee324872b0cf93be636386789def32645964ef58e1e15743c64edd83c218ec67587591db93bce0cf8628911b0784361888d14f93bc60f086669d2f2a142f08b771d2e3bbe2ff8b2c9ddb305c5834e9795b2179e60b8b071a863a945b045e58bca179c74b4eeb8c82)))) (q (q (ReplayFast.packedGroup 6 0x2d8475286bb160e1f7c5188b5703c218ec45a874d1a5e2332542cb3d100e109c58387df136e28c45968b61150a2d5a4c9c0f700be043c1218b3d0a1a2afc1da886b16de17f44038e411d562092286ce6313b2275c69b8389100e0c2428684271d591436583850d0fbe37844db8a31184a2d845ab85751325398e4358b6f0bfa201c7208825160e14347424a858aee264e31d88b4919b15d476a45598a860c0a02fc0f70612090c02f810f119a27644eb89db1a1a34dc6998d8b10d6398c55f83b50ab22c1c1be835b0422274c5b0455996de201c18487df1bc23bbc4c98559150a34be5108a63136e28c45b08b570c7634bc77a8c9f12aa198c2438241041a12a43ca89330ab624ec439857b098915663ef855916dd264e3ef8de10b020c244c94e638b020c241c48e63160e3ab61ae80f11659398e3ef839d1bc230961c48993936e28c45b0899316ad23364038ef6821f03dc430824280bf03dc121842b084e10a402f89d913b6277468689051b1625d4087837b10c22c1c43587df16de37847568eef150a0dec2c08309119a0fbc19f80cb0b2612944db8a3116c230945ab4a8586f6398a466c37b119a0b9c3c78711150923361c48a21153e298c1bd8ef3119a2ecc77a8a8483330c241f68f42821f090c07b805f13ba25d44ed8d8b13ae24644ec8905084e2184583886b0a1a1f7c5b78de11dde109c58387df153e298c214842b084216e4403810f1d5a06641f78a7d1cc70784542ca3116ad066676483091832398c77987950c522334171819908f20fac19d8a7d03ae231a087ca9f14c63b241848c19085210ac2108a851cc63ab43ca82e30c520664087847907d60cea756c4271d572c1c742c7df0ab31d344db8b6080bf109c403805f0bfe2184596405f8b0220943a585df00be178c2f08a23160e01c443587df16de1d345b48b610c9e1f6451683230642140c4d6450d873a218458340f78a1a03dc121880b1536297c50e8b4910e2201c1848f410ab22cec7af8d77085610a44e28c2d165620942bb88b31cee18e45aa8b671cf712ec36e8e1f8e3e19da2acc0f71ea216e42868ad701ee090c405855916920e247a0837b1536297c438878b07e2201c1848829085610a46bb89cb138a273c482891712ea177c2f18e1f052e3cc40f0833f1cf62294122894700b2055c2b086289cf70bfc412874b1052108454e8a1f0a6a32cc3148b5f16ce06643278ddd08f239a615387028ab32a6c52f8a1d16922b5c1f888070612156459d85fd1ebe35dc4e589c5120a247c6168c030676291441281d701962d5473d8575116616ec2df84910a7204cc43b8f5c8a1b03dc2868acd07163d8c1c585811eb11436286838b1cc914362868e6698fb31546bb450d8a1a03da2acc8070ab23bf440385591e9114361f8888d061235dc4e5890518fe300c19d81d5019639a207bc24301ee276463f850d16962b345a4838b0fda1b144328b4691971624771450d9d8603dc1848ead1d562dcc50f8a9d16763cac2868b5f1e962a6c52f8a1d119615dc59548cb93ba25d44eb893113b2201c4aa8a810b7e3a143218641026604c446586288a1b3cac1218b2b167615dc40389d70612255431c8a5f143a27744ba89310b7e16ec0968133026214345aa86cb097631f2755ceab1cca03dc4ec8c7f04860e2c3f685a91e71259e2138bdc81ef03dc5a589671ce217845a54f6b86423a2e32b87d897d70c845f5496796922b341c58a871496201c1218829104a10ac2148865168e1b143a9874d0fda3d7445489b5136624f44818931129a3cac2f08b31164215dc4b38a81825a16fa4b3c57711720c24745833b078216fa07bc8070612090c7618e411052209421584290e962a045b98a1d143e2a7452f8a9b10ca2db43a9874d16ce2d7c3278f2b0bc22cec595857712ce03dc7a5c29717b13a2e069800b0156233e26385a681ef15dc44f88cf115224f44608ef312e225bc63388b5126216ec2df84910266131c07b85a692cf0c240a783ef025a1cb42df870312ce09cc47f83c895033aac5408e64833f067c44f88ce95033b0c12185e10b5e3a2c1c58f4b0d8a1fb44da89bd120624c44ba8ee5174a306c40388250e9a1d4c3a58829085210ac44f88cf0b522a045938b25163e280c3278ef3029e04b439685c109da1c02779ce631de53da611483709ecf057c05d80e69e973ca45214e8b8b523a2a761c5ff1d862cb279cc6c51d153b0e2f08e709d1721945944cff9e720f22542c30907de33fa121c243150a0eec71a8af315ca2b0c7458ec313b2275c69b8f4a9d631d547584f5d885610a45cb4f4b9e9616ac5704f4b95523aa465b83b515ba2b843ee87fd061e109c574821106c616644aa86e10c762b9a761c243150a0eec71a8af31d162b947928e41182e2b7275fc71913d53ad61878ebe9d17090c5d54ba98d7a08445d487ec9cef272c4e2891f0b7e16ec09983c30a7239dc45a4e1b94ea005c00d801913450a667378adc84872a14121829889e313c42dd4d858fda1ac435e8f6116c50a6656d8f5d15b635dc4e58905169a0c241f8833b148a032c5ac8eb516ea0a64461cac10fef16ac59742999c3639ea121c24307762a1471a829906f61fdc5668acb1ebe109c5628e67197e2b5a3fbc29904862a141be838b07121fdc6c283bb1c6a3d7c4618b3a8fef0a641c4838b06fa) (q (ReplayFast.packedGroup 6 0x350659486070bae2ce2697c5ad165133fe4338c25965a181c602c5d7167926464038991180a20a24c8c991180b276463f886717fb2dcc5b78a75871629224c8c807104a1d2c214842708561084184886714c62a7c5b98b6f160e0e2c362874d0ea61fb45b48b61115226d44dd864f0fca225446d890318c2090c55f8027035e0e6c76382e308f20fac446833b16ae032c36581210d4e1a9407e822d099626b2121c5ad16590406121899110d604020cfc7dd0d9e1fea080c19f15e62b94792810094cb0a64526c881172a1c4c406488187ea2042247c3211ed104060cf8af3158629344c8810115d90a661f981e98e2a203a080c80714e628dc4fa8101105227644ed8d0d11c634dc6998d8b05322ff44668a6515ba0c3c53a8ae91326084460286930d1e39bc1b1848f07062b8407a80f30986220443b88d711262e5c0f4802705ca092a53ac30f13a60dec1da835d14ea2aa2532cbfd0202201c41489d91a6e0a644ed8d8b1a6634343ef839d13a62ba45328c05993e1c346a08bfa97fb201c080882913b234dc35d8ae90fba2ff41bd83b5073a2aa456e830f06ba29d60788ae085331d2c3a68aeb15d2193c3ee86d50d4e08244e9837b073a0a62080c8070842109c56e87df073a040441289d718a628c465241018fbe29d44fb874b0e9a2bac574864f0daa1a9c352822d045e132c266810100892ff63608a6594622b9a526c19f04862bc44308990936f084473749938c8608343474991833e2eaa286c6cb1ec9067e12183bb01ee2b6c0cf8e3507e214345ba899106f60df4584886b0fbe2dc44c98b590e1a203c4e58d0d19d626dc5b1499395b614345ba899106fa2c243ef837b1461264656d850d16ea26445ac8a6910d62dc24c8ca5115b614345ba8c0303aa0fc4184833b0196229a458c9750c51229e37084bb17fa19ea286c3f1071622345ac8d771396241463f8c0303aa36120cfc0f704862ddc43080f71d7103e605580f883330af412740f7848603dc4358057048603dc4308b4b159a2d1c0cf83f1150e2824525880706122644453837b06fa2bec45887df0ff6143459086111aee272c4e28d0d120a245c61683c7078a209c3aa8ee7172e2d0447581e10e1a06647908660914f264409b8807114e16e47384991900e3d4a458c60f1641067e12180f700ae21842138afb073a1f7c5a38b4b07e22b34184819f026e35dc4e58d0d120a14345188b4103c21c3477888b1067d21e6389878c833f03dc121805710c2109c57d839d0fbe2d1c5a583f1100e067c4eb8c53101e1c345188b40833f109c57d87df100e20943a689b71685017e63c882703ae05ec161887880af015c02f819f100e3d5a4adcc53121d067e02b80f7048621ac02f8f0515aa109c562839d100e35dc4e28c2d104a1d344e98ad082af1b8433c4151994e0cea09bc5811ce1015e07b805f04860544738886b033e256c0ab85ff0c02180c2fe83f1100e0c2453f8a431aee272c4e28905122e30b41e383c5104e1d54040889f11e223240cc813700ae054c13a81d7067d066600480ad033209d24adc5ff077610842138f0f165235dc4e58d0d12b61c2c386858115ee2c9c59187df0c921f641918321136229945268bb092b717fc57b87df13a628c45928ceb1645233617387150f1d16d6014802b067d143635886bb1bc21fea0cfc6030bfa21ac1f8880706120e2479d8157033e35dc4e589c5120a245c19d8c031d920f1c1e280cd03ae04dc4648c05185a209c3aa8274833f0e24534880706123cec1f884271aee272c4e28905122e0cec6018ec903ae3cfc2ff85fd100e29fc79741578bfe2ca20a8c05f1ea2017c0ab8151007e00ec5238a431aee15dc4e58c670b4d05464668807104a1d343a98829085210ac72080f700be055c121850d13220fc43f483091aee272c4e289cf120a245c48f8975184a264c44f8f5d12b623ac4a185b502a2067a2dac6290aba16d42bb88b50b7612442794993813e026c3144991900e3c3c1da84271ebe2ac2466c24301ee017c0ab850d10d6296c55d83b51aee271461689928a1b21ac1c488cd14d226447a88389100e0c2479d88291c8220943a68de10a1926463f9839d1ea2201c7208e4315fa19246bb89cb120a300c0ea8b82919b201c18483891e762ce47af8d77084e27145818c2d0fbe0e74286882482af03dc121805f119a3d440ab471b93221c6a0abc86b100e39044128f0f1a5e296c51d874d0fbe26dc529415180ae0c240ab815119fe0cfa6f0c7dd0fbe2bfa697c8071c823c3c43589930b7220a441287530e9a3096214842b07e2201c18489d315fe284454787df1eba28c449a8de1169e07843868d77139627146868905122e35ec330833f00b6016431f88c69327264c5944a858f8a198a4c9c8071c822c0c3ef87fb0d622a5c4148309136e28c45ae8b531966078431d8f5d126a35dc4e58d0d116a33ac33185790e2e12a2466c05f1ea203dc02f824310d616ac4038e4115ee201c412838910520c2479d87df073a14364db8a31119a296c28648cd94d21d345a7450d87e2201c1848a19152e2d745a98cb313ca3d7438b87191765017e02f824301ee218456c44c7876a274a080ceff064604041b9410f891e131a02fc99313b6362c4ec8d331a1a275c07b805f021e090c59e850d157e0ed44358b6f0bfa201c1848a8513a6) (ReplayFast.packedGroup 6 0x22ae455891d14e122ae5f280a3848a04041dd80851016246c4378427084222ac0518b05123a2af2051c38b014602120ebc1af024d028e122810110de028c6bb89cb120a300c0ea86dd03ae12ec01789910cfd29c655e8ab5111b0e2c4464a238ebe1a9a48dc245020221bc04283f1084e108454e8be51236288c4468a7097cb021479a8389120a29145aa8aa18b5a2c8a54ec24513320402538cb051b0a2af2511c37b071611f40d78abc93331b742b8886f0146075c01789990f7a0bfc2f685e900e1281e3f287d893e31af43f648ab8202091443780a31155266643780a3132317b43a04085848a0404042899110d2109c776499190d2028c2138c171d49257625e8d7e92b3181c5914957835e0e6c093491b95fa361455a4085848a021450f8a9d19e22dca042c101010a17ac61240978c0e2cb2042c245010a27a404b8cf1153d231e4da87ec810b09140808085084e108412281010776231c2f58b0710de246c55f891d835e0e6c24082ad0bda107a48dc38b111a2d5c55088ab821222aa463c4270842231c2f58b07157e21bc6c248c782120e2c44685eb15422d5c455c04f03ad179e17f87b883af15c460a408587160f042f381d718fe1fb435e86c30b6616e42f585ed010a288c5b08b570e8214322f3c5eb14410f062f58a62877f06bc23e41d7900e2764412896307820e2c214842b0f16075c3f686bd0b66179c67a41d7900e27644128963077e0f04214842b0f160c244d985b3118e3d7444289990b7e1f142bf857d10ee075c4558ed10eb5231e40389d9104a258c1e085e78a7217022d9c5eb1809091608085e700be09142d945b797ca0cea2dac86d0ff116ce4038f510b6620a2122c427158a325412285b39592181c2eb8aca8b631afc567424595ae2b54122838d085210ac51989f114de201c3138d77138a30b4412874d0ea62b4c568888512ba16c456785b30bae2b2c2bb8e768b6327cc538850d0bda17a43958070848b0fc41848d771396241463f83390fda2e2c5c381d50d622b447b08ace80bf179c08085b7048a017c2d888c707120df44038f4f13ae209c2da874d1bc21c6a463c8c714d2201c545891b151e21b4608491b8d761d346fe8eac918f0fc44038309118e35dc4e589c5120a34dc48b8c2d18063b241e283c71d56075c0bd827511e2020401d835d12b1231e4038f5118f116c61228429084e10ac3f4862712b2281c2eb88c70c16181c45289570b61231e64a8af88e3721b465b45b590da3a5a02fc24512361c6c02f44f190da3aa202fca9714b60fc440383091aee272c4e28905122e30b46018ec900bd09164038f53123a35dc40389c5185a20943a9874d139a362c27883890852109c21583f1118e1b043868991048a027c04e8796848b272c68686c103c219843e28905061216d44e289171cee09124c8c86d1e6d091668686c103c2198431e8ef1120a0c2419f85b5172e24d479080cf048a016c25448eb8c8222d2463cde10712201c4368ee089e310a4213842b07e2201c18489591322281c6bb89cb138a241448b891f185a300c19d8ec9104a075c3a98b9711d609d41e48153015a2ecc46388771d3613c2503cc9514ed264664a89f892b3325451d491d900e246c7a9471b86fa1c6a48dc4270e37325458145b78bce040438d85b6915f1c343c6471b9a821c6c4578607165522be2eb8b3a8e370e2c503464591421c6a2dbc5e7115e16dc322838b165519165038b2a8b6f04042f388af100e3d4c322838b07122a6c52f86271ea216da46cc4bb0cf916de214842b100e20943a988a912b216da322ca510c8922e64e2891f0b75191640385d71ea63d4421484271806075c764830907e20cec5348807104a1d343a989911b9215dc32288d9043622e47ae803f0076297c2d38d1f149122e604c809d15361b145248c23049d191645c88eb04ea3b9c1e4891b123a22d4479864509221712773c133025a034a6e4cb3b140f31f45244991900e20943a984290856300c0eb8ec906120fc419d8c191b9a03344c885771aee272c4e28c7f123e292452f8a9b11523a84278887a932310a421588071676291c5418a491eba26d448c88c6915f2db4528838b07e222345a9830918060cec0ea80cb0976164c3e98d770cf6272c3588dc88bcf04044c885e715b2217c4f98a71014e2b4a2f3c9910202179c612886d140e21b40518b271406029a309c8af0c253a964fd80a71601281e0518607140e176c59b4a07814e176c50345e793220404752886d100e179a608c7dd18213a9643688071a86028c60b8ee7014e2d6c7528b009dcf201c5098ea513f53b8e412874d16b526464c88ad902022b4c43389f314e2029e2f880a69d8f00e401e8a4f1d8707841264ead813e02743ca4eab900e10a462ec755104d1cee39d8c5c9d0b0b1c0f08a8a9b0b06bc1cd847c99ff33fc59b8a1719a933fe67f823f8c921c9c01980350cf9028e11f80a2932326440808d851849029e6ed84171ab9028e05180a70c6d398e45288919122009a5fec89311ee2a66013825184a2093415d82ea932326444038101153236145318a9f16e62ff41c586c5137626cc6308c2d105239044128421085610a4583874d0ea622a444a88db04862afc01381af07363c7c7634d858bd6040267fcc0f0832275254cca9916dd26460808cff1321017e1e3805f0789))) (q (q (ReplayFast.packedGroup 6 0x4c01983011eb20cec13386d3087208e219dc86513c102564d98ba700ae10144fd8381060e3dcc00880e906ba10841f1818b020d015e4fd808713fe025419d85d113de005400980111352015c4d6483187623d6202bc013002200547cb89a30702289c213830f006200bc2f58a0b00ae0ec47b68a27100e34dc4ec8e41026e343a2e8c015002600444d489ad0b5e3e5219dc0110026005404a89ad0bd605de50581770b5626c20bbc9ef006200bc00883b5024e043609181a3020d02564ff808713f6025408689f702ee3e3c50f417793f6021c08689f7144e3e4c7b98035006200540098011006605dc4d987ed0d620d3468783a50fa625a433d86c3141d05de4038427061e00540098011185a2e9c720835d0b3a26c2086ca27061e0fc42e8810d14a20cea086c3f1100e109c18789e913c635dc67789cb138a34dc616891706ba390463c83c7015604340bb859d1d11075e018802f03ad1746018802f06f60dfc7bd4095810e289c4ff880713f6109c00a80130022282c04a89a31aee27146168c99136102567b98031002a004c00880331f1e0d344d483a70b5e2652043c9fb1ee6019c0188015002600440198f351f463e044d685d1087a1114223828f012a021c4fb8459869a11641a7408780220054009861d12c2280c2bb854b13fe200c18783f1134a393c38286390e1622d404345d18022004c00a8f81135a3e8c79a89fb1ee601947d389a91f263ea442c8f9b0046268c66d87ed136a314c6bb89650ba2258472d88011a460f8a2e8cfa30022004c00a8f81135a27ec79a8fa713523e4c7d4883110b2008c7cd89a319b61fb44da8c531aee25947d58f73006200bc2e88a031c560f8c2d6847308de3e0a7d5ccdb0fda26d46298f73002a004c00889a51986283c6b7870d1002205c4b083eb0c3e18741f0828b01293ea679a8f9d10813e9e3ed885510813e0679a8fa30022213c00a80131f4e26a468787cf1f013e9e501884f0fb621042228447012a186450585ab196e27ba7c0c841088a111c7c04fa39e6a3e8c7d28d0e97ef0ed45fb4fa58f9e20fa7d1c0130022005442d88551ee93e7e1f0870307d61c2c40b43fb9106248c1fd4f9b9ee600c4019834d08de0d3a79acf351f3e3e6a66dc6b1006a00cc35f86b919b53e8666c8a129f37004c00a80111f363dd27cfcf35088e216c30d88431f3b1f3c6874a65900629927cdc447002a004c00887db10aa210c30d81930312282c5018f9b0b5626527cdc031005e0ed408e4f8f9ee600c40198f8e9e771fb445989b29e6b3cec79a4c6584220e146328a489f3310f420283e09f2f3dcc0188033082a0d3a7cac5eb14153e4e7b9837b07023e4671e89f69f1f0ea41a64f8d87fe0f827c5c2d30149373e403842b1b9d3e26426883e9f0f1d2c4154f8587a60a3a7c1c11d13dd3e0604a86191ae9185e30b884292af00c401789569eff088c21f836e9efb06bc6ba4f2b806a00cc7954f7b83ae27ba7bcc42d1ba6209a602c9e9002a004c01280110e961d7c413882512f210b460286b519453dde14587029eeb35d44d44f738fae343a7b8c61f01293dbe0d784809edb0d7407481229eb300bc0198f589ed315c42754f658d86078468dcd1b0fd93d8e0ca818f07c93d6618082709eaf1c7c33e4f4b8c7a18fc4394f49876e1fe279fcf3f00453d0e4368c849e7f121c4bc455989ce15642754f3b8ef2285a79cc6d50d4d3cd604a8777142d3cc621e885510853cbe38680229e571c2c386867d141d3c9645989c49e3f1cac39480709e1f0844320835f01e621ea77ec3af1a07038c1a5449d893a150c2684b998982130c5cc441d883610740384359903e19e40b783589203340c5ac84bb1201340e48084a50fbe1f74597837b0766340a77bc57109d13bce24984d09a072d8c31d865b16120c1c5518a6715b608440f086b71eb625ec4c18bff174e239c681868f06be09342618dd301ea03c47314901876a1f3c5608bcb165e1f7c58480f1060e1f745b1837b1de624045d3835f04220ecc56d4ef38fbe2c2418387f10f9a0dec19e81d50cf62d641d981e115b53bbe1f182a707d13bb618386b30c7633ac108897b17fe2e9c347835f06b605f46624ee98f1a309c3f64ee79ace0f9c16b8dd69dc307ec33c4ed192fa2672764cd0d120a3a9633087c706713a6e1cb839518ed3a5e22683e09cef143c2544e4d8b4a20245874dfd83f61cac3948349069a05ac0384dc9900616945874a899512006400b89aa913324c44aa85bf0b86124430585111131361631f830b116935063278ee89a3f0fdc38c880e98f718fc1858954890f31ec3ff870d090e347c4ce4c63872e0dc2602c03f1809121e3ff874d1a82209429d803f104e318c0c086b30c761c34756878d114a22144a3893f090e35fe32f8be1139a2032243c53b090e144c26285ff009535063ff870d1999347e629880c980b2ecc6024c638e9a1acc38682c5057a327c4c2c9850f1d30965d388b306ba0d6c32080eb01de2e6a60ac3a712d5304632886531349301629d8bf583022e5a5f2c35d058a0d7a54ec59302de318a538ce6117e92646372891d809a139a48dc7d51c9922ae36187ec8147006400d8042810b091408083bb010a202c48d886f07e2109c21080a3123a22344558b04923b028c122810107760214405891b10de0fc4213842115fa) (ReplayFast.packedGroup 6 0x26bc4b287e312fd00560ed830b0679004e1cc836e8023009400a8013002200bc4fb8031072e0e5441889a8806308f4017c03106f600cc50f8177005e27ba0bbca030066287c01285ab192a282a019c38b03ae27ca018c025006200cc50f839d004a1f7c2da40338022004c00a8d9b135a00c42eb8961100200cc5078957101a272c63f88ab13e605dc6b7802282ef05dc0184a1b8dd2301a4abc033141e004400980151b3626b43868a1b140600c40128015002600444378c17135216b44ab89ee9b3717ac0184a5194a2300a018c015002600446ba8031143d365e32787751eed29f63b88840944f062c0814a1783160522509c85f0fe9278e3068828938f0fe4068834090a3183c65946db890e008a31ac635046508f611e89f68c6b0b7474445d188fa11e43d788708b9f15a43d94065900a181c4144031804a019460b402f804a00c40178ea9024e18d4032c86100c908f67b98e3c82eb154c380406982e605d44144067908e1e8442140339eda00ca01ac2db046500ce0098011002a08f450f8f8f134600943ef8f7300ce00d40348033135a173c5138f7b13c6008c2e88f2b0d621b8c364896912f21d3402f8965073a10dc1b882090466024c16e82d50db619f43a28cc30e120fa42e985048db718e434783e1138e261a2e7c025047a287c2e78a1b10a21b6a2e7ca13047a287c3c5803500663c2c2e886c9142e00943ef8f7300ce01a400886690e8a1f642e7837106f20e8c3f98e311085173e00a801300d208cc04982dd05aa211c2e787088ba3019c01a80690066174250bc0250fbe0e8442a8d969427110c01245cf8b9e141211ec23d142600cc01a8e5a93ff0e6c0d78478847b08f450d89e39e123d5c50b423f90b23e0211ec015002600447ce823d1f0635d211ec9ff002a004c00881d712d23e4452489bb131626d462989e3006a00cc11e868d0c7219f44d2870b047e20344d6423d93fe0054009801103ae25a47c88a49136630b453e823d144e20942cd89b094fb12fc01a802f1b3527fe00a80130022075c4b48f91149226ec4c589e3006a00bc3df8f7b13fe289c11e8da10d1927fe0128f7b144e110c00a80130022075c4b48f911f26268c52489b518a63e747b9874b108e21044d2884f0c9226b46bb880112ca3e7c4b0828b0c3a3dc211ec015002600440eb89691f223e4c4d18a491376262c6c589b51206278c01a80331dd21e543858f2b0cfa26b431c884f0d1e207c11e83eb080a29f44ff4f93804a3dcc018803307220d327c8cf7306f60e2c7c84f7b802a004c00887ff1ef53e0e012874b0e9a289c42d8f81888621020ebc015002600445018d750b5a075c4f74f7b935a3db611f8a169eaf00d40198f569e57005400980111e553da6205834e9e571c3479589a50c92283a418c831132930364348c0c9eb327ec4544f3f8b5226a279ac28b07d13c1e29d868c9d130b5438149fb91b60862309c28b089e0fa20bbc035005e1bac7b44087905231e43094025802a004c0088087135a17ac0088013002a00940bb8a1e810f009450f8087144e202c4fd80649a1f20441f589e080cb019401a803100d2164c2c085f693f700d4018886d0b261f3c3fa80310066229c50780150026004437386d51e7d10be43586e70ff9015e0a8880e804b015c7b98031006600944fb83ff069d025611886ae804b015c4fd8087144e00540098011012a25a40128a0f085e343c4d64e5b8d963362687c38113c61fb44da8c530ffe00d400a8013002200cc4d286490cfa27a6385880c93c700d401986b10d7a3e82217c015002600444b48025141e3c1c01a80331e1500961dd80150026004421789ad080a009449081e10d860e0418387ed136a25f4481833d0672056c1fe805b05423d94778863d113324cc254402583c21b0c1c083070fda00944da87bf12063d9419e8899067100960088013002a26b40f086c307020c1c4f489e3004a1fb44da89b3120624c46168ba7067a0ce40bf88991eca1f1431f863d10e602b405585eb17ca178450588a512c217f441285390b8922660ad8011002600544d689e9004a1c2c15083fd124a22843878a1b10ca207a217c1e10d860e0418383bb13d200943ff87ed136a26cc4df897d18a6240c6168ba71a3e0cf419c83f91c562e5444e88c5126e05fc44c80cd026a343c3e28663091612a20bfc42f06ba05fc4144e2b8e2e203244cc38103c20c1c36187ed136a240c19c83f9067a0eec4628899180b02b409a48998ffe0e043f689b518a6347c012830712060ce41fc89e9101a1c5c44e88bb136630b44dd898b1ade286c00a801300222694602870b07d60cf45d38f7301a602c4055895511320d7431c896108421c042e683e29a1f0c1c4f1802512aa31ec31e887301d6033405b41e987ee07a266dc42f01de0d72418c5ad1361075e1d881d6812b02540438a2713f600d401780130066336c180883114161bac2b8826b1b26139416e86a1047120c666d85af13de1bac4184cdb8ffe0e0400a80130022008c6b78a0f1016019c01a806900661b942e8c67f0e8a192433d4095802a004c00889ad012a26542e885af141527862fe8805105216fc210812907c517460088013002a17ac4d6433b87fa220c491409593f60e0400a801300220ec419d8023012a336c3f64095876200c4017809502450cee02b8405005e)) (q (ReplayFast.packedGroup 6 0x301283ac76d107d41ce37587bca0e30134271506f888e111470d506d91121ed417f8d5ca0d7275c2af5069884e0c3c1b1506781f602226b0c7ff1ac141960808adea0c7121c576462f911218bc0d68d650f7141860598134a0bf0884136505d92aa275c416505b8a9e323282cc2b107c1415e308882902fa169a82acc2d123e20a441285bb059214e467a5053873a0dc2828c30f1e49413e56f830f15b9413628e85069e4b3c94406504b962e2c445638b1314f62bd451f8bf4a0932c440f08ac6a08f17540b18146a08b2c5c3868b10a08703040a340a39112005c05150418c7641024a8c63b12a1410634686b70d662b5281fc5410a320c0a81ec22306e140ee0c99026a073114c81a50378eee20fa81ac779108140ce16f8782a063222400c801b002e26b2817c70b0e023882816c19117d940ae0268270a0530134137502785ba38f64448e3c9f471c34593876116510216195808480bf08ec02f42459042091207bc32b01ed1e0632a8fa28d5b22240af80708d531ab4354477f8efe024c3c040858476021202fc82100bd319635e8c64973300fc5cc4245865609127afc8031ebd03de41080f69c87201c7214fa389ea3e8a7b2c38b1ec9339624c8ce49db7284476d5025900622024aec73312b90a664018298950320245404e4f8aa6393a803c803200d3afe35b8ebe8a67027c2994e41900e39027cbc6571f2d255e3b889569eff0e647bf4e77891239da74bc31f1d2d24063ed89009d67192c7594f1985aa3c62507c1cf141d27de0e189f69823193c608502389ce150c27550219112006400b801b12f13086610901e944f0304513501f9112005c00d801914c1407606c80c8991b22246464e3d803238f280dc7df074628c280cc7bf1049405e187835ea02b0e442218370a027109c737501187d62582807c3250fb13f9e42a8fe6a01b033419e500b8fc60c7c22683708d0b1a1437f405790060fc402b46018c0232ca804c0e307560d32803c3f1101d40161d28348a0071f843ec5001853a0a6c1244fff839608c27fec86b1d813fee3ed8855196d3fe61db8d949fef126c48d4ff5838608027f9c28d0e052ee65f08bb89fe3087c1b84fef8756038c6f64ea592fa240c7524bf58e1a2fd27f6c76110b23fae21e88409fd30eb43fc4fe78fb632127f2c30706bd3f8e49885ba836b18fc0da86609fc3110c67348e58fc21d9c4724fdf8eb238241628fd49fbb25f432f4df1860e37c27edccb7190a039a7ecc01f01cd3f5e6b188269fab18ec3474fd3862e318a0cfc397033d3f460e082009f9f1c445ca4fcd84e209bc0e082049f971c2c37a4ce5896a33927e4c7870e053f1e1d187fa9d0f0dcc743836e999f1f8c6674fc58eaa10b47044fc3873235327e0c7591c112e263668b889f7f30b45d388290f862f727dec49f09a1096e1bc825b06e53eee5f386629f7305141f34fb78faa1f341cc83729f6b25242b04d7f8e1a35fa7d9c37d13c93ec64aa890f17b93a062bb8e8100c93ebe2c087d890fb10b43aa882a862b21f418a4fad824e049405c81068d5b1f343564fab83c23ea633187c706793e9e2748ef309d53e8e39484b30e0215442514fa1886e3e7c0af8ba29f3f0e441a54f9d86021ed26d2c40b1b4929f63f08a7c94b31f2452c4f9b86ea00d41b94f97851a1c1a7c7c34d069205ac7c74f9586320d247c9c407081201c27c8c31b0c9a0d341a486790cf605ac2948f8f856a01c27c2c325064e26ba7c1c7cd0e053e0615e8c5c9ef71f441f183e902de0a9c0384f77875a0ebc0274f7391e627727b8c5890b0e26ba7b6c52b02de01c276fc57d1dbd3d5e18c8d029e5717c46ae87371e3f103440f4f0b844a1a9a784c4cb0d553bfe223884294f329e400c8017003626ba776c64b0c9a26ba774c8651d330c043de4e89863a193c3e8831b14c20c5c18c891b0a3e125424d86a50d5e08c46c186d30e9139ae016802b0ccd396e06e80e5029129b653680190036005c4ca4e558fae1f3c1b883750322040a24ec4eb093a139a538c9b706b60d7410880f1156d26de59289b7161500460088a70883b004420e40a38022028a39dc0110e75394e0088f1e9bb700446ed4e5180223a626fec0111bf90d660088358953b004454e4cdd802233722f2c0110bc938f60088efe9c6f004472a4ddd8022394a6d0c0111cd5022e008808a9b3700447284a4180222902044c0110111010e0088042811b0044046404580220112023c011008d29860088a6093cf00444f34bd980222f623a0c0110e8135760088d5c996b004465a4d6580223772670c01119c11cde008873699e300446784cd5802233524eac01113a930f60088c3c99af004466b4bd580222f52038c01100e12efe0088bbe8e5b00443964c0782de058c1f24bf586fa3bb25edc8050c0e209250fc51b0a09283e1538f849417004471b4a038e961aba11ec23d10c2219c7ba49f7854a0a3a418c011106127ce17d826693df0a941a749eb82ca11fa11ec415047a207a4bfc169036125861c083071aca1fb2299c53317e908f611e89a492bf193c3f286ae92af193c3f086ae90631d2c3a68a6112f108f6008895f17b5075e1a5834f075a08020bbc30309c500ce008803280632fec4f58030814f083c15f868e8067219c053403183b22eb2017c399086e35e2012c011008a010c18283070612) (ReplayFast.packedGroup 6 0x2c8c2de895d165e285c1f58581163e201462990df10222cb250bc5850b0626c42c087d70fa6285c7cc83e103860a0471b4f99a1ba37061f3818d0291285e2c08b1f165e20140358a17084220a48518136942f16142c189b10fae43a24aec5850b0626c43eb895d087a43a24aecd69164616f44ae85850b0616043e9816f13621d04876495d8b0a160c4d885810fae1f3c3e9806d00de257471b8b2503aa07040e181f521b643bc57083eb12c22bdc2268379142e0fa22decd6916463d5c4da8c530b0a160c4d88581163e1f5c6e08f99165a200486c870b101e0fac87885bd0e522c9a2dec745051a16f2878c06b050243be1f083e708a2052286cc7cf0fae16042c28583136235a45918b291b8243643e9867d097a43b6593828d0e063e5c3bb8504a1d7100c2008070a1d343741f050d983aa07040e181ef03ea2b2457086c5087a0f841f483eb080605244b0818b06f22bda7cccdc10fae43647cc50e78d963082872c40f081a01c25c2c7d3170937065938b2f0b022c7c4028d6916463d5c4d98c2d136a314c2c2858313621f5c3e9828d1b821084413874b0e061c2c39380a1165937064d8828d07c20fa465a83eb02c205247298091011e062c7cb8787143e270c33e867715ee07540fa86b112c22b826b4cf57136630b44da8c530b022c7c32d90d91b822cbc40290e51652439c1f584051ad22cb2873c581163e2cbc40285850fae1f4c1f383e1031a10840a48827105201b4035874b026e2c9c38180330e9143966e08b2f0b022c7c86c8f57136630b44da8c530b0a1f5c86f8b2d21c60fac5e450e3900a204286fcb2f0b022c7c40285850b0626c43eb87d31e562c847388c49104a10843a58da1164d370686c87d71b823e645964dc1a1b23d5c4da8c530b0a160c4d88581163e1f5c4008dc116521c3440783eb0b79370658f88010fae437c3b6876f1f46006440784511b81437e58f87d3164e1c0c3858db0a1b316142c190dd13613cae4318f2a9eaf3d5c3e787d321b21ac486d8b2517061a9c86f8b23170e2ca4870c75f164d437e86c86b121b62c943e98b830b06437c7ab858513621f5c25d850d0cf6070c0f783e107d22b240b08a490e822ca25c1d0db164a1ac42c2858313621f4c0e0822115921b0c5c18b22a1bf436486d8b250d621f3c3e986a70d5610ec5f650dd851a2c9a86dc6b10b0a160c4d887d30d7a1ad45648b2303de2e0a86ccf570fd943563e787d30ef6211c2a786ae9eaf435457b83811eae2b8286ac37b0b0a160c4d887d70f9e4354570838b1592087c86b50d586f616142c189b10fae1f3c86a90d7886e0dc286ac37b038225aa7abc37b070e2abc1ff8f5699eb209c63c8cf4a1a70524038818d081a0a041f050d18b72433e7068810a19b433456786bd169d433635a86c315a13db65ab86c315b122264448f6c9eef22247bb4f7b91123dea7c7c8891f1d3e564448f949e5722247954f9191123e42019c88900651076444841c8e77222439d4cff911233fa729c8891ca5376e4448dda9ca322247284dfd911237f21acc88906b12a764448a9c99bb222466e45e59112179271bc8891c6d37764448ddc9b4322246d04d9b9112366a00cc8890031005e44480168037222400d4bd991122f623a0c8890e8135764448d5c996b222465a4d6591123592670c88919c11cde444873699e322246784cd5911233524eac88913a9338e4448ce2987b222461e4cd79112335a5eac88917a92fbe4448bee809f22240274bed91122fb2038c88900e12efe4448bbe8e5b222439643fb85420fea5e4c3e707c206345e450cb8d6a078c5fd90c985420ce2863c6d10ed2431626686a8a187222471e80170036006402386a8a18318ec35a865ea17f22242f185df00e142f63eb85830b0a0d340f68042a1770ac410250b98c9619344d450b79112107440f90b585660d3a7a6c88900363d32609c8890c3a187c60950b39082409c1bc50b191122f643a250af911207ec770867b0a523e3a856cafb04222d0a855c7cd0f9e42327c9c8891f25004644480111a053d6615a82b306a114fe2af874d1d56390429f8427061e201c737817f1eb142a606f83a71c4540b6444872d0e053d56444801b1ea9377e44487e506ea1aac81686a69b1336243c64c8782c6410a14dc1951bbd029e1be82110d6e18ec0f0866312f6260c5ff8ba711ce30fc7ea869106b60d7c053824906720cf429e817d0536056c4528c86a14f1f443ea86ab1c52429616e8230a14722242f485ed00e120ae41590a19a6a3f5284fd09d0b12161c4d687ff134d427684d8b7710022cfa84dc7ff100a2cf284ccb6f0ffe2dc268dc7bf0d7e346a84bc7070e020b6414749659112006400b801b12c9424638090910e0942563e688390e01424e44487611b361c1442090918cae423e16b828ea0f70ecc7018d0915da2bcc6fa8ae920f61f343e786ed0ffa2184578848715ce423644484bb0cee19ec708852b056601c283dc3b31bea2ba46848af31c062bb43fc8daf10c241ea6fac7dd1be934263ed8d089c070ecc701508b8cee19fc275864d009a07fa844c54909361412843c02109fe0a42842c01f0205420e3be8846a087062c82150818d961a9a83fc5ad15c140a63759028a0fb01347d6507b95ce121c578507990de3e720f2c2110426079283bc1af0c6d30162e185bb02f6))))) (q (q (q (ReplayFast.packedGroup 6 0x44863b888469d4f191c36686a6825b04b475350e78c8e439a88fc6470d96423214dc18f063e0fa414d82a70521447656686c5168d446e1908088a2332e544628134a22f0e6c1b751158b263844073511384460dba5d0c6d909962e82888c6d921893e2630c8f88a18b1dec862510f88aa443607f836ea217006c4d24b898c8e2e22884ced51369441e21b83e2a20b377c7e15103802e006c4d351018a8e138a87fc441191a0c5c1c8843f01460dd287ec7750ee6028a87dc7690ed6028a87cc76710b2211287bc503212d43d618b83931a9943ce00d8017003226c2878c3170726329a877c413036143b63628ad0a1d3013c27450e38eee211a81ec317072640f2870cc531b61437e353822f1841437615580a4a1b707d41a650d9889a211a83fc1af02413e960e581c504d53e8e16780a48bb714ac4308fa308fe11ec0b483b500e20aa41f283e11b3e060c19385db02913e8e29582af00e2058c60383e3059a0c94052872105213e661d9847b08fa0bec0b480709eaf1c1438081d1051d3c461cd8c689cab111c4204e379a5a21043b680a299cf037c1a54ca7844e1f941ba4c7d882610440384b858fa61c245c1ca2d1e312e061d183a1009d2a962068dd8942f1bb41d087fa94071b9c0314293854e0a4a4e8c7e508a6420a4aec7d30b06161425d89b1120f07bc33d48ff90c23942343c5ed1ac916f60f683488b1f2cb429fc861154911760fa867c84c716f4585853f165a11741318b8115ee257463e890715c1098e22e89b518a6163c597853f165a16f458587e90b0a160c4d88581163e1f5c13181c10d0e109c57b821f15920214570839106920fac87146878b0a160c4d885bd161614fc596845d1366098c0e08209174e1f5c63e8e6f15c22bdc1c8858d0699098e22e89b3174e30b44da82630b1e2cbc2c08b1f0b7a2c2c4048a7f14861f5c3e7857511fe257457b830f084e05fc1ad8dd312aa1a1c67a495d88ba26cc61682631652163c597853f165a160458f85bd161620242c2858313621f5c3e7895d084210fc2208c491052006459085f90ad221bc63e8ae1072241dc72a495d936a314c1b8839113a123fe59787e9104e157c2108af706e2339c1c88ac9010a2b8222ec45d0fda098c59490db164a1f4c5c187cf0d624384353445d97022bdc47f843f0b0a160c4d88441003210841bd82631652163c5978581163e16f458588090fae25744e28c2d189220a459085f910de15a431b858d035e1174557834b071a41fa4aec53f165a16f4585895d13a335dc570495d97022bdc2c2837b0a7e2cb42c08b1f0b7a2c2c40487d7120e39546918d02920f2e0457b837b0b0a160c4d887d70382087c1a68ac901c60e3c55748ff97022bdc1bd85850b0626c43eb87cf142d098e2c78b2f0a7e2cb42de8b0b0b022c7c53f8a431402257414c82630fd90a6640489b51366314c6168eab120e0a643a9860b10490a662158299101223fa483c9b3185a3aac4da8c53053220244148c790c1a23fe4528a4c84c71e2c2c78b2f0a7e2cb42c08b1f0b7a2c2c40485850b0626c43eb87cf0fa60dec5c08af7120e0dc472a8421088210fc00c8a0315c20fc418482451ebe2c840d788ff078a09cc0e981d503de098c59181270e1a032c4078ca7067d23fe40488ff13a22042131c1ef04c62c8c6ef84871649280e3e787d706e210842c28e550b1e2cbc29f8b2d0b022c7c2de8b0b1012160c4d887d31a06038c1f5834d03ea2c8c243870d164a203c4e28c2d099a280c413490797022bdc1bd858f165e16f458585850b0626c43eb81c1043e2b24122838f1c6e2b822c7c5850b0626c43eb87cf0b1e272c63f8907165225743f6837b17022bdc2218a1786e20dcc10f8ac907160e3c5708aaf01c60da2483c58f139631fc48387ed10b216142c189b10fae1f3c1bd8b8115ee110c667837106e6210411481930eda00622c7c58f170a2ca45c08a1715ed2e061bd85850b0626c43eb8381070e0e145708aaf1592038c5c04b858b1e0dec29f8b2d0b7a2c2c2c285831362160458f87d70f9e1f4c8688db11aee0fac5708b851a060d2422181ed1cb9163e29f8b2d0b022c7c2de8b0b0b0a160c4d887cf0fa6163c594885921a236c46bb83eb0e162b845c28445088e00643b68fa50a961c045934b858e16216442188410aa61dbc7d18019164606240fa847f0f4619e22c7c53f165a160458f85bd161620242c2858313621f5c3e990d11b6235dc6b783eb0e162b8459181f50cfa163c1a74a178a7e2cb42c08b1f0b7a16142c189b11b622c2c3eb870d164643446bb83eb15c20e440fa834892bb16142c189b10d7e1b145918ac903de2e12483c7cf0fa61ac486d8b83120e2c92144c289003114fe3eb8f110a7e10544ae453f9e2216142c189b10fae1f4c570853f07160e045648af7043e074c593828317b114fe2de8b0b19e2285c5918581163e16142c189b10fae1f3c2ba853f165e213c552453f95c20c2459486bf101206cc53f8a430fda017c12289b5136625546168ba70c7614fc5928b2715ee08840198ce7164210846244f119e2216f458585850b0626c45ec85eb082e0acc0f5881f109e0402788c5850b0626c40f88bd89c6f0d340718aae942f16142c189b1142e07cc5ec4a179e22285a6b4c77d1081285e3e988d892bb16341a745bd9eae26d44d98c2d1ad2) (q (ReplayFast.packedGroup 6 0x45fa01ad1dd22f61bb436a87df23e20b7c8e98e050a0247ec1ce80350baa410c1ba51f18fbe155421f903121fe45d28eec091011e484419086571e0647743ec517ba2f60b7c7028f75002e37dc28086ef0baa0e64821812318ed460e5ba918123e1381614180190cae38128bdc43f2435204e85f85d70b02108435886e70da21bac40987e7243e1d9422b8191030e063408f85d50df24854080917b23062c2c5878af5155a2c644d985ff070e3efa90fc5d7217e179c230846b024e31da90bd21708ad204e40987650ec611044b28019020246ae18b91aa902715547819211087e179c230896508be204c080521183220634044920f864603228fac83b095a42fc2f085d709b6134c25286b123ea111c222921d0daa48443bb8019241d487690d87770032486290dc5551e06486600b8f74a42f45f48e6808b020a1f542e680c8a42b383c71d8088a427032404452118aaa3c0c907d031002e2594810802312ee4836401863b1afd47d641d91b789b61d8485f88590bcd46be5d48ac69077175c2c8883b235e06548db86230126115c1ce8c1708be12b437691fb069645a28f6cc7d069546de8d781950bf220ec2f08e49217e16442eb84211452188c04985450aa631dc22b84dd0bce11ac8db4a29a30a28a45b451af907642fc2c885d70a4e46bc25686ed22d20ea463e8a3d06a207c44d251afa3da149c2c0883b0bc239242c885d70842129435891f523622c5436c810118fa48348d78812a3eb12b441d85810bae47b42c886eb22d247d4906d1f308ad47d62938c7d23ea47ec7cf520b8322061c904c11f18ed47fe4088b68a3db16040498a9523da175c04984db152a023c29384d30b02178c41d90bf0bc2129426e91ff0dce1bb436a920b241a1fc42ea8147147a4822906cc852411482e16882d708be119415b920903e228f40455209a2ea2da28ffc2db05be023c724843f23fe2f048fe86d90fa22c540808c7d240f456c63b5205968a480e2ff8b26a3ff1ac48fc85e708c211ac7d68c76a3ef024c22b483b8bc239242eb84a50d6247dc0ca883d107618742698c8d09b647f48ff84450036005c818801912ee1b9c6bf8022a3ff187441e8835032a47fc900c01b233300648cc51ff85a21ee48fc51fd8c721abc5e051f78b0247cc85f85e10bc6175c25284d309b611148fa91f70fb61b5442a883f0a9a17546a78146a3f70c84191808ca3ef3924358844323ee47e431c8bc10ef61b6404a51f9a30a47c45bc865f17c22734406914ea3c746148f140958fc245b404a51f790b21db42f351f5a3e62a5400b91eaa3e702440c68a950ba947c65aa8b731afe2db28f7c861182d465e17f9196945320345148b6aa3db007c8f5d1df0ba947a65b491852281479e31b84630ff145065e0880d2282272a8f2c9b523c7314c8f0c80d16d1477e0b1818d028d477634b8786a3b73e4c1a751d9a2a62dc28ebcb2f23ab16b456051d38dce1b543c351d1802e35d28c8cb5516ea2dcc8c88b5ea39f2bf41c38ab4a39b0b7c7369090a39705144d251c996ea46b43f651c796b61d345b251c598fa354618e8d50a2f72c74584830f22f5470e58c8b75048a2bba4dbcaf7136e2b228e0cc7d069d46fe58d8b77048a2bc28decb0b048a2b828ddcb0b237316b455651b7823e0d940934c1b983627f28daca95092a02328d9c317069941268248adea3632f045b38b6b22fe27646868b691c42197c5bc51af872245a28d6cb0907022bca8d5c391147146a61c08b00a34f21ac60b51a584060ada8d1c017004523be3ef88eea34345745b5882913b231fc3f68b66a33f1fbc3ec519d862e316a8cdc5870b1202328ccc0171349465e43287b8a32b2dac4038b14a2e302ec8b84e499c922da28c9ce21101d46462438b6ca31f26d44be9162a31b343432f518b93b231fc8af5189850e074a8c3c44f08a200628c2ce2116d145768a6915ca30704048af8b18a30338d44038b1aa2ff20a441391510e9a45528bec2df05ae1c0a8bdcadb16ea2bcc1c58adb16c62dd45d48b08a2bb45745bb517990de1ee28bbd16f22eb040458e8b111626121c58b51738642459c07281f100e145c60af8146a2df040458d516d8fc21abc0e587d8a2d71f640e987e3046d42b68568acca2d3040458a516798fa45961c88348a2c72d445e0866315d645860f08ad2a2bf39d43f6515d8ffe2da2230c46508c21ee28adc3a71a05453e59685a9169516f61d685bc9dc72f04710914d16ca2dac8a78ee2814f2d5c5318a9f16c22b645838af1060e029a8accb77165a17fc5a55157a2aa121c8a2d145164545565a185ff1649454e5518a6715b62d645b18af317ea2c228a8cb71165217fc5a34bc197822d428a7c9d9228334348a0514d8ffe2daa8a5cb2b0bfe2d228a4c2fb056d451e5bc8b548d3b194c0f8869ca28b17fc5a0469d83a61a743ec5143860e2ea28a0c65f16a132463f08c90906320c43a68c1112f13bae1bd838106ea29e2612cc25116610b4775513f97360d6a89ed0310db71b6c4bb513b80e213ec6cd51398322062c1f4513783160304083513590de41da899c6b51faa30ae61587eca263108c2128b96a25f07ec1d2835093ab17c44ea51038032440a896c2f5225710fc240512986021b4c137512788361ce440f4f6986323da2673c07118fa339a892caab0b5a2bda891c5a915ed) (ReplayFast.packedGroup 6 0x129435885e30b2242fc0e780130f9a1f44061921d236e453c0e78c77228e2eac8fb89b50fda0dec0d18deca3ef25f462989ef1aee1c348608b12a36f07dc1a683ab18ed468640b8811100641124f7cb171aee2bb2061c77904fe1c0a009c555108e1de400986570df2175465d81410111004e42188470ef215543ec89ef0396004c04480c3018a065c88dc1a318ed073e58c8b5516e62d7c9068b6c83970bec0e781eb03960adc23782669bef0c8c88d40138146409c00c801323e127be90a921c8d3b1c348034697812a043401a84a50dde134c2c890bf0d2e37dc89046978dde193c35891a10d3a3dd418e8e0f0d2e1c0c15389eea2431f848904df78c9e37dc53e861f1066255c3f0870305aa407a8d0d1bf0202470c5888ac720922b7c58b90450cce0e2c5f3cbe7149102562c0809487bb2e4c8034095821a0f7404a516983ee0d2289ecafd090e2c0a669c2f508f50f7672484a50d62175c36c8bc123f1025608684a5012a164485f85d722d21ac4377869d1c922dac8fc8f750c7228f4707837b0fca0f7234ec31b0d3a07c44bf4a618a9a2a524bfc2a7069d0f7690291a0812b043426984dd0dde392401a84a50d621f842f18591217e175c8fc86390fb202543be877b227a2a542ea90431312060c90440958fc239248fc86390fb20f748b6884123fa025453082d5059e0c740618203056e11cc904410d8b02043401a84a50d6246dc2938591217e175c37582ff0da2484463e897f240e1e8423f8cd308f6060c909839123ed481e9088c7d1e06022418e920692ff149c63e86d1217e0bfc37585d7021a00d491487a108fe11ec1d3897ea453149c63e85d7217e1644781922d0a0248a438187d5240d48a663e827f054a005c881902112ca47041a88835135225a4182837b245226ba916ce6d0e0a246c4fb91c0a423040458c8b11158e412456f8b1307164842915c3f1079148a62138ba88513195c1448702a44b195c1418706a4231fb45f38f5aa36f46dc086504f983e413a8fdcd35105947a62138b00a3a72c041c28ad2a343474c8d044579636109c583410d88ae1bac2eb84dd23d216448b48c77074e049c51e810ca3d312dc1ee916918fa0e442c8834aa3a72c042138b1488af160422b47af83c22bc222bc4db0bae115c01a88590f5e44f43b7914185f21ee289ec61d0c3e48023d7c8590dd613740338845096e1f443b7876d0f462a542f185910baa44dc3d78cbb0306120408f83b89977005c0a347af98fa456c6cf847e88af00d436887e300ce187c30e84570cb2074400c81cd0ede21043d782e088af1f8c3ec83dda3f60c84191808b014f02249004035814e12bc01a43cd87520d2a0abca29079900d601a80a707ba161c8f98499092a115c25286e70daa1ac40ab8dbf231d055e2c392110fb647a2053c457014e19ac3398156814f450429384570dce00d41dd8421094a16042eb85e1217e1bb436a8285087a486c3ea8657197614042e683e707d63e4c053844b0892440c81080172279029e05391d90ffe358c8bf4cbb8e0a0b7c8e98553197602328a0c4570dc2450290cc3251349450622b86e7006a129435885d70bc21b5421e915d230a10848f189d722fe45045bb4a298632489222bc4ad14510f7624c84950b0e1c1c8be8b8f07ba17540ca8456a423113c30e801aa3d317541ed87d8a3632bf41c08ae69c0b0a143834a298976175c90885e114521bac43890bf0b2200d421084a50d62137436c843b086e100417d8e05050a486c15b87d504c20f9c2419137024625fa8c7d15d23d138168ae91b0945312ec9088035217e10ec21c918f0bc2175c21086ef145237dc7029218a3e706548f94a2996d648148ae8a28a44f39d45758b5b15a6450c580518f8976175c85f8035094a1ac43688439087610dc20082ff231e0c64903518fa31e0a1470291a4a31f2d9c8c7915ea44b0c9410152138faa195c9095223965a2bc45838df1157d155630e87770aa93cfe8798f3f151148864da8fdd16a1476e18c91daa43f0a044d2521ba2fa0a1438187070a021e1a90bcbd5081a3372908c43d00690f361ec83cd056d482e2e487010aa61e1a8fbc7e7242947d658c8d7715dd47c6194898918be005a8e6c587239947ae1c28ba8a3bb1f8c48851cd803e140c8f551c58bba01c28c1cd7715d545ee0b6816f069d459e04891f6806b12ec01a512f936a314c5b4907795d635dc58a4cd5961603c4556483b98fa44ba231c46308ca18da41ac31722cd204e4278cd48b8f216c83b4459872a46ca1b6c31d08b100d641d8035032a17248e6836d171e115e2a9801a86db20ec01a85c9239a065485f8e050bc216442eb85cb0b8e149c25286b109ba136c40988350c46115c5058df70aa647ec38280c913ee0a8c1b2836d238a099c8bb48358bc2065441e861d1482005c4b290310c7225dc01188031afd204e0ca8e050dce204c3118457141647ec06480fd18ed204e41a883d0bcd00d641d852709a6129426e84db0b02175c2f185910bc242fc25691f5102600d48bd86ed0daa460c048808f032206348e98f030112032418e9176a30742fc2c0845705be45f478187cd242e0ed465b846b1f5945ee2eb920b0bae178485f858108421ac422b82df22fa3c0c31c87d50c9e485c37783b10022460c8a78e3522f62c446bf8b16a2f738d475c8bab1ea2))) (q (ReplayFast.packedGroup 6 0x49745b34ccd999a209a92ec66d0c9a1f4c18c928f06f63e54037925d24c94a3e8e386b10fda26cc6169265104e10848c7528da17219ac945c67d251307f485f525d8632051492e5287968a49fe2d48b26a1731b9436e91c70d62462c93f87d5231e3bb677690b8a31f05149394eed8c9a192c3ea87cd0c72463c0118979008a25a41bc8c651dd949fe35886dd231619ac93f81430cfa28ac8e5832507d1462e8e3915d23162d9a93fd27f0d6219ac36e90bf1456471c8ae877f05560ac40f9928316cd4a1611a82e100354a0e8c583e10fae0c9c18f823505c24a068858b9d973a023293fc66b0cf9462e2108827086e462a8e5ca2b239607fa673c3a719cd49ee0c8927aa4fb005c7a6527b82da03228e2c5d92389416682c81fea4f314043b18700a22f10dc88b52618872498293bc38f157d49d61fb8810a4e73bbc85f5271914a23d4175526f89fa006a936c14507c54996325864d134949762ea851d1f26491e6b383e705ae0a4290fc5e700e126be4d189af12f226a44b49143870a450a8e5c2b107c9463e325864d008519ae00986d50cd53b8e2ea81432401322e2c3801b0286175224ccb5f15ae2d546458aee814f471c5b540358c6611fa009c66b24ca004c01a88551d1d004e932921f014e17842f18581094a1ac47718013003e125424c85d5028e024430b918e9dc7487c2eb80a70bc200d425286b11dc642fc8e582851761487e370866aa433476c18c82a524b919ae2eb90bf0b0249942938035095a004c90c866b028a3dd4192828121d60f8290cc5d7217e48643ea86571dde05147ba5219a17e0a1470285cd24d5472e2f090bf1f921f5432b8eef028a49127e4ce05050a173428092671dde3f241f2466b8baa499c77783272369029e256866b217e178c29380350026491c37590eb0ce6029c1f183e1028a487a053ca29064a0c9c1e4808d014d19ce87582851b4e080c8e5466ba17e149c01a8673096a004c33591cb85fe43ac15b466b896a42fc2c0852705020a1433591cb1ef519ae90c83270cd549ae87583e4a4d311fc3f98478a4cb12b401a801324ca172c85f92671dde0c9c4d25267864a0a041f45219a43219aa932c0350026172493287d524c61c1a932c5cb07d2498e14290be9fa71f7c7e943c9a1d60f24038526185f211fa7edc9eb1fb535a63f08d68a4bf03c47f2525d9f260f821e4c27d079146a68d48aea8a8b15142a987b8a4b70bd492d4d8d9b1a2092335c66b0fb1369e1928da69f930c9c1e9808b1f9149261929248a4b708741705259896e01c292bd1c7104949565d38fe4a2831dbc42c9140a4a710041f0525196ce2d445758ad3160207844b0524f8a9e154c357524d8502074a925d1c71abd1ebe3d78ad8a4930a341f45247802600d418c85270b2242fc7c98dad23b548ce18c83ff22b546268c48018a2771d8489d51579f2e023430bc70109a61e1a009c5e100261b5400986e70c2d3b8e5b58b6916ca455c77146178bae48cc30b80130dda45dc25b80130dda48cc30b83a918fa28f42c890bf06a207c4922c08b011a022426d52398fa21fc491c82b10695490e2438b10a48308bc1b8523f97ba3b54487523d81723e6a91dc24515da2ba45618aa915ba08443a68383084e34ec2af52398fa21fc41a65163958634f456e46178026178436a80350026185c3ed84a50d6248cc37386ed1a1221547fd837b07520e7442188410c3e187485f85c922c648de5a59235965a48962d58abea2c7458c825d04b15bd458e8b18b5315aa2bb40f08a50a2c732944e58d0d120a458c3bc9225002e386c4bb8a4512d12e4e5c9865ea3670c5c1cb91b30fb2071c51c52338dc2004a30bc7db10a6185a918ce3510210ee60d183b8a45f0c6c18e89a8a45b03fc051522b8f7e200c5638b13162e319457a522986e204541bc500598fa401290ec38d1571485658b824515d903060608042a297452c5ba46db8db620921e4c2f1056d05d6280817487270c5c1c98348878f409c1b742c187920b041e35213900648aa908c6e522d548363b08844983330644fa40138976004a6f4c1611bd127ae0b589eaa41711ec23f83b11b3d482654a8a610c3a21128fbc30f1609390e0798b988b6f16dc3f640138bc2004a05cc0b9008538fe7218b14802716042eb80129417043441bcae10d2f16b455444d38e020b64383410d87020e3455540959622157c57e4013812a043434b86d90026134c41b808f0326063c71f8a0b24161f5480e8c769c7f195c9054837821a025434b86d90026134c25286b11c7e188c04985010e021c1431c87d50cae27dc1478a0b054e16448c8914f1c6a17e41a785cb01923ae463b9147175603f46bf91f7162e2c0c4eb8e408db71b6c3a68b031c822c5a36dcb131c822bfa2aac1eb04cd136e00b90312042006436d910289a7025434b86d9021a134c009861f09b6155425286b1039e20dc3ea90bf0b92030c91291d0a40f00646ba4837812a004c26984db0aaa187c85f88370b92195c8e891b78ef239b2009c10d012a1a5c36c801309ba00d425286b10bc6164485f9207236e0c6c18e8f74a40f46448a7887118ee451c5d591f7136a1fb41bd8381024637b4821818505f6175423d85010562028c13382232247448c57d520583d6074a8fec3b1024547e604787868027043404a86970db2136c26984dd006a) (q (ReplayFast.packedGroup 6 0x45523d1cfb90f46390e39290be8f47175c3d187ff22b11e8e2eb87a31e0a2b323d1c66b0bae1ac43d189d918fe1fb41c5909f17551e8e33580db1f72175c3588e430fda0dec1c587a3213e41923d1d0eb1f261d2c3d087a3104e108423d4e438cd618ec06d8fb90bae1ac44da89bb12fa314c4c58cad20ea462c7c28e4310461a3469e91591d7e441c7938a870bfe29fa793c53b0302020449691570861390e31d89bb131641d44da897d195a318462988271e4e04048b78ff515be2c3c75f8dd50c06390a793c9bb1316462c31d9075136a25f46568b7f217e0a5c8ac8f27150e489e2d78a6a9e4f31e4629910710223c9c3018b971766409490bc5af15593c9e58783f517663c9c5cb4f858bf243ac7c9874b104e34f421082bf063e223c7c24f939f26055e87590bf242e19cc17f81569f273e4c18c9217a17e0a1490b8704a43f005c7aa521b8a621a3290bc5cd07cd48563ff89b5136625f46299107185a3afc8128cb31d4220a28abd0251d412ea68de915708422ea45834561928e15828e2cd65243d18be3b282f9087218bc23f51bd9f260c6415fc3e307c204f48a142bd857e382415e82c5049128d632a8a34a317083c3ac8fd4a2af31f418b84371f420f848a1c28500e1441e62990978e2e028283ac03f007a1a427faca7307163a127e4c2a51fe9311643781af18893ee659385d71dbb16a45a24e5f927212a2721c7571db929361c58a4d0fd9108e87f837281b7178406d41759a7a2d6a06dc6e50846036c0ba8b7516d6390c5978e5f072a475272fc3171dda19c494490749c873f2c58e442381b62ddc0ba8b1d1dda1ac42118b6b0c92390c0fd867d0e52394c0b6883a9c872dd457991ad239229367dc89b4884705d406d8b1d16120c3c35886dd16ea2ddc5b88b6314ce28945518adb070a1fb45d489b5084a108c6298a4d0e9e22945324a4d96c608441c28b1d061e1ac43f689b3174e0d7c4dd898b1752108c2128a25154636ac3498e43165d036e37280da919b17540b18e5281b723340ba8fc916321b741228aef072223347e486dd02ea2c641228aef062e29343248eed0ce2268c83a81fd03ea425c4d484fb00e2036c72f4a4d9f922d9a466c6e51f922c145af86dd16da1d3435881751632157c4ec8d331b56276c6c589d718a634dc5b98a9b14be28748c08ad704222334834868f0c822cac0798873149937f60fd86491bfa19f27e4cfc91dda42e62eb909e808703f4021509f96fe31da83ac3170cfa0d343e6864b0c9a48f2338c6710e523e3a808c6410d192dfe2c08b7e9f9305d436e86e5237e3f247e5c5d702013f2635886e5242a2c4c3a68ac715be0e2c3f689b3185a46f437f85d7161d3ee64818c53200e3f2c6014f9587e20c241e24f0f8c863c3a7b8c38b071e2aa20ccc20f03311bd637a833c9e9b142c0384eed8cde004a1b3d0eb0cd905d60ba836719bb178c729497995e21dfe1c08b0686cf1b740ba86710cd21dfc4bc852b06321d147c98f9505520f841b38581122125e63bf86dd02ea19c433786690dca25e4295874492f30ffc18c82a917aa25e421d84390b0208dc92692808eff05d433786b10cd21b74372877f063e10dc85f8bd588020aa41f0477f8efe45745b5918b238e42fc0378401055e0aa44bc83e124d61f5c1928143173a08d494182e124f919b618f91068ba71144226844f002e1084227845114f240847a68f552286386a2e8c61d20e908f63b687b882eb19ac0ba823d0c9219f42e992170ba2268c5ea864924363f222e8c6490dbe1e845158702847b2dac5b386e50ba219b4326864b0faa1b740ba8bd5081a3374776823d12d605142328eee9ddb471c7768421086e489a776c7d524da3bb27a2c44b089200622e8c6e502ea19ac33e86dd0ba207cc5ea45d18cfa174c515877f03fe0ac44bc89a5145607fc15889790b0e2e742e8843b0872006a4d6c143003125e61938fb88ba707f45ea45d183fe0ac41558a2b07c2472c18f8143250905d633586dd217219244bc85d30ba2268c4d3858902ea47124d1c58724c9174e0ba85d292f319241928f97051a497427d85010e0607cc0388787027a45f492445d38ba6161c2c489a88ba749948e289a88ba342e4324866b251642e432486dd0ba205d60ba85c90c2d174685c86490dba19ac3588979137617444c587bf21321ffc5b0874d0d1e08244d185870b12427c8ab828d0a02174c7b849a38c9249948e29157135a13ec2808325051a49ec0e94979a172192436e86b10fda268c2c3858922ae14042e9901112f1268e36e86b10fda42e4324866b24ca47147a2897903e642fa4bcc9a307161b944b445d1a172192436e866b136630b47a285d10b0e16248ab85010ba625e4808c28d1ee34924381917d0f0d25e62c3858922ae174c28087d70f9e075435889a30116010c4bc80230f0e1d3438188271456108412d83e320223dc22e8c66b0dba42e47a289b3185a192493291c522ae174427d8501051a49ee0f9870300e21e1c8be8c06a38b0c9c0a2918f0baa486c8be84fb0a0201c493d80168ba319ac932808d0116455c4bc80230f0e13ec3a68703104e0a14515842100e24714130816f02d21742932c50309461c042a88616a4bb3e5c14681d30a021c0c16e8786a1732dac8ae86dd21724a3492e8b6722ba17e433691c70d621e241bd896aa4bb) (ReplayFast.packedGroup 6 0x4ab606d8473108620fc16f92ad2563111c81c52ad8b021ddc2a685d51a9e477a8f6c18703220492797c01700323cbc4bb41ed874a07b41a84d21874a47b25efcb5d194a2c4a5bcc4fb17bd11ce2eb8b7916d217445bc84730dde4ab43a5873f0cd646147248bc10d62177c4068303139634cc9368dbb1a421a32956c5d116f21cfc33591851c92036c35892ad088e211c3f1887525514abe12f8348a5534aa43f652ad8ba22de439f866b230a11cc06d86b11c9216042f185df101a34544e5844518fe211c3f687e32553427c5d591e18702448a5bcc5d716f2453a838c445088e40c25bcc0db0ba21bbc23991e116f249b266bc2fb08f12de65bc8779207242fc2ef82fb060636ec1d8804d0346049c23c8591056a0a9c2718bb109a12de642387d10f9a42fc2ef8a2d0a06134483884a50026164438582b32382335c4e58d0d21822de266bc0130e16203466b8803254f16a458550718bbe0c0c8388dbaa3c3111c221907d88ca11ac83e4d21809a3482239c5d1254e1cfc33580910dde036c358858125524ab423988470a9a17542f189890fb111ce39f85d725521f8c93691850e7e392485f847313964782239c2fb0b0202446868c7f0fda2de46dd837b0b262fec026907d01b207541338473173a072415b52ad8122110c232846b0bae41f683e8dbaa553160404980910f9a349c95488472557153482352a99a4e1604234845f23be42fc2ea926f0cb207440e382b6a54f174428080db0eee024c04886ef0b0217542f190bf22e2051c516801d05f61f34423844308ca08e495382b304ce13742c952a78b0219ac2c952a58ede111442252a388a232b404452a18306057465d43b987d64a6423f83b908f54a7e28e85d4936f26dc564838515ed4a7600c910aa533386c1f889649f2b200c7ca524d8c9a0a528bec64922fa1c0c4fb867c98270c9c8e849af8a0249322e8c9af01b621642e8929918262d9c06d88590ede21043e68a409f670c3c1f88fb28ba326bc06d8447088a49f442c85e30ba21f345b392799aca49e294cc8450ec22d9a52ec9b3174e26ec4c589b5070a08441878a5c847f1f8c11f49af8bae26ba94bc019003625da8e8c5cb24e526be4d79286a1b31f8c86c4d159976006c68a51c588a621024d7ce43135d424e1d88480a073005c00d92069f07113c6d0808a9db31f8c81c49af81b61d8442c89af1f0610f494c49afa52e036c42c90930ec24a5476c85d70bc642fc8e286eb0ace26bc2e48a41236e19548e849afa52a333c4228421088a47344d74f83a17e20fc1428f82a53702ec2c95299a17e172c1429298a12701b40379092a5331c0c3ea83e8935f005c4d752979c8619ac2eb8b7f1b7544ee3e8834aa12744ec8498070a52b111c30f8844946b161c51a50938f9a13ec84942bb9316362c3a88fd505761e3a949c06b217d4a4681f83030a8e1c02947cadf071a2ab2946c2d5039208e2945c8071d223aea942c14501193a464038e90a5070ac41568266a4cb038c1a840db8bc2036a926ca2d217d036e06d924c82af3d6485f40db82ae036c8c885d716f2175c0ab80db24ca464291ec0e316fe48f485f5281890e2d1a93dcab70b5a2c9293bc9b904cd34061c08d0083a70a340e95265a4ca49b65a185a9164949969369265169549b62438b4724cb16a492e416582ca059c1a5525d9652121c59640b18162034a0abc157249b175c75c523d9eb2004a90bc20922654856192924ca31f0c941f34f01832a3c02544c01b151146066b287651cd945be875843908fd456620682851c0a1f541f3515796160c2457050f7961e0c2457241578dd6055a7f8c3211fe142e618f843721d60afa7fac1db05813f2e1f991569f730c041d2886f18fa11ea7c9cfd5058a209a7c2c40703ee0c641a443f38e320fcc6e24f27811a141a76cc65724f23b6400c4f058042195487b4ed98eca0a2270ec86f1885335e5878d7715c92ea60f58283056d19ce1d881af0905126632a85031459055e3398b671c86055a0b9c1730c51055e66b867316ce19cc5d481571f962c620abc0db0ce62ea456b8b5515de38742ef8b730ffe2d7c31d8a9b143a43ac0ab89d913ae343462984991d7e3754715805d127212a424588b5060a0c1c15f8437160938762eb914a9b43195c1928da0995b0c9c8c74ba98cd642e23d1c75709861a32339cfb91c86178406d86b10f462b3c5d48ae707161fb44d98c2d1f72175c0808b1116ae177c7c9874b1c12108433990be97531e8c06d85d70cd62dfc70e47a38bc23ee472187a301b63ee435885d717522b445b087ff195a04045748b1307161fb44d98c2d02ad32b65a1866b16fe16bc55b4ba99f7219ac2ef86b10c7632b43e19181100e1ffc5108a9f15b22ea457887af07163d943f689b512fa240c7ad90cb067a0ce428b815b06752ea65bf9277175132b635880db1f72177c3d1866b0bae32b45668ed902022b1c875815713b231fc8af8437063e0afa0abc8250e96055a76ccb7f0b5e2a9a656c6b101b63ee43d185d71e4e32b43f6838b175532b6080878b0bbe26ec4d98c61185a3fd4412874b1f0a055c8248adf22de0e2c4dd898b231618ec83a89b512fa32b46308c53220e3afc7828dd50212228476c889c82af177c0ab4f8582ae2c3a793c66b213d3c1690a92169db323f444a80271db11e8e2ef87a30bae)))) (q (q (ReplayFast.packedGroup 6 0xd0c009834516c246845ae8b1317761fbe1a18fe700250d0e92691a1068a2d8c5898013068629c457443438fde0d141a18b5a97771bb45a78ae915a229a48d9837d15fd29c6376824493cb16043ed88551d1e20fc22284470eee178c00c91f0868b004c3708013068a468437685d722ee41c48d0834500261bb42eb91770fb6279442a922b19c63fec747883f0e7e40cc027866b2201137626e812693cb46841a280130dda175c8bb923f0e1a4acc82588032562413c31d80130fb61ac442a8ffb1a123a3c41f837b08421d2c53883f113ca20545628aa7139634dc6f84a71a09e2b0c56e9163177629c2959c01323420d1437685d7236645da91fc63b0b021ac458b8b2915aa2bb40f0830910aa46cc7fd8d091d1e2c0c55d837b084248fa838d07116d14ac65708ac91f662bda957c37d14d14ab616d8238a5532dbc3a68b76a52f2d4c3a68b58a3f302448fc52938a561d227c7c70d1f650d1600986e100261bb41a24985811202340458d148fdf1bb4009434580263f9c1a24177808e02340bb4345802646841a1873f0cd64a4c2eb8b7f0bbe42fc1d48c7d068a1f443f78349055611ec24181870361025604a8b58868b004c2c091a106861cfc335859301ba177c5bf804f0bae4a4c8c28bc10d6231f47129245028e0c0c27184bf093617546cf91df24d20b8c5b280a7130a1a321a1d1a10b02004c1a1866b096e12b43a482b505663544922831b1c761fc47c74343a342004c2c085d716fe164c02785df217e03741a187cd0fa21fc41a283491f1e0a9c94889a30e0e138c28084d0868b0acc0f889a324890d0e2c0859301ba42fc2eb8e3b248a195471991cd0a06268c1a183450baa0abc6cf847898c70c5c3ef808f088208cc63151a38032468a944c105019149363708012a4871f6c7a14d899b122032917d1af163941c63ed88551d1e20fc3bb9070a4571f6c42a8e8f107e1114223877723a7005c94b51b390aa333a8d7d243162d46863738012a30716ac55a50058fbe401281cc1c1008940161cb8e3b062e46cc3ec8f9b0caa02e2643c9cb1b892f1615582b108fd073e1be8aee8027004c0e78b669027321c2ea45e581e20e0c1af41cf839e036c4098013039e3bb406d8bc50bca2c645b987770ef249f42238ad7217e3bec0ea82b1055607f45778a5106f60e2423c81a315792f1681c81ce8bcb1b940e7c01316ce036c2f2801316aa17445b98b191006073c06d87770ef249f43a586ef23062bbc5af85d116da1c3440689cb1a1a31d40ea8d3302e21ac42ef8835200a2c141828dab1789460e35885d116da1c34401880d16be272c6868c7502e20c240ed8bc58e1a20344e58d33139a2d7c31d8a9b143a2cac79282bb0d1a15ec5cc41cf80262d9c2f081ce96f32de452a448b888a111c93e41cf80262d542e88b6d16e61c3458c88030dde2d7c06d86b1101a073c4e58d0d18ea075424583a5178a2de452a8c7d0a0648bc1a44bc58f9a1f5441f8bc5108d122e2eb8b7316aa2d7c2e88b6d10061c3440689cb1a1a31d457781db03c60c244e68d8b0c761bbc11d8a5f143a1ac45a482bb116a122c595857b10f6003c47c893905d245c6254855d0f2d411639e81f30cf93d562a685069dff1f8c2298846828f024400f84fd028e17522f2c84f0bc937f6573863b15d1004e2f080129b7707dc1c949658aa21534251808c919b024404787828ab7216c66743b990b63bfa009c5d70ab617441dc89650f060b7404790331bfa39240098eed0d62177c18188cd0a0e192c24d8b690b0241144e58c7f23421fb46dd837b0b26138c089836e92cb156c00980910a9a233677685810baa45c42c94839a50611e21dcd14f01b6004c77686490ab61ddc3bc86e50e96174435888cd0fc620bc41c91a1245626d462989e90cfa437494483b9102123363bb877912ca23342c086490e961f646fb91a1245626d462989e90cfa071404480bd0b2523362c088cd0e563bec526c2a5176125963248965002e42fc7aa8efb149a07f470d48cd8a062334782455b8ab62da400990399dda192481c4dfd8dca004a4dbc3a51bf9156e2ad801301b635f477686b10dca26dc42387cd234226d46298eed20723924822d183217d40e62f190bf1ca63bec1528702936f160422384450bc6177c81c8d148ab7004c06d8d7d1dda178c85f855b108a20fc21090390f9a39243729045139634dc76e89b6a08b203438591d31602411433e455b81b6004c77690bf0bc635f435886e50ab6272c63f91a1a13e457a2adc0930ab6211c3e6917d1c92460e406870b0cfa07f483b517d8a0228b22adc42108d2117c81c8e49101a1c2c8e98b010ab641160fe9183209e46bc58950399ca645f26bec7e30886211a2adcefb0cfa493415b40138bae004a239c1af1f59004e8a780db255a1f8c2e892b501b64ab495888390ba21f343f192b308e61ac43bc90390ab61fb49548dbb06f6004c29481a308fa0ad43a4455b81b6174495687cd0fc64acc9588779207205c441c874b0fa211cc37789b5137625f4629823b0d6246841f58d7d17be27bc652855a9afb0e94957847a8ab7362c5888a3f162e29ec5879045057631d43c7878d053a0ba42ad8d7ca563036c2e892ad0f9a1f8c9598473108a111495852b38bbe4ad43bb92b2a56b1ac4724873f230a203433589cb18fe4aa2959c50114a9) (q (ReplayFast.packedGroup 6 0x39c9a1920081cf11146b440c590aa1f6c062861d1e6247c2062c0e7018a4d0c42a87db002e40d47868d2681cf4d0c42a87db0b02039c30e8f31078d039e07380c50bc2175c50193431ff621543ed929d088a334c420804f05a63ef42908fdb1361039e06285d726863fec42a87db0cae195481a89ab011a26542d590f2818b4d0c42a87db0b021f64062801d064a039c00c861d078f4aac41f40e78fb621549a180c5078e16043ec85e1063600745018ffb088a21041698c5f13d6039a1e3d0350032187481b40c58b021f6c42a9343078e1f6406284fd0bc202f45018c5f8fea26c62c085931dda1cfc33544fda06a005c30e8c5e878f4d0c3ed8581078e187404684fd1e62411a1e3c7db0b021f6450193431ff621541e3910b1ca240d400d9021206226c44b491a1876634224d8ca791ff629b400d89b101e20c141c1821106be243c4be91a10dc2474c7978fe719d6386a1e3d34310aa1f6c8d98443073a210471883c699a70ecc42a87db088a334c17a88430902059c72b510b8b024d0c885808b1ff612b47f39114a68b1f6c221839d1d0d4d0e42a861f088e3a3a785c7751e154d0698e849b263d4cfe2c38503208d4cf63ba8708808b011c022808b26461aa43278784a67717540b18146a6730ebc4e95337889e420a99ac523060530764358c1c97e72fcc00c4d638ffe358c41253338a9e154c35252e1a5c20fa2998c2d3059e1a9a997c2d505b21a9a996cae716462bf46f88ab49d833b0443684e91bfe013a995c2850e4a1c0a994c86d1a8533e60a28cf8a64f1a843db53258a021dcc5f84d198a9a152468c529f85020f9a67cd29f19f14c8e02280470d554c86573830715f9429e26590a6a63f1aac81386a4a63b15342a486a492cb153480785d5028a4c544b2531b8a921382963c86d1bfe3b049635319a6062afa98bc64b0c9a022a98ac64b0c9a0232989cdc70e8132c63ff882919623712988c7d10f9a0a2c65a530f86f24c3651383e89faf1ffc7eb530b85660812984c2f122dd334e1d98cd288e70ed423953078c920a147298706a0ff0ed483f53058ffe3332967d2cf16494c0e55b8abb090e2ad2980c67b056619da97fcb09227a2bfa97ec43d108527be65289ee86872d845bb8ad9160e2d5c95484570685418e5748af315e2418c57352fb87521fea925d24b01414be650a8a5715262ed297bca0d149e2a2c5da52f5809a40ac13789b9038242ec1f04d99876621ac6cc4daf876636ba979c2f725e3088c137500f8c9a403a745c3251d15148627484e70a420c0a977c3071a75413682685d4a5db1a345ad52eb8562081a69dcd3b104d05460a888109f333e642ed52e9876a28c2973c0d701f60322951cf830032461c9514d818e663602972c649063207d40e952e38cfa19ac33c52e19dde0a4296fc31f06e140462609010a5bb114442152db860e22d296ccd2711954b5e22892a29f073e0c19381450c254a8e0a19249011e187c951850319153e0e3bc828b1f06195496ac5030e114b4e414882508421d2c6d052d18dc21ff2967d25d164544f689e8b06a59b200c4038b769d07201c1878e82a57740fc95d4e1f8c92387a538c6e710d629c2829c30520a6413a965c3230205444e1cf9112a5931b84480c9010fe94b1e0278fa6920324043fe5035888a40d2962c3b5085d4b0e00f802106514b062928302a4e30bec0fc902a9be715c46f9524790ae1d848fec5710f651c4638881e317f500c635b8030a2ff01348fe5159904245fa0a6c01d02993bae0518eea9d03201474040f78c4e03da14dc1950535176e2ed8dbea153104c8544fa18e5e45624aec6e512b9029e3c580a69a331f9468c440988123e82893c863224e357289fc5ef1879434e1ae80f501e644fa82ac80520a900c6735803094bb1af452e4d7b9cd635ea0bbc04102ed0536869814c9dd738f477550b38fc642ca042c82101090aee35982baa3370274938516d8632491a26dc01b09b52076329916c8537023c14d45db903a176a85bc06f216d42a603590a89fbf1ad47ef4ee786323b9a02fc32b00bd3cbe00d8f2e973b466c5ce518b8d6e462a90cc06f2431462619291889893201462450a78042429a836c86f20d9015e1848056a30301ac8c04f838ef23e0a1dcc61b0771029e34080a6a4831f9492051978e72465a909c309242516f618d85bc9a33194c68c50818c8e4202896c39922593f863f18fe0a16314ac858501d8b0a4072841c7e121053e8618b8fa099ff219c67f4ddd8cae3772952c859254941163269044a33b0e448ce4b898fca2e2286dc31b21b5285e3ef8a16a10f024c8434a1f892a287a444c2b5111140ae1d8902aa57f1c9c78d52bd8e9e2e5a95dc54909d14ae62d58aa8a56f09c413682f504714ad643687fc872707ec1c94d058af634127c8c1f51f214ace3448362a5630ebc3fe528181ae0d2a926c4d313ee1c1a91fc7df0ff53b064368ec0a4571f6c42987f4a3e3004c3fa47a38c76243c4898d3712aa262c4ec85790af61e8c6508d6d173546863ed88550fe944065a58b4116864a045a65071876e1fea6a7c52b19c7148c3de4a7187521ff24f2c41302da44ea009c5e1002520ae6a787ef803e16247aa85d4868b34345fd4343842220aa009c013068a0d0c53887ef13ca2d6a5ddc4211be127963ed85810c921f648d989e494e3) (ReplayFast.packedGroup 6 0x42fc0628581208e4c3c3ec93651bee0ca40e285a50db20bec81591148b4b4a748a34407919a063442341f3876236ca0bbc0c516ce05dc0f984ad096e42fc2c8840723b605140f88d7484fb1f3442141f3818a427c0bbc111018a16940f9817716cd07ce5f784bb0b021f8c6be831f089a1f644b28783195a4c5a0bbc1110b4a2fbc25d90bf0b02164c0bb81f3028a03642ea903f0a92138427186e5009d05de2d284bb0b02164c06581110bbe42fc67c827d0e162c045758381060e174c326864b02ed174e980867d0d620754140cc3b0fd909f62c0811119f2169425d80c526a22fbc2ef90bf05021f4485589ad0d621b948af85d3136a314c40b83eb07c2461c13e8a91803605da140c581022233e42d284bb26a22fbc2ef90bf201e2a440bb874b0f0640cc325827d26021ac4372926b22be17344da89bb1d66314c4c584bf101a1efc97641f3812612ec2c09315173a4c040f98281064a48425f7c4bb0d964a122d2c0c50b4a2d9a4d6c45102863bba2d2c5e10e7e42fc08880c50b021694256866b135a304c5f78c7698271f8c18f844d0fb2210c32c81cd05024d325f7c0c5022217842d2873f0cd626b45bd8bc10b2212b425291850bbe178c2c08b6917de304c723804d22fe44dc95d85d49c8f48848af4c138222160467c8c1297df024c0478bef19f2272c0459353102d26b62c087e1266e2a44530877b0baa26b48d945a5818a169463b4833818a31da2d2c1110b02164c06c88330b4a031408890bf1826391c54887cd173a0a0421e8a910fa2494a723c5510a8e4d8a609c5df022216043c18a91182617547bd904d08a249ba609c5cd0286322c90345a5822220cc22785a50fc635f418f82dd245116962f185df0bc203145bd8bc1230a1cfc5b48bef1396203493f85a497df343463f87ed236219840ea83c89067177c85f85810fc22a443bd8303106611440a185d5209a126c716926b21d6068c08d82a308f120ce99b8bef0032334c2714111818a2d9c08884bb018a427c0628c77106603142f085df022212ec2c0859301b220e498b908d0d621b9489787ed17560e2c73348398c3e1874776801902ed20ce2e585df217e044425d843d24d6474415282a90faa19f2247cb6f15da0fc458b42f1a6962c4a088c0c516ce187c30e9199018a0bc42f0883d0efa2dec0888833095a12dc2478e4923c626d43f6837b18ee004418e831b1ae920ce6748110891f0c648e84111818a0bc43be8b7b17820b4c16c88330bc2461439f861f0c3a409c41e85df0606044425284ad0cd63bcc2478e491071123e2e590bf24ce304a088cb7b0bc246142c0848f18ee478472387ed06f60dbc2c981110901391e72491e4891f172c2ef926a85e3187c30e919905e2172c2ef8581091e007418e80dd0192399472383a7002139963f18453207a46aa247c5e123e2392417880c5230a1cfc85f8e65095a1644335808b063607c4247834d16f60dec8f287ec9ccb0bc4674c0c5213d0bc62f091850e7e18742ef83030b9642fc30f80c50b020bc400e801f002e304c7249113094a16443358ce91c9231dc8a38bab241e399494e520f85de0894026826f04d60dec0ea8b1514a22da2889cc7701b24784732c0fd241d0bc630f861d134a17848c2873f0c3a177c18185c9217e03142c091f11c920bc425284ad0cd6022c2478ce997822dec7d3883998ee451c0268b651afe4d22247c7e126be33a2178cc77230a164c8f087e308a60e6c247808b26ce2f048a38bab1eca3994178839b009a444c111811110714d9e9af9364a3c339248c2914717564a7402684eb0d6247948f087eca53b39d45b28d6f16d147c6227929c9ccb39948f84bdf97be2d829b2c4cb09454d8e27084e3009a1bba9b0caed0d7e2b9a9afc6510ca6022a99dc6d904d125fe99590be92373c0c2c080930a024cec0468705123603744fb897ea6bb07f477d535b828217529acc649260126be3bb850117e226ba9abc84f1ca14d561ca8372a6a70fac8c353518bc22da29a7c64d03e619e29a6c31f1a923a5a5f5c7e317d5461e1928019050e461c1f0534b95d20fc45b049a5803226928ccceed23314d265ab8af11eca2b629a3c1412099407e3b887e12242193c85f917d2106111c80f4a3d8fc2024451e534396de1afc5ab425585f611e412a82b6a61f194432980888cdf19bc3355083888a420a957c85901cd4aae5aa8b7315ae2c6458292af15dd304e2278c130115269677689a4a53b42fc2ef85cb04fa49aa942c6470cee4c0485848878346221a8f8cb4915ca3d9456651b38b0233e4887d10f095a01040238520a21f177c0bb830309961382821c8130a0e413403690429823089435444078632476c20382a507cd28f6423818d209a175424d8e2893a328f4608445593a2443c4238455208e34549378d191e4d443e4e8877b0d36443c68a4ef39de61482885c5810b26177c52080d90caa05da7edc1d1039a4c3a798ca2706f13bb630e861f003526be2c089ae9ad3343463a4d27957216ac59349af8c3a1ddc28089af0baa19549424cd3802e006c0204c918c92423262fc6c11afd27ae3958678936303642c9415781c60ebc0ab83af16fe19ac3fd49ab8b562bda4cacb0b09fb16ac55643c78b024452062c8552686031407384fd0036005c71e8019078e011c4ab44fd8c3a32421e3c855018a))) (q (q (ReplayFast.packedGroup 6 0x3142c085488223187c30e9201022212dc256817701160c6c2c890bf03e24702114c2d507c105de30f861d2402044425684bb018a030c2f0876f011642fc2e582f304f605dc1148e49255e2164222925b0ba22f043da870b04562bbc58c8b5516e62c1456b8fb316bd08ae866915f10ea4d22114c44f24cd05de229822905c105063f1845304520c841bc411982822d9a088c61f0c3a2694061876f018a16042f190bf0b920bcc08885d110b211143da888908f611fc72b81190b2504469af811082834334928412194e63a145374111a6ca2394115808a8187175c08880c50b0205dc25d84b7024209fc144831d26ae141c14a80c306da05049738c7686db005c3bb891b217d030e0bb84bb096e0484144811104fe4d5c14a877901861f341b64295852a1d22144c0c502ee09fc3f78121095a04442c08289078e022485f865706360a0c0f8916b201231da1e3c177024209fc14480c5022212b422a920724f90a2608884ad096e178422a84bb011e1de4045828906361d2415a82b30b220d3a13fc1210222187430f8783063a037400b877904fd0a5615a82b31aa109fe85f85c90cd639b2090c4d5078e04442c0827f024235f42d287770df24d6c00b4121818a05dc26a87ef094a12ec2f08111078e141c1ee801316f604843a587771de60a540268c76852b457c4da89bb12fa314c4c5829517bd048613f85e1018a05dc26a83c718ee044428384b70b02178c06c8071102e1f34423883f088e11942358017024214044094817896e12ec088917d14aa005c2e680fb203a1f44223884684ff031413f8c768187030c85f427f82ee04443bc84b709aa0db43e68d7d01260c0c3f783c70a0e004c00e85e31f4e01c4026827f018608d4157844505c1141e7c185068eff1b0c56a44d5818a31dc062817709761784088861d078e187c00b87791f0612dc25285e300e2172c2e48a4104fe46dc31c87d50c9e1c2c157901d16f60f7407480fd209e1114170820909aa205c8d8865f17c227345d590070efd205e3f689b5136625f45d3865f06be2bf226ad2a7161d0f1e0888783078e11562c089af09a90f1e0628c770b0204440bb84ad102e022422a85e125ae1e0c3f780c5078d0f765b68b5516e61c341ee43c7802612ec5bd84b7094a178c7798071009a0f1c8af89b5137625f4629898b17be20743a58295852a18ec8b1866303c241243d78ca515a92076781870b21822b9c5888d7716ad205e4198177096e178c03880c5097617843c187ef16f612b425281110b02205c0098ef30082013432b801908aa0f1c061915f0e1626d44be8c5317be43048a348179f064a8c79f47efa03e04423c1c0c502ee04442568f750c3e187432b80190ef229021eecb6d15de2c645aa8b7316be0f744a8466b911242d20bbcce902ed174e5ab8ca316c116963f188ca82ef03142c081770a9326c463b4507935e4b5c00b41778b0205dc88a44558fc63daa14acb53162232945ab4257965a2afc5788b07071a497a0bbc17704ae044480f85e10bbe42fc06285810b260a540098c9108aa13560488501208d11565bd801306063e9c2708113009a046c25f84d11f7a008428191cd046628b41b7874b078e457c4dd926d228e262c82043c7a5562db214ac111135e4a8c96b8a9084af044480f85df01263e0c1818013052a007c12b436d888a211a14ac1110126023c7c183c7002616042c984e101b24cfc268425789a213820bbc8330bbe04442c0859301b220e43bc8a410cae442a0a3c6e5120d04462eb80c516ce0a540bb811109aa051c06284d5097604440bb829504ae2dec25b85e11c921f448f189b50fda31dc1bd8010828f095c25d84b70b02178c0a38a61119a20ac82342578b021f8412b83170fb2178c2a44257897612dc2f090830fc21cfc3358591095a16042f185a5207e17345308a9508aa141c42390c5236a13a41b68257046116963f085810baa16940a0930f1c7202222d2c5810baa411c65d8989003a431469082308a9335f43f1858121061dec328869f209a410c1bc818d1975051e2c0883f108e119422f8445088e389468a8147011a196470744d599d20a560628b67052a12ec2528177022203142c085e109aa2f045bd85490fc635f496c88cd14c2411a2a4ce4923c626d43f6918516d246c45c9907689ab178c14a84b7095a05dc0888581210613546be877b1a2a413482191f30282270c4c244d5822203142f090830fc20a5485f85e309761cfc33581771c9212dc25685810b4a15243bd8d15209a47cc0a08843261e26143ec8221039613543554549818a0a5425d85e102ee392408885a50fc21cfc3358581147a211c83e883e852b044414a85df217e05dc1948013260219342f185810c96261494d85d50a0e40fc27043298d96191c9804295818a2d9c0bb81110b020a540098329207e173427085078a92126c8264329822216042ea929b0b0205dc08888130baa031414a85e11c92411c46681831afa16940f99114852b04442c085d30baa40fc06285e121061f840bb8e490e7e177c85f8455052a0ca400f87ef0a0e20fc6be88470a921694234845f22221b646f782b688ab00842838f550a922072194c1110b02174c2ea903f0fc205dc2ef85e31e4e051c32884cb0fb20ca42c98e2d222a443c08d84548ba7160494d85cd02221f840bb85e11c92) (ReplayFast.packedGroup 6 0x16ac65b8a6c8357008c00c801b002e011c02088130fba1fc43ed85210bd6136a08fc78b0046274c0518d0909b6218472892008147204c51840258dce3bda011c9690fae1f3c00c8017003626a4011927d0f4a010405190f31aea16b453685811d2a047c01291030c0e20c4402882513b231fc3f6837b1dd6048c0718e1a823f03840d5811e804b49f400c8017003625a46ba90f30b5a29b402080470b021f5c3e787a5014605242c584e30bd640c40128633023d009600d8019002e032c0718e1b1dd600942db83eb17c64a626fdc56b1c5d25a693e89690032005c00d89a900461e940238041014643cc6ba85ad14da38e470d87ed1c4a06bc4da921f024a047c4be89030736032c0708a791bf60c1c271833d0ad607540f0807123a63bec9004e398036006400b85d701c617ac74a85932062200425d8d6f12ed37ee25284bb1f5625da4b4c0190036005c6fd89691c4b006c00c80170082028c8798d750b5a332c5364dfb86f6006400d80170082028c1c78a6d1efa04924d4d27d0036006400b8d750032006c00b8047008226a46fbc57109c526a64d48a6d0b5a43ca4d4c0190036005c02080a30b2206bc08f47a58032006c00b804700821ac43d29021135238e493e49a98f4a408435880190036005c02380411352008c3598e249353006400d801713521e9481089770d6e380c4b449a98032006c00b80470d6201046fd47a58d62006400d8017008e010471e86a91bee26a43ee87f50f4a1f74358801b002e006402387f50082011442985209bef005c00c801b008e1ac40208df709ce008c35f84bb23a538e635a8e25a3a637ee25d84e69bef006400d8017008e01046ba85710da213a26c6c8050c0e1d346c64def80d60a148164db990ca37ea6d9d09d22ba42fc327875f26551aae85286aa9afb01343ce879f09d619d48154d778fa21f341d290ae9ae315442744c5798ae1fb26a8c4b51a4b222433e4d1d874a3e1268aca8301862a8a67cc5ff0bf62c240618af899d314740384c879d92321a669c9ab155532ee03585f6995b0fac6b14ca58b562ae264ecb770bfa2cf23d2c7a509d130ee2d58ab09827276469b8eb49823386458f4bef9c2201c25efd33119bd2e763ee92fa972742745bb92a910492e261118fe09523201459b4a61864a4a7a24fc49f233d29368b48070948328d468e8498947b1c3c7e749b18e5e35724d7cb0916c608447f249ad83fa01c24d3c1e10d821c3476449a5860e25ec4c18ba711ce30fc7f2824d02160cf24c4c86b190126165a38b43166239346b88b4c92cb217c419c81f081a35723d4c7df1ff20c5c1d187df0f5200740108efd1d52038c1a690391a911ea632d83170746038c51c44e583261882102c26f04da0bec10242558c8e32745c4811d88822fb207dc04d0762241c1809129205638f40d180fb05660a9415891ed04a903ee026810706020ec4894902b044225940d18071040a03ec81c84cb095e13943d48507090606440b5811c8f531ea441940fb8762035407d496580da01bc2b6820509721d0499384e492bb1f543eb84a286db0ec4026836d04dd041e08383b1009a038c09146239666121c59c46218c42030c31148cb8992138a083c107062e0ec407190bd0b26149c690410787623fbc07190bd0346164c08385271195036e06180da92370bd49784907844a0bd413748cb863a3482453d2cf165d21d600f810681f703ec0d18db890730e34186900c9067191c36586769057151c2a98636903b039425d88a71c2207d42c18585134d205e1d48e6090271b8485547ef882a218440f45ef90be207c20ec5ef08391e0e1db8df48eff257464846f98b562b02335cb0d200e2b8a02bcb1900ae2bba30fca4d1e0918763248ee08ba30c4c43945cb8fc234922e4c01b234516c63bc8efe8b4b1b3477045498fc6113442145078346424a26ac76f022111ae1bf815088ab050c82644538c8e1b1c352427f8ea209fa1eec85924190f1e108824e86db40ac0e0823885e71f843b38859107d0b863298a3885270a94148427f842a3f52115c31701fe4d520bbc16716da1dfc5a941679c4e16c456b411996861ae45a3411788f612048758c7d056a059c20f41118fc64712062c6d91821030e2eb80c302221d84062822b0bc642fc6b2885905fe1ed2088c0c30bc203142c0822b0222045c9528859052612ec25684b7023231f40bb85d50bc642fc17f8cd104fe4a848ef847e852b43343f6429399d2045e08880c5018608ac2f08581022e12ec25684b7254a216408c81770baa178c85f82ff19a232ec950827f23e6022424090f9108611fc3e687d105260ac48b583b118ed0a264878fe482ef21645308a950ace33443d982ff0e8d04660618859254a160421e884524121db4771411782220314061822b0b02045c0bb8859199e0a243b3876d0bc642fc2ef82ff1a2a111c42187cd260231dc0d1848108fe0ec41f581188513030c42c8581252a178c85f85df05fe334468a427fa68e34520bbc11702220314061822b10b210f40bb884510861db43e890bf080226b48c3801b19a6011c27341778186160467c81450baa159c98d411781864a94088c1770186187430f8111002e1dbc062822b0b02178c85f85cb0b220bcc42c84450f6a210444487d108fe11ec06481171cad09ee026826a84571b442e841778222)) (q (ReplayFast.packedGroup 6 0x3eca30cc7e3088615cc1dc88410c320b4c00b41bb8c8625540dd8690940f193c50346ab8d561a924f2ce051bde153450f47ef90c210543f78ddb0e5e27927d9c619002d17be2de88890bdd3eae7b985ba9f3312cc038431d8c9a07fa18dc31b063a0222666c61919993e1674788411f072334762c5530c41388e324871f1d89352e23e848305a202924f2c16d075227947f48e22999b186c00b4327864e022217bc2270da6353465381911bbe43ec32982270da61aa4863801705ee4bcc99d84d926161eda489c39f22191e6e43489008f33287c2a687028f1b1d8c3b28016894f1acc3a7921b0f1909ae1be8ccc830f21dc2538bb2812b1c7c390870b0e961d9437987630ebe1e643cd879f0f3a1d8400b818d030e2224220809516ae2d841358af1160e2d845ab81870842120c1bd8ccd15b2244c1d98b72922710845ab8b61160e2bc41bd8ccd15b20ec49118b6116ae1ad4487891312fa262c86085d3094a12fc2704ccd860e33ac6a58bc284d718ec5838b77177a2c6c6218ad90d6e34f44c584830752244c1358b72977b0c641f340958ec21d7c38f87650ec6005c4448441030e1e7c3cd874b0e1610846668b5916c62c2431d848306f63e0c58e830f012a310c56d86b71779025658e8b0916c62d642108af31f662b6c1d98e35012a401a7c1c7650ec639b2666c7ff0e961c2c2108ccc9efb15dc59640959396271463f8c2d104e02545ba8b630d6a47227bdc7030a9a1c1a7bac39918d13d8629385929e6b112479a4c37876a30e21d6c6ed075a2bcc43089008fef2b043fb8b4c875b1bb41d687fd075a217c42e89d3186e285c5b187d11036052a20ec41d0b793d6699a8fa69eab1d345ed4f3fa1d621847cc4f2f8bfa3582793c3e317aa058c0384f05a2ba495a5c9cb9316c13bfe0b281b09883161c6204efb851a463a214c7590852209a45cc8b91b613b4e3208ed29ddb111c775c445002d3b9e2c2858301121f4c0a3c4bb028d01160f5804524093b8e26584ad09c134be6978aba9c7316142c1808903ea3d825e4c2b30401255e32787711792255a690cd211665147e327851f211238e2770cb59168217f45994eb383263eb2751c7d106913a5621d83e09d131dcc3ba801685af423c16b8e6d8876005a732c1911f59395e12f84829c931a9c1bb87849c8f2b041c38b089c7b2c0c1c38aba9a431afc59c4117822e2936295850890771f9487f90f48a130e947308c7d1499045e3ea87d106360c7436c9323095a1b643e8831d06361f5499187d71a42142436c883b1b061cfc18087d1063a0c6c3ea93230fae0e9463e84cb26ca1a949a0879b022d142636c883b0fa20c7418d87d526461f5c1d28cf1095a360c295874305661d0c17d8269044a132c9b286a5263a1e140618508822f120c0c38116907720ec18d87d10fae03743279323095a132c9b28e398de21a92690c51f26c920ee32786d91a421f447858e390a5620ea690c3a511120d2a41dc3a51eb220ec69087490ebe3a2271cc3a51eb22f626c8cd911d7138be3af864f0e461edc28c87009b2321bc6c882fd21453646369875f1b21372e875843b08fd257e6e5895e8ed71dac3b480169c4b2b745618e750422351270dc867187a11f25c1c64f0ed221643f085cb1fda152c9278b83173d288e3278a229b83201c4048b2f1b7b030c58f4da596e6358c5ba4d758d822b62073c85b01cd31ae15180a4808301340204c0f8dba42325f1c1db0012005419c815b1d452f2678c8708951300ec01e8fe5147529e641282c9105129b61d88c6a93631b9465549a98fb60ee4429903512ef005c30c903692d33a4456e4833906617c439d492f96122f6c57b490987524ad2451d2b101c648e485148918dc2028c25d88131e1a3ddc31884ea86b3192439386770a4e0d62418cb0315fa1acc57f47a5957636f456a45c98fc621022dec5f11bb5127e2b887bc82973f9c0a583a90f9e30e20ebc3a91871052e77e86810296039424f80910362075a24fc68102962f6403780dd1dfa0c0c2de808907520d248b482b3009e207c7d3849f1c5916f677e80210b7a134402785218b22138a0ebc08b22ce024c5ec83a9069245a486e847882973bf4045834b069e17842c98f7717b217d425690b703e21fcc0448ef30122052c944408d8df22d32045c861011a1784045408d8816207c2958521063200740468ddb00e23b9c05d90b6811b01ac0b681d68117102c40f831917920aa45ec4089811a022c04480168b170c642058dc11b4914ee616891f13c1148618c840b103e303c39d873d02c645ec0fa916c89b71c346d8433b867a0ce40ad82a1067509ae1c28211202506ae65987570a761a4a0ccc7c90f8a1af469e882323d5047e4d98ba704220e144dd898b0d7a1a3c3e3835f06b605f432086931326318407880f3173221cc4488198808f26c44194045854609aa020c5710dd613a201bc3010dd6364a011c8a312110066221836e802f005c53680370b924b140114017806e172400b80190036008c8798047008216ac0128a88806f1e2c01180190036005c0238041023e06ac01b87f309ce148450984bb10a6011426d40378f16047c0d580230036006400b8f0d178e350c4bb921f2042162c81892451e5e008c00d8019002e24bc01b8fe7073a386c53c8fb317e9162e011878b023e06ac87985eb1512) (ReplayFast.packedGroup 6 0x1cc439c8ce0a0ef3c0483b847e976b441c7ef8bb4a21b09dc0df42558d9a09547e1510b81864652881cf210cc2197c0ed81869e6b194432980b89bcb21246f24f0f82921f624d2c38313493a4e3e38f0e894f18ec25349a38186268a042c7e90109101e0c784068eb71dc43ad4967861e259a214c807085136ce6d98c208e231acc388427f8d6609fa447c88f064d34ae18f8f3497431dc4695458597420372191c0c31d2505262c1832281bb0c840a4408981ba022209dc13b011104fe09f808881ab035404440d981b2022206bc0d7011105160a28088817b02f404440c7818e022205fc0bf01110c8e2c28088817702ec044414986460222054c0a90111007e00f8148803b00740a44103803a040a87fc9b518a647fa87dcb8b0fda1af456a50f38b5a2afa86ec727217a2dcc86e914e8b63024c04786210b6143762f68e52a193216c7d9ced91f652e360268b8c972732745c950c5864e330a85ecf4d21331b8c648cee7192140e65718245161940765ed8ac8a03703f455d4f4d8dc2204c25d8c9125d2013c24e4f0ba5ba005a782c02109a13a3e42a87db206a20fc42187772039398e370922a92ef1f6c4298e1708a2113c4bb4e1790a61f6c74788410ef23332707ce0f1c660222085cd3711c60e0c126810b06bd123e241848f08f9255e78589569b6b3aac1728db498434b3471a8b1a864f0c941934957802e1dcc610458b82da2f642f080dd054a162a167c7e306e20b3c7d947a58a5611f423d8169055e01c2102c6270bf608148a8475b8c9e28b44ab44f18f9a1f541ba81cd1f35123e16890dc84a72dbc4009099040b030c59c41b381c6116207ec4c7076a13c459c80c30b02028c6ed81b316061f7c64a8a17187245dc18f88ef01fa385c5b241b389e22ce406184c70bc6398c1da80a316a6376c5768b5d0c7616045b88109152e296c50c8353060e1d6c629890312aa3b5c56a87a50dda3fe443087d116522dbc6ea85790af6347c78281b3212e22720d9c04d15da042452d8a19117621ec06981b3067e081495b92ad091e094c97a4f0583aa076c815887b05f63d3444e4ed7860e18ec1be86b71dad1d6e2788b391bb62bb418380c30bc61d6c731cb71100e42645488b170e5a36fa6edc3b5217e055c071841122751d6e4eb8353076a131c2788b3901462d4c0618b7116ba042454b8a5b06561d6c56a87a51c0201343768ff91e0a21845a3915122b22ca45b786ff0db610843a592d3262208e4102475b93ae261c48788e104220df435b87a9231606ac0bf8e6289e30ed42638b5d0212296c2788b030eb60c1c6848b71100a376c3d292d10ffa0df45a986b1165218ec0f085770f96255478a8c3f21923b0a6edc3b51bb6028c5a94ddb90c22dbc3ad83b50212131c5ae84f1160634245b88805060e2a5c52d8a190c76376c56a837d03c232bc1fb83f91d86314c48189551c562f8c81c4ec38d6e0844470890f130e275c124817f231606ac8cd4ddb898e2d7431d865b10c22dbc4368b47076a13c4581875b1a122dc42fe8805060e0cac3768ff90fa22ca42bb8e8112aa22d4741842113ae258c91792f508e227823d4c21106fa1adc761475b876a028c1da8d0916e213c458184c716ba2bb40838b530c762d943f78b6f1bb648bc18c83ff215216e43ad8fc925021ea26edc30f084e3a0459447a987fe2ef474a81488eb7038c1a644f1a0362d4c7fd84f10f522bb2278d01b098e285c19583b50fbe30e45b7880116e22ca42bb860709e245d421b831f06e203f45b28e33011207249698f2713ad03f600e80fd1f3510363ad840d17b11d6e2fa8dda80f701ec03e875a9e2b0c1c0f08f14a16f1b543fe4caf995e0ce285ac3a313a53c1637683b321264ad42f093510186229c880918515223c1440650af8b564132782c9c5185a2dac2ff8f0499f32bec67c8af68b1316042c485d5236a44522c4c589003e02449a350a590be350a548ca91018617848ae4a919522427e7228b6895232a448108f3f9b7e10f42958f3e9e3f2f6439e8f1e95232a445b5483390be20ca16dc2db046d424e1d98df4a10736640804f5f884e3d7a83ec2ff054e3c0283bc2df002d413698c8ac0a08f1ddc3bc8016a08704e41f4504190aa305a718c37306e238c400e82329d0f005c07f84411d0d38de0c98e3688db1b9c236503f95ee15dc57c503d965e15dc59f50399dbe2272064c0c9011140de223847ea0632c741848af2a0432c544048b3688db11b480fc73917b121763ee8ae9060e3782236c85d103e407c6a7885d08da1ff280fc85d187a207a7f5cb250c0e2cd24acc95916653da63ed88551fd5102e18c840b1ed20f9c05d815f0b1540762238016a01b06bc43784829b031b746c0462d862e110c3f183710c5a333487c8233038217a441a462da54a18b47e744d589aa3eca793c80118a624c440885bf07d604a41f24e678a56222479345c98b92399a7f4cec510811726561838d154e39d41bd81af0b9221bc42d8fe915b609145638fa31fc310048514fa3863e11e47d182a307c13e8e18f80a5059a0f822e4caa7035e2b0c7f08fe9090211f47f482ad014a3e2c7d1900d0b922b6a806cfe9048a2b1c18f837126222b4a7f4c443086e2b6c1228ac69fc32a9c0d78fcf21460bfc24184811112110400b85690a8a18da7e7c2f922553ece3f18ccf0772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45843304977908220fc2278ccc80c3018470b8b5092b7069c00b406181862ccc4bb924315ce214c210843d088a110c223904f199a2bf400b8e8f00c220ac3bd8ee3035e2f0455a8b2306fe3ec2030cffd088a3334747843d0216110c21080c3166625dc9218ae700c22d5c8c283f117ee20544ad932c9ffb11142238017199a15a42318d0892ef2a44404897722153b8e0618b330aee2c8a74cc31f261a42ca68cc821020123be327831f11de365c0a48f97051a34647a280172272270a6b5cd6b17b538868d38b00997f3d9c2c94c1d872a340a24fc49f15d6202c11e8b671c423ff437392c51312307455c87cf1c062c9c5808ad3197e03c41088fe5121e3b5c5a8449f847a2d9c1d4842f1c41067e405849f16d6388411e8b6715223ff40cf8bc10f163a645a28b51192a1c645808e0314ae2b4c65f85cf1dbb0c1c0f08ec312aa15d476b4e99893e480c5b5449f847a127c5b3488181b2048a11ecb271dba3884385823d0ae24654440423d90162204061909f1c4221bc0cf870b0ae23a6450a8cbf0fda26d462991b5254a21bc11e80171a46466250ac86f060241ca440ce2110de3ff40cf8bc10e16202c5b5914d1dc62b4c65f90cd0fda26d44dd89b318a6262c61690751e0e15c485185e70e961e24413868f1a7a42d41078a1500a2220466350b58fd21c2c0c0860d104e2cdc3a580db0f6528560cf8bc11ffa41d450a91b6a0e715c48394ee39c4215c47714ffd833e2d6a771ce21060221bc3859072981b179c85146cf802e08f62b4823c8b9f29c4575449f940638820cfcc0d033e2d9c71086cf1ff90e8642b8d2d199a20fa0cfd2871c420e84385886f033e0c0424f419f9016067c58085cf1dc638843b38b6b229a42d45698cbf11562d4285ac1a71c4221bc3a589b3185a157c4128b150bf218dc3d3c1a710de1e9c2b78dca9dc70e84710870b24fe2d1443791fc8b9f388438583a10b9e4a1a68bc14317452fce2bb8b2687431b44710419f9c421c2c3688b27033e02441d085cf1a2d0e86710819f0ace13341d086d1216a43a20cfcbf3164e0e8471086d10fca474432884cb1c524c7c3b38ee3033e42dc5a2810102160c7c22583730746329285bc025216e013a771cb2716ce16a45a28e210da215c477144d989b22ae28e8cc0d073603745f987e5087e0dca85bc869074642da68bcb450b522d9a606cb27157247447108ab9164e30342d68b6697e72c9c71086d11a2e13342658bf3157216b45b38c0d1def47445934bf38fca03fc5f980429a2f0e8468b80ff009e2ae45938e210da23bdc8e8c5ab1689345e71086d11a2e0e843f2876b0d5238a41178043002e013c8e6c56709d10e865938e210e1603141d08b67073e47262d68ab889b316b459340c5844e431c2c286d11a9a329c0c880170ed60b4497980c509b21eda11ec859047934e669c88de9d331ac474c90cca38b040408551b585fe428a2e7c86f0ed6173c3b5801705f21ed28d9c76b0f6d32fe593837b236632fc8da8b6715a60e1458083170b52340c20890a3168946de5a8871915262ed45ad51b5a3664b148c24cbfa30a2b4c575838b16ce21ac1bd837d197e2c0221fc43f0882005a211c317084546ce8d98b0115722b4c1c78b67234e46128d9cad307062ae28d1c86f18fa11f423d81ad05fe01c28d0cccd1089467e36885670f65379e42c8767087a379a83fd07f0316007283fc0c10316007a5eacb610ffe2ba485e85d725263fac5928de10f9a1f3c47787d100d60ad41548bd507ce3a542109137003e007441480bb13b241fc69b8df1156d3a7e3e68e9e99ef216c67b5199834e40da8cad1411999463e39a8d86947b2e5451e81e30ccd3c1e65987571e0d461e6ef8370a2f71b6406d516d8d9a036a8b4c1db0cc544ee1c0830702fd444e31d897d18a6255463a904b8662203a536c1af10de29b2824c5f90c6d3ce64298d4293fb0e7495a441d90be107227ecee72119042e88984fd0fba042c6d7904b09fa1f7408586c918a245a489d804f0d9212ec27384eb099a0c72085c4fd0fba042c4c48b16821713f48498b1122762b1c824916d15ea413c3609169155a44ec56f838916361c3487784fd0fba27f453d8a3f101a32bc4e583f707f2343448286670cc20cf431c80cd02163d2c1048b950a2636243a58f38a2db13f48b5c39d13a545a626384fca2770ea489d515f8e964c1289dc9d309f944be0c88102a25738ec044504b9a0e13f2786c1c103fd31b63078c6c99ab1aec5e187c71a7913f627e90bd1629265632486e119550c7625d92c1060632ac33f806f063922164098f0c8f47192c04444fd8f46468427e47a389fa1f6c5888b13158e22145878853132a17ac58d8c951e862bd456f87a3209526567fd84fc910b13f47fd89948f470df41088cd51fca243c64087cf1dad13f64428e03158e221427e8b0f22562c745888b1310d21b9c3fe837b0ae22bd410886b7161611b487789fd14f64b14760890919aa12fc56f904f0f463f9227ec88516164b1427e512ba34e2216589922f22262c6a095c12b1109444e43091129ff31f6c7fc46898f8e1a241af4bc78fb6214c5e35129835e0e6c240510ba1de00cc810d10b204143be58d8c2101863832654c30110b2110c654911519820614877511588860e6423d51139ca22c52888c3010ae21bac3de910f8e42) (q (ReplayFast.packedGroup 6 0x2a5c3f689bb1b1631843cb8121058e1c340ea8a9f082a0d3c85bc5ad01c629aa85ac64f0d5e43f41ba50a78c9e1a6c116822f01ae005c27f8700a133209c41281812132429c5cb8a8317b629fa853ca4717b6290a84cc60f0c162c7a845cf8105d141d61d88deca0a73d3c1c588c69f3f0c5c7cf503d80623ae2806c31b0a1108364c9820d194214f4262496b834e18cc3c6917891870e9c80645d1874a25aa1d6c64919ba35a465541b98dca42aa018c0311c0200c45a681b90f06230a0dccb6b006206e484c8b58837300c41d6905316e22d8c359863b006228945338b770e1a1be459f903d213a39c409588b91e4a35fc2448e770372285c49985d1161141ce17d8070a0a7380c018505190de15c436e84bb0f7a0bfc84550338a82287a802c88914290436195838b0b920e0457d8a6d02193ff6180886f22513ebe42d90351f5d3fae42d87e10ee20f127d7c85b078a0ee47d3c777002d355631d8b22878b210441f8445199909ce382870104e61f346aa83c49f4b2fcc4aa4f8f90824d143bb84e49f1721b44424c1386fe304c7204f398c9e260a785c3eb18ad1fde2eb8f0b0df3030c37c80310fee1e0c2eb90bf1e720bec0188f898dda01341b680931eb11fde06185d70fed1be62eb86f89eef12b47ec85928df3030c5a68b2f258a1be279cc0c3142e00c278bc2a5028a0c9c1f34f0b81863ae25dbc143176d3bf61f782c093471954281936513450d86632821106be0d841878cc49def0c5c8b24ee19f2e07fa71acc270f2d35a636580da9a23192466e92e299131f94920922d06e5321606c859298bf10fc4ff4c4f8042195c7754c4b856205ac0384bf783f242fa277c63d026604b479084ef172d256645389591fd6181c480c487167920768808ee1103a17f464e84871669207659c85fd168d17be32485ee8f3315ac25c84ea8bdf19e451586770f321c1a046c649257e1c9c9268677143e12e4257809313ee3baa018c5ef0062379401886e112022bcc25d80a3103a3ddc3a084eb189e15b44d6403196d600c447f8b76806300c4579890116d62dc40468b6315b62d640f0870d18ea04ac5f08b3f139a401c0858a9d22a52406373886b12012dfe3ef8c36825704ac26d49fd864e1f62046c6d50fba349c0464031806217bc99c87f68fdf0c5c853831a8ea30ebc85f80e31896340a095cd69139500c65ac8b630c762b6c04692c516e22dac3f78b7716fe32246428305006208241088b090fbe3aa46a48efc806317bc5ac8b630c7602349628b6b0fde2ddc5b8870d16fe322464287c9123e2ffc5978adb0d6e2a8c53386911faa130c260875117ee2c244fe8b3f1ce2136c45c85bf18be272c28780b31a1a13cc018812b12892fde31d8b77258a2dc43868bf6991348cc71a4c859166376c81e4bf796ee2cbc2cb9233021630848284b7f8e1a2d8c4bd89c512a236c42528b7f167d023659785ef011927f62c0900516d507f607181fc914708441be81e11dae3c5a3cdc1a71b9517be436932916c62b6c5fb8b590c762dac3cd8af319122c2410885ef190a24240858c21061e228c5608d11121e25542eb903c921332143e88da307fe3f241e68bbd1d2a175c72d418d831a00723cdc79b0dce2dac0198c9516122dc45fb8b5926522d8c56d8b771f1e3ce23cdd32916c624244fe879b15e52fde370886d25922fda3cdc6811dee0eec785879b1e732ddc19591d910da4b22785ca2916d53bde77b8b7700662daa77bc10b16122b6c1958ef725922d647c78b710f371b9c3cd4ef790da0402775c7030e0e15342824ee39ad61e52225c3e10896112400b4e639a863e9a70bc093011e18926f2c81325d20c7605183a90766013c18e4bf792122bca5e3cbf7178e2dac42a8d429aa302241a54d11965e17945844bf796ca2f1c5fb8ffb15722f1c5b28bf700c23bda5e3d1c70fba2f1c6888d27876a1fea688cd27168a471c3ee8bc718a133b65f98b36978f2f1c36a91c6978f2f1c5b587db00c22d1459385ab186e2ae261fcdf1196e2ae2601c57706fe0c1c7d84bf7814e2d8a5e3cb650dc2461436a8b69238e2dac36a8b5b0dda2b4c3708b5101862cdc26d89cb1a1a33ac7f38aea953b177c85c4a8da5522d82514c85f008d1b263648a8c93071d7c38142ad887e005c66b82232505044636c8cec814b110c1cd81af225211f415680a51f1604420fec77d03fa2a742c9834b096a0c6a3bec34d0efa0d42429cf551a6a327a18ec4bb0dc213ac2738543063920f63ee8fae8f4720143a9860b0f111df63ea8d510635186e5ec841b0bea2f6439d81fd0c360d3c3ea831b096a19f230dcbd903fa17d439d85910cfa41143d14463a2422baa1e4cccd1e1501167d2822100890aa615483e480c3398c03042d38ea24af2030c5eb00c2118c666877d10a61f6c5fb8dff1e861de416c82d305ba1dbc41e861b01861cfc1e4905313050f265e387d7064e28a41e4806d035a45ba1e4cfd9079212ac2c94bc787c20fa4201801f003a26a60638d1088c7018442987db1d1e1fe46408d4308c6210a4c1ce17164d118e23185652065018692188530fb601846f28f891caa3baa030c9a9178e48ac37388530fb61fe41bd86b11e7225dc0858061178246145698aeb03c219844c18c3f18062da270bca91178e48ac37386b100c2030c5758b37230a2f042bb88b312f6) (ReplayFast.packedGroup 6 0x1cc03a805300ee014402a81c51db6126c54f846d152e1d3435d8ead133630b44cf8d331a1a08ec31d8c9f1a7a082453b851f14e609146758a7b0e1636fa28fc08b1fa629ec2108807104d133e53f80611546126c54f81c50bc22a0c039807500a601dc02880551db611b454b874d0d76027404f8ee2893701cc03a805300ee014402a81c51db6126c54b86bb099e29cc53f851f00c22a8c24388911515147e54b807300ea014c03b805100aa3b6c543851f1a2a121c2dacde51515147e04e809b013e17ec4b9870b0e1a2a4c4ca8a8a8a37093c1088a76899f126c54b84cf15161b84039807500a601dc0288055038a3b6c35d851b03aa147c4cf88e3078e3cf453b451f952e027404f87970f2a1c2c78d8bc68a37126c54b84cf15161b84195807300ea014c03b805100aa071476d86bb0476027404f851b11c6267c3cb87950e162f1c3a68aa3018617ba28dc3c7058e29dc1bd923e899f01cc03a805300ee014402a81c51db61aec04e809f03c21c3463a8ed10f2d126e538849a878f01cc03a805300ee014402a81c51db6027404c837d078d126e539886b00e601d4029807700a201540e28edb234e29dc1be8211258a26245358a7f0f9e03c47f28885121e3b5c97b41c580ee01d4039805500a2014c0e292f886ef0e2c1c28a73062e29da1acc5af0bd62a1a0e2c23b0b6a07145ce8a9b21fa2a6c3f78a7f0b5a29ac118c3a71a06080e2f48c7c838b0d6454f809d00ee01d4039805500a2027c0298203152e071497b870d0d821e5c1ac8a9f14e6080c54b805300aa01cc03a807700a2071497b81e10c362a6c3ee86c10b6a193c04e8099133e26744718f4f1d0a092c53d837b06fa082453b8377087e4b7a0e2c1c50b6a193c28d8231099e19e424d82a71ca61a9c2018f188a37080c54b81c514e616d4327809d013e1f7433c8a9b0e160e2c3628e35149108c611884cf84062a5c0e28359153e16d4327809d013e133c33c874b0e163374541879321c22672267c1c50b6a193c33c8cdd0a3e1c22118c5b50c9e126c11886a6893707142da864f1bd508c632785b5265e071411d81c90462126c142866d099e1dcc37990270cfe04fc09c8f98899f193c352851b1ca604ec09c84cf002d146e33f87010926146c0a29088893707244f5828e840707141018ef91515080e24d820314e608ec32d86750fba2a6c361838b0d92308c09046758b6a193c11d8a23265e07241188359153e16d451182090cea23847a78a7b063e31844dd864f086e19b43648a9b107a0e744358c690f2337a483f449b84060714539807700ea01cc02a805100a63be497b82a707d616d4327823b0936288c9978f19039208c43c88fed15451e462da8359153e0fac24d8a23041219d463089bb11c2314c3648a9b1b8a1c2c47746c9871622aa24dc1e10f21080e3af8a7306b22a7c2da864f00ee01d4039805500a2014c35492f703c2126c10183eb0d9219d41048a230f231f743f28a9b14ee1b0c4b046c991c23d3c53d8403177d126e029805500e601d403b80510b6a1aa497b8359153e1f446a08a23173e126c10483270cea29ec7a788e08407014c02a807300ea01dc02885b50d524bdc3af8a7306b22a7c3278203041219d447089311e9e29ec1f38b9f025213b43818d650d9204f43f08a83213a2a8c53f85770c0e1712364cd65027a147a33ac1e1013a0264123838b07122a6c9628a6a8407014c02a807300ea01dc02885b50d524bdc3af8359153e193c11d8a230fba1f843f2870315362a8c73a870b0d861ffc6ad41c594e6193c11d807700ea01cc02a805100a60754515867525ee080c10392eb038a070415986c913062a5a364c359153e16d4327809d013e1c34360861b15361f7435383770e961dd43c88017133a3d3c74a8a7a8d531c7c79c4675847628ac53985b50cea1aa470f8a968d5329cc11d8a2b0cea07541ac8a9f0b6a193c04e809f0c362a6c3ee8ecf0d923b340e2870b0d4e0ddc3a587710eea00c400b8793133a314c7a78dc514f60fac74a467583aa19d479c8a970c362a6c3ee864f0476429c3fb8bb10b0227f435450a78c9e1c0c3838773143d1aa61228a7a8c370e2c36290a714910d662da86a915164afc1ac81d510c2219454d8a970d8a186c539838b0fda429e61182c68d531aa447f8a9a8d531aa41c78385071629ac53b8a7301c646725e7c51d0e0d1aa65e78a970d8216d4327809d0132027c3f689bb1b1631843cb8ead049e1c2c3a582090e021aa428e85e121112f3e2da88650c9e1d7c39087010f66146461e8db88b6b42dc2da8bcf06f642e4365864f04760e3c1c2838b14d629dc5398415233a42a418b83490e5a34fc7e490a7216a1a6481645b58b6a42dc87ecba5150d16d654f8bcf00a60154039807500ee014436592f70b6a2a6c1c78385071629ac53b8a7321fa1c3488550fd9fd62a8c3ff86b1013a027c87e89cd1b161e5c885c6d1152d43f618b880f07d630722dacbcf06f642e42da4bcf979e42de36a8a9a979f42dc4dd8c61179d42de029805500e601d403b80510d9622ac97b4bcf8d9642e4358823b02420b1c0ea90b721fa0d345e783a714d616b413150fd8fae0c6c874c4ad0b2542de35886cb0476048485b8a7ea173014c02a807300ea01dc02886cb25ee1ac411d809d013e1f443ee87e5153629dc53f83850da2))) (q (ReplayFast.packedGroup 6 0xc0439b8ce284e7044453b830f0496027404f86b9171626d44dd89191b161e5c756870b0e961d345518d1515262024139462d813229bc04e809f0c5a2a8c427881f0e161c8c4dd8d8b107a2a5c35c8796907b213c375830113ce3344776847e8e47092c5c587ed152e1ad43988a8a8c5b044453b824b100e109c618862c8b671b940fd83490faa260418d43bf80ee01d4039805500a2014c1df85b31db61c8c5518d150fdf29ec4048a7f0aee030c0888a77061e092c04c8a6f0fde1fb44da8955152618ec54586e51aee02345398f4f153d1fbe35886b521562a2a391c3bf14f601cc03a805300ee014402a85b31db60264537811114ee133c54b86eb0fa2092c03b807500e60154028805303724bdc35a87ed136a26cc1808cf1185a2a7c7a7855f14e61d2c54985090e46363a357c04d076206bc6ce8fad0322428c17d85068d4b1d2c01b45b3813229bc36c811114ee0efc53d87e11546109c53f85ad0b661abc53543bf877e108404c8a6f0d4a1f845518a7f0b5a29ac36c85b30d5f2a5c86380fa8d4b0efc08887e9087a1f9a33ac09914de0c042d78a6b0c2b0ec481444cf8496027404f84ce8b67092c04c8a6f013a01dc03a807300aa014404f80530b522a1c0dc92f7170e1afc4dd89b31b1630b43cb80650e1a16ca2f7c4050fa2399c40f44cf8e9a1ae46148b8a877f43f43e885e921d60f8c53f8111013229bc2d691371b3a29aa1b5c3e306b304ec03842c787620efa0b6c1af07321b940268ded24e21e640b68070822329fc088809914de2e942d68a8714d61b9493890a282230b1c87e84cf0fae03741ac809914de04441b58d9c8223044453f4359895a38447bb411181ba1f5c04c8a6f0732133c53985ad14d606bc7fe804d095a37b454b8e11214617a40888cd6858f014c02a807300ea01dc02892f7174a2a1c1638359152e17bc2f58a9e86b302645378ffd0a350b1e029805500e601d403b805125ee2e9454384cf14e6092c2108437088610fc53d8aa3100e0b1c76d86b50c7630c454b88c70ad23d3c7488a9f06b2185453f857715050d6689a835914d50b1e21f84cf04960264537809d013e089c33a8a97058e1fb44dd8d8b1d5a1e5c3a5870b1526193c4af467587320bda2f7c24b013a027c1638b870e1a38d22aac64f25f1133e267851b8bde29aa267c317013229bc53f85a9055a2a1a125c24b21f9126e3b4883a833f1ffc4378301136a26cc6298c2d104e20942108cc1234611ec0d383eb0f1a37140cf86df19050dde32782270fca1abc0178fc31fe23fdc06e42c7813229bc35f86b915162a3c12ac58504a90ab680481f783ee428a125ca7f06f6026453785ad14d6041c02681af1b3a29cc093838101c229dc07f824b058e428c156856511950b1e05c821f058e17a403842c785f61552125c4b7095a01c405c81c585f6087c2aa4111813229bc03b807500e601540288053187a43ac0388c4b153e29ec17d92831e9e09c467b81110412261c3728aa31db6327c97b409989362a6c04c837707160e141c78a7314ee29ac53f85a9150e04861018c1c813302641638a6a81ef0c7c86b409994fe092c24d8a9b024203dc54f807300ea014c03b805100aa071476d86bd0fda26cc61687ff013220a42fc85ff188a2a1a04cc07300ea014c03b805100aa071476d809d0132126c54d86bd04961fb44dd8c61049e133c345821114ee08244d9894d0842208c53f839b06de03a42d385770b522a0c2eb8a86899f01cc03a805300ee014402a81c51db6126c54d86bd0496048407b8a9f0ffe1e242fc8a7f0b522a1c1638c4514d50b1e24d861a8243092c039807500a601dc0288055038a3b6c24d8a9b0d7a08ec54b874d1d5a267c63f90fa81ef03dc5398121224e2a1a090c07300ea014c03b805100aa071476d849b15361af444580f714e61054039807500a601dc0288055038a3b6c04e809909362a6c35e824f042229dc18b82c703aa133a07bc07300ea014c03b805100aa071476d849b15361af411d832b0a3626ec630812101ee218c87e40f7849608ec33a8a8701ee3c7c53d467586561cc424d8a9b0bde4144535451b89362a6c039807500a601dc0288055038a27c476d424b84962a7c28d862d99e22a5a30dca9b0bdf16b453f43c7872218b2125c49b1536146c54b8aa300e601d4029807700a201540e28edb0d7a092c3f6837b070a0e3c53b8a6b10b22e946678a87199a06bc7e7424b954601cc03a805300ee014402a81c51db6126c54d86bd013a02644dd8c61078e29cc2f78385071e29dc53585b50412092c0ea81b28bdf0f1c53989bb18c22a8c039807500a601dc0288055038a3b6c24d8a9b0d7a027404c824f0412084453b85b58fc60c5c80a43c79376318428d8a97154601cc03a805300ee014402a81c51db6126c54d86bd013a02641c59053078e093c53d8a770412113418f87e306f2216471b92fc8a37126c54d8aa321fa1e2c24d8a9b0476216c28d8385071e29dc0528a6a8a37126c54d807300ea014c03b805100aa071476d86bd013a02645c58a9313764324630851a8a3f31844dd90fa899f0d241ca92268937126c54f84cf1546147c2369357178d147e24d8a9f099e2a8c424807300ea014c03b805100aa071476d846d152e1aec756899f1a66221497b863b1a7a410453b44cf899e126c54f846d0b6a) (q (ReplayFast.packedGroup 6 0xfc3a690190d29133e0618a67149616ac51792c5076a178452d80a314c6121c52743af899e297c1d786e714b50ebe01f803d0d621a845278ca1131a234c2678a5f00760ebc525806114ce121c53185e10c390ebe01f803d0d621a845278ca11316276c4c688d30c3628dc2678a5f0d0200ec35385a70b5617ec5178a47075e48f2353c7c10aee291c0618f1d14cd1a8626786e114bd186e2678a5f0d6200f401f8a4f1942261c4c7897d11ce1bb430d461d948e15dc30385a68c37186c52d8a4f0d6200e45198ec719d60e243d4870d145e28ec5bf8a628c37293c35880390dd228cc76383890f5221ac79b44cf8d621a0401e803b007e1fa406d8a470aee16a42d68a4b145e133c5278ca1131a234c2d385f90c0e299c62287e90d021bbc0d7885b07621abc28fd0a305f633da267c5ad145e1b7437284bb0a3e133a0d2c0e31fde0ab402683ab034a0c6c18b88750245133e25d85a90b5a292c51785ed099e19f430ac7d30aab19343258c848a3f1ac40ea851f146e07d407181490b25147e519803d00720e2c28f824c8a371f4c52786770cf605243408a4f03de146c52f8f4d14ad146e2d48a4b0bda133e7298a5688e31b2c52185a91496143488f85ed19b23b9c0a48741146607d452d8a75146d092e3688cdf05a23162088ce0d10122cf204fc28d050a04fc09c84f900e102764328e5081371bac7ce40998346419c0f9407788e209bc1388221217501d64dc930b0e0501ce2d58b1e80ab26ac57d40538b562d2a028c05114fe092c267405194d6026c54d809914de01447fc8aa280a3026c54d809914de0edc04e8a9f00e601d4029807700a201540888edb1c062a5c24380a31515027604e85e11505027653f809b1536027c535809d15460184267409d81362a6c2368a9700e601d4029807700a201540888edb013229bc04e86b10d662a2c8558dae813f026c54d846d152e01cc03a805300ee014402a81111db6026453783b7013e2a8c04e86b10d661fec4098a8a813f026c54d809914de1f6c4248f48813b29fc039807500a601dc028805502223b6c04e809f1b19133e2d58a868497026c54d80991c0229ba088c09914de026c54d8df5013229bc04d83b31535026e87e805300aa01cc03a807700a2133c97b81110d7e2a5c35a8a8f0d62026c04c8a6f006e1a846f9851a83db1f84139411180a60154039807500ee014497c8555152e092c029805500e601d403b8051099e4bdc3f689b3174e026c104811114ee185476d91330e9607b453d90131cde2a8c68a842110b21fbc42041ed80a60154039807500ee014426792f70496026c10486151db644cc3a58111251a155454b87ed13662e9c53b809914de186c21092ad06b63774183840314e62ef40af81ec8c37014c02a807300ea01dc02884cf25ee092c04d82090c2a3b6c899874b0aaa2a5c0888da104724c447f68aa30c3a2a7c3ff861a8c3b10146dc461b84963c2c029805500e601d403b8051099e4bdc125809b0412185476d91330e9604449468555152e30246038d648c2b155454b824b0fda26cc5d3809b0412044453b824b0c2a29ec8098e6f1546108442c8c588c2b026453786d3060238bc3af864f01360894995807121fa21bc0d687bb1b9618522aac24b00a60154039807500ee014426792f70fda26cc5d389bb1316362c04e809f0aaa1e5c3a5870b0e1a2a4c54f861b151e1874125811114ee026c1048aa3202629ec3a5864f0e0619d61428bd88c3b026c104811114ee092c3f0861d084239bc21e8a7a8c3b210442690fc8c37014c02a807300ea01dc02884cf25ee15543a5809b041204443408c9f15464a3438187cd0cae4ab44278840899f026c088824b00ee01d4039805500a2014c30d8a970c3a133c76d86b9152619245c589bb1b163ab43a5928d0e05187604c8a6f0c3a0efc547461d8e16186c54b824b013a027c35c8e351715186e04c8a6f0c3621bc30e83c91545187630d809914de1b7c2f58a9f0ffe187439a90a28c5b26d44d98c53185a371467d8e088c3b21bc04c8a6f0602026c104811114ee092c7ce8df90f7a1d2c81387a714f60c3c2138d3a8c372a1c04c8a6f0dbe01dc03a807300aa014402985a90efe4be230ac569002d026e87e807700ea01cc02a805100a6026c97c44cf813229bc1dfcee7223d026e2678a97077e1d2c2aa8a8b01362a3c04e809f0ee22a8c53f850d0bae1c2c5418d6b0f25155612586bf170e309c75643bf813229bc04d8a8f0db20efc03b807500e6015402880530aaa1a9a1e4c6eb0ae234a401b8a1506021db400b8889233109ce42b83a11a5a1db41e4409b877e092c04e809b013e09cc53d84cf152e1ae45c589bb137a362c4ba87950e961d34551843d1082211c42d85f90c522a1a267c09914de146c20cc3010c2909ce04c8a6f04e62a7c20c8a970dd6186c267886f21f9186e04c8a6f04e62a7c20c8a970dd6092c3f487ed0cea1ad45438a8b006e28546be861b14d5133e04c8a6f0602044453b807700ea01cc02a805100a626d44d9897d1e9e30b453983a5186609a497b81d50d6a2fec385823d1f3a1d2c3b0855f15451066125809914de027404f86b9171626d44dd8f4f1b1629cc3cb870b0e1a2a4c54586e50c3909ce267862d07d630f420c8272899f21944278a97099e2a8a139c09914de14741398a970dd6) (ReplayFast.packedGroup 6 0x1d2c28586ff1ac627644eb88b518a624c46d885bf0e3202cc0aa911885af00fc3ef864516062c04353810b012a0a2c00b828d050a1f6c01887ff0fa204e4391881107d60b5c1f147238fbe1a8457d82a715f240fc3ed80310fa22714616891f02de278204ac7d10f9a1c1c3848d65012a410c3c646a78fbe1a84409864516062c043ed8cf90fa21f3470181010d4e205c6b287068d4f1f6c01887d10f9a04047e488170752366c1a4874b19590a9e3ef864516062c043ed86a10f9a1a9c1538707217e0a14085886b1bfe10bc1b5c3a902010a9e3ef864516062c0415386fd15ee1d2c3508afb0fb600c437f89d718a61ffc3e885cd10220fac1f3810b1e9e10bc1d48adc854f1a9c3ef864516062c043ed86a10fa21f34381870109f6140c1b580711e060a94153828502161ccc1a787228e67042c04487239c0604021b5c7df0c8a2c0c580872306d6042a391c7cd12fd1a9e3ef86451606390c580436b8fbe1f6c350864516061f447018817020100fe3ef864516062c043e6803f0bc649e201fc05100061f7c3228b0310262c043b1852d1bc22bf431d87db00621a8457d8cf90ffe2bdc3e68af9207e00fc6cd8701029e1c2c0508f25138a30b448f8c9914f216fc1e180b302f239e201fc00300a21f7c3508afb15f240fc3228b0310262c043b1852d15fa1f6c0188cf90ffe2bdc4fc87d10f9a13b427f84f70b7622e449888f30e2e275c4e78c99102210847e583eb02164cac01f836a8d431a843ef864516061a1c58046a18fbe191458188690fba1a842b88b010f661d8c96346a18fbe3cb4322c80b0fbe37843ed80310f16204c89e461d8aa6189230dc3ff1d290c560018314838f071c0e18bcf189d146e7cb851d189d137e1ba912f06e1133e8fb8b1888e32dd458c8b5f16aa2c1431d8e828783201c36d434d8db2193c4ab4111822243ba03cc6bd16b9001e03c800707810b361668c6a800f030c1d380e3246600f41a6823118b631f425b85930fa6222428e924d213e038c1d3803d18b608c463e84b70b26052486d88890fa60d34919851d249a17a41f5800721fe0f1e3f488ab228d0f061e083c7217d0f061e083c7882208c21e0c1f51ce201e408383a70fd2038c919803d04620f1c62d8ce707d63ae425b85930fa60524295851d09a60f021e3c079020e0e9c3f480e3246600f4118834d18b6339c1f589f71d7212dc2c987d302922fe41e0d0db1c7e27644eb8c7f18a61fb49188f6c848f2b243628b28847b1054118c03d22b501e603c8385224607d601e82308243137c31b4079800e00f618d87d701c643a2003c107074e038c919915b069a31f425b85930fa614ac28e924d15a5000e003837b00f2297c0018a53148616a42d68a4b145e06bc01e8a3707160e045198a3b0db236746f687e50b0a089c79a8ddf245100f603c8a5f148616b451785a91496001c0838a33070a28ec01cc3170241001e5218007099e292a003c00713662e9c4dd8c61136a314c03c8a5f0a36298c0018a53007a00e41e38a33047a191c28684bb0d961914855911f0bae1c2c33d8149148e07540fa81c11002091c2d68a371ae6203c1718a2f15120fac62f423d878e28cc00389bb18c201e452f803d0072293c361824f05c60f04527851b14c601e452f800314a608f43868a5b0da21d7c6c943c1800e26ec63083c71466187451b89b518a6146c53183c1145e48cc2eb8e14878f01e452f872314b611c452786bf0d4228dc08383c688e3000c1df8a52800f01e452f800314a61a9c0038a330c36292c3918a5b0d7e11c2391c00314a60c044378571006e1dac0d390050d673c0431b40078d4e01e452f800314a61b0c3628a4f14b6191c322918f000d1a9e03c87ed14bd1a8603c8a5f0a36298c0018a530fda26d44d98f4f174e28fc0178a888d2b127c6d8464580f2297c1318003223e294a28dc61b0a36292a30eca4f00f2297c3618ec688e3293c25d8470878f0f1c517461b9486133e03c8f28878f16b452143c1948601e42d68a5e875f1f9469f876b21bd0a8642d83c7014901e60018a530daa1f746288a431496000c52986d50fba349c30e40038006290a01fc7631b4100ee1d285b30dbe07ec63e87331bc5000e0018a670076215401d800314ce1f6c1d787f480770f0452f86b5149e1ae452d803b0e3e295a01dc3c10d6a293c35e8a33075e3ccc0fc80078b52428c52540038782295c0018a5f0d721ad452d8a4f000b192473d4003807e133c52385770076181c2d389531316319c4ec894f1262314c4028079000e001400189df0c36296c2368a630b7616fc1508db110221c6438b815510fd0a862678a470aee00ec01f86070b4e319c4ec89531316186c52d846d14c6253c4988c5313be0a821e0c4cf148e15dc340803d007600fc1e08a5f0d2a169c4a9898b1942293c85e8a56854301444008db1102216ec2df82a10a22055432246958c0e17ec01880611495146e0198a568783133c5238577075e00ec01f85a90b5a292c5178695130e26344c588d31376169c3038a670a36293c31d83c10bd6298c4008c530fda0dec407895507d60cb41828d03146d0f061e0870b149e1c3424f924714b5146e1d7865b0976146c2aa908c8d2b0ebc01e803f19421a4452786390976146c84644cf899e297c2eb85a91495133e2eb84ce8c3b16ac517461b807a)))) (q (q (ReplayFast.packedGroup 6 0x204c98140118fa21f3c0718f6100211ff67e487028fe3009457287f1258a4ae23f8c0250fb61a243ee8de520c51a263ed808d004a39c401f80310fbe1f7423686890f861f1c183830f0216022c42e8ae115ca3c8c41289d91a6616ac5548861076a41ec3fe86b122c51a2634488ff15211cf66338d370c86190432280f30d834acc2d34689811a1a2447f8cec8d131b04236868911fe2f1a360c861007e1f6c0188421084e17bc08546898fb602340128e71006241743ee868911fe2f02344c8610be62f6461e873d103d0d866aa8b24824310841b0402582424b1485181211c060bfc02788690dce15c40128d930aa2398a311cb2315c22abc01f837f0c7611b43ed808d213a1e2c0188e0311362b220bacb6116ae2cf4578863b0aee4b6a090c81302420ecc2f587db00621f740ba8ad1159e2b542438ad882eb04841d985eb07521f6c01887dd20c60dec01f88a7076a4134078824502160c1c0468051009e1fc484e87cd02ea28445ae8b61169e2cd438686c103c215dc78a8c87178218fc31e83f907ee2f54311894f13ae169c5ed84bf0e96139c76090330e01188e0f08c53120638ac19e82d7019a1a820bac03f060e02343ed80310f9e08441af890f1a6e3b5c4ec8b331eaa2d4a090c7dd0fb600c404685eb102601440908bc1178e21b43fe86b1213a00fc92b89d91a6638045b48b6502ea11ce5688487159d0d868fd8fd482430d8443687fd0bd6023401f87db00621f7c3ee87cd102617a4452812114aa11cc3118b3c88e713b43ee87db006202342f580510476229c84e886d007e15dc2398a8d0e9a4a5c80d863b11420e0c74187190216226c484906288e717ac3ee87db114e15dc018808d00a242747d58824824308440188051114e1ac484e886d0e9647e4412861d13b234dc6998fd50d1e1a4c5ab8689260606bc09084728d1303c41c18688914b17a43ee87db006202342f58051114e42743e68b5d16c22d3c59a870d0aee228452a874b1ac1228627688b886c317ac3ed80310fba380456a8ad915a2121c4098ace80a3229c30389591671000e001805106c1227e0288e7e89df000c02884ee913b014451e408780060144043489b80063b72169c00300a20b4a448c0510006440a445c0031d85220e0018051198d21fe02880031769061e0288003030d21ee0288be2823f000c028811e8677014419d487780a2434a43ac0031a0921ce028889a8e3b014438e486380a2000c7e5483d8006466a419c051000633d2418c051000644c2096c00300a204b240bc0031e951fbe001805118490a66028800305310fee02883fa8f4f000c02890548f27000c76f477f80a22992299c0030a651d460018e928e8701445cc4735800601445fa473380063c82391c00300a23d7236dc05100063a82007c003001d1a9e00188768d43000c43d4645800621ca217c00300a22e5a20ec00300a222a220dc051000622921e0c00300a2227a040c00300a202021dec05111050d0e02888a080bb014402e42d780a22272153c051176509ae0288b948297000c0288cc4812b01445cd408d8bae02343ee85df012a178440987db0296040408590eb0fa22edc15f8439002e1404210803f00621f342f190bf24f245f470290630e961c2c9828b6116ae09ac56c414b812a17843ee85df011a204c01f87db00621f7c3e887cd1c0641ec45391010bfe42fc17d8f89209a03c4609810b21d62edc15f8421087237c400b8d3722fa27647c340958bbe1f4428487db006217843ee8813075210bc45391010bfe1f443a8904d011a1f7c0a5810b054e308404a42a786862d5c6ba8b6e812b00fc3ed80310fba02544ec8d3712ce06c61c1815595a22b3c2438ad482970ea421788130fa21f3c1ff8da3079a3f2485f859107ce0acc0f889a3028902563ed80310bfe1f7c3ee87d10f9a456436d86ff0842368c3a58fc9196902360468a71011a4b1404686e7217e01ac03787db0fa20bfc4358e03009e040408590eb176e06c498480170ace35c43dd408da6a21f6c01887dd0bc2204c88088a70bfe46145e38d60807f1f7c01f8b070bc21f7c04a803f160e052c370808d1601052e3ef803f160e11b457b87db00622be430387dd012a042c1e089d7207e378457e863b12d21f7c01f8b0702962bec20e8b0082971f7c01f8b0708da2bdc3ed803115f2181c3ee809502160f044eb8931207e37843138a8110260a9c56e87df007e2c1c2368de10fa2052c20d8bd8812b1f6c0188de10fbe2bdc01f8b0708da02542f08af90fba022c56e814f00da01ac0aa8afb207e204c153cb0313f22bf44188051000618ec3a688051eaa27644ed8d0d1a6622d46c28d8b0e2240441868ef5175905562368965145220cc3a140958fbe2c043ef803f160e02542f0903f15ee1f6c0188af90c0e20146f0846d16063d544eb89310b7e04a47d085f300e102563ef803f160e11b45818de10fb600c427685e115ee2be481f88050c0e3eac7aa403f8fbe2bdc6f087db00621f3c3e687ff0c8a2c0c3508afb19f2204c57e8b010c7600fc1538af9207e02542768a1f0b76258c49888f3116a275c4e78c990dfe20441de874b02164cac7088ce8812b01443ef86a115f60a9c57c903f007e37844098afd0c7619145818b010fb600c467c87ff15ee27e43e686a702160254142828b002e05c416b8d9b00e2) (q (ReplayFast.packedGroup 6 0x246c00b48a58fd2446a39ac39f1bd916f62de8b368dcf427484f8977114a01ce98891a080c71aac59b806326ae2cf2031cb370d563a3c42a8063167201cc56588e31666009465b8ab11fce2b8c1c48a6902163da43b88b3511521cd457c40638dce018c355495f8eaa36d24acc0250e35254e0198b368f3745e42b4856f0f36005a4a1c06f05fe0a1462791a48f2300941ce8c69086e1e443364901804a3d0a374c031152242745148e728d571aac012898916711aae01880730f16240481c803111c62ccc3748b3d090e2cd403980251a86274c36a916b08ca11bc59b864f1b4e1aac0a484cb13f9240601888e316661ba459e8487166a0ea44e947838ea610ba374c8ff166d01ce4718b33004a01cc5588f490f06254c59a86e91672250c598806110be24040184957912a1072039c0731c022cc24a9c02520e1250e58f85ab15620ede1db8909804a3652477d0a1104d239e2168c5c91c72214436886b1bc91b86370849c91a728ac82c48a9804a40d403084431f1d2296405909d087a3832450c8470f9a32d244dc95d064d221e18c8f8c8eb7024c04786208b974d5c5b3448b8b9629f421e848b0a96153c3ad4217883a236c10b44bd936e12f4284485d987a4522409c05d1271137e0ca905a86430c8426f47f187d20b5497045438112318c842449d8976139c27585431f7a127484647df804a3e12345c68b09e513c6325804309e11f760378cba8fb70c5c60e47a9889a3cc464d41fd81c607f486d81488efb1dcc3844205840a2ca239ec12d0b7d1b8e2c98bd9208a0522360c65126c91a2e4a1842e8757038c1d581fb0ef91a264d6883488bb1f4c22e81488d0b1924926867c8cdf207c2f98c3c8c47195c38345898e9a26ec4d98d8b185a3e043c74511978e2d9a0eec1dd07ee25821becaa1156904563e887d50996392a046c37d0042050c21d8d170a22023408a81a30b11065e8d48b66822b10ec68b8143011a177c93590bf0546144404885810baa2a54200837d0042065c23c8589022a164a046c37d0042144414d81890876050c04792e10fa21f5468b808d0bae178485f85e30bbe0a5c200926b0546372c23c86231ffe0ecc4438c768c47062423c80c30326023c311866f10e21b44784466fa4d221ac724462386f6160431183b51eed188e5e080c322ba1604438878b1eee07cc5b4849f0bde2dd45828b5516be2bbc44d8ad68bdf43346ad45118876050c2ef90bf050a49aa22ac49f10190df60a190bf064e10ec77742a98d862b4a046c143011a0df4154832724e50aa61548cdd06af498c5d842a9896a192c010808d06fa050c04792e1063242fc980916d0551023685f808d028616041ab84b5064e43148f98eee86af1604046900f02860d5c77787d506324c0437182a9a39619f415a82a886af16040ca86e106ad0df62c0837d0b26050c85f81910b0219bc8f984b519ba0c9c9a780c886fb065485f85810b2235a41abc09126024d64325845482430dd41b9820902410c765a48b2b229617ec0618b3a839f39d456b81cf16090a26427843d0bdd05d66d58743194500fe3e389b3174e0e1408f87511ba61072012c7db0d1205d43ee80251026229a012d2c502ea00fc34487db004a1f7418e88a6807f05d401f8a7115c100fe0ba8aaf0d122cb43ed808d0fba2c9484e803f06560dfc1448c5324ea204c31188a685131f6c018808d02ea009434487dd164a427473889d7104a1d345948e0302ea1f7459287db00620234344909d165a00945908e7113ae20943a68b29163e00fc7af810b0e9620a421087d10f9a2c9c65a830706562b245158e231646078465783f7111505d6012868905122d2c3f8832b0fb6023484e803f0fba0d5c55f92c517262764409817486af0094344805285131fc43ed808d004a39c4450803f060e00c442e857705121a2484e87e906fa0d5c07a80f30a2229e47aa8cb3083a225480d8e03004e204c01f87cf258a2a9c55a87a91dae2382288c9d913ae22d462989311da6190c40688110b761a841fc83f70a220b5a1bec7f10fb60094450803f10ba1a243ee868b06fa1a145668e0310264402342c577007e0c1c3ed808d0d12427401887d11ebe042c342895511a222d44eb88f31396343a342c5770fb602340128e7100621b044a789d70d0a169a360c5770fb60234344909d004a39c401f80310fa2314c49888110b7e0fac09489e107c627642108d3718ce1b02345c7f10fb602340128e71114200fc183803110ba15dc1958689213a1f443ef8f5f02161a2c6298903126225546ea8db1102249d460c85bf0b7614441f5826b025227841f189d908421cf2345c90f129e275c1af85a70d161bfa3efc7f10fb6023401288a1007e0c1c42e85770d1242743ef87dd114a196c31d910112aa380c48790ad06bd2296012881316810a0e141807085131fc401f837f01e2228442e8577060e1f6c0468689213a00943ef87dd0b56204c8808b411c0618ec85689550511228601287dd168616ac3ed8031004a1f7442e8577011a1a2484e8e710f9a2adc40992c5169e03f43868d611172492c3a584ed0e0228b4949485d8d12023459e802516621f6c01887dd166a204c599848716724b1461d47f18fe2009434483a910ba2d2c2d58011157d21763ed8689004a29c43ee885d0b563794880485d8fb60ea401887dd0022) (ReplayFast.packedGroup 6 0x10640e08209007a2eac5a1863b0d6a33c43ee80bd094a12b42c8866312e6048c4bd8afb255a04340749254817b013448e902309a22ec45a240498dd60bf4138404581c205a46f6403d802a16a43f48c77007a041c566403d8fd231dc071803d002a16a411d80451d36307422c824703fa28e42c08889038e2d12022c7e9000e31da00ac7e918ee012400a80071755005657b826306560c1c1c081131646005456486c303c2049459685e1008a02f45ec85f50c722c9c39689e51616087e9ab8100824b042457b8b21060e0e04089801515922c8c092821f078e26cc61689b512621b0c0f0896107d6098c829824d16162c9c594864f0ebe379c02280bd26562cbc25690bf0f8a0c9c174421f96462c941b08211043d09360f0870d1a3635ba00ac0150089061e5968b231652229c26d8dbc802b2bdc183838102262c8c13d824d16522e1c4da897d0d7e12940268109002a061c59283612182198c10f870d03aa08245968bd9076227ca13dc0cb0029093637584a515ee0c1c1c08113164604240c38b2506c21ad43f689b512fa198c0ea8015066e087c104827b05fa2f6485f8b2d163e200462b421f87021ad43f689b3174e26ec4c583070d2244cc1ad8fe51ba614f40be80f9118210720c3c4b7043e061c038421f8db2013457b821f0762246a10fc3070702044c5918209049a2ca45c389b3174e087a126c6d9009a071612680fa817b44243f64015894a2bdc183838102262c8c00a80bd16521afc5c389b5136625f44818ba71f5207542c881c50412087e7f280e922fd071602683b104d902f625b8af7060e0e040e58071017a2c940898015095a071439c821e849b13348e6421f81f6159c77441c585fa0c1c59687dd018636cc0a883eb07e210648158b0b04423c5a05ec3070702044c00a84b716461ad405e81c500e2072e070818782d241d205ec3070702044c59186b50c761a0400a804d096e12941318a0116523bcc29687ed0b6e26d44d9897d12063b545d390cb21820754385870f0e1a2cb42c88bd922fe02f407482a7077a0d74491883107f9005625684b7094a2c8c1c0830704c628043f486b10dd61b648bd8b29164a0d8458f8b8b0b6e2c9c4da897d18a6240c76a90cb2182136c00a81d50e161c3c5968bd9017a227416b8793030e25544f28dc11615061e500870f077a248c62984db060e195c05486451da637041fe40bd87de2c2c0c3885c808b098c02287cd0faa2c9c71986571909011657b83070702044c59182630b26032c092804d1c2202f448e84eb2046148c038830305fa071435a8b250996011464241c585fa0e0418387ed136a240c19e81d520550496564811b8d86078414040bd84c6164c0658af7060e0e040898b2302121ac405e86eb0da22b2459283610422078476b88a31802238448789871b8609345e18fe51a7a009c0be853d12ad02f635882630b26032c57b83070702044c59187e916521fb42db89b518a6240c19e81d503c22b248bd8b1f09b62cb45ec80bd0e5e2c9a05ec6d9009a0fac195811b103e04940e580bc824b01349618187056e0994177812523da0f92092c183031604920c3c285164d046e1f587d917a61f9a089c2630976164c70880cb0aaa423437286dd15922ca452489b51206087c37a40498fd2098c63b8109038a091c5d58049030e12ec88f86dd0b2642ac846849d0faa193408d81131f35061e3c58ac919e2061a174c9e1163d061e59181e10d860e2c1318a01165a414c3f68b0b136a26ec18f897d18a631845938a07164a0d8475f8f5b1daa1f0c185830d1baa061c5fe42479d3607f401e80e31a06116451c859302de07c492c40498fd2098c63b8049175608c40718f6118f901261748b2300922ca40e2824715920e2c45589b512fa2c9c48181e10656098c5008341094a12b47ad86630cce037459287c70e1e1c345e8810106750d0619582630b263844065833d06821f0c8ab83eb1ade10dc3368da7165a178400f80ba85d31fa463b839b00922ca40e28ac904c612ec88f81fd0b2638445d580cb071629244da8903043e0ba42f08bd9208a0364278801f0cfa27040ea915706790ba625d8b27075a19243ee867d038e07fa10fce53164d012659481c5048e2b243f48c7701fe0e6c0d18441024a242c1b78e9f00922eac104838b149226ec630824f049a0b8c0ea81e108f22c8c25d8d24838b1fa463b839f009a229410f82630b26087c4b286e516462c843758b290db20d8459286b111022c7c11d87e904c6280463b80e31756071459688010e1a136c0958d6f1afe272c4e681e303b60cbc45a8d8b05761e4c2be857f11f21914174893322e10716026839f0be62f6426481c5190925a6007893889932c9c39786552522138c264908909a6005a177c2ef055e005c2648e2d0a82151c3828b26843f25a444087e918ee01341cf84b7095a01c44b980d9043e07ac13382a3055e313c5934973873e048c0e2804292cb25a43f48c7712ca088a4b4c7e918ee03840b48734844701341cf8563002e088c48d8071096e148c27549658fd231dc454c04d073e229607f81a3024922063f48c77009a0e7c2f1917b1152158c452801701fe2e322b1c04d073e158c0389023095a246c10f80431101246e13682ab04dd158e25b856309d522a6111826f05de42fa452c7e922f631dc026839f114a))) (q (q (ReplayFast.packedGroup 6 0x357c22a440b867218a21e3c5b31b0612e463e43b79ed22154012839d0a9203dc634855320750eb62f084050f21075e02991ef004a284c3768061006200cc0eb84210bb647a408541d788da42942f080610dd2009450986ed10be1fe41bd81d700662d6c5e3803115a62c04575821125dd048609f83e280a7014c012812116960dd64348c808243048491a43398a6a106c2b0405380a64ca419c43419a723ad2174c4a90cc5014e5b78121157e238c5ab82e916ee2d841a086ab068a2b64596885304222c1c64a805286c3012c02e894a868b0ecc4844229839a08a411943418bae0ce691b8121876e0ce40128fc70daa0ce464a8b4b234e00947e386b11d520e8c4718b5705d22ddc5b08a8d068230848bb8157062e038c6818c9d147235241b4812086832d848d38b6f004a0e8c4718b5705d22ddc07b8209165a214c5b48a9d16790ce656c88e316ae0ba45bb8025160e131c5b082110e3632dc5a5886b16de327c4c3898b13b62e4c2c081571dae2bc219bc0251a4d0c0e0128c5085d301845a58b2d1a120ed49124281838208ca133c64b092a19da10fc267040b00942fc8e8f1ce200c42c0820519ba3444324821f0c3e1f64085831b17ee0402102d1450502042c4108e71004a202c2c082e90c9e1f6417782050e1a0c0c18d83170a0633e42ef842722be2952181d14505020ba484982fd9a32042a177c02513110ba608588211ce200942fc91550026121c8a88c0b21050a064108e71004a17e485f8581050a0a048aa848713124542140c64f13fa140c3be933d191508161028b4684f7058483f4267968a2c9c126c5ff0bf600c40618062843f00942c0888f198507ae2238506838f26d44d98ed3174e21da0e2c76107ba425441f4169874e49920a6ce51063217845ec8285154a102c232858b18b504967468e731639048e1cc8585044e441208ccf2317b500f62f580158fd231dc00a85a9007a2eac05e823b0716049488e8b4702462d0425d81190dc61fb44da89b3120630b42f08b310196038439d850d16863d545a6858d097615545ec867d05620754515833d060e43dc74b8afa82331fa400a85a902462d0425d8125017a08ec88e803d17560e2c63b914f1b92414c3f68b0f136630b40a681c5060e2bec2c6816918ae447c51583eb168a3a5c1d68118838b12ec0a680cb0fda26d44818dc9067a07540b4c58d1ab615544d0414d9b92164c3e985810292356c3858b45038e19f2091c0150b5204945a380bd0fd200f45d5838b0246453c6e48d6e824700542d480bd047600f45a28123043e2c3a091c0150b521fa401e8bab017a0e2c32d83c7136a05342f08b31024618e44d98c2d168a4d5c00a85a90fd217845988eb917b61d2c6f78bd8829b00542d48125168e02f411d803d0cb61fa45d5838b029a078488e8a090f861f1c3e486610cc61c34387914f001e17842448b31078e26d449881691ce216ea0b4c7e9002a16a40928b47017a08ec01e8bab071605345a281e1223a1f1c330870d26ae453a0a6cbe7168d04963f4803d175602f400a85a9141231dc0928485095a160c0a682471682164c0658168801f1f1c185830d0cc6003c72f416983c21b0c1c583c7023626d43e3830b061a25f47b286630c8a145c44c414d824a160c2568e1102d1049605e87e9007a2eac00a85a918ee053480f914f03d604946e4901f0a562224385838b00d603842f18163166215dc0e28b0f07e220544e58905116a0ce4522863903aa2d0425d86dd0cf5071611d8327049a2d043a38efb0389093625d86dd0b261f4c33d8a2b07cd07ae3f4814d203e453c444870b007a2eac05e838b002a16a43e18305060e43dc57d824d1ab612ec36e87410d7a42ac0b18e11168605241168d731e8a0f8a0a6c7e9007a2eac05e838b002a16a463b81eb0f860c143e390f7048e2d0436181e1049a17d40a68149190a0f1c2528fba849b02f43f4803d175600542d48b4103c21b0c3c5838b141231dc084914f18ae356c1e383f907ee1c5c4dd8343054e318447e8893153105362f98bd90bc243940a68a60848f12ec30a8d8683d700542d48b4519e202f43f4803d175600542d48c77229e07ac0a481c5168212ec2aa8c0e838b02a43c5838b141204240e281e10d860e2c19e833902b60fdc06988b7117a205c47d8897077a009c38b8251192619820f5c38b0cae361c5a081e1038a0ce452283eb161e3bec6d38f9702c617340c641c5920626d44554169802a16a4092cd651689046e1c5811a824715dc7268954823339c44c24113873e010c1ba410d84724a343b28702817b00542d48acd00931fa463b83b10fd231dc026803d175600542d48045009242fc5ec80711662453c25b85230aee393427586b10dca1bac36c8b41168e2d0c31d8d6f0e1a203479289cb065e0d12024c7e918ee011401e8bab002a16a417d8049017a2d0c08c810d0dca45ec5a08b310fba15dc726812302262bea091c417002a16a459885770c762d1c17d87e918ee013401e8bab02463ae4738874d10a64a2c1048b0f04ce0c7c21b8dac8247213c88a4113968618ec18383811e7504360268f590126158c1b640bd85f601bc02686d9120e40ac2ac82a503d60acc2568099002e133427485410a8e1c145a240498fd231dc02686eb038a00542d487e918ee1bac9388b41009a012415982a503aa) (ReplayFast.packedGroup 6 0xaac5658349166a1af410887ed136a26cc6298ba7078a0f746668b1f0ede0be420488c30d7d0f761ee8b36878b108421e8e6f16190d260cf82ad967e3fac59b42ab80062ce4437819f07922cfa0cfc0031672108c2fd803900c62cec1e28af90ac20ab43f689b518a60aac180819f22f2102470e81ad06910aae21183c505562be2156c003167215841c8886f00c62cec35882ad15961af43618b351666191c3f28d8117be0ca422091a2855b000c59c806316760c04156849b166a00ec30f44bd96661ad459a419f874a067a204c3eb18fa203c2b7870b22f10f1e38b82a6878b018c59d8353000e14c21a4cd65166d0ab635880031b262ce2081c1ad1ac9000e0318b3b00062cfc2118039078a2cd41e387ed136630b4405909d06920ab42108b0d02062be43139233156210246b68b1e8813018c59d80390fda26cc6168fc50b5a021a1a4c10315f2018c59d842300062cfc01c83c5166a0f1c3f689b3174e202c84e862707763ad420480e9074e06bc48542ad961a2cdc443811d850a428a081c3c5166a1f940818b0d086e0d22081c003167e108c0318b3b078a2cd425e8039078e1fb44d98c2d1c122cdc3a583bb062e047487a883b022e43c428482ad088213dc081806f211e1c121e3c78b00c62cec1e38d20897b108487a82aa878b108c0018b3f090e2ccc1e28af9062e12f408e43c580c62cec0018b3f084600e45c589b3185a323c2e88b0c8007000c59b40e78fc2216c07383b90b660f122c5c7e110b6162c07383b90b671dec00b43c780c62cec3628acb066f0e941e3400380062ccc3c583370d562c32001c0631676108c01c8b87136a26cc4be8ba7166e3fac59a8c750c7607542d98e0d07fe305400145b380c62cec01c8d6e8847254c59e4409961a2e9c6168063167616cc1878f788693311c204907f17450aae08e86e2830b0e4418b843f08f23bfc0c2808f08460dbc3f28280823b0e4418b8e610072018c59d86d70406340c7cf8349009e17a48b9868900e202245e48b33055612b46b78b390ac245e46fb811d234500e60318b3b06ee1b8c4188acb071e0e14558803915f120fe15890a290630ddc3718063167620c457c8387034a2ac2418c377062e018c59d86e3055a14c62988ab0903f0c5c401c5e90a11067e3a5819e897b12f459b44fd8c763c1c43f437795c60ddc3714223839622a4111437780c62cec1c08af906f60e2c565838d15620ddc7a78b0d086e35e459a8a6d16721ae4629897d0dae05b427e8b330e1a1fce3308335101d0dde36b81af13ae1fcc1bb8e1710b644b23f9c1af0fe62cd40b68c45039617a45998b3900e2121c17d8cf7167d1fce11387dd809a1b640e585e9123601c21bbc5f9199a2cfc41288290e9610845368b39166e1d341bb8b348f57018c59d8acb0b5a2ac43d5837b071607f457147ab80c62cec3f686bd0dd11e460318b3b0ecb428c00a473b8e762c7a3a3cccd00291cee0318b3b0b5a091c558473981e61d0a398c9fb083906d60da831106b508660da82188ba317449198ab08ba3018c59d85318b5a2c7a001cab100c62cec77b8af9070e0c642e88c4d069e2b2c72d81711822000a14fc29f0f2a328c298842e8e5f1b9464844fd8c7218ec59986e509f91bd613d83e08dd304dc59a429f8f2a1e3c14f8515054d1b8e0318015167517ee2fd8e0c8daf202c72290c921391b3e32186a08c3f1ad459943378186275459e880300c62cec50288211f5e3fac8648b1f0fa20cdc57c830f097a187c1c291eb1716109452e86cb823e1d3c01f46bf8b5a2ac2355c43d10b62ebc1ff888705160b348d091991f4d16360618faf166d0cde5b180c31669074e19281d284bb11f412e847e86531dac87341378d96191c84684bb06521b2c66c864719561f3c7738e390b023c3451590810e96163419b86e3214642c429585f70ee204da19bc7cf1dce12ec19486cb19b238e478690810e9628ac3238cab0e621d0447281378fae1c2c851888902c604dc08083e7163a358458d41478c9a051a181c1ef0d9a417a08ac3010ebe38bc2848115201908de18d8e0e80ab1aac5838337046e2c240618af90d7e2bfc57e8055158a3f9c56e81e10256280c58142378d9e1afc57f83370606202c11b913c866f1afc02a8337009e1b8235fd329060514364308d4286071afc57d4055866e2aac02a850d0dae0c0a286c0250d7e2bec0eb80610a1a202c6d792fe8d9f1aac58346bf866e334a355c8611d390cde26380250d5621ac7fd83370fe630e451892fe8d57009465b4691862e281a227c7e31fd2333a1e7c451089e005c3b687210d222fa42a583cf0e091a4639087cd0e060f3e1e7881e8c3f2b2c0618ada8bf7202c84e8e4510ae1d8437345f5944e0f922f5c9b51e9e0a6457145b395622c341c38967084e0c3c66d80868b171f441e2457f8ae2450466690a30c6e0bfc0d386ce8ac30e442b78569087e468a2aad1971ab914e618086728a5f11e43d5847c8a4721bc36f830126263e72286c02514350dd6329865101ae0b8216dc0ab06b908de0128374846b08d411b82db05ba3682283c025073a10dc3c8837306e2100c83f92491a5608ca278c52f0a723622268d183164512e6616891f105212e441244c98bfa30b448f882914f218042df8179110512e653c85bb0b7e05e429c888288cb04a43364459978e)) (q (ReplayFast.packedGroup 6 0x2e2c4da897d0e2226ec6c589030d721d2c502870d115e39143c789510a261ddc3bc82e310e6005c0f58dcd156106e601a8039167e000c57180631676040c59c8225166a2e2c4da89d5167a3d3c5868b1f140a1d2c42d854915f2047c5658039167e06e42c64225855a00e60818b39006a1d2c0318b3b00062b8c502825f12a62cf484d8039044a1c3438a871316662cdc32482a305560efc0d783dd21d6116c59a877308122be41838467054e108c70489d91a6e31fc6808a4901d207cc56544678c92053c1fc807118ae32bc70286b103aa287c33f44238206254c59e8b39044a1c345998b370c92018c59d825f08461b144d88aca8847000c01a874b0206254c59e8b39044a1c345998b370c920a8c0318b3b213600e4155825f077e1c5438983dd21d6116c59a87ed136630b4211445b8072040c59c8063167600d43a5800315c6281435c8c3117161e2462b8181137626cc1fc8d8b131630b4153826b11ee116c57c842d0a66106c3ca81ab0422422a22dc103035e0e6c0b68fa288471d2c3b9840915f210b484c440987360c7c64443dd80de428a1e2d1431dd50efe001803502062ce401c8b370e961c34599864905460aac5998649006a000c7f08da7214605241428e0507ca153450f8cbe8557018c59d842105a230c43b98b34854700e459c806316762b8c5028b0d20723d3c2f589d70fda2e2c2af86b1166a048c57c4267844e244a12fc70b044a2cf42f883c4844b040c59c80631676089435c82aa844b1ffc01c80631ab62cea081c103221e089459e419585be06542a98016844b17ec01c803502061e743cf870b10de018c59d8d5b044a20ac31b888920ed0896081803500c62cec0d681a70e821dac25e410380c62cec50a8acb02061b0c39d8b32820733c459e8a150ae221bc0018ae3020626d46298f4f161a15fc8518b3f05fe100405087bd0dba250c24f410380c62cec0018ae3142a3b2c5654087860e3de201ac00315c6018c59d8087044a2ce401a8b3d04be040c2918acb166e1c7c3248267166a1af415189b51e9e2c346d38c090e0228ac04f83e3064e2e3c33e43498ae21b743d94267844a2ce4081886f0d8e47f2081cb3304ce097c1128b39006a2cf42fd803910de021c0018ae30ae200dc56581e1069226d44dd89b318a6240c7a78c61185a2e9c5868b371b4e0d6459f82bd1c56347c08183bf08fe0b8c12489e90412369c3d98c090da22cd41088af9063e19b404f87010f9a19540608378877f018c59d8035167a089459c80370ae217ec01c886f010e000c5718a05035e06b40d38ab11aca005c4e387b90bce467c29682a708ea01c4119842f09ee44ec6cd8af90f9a1f541b8410390de0be4930810322f10d6643788450c5e46821a4c00315c6018c3648b3a84cf089459c806316761b0c13342a38072018c3f68b3a84bf089459c85711112097a133c0371595097e1f58225167200d459e85fb007221bc0318b3b0f661ac462b4035810e089459c913f10de155401a87370f5a371a01ac86f20da1ec401a4225966e08940198b3c844b089412f8b3e844b2cdc043800315c6216c8d08faf044a4c444da8f4f1619097e59b880b010e000c502909b054626d42f58c53161a36841a4870b0e1a2ccc32487010e060a2c40883eb013e0f8c193826709fe2e3c00b867d034e472c130825f08f1027e1458285013e005c27b908706b10d26629880b21362032155cb35026e3482151c063167600e43c58b8b07b908960318b3b00721e2c5c582a314922cd41128aca833f219c61e8e1b08f606b483940878006021c1bb8422810f021c0cf85711671067e043806316760aac59f8953167a42742108003140a1e2c6188b35077e17ac586856505a1021e04382ab12a6427459f842100c62cec0cf8b3918620d241eec3bf1669021e0318b3b05562cfc4a98b3d213a10840018ae30c4e28144378b3918622cd41df89b30bd630b45d38b0d1c1220a421b875515f20c1c0bf8d010b3a021a1dfcb3900c62cec3f68a491a420efc565434980c62cec59e842100062b8c3138a05136617ac6168ba7161a382421b875515f20c1c0bf8d01010e38640d78348833f018c59d82ab12a62cf484e819f22f21eec38586b11ab50f163968b3685a310e473642ab8842000c5718443087a111c2228ccd183e2c3400b895315f2018c59d800315c62cf47a7890f136a34041ad82090aca0a8c89a8c108547018c59d8b3914922e2c3f68acb166a34843f08ea6833f0b440cf82a3088e159400b42a3967e0a8c67f8b3f00c62cec0cf857116720a8c210909d18621ba2151c19f0aae15c459982e300c62cec59c8d210fda26ec6c587970f2a1c2c386874d166e2cf459a864f0e060a8c6ae419f88b611a40318b3b0006067c59c82ab166616f459e870d170e26d4629866b0dce35ba155c2ab19fe2cf2155c46705a211a41558ccd0c6d0aae0318b3b033e2ce440582d108422cfc84e8c31166a191c15582fb0f210d2682488288557382c59b419f85a210840018ae3033e17e46668b3f055610dc58681250aaa3d4c59e42ab833e0b4466681950c4a2c7c59f85f906022b2c210800315c6018c59d916705562ccc1a4855516790d262fd8c6f0d910aae59f8f2b213a20a461787aa833f119c23486368007000c59c886f084617ec01c80631676067c59f84d515f2) (ReplayFast.packedGroup 6 0x1440858d4313a621541b540bb80a2042c3f48809100e02ea082c63f09dd02ee00180c3079d028e0618002811b1f541ba408b862e009451c85431f35014617780510116014c05d8a9102c600c410f8de508b1022e1a28051011a015404580bb1522009423685e110c23cfc2ed8bc7006239c4210882d13b234dc61f8b2680a3175c00180bb17e6009408281d701160184018808d00aa0c1c05d8a911f162f0445a89d91312202c02892568117022c05d890115d5022e04580bb0b9d022e05d80a301162baa051c13b020a02ec0b18b27168a0ea491980a3215d08160e182928373395c2474163820a02ec42a843d0fbd04ee05d8aea820b04dc683850d1a864ca4029821f01762a4442a8459006103262fe90e11d7502fe24886a0817702fc05d81490b0204146d340bb81761d2c05f80251d16058c064832713fa04ec0a2813f0df6411c1f08fe107d600c473881b90be6358c02941b9a1ca17da064c163017e009471983df180e058c0128e3307be19540dc870709f213b41ab8129040a000c05d874b0bee03240188e71100a17047b98824840b058c0128e3307be19540dc8707092a0c642c989591fb106e60b180251c660f541ef80bb0e9602fc3858c070a561cb403882af040a175c43681b9003d081602982050bee358437c4163817602fc0b186f311120f920b1c025017e02ec0c68e3306960e5c2c984b102c601c21cbc025017e02ec0c68357069638cc18c8fd912b20d941cb828505161bf403884b111363fec2a880251a4e32dc3d086990f0d0e5e32a8bf907c90d96206881b1b522f621a5c025017e02ec0c684ad1c2106361938d4713f9058e3ea8327092a381205dc16301760c9c3ea80bf1b420a140a4818d04531c045c784f917dd06360b180bb07a602fc1a580bb064e08a424981630faa02fc6d09263050a0524851818c8453058c37b80bb064e12b44ae418d9c2614ac28e87008177009405f8da102c6498c001828517b2014c40080bb07c605bc03883eb1e1e193c0a48cc31c66023402a8365019644ac06c8f6905de418c826830708d502ee0b18025017e36840a48e33050a04ec05d8f6100e1058e05f8da1004a058c0c687d525aa0c9a0c6ce33028a0fa20b1c163017e0094603818d00e2065415a872d07c20f942fb83190e363d9a0cad0eb1811058e0b1818d8a5614743824163817e301c6d0814911fe43ac1f08c09064e359467285928183147428240bf804a02fc1ed80c11e1e193c31c8e33028a000c0a48cc301760f44210808d00aa23fc21e83cd131200c48318423114d03060128e8b0b0202fc0b1818c817f030405f8efb020b0a34444851a8193212420640bf804a032405f845f1869032621e803111fe014c16880c100060094719865509fe0f6438487070efa1d2c0ca87630a8e1c2c85e8f2f220221b48f340bf811a015421e80c111fe10ec0a480bf004a0c9c86289fd07ce18e43278285045203241b28071020a00941da871b0ff606a426e8e1286cb05247b04229a13a000c21080d905de418c8268c03114d02fe01283191c660ffc1e68efb017e44aa060c58105a214042ef90bf0baa43ac142819507ce1f548be408d81822a741148b8101820c7c01285810fb2023432386e0811b0d9406082290746023418f80250b023f6c3ec43658182178402980c30bae2a4422a89c5185a00c4210821f105102361148397074603042c090bf00d63ddc5c0831f004a1f640468659028a1b54777844906ca005c0648591204508a650b80c1063e00942c087d913a642fc037843701ee43ac11440c1876e03020e9c65703a50eb69699256818303041d680528183113c8b590bd004a0e7463480f7086e0c7c22d8f0f0c9603043f8445b839236dc1f4913908060072227d16b063e0d4c012844f1b3238844358506889f45ac64a880b000600c440e8025073a31a421b880b0062201418f835307764b3c22c85771c6612e44e2881107d6369c060866c88970c7c50343ad90c20eb2211c3071d01103e0858b18879f00c45ba43bf821a4ab43ea83e086ef0a9c7da42db8cae3fca144c743061a0a22057c0af05b50d2e2068819064719d460442ad908214745e642ab8ec2212c3908d13079e2104872840f0f9a14746cd42a3861a1a8203dc60300f6209214fc1e1057909ee439829e84cf1a3c34986410989097e2ae8878844b10b47e0420187fe0c641a7834b074a08020dcc18308fd04961c8831706e1040e7a7890c812b058400e40198886213c00c8193089d000e00186e280c7211c3e8811d1141011e1458649196900e618f844b006b09ec1f44003806a00e40ca862b02062ce40318b3b012a2cfc01a80390aa617e43a5800315c6385c30e87850f0e011c41289d918fe04945c38a4916661cbc565412580c62cec1c0838b071a2be456582671561011e09280472139025601c8035199a1de459b403980062b8c0318b3b00722cfc04a837707022cf42b98af8812b040c59c80631676089459a86b900722cfc01a874b00062b8c5028b8b136a26ec4c581b916660c8c8998ca304be2cdc8649047163e2be40b8901109860c1c04a82898af6255212fc039167e00d40dc8b330646018c59d800315c6040c59c8225166a2e2c4dd898b10b61d2c2ad8af904fe319412f8b3d0546411c810828925f90a8e01988cc84bf2b2c3e180631676))))) (q (q (q (ReplayFast.packedGroup 6 0x2dcc0f6813b82762c1c10fc38107fe2bc20f6c06300360444193909d00aa1ddc823816303da04fc09c8f97078a287c28c84e083db006c088909d00aa411c2289249015202de009801b0006200484e80550ee22d845b9876104a61ae482381710e9628845968c2b016d05d6009801b02220c9c0018801213a01545b9904722720a348338050816f09fc0ba40638026006c0018801213a01543b88b6116e61d8412981110e961efc0318e05016e055c0b18c650176006c84e80550222411c03190eb07721f3c29384a282c7006c0018801213a01543b88b610222411c2288b070276004c00d909d00062004583805516e6058c823410b8026006c0018801213a01545b98111208e11441bd810b160e1f8c1b9816381fe0142085c01302162dca0abc01b213a0154088904708a20f8c09c80710956160c251413b80261d2c5b987e306e60de41bd92168183004c00d800310022cb45b985a90bd2393205bc06300360444256889a811730ac2e940638026196c00d80031002427402a877116c22dcc3b082530d720444823845102e21ddc3a58a210f861f0437e8a1f0942018c1f083e51d2e3d8c3e8831902522c1c4218af1165a0e040b19133137626fc10982151316174c0ba8739179602da031c4f9003643ac08840558026006c84e811100c6022c02a86550e060a2c666813a80ab004c02a80630036000c4008b730222427419386130e8d0156009801b000620045b9811100aa022c0d8865500c642740ab87050a9603020d8c703013e1c02085c381189a2bc2031c0130036000c4008b73002a006c84e810b00c604420b1c013000620045b9909d170e094c42b914e82af0a2c3a3408b8036427400188010116437407380db80263aba045c08b0026006c84e800310022dcc86480148117004c00d800310022dcc06d934304a62d5c3858111160e055c0d8801701160e041c381628117004c00d800310022dcc3f680130036000c4008b7313662e9c4dd8171213a022c5b081d781ce0052045c0131316362c0018801165a2dcc404909b0f860aec25383c1125610d41ae8bdd23d603a40458abf1b3a2b620d8c01b0216044484e93111082211c42d875a829705f40a5416395e248cc55f41578126006c085909d02ae216c8d041578026006c09dc00310023aba085c01b022210f484e40fd8fc6354a06dc0130036000c4008b730222427406d87e30742005206dc0130036000c4008b730222427406d81ed229d036e009801b00062004583878b16ae2dcc84d87c316c203f406d823b070a084414a8d45226626cc29e82c90eba2e9c4cb835f02fa020206dc01b0222427421080da81fb004c00d800310022dcc5b08b071aca044484e87c323d6018456c40db81b6022e00980031002022a06dc85700e609ca05dc013011702f45b9406190b210f4201830106b2482c5eb40558036044484e843d1b41006e3fb801b0ffe015200dc01b01863084193806124c60f9a030c0c31842100485f401b818630842818c41217e12642a98655050a381415a83e51ec60b7c00d40558186308409e85cd00c2051432a80550116366c5bc408b8026030c6108061028a01545ab86550b9a050c5b9878d2686022c00d877505be134c5b0870b0a561d2405d8889057e46f4064c7ed063e25e205dc7bf136a26ec4be898b0cbe1294520408b8026030c6108061028a01545b981430f1a4d0c5b7874b16ae19542e6813d0f7e1dcc2a88b6101b628d4252852700e2381415782b30e16197c4bd8be112fa2ffc4dd899d0d1e1fb43c7820906f609041348ad880c3004c2e680c31842050c09e8b770f7e2dcc192828d0cae2fc4311878d0e1614ac4448cdd16de01c415f8b5726860acc90a8bed04123234992854716c2036c64f898712fa197c25284e080ab050c09e85870a06195466e930709a601c43c0801680a720142e2405184862afa018c01316cd00962688b408027004c029803100a2009499489d307660ea417e402580a600944c4853f11c6229a029c0251312014408588551fce34246ff888506f62b845948ac9164629a42c740138026014402993291a86274c42a83b307524712029c0251312022c1ce83b307520ed402a804f0dc202ec3fa86b1019201845a38b43159a2d048568ae515662d140f089a511fe31d402940c9804a2624045839d00a20ea482783b50766042c91d803081770144085886d10aa0402045c025146234243fc8c3910da4402009c0250c4e04ec1ce8989121228c44e991ef20821fec02980310d62004c001808b01fa02ec239408ba3de0e740128a3113a641040188053131216ac9814013873a00945188051021624244e99041182e040418b87fb1bb6004c045875b1c620c840e0845f1a1502ee029824d01760144085857701921d343a98a11169e1c3426d90e1138a275c48f8c990b7e1c8c09983c30e663c92064c0bb0dfe03244ec89d70e1a1c543898d33126228345a790111326093405d8051021615dc39e413b849a02ec028810b00aa04ec7fd8031084e20a44eb8c53004a32dc4358d27186e014c7fd862700a2131c37692e922ea08c40ab83eb219d04ee1a2813b11fe329209dc0251312013c02a805102160c3c31380bb00a604ec37081630186000c7f3857713de272c45a85ab230618ec55b416380a601440858031209a03c40d883408277) (q (ReplayFast.packedGroup 6 0x31e42c80950ec21f841798b831caa188205bc015012b215c343857e80db215c1e4406380c6215c3b0871f0691018e009806318ed019e00980c300062cac2bb831d003616ea031c71f048d015636c932e807300d4226831f0fc6030c02a808f00720de40a082d5045e0f841f489a902c2007a01cc0550186024c226803905b243643ad885b011e024c226831f018603f485982d90071015602a806301fa15240c98ccd1d89018e18f80c3089a0154031845b201631c418f80c3089a0154031845b0fc602540e887d900ce070c0c5907f231201b40af90d523b602dc86c8ccd0183005401840b7806a1db48c2803117822b4c5a88f6515d5019e22687e31fe20e7c01891c904c5018e97080b70de9015602a87e31ee9015600987e3063e11341bc80550fb20734119869f21b233347888c7680ab004c3f1831f089a0dcc1bd8379041200d4061800300c608cc0e4805507d2063c86c874b16ce2f0414a90cd136a26ec629898b0d1e1a545b04063889a270c0a44035889a0c7c3f1803506f2018c6db8e9719360b546eb820500ce08cc32390030cfa125c0634067806a0c7c22687e306f2018c6db8e9705aa375c102825b1e65018e18f844d0fc600d41bc806303920b541eb92e080c71f8c18f844d006a0dcc1bc806301920ad43a2852900ce270c113810b01823362033c0c3063e11343f1806307d2101c02a8161003e031c3ec87e3063e0324061844d00aa0fa40b0801f018e033c01a837306f23edc2378f1100ce3a62067c6690fb1032601a80c9019e042e3f1831f089a0dcc1bc869b08de03f2067c03500c60c7c22687e30192096c1f4837306f2030c20380550466024c06740c98fc600d47ba8063063e11341f487e3006a0dcc1bc80670192101c067c46f2165032618f844d0fc600d41b989c30c8e030433c4067889a0c7c3f180c30122024c02a82330ef6191c99990d880c70c7c22683e902c200d43a0806300cd03061a388d280cf1f8c139831f089a0de403380c105ba1d6c86c40678fc60c7c22683e906f2030c32681c100aa063c033867881831f8c119876708a61b1c86c854f0536430a031c0130fc609cc18f844d06e60e7c63b4035889a0c7c0618063006a0f82031c0c3063e113403180b705b243643ad806301860c7c22680b705b2216c07e40b7a5c20a44035907e80c7113418f80c3012a0a1c0314095a2720152031c063011733342ad4063863e1134061845b2016004c1cd8c7680ab0f8404a83e88037006c84f80c322b9006e00d909d0222015482387790ee2114405b802101820c7c3f1806306f20dcc1cc823280c7006c0018801213a044402a904708a2022c0318b57016e030418f818b07c612bc00d8003100242740888055208e1dc4228808b00c62d5c86e867d0036000c400909d02220154823877108a2022c0318b5721ba02dc06080c900420ac40ff867704b2098480540c98fc60c7c010845123ba08ac24b867d03f618d480583470f51030600980b70036000c400909d00aa1dc4088904708a2022c0318b5721ba1d841298b610e962dcc3df8b07019e030418c8d6707c204e41428071096619f40fd8c6515b1030600d8003100202dc84e80550222411c228808b00c62d5c257801b00062004583909d00aa1dc4088904708a2022c0318b5721ba19f4009801b0006200459680b70042427402a877116c2044482384510e962dcc51080c115b2234c08f80c88183006c00188010222015484e904708a2022c0318b5703f2004c00d800310020302067c0cf0216004c00d8055213a411c001880116e60ee48a7410b816e006c00188010222015484e904708a2022c0318b57096a006c0018801213a1f4405b802100aa1dc4088904708a2022c0318b5721ba19f433b86e511a5033e00d83ff022102de009801b00062004088909d00aa411c22880b7064e3bbc060c76516e502de00d81110006200484e80550ee2411c228808b00c62d5c86e813f051a146a045c7cd0fa6195c32a813f0319018e00d909d00aa0444823845100c61bcc045888907c1022e00980550de21c2c045801b0006200484e877116c22dcc3b082530d7204443df80c9113626d42528fdc80c7006c088909d00aa411c22880b71b4e018c05dc3270241018e00980b70036427402a87610ee2196c04580630dde08ec088904708a202ec1f082850dfa055a05dc01b0006200484e8055208e1f441dc80ba816f022c03180130036000c400909d00aa030408583eb0ec21dc432d86ef0476094c5b0904702e21d2c5b98a21022243ac1ff850b15e202dc35c87c30fda44cc2db89611376085406781e31b16262c13d410b8036000c4008111160e0c7c0b140c18026006c84e80550ec21dc432d86ef0222411c228800310020304583831f0fc6096c0c5810a8183004c10f8b728117004c32d801b0006200484e80550ee22d845b9876104a61ae4088904708a21d2c25f85d3131626ec06480c10116042c0c5813a8117004c00d80031002427402a877116c22dcc3b082530d72196c3a584bf01150326009801b0006200484e80550ee22d845b9876104a61ae408883190191030600d909d02220154823845107c20f8c1428139018201c2031c01b213a044402a904708a2018c19381751b4e04820bac01300c605d400d8111064e000c400909d00aa1dc45b0904708a2) (ReplayFast.packedGroup 6 0x38620c86eb06020b741b6876901f5035637583010126159c8d9836c811f04fc5058015039e013409f837b035e035409383d10ad6067c0478b0910b60edc23e82fb02d643ac20f408f9042023c09f8041039e0dec1e880d50ad6067c02681af024e332c07087dd25fe1b94102826d03de02e2070c1cf009a0dec0d7813f01aa15ac09384d712360384038408f839e0dec09f80d50aca06bc047814704fa3c1411c4147839e013409f80d50aca0dec0d7808f002e051c36c822109ce12b404c4147839e04fc06a837b035e01041e8856b033e051c047c04d011d0356505804107a2073c02681af06f609bc12080d504ca023e0478fac84cb013466581af1d6601340d7812704ca18dc433827d028f08e40a392fe84fb06bc0268221099602647d640d581aa1f7457f426f941609f466685c681ab01340d7812704de0bec6ae913d0dca1e64274826d09d601c40f7849301a909be13784810dca219c89e43d186f6073c02681af1cca332a132c04d0a41010650581cf04ca311402084df08310f3635d86b902bd0f2626c803087830cac1c5821e872b00c41bc84d882072d940818b14870b042c1c68aae86f31b9409b804d09390ca61bc838500e109761bf80ce84a708442f240d7803e007406b424b8712033a046c6530ca20c5c1ca8043194e02320e3c6770cfa1b94515416382c6071c8648aea838f09740e3806d1585071e07e825304ba09940e3885b0d7a2ba42b8824b199a43e2132ca0b14da073a12ec265079a08aa129c0fd088a111c837825d1416071c194822b04a61f843bd90e686531ac4222906f088e216c07e80610eda15a43dd87b306020bfc5618ce10d7a2ba43f0832884bb1114666825c84cb09940e380fd039e216c1db82fb214509960e380fd04fa3334505825da0de15942e341c78782028c5708add13ea2bb41e4826504ba006c210843d20de413c29681c715d20f367f58aea87931fb407e43c180c22baa13ec1cf10b6111417a83b684cb213c7288aea84bb09740198aea84bb2b843c58af1003626ec6c589b518a6216c1e483c104fa21143a5846304562bac8238d23034e2bc442d847d0526097417182650f1e1c2c386867915cd0f2656e885b01fa27d456183c9108a1d2c08f846315d10f2656181cf15ba216c66683c915d229f457543c9803626cc5d380fd13ea084408f8aeb0e961d3c7d7931115be405c52e83c581ea00fa1e0cccd01fa0bd41e083b10d2d0f06666844510b603f424081af0d2d0ede1bd8f6f14150936195838d049a3d3c55f408d8c8e02321dac7e50ca608b48c343b38f1e14543ca43af939234d47aa43a9938a401a176d08b05d908a632a8228820b04c4082420d8d6e0832167c391059d00061858000812b1f2404a4325886e0c920d8c2db03610aee3ea82ba8747213c33743a180d64c1a0a2c5b90bed00762dc801c803f16e400f4003828a000a1cfc5df00050e762f18002827b04f400141438286000a1cbc5e100050e162ee800286f3176400143758bae000a1b5c50100050d76281800286b313ec00143578b02000a1a5c80b003637521a4c80b003620421a3c80b003635ba114c58304510836006820c859f0c5c1674001800221ea04ac7c30129021e1c0808680ef11bc03b43459cd62242192c39b1f450c7640088b885fb425c43141158dd6045217bc3bb13dd0bce3f290b485df1b441d742e187363a1a16cce2501f9095e12b811085ab4d240884011874e0042164c1370939044e06e8112814b216c05242bf84e632a207dc6d901f50aee32382e0855b10fc20441238db2048a155c859199d0a6e18c861a8527216c8cc42918c8e2742143c8890f4909fe433911084f7213430c427390b21352131c6e524e1027e146809e84c30df4061425ba4f6031a0e1c0610385096632385a484a74d8407e424da51e103a121d1b1018509068d683ce847f3db4088422f9cb20f3a115cb7d01f9087e2e4815e840b12bc4c841ff8faa0bda0fdc24709763b9c708874083f3201c41441979ea23902009c013032d073e00981ce82ef004c0bb41ed80260c720e8c0130b950736009848a8393004c26741c5802611c20e1c0131b2107060098da480af004c02b41678026059a0c7c0132321063600991f48317004c8e1417b80263d020bac0131c4d058e0098baa82c3004c63b415f80262b5a0abc013169105060098a1c827f004c582413b80262db2090c01310e104460098b728217004c59540fd80262bba067c0131579032600987e6818f004c5af40c380262d5205bc01316f502562dd85c302f64182031c013020e31da030c01300c6033c00d87610186000c05b8b7316aa08fc0638b0516562d7c2bb863b012a1c2c6b280fd019201845778ad70d6e3c5207ec013099e3c9204ac01300c6033c05b8b55018e2d7c31d80c300062cac2bb80950ec208fc42c801b0216133c07e88d10bce23cc03384ed0ace46040e2870520fa005a085c01300c6033c05b8b55018e2d7c31d80c300062cac2bb8095063a1d8411f8b0500363fb406487cd15de1c0418384ed11a223cc2dd40fd8026018c06780b716aa031c5af863b0186000c59585770ec208fc42c801b012a133c46888f300ce13b40e2875b1ead033e3b082ab10961c846898417187a0ab428e909081931d847f687cd265610f46d08063189a08040d8815f1ac9))) (q (ReplayFast.packedGroup 6 0x3dfc89492ca803315cc3f1884f0886210400c8f83109e0e6422185730fc621042a98ed9208e13940c4828706e63edc23e8a0f0e0e147461e4019873215cc113801887a3192439389b087871b6411143bf887e32221dbc0e90412445a1d9d21d15d50c861ab832087473dc410f43a196062bb45ae83071cf90e56109910c87033b4c367895486ff13b47f1402d805a00a40158fa913e90db60bf8f7910650d9600e924886c7201430585370b750d8632787e50db2089c2c2918686170ecc18542898b420a221a7c13d00e10c2e1b08794851b0a3405d42a386160a8a194c3090f2604b44768efd05ad0c8e27f809a86430d7404d430390522094210874b06450ace2068bd9103616fc142812907cd0ac618f8aa517b10a2663d8288854b12342dd40038006050c3c6427d9a5e2e1c1304241848201944028c3116490466579811915c109c60ef8d7a84d32abc0328ac084832dc40328b2884432ee4333421d9c6644ac1a741fba36a44a20e7cd0d18fe22d4330832f0fd9034e1168320815f02bc0694193a25a022a070c7c9078616fa04dc4ad0d81023e375826880eb1f5432b86551aa101260d88ba2808b0ffc0248d9705a2005c0a18d66800704f41368ddd000501063a5813b0a221d3407d80c680270dec0e7808f032601d402080fd008a0c0407080a3048209c40f681fb009a0244375841906da40ac04d8fcd0442087443282b10222065c20783bf002509c60228075142a073a070c041008a0384088809d002503860e780450602010403a819304e2103c04886eb01c210641b687b7251a08742b6803121d60efa138c0410216023c07e804504ba0904303819684db0d7432a8700842b10b43ac821511dd06fe10981be84cb194c69841279e9e41aa022c041024e0f3c0c981cf0486011442d86ae84871cbc1ca40458082049c1e780a3008a044409d808f01fa0c1c03a82430e1a136c4e2891f0146044400d823900ce00c431d84ed1742031a0c8c1cb0db201340d78190824f004c0938041021607b40f9c60706e9049e020810b008a044409d88210326073c04780fd060e01d41bc8243031e1c3432780a102d635844e2874b185a03ec720840e808b01140c981cf009a0dec5ec82fb024e0a9411086d92055049e0e781930396011412185f300820dec0f981a3024e18e431d8031205a3a2406341278082073c0c98075024e055c1d18241072e17f4402808f01fa0c1c08585771d0222d40098e830842258c2078d5906c907ce5ec8c3d009a335c73281f284c71f5432a800307cd01162f981cf03260dec131804500e108869469276824f44fc09341a98f2623ac350414786d60e8419440fb9b2e193c16d870106d60d741ac82d1002e43ac05d40d58eaa1e0a05ec8e71ba21e0c41240498c9e1dcc0a34041811e0e041328adf039e010402483eb03260dec02686d9017a2b940d78d9d01aa03ec7d6913707ca26e4136822104fa419c25684e681f701348f68fac81ab06bc0d4409181f6024406a4265811e0e040b18af3084e02f4572826515c201941ba426593b234dc0c9808f070202f4572830f039e058c579842700820dec6ce80e906c608243ee40bd839e08ec31380bc824f219c33982fb1ab90106047838102c60104132812720c50996009872f039d012600a8271009209943a581cf011e0e040b18af300ea064c1bd81af20f23c8c02681cb032336747d681910bd201c4357807719ad09c60e786eb04ca023c1c081cf02c62bcc36c8f22809309940e7808f0702058c57980490dbe1b34791404984ca023c1c0816315e6012409b8f22809301d40e782650e960c043da886f009109960e7823b017a049c0e7808f07022bc40c9837b035e058c57990a305f6428c6778fd715be1084200847880830104024c049039d026e070809a824f073c0c9823b017a219c35740758326073c1bd812700ea0c04102425d80c200c2102c04d0dd63f3415982708327023c505825d01f905ae30385770222006c09d880d1ac23c9418e89c50e961d543a9863d09da30b452a8d6d0a161a2a03ac01300ea4d5c102837b039e049c03a816b0146023c07e83070276090c385801b0222136c4e2819301fa0c1c00d81110146099426d89c5009a11dc0d19047123e006c051810b00ce15dc27688b30c7218ec51680c70db23f320c9c0a3009a07cc0858fad0aee111c0c988b3224218ec063426581460734063863b04733c940f7c577021505ae42d816b03de00cc9494075839e049c1bd807503de00cc13241ef84721cfa03ac013039e023c0938243040a09040f7807485bb18ec3a68ebc80eb055c02680fd060e04ec0a0870b06f6006c088873f031e1b64327810b03da0c0c1bf89d7104a237c64c874b081e10846d0807504e20bec3a4852505b90dfe4be8c5312aa347c4079097069615e402e8335127212a4332430383da042c243815706060d5662980a086071f144a789d718da374464c887d083a0d5449e810f821e169a16ec52909d509be4be8c530fe5081609381cf06f6081400a8265809a06bc7d691ed1112335c9494205840a004a11cc86702d63572102c1cf03df072c39641a9809a37b40f983030172132c102419f8e8206a4201852e82d70bec15a8672824f023c0e7812701fa0dfc1bc80ce824f05ac0938a0a82d7394c009414786d61c02093c1cb039d) (q (ReplayFast.packedGroup 6 0x6c3898d5a800700b4028834700061b64056837c80a3006400186d9015a0142001c02d0f16000c0b3824500f60d1c567801b16221fb44da8c5303d237544d98ba7185a26ec6c587a30c4e2d446ad801b0c9e28343c5870b0e26365c13582a71292012c758841b02e244ec744801715fa40bc0d884f706cd01ee00c801b16ae00b40b387ed136a25f40018ad90f5e26cc61689311232240c3c58245012e0b547788ea50f8a1f1c31f863d0236056c851829707fa01ec490850f118a301204bc01b00322884387833b0f8e1f2400786630912025a07fc01b084e404c63c81b50e6102461ba801481071c2c182849e805b00541ba802d01062dc40e18b6a81070564048802d002a1fb4358808304fa02b61d881cb1b3a01340c8890701fe158c00b4083815a081c4e28c2d10de0c0401b8a150e961dac4448e09034e020a103c01b101905660488003005a00544da8c531e9e056458b802f1a5e0ec40c8415980362034056c6d30e16127c3af9078812300b4056801901222dba056c01916de2854851872516d1024600c8091246d00b60168b59015a2d4c0ac86b1002a00645ab90a301420bfc4e28d93185a1d2c5ed8b2282b3006400d8d5b16ad02b65a9870b05d100b600c801b005a2ddc1178d5b16e21c2c07d8eb6810b16a45a6402d805a021404386b102ee1b0c00a90a301420bfc4e28d93185a1d2c80e40878036356a042c019005a000c11f8ad90f5e0b543f682210f8a1f1c5b4863f0c7a26d408d89311d4a021c00c823f0fda26cc61689b512322b64042807a810f006c00c850f012d021600c801b047e1fb44d98ba7185a26ec6308ad90d020a5c1f69001040e2c6c10481d30292428c5a585fd08962c1c89d87a680f7006400d815b14420d0c13588f1124a19141fe80ad010a0f2c41382c304e900b600d870b00061a041b687ed00f626d44dd89b3137a25f4629890318c230b45d38975005a056438c87171baa021c153800d158a44ec21785350c16086c56686290b5e227a006c01b0e321fb44da8c531baa1c5c1a188fd05d60b5c49b88dd054e26cc5d38c2d137631844be81e1001a092489d820b085e1e4c30587a682b3006c00c87ed136a25f4481802d13662e9c61686810f5e2c1c183913b02b204045a5833b0bfa145c54287a686db1c2c0bb82e981f6005203dc01b06a61c2c00186810fda26d44dd89b312fa314c4818c61185a00b41b68dd50e321c5c7a7834305ae237447e892d132e24dc006821b159a17f4624807b18e5086e07d8ad4801b078415e82eb0492086c006863f05d10db600c80db02b300645b7870b01f721bc36885711e8e428a04bc0970b75000e00c8af115ce0d1c5768003012220da001cae7000600641a38af08007006400d815915ce2b0c45589b30d86000c5798af11ab6006400d8aed174e30b456e8af10d021c2c24f875f01f62b7c827842706d9056600d801915ce2b0c3618af11ab6006400d8ae7158622ac4de8975136630b4361800315ba2bcc4fa8af1093e1c5c62b839702022b941fd85fd1ba2056453c840a872f2bb43af870b10de0e5a001c01915ce2bc41a38002827b16b4013400395da2b9c0ff8ac30d86006400d87ed136a314c5768af107a2419418f843707aa203c6d883eb07c604f40018aea87ab006400d8af10e16127c327875f03623c2c33643d18032006c57883d11ab50be617c801687a30064576886f15e21c2c24f875f072f15c436887b286ff3fac018436187320d84018437387ee078c76440d5803610bc06a8535115d089e00d807f1f020c2a102c01b09f9044e1bd801307820e343f28123044e0d84329865102262ae2048c1ff040a02420ffc39903fe048a182c75f01f50c0e1028a14856721bc21b8a1507320a1a102c30107620812158c3f703c6321a14fc01b0eb23e4a13fc01b18f6314c68f91071262181c6ea826b10fe16ec322848d20ad09ee00d83f918ad08f600c816326420c2401c8b1083a301845ad41a180c22da20a6c13d00073594001409d90de285418080370e1635943a5878d034218b2043c01b010e0a7c562409980322da200dc01b00330dcc00c403d92d611fa019c2d1002e069c23e4019813200f411e80cf03da02641ec827b007a0f3c0a6840f006604fc72089d91a6e0064213815f03920e0c5ee810a813300540e8801502ae00641e7827f018202743938649072e17f408585770132062a13fc015079e03f4019813f060e006406180c1013a394409d818b021607b41cb83d70aee031c327881901330e5c402840506062f644eb837f1c0900ce00a8033007a074404c8317082a456c0b04099807a00c401e8019031610dc1584019803209fc00a8019006702740184019803200f41e88030803300f41ea8033079e213c00c4033807a00c41cb803d0186026409d80c707aa18ec0858577100a3d544eb893112aa042c2bb803303da0acc07e84151b762f62159c30506120acc20743d5807a0f5401843d9807a07421eac03d07aa4d5c1e743d5807a030c04c813f018e042c09d803303da0f5408380fd060e0e5c1ebc577100a0b721eac03302c1026601e80310db20dcc3278e5102c2041c1d8804d0be6072c03b85590e5a01c4256929105f62ea448d809909d21a8c1a643d3834e11042404373806609ee01e80308033110c3f18019011609ec1dc8b890313) (ReplayFast.packedGroup 6 0x6497f43958032418a1bec01925250db600d92d28677006c52e43338036495a0c7c019031d0cc600d87888627006422b42c180360b02188c01b23250c3600c91be860b006c419430380361fba17cc01b20ad0bae00d8f2485d3006c6bf42d980363e020bfc01b02fd01a600d806883d3006c0f442d580362142162c01b1a3d0b0e00c8a54857b006c45642b580362342157c01b11690a7600d87ca852f006c459429580362552144c01b1ad909fe00d8c9884fb0064510427580362092133c01b104d094600d85be8493006c2dd42458036171211fc01b1051048600c8120847b0064583411180320442117c01915e1088600c8abe841300645b7420580322d820fdc0191695074600c8b76830f006420f417380322d5a0adc01b1029054e00c8ad882a3006458d4095803617f46168829123e1c5c38c805d01a225142178dd102f2056c264405780360ef446482d70bfa18ec02b896f130e275c783829f10520ddc0b9842e80af006c49b863b12fa015c7698955095245a43c940579262240c4be809506660cc473b8fa8807f006400d863b01fa04440a0840f06123d3c1f8898713ae3c1c14f8dcf083a020421788bb11e200fc0a8880f00ae321c4e589c5036e22d448b921302a602c20a8c01b07e20c2438c80d1069627140a88caf122e054c7fa403f8032006c08880fd081e0fc40a0803f01a2203c02b8c87139603340f18d0d0689034638c83c6807f006c1f8830901a20542006c019030e07440068b5715ce000c5a7803f16a62e2c4da8f4f162207ec864803883f7006400d81d1014600345ab8ae700062d3c01f8b53171626d40c38b230aee216c5068c5303d202dc0288dd505ae26cc5d38afd26423cec3a88acf0d5e09820c3c019001a00fc5a98003169e2e2c4da8c53168216a40c341d1801a2b9c001803f169e2d4c05b8b59252e07445a08b8b136630b45918f5506e9074600c801b18622d5c5c589b3185a20940c089b518a607a44dd898b1b16283430085a90696097c97b82d7058a24f4133403f801a00fc0308003178208f400d801901462d5c030849f164615dc45a89cb003236c45ab403f801a2d4400a800303a21fb401f89b483a3433404ec687142900fe00c801b001a2d5c0488b230aee2d64303801500062d3c50687ed0f1226cc3ab8c2d00ca027456781d115fa4c846b6803f12a90746210886f03f609820cac86f032905361cf814d24d60a141ce807083870e7c0a6836683430c1c31d82d706861e4c47881db0729056e00d857d09e6170209ec01b099100b652c8d44801b00540068003005a1ad4463815b001a216c09e800302c600b40518347165215dc0d08fb30036006435a897d0c764614330816318a6255419891928343006c1d0870d2225056e006813d000600b400c816310b606445b780a31efa056a0c8c01906120c1c58d8b071f6600e20adc01b0c762e4209ec003001a00b4030813d093e018435a81630146231c00d863b0d6a25f46298bfb1f4a006c825413d80320684006402d80322d840e881c2801b0064001802d001a418c1a38b71038602dc3f689b51366253461689bb13160dd400d8019016e18ec783897d1992064492e400d827a00341028b2e827b04f435a815b001a08240164195a2f21e6c2b7828b0329086e00d8719101e0a74330420d80361ad43f689b3185a26ec4c589b5041a0fd462b420d8036314c1f986b50c763c1c883887f0db6278a09ec13d0019082604e87ec834f21bc0d342058b5a0c0c56041a79fc214e20adc01b005a127c0ad86b51ab5056e0018b5a827b000c181825a805b00640018af1001a006400d8b610d6a18ec3f689b3185a2ddc4dd898b053e26d45108b2d005a2dbc54689c918621e240c08288805b00645b086b50fda26cc616837500322cb43528bda801b056c0168003001a0a544da897d16c62b6c8668cc913763184597801b12fa078463a8c531c56347c6ea82a7112623dc09e8250801b006400190cd005a056c14a89b5001a070c4d9894d185a26ec4c588a7003618ec783897d1992069a0e1c34716b90036001800c836b21bc3c687b30f6a15a417c400d8036433414a89b512fa33244d9894d185a26ec4c58c61001a18ec78381b5034e2b220dac01b052a26d486689bb18c226cc616897d1992003431d898b1e0e06d400d897d03c23d6c8838c531a3e24c41ba8dd5040a09ac16b860d127624dc414820d1cee05e43c985c4836b26d44be90cd199226cc4a68c2d1376262c0d3c3750323006c31d857712aa0c3413f400d8f162b440f082bd06ea0034043415b803200b400190cd20c637f45748ae115e61fb44dd898b136630b47ef89b3185a26d400d89f506ea01942bb895502b62b7416c8d6d06260c443a1415b884221bc0fd869682b315dc1ba411b988a07ec851843f0e4a0bfc2a2402d8032006c0018b610c762ddc56c8af1219a0a5416a89b5137626cc4be8903131630b414f8f07005a2dbc02f8a8d186231943c48181110500b600c8af115b22d843d78f5b0a2e1e2c0168b1b14420cec1838b07086e00645968307160e21bc0fd90f2805b0064510802d1dca1c7206dc6d10ae203ec85182b5055e1eec3b581a70d65000e00a80e7000500b61f7888c80070064016800316ee0d1c5ac40038006005204bc01901b501ee00c8b2c80070dd4001801480a3)))) (q (q (ReplayFast.packedGroup 6 0x21bc06d409d813a00c2049c00d01fa008c0638093027e0c1c02080c30d6e057c31d8a150e16044411c83748127010400680230186031c35b815f079e03f404982b3081d024e0888f4f13ae21bc01b8a1507321d2c1338421050d017e04987630f35008e0068023006100f621b8d568047003408583cf008203f40618111007a04ec0c7870d0c9e017c1ba80bb0222030c09d870d01fe057c0f08c8707d6193c0a08437063e19b41f08129050a0b3404f89ff019e008c28582c300e204e474440238e1a321c1fc857705620a9c13582d70242049c40b80ed019a008c19e41279e260af2090c5770c0e1c343e382a30cc225ec4be8c2d129a247c4ce83d101aa0a9417c40ff8222030c09d870d0c9e00bc05dc13f060e006203bcc2d129a1024467405f801a044406180fd079e00f409d870d090e063c207818b06121a747a7805f1396243c4eb8d0d1d5601dc02a813e80ef05fc07f40558c9e048a01ec04110de036c020800d0216030c08880c70c7600f41ba86070aee0154103831d1396143c8c64055801a042c02080c301fa031c01e807706ea15dc08882b10c76050402a815f03c233ac1ed8c8712f60fe46168bff129a0a5c16b806505aa0a7c151888309820be202ac00d0216010406180fd10de031c01e8077081e0dd408882b10282069c1808121019e35940a781ad080601542418399027d01de088863b0612401c4e58159055d00f600680c3018e18ec3c5810b008203f4088870b0e321c5c03b86070aee02ec090815f03c200f415a829507be0f94479813f07d61194128403d860e04fc21b886f21460bfc200803c8243285402040bb8c7602ea03bc375008101561358215060e18ec03b81a1121e261c02a40bb81fa04440a0840f031a0c2452889cb138a076c15789170afa0ca203bc29d057a0a5448a898b00ab275c66d83ed0835010600080a3001a030c08880410276136c4e2891f00ee05d405b806709da00c43278771145a015438440b18a1e12244a08e7680ef0034018800d018603f40008041027602c406381110e1a028c26d89cb06e6271448f8d0d0282193c3b8806709da28b438482c30a1601540f089a71af60fe44094055821607343b8864f0fc2055c0af8cfd0db20d3402a84cb04ca111c14785ab0176033c0268076816304440ab80a309b6272c6868c7503b61c344a8863b138a247c0a0810b00ce15dc0b58e7709120abc05989688083003412e8000807f1d2c1334001801a0f3c07e80c3022207b4000803f0276063c0bb870d00d2103c017813f060e00c40c7802f027e0444061813b0e1a042c0f683cf0c9e02c402080bd86aa275a020c321064e08fc13a8421008102c608880c302761c3400c40419cce0102054c2c5212e0d2c153406982220fc40cb8cb1027e10842c28fc2807f0004006810b03da0f3c07e811102f2030c06380310152103c35b815f0c761ac408581ed079e055c0888141037e1c6438b865d00d227644eb89051a6e314c1a583bd117a00fc09f8307052a0cf42bb80b117760532034c23f084201a40a6834b07f215dc4e2819b07c902a635b815f0d620f3c0888127027e00fe11181608003003407e80c3007e063c0d88031022204ec3868121021607b41e78157028208a44e589cd138a34344828d3706e6362c616823f07a209d41b684210e9609dc09f80bd126a00040f08ef10cc21f1439980a9064239dc18e400188120a2420e88db083623d418384870e1a0bb410c879706be157407880f300021ccc350857905d509de327813b022200bc18f815f196a269c16683eb08f611fc336839b1b3d08a6088813b0e1a02820d8c1ed079e03f4088840f0316065c1b0813e807f003408581ed079e055c0618111007e05e63408057081e020e04180310f1602844e28c2d047e10840a6857702f1020e088870b0062020c327875f0aee4cac0d8870109da092449888f313ae273c11f834908420fac1f18229064d015e1e780fd0222065c08081ff027d00fe07e8111018e18ec01f8057006206fe1dd80a1138a30b411f8421029a15dc175819b860e04f202bc3bb0c7600c402b89c5185a08fc210814d0aee04f4183829680af044438b871900620eec31d8141069609ac4748057027e0c1c10a8277033627644eb82af10ea076c0df419b87d20a2420d40578696034438b871907761e2c0e18057069101a61dd878b00d20532093cf4f121e049c3419012812b01f40cd83770c5101a606885fd0e2e1c641f483d106ee0254217896d00d10e064b889d907d20f441bb842f00d301a43144179923e1e9c0bc82508037006c1c0421580360852070c01b01c10a9600d82a485bb006c16e40bd803602f2194c01b065106a600d81a8839f006c0e7426f803609ba0b5c01b1979006600c816a8473006c11c414580320512126c0190499019e00c80668073006401c4035803200d21d6c01b07590ce600d83388817006c2784409803631b2203c01b0b11101600d85ee87fb006c22a42ed80360bb21fdc01b18610fde00d8f7887e7006c89d43ef80363ec21f6c01b1e0d0fa600d860087cf006454643e5803632ba1efc01b11150f6e00d8f1487b3006482643d7803248da1eac01b1da506ee00d81ba838300640e041ab803606aa1e8c01b14f10f2e00c88a685e3006417843c78032174a12bc01904ad0e8600c92ce872f) (q (ReplayFast.packedGroup 6 0xa63a686b9245e0f2c7a7898713ae09d4214811b0812166c349868d037a085a004c0570012058c11587ed136630b408c800915d2009c00a816315e60fec02b822b1e460cc40c087ed15d627d4023800d15c2183c00d8add023e090c561401b8c9226cc616842107760d4c18f803f1106101c385801a8013011c1dd800d004e0054313800914222c94048857700522d8c42d843d006a2bfc18380ef013a2b444da89bb13661b140ee8931052a362c5d3894d00a209ec02e82a7127e01cc03e807f0c0a053a03fca1100ba24fc03e83bd1256232416b8ad1060e15dc053807f086a34041ad80f3041604d405f8244814f28441538ad10d8a053a03ec57700fa182407a810e80e71d2c4bb91a126222d6a014c09100122c940138607005203bc8768330805302440048b250c0e20842bb8a11004e015c3aa875301de027456889b513661b146298931185a253402881e90696090402e8edb02fa24fc17c82a500ed006e0a38617002e0d640a183668013011c1dd800d0cb6009c00a86270d722e2c4da89bb1366314c4818931131630b45d381e9012201441a58103014e00a413582d702b233cc039857720220a8c00d8295025e02ac0048751125e2c047d787d1087a00ae7f0811d07c10026004802905ae0a8c1de88bd0686235c1538927158a079c07680f3005632e2055c00900520b5c15183bd117a0d0c46b82a7124e0eec32d823b03ce03b419e80ab00560de45554073971626d462981e90d7201441a5890300520a9c49386270776040c4d98ba71376262c6c58b2f15ee0c1c6d583d500e62c9c8238171015e335421a807f029d02be18383bd117a0d0c46b82a7124e22fc0f380db197203e4015c0af17ca10d2014c029005632e44fc4159812200540238627004e0eec081874b00e615dc0538b8b136a314c1a586b900a207a44d98ba7054e0b5c16980ef02b2216c21e897723424c445808ad3060e1d4414a415996122b6c07a89ae80e72cbc593885b087a01cc7d740a78c4e00341dd8103171626d4629834b0d7201440f489b3129a26ec4c58d8b12620d4c18f8437006a2cbc51282a704d60b5c49388e919e603bc56d80a72022264c3508279025e10cc0ac8605085e0b9410782ca82b315dc51286b9029e130c2d686930b4e0edc560414f885e0b94185412f8aee01f4304812f09e60912053c74b014e192408e8cb4829705b45604103971626d4629834b0d7201440f489b3185a26ec6c5874d07f63d543d18275030228041538927085e3f1408140db860e0a9c35c80db01d9011e013801500ae011c4fa816304562bcc56f87ed05320dd2023c027002a03bc04e89b51366240c7a78ba718362c4c5638b0b008e413c57a8109842247ac08f814b1fc9011e313805706a6011c084413d82da096a084c6b9171626d44dd89b318a6240c7a78d8b185a07a460d8b0b163a10243a683fb0662184444182d904f60c2a081c6b90e9a0fec198860d044e10c204eca4917162b42023d0c9020500fe1dd82b9008e220c01f4035a19200d2013c0571a5e015c5ae8aed027a0f0487d89b3174e26ec4c5809d07762b5435e89b5143200540138b71014602945818307042247ac59483d51fca047c2cf80f30b3205f46e981bb0d4224a421a40278212015c5ae8aed027a0f0487d89b3174e30b44dd898b18c2027456a86bd002a053c581821103ba08941f981ab083a20f444a8027049d053e0d7814d9fc20c9209ec057002a03bc009813d21922d9209ec057002a03bc0098aed071a2aec0b68b29039606bc39a88a91b3a01345ae8b530c761fac50c8b71012215dc09e91af086e02e414a832f065a053205cc5770c0e03a44a789d70b4e0eb425f80b91bf6007c1b3414d80ae25f462991070622003c2428365008504f62bb86070c760c249458e81055e1d5c39189cb200e0d2c068411b8c2210ac0fc40ef84860032076c34305ae235c0f388390d41036e1098dab06be03bc16940c188861f8c1cd8039063e402c2d88d3f0466411c6d0409d96ba2c5c56a86bd20a5024e1a7836681073dc412580fc80af027404f801504ba005402b8031013a024c00980c101d9015e00a83cf013a055c088868102f6015c20780830215030612a81fe813b030404e809304e6004a060c09d00c20302054c30110b20aac0f585450c41027605480db023603f404980cf071202740af411b8152036c0498013020200c206dc11b01b620da08dc0db012602a40098aeb020321bc08d40db8152024c1c683c102022adc560809307820404009837b027a036c1d9413d81260e341e08101155e004c55a863b0d6a05340f9813c829b0e34110837b10de0f0418083d3049a09bc21b8ab90e161e340ca413d93ae1a9413a410190de0c04049801314da14e40d7843f0ad220ac44491788153058405480150126004c1bd83790202103c21b819f048d02a600a80c703da042c0618157079e03f40a081110126004c0a68101081e00c431d83530f16070c0df8577027a1c5c38c89c5069602a41a48381065a0aba0a6c6eb044504e6032807a824307541f240ff860e094a06dc86f0dbe0c041e980fe8127024c4cc80da81ff1c7c0da40ed8d5228ac77c40db802a024c002c0050061024e006825d0125033664b89ec817700bc1cc81230b0a103c6a6810b0c720dd418484211d01024e0498041013f) (ReplayFast.packedGroup 6 0x241bf80228083110c7e14023808204dc004c00300620024000843d00463ebc3e8802a807f10046ec4009800600c4001840f0006000401190c9027e044407e8f4f121e0c2406380090216428c01f80cf01fe090c0af403f8e56432409f864910b6031c0d7803f02be2f0c2108bc511b100fe42d82fb03d619cc8238e688047000c01880090006055c011810b007e000c000815701460444025843d01fa030409f8235060e01340a48da703a60fac090404d8c9212ec70881451ca601bc28e8ee10cf9012e0858379007f16ac06740238012000405180030222055c02b80c7027603f40a0840f031a0c247a78a51139627144ce81d5123e042c0f680670aee05ac54084ed055e04c409986390c82190c25d81a90d4e00c4342867b05a61c2c35886e50f1e097c0af82e705ad002600180c70082030c02b80030276000407e8009081e00fc09f863b0146042c2bb830702221c34175400982221c3431d80a306120fc40858577055e272c0ad4001800204dc0044001800600c402580030222015c09d802302ce00041e7800901fa02ec09f80c3060e1c3432780198032042a025c3750001011e8758093050a00f2004c003079e015c0c780010012009c014c057000604ec063810b06ea3d542bb860713ae24c401886490bda12ec72981c70e0e3dec33e84ed05a2014c09492492395009e00180570486063a004c057031e090c0c54001801204dc00040098002000c0ab8057079e04ec07e81410222031c3a6800902be0f340c5810b03da1bfc4ec89d713b634dc6998c531b16264c808834b03d2097c25d826b05ae21d415182af0c721d4409f800f80060f3c08881c101420fac38581c70079002600183cf00ae04ec063874d0002055c0888379079219244d8870b1ca63cbc1ce40038012075c004800f045e044c001400f8012000c007811315e5003e0018013001e2b840138009026e2b9c00a83a3035e087c02b8aed13ea002400987e506f600a456f803598d203dc1568325045a43ac0a48043096e13d43604029802a0dd430385770e1a1b144af8029133a275c08d806501aa24d401a89cb138a343448f804700b609c2023c25101c20bac0828248806b015c17b402980ae314c17b402780122b8412a801500121b640568696801f000c08980088007002409b8002801b16b4110400b842226d44d9811f052a2e9c3a783c506bd002602b8009041208141178015001608841c68b8b13662e9c01381530052003401f823d0422095a006c0290012009c0a9805704120814117800b04420e345c589b3185a26ec4c5800d0d7209f400a83e703a20cc41338181006a08f403d8f550812003a01acba7185a0e341838211033206ac7f280eb060500a6004802702a6015c1048205045e002c110838d171626cc5d38015061a026403d90c901fe08f2007c1d10412081435c800e804f0024117800b04420e34077401b8b5a01ea005c05700120824102822f04fa005400583c102a602744d98ba700360eec013885b007e064411e810900f5009e00d805700120824117800b078202744d98c2d001a054c10286b904fa00541f381d10662099c0c0807b0c0e102408f800f0479006e02b8009041208bc00583c1013a054c102827d002a05441868309014a08f48f5842500f61b2c19d400b8486002a007c01b0131002e004805704120054117800d00f6009c009803f07ce07440058173040a1ae413e800f130e275c1e3859b04e9003e31d897d052a0cbc330870f06ea003c26083ae804f00240a88243001201ec1d88015035e0034009851f040a05cc31d822f0612015c10483e703a2002c16e8e910b36261c4e4400b82e608142cb8595139234d413a4009802a00241bd801300522ba41e0838d156e06bc0058b6310b6110c67b803f058e0bec0b78186801700a400a800900262ba41e0813d00520054004801315d20f041c68ab7004e2d3c386800b06ea10dc59281af00ae36740268735039622a405c8c5302b62d6c1f58da70cda007c06c400b804e00a45a7870d002a0024574838d156e015c05b801307822c940d7838b0c4e2c4c17883091e9e1a744ce89d7139627142048eab0236343448289170836020420e842f1b3a1cd447a894711e224f407480cb067e078c0ed82ed0f2e1e3c0258059058206dc1a280b51f2a002c411807680530024009801500ae00a401a8ae10b5a2aa40d7814d002a058c02b816d072900d600a802902c6015c1ca802715e63c8c4fa86b915be2b841218ac306ea0464303857713b2275c6998c53126240444c9877f04a204cc3224029804e0024009801507820e340488029006a00fc5978577008e052c5ac40478d7218ec38681cf1396056c1968335024d00fe8648038806b00241e08243004e1ae400483c1071a024401484870e9a004c21b80150c4e015c98183a1141a2f6c303857713b2275c4ed8c6718a6362c6ce804d03d20d2c07485a7097e130c6fd830b21d60b8c4ff402980120e341e08013002a00a401a8047029500d600a80270012004c01480910782015c01a8577007e011e42d87e30886022c1dc8b8905ea062201fcb1d20622d6431d870d052e0ea201ac3c107960e1442d81af032500a604880090782009c0098015005200fc4eb8f55006900fe01f83c0805320841c5801306a6015c014403f82da093201ac16d0709))) (q (q (ReplayFast.packedGroup 6 0x4c00a4043820e000201dcadb071e2b02010caad070e2bd2006c001062e0e7c284400b801a008400580e7012d00360058137004200ec10481d102e62e1c4d98c2d00a600341898138801b000400587e500a6008401d820902e62e1c4d98c2d03a2026402a807b00ca1084623812500860032029c021007608240b98b8713662e9c61681d102a2014c11e8e411d6a167403d40538042002c04c802d86ae00b201dc00b026e0004010817303a2002c029811702a622ac4d98c2d013e07ec01d8c4906260e4400780570096052201dc357004205cc0a988ab13662e9c616878b02a2002c3408057007608f202bc0010722015a029c0010042002c07d805900020e4400780c50522012c0a4805280b3001c1eb40578522014e00087e512210136000864f073e1c0c1368fc9063647040728283011100ee187842707ee05fc182402d8d220002010c00b03ae0082014c0010db21f84327877119fa0994265823680430004010870b0052002c09b811702ee021a010c02100761362010c091009a00ec014800b026e00840bb87ed13662e9c8eb8d2f237600b414c80cd1d690086000800b0db2005402887d70fa20c6c85184cb013638a4010841105f61bf415b405190060002026c03b0002002c3278123009e0e440148137008f0054023804b2356428c2f480890b22104441a84cb09c618c431981b880971f940694047800204dc1c88317076a46ac04485910996139a01dc0010052002c0038001074e0c5c1df84cd0fca34fc0838137046206cc0bb83eb08223f4417980468053002c04f8014801f000418b808d05dd002e005801b002a003c012c001000e041c150400b8002003c0128015001600a40038243009e00ec35882c88077000400780150016010401282430052001c3f68b1515722d6c4d98ba70075010600084bb26ba428a014c00110b600a4020400b804a003c00a804b009a002c1a38b4e8017003c0128015009602dc3f6804d136a314c02880a312fa33240058faf07f9002e00087d10bd20d1c2848afd16462b3c187800a80a30d1c588404d8002001c0128d2e8097000405b885b0722110c7d982cf08f60fac023c7ed18aa0c42021c00101c60da48d54025801e018404c80151332009201dcb0115a62c9c1878252804b003c030802516b5009e0368014804b003c030849f080a0004007802700761ad40368007004900ee0078061093e021a013c061093e10140008273062e0afc52680a8801f003c10281d1012200ec1f382090d720cc4303807a8037006c110400f801e009c58e809100762dac5b18b71171640f4512872f15b6010c584830f165e002e2bb800a804f0004007802700760244023804b0fda001c703825a809726cc0168c2d084e0902023c015001e010e0008391062e3984020c3dd0d1100ee007803593320052017c07915a900b64fc8299160500a60008391062e01ac20981650726352a013c00f004e1fb45858b13136630b400a83751eaa266458b402780022c4c35e86b9158e00ec58b402380020e9c0fe400f801e05cc10286b50c7601ec0e881510fda26d44d98931185a02442bb860700ca038414a400f8002009c0078b230b5a001c55a400f8006009c0118b63144a2cbc58e8b090c761ad418787ed136a26cc19d897d18a60a545d38adb043615d42bb802d042621d446a81e517f631d4385849f16e2003c1f58348804700040138029164a16b401140278002009c0488015005e207c866402f80022d645a78b23002a181c1c883171cc20cc43a58b51252e359443785611819009e013802f16c60004048803514221fb414c8b5d16b6096c0808014806b4334083825a805f00a4597808500022cbc0fa91d48053009c35a87ed136a25f4664820d0121009e5858015000207d48dc4023800e2ada010c1f70001004e40f8000801f00041d28075001e1f44751850906b24932007c001074a01d418087d91c760c6c086835d249a023a004c001062e3dac71980892355000e195800180ae000c00080130012003c010858b0082057c05280828043000c1e7800f0012000400980fd0042020c05d815e8043015c0008013001e1f94004837b000606bc01080350315008600183cf001e00240008013017603f2007c0090002004c001800f000600040108083004e057a010c0090006015c1e780210002004c0b680290315008600180090002004c02b818f001f43240184009801e04dc004400f8012000c02b8001002604ec08880c3001e028c26d89cb138a343448f80670042161402040218222015c09d80c30e1a03f40af81771de2102c058400f8006044402b813b01861c340008013001203f41e781ed001e020c0af802f00d2103a007c0030002004c00487e500ae0dec1e1818b01ee31a41568031045a052419180428013003c001800900620004009837b02c216c432487e308860de417080c10eee438c727854b00422fac06e8b8506e1003e00181110012028c0638057000204ec07e80c30c76136c09589c5065e042c2bb82968013000c0638057031e015c001813b079e1d340ab8001002603f4088810b03da1bfc4eb84bb1e9e103c21b80091e5e15dc018870b1e4e19240e340098006044407e83cf02161bfc4eb8f4f081e314c00080130012020c1e4815f0c92011c39489b0801312ec00080130c2a003a000c0030002) (ReplayFast.packedGroup 6 0x26c00f85fd1c82275c62990e124620ff438583eb0ebe1ff405d401f800e0054009800f027e024c20783cf084e031400f81ed19620fac05a401f800e001438580310ebe0132009c007000a034c018400f801e0016003825d00090026003813f081e072480b8915053900160038005000e007c004801300420324018857100d621bc71990a30bda017c17f80568027001c01980308013001c207801f0012031c061863b079e0314067810b0aee004c0af8021027e0724213838307dd0086062804f00f60172009c01f002600da00fc01f0126058200fc007079e00240ab85fd0f16018c00f81ef0389007e003801502be103c1e781570bfa031c061863b003e033c056810b07d615dc86889cb138a0abc616891f01c209fa00fc007002a006c06186b7081e17f431d80211e5e09d46b187190e2e27644eb83f51a6624c416b918b13261a343c98363003d0086003840f0bfa1d5c3ac801f000e005400d87590eae030c35b85fd0c7636c487089cb138a275c686891f1b9e08fc5fd80e10076107200fc007002a006c06187190e2e007c4eb89dd18a625d48128095015d007e00a801b0e2e1c646e7823f06720bf436d89cf033a22c2004c3750011003600380308013001c004800d01a200c2006c0770013001c004813f081e055c06183cf018e018c0af86b70422042c0f688df038a276469b8d3320d2168c6504009801a001c1ab807300f6020c00e8031001235943e6839f011a023c0388fc905fe3dec065401d81160e7c046401b800e050200ac111000f007409b80a100360084050801b02ee0074003807d0029007600e801b000e01fc01a802e803b001c00d809d2199006e00d800700fe009421e80bf00a60b340558059014600e442d829308fe057400e801f0112025c851403980b6006c003807f004a10f405f8053059a011c01c8e5d015604a405187ed136a24c4593816b1689011e21e80ab00b201ac3248da701aa011c0249047105e060c81b404780d6399a012c02506f6006c02d800700d601fc0418e5d008e0302012c01b026e1fb44d98c2d00a600940348333164e17fc3038375168901a65b58025804a006a029c03500350096003807f004a001c06f805900b602c403d84370cda0a04513836e804b0324012403390de037c02c8053006500ee0ec8793052d006e01d805b003500ee01d80a100d21f9402d800700b201ec058843718d23f242fa406980d2021a066c06b00a101f6327875f2656428a034c015013e00ee050807d000e00ec01c8069010f016c72e808704c101f603e803a810f016c1a38d2e80fb001c0358059015610f46d3803f019a011c35640698076018424f80a100b6001c01c8e5d080900ee050807d093e021c202805b00d200ea043c07d093e028400a808700b6013c1bd805d1cb901f602d807d01b903461ab806b00b200f406480db01ae3f2406c40af81a210ba03ec05b0142001c01e8e5d01be016403580c91c66017c3c68017080a1c2c16d81490112035c04080cd1f9200fc382854108c1017e02c80af08760a3201ec059007a3f24058403380fa0c0401981ad1aca017a06fc439051602fa06ec3d90b5a0f2a050c007013b02743b2407780d60e7c050402f80ee00ba06dc06b06ae1f6206cc65704c5000622e8000808b011400040d7843a0002024c0490001018e031800081ab383c00040d3822a0002066c2010001032e0c28000818b07d4000401180220002060c689000102fe4438000817705a400040b98b6a000205ac2310001000e001831481633bdc00040af85360002056c7db000102ae62680008113022400040a983660002053c31b0001029612c800081431424000409d9a3a000204dc2bb000102663388000812f48640004093a4660002048d1dd0001023e41a8000811b31f4000408ba2b60002042cf910001020e7308000810328e4000407f975e000203ecc43000101ee1c8800080f3038c0004073862e0002035c319000101661ff800080a70e940004027874e0002012c0010632192411a92e51c1d00861548b50801700041d383ff0146313421e88871f920b341a8847901be068c06b40078002001c010800b004a3974221837b002a216c167820308f50096003802500290086000805300420eac397800b004e2c02010c00703ae0082013c38715710086029800b004e01cc02c806b004238f48e7863b224a1c3400380a300160e1c1878aaf0aee0baa039c0730029009e013800680ef1ae4876406d8ee60dac5164007800201b4005837b00b6397418b8e61000e1a24023c5e90029001e000806d0016016c72e804f0076001c1bd804700d101d600090a30bd2104441a84cb1c5a18c4319848e80d301a4981838f02a901b6000800b00a60054039806b000e38f40368337239e1c3472380a1138a30b4892800b00a600540398e470042109c1c3806d04d201bc55c40218042002a036c053002a001c0058073048601b2039c1a5000101be0008321073e4032036c397070e0f62035c23d070e0882034c153071e088202bc78d1aca1ee2003c0010016015c003800b00ae016c027801506f601760008561214617a420891a3106a3e7c21f81f10b22232c044405b800207d400a4007800e397202bc01500a600de180886f006e1bac6a7805680b32adc1c38afe80af000463e8fb91c3a459c16f895a80a7)) (q (ReplayFast.packedGroup 4 0x222008c0a9107e02b2005c0070026005400d85770c0e030c38684db1e5e43844e2875313ae247c03282510e460384099873305d500260008007081e0f3c19080a70012007406740098002001c085802d027e000c0af80f107060d041ba8156800700040148003000e042c02180cf0b5603340ab4003800e103c1e7800b027e109c0038009079e042c00a8003017a0192005c0550001002603780008007004c00a8001000e1c2c38680a50185000600380310002010400f4001800e031c00080030042030c31d810b0016001c09f815f0422001c7d787d1014615dc09f85e90bda004403880cf070603c4004843d007d002e0098015000e001408580c30e1a028c0ab85ab0472033c00581c880070084003810b0086033c2d581571f5e1f440284001804201cc03d90c90172000c324872f012216c41198085013212ec00040038026001400380150036008405190c902ae0d4c06380c3016e04ac38684db0c762714174891f0046057c0ef81d90216019c2bb816b0a1e1224175812d0166000a011c0212192018a010c0070062001400380210082063a010c007000a063c00fc02302c1004e00280070275003e3e3865e800b001409b800f013e0012007c161001e0184006400f800e0054007813f0126103c0628157004e01e400283cf0026) (ReplayFast.packedGroup 3 0x1a000409b800100063fac00a8013000e000400280030146030c26d89c5123e1dc4327806709da2e8429582c28007001400a8013000e00041e7800b0012042c303801102ae030c386800302ee057c049803d019e013c09f8383002e108416880651f7e13342b289d912f6138c69b84a5001e2f7200bc06b005500460038013002a002406184db138a001c1e7806b021615dc02c853a801700041908001000a002432780df008a017c00b806d06f900260008013000a001c00a8009081e0f3c061870d0c9e002c09f81c90031002e0038001000a0f3c001807300f6042c00581570022012c027808100ea)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h96 h100 h106 h107 h110 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3111 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,(R Z3919 u107 107),Z894,Z894⟩,(R u96 Z1509 96),Z2390⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3325,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,(R Z3996 u107 107),Z1035,Z1035⟩,(R u96 Z1638 96),Z2594⟩,⟨⟨Z512,Z3563,Z512,Z512⟩,⟨(R u96 Z1207 96),(R Z4072 u53 53),(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1892,(R Z2747 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3780,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1379,(R u121 (R u106 Z2096 106) 121),Z2854⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z3935,Z928,Z928⟩,Z1534,(R Z2430 u107 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4012,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1684 65),Z2639⟩,⟨⟨(R Z576 u108 108),Z3598,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1257 121),(R Z4124 u107 107),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1944 70),Z2781⟩,⟨⟨(R u96 Z768 96),Z3829,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1410,Z2181,Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3259 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z956,Z3952,Z956,Z956⟩,(R u96 Z1566 96),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z405 65),Z3425,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z4031,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1760,Z2660⟩,⟨⟨Z619,Z3661,Z619,Z619⟩,⟨(R Z1295 u58 58),Z4140,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1988 71),Z2801⟩,⟨⟨(R u65 Z821 65),Z3866,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1431,(R Z2300 u46 46),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u96 Z3303 96),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z3974,Z992,Z992⟩,(R u96 Z1618 96),(R Z2563 u58 58)⟩,⟨⟨(R u106 Z460 106),Z3509,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1158,(R Z4053 u107 107),Z1158,Z1158⟩,(R (R u100 Z1846 100) u108 108),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z667 70),Z3735,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1347 u59 59),Z4156,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z2034 u36 36),Z2834⟩,⟨⟨Z860,Z3896,Z860,Z860⟩,(R Z1476 u125 125),(R u110 (R u106 Z2361 106) 110),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3124 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3923,Z898,Z898⟩,Z1513,Z2395⟩,⟨⟨(R u71 Z308 71),Z3333,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z4000,Z1043,Z1043⟩,(R u1 Z1647 1),Z2610⟩,⟨⟨Z527,Z3569,Z527,Z527⟩,⟨(R u57 Z1223 57),Z4076,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1902 u69 69),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3787,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1389,(R u121 Z2109 121),Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3234 u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z3939,Z935,Z935⟩,Z1549,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4016,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1715 u36 36) u42 42),Z2643⟩,⟨⟨Z580,Z3609,Z580,Z580⟩,⟨Z1263,(R Z4128 u107 107),Z1263,Z1263⟩,(R u70 Z1950 70),Z2785⟩,⟨⟨(R u96 Z777 96),Z3837,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1414 96),(R u44 Z2229 44),Z2899⟩⟩,⟨⟨⟨Z141,Z3291,Z141,Z141⟩,⟨Z973,Z3962,Z973,Z973⟩,Z1571,(R u121 Z2519 121)⟩,⟨⟨Z417,Z3446,Z417,Z417⟩,⟨(R u7 Z1130 7),(R Z4038 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1773 100),Z2675⟩,⟨⟨(R Z628 u69 69),Z3690,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1317 u122 122),Z4144,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1997 71),Z2805⟩,⟨⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1453,(R u110 Z2304 110),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3307,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z3978,Z999,Z999⟩,(R u96 Z1622 96),Z2568⟩,⟨⟨Z474,Z3517,Z474,Z474⟩,⟨(R Z1184 u32 32),Z4057,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R (R u100 Z1850 100) u108 108),Z2691⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3756,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨Z1356,(R Z4160 u53 53),Z1356,Z1356⟩,Z2045,Z2838⟩,⟨⟨Z870,Z3901,Z870,Z870⟩,(R Z1480 u125 125),(R u110 (R u106 Z2366 106) 110),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3181 u46 46) u58 58) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3927,Z907,Z907⟩,(R u96 Z1518 96),Z2401⟩,⟨⟨(R u71 Z312 71),Z3351,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4004,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),(R Z2618 u59 59)⟩,⟨⟨Z554,Z3575,Z554,Z554⟩,⟨(R u57 Z1231 57),Z4083,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1915 6),Z2766⟩,⟨⟨(R u71 Z729 71),Z3816,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1402 96),(R u110 (R u106 Z2161 106) 110),Z2882⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3243,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z945,Z3944,Z945,Z945⟩,(R Z1555 u32 32),(R u110 Z2475 110)⟩,⟨⟨(R u1 Z377 1),Z3401,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1100 70),Z4023,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u106 Z1724 106),Z2647⟩,⟨⟨Z596,Z3620,Z596,Z596⟩,⟨Z1274,Z4132,Z1274,Z1274⟩,(R u7 Z1965 7),Z2790⟩,⟨⟨Z787,Z3854,Z787,Z787⟩,(R u96 Z1418 96),(R u44 (R (R Z2244 u36 36) u42 42) 44),Z2904⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3295,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z977,Z3966,Z977,Z977⟩,Z1576,(R u121 Z2528 121)⟩,⟨⟨Z433,Z3477,Z433,Z433⟩,⟨(R u71 Z1144 71),Z4042,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1798 u107 107),(R u100 Z2679 100)⟩,⟨⟨(R u6 Z635 6),Z3719,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),(R Z4148 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2003 71),Z2813⟩,⟨⟨(R u65 Z837 65),Z3879,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1457,Z2315,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3311,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z3982,Z1003,Z1003⟩,(R u96 Z1628 96),Z2580⟩,⟨⟨Z484,Z3524,Z484,Z484⟩,⟨(R u96 Z1191 96),Z4061,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1857,Z2729⟩,⟨⟨Z686,Z3760,Z686,Z686⟩,⟨Z1370,Z4164,Z1370,Z1370⟩,(R u100 Z2054 100),Z2843⟩,⟨⟨Z876,Z3905,Z876,Z876⟩,Z1488,(R u110 Z2371 110),Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u110 Z3198 110),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z3931,Z921,Z921⟩,(R u96 Z1523 96),Z2416⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3372,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4008,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1676 65),Z2626⟩,⟨⟨Z565,Z3591,Z565,Z565⟩,⟨(R u121 Z1249 121),Z4087,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1935 70),Z2771⟩,⟨⟨Z739,Z3825,Z739,Z739⟩,(R u96 Z1406 96),(R u44 Z2174 44),Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3255,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z3948,Z950,Z950⟩,(R u96 Z1562 96),Z2488⟩,⟨⟨(R u65 Z396 65),Z3413,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,(R Z4027 u53 53),Z1110,Z1110⟩,(R u100 Z1731 100),Z2652⟩,⟨⟨Z609,Z3641,Z609,Z609⟩,⟨(R Z1291 u58 58),Z4136,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1974 7),Z2794⟩,⟨⟨(R u1 Z800 1),Z3861,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1425,Z2276,Z2909⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u96 Z3299 96),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,(R Z3970 u53 53),Z981,Z981⟩,(R u96 Z1614 96),Z2537⟩,⟨⟨(R u106 Z451 106),Z3500,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1152 71),Z4046,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1832 100),(R u100 Z2683 100)⟩,⟨⟨(R u6 Z647 6),Z3727,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1339,Z4152,Z1339,Z1339⟩,Z2013,Z2824⟩,⟨⟨Z849,Z3883,Z849,Z849⟩,Z1465,(R u110 Z2357 110),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3320,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R (R Z1029 u5 5) u53 53),Z3986,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,(R u96 Z1634 96),(R Z2589 u122 122)⟩,⟨⟨Z496,Z3547,Z496,Z496⟩,⟨(R u96 Z1198 96),Z4068,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1884,Z2738⟩,⟨⟨(R u7 Z700 7),Z3767,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1374,(R u57 Z2078 57),Z2847⟩,⟨⟨Z884,Z3909,Z884,Z884⟩,Z1500,Z2382,(R (R Z3101 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3112 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z895,(R Z3920 u107 107),Z895,Z895⟩,(R u96 Z1510 96),Z2392⟩,⟨⟨(R u71 Z301 71),Z3327,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z3997,Z1037,Z1037⟩,(R u96 Z1639 96),Z2601⟩,⟨⟨(R Z522 u107 107),Z3564,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1212,Z4073,Z1212,Z1212⟩,Z1895,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3783,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1383,(R u121 (R u106 Z2098 106) 121),Z2855⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3231,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z3936,Z929,Z929⟩,Z1545,(R Z2433 u107 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4013,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1687,Z2640⟩,⟨⟨(R Z577 u108 108),Z3602,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1258 121),(R Z4125 u107 107),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u110 (R u70 Z1946 70) 110),Z2782⟩,⟨⟨(R u96 Z771 96),Z3830,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1411,Z2185,Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3260 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z962,(R Z3959 u107 107),Z962,Z962⟩,(R u96 Z1567 96),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z408 65),Z3427,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1126 7),Z4032,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1763,Z2662⟩,⟨⟨Z622,Z3663,Z622,Z622⟩,⟨Z1298,Z4141,Z1298,Z1298⟩,(R u71 Z1991 71),Z2802⟩,⟨⟨(R u65 Z824 65),Z3868,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1440,(R Z2301 u46 46),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3304,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,Z3975,Z993,Z993⟩,(R u96 Z1619 96),(R Z2565 u58 58)⟩,⟨⟨(R u106 Z463 106),Z3510,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨Z1163,Z4054,Z1163,Z1163⟩,(R (R u100 Z1847 100) u108 108),Z2688⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3737,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R Z1348 u59 59),Z4157,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u100 Z2038 100),Z2835⟩,⟨⟨Z863,Z3897,Z863,Z863⟩,(R Z1477 u125 125),(R u110 (R u106 Z2362 106) 110),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3158,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,Z3924,Z900,Z900⟩,Z1514,Z2396⟩,⟨⟨(R u71 Z309 71),Z3335,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4001,Z1045,Z1045⟩,(R u1 Z1649 1),Z2613⟩,⟨⟨Z529,Z3570,Z529,Z529⟩,⟨(R u57 Z1225 57),(R Z4080 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1905,Z2753⟩,⟨⟨(R u71 Z723 71),Z3789,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1390,(R u110 (R u106 Z2148 106) 110),Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,Z3941,Z937,Z937⟩,Z1550,(R u110 Z2464 110)⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4017,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1720 100),Z2644⟩,⟨⟨Z584,Z3610,Z584,Z584⟩,⟨Z1269,(R Z4129 u107 107),Z1269,Z1269⟩,(R u110 (R u70 Z1951 70) 110),Z2786⟩,⟨⟨Z778,Z3839,Z778,Z778⟩,Z1415,(R u44 Z2230 44),Z2900⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3292,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z974,Z3963,Z974,Z974⟩,Z1572,(R u121 Z2522 121)⟩,⟨⟨Z421,Z3469,Z421,Z421⟩,⟨Z1132,Z4039,Z1132,Z1132⟩,(R u100 Z1775 100),(R u100 Z2676 100)⟩,⟨⟨(R Z630 u69 69),Z3696,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1318 u122 122),Z4145,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1999 71),Z2806⟩,⟨⟨(R u65 Z832 65),Z3876,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1454,(R u110 Z2306 110),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z3308 96),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3979,Z1000,Z1000⟩,(R u96 Z1623 96),Z2570⟩,⟨⟨Z477,Z3519,Z477,Z477⟩,⟨(R Z1187 u32 32),(R Z4058 u53 53),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R (R u100 Z1851 100) u108 108),(R u100 Z2692 100)⟩,⟨⟨(R u70 Z676 70),Z3757,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1360,(R Z4161 u53 53),Z1360,Z1360⟩,(R u100 Z2048 100),Z2839⟩,⟨⟨Z872,Z3902,Z872,Z872⟩,Z1481,(R u110 (R u106 Z2367 106) 110),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3182 u46 46) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z3928,Z913,Z913⟩,(R u96 Z1519 96),Z2404⟩,⟨⟨(R u71 Z313 71),Z3352,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),(R Z4005 u53 53),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),(R Z2619 u59 59)⟩,⟨⟨Z555,Z3577,Z555,Z555⟩,⟨(R u57 Z1232 57),Z4084,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1918 6),Z2767⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1403,(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3245,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z3945,Z947,Z947⟩,(R Z1557 u32 32),(R u110 Z2476 110)⟩,⟨⟨(R u1 Z385 1),Z3408,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1102 70),Z4024,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,Z2648⟩,⟨⟨Z599,Z3632,Z599,Z599⟩,⟨Z1275,Z4133,Z1275,Z1275⟩,(R u7 Z1967 7),Z2791⟩,⟨⟨Z792,Z3858,Z792,Z792⟩,(R u96 Z1419 96),(R u44 (R (R Z2245 u36 36) u42 42) 44),Z2906⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3296,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z3967,Z978,Z978⟩,Z1578,(R u121 Z2529 121)⟩,⟨⟨(R Z443 u42 42),Z3479,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u71 Z1146 71),(R Z4043 u53 53),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1828 100),Z2680⟩,⟨⟨(R u6 Z638 6),Z3721,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1322,Z4149,Z1322,Z1322⟩,(R u71 Z2004 71),Z2814⟩,⟨⟨Z840,Z3880,Z840,Z840⟩,Z1459,Z2320,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3317,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3983,Z1004,Z1004⟩,(R u96 Z1629 96),Z2583⟩,⟨⟨Z490,Z3540,Z490,Z490⟩,⟨Z1193,Z4062,Z1193,Z1193⟩,(R (R Z1875 u5 5) u53 53),Z2730⟩,⟨⟨(R u7 Z694 7),Z3761,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1371,Z4165,Z1371,Z1371⟩,Z2061,Z2844⟩,⟨⟨Z878,Z3906,Z878,Z878⟩,Z1490,(R u110 (R u106 Z2372 106) 110),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u110 Z3200 110),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z3932,Z924,Z924⟩,Z1525,Z2418⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4009,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),Z2627⟩,⟨⟨Z567,Z3593,Z567,Z567⟩,⟨(R u121 Z1251 121),Z4088,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1938 70),(R Z2776 u53 53)⟩,⟨⟨Z746,Z3826,Z746,Z746⟩,(R u96 Z1407 96),(R u44 Z2175 44),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3256,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z3949,Z951,Z951⟩,(R u96 Z1563 96),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z399 65),Z3415,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4028,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u106 (R u100 Z1733 100) 106),Z2654⟩,⟨⟨Z612,Z3642,Z612,Z612⟩,⟨(R Z1292 u58 58),Z4137,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1976 7),Z2796⟩,⟨⟨(R u1 Z806 1),Z3862,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1428,(R Z2297 u46 46),Z2910⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u96 Z3300 96),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z3971,Z986,Z986⟩,(R u96 Z1615 96),Z2541⟩,⟨⟨Z453,Z3501,Z453,Z453⟩,⟨(R u71 Z1153 71),Z4047,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1837 100),Z2684⟩,⟨⟨(R u6 Z650 6),Z3729,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1344 u59 59),(R Z4153 u53 53),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2019,(R Z2829 u53 53)⟩,⟨⟨Z854,Z3884,Z854,Z854⟩,Z1466,(R u110 Z2358 110),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1031,Z3987,Z1031,Z1031⟩,(R u96 Z1635 96),(R Z2591 u122 122)⟩,⟨⟨Z501,Z3548,Z501,Z501⟩,⟨(R u96 Z1200 96),Z4069,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1886,Z2739⟩,⟨⟨(R u7 Z701 7),Z3775,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1375,(R u57 Z2080 57),Z2849⟩,⟨⟨Z886,Z3910,Z886,Z886⟩,(R Z1502 u32 32),Z2383,(R (R Z3102 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z3117 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z896,Z3921,Z896,Z896⟩,(R u96 Z1511 96),Z2393⟩,⟨⟨(R u71 Z302 71),Z3328,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z3998,Z1039,Z1039⟩,Z1640,Z2606⟩,⟨⟨(R Z525 u107 107),Z3566,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1216,Z4074,Z1216,Z1216⟩,(R Z1900 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3784,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1384,(R u121 (R u106 Z2100 106) 121),Z2856⟩⟩,⟨⟨⟨Z35,(R (R Z3232 u59 59) u64 64),Z35,Z35⟩,⟨Z931,Z3937,Z931,Z931⟩,Z1546,(R Z2434 u107 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4014,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2641⟩,⟨⟨(R Z578 u108 108),Z3603,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1260 121),(R Z4126 u107 107),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1947 70),Z2783⟩,⟨⟨Z772,Z3833,Z772,Z772⟩,(R u96 Z1412 96),Z2188,Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z966,(R Z3960 u107 107),Z966,Z966⟩,(R u96 Z1569 96),(R Z2511 u53 53)⟩,⟨⟨(R u65 Z411 65),Z3441,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1127 7),Z4033,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1768 u36 36),Z2665⟩,⟨⟨Z625,Z3670,Z625,Z625⟩,⟨Z1301,(R Z4142 u53 53),Z1301,Z1301⟩,(R u71 Z1993 71),Z2803⟩,⟨⟨(R u65 Z826 65),Z3873,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1450,Z2302,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u96 Z3305 96),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z995,Z3976,Z995,Z995⟩,(R u96 Z1620 96),(R Z2566 u58 58)⟩,⟨⟨(R u106 Z466 106),Z3512,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨Z1170,Z4055,Z1170,Z1170⟩,(R u100 Z1848 100),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z670 70),Z3739,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1354,(R Z4158 u53 53),Z1354,Z1354⟩,(R u100 Z2042 100),Z2836⟩,⟨⟨Z866,Z3898,Z866,Z866⟩,(R Z1478 u125 125),(R u110 Z2363 110),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3179 u46 46) u58 58) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z3925,Z902,Z902⟩,Z1516,Z2398⟩,⟨⟨(R u71 Z310 71),Z3339,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z4002,Z1048,Z1048⟩,(R u1 Z1653 1),(R Z2615 u59 59)⟩,⟨⟨(R u44 Z531 44),Z3572,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1226 57),Z4081,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1909 6),Z2764⟩,⟨⟨(R u71 Z726 71),Z3791,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1391,(R u110 (R u106 Z2150 106) 110),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3237 u59 59),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z939,Z3942,Z939,Z939⟩,Z1552,(R u110 Z2465 110)⟩,⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4018,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u106 (R u100 Z1721 100) 106),Z2645⟩,⟨⟨Z590,Z3611,Z590,Z590⟩,⟨Z1270,(R Z4130 u107 107),Z1270,Z1270⟩,Z1958,Z2787⟩,⟨⟨(R u96 Z781 96),Z3840,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1416,(R u44 Z2233 44),Z2901⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3293,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z975,Z3964,Z975,Z975⟩,Z1573,(R u121 Z2523 121)⟩,⟨⟨Z424,Z3470,Z424,Z424⟩,⟨(R u71 Z1139 71),Z4040,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1778 100),Z2677⟩,⟨⟨(R Z631 u69 69),Z3716,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1319 u122 122),Z4146,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2000 71),Z2811⟩,⟨⟨(R u65 Z834 65),Z3877,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1455,(R u110 Z2311 110),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z3309 96),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3980,Z1001,Z1001⟩,(R u96 Z1624 96),Z2571⟩,⟨⟨Z478,Z3521,Z478,Z478⟩,⟨(R Z1189 u32 32),Z4059,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1852,(R u100 Z2693 100)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3758,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1365,Z4162,Z1365,Z1365⟩,(R u100 Z2049 100),Z2840⟩,⟨⟨Z873,Z3903,Z873,Z873⟩,Z1486,(R u110 (R u106 Z2368 106) 110),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3183 u46 46) u58 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,(R Z3929 u53 53),Z916,Z916⟩,(R u96 Z1520 96),Z2410⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3353,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),(R Z4006 u53 53),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1673 65),(R Z2620 u59 59)⟩,⟨⟨Z556,Z3579,Z556,Z556⟩,⟨Z1237,(R Z4085 u53 53),Z1237,Z1237⟩,(R u6 Z1921 6),Z2768⟩,⟨⟨(R u71 Z732 71),Z3823,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1404,(R u44 Z2171 44),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3247,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z948,Z3946,Z948,Z948⟩,(R Z1558 u32 32),(R u110 Z2477 110)⟩,⟨⟨(R u1 Z386 1),Z3410,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4025,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u106 Z1727 106),Z2649⟩,⟨⟨(R Z601 u5 5),Z3633,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1280,Z4134,Z1280,Z1280⟩,(R u7 Z1968 7),Z2792⟩,⟨⟨(R u1 Z795 1),Z3859,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1420 96),(R u44 (R (R Z2247 u36 36) u42 42) 44),Z2907⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u96 Z3297 96),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z979,Z3968,Z979,Z979⟩,Z1579,(R u121 Z2531 121)⟩,⟨⟨Z448,Z3488,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4044,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1829 100),(R u100 Z2681 100)⟩,⟨⟨(R u6 Z641 6),Z3722,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1328,Z4150,Z1328,Z1328⟩,Z2005,Z2815⟩,⟨⟨Z845,Z3881,Z845,Z845⟩,Z1460,(R Z2328 u125 125),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3318,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3984,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1630 96),Z2586⟩,⟨⟨Z493,Z3545,Z493,Z493⟩,⟨(R u96 Z1194 96),Z4063,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1879,Z2733⟩,⟨⟨(R u7 Z695 7),Z3762,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1372,Z4166,Z1372,Z1372⟩,Z2064,Z2845⟩,⟨⟨Z880,Z3907,Z880,Z880⟩,Z1491,(R u110 (R u106 Z2374 106) 110),(R (R Z3099 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u110 Z3204 110),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z3933,Z925,Z925⟩,Z1526,Z2422⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z4010,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1681 65),Z2629⟩,⟨⟨Z574,Z3595,Z574,Z574⟩,⟨(R u121 Z1252 121),Z4089,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u110 (R u70 Z1940 70) 110),(R Z2777 u53 53)⟩,⟨⟨Z752,Z3827,Z752,Z752⟩,(R u96 Z1408 96),(R u44 Z2177 44),Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3257,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z3950,Z952,Z952⟩,(R u96 Z1564 96),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z402 65),Z3417,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1118 7),Z4029,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u106 Z1736 106),Z2656⟩,⟨⟨Z616,Z3645,Z616,Z616⟩,⟨(R Z1293 u58 58),Z4138,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1977 7),Z2797⟩,⟨⟨(R u1 Z808 1),Z3863,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1429,(R Z2298 u46 46),Z2911⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3301,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z3972,Z988,Z988⟩,(R u96 Z1616 96),Z2554⟩,⟨⟨(R u106 Z457 106),Z3505,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u71 Z1155 71),Z4048,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1841 100),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z661 70),Z3732,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1345 u59 59),Z4154,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2025,(R Z2830 u53 53)⟩,⟨⟨Z856,Z3885,Z856,Z856⟩,Z1468,(R u110 Z2359 110),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3323,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z3988,Z1032,Z1032⟩,(R u96 Z1636 96),(R Z2592 u122 122)⟩,⟨⟨Z503,Z3550,Z503,Z503⟩,⟨Z1202,Z4070,Z1202,Z1202⟩,Z1889,Z2742⟩,⟨⟨(R u7 Z703 7),Z3776,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1377,(R u57 Z2081 57),Z2850⟩,⟨⟨Z889,Z3911,Z889,Z889⟩,(R Z1505 u32 32),Z2385,(R (R Z3104 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z3118 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z897,Z3922,Z897,Z897⟩,Z1512,Z2394⟩,⟨⟨(R u71 Z303 71),Z3331,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3999,Z1041,Z1041⟩,(R u1 Z1644 1),Z2607⟩,⟨⟨(R Z526 u107 107),Z3568,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1220 57),Z4075,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1901 u69 69),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3786,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1385,(R u121 Z2107 121),Z2857⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3233 u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z933,Z3938,Z933,Z933⟩,Z1547,Z2435⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4015,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1699,Z2642⟩,⟨⟨(R Z579 u108 108),Z3608,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1261 121),(R (R Z4127 u53 53) u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u110 (R u70 Z1949 70) 110),Z2784⟩,⟨⟨(R u96 Z775 96),Z3835,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1413 96),(R Z2196 u59 59),Z2895⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3263 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3961,Z972,Z972⟩,(R u96 Z1570 96),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z412 65),Z3443,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1129 7),Z4034,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1769 u36 36),Z2674⟩,⟨⟨(R Z627 u69 69),Z3689,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1306,Z4143,Z1306,Z1306⟩,(R u71 Z1994 71),Z2804⟩,⟨⟨(R u65 Z828 65),Z3874,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1451,(R u110 Z2303 110),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u96 Z3306 96),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z3977,Z998,Z998⟩,(R u96 Z1621 96),(R Z2567 u58 58)⟩,⟨⟨Z468,Z3515,Z468,Z468⟩,⟨Z1176,Z4056,Z1176,Z1176⟩,(R (R u100 Z1849 100) u108 108),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z673 70),Z3741,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1355,(R Z4159 u53 53),Z1355,Z1355⟩,(R u100 Z2043 100),Z2837⟩,⟨⟨Z868,Z3900,Z868,Z868⟩,(R Z1479 u125 125),(R u110 Z2365 110),(R Z3050 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3180 u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z3926,Z905,Z905⟩,Z1517,Z2399⟩,⟨⟨(R u71 Z311 71),Z3341,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4003,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),(R Z2616 u59 59)⟩,⟨⟨(R u44 Z540 44),Z3574,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1229 57),Z4082,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1912 6),Z2765⟩,⟨⟨(R u71 Z727 71),Z3792,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1395,(R u106 Z2152 106),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3242,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z942,Z3943,Z942,Z942⟩,Z1553,Z2470⟩,⟨⟨(R u1 Z376 1),Z3390,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1099 70),(R Z4022 u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1722 100),Z2646⟩,⟨⟨Z593,Z3613,Z593,Z593⟩,⟨Z1271,(R Z4131 u107 107),Z1271,Z1271⟩,(R u7 Z1962 7),Z2788⟩,⟨⟨(R u96 Z784 96),Z3841,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1417,(R u44 Z2242 44),Z2903⟩⟩,⟨⟨⟨Z188,(R u96 Z3294 96),Z188,Z188⟩,⟨Z976,Z3965,Z976,Z976⟩,Z1575,(R u121 Z2525 121)⟩,⟨⟨Z427,Z3472,Z427,Z427⟩,⟨(R u71 Z1142 71),Z4041,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,Z2678⟩,⟨⟨Z633,Z3718,Z633,Z633⟩,⟨(R Z1320 u122 122),Z4147,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2002 71),Z2812⟩,⟨⟨(R u65 Z835 65),Z3878,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1456,Z2313,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z3310 96),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3981,Z1002,Z1002⟩,(R u96 Z1626 96),Z2579⟩,⟨⟨Z480,Z3522,Z480,Z480⟩,⟨Z1190,Z4060,Z1190,Z1190⟩,Z1854,Z2695⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3759,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1369,Z4163,Z1369,Z1369⟩,Z2051,Z2841⟩,⟨⟨Z875,Z3904,Z875,Z875⟩,Z1487,(R u110 Z2369 110),Z3083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,(R Z3930 u53 53),Z919,Z919⟩,(R u96 Z1522 96),Z2411⟩,⟨⟨Z315,Z3355,Z315,Z315⟩,⟨Z1057,Z4007,Z1057,Z1057⟩,(R u65 Z1675 65),Z2625⟩,⟨⟨Z559,Z3589,Z559,Z559⟩,⟨(R u121 Z1246 121),Z4086,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1924 6),Z2770⟩,⟨⟨Z735,Z3824,Z735,Z735⟩,Z1405,(R u44 Z2172 44),(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z88,Z3254,Z88,Z88⟩,⟨Z949,Z3947,Z949,Z949⟩,(R u96 Z1561 96),(R Z2486 u108 108)⟩,⟨⟨Z391,Z3412,Z391,Z391⟩,⟨Z1105,Z4026,Z1105,Z1105⟩,(R u106 (R u100 Z1730 100) 106),Z2651⟩,⟨⟨(R Z602 u5 5),Z3635,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1286,(R Z4135 u53 53),Z1286,Z1286⟩,(R u7 Z1971 7),Z2793⟩,⟨⟨(R u1 Z798 1),Z3860,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1421,(R u44 (R (R Z2249 u36 36) u42 42) 44),Z2908⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3298,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,(R Z3969 u53 53),Z980,Z980⟩,Z1586,(R u121 Z2532 121)⟩,⟨⟨Z450,Z3495,Z450,Z450⟩,⟨(R u71 Z1150 71),Z4045,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1831 100),Z2682⟩,⟨⟨(R u6 Z644 6),Z3725,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1330,Z4151,Z1330,Z1330⟩,Z2011,Z2823⟩,⟨⟨Z847,Z3882,Z847,Z847⟩,Z1462,(R u110 (R u106 Z2356 106) 110),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3319,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3985,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u96 Z1633 96),(R Z2588 u122 122)⟩,⟨⟨Z495,Z3546,Z495,Z495⟩,⟨Z1196,(R Z4067 u107 107),Z1196,Z1196⟩,Z1881,Z2736⟩,⟨⟨(R u7 Z697 7),Z3763,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1373,Z4167,Z1373,Z1373⟩,(R u57 Z2076 57),Z2846⟩,⟨⟨Z882,Z3908,Z882,Z882⟩,Z1499,(R u110 Z2379 110),(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3206 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z3934,Z926,Z926⟩,Z1532,Z2424⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4011,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1682 65),Z2633⟩,⟨⟨(R Z575 u108 108),Z3596,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1255 121),(R Z4123 u107 107),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1941 70),Z2780⟩,⟨⟨(R Z760 u32 32),Z3828,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1409,(R u44 Z2179 44),Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3258 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z955,Z3951,Z955,Z955⟩,(R u96 Z1565 96),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z403 65),Z3424,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1120 7),Z4030,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,Z2658⟩,⟨⟨Z618,Z3651,Z618,Z618⟩,⟨(R Z1294 u58 58),Z4139,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),Z2800⟩,⟨⟨Z814,Z3864,Z814,Z814⟩,Z1430,(R Z2299 u46 46),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3302,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z3973,Z990,Z990⟩,(R u96 Z1617 96),(R Z2562 u58 58)⟩,⟨⟨Z459,Z3508,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4049,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1844 100),Z2686⟩,⟨⟨(R u70 Z664 70),Z3733,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1346 u59 59),Z4155,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z2033 u36 36),Z2833⟩,⟨⟨Z858,Z3895,Z858,Z858⟩,Z1471,(R u110 (R u106 Z2360 106) 110),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3324,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,(R Z3995 u107 107),Z1034,Z1034⟩,(R u96 Z1637 96),(R Z2593 u122 122)⟩,⟨⟨Z506,Z3559,Z506,Z506⟩,⟨(R u96 Z1204 96),Z4071,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1890,Z2745⟩,⟨⟨(R u7 Z704 7),Z3778,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1378,(R u57 Z2083 57),Z2853⟩,⟨⟨Z892,Z3912,Z892,Z892⟩,(R u96 Z1508 96),Z2388,(R u57 Z3106 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
