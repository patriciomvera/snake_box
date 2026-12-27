import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153061709118554334) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 16107044871) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372719) (lf 69825364451415)) (node (node (lf 1695903) (lf 3424547) (lf 1695903) (lf 1695903)) (node (lf 11611234467) (lf 139650057355316) (lf 11611234467) (lf 11611234467)) (lf 5839052867) (lf 1044961022799544484)) (node (node (lf 84023517438318590189256710) (lf 3424597) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855234388183685070992) (lf 16040845519) (lf 1941613)) (node (node (lf 14832345243) (lf 3539325) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 122609976631495) (lf 13577312604388730732592))) (node (node (node (lf 73733) (lf 3227907) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 14227767313) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35737953509409) (lf 1144036915530088606)) (node (node (lf 5570207763) (lf 3309867) (lf 5570207763) (lf 5570207763)) (node (lf 1417387) (lf 136352327729216) (lf 1417387) (lf 1417387)) (lf 7047094281) (lf 130857454583974)) (node (node (lf 7896026205551422750854) (lf 3408225) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1466531) (lf 5839151171) (lf 132507057873125)) (node (node (lf 6375858207) (lf 10201636888) (lf 6375858207) (lf 6375858207)) (lf 136901614297257) (lf 1794139) (lf 2056371))) (node (node (node (lf 1630343) (lf 3293453) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 92369177608216) (lf 12282290339) (lf 12282290339)) (lf 9445602264933327044768) (lf 7181459523)) (node (node (lf 1220629) (lf 3506487) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 128657491050586) (lf 7449600047) (lf 7449600047)) (lf 129207314768067) (lf 16712081641)) (node (node (lf 119309428007061) (lf 3211631) (lf 119309428007061) (lf 119309428007061)) (lf 34638307581975) (lf 46734814781461) (lf 13503584177088541573166)) (node (node (lf 35736342732825) (lf 15301910628) (lf 35736342732825) (lf 35736342732825)) (lf 1564827) (lf 9224371956933029675162) (lf 140754200363192))) (node (node (node (lf 94568470151300) (lf 3277079) (lf 94568470151300) (lf 94568470151300)) (node (lf 89464347826477860678582280) (lf 117659019165736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8338874188302428700867) (lf 57731139018789)) (node (node (lf 117110136316053) (lf 3227975) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 7449747535) (lf 13355929156955920744490)) (node (node (lf 14698127515) (lf 3252619) (lf 14698127515) (lf 14698127515)) (lf 855785096552431766) (lf 990909030104334484) (lf 140203773485231)) (node (node (lf 11208532131) (lf 12080021511) (lf 11208532131) (lf 11208532131)) (lf 105565197271196) (lf 761885) (lf 25502253148)))) (node (node (node (node (lf 9518817198302440767492) (lf 1148555359906676926) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 17046683655) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117023) (lf 69825364418639)) (node (node (lf 139273) (lf 3162407) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 119858981978166) (lf 129204361715875) (lf 129204361715875)) (lf 118211393151171) (lf 15638225095)) (node (node (lf 118207768879251) (lf 3359063) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 7583965263) (lf 62129722712109)) (node (node (lf 1286293) (lf 3441023) (lf 1286293) (lf 1286293)) (lf 66524816023593) (lf 999917878962176150) (lf 9445818464107210014928))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 14630469649) (lf 30239321546787) (lf 30239321546787)) (lf 11806208975238511067168) (lf 6376103969)) (node (node (lf 3422773267) (lf 3309873) (lf 3422773267) (lf 3422773267)) (node (lf 15906250925) (lf 125358553464916) (lf 15906250925) (lf 15906250925)) (lf 1477237857080344584) (lf 7584161893)) (node (node (lf 31337759301653) (lf 3514795) (lf 31337759301653) (lf 31337759301653)) (lf 1387139475112869924) (lf 14430150867) (lf 131957302051044)) (node (node (lf 14966595743) (lf 12080685108) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 12765570287955625000986) (lf 137454121795762))) (node (node (node (lf 684626317392527492) (lf 3244303) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 15369789635)) (node (node (lf 29139004497941) (lf 3244351) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (lf 5167996997) (lf 132506789388457)) (node (node (lf 7969822190145161576596) (lf 3375473) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437233557518980268054) (lf 12544200348022960848916) (lf 140203907735787)) (node (node (lf 87045020344130017658339344) (lf 16107217008) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1400987) (lf 1810525) (lf 1153058409375531192))) (node (node (node (lf 385031) (lf 3424537) (lf 385031) (lf 385031)) (node (lf 101716705222823) (lf 131952670539816) (lf 101716705222823) (lf 101716705222823)) (lf 46734412128323) (lf 13134550210374361710628)) (node (node (lf 7822230220957683957892) (lf 3424585) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 91880723694654925561987088) (lf 7449731143) (lf 130307900334251)) (node (node (lf 14698111123) (lf 3449251) (lf 14698111123) (lf 14698111123)) (lf 31339772813353) (lf 47834326425623) (lf 1974385)) (node (node (lf 11476983971) (lf 12885426183) (lf 11476983971) (lf 11476983971)) (lf 69823350956087) (lf 14832844956) (lf 210015244632126)))) (node (node (node (node (lf 1204359) (lf 141303956250817) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 11274616849) (lf 125905692565667) (lf 125905692565667)) (lf 17114325167) (lf 140202699612375)) (node (node (lf 1187977) (lf 3375401) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (lf 963883583311200390) (lf 15637995687)) (node (node (lf 100615985488019) (lf 3490135) (lf 100615985488019) (lf 100615985488019)) (lf 11289650596080848748562) (lf 925777) (lf 7315742765)) (node (node (lf 2214846491) (lf 57349) (lf 2214846491) (lf 2214846491)) (lf 106115288719541) (lf 136903762043093) (lf 9445818464106941382832))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 15704342545) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 17248559295) (lf 193520355475488)) (node (node (lf 12013707411) (lf 3424565) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (lf 58829979623499) (lf 7047258153)) (node (node (lf 10330428900450345598996) (lf 3424613) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1387139475112755220) (lf 14698602707) (lf 1957999)) (node (node (lf 12819095703) (lf 12885991488) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 138003676373211) (lf 25233924152))) (node (node (node (lf 630801) (lf 3358995) (lf 630801) (lf 630801)) (node (lf 57728185999399) (lf 128653061865496) (lf 57728185999399) (lf 57728185999399)) (lf 13624713411) (lf 1859747)) (node (node (lf 83417800140907063963435012) (lf 3375425) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 131957099724906) (lf 12819226791) (lf 12819226791)) (lf 6241755205) (lf 1925227)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (lf 105015777091751) (lf 121510599237829) (lf 16175194319)) (node (node (lf 864779649611399312) (lf 17046741118) (lf 864779649611399312) (lf 864779649611399312)) (lf 1126004372394033306) (lf 6241869853) (lf 16846250203))) (node (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 105565196386356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6778691653) (lf 130307497681093)) (node (node (lf 47830433718291) (lf 3162443) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 14027448519) (lf 131407411765419)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 35737953558553) (lf 1540282755446358038) (lf 62129856913489)) (node (node (lf 15235113123) (lf 14362001415) (lf 15235113123) (lf 15235113123)) (lf 69823216672799) (lf 6376087631) (lf 141304358985951)))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 12214255633) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588483047582) (lf 140202699579599)) (node (node (lf 1204243) (lf 3506473) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 119859653066816) (lf 7315267629) (lf 7315267629)) (lf 5436399625) (lf 130857454813382)) (node (node (lf 6715326495144419672198) (lf 3490139) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170899) (lf 6107603027) (lf 7584194637)) (node (node (lf 2080595991) (lf 1187845) (lf 2080595991) (lf 2080595991)) (lf 106115288719529) (lf 136354006221012) (lf 679987))) (node (node (node (lf 581639) (lf 3178765) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 16643981329) (lf 11745435815) (lf 11745435815)) (lf 12953526449) (lf 1859683)) (node (node (lf 14161207443) (lf 3359031) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 131955757547606) (lf 3154468903) (lf 3154468903)) (lf 12175328513094859710530) (lf 8121032745)) (node (node (lf 101715094462613) (lf 3359083) (lf 101715094462613) (lf 101715094462613)) (lf 828761849185206420) (lf 14698569875) (lf 69826572574799)) (node (node (lf 1318945) (lf 14362386518) (lf 1318945) (lf 1318945)) (lf 9150449853405433594024) (lf 122610245066907) (lf 141303956185273))) (node (node (node (lf 1417361) (lf 3277077) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 98967321215016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14161600707) (lf 57731139264549)) (node (node (lf 117108257235091) (lf 3506497) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 139654083887216) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 61030076801099)) (node (node (lf 87421711769747) (lf 3391859) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 990910679573217476) (lf 17114718443)) (node (node (lf 3422855203) (lf 10200743943) (lf 3422855203) (lf 3422855203)) (lf 1482925) (lf 6241820749) (lf 3113068))) (node (node (node (lf 1302663) (lf 3178785) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 125356405981236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125357547602052) (lf 128108474179749)) (node (node (lf 47830836371475) (lf 3490125) (lf 47830836371475) (lf 47830836371475)) (lf 132503030833321) (lf 14966972619) (lf 8781713157805590528170)) (node (node (lf 6241361941) (lf 3416479) (lf 6241361941) (lf 6241361941)) (lf 66524279136281) (lf 119311441748119) (lf 13577312605488510992432)) (node (node (lf 55528088969251) (lf 15301640199) (lf 55528088969251) (lf 55528088969251)) (lf 12953575607) (lf 8523604055) (lf 141304358756543))))) (node (node (node (node (node (lf 286727) (lf 1153061709118554302) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 16107233392) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372703) (lf 52232909938719)) (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 105565330604086) (lf 129204227498147) (lf 129204227498147)) (lf 5839118407) (lf 1062975421309026468)) (node (node (lf 84023517546404981246148614) (lf 3473749) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8855301943827497320592) (lf 1712209) (lf 62129722712165)) (node (node (lf 10805813397) (lf 3359103) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 122609976631447) (lf 141303419363565))) (node (node (node (lf 172037) (lf 3260675) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 14228267092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11806208975238511067168) (lf 1144036915530023070)) (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 139650862661696) (lf 15906218155) (lf 15906218155)) (lf 1477237857751449668) (lf 130857051930790)) (node (node (lf 1253401) (lf 3440993) (lf 1253401) (lf 1253401)) (lf 1466515) (lf 5839151123) (lf 132507057873069)) (node (node (lf 10805829787) (lf 11274616837) (lf 10805829787) (lf 10805829787)) (lf 136901614297241) (lf 52233044189259) (lf 1859795))) (node (node (node (lf 1122313) (lf 3326221) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 98966247473176) (lf 12282355879) (lf 12282355879)) (lf 1597507) (lf 7181459491)) (node (node (lf 29138736029715) (lf 3522871) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 131956025983066) (lf 11879702699) (lf 11879702699)) (lf 119860593516738) (lf 16175145129)) (node (node (lf 119309428072601) (lf 3285391) (lf 119309428072601) (lf 119309428072601)) (lf 93694038668630720082395158) (lf 1531274456545771588) (lf 13503521126143666798638)) (node (node (lf 2214830105) (lf 15704342533) (lf 2214830105) (lf 2214830105)) (lf 2056383) (lf 9224371956933029609626) (lf 140754200232120))) (node (node (node (lf 253969) (lf 3293463) (lf 253969) (lf 253969)) (node (lf 89464347826477860678565896) (lf 119858042454056) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1613893) (lf 59930162274341)) (node (node (lf 117110136348821) (lf 3342663) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672361) (lf 5302214727) (lf 138004750246123)) (node (node (lf 10671579283) (lf 3375481) (lf 10671579283) (lf 10671579283)) (lf 855784546461073558) (lf 990910679573102740) (lf 17114718415)) (node (node (lf 11476967587) (lf 12080701492) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 6241820749) (lf 2089087)))) (node (node (node (node (lf 1204357) (lf 141304358969585) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 17046757502) (lf 99517145063587) (lf 99517145063587)) (lf 12819292335) (lf 69825364418591)) (node (node (lf 270353) (lf 3211559) (lf 270353) (lf 270353)) (node (lf 15772016811) (lf 125356540198966) (lf 15772016811) (lf 15772016811)) (lf 13893165251) (lf 15638225063)) (node (node (lf 100615985504407) (lf 3408215) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 663629) (lf 7315742821)) (node (node (lf 14832345237) (lf 3473791) (lf 14832345237) (lf 14832345237)) (lf 66524816023577) (lf 972895731106496662) (lf 9445818464107210014896))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 14630920282) (lf 30239724216359) (lf 30239724216359)) (lf 1441187618644951072) (lf 6376005665)) (node (node (lf 82814444134824463330082835) (lf 3277107) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417381) (lf 128657088397396) (lf 1417381) (lf 1417381)) (lf 1477237857751449608) (lf 62129454227497)) (node (node (lf 18143619768329) (lf 3539297) (lf 18143619768329) (lf 18143619768329)) (lf 1387139475112869908) (lf 14698586323) (lf 131957302050988)) (node (node (lf 10671579287) (lf 12214255621) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 12765570287405265141786) (lf 2039929))) (node (node (node (lf 756683911430455428) (lf 3260687) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727112241189) (lf 117657945423896) (lf 57727112241189) (lf 57727112241189)) (lf 5570617411) (lf 15369789603)) (node (node (lf 46731190542357) (lf 3277119) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (lf 5436448837) (lf 136904835899561)) (node (node (lf 7969822186296669536392) (lf 3408241) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437260579666835849238) (lf 1531274456545656852) (lf 132507192090831)) (node (node (lf 106113677910173) (lf 16643981317) (lf 106113677910173) (lf 106113677910173)) (lf 12819259547) (lf 6241869909) (lf 17114816747))) (node (node (node (lf 647175) (lf 3473689) (lf 647175) (lf 647175)) (node (lf 101716705222821) (lf 136350717116456) (lf 101716705222821) (lf 101716705222821)) (lf 55531042021443) (lf 13134568224772871192612)) (node (node (lf 7822230220957885309060) (lf 3457353) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 91882494582086001678942224) (lf 7449862223) (lf 130307900137643)) (node (node (lf 981871590655615122) (lf 3473785) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813337) (lf 52232641372183) (lf 62129856946281)) (node (node (lf 12013854883) (lf 12886007872) (lf 12013854883) (lf 12013854883)) (lf 69823350956079) (lf 14832795804) (lf 210015244501054)))) (node (node (node (node (lf 1335431) (lf 141304291852480) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 11275477032) (lf 125906229436579) (lf 125906229436579)) (lf 17114325151) (lf 122610245099679)) (node (node (lf 1319057) (lf 3408169) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 139650191573046) (lf 3288703019) (lf 3288703019)) (lf 5436399685) (lf 16040878247)) (node (node (lf 118208171532435) (lf 3539287) (lf 118208171532435) (lf 118208171532435)) (lf 12282405043) (lf 14027440272) (lf 7584194661)) (node (node (lf 2214846487) (lf 1105925) (lf 2214846487) (lf 2214846487)) (lf 101717107974313) (lf 119311441764505) (lf 9445818463007429755056))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 15704662122) (lf 100616656707747) (lf 100616656707747)) (lf 106115691389105) (lf 1585318752055590944)) (node (node (lf 14161191059) (lf 3473717) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 119861129461846) (lf 3288719399) (lf 3288719399)) (lf 58829979639883) (lf 8121098345)) (node (node (lf 10330428896601853558792) (lf 3457381) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416622757) (lf 14430134467) (lf 69826572574827)) (node (node (lf 14966579351) (lf 14227767301) (lf 14966579351) (lf 14966579351)) (lf 136902151184537) (lf 122610379350171) (lf 206716307046456))) (node (node (node (lf 368669) (lf 3178773) (lf 368669) (lf 368669)) (node (lf 31339370061861) (lf 131951596797976) (lf 31339370061861) (lf 31339370061861)) (lf 14161584323) (lf 15772442819)) (node (node (lf 83418980732527781374738436) (lf 3408193) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 136355146301546) (lf 16040452263) (lf 16040452263)) (lf 7315497029) (lf 61030211084387)) (node (node (lf 50029725442067) (lf 3506545) (lf 50029725442067) (lf 50029725442067)) (lf 101717107859607) (lf 121510599237781) (lf 16175194287)) (node (node (lf 1335331) (lf 1187847) (lf 1335331) (lf 1335331)) (lf 1581237) (lf 6241869909) (lf 2056427))) (node (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 116560312827956) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042086981) (lf 125909316706469)) (node (node (lf 30238650343447) (lf 3195211) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849705) (lf 14966989007) (lf 129207851638955)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 66524816023607) (lf 1540278906820018198) (lf 62129856716849)) (node (node (lf 8338730055520019054755) (lf 14362402902) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11732417495893667069982) (lf 8523604059) (lf 141304358985919)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 12215001142) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1581121) (lf 140202699579551)) (node (node (lf 1543675923) (lf 3522857) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 125357211287616) (lf 7315234853) (lf 7315234853)) (lf 7047012361) (lf 130857454813350)) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499315) (lf 5704933443) (lf 7584194605)) (node (node (lf 4228112411) (lf 1089553) (lf 4228112411) (lf 4228112411)) (lf 106115288719513) (lf 119311374647448) (lf 203416228479026))) (node (node (node (lf 1122439) (lf 3195149) (lf 1122439) (lf 1122439)) (node (lf 12282306727) (lf 16644186232) (lf 12282306727) (lf 12282306727)) (lf 17248559289) (lf 7181475939)) (node (node (lf 12013756563) (lf 3408183) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 136353804124246) (lf 4228243499) (lf 4228243499)) (lf 120410416439491) (lf 16175145189)) (node (node (lf 119307280507029) (lf 3391851) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 8043744303020015894674) (lf 69826572574767)) (node (node (lf 35736342749209) (lf 14630469637) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405299277976) (lf 122610245001371) (lf 141303956054201))) (node (node (node (lf 1286277) (lf 3162391) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582308) (lf 100066832859176) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15235342531) (lf 59930162520101)) (node (node (lf 117108525670547) (lf 3522881) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 139654620758136) (lf 35737416622121) (lf 35737416622121)) (lf 5436465227) (lf 13355938164705535475786)) (node (node (lf 10671595675) (lf 3424627) (lf 10671595675) (lf 10671595675)) (lf 855785096552530086) (lf 8117540287063797563540) (lf 16040943823)) (node (node (lf 6644080675) (lf 10201653272) (lf 6644080675) (lf 6644080675)) (lf 1482909) (lf 761941) (lf 3113052))) (node (node (node (lf 1433735) (lf 3211553) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 128654940913716) (lf 1400875) (lf 1400875)) (lf 1026937276495052932) (lf 130307497435301)) (node (node (lf 47832446984211) (lf 3440975) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607917) (lf 16040714443) (lf 9224444023324234301610)) (node (node (lf 10478164982626875818004) (lf 3441021) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 35737953542185) (lf 122610110881991) (lf 111225344864161882050265136)) (node (node (lf 55528894275619) (lf 15301927012) (lf 55528894275619) (lf 55528894275619)) (lf 12953575599) (lf 6376054815) (lf 140204578824415))))) (node (node (node (node (node (lf 286739) (lf 1153061709118423230) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 16643981319) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117047) (lf 69825364451407)) (node (node (lf 927837191354318982) (lf 3195173) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15772000427) (lf 116560447045686) (lf 15772000427) (lf 15772000427)) (lf 47834057990211) (lf 1062977070777794724)) (node (node (lf 84023517546408279781031942) (lf 3490133) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466419) (lf 5436465229) (lf 7584194667)) (node (node (lf 1319069) (lf 3383707) (lf 1319069) (lf 1319069)) (lf 66524279119897) (lf 122609976533143) (lf 141303419363561))) (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 14362001425) (lf 1368103) (lf 1368103)) (lf 1441187619047669808) (lf 1144036915261587614)) (node (node (lf 3422740499) (lf 3211569) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 117661971955796) (lf 11879686309) (lf 11879686309)) (lf 1477224662940811272) (lf 1908841)) (node (node (lf 18143619768341) (lf 3473761) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 6107586627) (lf 130307900350637)) (node (node (lf 10805829783) (lf 11275378728) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 52232909905995) (lf 1859763))) (node (node (node (lf 2751668233) (lf 3162383) (lf 2751668233) (lf 2751668233)) (node (lf 6715398561535624495238) (lf 100065759117336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4765294659) (lf 1876195)) (node (node (lf 46730922074131) (lf 3178809) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 136354072559706) (lf 11879702695) (lf 11879702695)) (lf 128656686538946) (lf 16712016041)) (node (node (lf 6789122479188201341064) (lf 3309935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579666835947558) (lf 1531274456545771540) (lf 13503584176538449985582)) (node (node (lf 4362346525) (lf 15704563818) (lf 4362346525) (lf 4362346525)) (lf 1466539) (lf 9224362949183415074970) (lf 136904768684216))) (node (node (node (lf 385041) (lf 3375385) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 125355600674856) (lf 97318121824421) (lf 97318121824421)) (lf 5704818755) (lf 13134568226422340206660)) (node (node (lf 6641530511650192507012) (lf 3375433) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446957) (lf 7449731147) (lf 131407546245323)) (node (node (lf 120407194820755) (lf 3408249) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 1761367) (lf 17114718383)) (node (node (lf 12013838499) (lf 12214255623) (lf 12013838499) (lf 12013838499)) (lf 35738356211759) (lf 6241820701) (lf 69826438225983)))) (node (node (node (node (lf 1335429) (lf 141304358969537) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 10200743953) (lf 125905424130211) (lf 125905424130211)) (lf 12819292319) (lf 105785658223678075989245982)) (node (node (lf 401425) (lf 3227943) (lf 401425) (lf 401425)) (node (lf 15771984035) (lf 128655075131446) (lf 15771984035) (lf 15771984035)) (lf 14430036163) (lf 16040927431)) (node (node (lf 118208171548823) (lf 3424599) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 7583965261) (lf 59930565189677)) (node (node (lf 1810589) (lf 3506559) (lf 1810589) (lf 1810589)) (lf 66524279021593) (lf 999917878962077846) (lf 8892402629997261095088))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 10846892702916925472774) (lf 15301640209) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12953575609) (lf 6241787937)) (node (node (lf 10134659219) (lf 3375413) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 131955623329876) (lf 15906218149) (lf 15906218149)) (lf 1477237857751433224) (lf 8121032805)) (node (node (lf 31338296188951) (lf 3375461) (lf 31338296188951) (lf 31338296188951)) (lf 11363446580124630417428) (lf 14295916739) (lf 130307833233580)) (node (node (lf 12819095707) (lf 12214902838) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 122610379350227) (lf 25233924200))) (node (node (node (lf 237585) (lf 3293455) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 119856968712216) (lf 26940786663433) (lf 26940786663433)) (lf 6644392003) (lf 1925347)) (node (node (lf 46732801155093) (lf 3309887) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 136905372803241)) (node (node (lf 7969822190145161576584) (lf 3441009) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107957927) (lf 121510599237843) (lf 132507192090799)) (node (node (lf 106113677910169) (lf 16644087928) (lf 106113677910169) (lf 106113677910169)) (lf 12819194011) (lf 6241869901) (lf 17114816731))) (node (node (node (lf 385055) (lf 3490073) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 139649252048936) (lf 128104984289445) (lf 128104984289445)) (lf 5704884293) (lf 13134568226422339960868)) (node (node (lf 1237015) (lf 3490121) (lf 1237015) (lf 1237015)) (lf 91882494649641645491191824) (lf 100949364644900102929465414) (lf 131407411962059)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 1540282755446358086) (lf 62129856946257)) (node (node (lf 15235080355) (lf 14227767303) (lf 15235080355) (lf 15235080355)) (lf 69823350956063) (lf 1826911) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 141304291786944) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 12080021521) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 140202699612367)) (node (node (lf 1450129) (lf 3424553) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 116561118134336) (lf 3020251173) (lf 3020251173)) (lf 7047012421) (lf 15235342503)) (node (node (lf 118209782145171) (lf 3359067) (lf 118209782145171) (lf 118209782145171)) (lf 1482931) (lf 1728595) (lf 62129722662989)) (node (node (lf 4228128799) (lf 1089543) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 136903762043033) (lf 811091))) (node (node (node (lf 188423) (lf 3178761) (lf 188423) (lf 188423)) (node (lf 11342766243) (lf 16107044881) (lf 11342766243) (lf 11342766243)) (lf 141300197744817) (lf 193520355377184)) (node (node (lf 10403111059) (lf 3506485) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 125358687682646) (lf 4228259887) (lf 4228259887)) (lf 58829979607107) (lf 66528037642281)) (node (node (lf 10330428900450345598984) (lf 3506533) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416622741) (lf 14430134419) (lf 62129856929871)) (node (node (lf 14966841503) (lf 14228168788) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 121510733439131) (lf 206716307046456))) (node (node (node (lf 9887797121271134814212) (lf 3195157) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 136349643374616) (lf 26940786647049) (lf 26940786647049)) (lf 15235326147) (lf 15772442787)) (node (node (lf 83418980840616371454885892) (lf 3440961) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040583343) (lf 139653681234026) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 61030211084363)) (node (node (lf 1270031589472165906) (lf 3539313) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 105015642841255) (lf 119311307415701) (lf 140203907735759)) (node (node (lf 2617548835) (lf 1105937) (lf 2617548835) (lf 2617548835)) (lf 1581229) (lf 6241869901) (lf 2056411))) (node (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 117659824472116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377182403) (lf 130307766132933)) (node (node (lf 47830836387863) (lf 3260747) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 16040730831) (lf 9224444023324234498250)) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (lf 31339772715033) (lf 1540282755446259734) (lf 62129722499121)) (node (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (lf 11732696719620923834398) (lf 6376087583) (lf 141304358887647)))) (node (node (node (node (lf 873787397950718084) (lf 3195139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 12885426193) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356228129) (lf 1144036915530088654)) (node (node (lf 1812111379) (lf 3162411) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 128655746220096) (lf 11879686315) (lf 11879686315)) (lf 7047094341) (lf 1071984269831225510)) (node (node (lf 7896026202252887867526) (lf 3318163) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12282388643) (lf 5704933395) (lf 7315693645)) (node (node (lf 4228112407) (lf 1187973) (lf 4228112407) (lf 4228112407)) (lf 136902151184567) (lf 136354006220952) (lf 2056419))) (node (node (node (lf 1237127) (lf 3244301) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 17046683665) (lf 100617059360931) (lf 100617059360931)) (lf 17248559281) (lf 6778806339)) (node (node (lf 14161240211) (lf 3424567) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 139652339056726) (lf 4228243495) (lf 4228243495)) (lf 129206509461699) (lf 16712016101)) (node (node (lf 119307280507017) (lf 3457387) (lf 119307280507017) (lf 119307280507017)) (lf 34638441930775) (lf 1744981) (lf 69826438324303)) (node (node (lf 2214846489) (lf 14630821978) (lf 2214846489) (lf 2214846489)) (lf 1564851) (lf 9224371956933029675210) (lf 136904835801273))) (node (node (node (lf 1417349) (lf 3211543) (lf 1417349) (lf 1417349)) (node (lf 89464347790445215167578120) (lf 105564391079976) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 14161633475) (lf 55531981545509)) (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688745) (lf 5436465223) (lf 13355938164705535475754)) (node (node (lf 120407194837147) (lf 3473779) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552530070) (lf 990910679573217428) (lf 16040943791)) (node (node (lf 3422871587) (lf 11274616839) (lf 3422871587) (lf 3422871587)) (lf 12953493677) (lf 6241820701) (lf 25502253148))) (node (node (node (lf 1695879) (lf 3277089) (lf 1695879) (lf 1695879)) (node (lf 1342097980676988962) (lf 131953475846196) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125358554259588) (lf 1062977070778040516)) (node (node (lf 47832447049751) (lf 3375445) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 14966972615) (lf 9224435015574619766954)) (node (node (lf 10537361557) (lf 3473789) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 122610110881943) (lf 13577312605488510795824)) (node (node (lf 29140078370853) (lf 15704342535) (lf 29140078370853) (lf 29140078370853)) (lf 12953575583) (lf 8523604047) (lf 140204578693311))))) (node (node (node (node (node (lf 548883) (lf 1153061708313116862) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 16644104312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117039) (lf 69825364451359)) (node (node (lf 1187857) (lf 3227941) (lf 1187857) (lf 1187857)) (node (lf 11745452195) (lf 117659958689846) (lf 11745452195) (lf 11745452195)) (lf 12027664488512300269574) (lf 16040927459)) (node (node (lf 100615582834835) (lf 3539285) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 663631) (lf 62129722712141)) (node (node (lf 14832378013) (lf 3408255) (lf 14832378013) (lf 14832378013)) (lf 35737953443865) (lf 999917878962176198) (lf 141303419347177))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 25841275035683) (lf 14362484822) (lf 25841275035683) (lf 25841275035683)) (lf 1441187619047669792) (lf 6376104017)) (node (node (lf 5570224147) (lf 3244337) (lf 5570224147) (lf 5570224147)) (node (lf 1450157) (lf 119860995244116) (lf 1450157) (lf 1450157)) (lf 12101532530699875680264) (lf 66528037642341)) (node (node (lf 13745439023113) (lf 3490145) (lf 13745439023113) (lf 13745439023113)) (lf 29140480991253) (lf 6107586579) (lf 132507057823917)) (node (node (lf 12819112095) (lf 12080021509) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 12765570287955625001034) (lf 1728691))) (node (node (node (lf 79790579942186610048679940) (lf 3211535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 105563317338136) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 15772459235)) (node (node (lf 46732801122323) (lf 3162431) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 139652607492186) (lf 12819243183) (lf 12819243183)) (lf 128657491869899) (lf 136905372803301)) (node (node (lf 7969714099905612644488) (lf 3342703) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437260579666835947542) (lf 1531270608053633044) (lf 16175194347)) (node (node (lf 4362346521) (lf 16107044869) (lf 4362346521) (lf 4362346521)) (lf 1466523) (lf 9224371956382669815962) (lf 1153058409375531192))) (node (node (node (lf 647185) (lf 3408153) (lf 647185) (lf 647185)) (node (lf 101716168335525) (lf 128654135607336) (lf 101716168335525) (lf 101716168335525)) (lf 6778560579) (lf 13134568226422340206628)) (node (node (lf 7822122132367603810436) (lf 3408201) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62126769446953) (lf 6375989319) (lf 131407546245291)) (node (node (lf 14698143899) (lf 3424633) (lf 14698143899) (lf 14698143899)) (lf 35737953558581) (lf 52232641470487) (lf 9372026984762365821102)) (node (node (lf 15235063971) (lf 12214919222) (lf 15235063971) (lf 15235063971)) (lf 35738356211743) (lf 121510733455517) (lf 210015244632158)))) (node (node (node (node (lf 1597573) (lf 141304358904001) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 10201735192) (lf 99517413499043) (lf 99517413499043)) (lf 17114325175) (lf 122610245099727)) (node (node (lf 663569) (lf 3309863) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 131953610063926) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14430101703) (lf 16040927399)) (node (node (lf 118209782161559) (lf 3473751) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 7583965261) (lf 7315742797)) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (lf 94300641405253634983526424) (lf 999917328870719638) (lf 9445818464107209818288))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 10846928735012546469894) (lf 15302008932) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12953575601) (lf 193520355475536)) (node (node (lf 10403094675) (lf 3391797) (lf 10403094675) (lf 10403094675)) (node (lf 1941677) (lf 136353669906516) (lf 1941677) (lf 1941677)) (lf 1663051) (lf 66527500738601)) (node (node (lf 31338296188949) (lf 3391845) (lf 31338296188949) (lf 31338296188949)) (lf 1387137825643986964) (lf 14295916691) (lf 131957302001836)) (node (node (lf 14966579355) (lf 12885426181) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 122610379350219) (lf 206716307046456))) (node (node (node (lf 368657) (lf 3326223) (lf 368657) (lf 368657)) (node (lf 57727649128487) (lf 125354526933016) (lf 57727649128487) (lf 57727649128487)) (lf 13356277955) (lf 1859779)) (node (node (lf 46732801187861) (lf 3350935) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 139653278580836) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 1117024664621449384)) (node (node (lf 7969822190145161560200) (lf 3457393) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107957911) (lf 119311307530437) (lf 17114734831)) (node (node (lf 864779649745649808) (lf 17046683653) (lf 864779649745649808) (lf 864779649745649808)) (lf 12013887643) (lf 761947) (lf 2089211))) (node (node (node (lf 647199) (lf 3522841) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 100067638165556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6778626117) (lf 128108474425541)) (node (node (lf 30238247673875) (lf 3539273) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849709) (lf 14027448523) (lf 131407411962027)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 35737953558569) (lf 12617996332616565440534) (lf 62129856946225)) (node (node (lf 12013887651) (lf 14228185172) (lf 12013887651) (lf 12013887651)) (lf 69823216672815) (lf 6376087639) (lf 141304358985967)))) (node (node (node (node (lf 1335443) (lf 141303889133760) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 12080783412) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 140202699612319)) (node (node (lf 1712273) (lf 3457321) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 117660629778496) (lf 3288703013) (lf 3288703013)) (lf 7047094343) (lf 16040648871)) (node (node (lf 118209782210711) (lf 3391835) (lf 118209782210711) (lf 118209782210711)) (lf 12148170915) (lf 5839167571) (lf 62129722662957)) (node (node (lf 6375612447) (lf 1106053) (lf 6375612447) (lf 6375612447)) (lf 136901614297269) (lf 136903762026649) (lf 811059))) (node (node (node (lf 319495) (lf 3211529) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 16107315312) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744801) (lf 193520221159456)) (node (node (lf 12013723795) (lf 3522869) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 128657222615126) (lf 7449485359) (lf 7449485359)) (lf 12175256455500821782594) (lf 7584161833)) (node (node (lf 10330428900450345582600) (lf 3539301) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12148056213) (lf 14698569923) (lf 62129856929839)) (node (node (lf 8191210140627843104918) (lf 14362001413) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084382990303170461848) (lf 121510733373595) (lf 141303956185305))) (node (node (node (lf 1286289) (lf 3227925) (lf 1286289) (lf 1286289)) (node (lf 57727649128485) (lf 139648178307096) (lf 57727649128485) (lf 57727649128485)) (lf 13624729795) (lf 1876069)) (node (node (lf 99516071190675) (lf 3473729) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 136355548954736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 100344827939109294114947140) (lf 59930565173323)) (node (node (lf 1270064574955216914) (lf 3359091) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 100617327796375) (lf 121510330671253) (lf 140203907735727)) (node (node (lf 2885984291) (lf 1187975) (lf 2885984291) (lf 2885984291)) (lf 1581213) (lf 6241869853) (lf 25502253148))) (node (node (node (lf 1695889) (lf 3391773) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 119858847760436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 116561454579844) (lf 130307766132901)) (node (node (lf 47832447000599) (lf 3342667) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766697) (lf 13893198023) (lf 9224444023324234498218)) (node (node (lf 6241394717) (lf 3391869) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 119311441748167) (lf 13577312605488510992464)) (node (node (lf 29139809902627) (lf 14630838362) (lf 29139809902627) (lf 29139809902627)) (lf 11732696719070564040734) (lf 6376054863) (lf 141304358887615)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 12886089792) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356162593) (lf 1004422578034032798)) (node (node (lf 3422724115) (lf 3195179) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 131954281152576) (lf 11611234469) (lf 11611234469)) (lf 5436383241) (lf 127558517047462)) (node (node (lf 7896026205551489900678) (lf 3375457) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12282388627) (lf 6107619411) (lf 7315693613)) (node (node (lf 6375596055) (lf 10200743941) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 136354006204568) (lf 2056403))) (node (node (node (lf 1368199) (lf 3260685) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 17046839422) (lf 11745419427) (lf 11745419427)) (lf 17248559265) (lf 6778806307)) (node (node (lf 7748434236364146507923) (lf 3473719) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (lf 129207314800843) (lf 15638241449)) (node (node (lf 119309428007063) (lf 3162479) (lf 119309428007063) (lf 119309428007063)) (lf 34638307680279) (lf 51132995624981) (lf 69826438324271)) (node (node (lf 4362346527) (lf 15301640197) (lf 4362346527) (lf 4362346527)) (lf 1564843) (lf 8191345281055680184474) (lf 140754200363224))) (node (node (node (lf 1417373) (lf 3227927) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 116559507521576) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15235375299) (lf 59930430971941)) (node (node (lf 117108525703317) (lf 3162439) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446959) (lf 6376005711) (lf 13355938164705535279146)) (node (node (lf 10537361555) (lf 3506547) (lf 10537361555) (lf 10537361555)) (lf 828762948696850582) (lf 972894631594852500) (lf 140203773485263)) (node (node (lf 87650737709102135901454371) (lf 11275395112) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12953493661) (lf 761933) (lf 25502253148))) (node (node (node (lf 1433759) (lf 3293473) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 136351522422836) (lf 11745468587) (lf 11745468587)) (lf 1630279) (lf 1062977070778040484)) (node (node (lf 84022336846697872777953286) (lf 3391829) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7084346957107568115856) (lf 16040714439) (lf 9224444022773874507946)) (node (node (lf 1286299) (lf 3506557) (lf 1286299) (lf 1286299)) (lf 66524816023605) (lf 119311441649815) (lf 13577312605488242360368)) (node (node (lf 55528357437477) (lf 15704580202) (lf 55528357437477) (lf 55528357437477)) (lf 17114341567) (lf 8523603999) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e125e6cc2f134e2dfc4d58307004e008c0108c27170a26cc45688af116a20cc414882f1306219c4828137179a152a645cbf1136e03b401380230042322c6464c95920a20bc45a83309917008c0108c71105a21ac6414c718f7e1a94294858b08fe009c01088eb09512fc64db80ed004e008c0108bf10b2226cc64589af101a20444e78c71138d2fc64db80ed004e008c5f889af181226cc649c5db187e152a623c97b0fb5302640889c7101a273c01380210a522d642c585ed08fe144425288e511d220cc4158983124618bc2e485cf0ab226ec2278993003e1f9c3998b1d0faa2c8c4e14bf1936e03b40138023004230244e781c7026e219c4348829105623fc4918c4716b22fc2623c5ed0c2218c42e789ba981330241f180ed07d226ac5fc89a7038e311a604c9b701da009c0118021181226bc4068811139e271c6498591136631c62ed85110a9623fc41488e712421294317847f0bda17cc638858e9927009c01180210a22324c4d985db0a9623fc41488e712421294317847f0bda1632649c511004e00842948b590b1617b423f84a517fe2392648c7d10f51323e183832c991b32244d94c09804600840e38c09026d322e0138023004232260e3813710ce20a447f8bca990f17b431a4c85872e1f12641c1c7026d32060b483d0913720c444d4c7f8e421e3244ac969112931f65cf892c98f731c42c44c79866231de63487da98eb303c5fc4c738bfa1fb2638c53113752de65bc89a698df25b43d84c6d935e31ae1ce8bfc98d32be44584c6786fa0e1c4d389a304762d8a632c5db187e2fea631caf9120131865fe89ae98bf2fec4d94c5d8a2218d25fec3f917f9316e11d869a98b3311c4d34c578bf21faa62ac92f1125314e27f879098a31864627c7631001313611d8bb498971f9c624cb9f123d311e0128023004204dc1988c2d10cd311616880849887240431b8c419056248a61fc9050fb620bc4bf4c3d9642260a61dc6c10f7d30e61cb87c2986f30b44694c358bfa18d4619c4e10fcd30c61eb83d500c130be1d387c2985b25e44574b87804a008c5c34c2b804e00843528c298d8212b428889c6970b00940118b850f85309e012802316b217b43e183a7134e0cb45ff88ac984b239c497c979125d308e5848890984325b460fc92910d92db65b687e8983b2e544dd4c1b917230664c288d0982f20ac4b34c15884e304e4b3896911a930464c1883311a2109a607c3e3084d30363f584eb0fd1302e30885c0981321a44158c0791aa109a438c97310e1301635280250042098c17386c1138d300e2b684e90fcd300639c87e697ff20cc4c187ea97fb0c6c1ae4bfb804e008c28b854697f30c4c1cb835c912f20b444b4bf78c1e12fc2e34bf58d8a2fce1d887c097e32f2c4d94bef87320d825f6c74f10052fae3d88be98fb62f9e4b28be592f225da5f1c96517c3173c5efc82912ee1f6a5eec5910f892f6e2c887c296cb009c0118b6497b316443df4bd78d7a1f125eac80d17a70e9c3e04bd18a52162a5e7c02500460c1c1968345161222b25e6c6290fd52f2e2ed854a979317cc3f54bc78bda16225e2c31307220d725b8cb7104bd2e465c888969787184c2c74bc18e621a6a5dfc9831066258c3d84b8f87422e3a45bc831116d2ef61d882fd04ed2eee19688af177320a44b287b0976f25e4457832c976b0c4c1c9835e976720bc4824bb18a8e2ebe499895112052eb61968bab920a24a445a4ba992f223fa5d3c3ab0f892e9659488b297472dcc2544ba192c62e7e4c28982973b2ccc3d94b9b92ce2e664b4894c972f18442c74b958b9e1f6a5c9c8eb172325444b54b8f86360d7a5c6c993003e2e2e18f831d003922364b0888c97130e743e04b878f822e161d3832d134d2e0e41488af06612dc65b88896970326644c9840d081602125bfc39d0f852df62548b7b96ea226240fc071108e207c438815496f30f4c4d74b778d7a1efa5bac82f11d92dce4758b71905a25ac3da4b6f921a2db64b4898896d70e9c5b4c8110f812d9e42488e192c223825b2c5190a8d2cc659888ae96c70c4c1cb835e96c315740c6806096bf11c43344b5d831a17a25adc5190f352d6629485910b112d5e1838983131220cc41588ad11a222f41958427024a0d1a5aac67f16a71c9c0304b5188ee1a0259fc4ff167d2d3e3b284ff01092d3614686fe969718ec38186dc969308d4362869e968f1d1c37f4b458c761c2c36d4b4392ea2d064c28938967f0b540424b3d9016200259dc65100392ce614383d0966f1e9c1e385c0966b192c3d44b33925e2cc64bc896495ff2bfc0044b2f8826186c4044b2d81820cb2595c1690b812ca64168932964f03dc1a34b2596422422591c64d0f512c8641988fc963f1a943df4b0d8012080c5864b1d86420c8c00e4b1b8dee0abc0304b19908e2c5e02a8b15903e20ea40cc81900112c4e32984c10df92c46329865500392c3e0048b0d80aa20644b888389617258c584c98511712c1e25f86150b792c163d28aee96071c4c3ec4b018976118257fc071103a25cc4234afd908e01c257dc7d715f320ac4bd4af788aa114437a4af58a6614d400e4af3846a1a7a578c10f0b152bbe11d869e95db0c6c3d44aeb8d4e1eba574c0e10abd2b9e1b987b095cb0dfc5414ae395062b861c48a5a95bf2b74541837f14dd2b761b6837314e1) (q (ReplayFast.packedGroup 6 0x894350454987d21fa21c7c9050cd620bc49a412d875a1f02000c9cb0a9200041c7812d133e2fc435280270042165c2ca89b3136e309c5fd438f86ca1f02000c549139600041b280ed071e2e144d78af506d222ba5c2c37b115d23162b387d6871f0d94096899f071e26dc3e2859718ca26ca2b3cb9f12e90e3e096899f020716543e24001934e15241b289cb0ace000408183650ace1edc352812d133e03b44cc8993004a008400f841b171a26ac5fc8b63044a0e3c4e386c513460b9c619825c871f1b345e74001939615241b289a70ace0004081c9af0f6e0d94096899f01da26644c9801f170900064e5854906ca269c2b3812d01da00044c8841b171a26ac0818bf910b6206c462838f048e2f3e3db812d133e03b44cc8993003e012c0a6814b0306069c0e74b8d86de22be36289a28acf04b44cf87c50b2a26dc62189af101a20444e789c70bf2320a2a4c9cb0a9204b44cf8c09134e159c4db8c75004a008c1d183b3076a26ac4d789a3060e0cb445788b5105220bc4498905180a1efc2cb8c5e96fb1d2459e4567825a267c2ca87c3025a267c2ca8c09134e009401183a307660ed44d589af13460c1c19688af1052224c60287be8a93272c2a485671812269c096899f01da2e344d7880d1022273c4e385f919061f145be8af4976f25ec3eb4b8d9812269c096899f004a008c5c6859718512e3660489a719262edc4d585671812269c3e2802500463164405833118f2271c45885c90b9e20ac4dd897b0a561f345818559137e11d43378b8d0f512ede2b38c09134e00940118307065a22b445788b1106620a441589831126234c4bd8b81139e202c5db89c70f8a268c58186cb137d159e60489a7025a267c012802307460ecc1da87b9135626bc4d18307065a22b445788331052255c4c1889311a62edc4e78c6707d2159c5e787e90f36089439886390d352ede01280211016271c1738259068210925c0c5f918cd15264e58c09134e04b44cf80ed136e16542a48b8119252df60128023060e2edc5be4b81804e009401180210a522d642c587c508fe13f435284a911ce20a4457832d17020c1c4d54b81804a008c196830517020d72649c9b30bb631e2644c985125931e6012802318f11526096899f0b2a30244d380ed004a008c1d183b3135626bc183832d115a22c445a8833105620bc4c1897b120a152260ec3e9084915260138023183a2d642c489b30a2a14c42a485cb137530762f68c67139e184460e4c6787d21faa630cb6f0ad924364b4890c9813302463089af191230bc096899f075a319c3e04c8d964a15b2645c9851211322663089af181204b44cf83ad01da26644c9801f101a20444e789c70bf2320c3e28b858d8a012c0a6814b037203845c289b29907165c4d98bfb0bb631ee2888901188218ba630cc09025a267c1d68c6118eb1f043e18c678b2e26cc6338bfa98c3302462187b718c2273c40589c70d4a04b44cf83ad01da26644c980250042007c36289a305ce098c619c893105223fc5fd8c33136531866048c61188704b44cf83ad004e008462189cf1016271c3e2859713662fec2ed851111fe20a44738921094a15ac3174c43825a267c1d680ed18861f142cb89b317f630f462b4c71875a1f0a621c3e307d22fe44d54c09936e04b44cf83ad0b2a1f0c3e280ed188626bc60489b3170e319e47f882916f9310e4db812d133e0eb42ca87c50d4a1f0c0768999004a008420d8c67139e202c62189c71366176c5c388ff120220a4415889312f61f5c38989bf0d96268c636c2e704c5319e4db812d133e0eb42ca87c318c21f12619c0e1186531863f18c5988361b0440a4c43875a1654070852916b205242ae861b030e073a619c04b029530ae3668814977701c41f9884f9096250c465412d825a272c4278385004a008c5c1c7b1170625925bcc02500462c7e1838bba909f2de409689cb0716213a436c4df1865213e01180210f6225b4417886d1905209e0388827109d04b609680f7135603b458f836518ce318258fc12d01ee03b458f4c29936632545fd4b1f93562c7c0e38c6c963f26ac6368021004604dc434882b11aa26ac63a8c5895eb2ff44d5412d936e03b458f812d15ea0d943e086a517e216444d98027004600842ed854b184f23fc41488e718512fc61b287c2970b009c011881117e12bd657a8591170a26ca5f8c9c70bb61444621854a979b23fc4bc8920970b009c0118c9295eb009c0118af5135e203440889cf138e2e144d985db0a9623fc41489210c6217b42f98c7a970b0d9401380210a522d642c585ed0f8a11fc3528511095218d462088e895eb26644c9801f06e20df41c389ab134e268c5fc8b63046e08cc57a858b0b1213f40da8084963f26dc0768027004600845f88b1f0b2226cc5c28c89135d2e165c388ff120a20a441788b5170a31ac4d54b87804e008c5e54b8596fa1f045c383a716c92df64738c2a96cb0c1c4d34b1f97e226dc0768027004a008c0108c8b135e30bc5bf89a713560c1c5b289cf179a0d045be89b3065a22bc45a8829105e219c4738905026e152c3168b1f09592df60138025004214a42c587c30f7e11fc1d886a513462df412f4b65985e269c5bf89ab060e009c0128023170a26cc19688b5105e24145b28547137614543088588970b30bc4d38b7f13560c1c638882d1166) (ReplayFast.packedGroup 6 0xf426d3c59518e1369636087909b4719345764da18e0219925b3cb6700e1367e4b387ac9b3b03341964d9b8a2218ba6ccc989117b25a445e4d97851a1bf26cac20106522e945af4d93931a2ecc2a14d91821e0e6c0a64ccd819a33343d94d8b812602441b283851b15363e3998a331b1b193437a4d8b941e043c0a64d8980ae2674087811501cd361e02b85ea905f34cc41789529b0b01644ce81e50435360e4888d8192522302667c0950126333a6bfc3ff100535f6485897912b131663528d4691ff316447f4d7b8c62249c41788d908552cee4eb899d0c9e2cea6bcc6450f5135de0a68a0e9aeb0fe42204c418716071c3d8863112cf31044b34d7392ea1f6a646cc8d1a2535c610083309adf0b9c1304d6d81ee071c2b889091066247c3184905920a20bc45a832a9ad7071c3184d698d72284a6b3cc8b12c5359635c87b29ac701cc02b80bd02d5358607b85709abf01cc4eb80b90235357618a87a89ab70b9c3bc4d5988e2150a687c097012a01646874d578e621e325adc70b16b5355628b85429aa717bc3174d4794661c2c6a34d51812a02446a7c3a11961353639987e69a971cc43f34d0f9a1e1f9a691c3c70f5120b61f187ea871f0e841af43378cc228cc0608337141e18ec385838f1446165c51d86ad1a7d0e3e1c78a3b0bb61f5c4bd882b120224c46898d23144d0e3e4168a270bb611c41c78d129a930eac3e04d138a2e1512416c5911a2620b45114d47946618ec3308b5b96b6199a69fcc650ccd33b604a809106ca0de46764d3d9666199a68cc2410d45340e0e38c5c970713142de48db898a171a19bca330e16236c51d80c10cc20cdc50b838517050cde519863b066e0cd44998667126220ac4bd8d189267025404886a50d5e09e450948db81821984519863b1a06289c2c88d131446236c416c66b126620b44818bca91b71c2c51948319062236a69cc4c50b89340e3308a330c76195c04b809500b21cb43858cdb12ea25ec419882b130624c433386a50d5228dc3c68d030e6228fc67cc5f90fcd333e1ff84409643145c2ed8afb0a89198651981f519f220a443388d319d628ec69e8a1f0cc234e45098201142e0c5419c80c11642289c3858d3f141e0e1c6a080ed01ee286c1ae83e3038e333a69fc5971446145c23885db15f6151a667c387026e09542114b218b2a283c0e38045070e04da330cceb147628cc67c8829117634f450f8b21142e0eac50987bd0f76333c4a58657012a34fc6518661146e35161738d329a871f3c4014d41808a04ca69fca33199e18ec32b8095194628dc355866516b72be466d4b218f7a1eec1b281f50c760254048820114260e841da82731436283c112830706920d1407b83e307d2289c51f85911a261f3c5118805019a1844515851916b6151c59089569a7b33ac51d8d3d07620e9c5098201142d34f66758a3b03ea34e450982011a770f4c50b4d39812a0244362827895f32be44984d37838e0e1c2154d358a221dda699c5110f0133ae67c882912ca33aa698c095012208ec1374ceb83ea02540488d2f14261eb43528cea9a5f1abc3d64d2d84921092695c46f0cc934a629088189a4f024c048807313ae038419c814506320c4c0904d258b92118c2b04d238b26338c5114d218a3614745874d1f862e0c6400e4d1d826a346e45c898510c9333e04b80950e021c0c6674d1999b628ca68bc9d31332021c06280cb161d34561e98a1e97332e644344d138b2211c45114d1187d22db61a28b6d1179343e3988d009a1b18ec38186a70cc907060e080c90261342e1f18362903b25cc40e4c87990e202258ccb1900e134262f686309a0f03841958a169a0b11fc2b94d03812e025402c874f1a031cb43c64cff852e10aa67ec307068d33e667c8a3299f706fc1f3842899f325dc66d4cf7875609e267ac0c9065533ce207880299e303b42c748399072015266ec5ed0be63372677c6ad0f5933b613b823b143533ae13c83650f6133a611d8cac99cf145c672c0cd0a89338e3568ce188e2199266fc3850f6133762de8a2a99b71c2c3ec4cd992ca206e41489770fb1206640d881899af1c2c6214cd592ca334e41489770fbd2bee57d8900999b33344b64cd18e021c14667c793146d33365d9854498871f7c6218976999703341954cc988e2331e3328cc595f624c2661c7050fae25dc414896519831acc3d64cbf8cca2ebc2a14bf78fa214c45fb4cbd80e21d0c426891d128923c64b888f09977114423d4cb983c20d4c19c4cb78a56170265ac0b7023132ce1cc8cb1847609da657c753047e1a6a656c39906b532ae400880508122cfa602c48f180932a6299848d194e1a642c787530ea2045c0424ca78036123434c869f0ea6091249cc9390d6e1aa45324ca58ea61e42651c059012e1cb43c94ca18d622b3a49cc9391595327e352802d005e1ac464ec9c1193719143404c998702011409b4c97957a164455849398d6229a22d2c7df12ea20cc49c89570db616943cd4c95880e1d5c4034c939332264c3b287630109320e3a7869897a3164c5e84c79844a097a63ac37f0f61319659987ac98bf25945734c59905224843184c43905230ce4b287ac985308cc1af4c279312302660b87ac91d725444754c058ea21a625fdc7010cf92fc6120835e979f11fc3514b8d8f6a2e165d4896495eb17243ed48af88fe))) (q (q (ReplayFast.packedGroup 6 0x1ea473e85c70dda39ea4c1c5310b1202d403b89830de70f8c37949838a62162405a85871306399c4088c2e9ccf1f8c03a807300ee10643794df1884e306c1a346f38faa386c1e887a90de6171a4c1ca371cce1fa44c1898511a237c41b283a70756287c50981c71d1b0b9c2144df18f8a0ce46f88679145d399e51b85310e6639d4519848d0fa2399a745c3070fb60d9c7404e89944e35a451d8d270a6220cc02b85eb0b222d642c381150a62123459d8e8797163a0e3ea87a89bbb12ac4bd8dcd92d223a26b4ca27012a024402b8e831bba37343d686a50bd636ac50f8cb31ad13a1604b80950e021e3c3c987470d763a145194e8394363a0c6ee4e858e1628ba741c0571bb617aa740c97b117a0d1a461c8dd118539fe3d486f509822c7273ec019016a236a732ce65146e349c3e688330e9e39ee41488009cf320a47364e778de60f4273ac7331ce719345194e719726128a5c5c99d13ae2e2a737c019091a04642c74e6d8eb22002735c5110e621dda734c4710a95399e4ce89d71a3e1ea2732c6b30b9238b2731c71319a5382e705832c9cc308041964e5f8f5a39765d087e69b1f1cc46c74e5b8d5228da72cc147141d395e04b80950e021c2c3c687471465395611a869a9ca72f9c3d74e518fa628ca6c5cddb1b16286a727c43106b539363238e4b8fa61ea2724c6bd0d35391e4a8894e9c8b1eb4721cb850a85390603b801b03c6130c37e4e3f8d8e1e4a71ec5290b0d38ee32282170d7e1a0271cc9650f6538de3a78759146e28cc33086a91c6b1c0c7184c6198c21f9a719c0f706e235841f48d83068d14ee00b801b0a7533ae519870319d638c631d86669c5f1afc33e4849909201c2716cbe90f5938ae0b881549c53103c4024e27892e18ba712c3ff1009259e4b387b499db0e346768a129c4724a44934e2180e6275c07080dd023120a602b88290bd1387e5f486b30f5d383e4158a330c8e28bc6fac7130fc120ae38287d6905337d42078a1b07fe287c1f187cf106617244eb8057133a17ac2958e0f0f520c1458e83150796285c2e3836708a21f6c4bb897b105220ac46989651162109c19581c70182283c2af85971bad383e6fa840f14360ffc50f87f707c61f3c4198e1f167a383a70fc0570bd6287c2e48059146e205c70f8647145e1c4c1f087e11c0e25dc507882906e2071c46984269c3f14ac41980771c3b2cec70dc01902d2236a70cc7d712ee20a44a58d3496871c0c33346dd96861b7270bc7a709822c4c1e785c69c2b11d4708c67d0d1a11826fac7cf106617244eb805900ae267470887a50f4e0c6c58e8321062a0f1c50d8a1707c2203c4068a37147617a41b685c7098211443958df5145e1a0c33e86bf0435384e3228a2e9c231f3c419807700ae17ac2f4852b10121ea459d801902d2171c1e886f10989383e51d83731bb938363a78816906720cc51b85ed0b923822705c201142538266dc8d9a9c0f024c04883ad0b2e3762702c0ed0ae9380e63b83289c0315b46e2cdc5121137fe1e286fc9b7f203404a8093080a0e742204af5905225dc57a4d2780ae17a2419cdbf0b9237fc405880f1476287c4198a1b06e62faa588c05900ae0f82419c5ed1b7e37fc4058a3b101e287c2e488331882283c03980770c3e361c29587f10fea1fe4588805900ae0e541f04b11943e31045078be9012e02544eb8059133a37dc3d88c750f1a0e2450b8a130626349c1ae87a9042e041c588872c9bff17246df8097012a369451d874f0f2237f65f48df69bf72ee43eb4da58e9e36926fccc8b123d369604b80951b4937de35287ac9bdb0ffc6efc74f1a85370e51987490f1d2ee65dc89769b7f20cc6d4c07700e61892419cd871b8620cc6ef8bdb147520ce6e18dbf1b5228fc6c385ed0b920d946f68a3b1066367c51b4833812e02546ea86a50f5e258c4b288331052260c4bb87e70fae1cc4380878e9bab025c04a8dd49beb2bac3898cd49be71acc51b4ded943616443df8de51be2319c6f68a1f074e285a6f8c983106625d43eb87130d8228da6f7c07313ae04e405681189bdb0c1c1b28c67143e0ec45098deb8fb608046f4c981116e0ca26e1cdbf1b52361c29485ed0b9201dc03986230b5e16c46ef8a3b0b22370a6f3c7771bc7260c4c289489b87378c408843b146e28fc3e28de70fae25d441989831b85379e51b87131bcb1af45174de3943628fc50f8de19b8e319a6efcd871b7e286c6ed8ddd8b922faa6edc09301220d941b68379142e283c2c98dd981c2053a6dfcda9147e361c2f685c91b7e28ec6ec8dab0fb60cec4e9808712ea25dc4198829130624843f387eb0c5e18c4160886d032a2eea6eccdcd1b7e375e3d88a3a9bab1e4c3c887011ba71cc46e8c7d71b9f159c3f34dcd8b922fa26e4ccd50f5d37065f487ae9b7f36a451f8d870a5217b42e4807700e616446da8a0f1b821f0c31185af0b6236fc6e48a369b9723146a64dc99b86371e4c18dc5906635ca6e1c7e71a9a1cc4519864d0dfe0f143d44dc180b2015c1ce839707c136fe4088a1f1b7b071c6ddc6311b731f6c6dbcbe5124136d60498091021e0e8c0a64db38d8a284a6cfc6b31b3e366a6d8c307065536be1838328905f20bc4934dad912a248a6d5c09301220d941b9838b1436283c0878593029936a602b86110bd132260878bd09173322445c46ef8dde) (ReplayFast.packedGroup 6 0x203c64a4caf8ca232ba5bcc36d16f12d3e0208b4e820300d408042ed811a0bb25a3c64d168d0bae04682ea8393022c0e440d38046034a06ac02301a90ba604682e8840b00941024207804a081a082c035020903fe01a80fe845b00dc116422f806e08ba118c0370461121e01c8486960f1f445834b498ca22d22023c021008d034601180d0966f1e8459b4f4b8f962c8a77ec29f1df936d62ca8db496fb1f2c5be4c7f8d7631fa6a8c6c51aa112460208490809700ec0254b2f8f9e2cba289c0970a25039601580e481cf00ac07340e9805603a2180c09506010bfe04a82fe83a3024c0e840498076012259fc041167d046601e8118823700f408d411f807a047a08ec03d0239091601f8244824300f40904477805e11da075c02b01d50c0e04a8302844700b411141cf8126073a589c7d1162511ee017847a88f300bc23c447d805e11f2110c02d04410876016821c843f00b410f421b805a086a77fc02b1dfd3af63ea8ebc997700bc65d4f498d961f12682c34b068e08943cc8d050d413d1e3cb830d040a199a7a2c31b1dad3d0e0e3837d084d3d060c685ea9e7f123c3514f3d9bc61fa227ac78b09ea1e4a79dc4bf0c9a1d6c37a4f398a2a15b279bc6ff0dea0a143974c49889e1a7a4a8cc490c6924f64a8893c9e6b33643d84f33844a11fc34f4f31842a09e2797c329116325a44584f2d8c022a9a49dc965108f25e449d483b9da21cf4038884712e620ec3ec87110e1e0152795c72300c13ca60bc87da908b21140384f2785820afc1a24f2587e217fc3f54f238bee213a790c97712c9210602a891d10813c7e3008f1d8a3e15b278dc7950cc93c6638287d89e2f173c5534de78a22379c67c4f15903622ea4a7c94f12a22492789c30701ee0dac1a48d830ae93c466a68f0f8ace20aa786c22501da0d22785cedf0eed207640e80089e130ba458ac055162a2292783c2b505660d12782c0c106553c0e3cc8d609e0311fc2ba4eff815e05f40744efd83c6088277dc4e10f013be623f86989def378c3bc4ef58b9e1f5a779ccd90f593bc640d898692ef25e44bb8b02909f01c442783f49ddf17cc72f4eed83ea0ca2775c61110113ba60b381b69dcf308409a4ee58d961f02771c51f154d3b863bc8edf8fb23b765f2894a9863288c4da8c309db70f440bf8b1a91bf25c446f4ed98fa21bda76bc23b06b53b563558d5a983309041b1490986e2071c6b0842718322422769c97b1da317843ed4ecf87e2182c3f54ecd81ee15ca765c49109e213fc3c64ec9881a2cfa763c2cf051d3b1659883289d8713742b64e4f8876393a760c3390312039a75fc40302160d7275ec7cf158d2d465a88ebb805e1a0275cc6cd1a9132fe28c8cbe92b325643cd4c45807e311275bc7571d6b10444014eb3805600bc2af4eb18a323562757c45709893ab636386849d5714c42e04ea98a5216442ae4ea7940e0212752c1b10b1d3a8e2e085c308ba1312750cc5504bd21164b888449d3f2e941944e9d88a213126bec79b1afa15b274dc02b005e158274cc74f146d3a5e404880107fe205a74ac829147628bc2e48e931c5924fe4b8893e9d271ab451d486180e203fc425894310c12ebe2a18baf0cd13a4618d8e8f881e0d8a744c0ed028a283a73fc1251a2539e61838b269c6f202c3df4d1f8e161f5a58ec7010fad24c61738780924f26744eb8d1e9053249c414864d1a4e1f444198057133a275c2f5852b0f522c7432687d100b213042e383cf1c2e2d1c3974927905224c463f8a370c9a349c3e886ed1066015c4ce89d70b9217ac29589271cf228fa63fc097012a1d1c63f49278fa217e46cd8921124e25e44948977131a1f5c3f387010e6239fa710c7131a1d38766318542920325a44804d0f88e2316657d854292631af451786c1146e1c4c02c872f0d4a20a43268d270fa2015c4ce89d70b9214442f5852b1cfe1cc4474c77710d3334c4a548299466316441486bd0d8a1b045178a13146e1c0c31d86a50dda349c2e487d712f625f44bb896912a225e4498886911d2253c49086650cce118c23882011446285c2958e070abe283c2888d9b1a6603040228253026615ac255482998b21bb469380570b921efc41485eb0a56371c4058a3f0bf2204450f8b811a1e286c3228dcb8faa2bb2414ca330dda17244148a370e0a28fc2fc8dca98b301dc4198d2718b21e8c3ce8e1c9bab1aa471b87d698b3316437680570b9237542f58597141e38844058811147e287c2fc8dbc9c4337544148e209c6f2be43334dd59466349c41980591baa28dc3958e210f9a200402b85eb0b92154433e8a2f10562be471b4e7d92d224c2710c0590e5628dc03a80770ece1a64376856513ae01dc248844f0cfa28bc3548d469bab025c04a87910e9e28fc37685c90bf2375262cc6bd18b228ba6c0c9891ad325a443448ed9b0223b2376c6ed1ad228ec51380570b2217aa376ce210dd9399e40687c29c43349c4198a270a621f542c3899d13ae2c7422b8d87878e171a379c3e91d151bb62e48d271d1220cc51385310b121bb43ea86f302122cec3d44cb5902230ea379ca1b142e0c1c298858901da01cc4eb8a0f02320dac05a86f3068e2f7c45d46f380ee1bca4c1c3b70f891bb66938d871ad228ec4198a270a621624744807313ae01dc2e48e071c42283c08c8cb50abe02d44c18a3f0f9a)) (q (ReplayFast.packedGroup 6 0x3c9c7d08100a08b118c341504390da18ba820ca1b141e36d4513503f88e219b281ecacb0e662b2281dca9d0e662a7a80bc3b3202d40e63bc877705ba3e0281bc51b0c82213281acc37065540ce32a82831db140c628b8570a05f033c195502d802a004401f50258c8a1c84812502b8a1640a602284aca04f1914812c6bb0cfd408e38a850f0eed4086100866ca03f305c3d8501d89f23a7280dc2ab043540663a38698a02f16543e150158bba176458b5013865a15063ca85410cd140465d2832c8a972eac2a54bad819a2eb4672500f8a36147440c500d8bb23fb2805cd9b14a5402635e8a9aa00f17b4802c0ed16b1400e293882091c3011442484ab095a2384800c445090d3ffe28887330eed3ff60228ffb838e04d27fcc4930c5d3fde29485931feb043c2c44ff38b2615627f8ce5d0f5d3fbe2e68fed8a1618ba7f5c3830f613fa6340867d055a086a7f3c2e708493f96087835c8463098c13081d504613f8e1738d369fc314445684fdf89f6130a478c8f110713f76011802506593ea628b8989131a24044868fa89fb72f342a14fd988c607d464d4fd7848a3f5600d81e116a13f4e6fc8d9a9fa32dbc3f34fcf98ae3d0c7e6c831131d3f2e363867e8f930ecc3e44fc990ae21ca7e3c9870fcd3f1627f84909f87191435e86989f8314b423a84609f7f191433e4fbd89e2144a7ddc2dd0efd3ee63d2835c9f6f034c41188589f6b1b043e04fb38b2e0e8c3e14fa58b2e3e927d8c85710793ebe28884aa9f5b023c04586349f572ad42f78abe945728ac00a8011002624427d4ce230ada18bc7d3c4930a853e961d987c282df064c051816f02a93e8e1d187c09f43217c4244f9f91ba261a7cec1c9104a21f27cdc00911c53e6623985429f2f29dc2f78a7490f321e40e44f9590e22bf27c9c51f0ae13e467c8838906fe29627c8ca5d070629c27c7cf8f06ee0e0c5374f8f94b20db452d4f8d9f1a17cc2fc8ab29f1b2af42f78ac69f17157c227858a9f13173c5624f878c32186c00a4f859ed2116c2c54f83851a3b6a7c0c50f0a122c627bfc95712b6245c4ac892915ce2f9c66d4f7d81ee15d27bdca8d0e162a2a7bcc5cf158d3dde03b80730c453dd616782d303e53dce11f86a29ee30a3479586f69edf13f427c84609edb016c2f48e9a9ed701e403e861e9ed3010401e858a9ecf06cc08f4f658b9e2b027b0cf611ec72b543858ace9ec32b547ad8ace9ebf0cdc5174f5d8e1619927adc63b0cc932a66548ad10e162b2a75dc02d1d753d6630e85010c4606cc346858a9eaf01fc3124f55805a00ac19c4f538caa188618b87a88c3b1884040861c9ea301f403c86249e9f1e143c386f49e9b14b432987a89e8f06cc08d4efd83660482737c64f0d31386e35586b51599012e048804a99d733ac52d8371148133ae1c3836f148932a638287131591329e52680f71511306e00d81ef1417130c37f4a07940617a42ac4a038abe062c2ac49ff822a0d724fdc29d0ded27de2e7891093e7114479b49df802e0c644ef49ef808200fc35149eb8ad20d2214fc1e3053d279e35a87ae93c7290c1d18a6e93bf03744edc339055608724ebc4790ab127561008328937b191c2958475133b130423042a38dea0a8c37f429f853e086a4cbcc1b0849264e1838f46930b193c65449798c9e329a4b9c6a719d525c62998e6e92d31f5470d401d939200724afc9b912bd25764da895c92b726c44ad4959935a25624abc9cd12ad250e4e8894292532714494491d9352247248cc9a11231245e4e08916922b269448a4911937a2442042c99d010923ee4ce88fa91f3266c47c403b805200ea018c9950061233e00f88ce92c300b477e404b8052012a024c0290091011e0448033008d02164cb8084802b0054042401380260212008c01101090076501801c92bf27cc00e495d93de00724adc9eb003925664f3801c92af281c00e494394160072494c9ff003924764f1801c9233276c00e491793f6007248ac9df003924464fb801c91f7275c00e48f993aa007203dc07b003901e603c801c8083010400e403f807e007201dc03b003900c6018801c919f264c00e407d80fa007201ec03d0039015646780548013233c0044071923a01c243fc91d10fd218e48e8862907f250c41f482592862092411c943104523d64a188f490432584410488792c2221a42fc96110bd215e4b0885691e725cc479489f92e6227a442c973110921564b98854918f25c4463489d92e22272444c9711111216e4b8885a909b25a442641df92d2077a46ec97912b105ee4bc817a915725e448b484b930a212a055c985015522064c2891490df237443744d79252135a43bc9291231214649489108f37257c3cd484d92b61e6a425c9570f35210e4ae879a89db23ec27644d791f2135a188c8ab0621077e44081de82f721dc0bd40ab90a202aa038c84d00e120fe425807080ab210c02a483d907a0152412c83f00a9002641280089047208c0044821904200225a6c6550fa62d325abc36b16ad3b6e3e98eda9b2b1ac46ca4dd58e26375270ac64f1c2938463278e10995300546544ca7802a329a765c0411d9533361c28ccc9cdf00547374e1b8a72386a655c0411955385e3e88e169c83079c72041c186fa070265cc31d1971328e04a8ca29d9301047644bf38d962fca60cc31d18313afe1cd8ebe992b) (ReplayFast.packedGroup 6 0x1a940a150e1936a176c3d2800f005a43848cc870110d1467e38985171336265400f83670fc225ec48091671a26150c838820303f6033c5d2c47308d62c3a0a1c00f001a002c3e087bf06ca04b409f8143174a24728c8c5db0a2e03dc0e39191120e33948c7519d8016003400790cf136226e44d687a71d3626d42ed85170fb625ec4be89751202391c5cf854317022744405801d233211c44e051998f4a00bc007800d001600b487086810e021a943658d3305ce2452867c9ad0f4e3a6c4da800b001a003c2ed89b90f4a2654017802d0836433c406881113a200748cc87d723371c043898683138146662fc85db0a2e25ec4ba897f120224345cf8e231a2635847678cf90e7621e2867d0cf231d465e4258974a19f1e9c74d89b50016003400789ad0bb626e43d083c7077a433c4e88805233217b41d98b251231433e2ed85f90fb62c944bd89a1121a433c8cb5199935a1e9c74d89b513721e840158029001e002c40288030bda3bf42808b25134205140e680850c3e1d8469c4b258a2e35845928ce4a32f17e42ed802b00520ecc0a281b91b7546563d087a7039e068c8c585c0a32713e42e24ba5860a1e940158029001e00340058147028a1ef41da8ebb122a27041008c9f08e20ca45d2866ca3230dc44378131019a463e18a89a8a31b1e9c2c88eb2a31706a40e74e31840638c28c4c72500c1461e02f872ca2fb0f44155917ca30b05842e2518392f61f628c0c5f71ef945fe2e487e0a2fb05fc1f0517b81ee295a8bcc3d105420f828bbc2a107a145d63bb8b9b0f5d45ce10b867ea2e30b9c35a877ea2df0dec1009166a27b18e43d1913d0cc93a061f483071d021f628b6ced522d724bc4a548438c76210c71a5169868e45341f38844a2cf39f445891658cce458e3cb8328961b07ec58650198c9a40628b0c71f0fb1457e31f830911b945761cb835aa2b700e458b9150a2b318643b18808a2af203480b5155835604628a9c64f0ca224a28a8c4e7229f068457e514d868e0af41a4514b8a4212042b9514984760e8413a514781860c2c1955085902242128a2c6af0f5d450e0098015007945063a3869aa27f00ac0178562a27b118c2ac513b811e0224256513985da08c289bc5190b5144d605680e496632cc41954c618e72120c63051338d4e2992898cd670f6144be0668132a0ef008c01080011fba41dc4cf512d90de244a895c9751102169a3cdcbb30f3544a631d884c99970df46655127889e11e2892c6ab1c69448e831884aa243115c27b84909c6b080471a511f9756151a88ecc7d1a99210e5948842a23700cc01b89f90402097a88cc0cd1931445e047808d0efd445639d87e8a227412c1008a2ca22300e401a8572a21f1ccc3f4510d84c6097c15982ec8e2b11cc38a9020a2170e0c1bd8aa0a21303342a351078d821f12882c5111b363fb431a85e1218d440e1718780a203248c7698fed107143fe38d87d89cff24344808e7f206143f62318d54a13b24044868e231a26427481850fb9b6e1f5a87cc29b0fb143de38887d8a1eb0e1c0e38428a1e7114423c50f182fa1582877cdb70c6543b62318c9aa1d7071c069504583ea4112874c48121b1439e04d8100965b07d459650e58b261572871c8b10655438623b8682a1bf0e0466550dd98d20caa86dc5290a563e3286cc5210ad9435e5f28bc69f03023c7c050d58aea434e64588e4a1a316445eb50cf81da40c2866c5170ad9432e02290290956119424350c98c6a3fbc863c1bd163142d685a85bca18b1c8433e50c390ae034a860c539063e1ea285fcad30c762b3285ec5111b3605dc31a47078a1a1c1c3bb50bb863a42e632a87a8979f08945e750b782fa171285ac1af0b8942ce0e4883f10f942c631a84cd0c61428e35c8045214542be12186a282fb05f405780e4a0030114255900109593ebe01c80331f5d42b626a8b16a15711fc25550a983ee0cb2853cd6912453eee39d8fbaa14b141c24184aaa14721b427484aaa143144c3c4509f838e109a824ca1700220054009891c9a434124238871d03f234842a1509d824a18c278bc5db1e2d21e67d690430c6221140ba8878a1370e6c7f250998ace1faa84bc19d032a04d284ac50709061292849c1a10bee2bf2848c0131229423e0098956a1032a448408a54a11b1af45ec4b7996f226aa845ce230c613fb62ef8fec814f15d42b680a701fd422657c87d8a10f026c2918570a0f72c5c83d8afca10b1b1c5c450838a0e18d2840c5ed0bf23fdc55d507f81823aa283ec5910b2e292a83dc5fd208621b42ef8f9d0c6941e6087814aa0ef22d460f8132a0eb07dc58740a38a46028c2b8507388ea1562838c51d018e1512601c609180541be274856ca0db1c7c38e8b0ea08717f48214469908a11a457e506b8c9a1a8a834c63b14f5419e53d873314f9419623884a888d320e4234881ca0c718fc31e881ca0c317e4818505f8a36147440e505d916a307c5d988b311d62ca4066804508e2412464c862d0959416e2318680a0b319147e1848d16a1415e4228afd1092208441c901508d12f1e45d8987068e1fac0768bc6a0ab145c55e4905920a344a829c53120a209042c7860f20594146120848f2059413e424885f01fe031c826c4710a8d412e044808d04c5412623886b10a861e545af5047856e0afc12d44698a3611a42a14fa1868e)))) (q (q (ReplayFast.packedGroup 6 0x47628f7c2450d4547964d6800f001a002c8f2891523de47c44e051f38e7a21128f8c36d236b00bc01691f10f5e25945f28645236947c6017802d0d4a326a8f7c2010d5e3b161b683071d8a1eba8f6c3f1068e067c3f551eb8e3a408426887d6a3cb003c006800b23ca12de25b89f6a3d30fc40798346a3cf359c2b951e5935a47941b6800f001a002c70f801ca3cb00bc01691e513821b2464d51e586da47063568dc0a37714ac2b051998d7e326a759c5291d6532762f187d6896f003c006800b0bb64704295895c839b0ffc0e6443f888e12da0e6c00b001a003c0e689ad23ce255c8f291e9101e007464e87af12ca2f948ed91990016003400789ad039a479c4ab91e523d2203c00e8c9d0f5e47ac28a8963191617b401580290c2226e477e8d61087e10ec8dd51eb993a1ebc4b28be50286003c006800b238220ac4948e4d1bea27028f4c1cd1a85479e4068d42a33307348cc51e18f3e20028ccc3ff1edb1f3c4044f2381fa15c2774c809086220020e6d1d9135a003c006800b010a3db43e7919912ae1024040836d039a257c30d8805101e007435987af12ca2f947918ee923b727dc3ed4ee9828614c40b38ee90b8d3c8e007800d00162714262882b13ee14c48ed41cd935a02147b687cf03993276352802f005a1a9c64e4ee98de20f420e6c00f001a002c8cc895706da0734427c8c312de1ec20e6c00f001a002c8cc895706da102479189a1039a201430b800b001e00344fb8bea839b07341b684090fc6003c006800b0fea1ec44b289631156322c427857101da06dc0a88167122227dc2d4484f839a0db4183818f0836003c006800b0bde17dc488884f01da3ba2427c99b132a453442783469e47003c006800b2332255c1b68307031e1f8c20d899b132a03dc8a683470f62258c6458f231ac14666406919923bf2fd44d25199801a002c00791df123a0c1c017802d0e9e1d6400e89c52332326c4e088438d56210a8efc143005600b48f04f6d801e003400585151eda02148ef851508120204007800d00162014406880f12ae00740078759138a13148ed8cc2a3bf003c006800b0c2e186c8ef40858eca1d8c04251e582860d941b691e39eaa26a28f0c3a70671477e488851f137147764068e258f9e38928edc00f001a002c2e485bd13ed3db63e689110a323db44ae51d987a626a28ebc5ed101131ce39c8c72a3ab20c421251d3884e05dc8e8c1751a25473e0e28426a39b0b9421251cb92da388c4b58e470efe107c31b51bb828a26820a1c00b001e003418d89ad062a24740a1895706da46ea630c60918c147262f78d9aa387144431b51bba38646ea8cdc02f005a466a8e3c3ef1e4e1fa28e1c96517ca470c3ed51c585161bda8e1c7a72383003c006800b0b92176c74d895ca37f0fa41a251bd8e023cd28ddc00f001a002c0a187b112ad46e61bf8beaa36b46b434151a1805200b48d04d3d8d5e080469e87aea3430bf413c518f8eae1d5404241438286463a8c6c6990d3e1d4c12247158402266c4ca801f0e2a46dc5af511f8c7a18fc40c505d840241741964ebb84ea09e416283029d3f11c45af832d0f2a447a6cac3b50f85050e0a1918d136a46844e084711d7636543528305001e003400586c1003a1c4c362891504023a7c81051a18d7a365275dcebb06ca36540a191b5134241e44d68369234141e6015802920f146d61c091a18d8a269275dc143001e00340058eba9b2b050c007800d001636541b287c51d7716548d089189b2b1e9475d89c1028646344da8471236a22d45d98bcb236a22c44bd88b316521e9475d89c1028646344da8471060a266c4ca800f001a007c00580cd018e033c4d085950f8a0ed448a87db193e40846ca85e30e3e46de31e863f161d46d63d28ebb1382050c8c689b5060a003c006800b236a03344d085950f8a0ed44ea8914a36b0c1419551b38e2646c619591af9162460a8d6c7010fb146861b591a0a357080435582e722ce235421251a9875a26828d3c14f029606940e75199801e003400586a50d7a1b0436289c1003a210c48a5191838e23fc673435586aa1a8a870c4910d45050e0a185c913721e843d3805b001e003400585e90bd63acc2cb891921c227048c885ed0bf227448cc801d0e26144435487d712fa25fc7238e230eee18dc39881c7100220344ad5199901646628d2c1c7234743ec31b519f87fe203440251919372050c2e4805b0bd21e9c2f58eb3001e002c006859712324644870919ea3430c6c4ac519f938226e4007800d0016467c4e891a10e6233e44c3898d17ca388c3eb8d9b0e1627243a38928a34326e43d2800f001a002c34d8699044a11fc18a831b123a3c4c4d6519f8f421e9c3d2800f233e1a64248861509ee20241e585c6a33f003c006800b0eb21d3c654919d0039464687089c1001e003400587b70d820074389919d0f421e9c00785ed0bf2274440088050eb21d8c3b29190a33b43ec6cd51998f421e9c0078b3d16fa20143ab87552323131404281ad0b8d43863d2802f005a433e35e868082870c6c0a14bab8e2600720a1c7a71d3626d4005800d001e176c4dc85170f4a00bc01689ad219e26c48ce919113420c5448e8367028627245d589c10d8e1a025d5c305001e003400586c10f820ed448a820108e20ca45d58542828726d48c889a10bb643844e08713233e) (q (ReplayFast.packedGroup 6 0x2c6291bc6010fd527267aa905c9373147c2f785709363003c006800b06ca26e44ae923712ae3d5448e89c906fe26c24e4c365001e003400589b912ba48dc4ab8f55123a0e0c4d281cd0286272476b523786ca003c006800b1eaa24749218d2f8b2e3ab24dcd20b12f6243460b8d2f139a491491b89b9248148de4e49236a47b48f40e65245801a002c0078365241625ec60b8d2f139a3d5448e924392320e04920d235134948fe1fc835aa47b165483c5237801a002c00783651eaa24740e6805b005600a44d8837b134a48dc02e8029005a09bc13a86cd244d48ee23892398bb6355291bc359028a069c0e749b986ca050c0e6835d01da0034005800f1eaa24741bd838112b6268408789b920c227444069031001e003400585ed0bde20143e689109eab050c7aa5235839a00a401691498d8a4522697c365039a00a40168d2f134a08ec6fb82749a5f1a1469789c0a467145c2b952318b7a140437a522f88360f82916c75f0c2a2022915c96319164182914c195032e1faa913c2c70605483e4048785100927261fc81cc935b0e6c9074685935a2734017802d0d0a27243638c9a8d0b26b44e687690d7a1a12912c2e71dc11a1602e802f005a1a1434086470e55488e3ec921f97ca234a8f1c573137146d60768bfc919720fc46583f6935b003c006800b135a24548f191b4a43733643d75199901e46628f1c14306ca0e0c8f15219963a1a0a907c10f17f94666202880285670af415941dd83ba483a159c2b3084926b6017802d233121e62328b0e839b002c007800d135a07344d8887912ae2b9c8cdd21912c9463e5f48ae6a27f2f94905508b801e0034005919a90f344fc90f8879135207344d889ad028600ac007800d001600b419c83ab075a1eec48a8919231e0074173922307c60fa44e887cf038e201421584b70bda422c46c518fa31e27440e689b1135a0fa4007800b001a21e44d48143005600b419c83ad1232487c90d518fa27e050c015802d10f226a419c87bb00ba003491183e30f9e350c75b8805231e1d2414781af07a1488e007800b001a21e44d48143005600b419c83ad1232487c0e689b12437071c90d84269a0b22f44868d04a4430f8c6ef51a9901630ea89fc879135226b490f81cd1362050c015802d227e27441f48339096e1f6c4bd8981182e20c43d88427139a071c8d44be98bb62fa289fd2210b9244fc2ed89b4a443002c007800d0f9e487c43c89a9039a26c40a1802b005a1f6c4bd897f1302305c71188310f62273419c83ab075a245448c8d37038e0b9c213863113920f8c2f6880b1009466e3828713233624a432389c0a43f21e44d4814306ca3d5290ec5d30fb5486e469921997ca12dc3ed52178a32174c2a252158e621a82909c2e70a221dfa908c1fd0651483e0ea8328a3870ca414b842480a7014c195842b02f2470c1754e0d900a3834404520d8e92205a905c5db0fb54826361869aa40f0a2c1e85205907a221c1034343860e0d9c4bd8981116222f441883291a5a0d0a901cbdf11a5480616a8418a3ff0a2c20883d0a3fb0fa418383671312263c45888bd10620ca46968344a3f70c1c1b383e701fa0d1a83ac1fd20e9305660a87b0a3f31824241856ca3eb18f441051f1834a04828f2c3b523bf1b143e2514b96ae319a82ec05d00b60f82759c0cd0bb631de63b832a896f003c006800b096d3a6e2fb9082993f16447594879839a017402d832507c11536066905c839b0034005800f23ca27344d681cd13a221e44ae8ead0b22165c4dc891901ee17e42a68e9b0a2a14ac2b889f71b891536006800b001e0f4c48e8ead0b2e24641b58591137217e407b830700b617242f4854d0faa477c8f88915193e311c02285f901ee266c4ca801f1ad222f46e6890d026647a41a4914d214a15c48a580a104522bfa8f8c029001e0034005802d076247c413a801d044a47d46cd51df82861edc3d4863923be003c006800b0d7a1b044e0801d20db08046ea4ead80b600bc015855f227e14ac2f44d1b8266346c1a44879801a002c00791e5139a0f4c48e8879123203344d6836b20da270429e81cd13a2016c2ed85eb23f2257c75681cd13a2050c007800d001617b42f989110faa14c42de8e4d0b8213148aa84f70b1d3ab62ed800d0016003c1e9891d060e050c4cd8995003e3ab45cf8b091e4a1f9c793873123f6248c490890117ca151441d85151c9a24a28fdcd9b0c5e272428188110d8e1e4421c87c09d5b176c017802d12ea247c3eb8d9b0e023ab44e451f98bf22c9243cd06d13820034005800f23ca27341e9891d039a27444d683070836265409185db23f216544dc85170bf23ea47928c5707de47ec47e891f10f215128fdc02f005a212c867c639219d47e68f289cd23ef0ecc5eb51f586922c2448f506d801a002c00791e5139a0f4c48e89ad060e41b449b8b29116e25f48fa891506d227528fac00f001a002c1d891f1003a1c4c8d0c5db0fad41b6006800b001e47944e683d3123a26b48d089a1076611c483689a523e2007438986a90cca1e548d9c5db1c4141b623883071336265400f836904021ac45af8e9f204218fc31e80cf018e41b28d0c9ad001a002c00791e5139a0f4c48e830706d603348d089151d3f08043588e9ea34303341b58307001e003400583b10d8a46848d9801ca3e31b348d051e5a3ca) (ReplayFast.packedGroup 6 0x1afc3228e5d1a9a1cc45198ed91a8215742e48d9a9a83284c0609293141e0e346a0529381b24a4614688fa9b431a9403a807300ee28bc74a85f90f5a39744b289630e6224bc6458571005e40c428a87951456288c9478a130d8628dc3998a330fa2156423184791b422bda947c7ad1d2a2594497928f0ab139861c18e60a51f28bc23184790cd211541008a170faa35726bbc365071a35da946c0950126024403a807300ee0d946768a0f029a053c056812101c223ec120904904ee0e0c509528b86ca05346768a0ea51306744245287996e28aa6afc5650cae4a1c2b2807500e601dc74a855d0a5e14ac2968d5f145623ec300923718ce0f8c60c8a1aa50f024c0488073029e051c1ca81210a5e3a542ae528581c21572941c23504e54a063348797065949fe36683a10f8100363e5800ca4fb1c0c36d49eb8f3227aa93dcaf708f149e600c80e69b2f1f4c6cb5273a4e60ce293bc3d907b6018293ac3170c960ce433f927383120abc0305271858217e48308517033a15b42748cbca4df209c4a3526d86420c8c4ac5115856a4452935c6c5174d33863818ce0a4d314a42c88558a0070634030481f8a4a400a0b9c5ab0b4e066c0b9881ea4cf39f44589265a2c619a2931c6c324c308e434d4d2b8e3a34aa92fc409100949763b2925b880e200a92cc80d17e9494e50d8013002200544ac523d97721f6c60ac629182948d63f48c0d24520adc57e466d804e0094336465b8cb6458a686caeb166634328c9c52b232632da917c0cf238a2f3468948f5897223d443a51e381723d1a8ecca0f0026005400889188bb30c1c1b383448a1f143c2ec8b0ca38b07142ee8630a3371e9c1ad835f0362046a8c4c33901663b028b2c095012209cc3de826e85cb0b9458c50d9888a43628a7c07500e601dc28a852b0ada17bc51551438eb21a62005c00b2285422e005918896c3002c5b0505180164142816c00b2059414e00590529ee3002c7b84f8380163e0a03dc00b00f53dae0058f6a9ea3002c7a84079801601e201ec00b007901f6005807c807f002c01f4f6980163da2020c00b008127be00589ee9f0b002c7c24b5380162d4a76dc00b1db53cae0058f2a9d83002c7604b5580162d52030c00b00c12c6e0058b1aa0f31e843d385c51066171a82ec457106601cc03b87a10f4e123430f83c70b893d5630087e69d5b20c42154e9f80161e9401f80410d4a1a7a697c7310d45327e35a86a7122a085c48b4bb180162ec25f7c4df229d2ec639889ee970b182c1f687ec961b17e4317446b88e611ac5864b698ae6139c2b84b5f83fe07e458749d187320fe47a249c1801600fc01e8305060e3a3c4ac49b183f60c2419649a9880a2fba4d0c0f702611a165c28546839b03344e6405b8d9a1f1a015c97b0053305c00fc6ad0f5d003e3e9864d0eba4712005c1cd0052002c4d0839507364172006c7591005002e34289c11362003c006800b0052073400f89a9072e255c1c989150d5e466c3da401f803e016c4bd802a80b700a44d8868513820734007800d0016305c02d895b073a0e644ab91451229007e02d801e933706ac08d405d8d5645ba02dc05d00b60c9491749958d86316a00fc00b001e003434289c1039a00a44d8899b003e256c1ce839912ae245435782010f6a25944978c2d06620ca406487970cce19a4269883924aa26524e6c6b108e22ec401649c98a3e27162f7856c936b184c2c449a581da0d8a0a1c201028515fe17081ff04b50c062eb87da828703341984085822e0d8a015c68522c22702014c02b136a00a4352800f001a002c04289571362493a015c9b100521a94007800d001602144ab87b512ca2f94007800d00161f6c2e4802b13ed00be28f9252805700bc01591ba810b00a44e489b1039a003c006800b010a257464f8d2f1d5a1edc91a814317fa073402e800b02360d6403f81a508821b041804143839a050c005835b06be100c08d40858d0a2704006800b001e3d5448e8471246a2454042857f126a2ecc38ac5db0a8515fe34289c108e21a94007800d00161b040169021003a033c06387170e2912de3cc832a805b080474f879716bd00a601489cd13922da401640858d0a2704358800d0016003c7aa891d0f32145c2a6895f247a2682016c00b001a003c4e481cd1eaa247434289c1246a245400e8bfd07f201740a1835b04860c0401680ed0e2608043e284b71baa1f5c31c879512f61a64486847f0afe478a016c7310d0a2704006800b001e3d5448e9235122a080435881cd02860d7401689d10e2614446f3877712be253464f8e7d207e26d2016c80d010a06942204029839a00a401689c5134a08ec13a49c59392476484589b10d0a270435687b512d623ac44b8965185a24bc100925922ca1a144e082010e022714005800f001a1a144e0847112ba1ab40e6800f0e8e193480c869b044a096c12f82d9008a3b2c4d0859320f1496634289c10402003c006800b204219a438086390c7624a43a390190d3611fc11284a304b6495e28182d90f194956233863d0cd126564ca801f06160c2440c508b801e0034005801d13621a144e086ad0f6a25945f2908b0fb1494e3008570a4a3071c09849c58e162712927cbe90f6949162ed9244a49b20c47a1524b91aa3d0a924c1bf1631491e1f18f42a48b3acc3cc8ce4a487103c6a1524187da))) (q (q (ReplayFast.packedGroup 6 0x284c507855d05ce288c87a85db11a62f94707469d8ac215a622a84788ab7016475c822122c9143618383f91435138628f8f9f246d0e9639887590ef21c1451941298aca0cec113836500ea01cc03b83a9209204a43d78963161225946168307012a024c0488ec5065607d406082731e1a051a094c565067604a4113c093012201cc90a4129814a28fc1b28df3012e02543a791bd0f1903e604a809104760e7c13b40a58d3a03b45af86a502521afc50984e10f6a25b442880a50bf243a2052cb5f0d4a1a7407681290d7e284c27087b512c625ac4758897074a1aec51b89d301260244043807500e6266403b80a50182026c0a38a0f01ea01142fc81d901f222342b488212092089c06480cd108a08c451182e32526158c41c84630a1a40a220fc31b0fa63d343d4852f11f503e65af81290d7628dc352869d01da1afc50984e10f6a258c05285f903b2024404980c1028e283c02280f5013625ac44b89d3010e2124113841e814b2d7c352869d01da04a435f8a1309c21ed44b185f916be1a9434e80ed02521afc50984e10f6a25ac44b8965185a0e9435d8a3713a601d4039899900ee03e42b490490ab62084052832a8ad3223450d80ed13a626642b48a0f01e20114410822704620b9c50f83f9178903e65af81290d7628dc0ec8b9f0d4a1a7407686bf142613843da896b112e259461683a51436274c04380f9083e156c50b8569141e03d40228849044f0b7411382608ad3024c04883950299156e18490a881f303b44e980930122021c07880f9141e21240a6873b07361fb41f58a1e883f1a740768b5f02521afc50984e113a6266440e885d083d138604980911aed107e5af81290d7628dc0ec8b9f074a1afc50986a50d3a274c04387b512d625bc44b8831083e03d402288490e760b743f682bd04c1107e50d80ed0126024450780ff029a06740c9839b1d1a287a1d2cb5f02521aec51b86bf14261a9434e80ed13a6024c0488087133203dc07e80fb06ee283c3da814d028e25944b180c1185a2e7c5848c8b074a17e487481d9083e2bfa1d2c3770749107e1f7873b0fd90e9603a807300ee0c3411491bf143e0e94854904883b32e7c600412996be1a9434e80ed0126024403a807300ee28bc2fc87ad12ca258c6168b9f0fd607643cc8129067a03dc6338a0f143e05340a383a5075e0304705904882531a740ec85690a42148c3cc87950a2a2d7c3528a2f0f5a258c5cf8e950bf225944978ba912d6225c4758c8b0252288c3f587e705820674616807500e601dc50d841f209226c42708739094628dc23186c30ab6284c0608e609363274c043899915fa212440e885f03f6029c334838508c626c4060855a83b32d7c3528a2f0f5a258c5cf85f912ca076434e8c8b0fd61f9c1608731033a30b44e9808700ea01cc4cc807723f215b457e884908fe12042668a1b083e1a8c824823b22be284c41083830402026c185832c899b274c4cc80fb067e448a20fcb5f0d4a28bc3d68963173e17e44b2869d175225ac44b88eb191604a451187eb07c625b460f80ed06260d8c1ae8bc5044a08ec1b28395143e284c5078d5f008a0984060841f026d04a607680930122145c23891f90a86151c72c80c102f2285c0a38a0f025203dc07a8127143612b4266831313a6021c4cc87eb0fce0f8c1608363178a2bf4112823b143e2c5c2bf8a1283b32d7c352869d01da274c4cc86390f4619143278b3b145e3a5423c80990bf215643d68a2312ca258c28b8471125e2ea45cf8c8b0ada237472c86690fd6120419f81d90623208c1884b5f8d3a03b404b80951a821ec44b28963125e2e7c5af86390f461934322864f146628bc74a84790bf215643f38d4d14461cc451b8da119c52d7e34e80ed1a821ec44b18b9f191625ac475889712ca2ea42b28077235a28bc74a86ad0bf22d7c51187e70e621a64248852d089e15621e4c5c507921bf25afc0ed13a6024c04880871332145c238856d0a86151c23f8481018205e48438147141e03dc0938a1b095a133434f82250476284c5af825ea35b1a740768d410f62258c5cf8c8b0bf21f9c39891bd0bf2159403b91ad0cfa11d42488698a35b288c28b8ef90ad9396604980910a2e151c06080cd1cb13506049809125151a762b28095012602440398d410d3a1eb43d886b906ca33b45098a0f04ee053c0a6823b23591a7634e8e5d8bf2397234ec69d144635042b28093012201cc398922b0f5a1ec435686b906ca33b45178a13141e191462d9215829e05348d6c0ad02411a766a08097012a1a742e49293146e17e48d689651cba2f9439887d71b431c043c6469d9a82159403a807300ee17e46d08571005e15d428a87950f3228ac23f91ad12c6397458487310d3a4a3490a822513d6286c11d869914261914947528d9cde4a3234ec5650d5a1ae45178a130c8a316c34e85591436089423a928d069146b62b280950126024403987ad0f621ae41b28ced251a284c13b8a0f003208ec090814c9b43025c04a890b121a21445f2898912da1eb43598a370fce1cc48d6878c9a831a946d086bb146e350494b8a23252615642fc851525294a5e3528517252d35066a086a5252f17e494ac57110a225b43d652938b9217e46cf4d418bf21a943d6896d1c46307c4b18b9f1b42145c511847500e601d403b851f1456145433a86bb146e) (ReplayFast.packedGroup 6 0x20dc51587d10f52237e29c853711f520de2e788c5066d10861f4842123051c5e04a809100b209cc13b83ab0441152604a809104f2078413b450f94360dcc00f8963173e0fa491e8c6688970a3468b43378be6319a014ca1b066e28ec1b9844b00522622225c54914350cde50d83e90fd2011c51b86cd14360fa44c4898d117a243471188370842285c2258a270a1e0cdc5114421917a22c4414809501220d9c18385d908421c5c1128a23144e09cc5968ea8906f22f436683e900ea01cc03b85ed0bf217cc5138a2b106e41241b3830708420d1c8028a22906f14c441ac7d5209d1c5e04a809106ce0c1c2ec8b27044a283c1da82768a1f381c50783711e062c9a19bc90d0d9a024c0488517084235842b68571142e283c23f80ed174e0eac80c83370289112e3668a1b0cae4b145118421142e2e9c2ca8a0f0bb635aa210c8bd116202540488367060e1764112827304ee07d41da8d9d141d011e50d83e9084228ec1b98aeb12de20c484f8a3b06e62bac4b18b9f12d623ac35383e90896288c3f48a0f07d231cc12389d3010e1cec5c08a270a52164c7928c670a2221142f688350b0e011c855444b947614f42258a270b320292225c2470aca2bac4b18b9f18e625ac4758965175224bc353851108e212b42518047106a20dc46f848708e2021c4cc863d08964954671854305364052210c76908361f8c32b92c70842143c50783b50b2a4a9c40a8c708a1f108432b92c71446286c1f4807500e601dc0e383710a1e17b42f98a2b180e14c4091882900e6373428886a908e2128c23f858f023202d4915450f86e2071c1f48c1118cd108632b92c71446286c51385f90a2e10845078d61121a26245c044218cae4b1c5118a270a2e17e41238a1b07d2021c4cc81230a221aa423891d311fa247c4a488e50a1e150c31a84ad0842011c38b9015106d474e2fc8141173e322c3f6856d0e6211fc36286988a1f14442fc89d3010e23f448f894911a223948e986350a1e12b425181bf008e120c41a92a3108a4b2639d877ea58f286c28892c5144e4b1c5078597076a089a963c5f907d2071c5ff891f0c694b1641492690a5216447548479089e162c6f791dea58720543df4d838bf22c9c6c18f7ca58305dc2134d078182341a95fc70524494af63598ef2a57705a465b52b980ee14ac297852d09862d3447d49f388ea27ca95bc9d3010e2eea95ac7eb256706742b852b186ca3cd2957c095012201d403980770f5a1ec435286ad0d720d945178a13196609e450d821706da4122669ccd312154ab62f287daa557178c2368542a553174c6e352a78126024402b814f029a02b407452a586e60d2a951c9d3010e2664172c2df05c94a861f18424a53f11fc835529d880a201294dc901253325ec90e52978d7a1f026bac09501260e746ba5295883207a41e852918a6e1ea2947c73b07de1fa2946c71b1e6941be275906e9807322c5cf8c02a51714e40b4922b8faa1702636c6b7008a0e1c63651ad8e261a9c621516588c619f25fdc7d708c62fea891c7db18c6485a68bc16911f5151e3ca863d0c7e345c2a350a98faa05043f38d4d0e6228cc37b84c12521413e0a08d5c9e5307d412f4f0d81763a3619088fa9ceb137c27587769ce70fa45934e61898216f2266c73b15f903c628b8c8b0ae22e7c4e9808713321f9c3f5873b0e72067457e9063099a03c48274aef8d7e2bba72cc2e70855117622e84c30a7223ea709c1410e621bdc146841e9c1f1ad46ad4e0b98b6284a210c4211a6536ae3818d3e9a8306f43184d019b56287a19ac7ad166619a20ddc1bb084d05060a086451d2905060a087a31a82191419a8a3b0bb628bc3568c0912f634043eb4df38e16199a0a0c6450281374e5f187b09b8725945adcbe5243905063268b5a81d705040754da18e2628da6bbcc2d17ca3ca41984b5b9aee28bc31c8a330cc22d6a6bbca2f066a3a4a680c70b1ce5331e6e387e698b3169c36a87e69797173c515469d8e26331a2adc70518b10cd67098bcb0d4a1a7451b8657066a0254048864d0ca226c434986b11426156c3dd82769363025c04a80591a011a763548657066a20a43d1869d142e15a44d88a230ac23d7c06e86550ca623ea4d8c7130c7226c25e5c3350c9a351a5d9c71313611a7619a86390d3a19345a1ca330cc22d0a34ec829066a195c6bb869d144624d45d984711796283c2ca9239144d2f2e41486571aee1a745118471126a2ecc0668bca8d3b1e8c34e4d778cae0cd43268f5e9a83288c2ac84550c8a11e219ace130f4620a419a8a230ab2115432b847899bb487c2134335866a20a43228d41146e202c51f85db19ba28bc04b809500b219343608a330e5a1c2c6e9878c9abf176c4154d418c8a28bc6a086390d5226c2670c6a919c133763d1879d00ea01cc03b85ed0bf2289c2c385890be6337422d8a2b098a170432a80b511f535063228713145d33763d1879d19b933260b485c4866b191419a4b5f97ca20aa59dc51108e21ddc8b58664866b0cd451f8c3b146e39d451787bf0d4a20a43d186390e2619343278a3308f215642888a230eee45ac67043358f7e1a9441487a3066a28dc3638a2f0ad215645118639085a26c62ed8cc8885b025c04a87010e16370a19ac7bf0f3a0cd43438802866b1f0c41487a300b2015c1f1842d143e0f841d583ad066a)) (q (ReplayFast.packedGroup 6 0x322c87489d313322064113896517ca305c043899922c24402499c07700ea01cc68a9049044e258c2a48593144e17e464590e91b1624cc6ba89d51435362e2fc8c8b173e274c04389990f320c2c1848c570fce300c2b8882105824a224eac22712ca30b403b807500e634548248d8b1a6227545094d8b80ee01d40398eed209135d6499822712c62c244b28c2d00ee01d40398d152092011c51d8095012602441838ec503ea0804509826f044a0d240768d07028924ce0238a3b00ee01d40398d15209200a450f83af0736284c2108a1a8a93089c4b28c2d00ee01d40398d152092011c51d8029143e024c04880a5144e36446c58a1b060e15241d784211425152604980911a0e053a113c07700ea01cc68a9049008e28ec66f8a0f0f5a34540238a3b0052287c32b80590d4a1abc50983af0a9224ca023cdb5144620a40148a1f0cae016402b804725b6384c96e88111a2a28dc39780e51daa1aa46ba8565044e379a709c5630aba14b423c42278e6628cc1d982270fa6384a6bac07700ea01cc824865710524b6c049809100ae289c75492690182039423181231b2241049628307142608048108d4786d2404268ac0291a29011e6da8a230052287c2c88a271aea0e9c76a8d471022396c0234d47812a024c22083e317973bc462b40479b6a288c2c88a271a8e00a450f8ed50bf201d4039807710224b7c51b84911bce1cc48ce852d008e2f2a6bacdb51446164451385f90b2e283c0148a1f02820254049807500e601dc82490d308fe4b7c5fa8a1304021ac41c080451aea286c07b83071846089434f87bd08820f8c5ff88ad0651308e1a48c2304bd4b7e6da8a230b22289c0148a1f028220443db8a370d323b5435487311bcd434e6da8a230b22289c2fc8029143e050403a807300ee434c40887b7146e3b548ce86a91bce173c6a3873114561a6429580470921434e6da8a230b22289c2fc8597141e00a450f8bf514261ac40228d4725be28dc6ba8511143612ac8698f7ca5bf025c04a86c10e8e1e4296ecfa5185e039296dc0190a5e275a969c82900ae3aa42c89269202e30bc23c8e5f80320392705cb7f202e04626dac029143e3b542ed87d712f639f44808095012211c42a187950cd619940fa86a50d62284c1d8827898730f8c0a1cdc70fd100a60148e0b1aa2050a20fd1a11445050e7058029083e289c6da882908361f8c32b80571426050c75485911cbe03941cb8c391e7b441c40a4e5f905249a44d8c01908f1050e51180290676382c20f90411e7a050c3988141008a11c44d890290952144423f8a370d821a624d8c0290676382c20f88e711d62f944928e5e883f050c70587310282025c04a85f925a6283c4d88a13083e4b645118a370d821a643c6847f0e024b3a4d8ce0b1aa200a220fce0b25a6283c2fc802902861cc432b8a1325b228dc0a086c113621a6c120841ea5b31ac40228387038e0b9c28886351246249444a8dcd1c8e098c81486631a654b4e01481431c161cc420d87e307464b4c51b92d514464b5e28b91b2a5ab20547d952d38282025c04a86c10f1a1a64380847f259e288c968c597220d4b3e2fc85170bb6334c2b652cd82461672963c3ed18ad4a8e14c842a9c1728ec01481430e62382c3d6896517ca106c3f188130fb22c0c7428a36a10717f4841522b8bfe474e1f687ea9c17050435286af1c15050e0148f3d028515262a482209e7b1ab451d86b11aa2284a72fd1d32455050e014814314761eb44b28be512c62e7c915807500e601dc9638b2d8bf2397a0a1cf3d165a00a418d83e30676050403a807300ee4a8c51187a9259a26244c688b1121a388c8e9906101da2fe41ae904906ca0e8c1d08a0f0286284a966c31b02821ea403a807300ee33e4963ca270a624b1a965c22303e5474e5139041038e474a922c37d24892cb603a807300ee1f545158b2d0be6373a951c0290636050403a807300ee4a8c294922b0f5225d43ea8b9f258f28ac2f987e6a54700a418d8141144e17e43f3898717ca358c59687a89ac70c6c039879f0a5614bc2968d6311f60f440f4835b06c60e8c08d523d8a5628aa915c141165a2bb28aec31322b9474e03a807300ee14c42948a2b144617cc2e58630a09f14c45764f3d80523cf45098d511476401661387e89e7b1fa44c48987182e2f943168a3b0fb23b563898a370d82395a755d061144d2cb603a807300ee1f4c3ea8a3314562c9e2e78d1e8c5b0e248a2442184023b12014c41b0fc6025c04a842100521c4c3858a37165a28ca014c4210052284c50d83e9083618b45198c07146e2c9c68bcef10fd12c9e3f18097012a1cc45934c078e66345a316c07300ea01dc50d8837145610840148a1306de0fa432b81410fa2301c51b86ab1d2a345c3988d8f0dee1304225862d1702319c51385ed1d5518b617389871316263c5f28e4710621f5c498862d0851345e79e8ed4980f108420d87e3012e0254596c747164f1e343c786c11025108632b805908421cb24a4c2db1089108650d802914261c044a48421142d25261b78201060e143e6f487d8884301cc03a80770e0220dc51587d10fb225d45cf8b81144e14c4827404790521f440a084c10dfe17141e787a88053286c32b8141012e025403a807300b201dc0238a3700521cc42878a3b0d9a1e34380872d0842285c1d58549062a) (ReplayFast.packedGroup 6 0x338c238902b0a8d0cfe0148a3f00e601dc19f85290a56187c8f0449f812a025c0148a3f0e9e1e443618a130f1e1c040798a3b045e090424f86670cca338c10084631446285c189833f0a5214ac297852d1ed6478224fc029147e18ec519840f0019119e022838d045e014c23f846714362e8c23f822f08e2127c511433f8cae3a540148a3f067e156224fc029147e195c02c87b312d6258c44b8c8b04be127c1008a1706263d2c396446788fe01141c6822f00a6195c74a8029147e1ecc4b5896312da225c4758c8b183e097c25584a9040215042318471142e289c5118529091a1564493833f9e961982117c029147e1ab43548a3b146e03ce4058da480a700a451f8141044a014c35286a91d321a6a029c029147e08bc50d80f1044a050419f86a30d3611fc02986c30d82284c51d8229045601143d9896b12da23ac60f84ab0952141c23380f30c5604d2079c9d3010e266407980ef15fd18ae3d98963161200a44e980871332071c0de8afd00e2207446680ef061e0fd41a3454181ee3df43158134893f14a48a78a2680a708940a08029147e0cfc351847f0d3608bc50d80f10cae021c4cc8a370a22127c46a8923129a150451d86cf15d6091c4b2896b125e30b447584a308de23245198703008e45d43c089d5052e0afc116888b1112221458b88a3132608140e1805305d1232651b8713005228fc3e586d1146e14441128141067e1a8c23f822f143603c42a08a3b15d625ac47584a308e2288c233896319162594616892f0cae1a6c367824713a626648ba82bf119206f44999181144e14a424689d5045a222c40e8099228e23ec7a98a1693ab18fc0ea86669267274c0438716919300a41178a1b146e144424f8923147e0cfc07888d50a92287c3e586350bda3ba238bd26f0e89152651f87cb038e18d42f68c0f1011150651b849f129a14441128141067e1a8c23f869b0d8a284c02284ab11ce24bc2a08ed5005228fc3e5822502821a6c3628a130a221a8c32b80770f0224c41248a1f207e203451192d31002124482e8f4c8a8328dc28880450956239c4978a330c761c0c3c082490ccd127e2888225028200a451f833f0d4611fc34d822f143603c46e68c1709562bac0228db314750cfe0148a3f045e286c07882250cae3a540a080770e621d3c3ac8a371466144431d87030eee253473e8c17067e33845758a13144628ec36292c50d3e1c5c1fbc01b09210cfe022863b0a2201d403980771cfa35a46e6890d182e33848148aeb1446118c51d9269144e03dc4dc8133145603048dd422f8cae3a540148a3f045e28ec6df8d51143e284c0e386b1070e011419f87310e9e1d6451b8a330a220b9c31d877f129a39f46b4889519c204dc1318a2301821984709433f845e28ec6a88a13008a1ac40148a3f1b7e287c11281410d461a6c23f86c1146e14442558dcd129a1c4c498422f863600a451f833f0d5a38e4117807700ea01cc1fb8a1f044a00a451f840506b60e448248201067e1ab44978c2d0876458c6ef8da10ccd0fde1178045005228fc19f86ad044a071c3da896d183e04d40768e90845f0c6c5098225005228fc1178a1f080a32b2117c07700ea01cc5098541209200a451f833f0d5a0cec11289d31332071c3da896512da25bc4978c1f1c4620c4207836301da04c409a81c10186427c15e822f1116223483188c9093e06841fb449f8d5a021c4cc86352162127c41e82030cd115060148a3f044a0e4c286c40f06b50cfe1b2838d07160e145098a1f142e10141898ed6844f3ab44aa40f186e20dd41bc8a1f1426496451d40ab9efa289a023c6a70c7636aa014c029008e3a4a014c22712ca30b403b807500e634548248047147602ac50783850052284c10080f100ee01d40398d15209200a45098201044e25945f2892f13a6021c4cc8ed122c247ac8af883d067e0c2c92a8820867f26640438047147601dc03a80731a2a41240558a0f070a089c4b28be522c23b444978029142647ac41e915f040230b44e9832d11ba030c8fa40f18f320ca2014c07700ea01cc68a9049008e28ec0558a0f070a089c4b18b9f005217f43f38739146e1b0c72b8f348053011c51d807700ea01cc68a90490156283c113896517ca4584768896316122e7c0148a1f010e266419f871d162e03c44e88a1a81e30e144e9808701e10cfe1c28f3481e30c1c8f491c715f902ae0148a1f00ee01d40398d15209202ac0788a27067e288c091822712da388c4b18b09173e2594616892f008e28ec4e980871332143450d836d1e4a15241d78a1304020cb406780c70a822374831885d10f604040e4914d186a2bf22a4c047147601dc03a80731a2a41241b68029143e02ac0788a27067e089c4b18b0912ca30b404a809301223b140fa8201142609bc112834901da3c140a2450d81e2289c01489ad143d0cfe182850d060e426c50d40f19446089c4b18c8b173e00a42fc85172062315c3f38c0301e20cfc0ce82c1256d03c628b85f9044e258c6458b9f12ca2ea403b807500e6345482489d3010e315c3f388dd0c7603c493840ab844e258c645807700ea01cc68a9049008e28ec32b80590a92164c51385f921d2362c499836506da0e0c50d8a13015627540e982211a6102ae64580590a46421c05180ab01da08ec698835f03ca08824eac5490b26289c2fc822712c6))))) (q (q (q (ReplayFast.packedGroup 6 0x28cc51f85f9119212a4231868103ea2c4450d83751efa243c48688971312097c67c822517812c460148a2f01e628fc5138053141e421450f8b110e622e767788cf896230e1c0e38141005228bc35e868103ea011441480771f861a6c24882250a5a097c2b088990182307c09b48c98bf2274c043899911ce23945f28b9f191633e462b85750582067441d483594261f240148a2f0d7a16445138053141e01140a0807500e601dc28884ab11ca37345cf894d12621ddc50f87311f861a6c2488019003611d408d82451fd22fe46df83e318ae28fa3e4c029145e2f5c0148a2f0d7a1f22113c511044d1f261b28a1300a6283c2338a370a221f2450f8227838e0b9c11389308f9310ec0148b77145d119e0148a2f1c6e119c50f881116ed119e51f83651426283c022807500e601dc0e38467142e0e5c50d87c910ca2e7c19b8c671456436c41a47c9905204dc09a80c101ee3aa45134467941e071c20d83651426011441483250fb20edc4bd89811ad220c409b842701820f8c2ae8ea91ac5014e4148029145e01d403980771c0e165c8248053146e1b1c2168a1f0fb20dec4bd88b10f8a0e8c50d88c9060e341a216c8110f91014e2cb8029145e144402991f7143d01764068fa480a73b7c498402980ea01cc03b8029147e014c5078467085a2c44405880d146e287c5d18e072092302c4bd805d08ce00a451f8b11101628dc5ce805323ca283a605c42d0fb12e8e0148a3f08ce2c444058a37173a014c5078ba3075a1f146d98467174600a451f8b11101628dc51185db1816398c4a54c0b88ce00a451f8b11101a287c4058a3705ce2e740298a0f075a1f14352842d1a652e8e0148a3f08ce2c4451185db101628dc5ce880d143e10b40298a0f00ea01cc03b9049254e1f841da897b00bb01745094b1188ce00a451f80f300ee01d40398b11209210b4233882900a6283c51b8b9d17463ecc3e18a1b11920d9418380c123612e8e51b8467173a01dc03a8073162241242168053141e288c95385db06ca0ed450987e104021aac8b3897a973b119c0298a0f0b2e165451192d7144d2c462168029147e119c0298a0f1c0e04b46388a230d4a16542ed8a270a2e11c4137854301e61b14473894b120628dc5098b291a66144481f8255095910b62168467005228fc4058da0935316540904993881e0d72464c093012201cc2ae88c9028d119e23387131325119e7498a3b18662f940298a0f1622119c0148a3f146e264c3858a330f9626a43c287870cae49ec3ed85c90bb6152451180e10ac12c462338a37005228fc4078b1096870a3437b49a99cae264e51d8e931de5119e51d89930d4a1a9c2334993947610b47794973a2de460a499cec5143523262978529024109be5d4892f04dd2216119835a8cc32cc43d7462b9ace26e22bfc3e7084d119e2338a36885b00a451f8713085a28da2a4c07500e601dc2ed85cf247a288a2a3c97f1302388c418842707c6475c3184541884e10ac15a82ea893f1d243e5880f1afd119e0148a3f0cae025c04a87910e92328a19fc0b10f510a5e29a853311f509be78d8542845f0c1c1a440f19e1a1ea205bc30712f622f41a4405380a6195c74a8029147e050402c822f067e28dc28880b7147609bc50f81c7052e284c3628d51143603c476a872f08ce28cc31d8bb314464b1451380f7093e1a643988777129a39f46b48b4302620304709449f80ee1244296844f0ab23d7c2b04467828201dc3e587590dea1a6c34c8457046a124447d84c30a6205a46054297870e01141738261112e235c69b426f816e28ec19f8a37045e014c0148a3f1b7e286c078826f142601141ff826f142600a451f880d012a024c03a807300ee00342208a33074e41241008ea11c6909be0149259147d02de19f8a370f5614441178029147e01d403980770e2602dc50f8817038e0e2c3da896b12da391c71187770c6e18d439885cf0bda28ac3e68800816f195c3d5833f08ce1b3c0148a3f012a024402c80b7143608ec202839919d209bc189831d044102de05b8a330836195c3d5833f08ce1b3c1238a370e2614441178029147e03c43d88d0d22ea25944b5846f0e6e2f9472382970f0102de32b87ab067e119c3678123005228fc05b849f143502de3ac87cb028201cc11d840513521a8c6748809016e161408d449f867e28dc3898029147e03c479a4467867e28dc389865700b21cbc288822f1d2a00a451f814100ee33b43da896512d62f9472388eb0eee1e0439882b70d3211fc25584a3008a11c42378a2308ce106c14b8a330f961bdc37a845709861244308844b196d0a5e0438999008e347c14b85e11e11119e117833f146e33b43da851112d600a43898e470eee1cc44b7883112da388c4b2892f143e15244b9433f845e00a451f80f314760cfc4078a1f07161ed44b28be508ce284c3618e570fb1119e117833f005228fc0798a3b101e287c1c587b512da307c4b5889712ca2f945d4892f038e1d3c02980450afe04d409b825f0136080450b84671446127c68f8a33062a4ae47a5449f810e26642ef85e1104a216406a446793a6021c4cc80cb0bb634843eb433f805228fc0798a3b0e9e08bc02986570282025c04a80750f221e3c361870114260e3402284670d462e7424f8245003607ac3d9847912ca25ac5d4889711d6097c0ff833f1446) (q (ReplayFast.packedGroup 6 0x284c1a18a0f00a6288c03b807500e6412418290de963f00a46f2434380a6288c2ed87e112f62404458805300ae03a41ab8d8500ee01d4039904914260c1451185db0bd600a451781410126024418d8a1b06d226a41d98a1f0fc248448178329065607dc0638343028e16543de8a2721fa1a021a1c97f1c46286c4e9808700e62664076813f02420d0c1f283e7064223ec221881d10322bf441c85050c5e1e843d3807500e601dc2f685f10b0e28ac22b85bc9353015c0748093012201cc4d4435780a6288c2ed8057005228bc04a8093012201d403980770d96119c82480e91716287c1d8827904ee07d43eb897b1162303c5078357163d303e18280cd065d2e2e03b807500e6119c8248029145e1b2c182805314461f644bd88b117160d941da8eb3141d2e2e18280950126024413c827703ea0cbc19480cd06ce283c50d835786ae0512598c80d0762333a58fc05708ce03a4049809100e60ed44d4d2a713520512588c32311f520ce0148a2f0f931b2c605450f87d2452a233c029145e1b2c04a8091181d0cfe59887b0825303841d4833881f303842ce405380a600a4517807500e601dc35f8467067e006423a852d1c7641242878a3b1622289c58f88331a4e1f34094855f0b3a03e450d87c91cf504a60148a2f0d7e015c072855301f204a450d4b1f947601dc03a8073005228bc71d904902821afc34081f50ab215842ce80c101f22c7c50d4b1180ae39942ac85610b260392287c82924d2307219fc46700a600a451786bf028201d4039805900ee32b411d8a1b067e124434c87590e9e1cac8b9867f209207d418387c91476496450f83670a1d1f263a78a370d660db43e4433f80a6119c65188fb171600a451786bf02821594376833f19da28ea19fcb1117b23aa43f8833e99db014c2338cad0476286c6ed8f34995b328c47d8029145e1afc0a080950122016403b82770d361a7c1b287590e9e11fc2488a370e561594288867d0dda118c6568a3b0d6639c43da4cad96221fd45ec4ca3805228bc35f8095012208349414b8b805228bc35f814100ee14bc29488fb09222bca233c05300ee28fc23385150a9214b42978529171623ec2488b491475119e233831b14360f1c0148a2f147e119c03b807500e6014c6518cad08ea00643d0805719c633b43eb85c90b9e15642b08a2b01ca17042c98da899db00640148a2f0d7e05044bd8975182e2e7c3f38c670e62287c34c848d183a4abc51d4ce380ea01cc03b85ed0bf217cc3769286995b0c8c7464ca3805228bc49384751c75303e10b8cf688cf28fc0298029145e1afc04a8093012201d4039807708ce303c5138c1d147602942ce80f9143604849588279028a07d410b80c120922c7e1b68b1e983b00a45178077105230742b0847511f612445a44c1d805228bc02b8c1d0b2e155471d80e4983b00a451786bf00ae2f5c5d383b501c9303e0298029145e1afc0a0807500e601dc2b286ed0f521f545158f770b9e307451d8d51181d119e0a0807500e601dc23385650dda1ea43ea8a2b1eee173c5888a3b183b1f5c4bd8c170f624abc6804b119d5202b45ac4467803228fc0298029145e1afc03a807300ee289c31284910bf22c442338a2b0a3e2e2c51d8d511f86286c39887e7131224346b08a0f1817165c5d1c3b50f892e2e51385f90fae25ec4bf890d182e388c3d68e270ad9119e0148a2f00ee119c4b4882918fe28ec9498a36962301d403980770b92173c51584678faa4aea055c7cf0f51014e509805301561ae451d40ab9426014c3528029145e1adc51b80f3147e02ac50d9085143e093c5eb83a308cd093e509814100ea01cc03b85970b22283c5138387038e17e4127824117462e2c24888fb0d3214bc39887a90fce26347118b110c612e8e5098029145e283c0228a2710520504039801908ea14b408d8fe90ac22fe406083e3026e360462b424f8b22165c0148a2f028201cc03b869f0922006400d847502362d8c7f440ab9426014c35b8a3701e628fc35281410676328c5d182250d361a7c398847f0fce2624486824f0b2e16440558a0e849f284c0298029145e1adc51b80f3147e1a9419d8ca302822e8c112869b0e621f9c4c78831049e09445bb8811183a287a5d1c0530d4a284c0148a2f0d6e28dc0798a3f0676328c0a08097012a01d403b8c0b0e623f0c34d8791048a204400d8a1f0922319c2c88989117a2e8a651c8290bda17e45138c0f9d5216443e28def16b1302e50980530d6e28dc0798a3f0fce262445e890d1746165c2c88a0f144e0dd44f58f7c9747284c0298029145e1adc51b80f3147e1a9403a807300ee2ddc5eb846710220eb450f904907d21762029c0531de628ea5cec38324352c462e788c98faa28aa41ac31b1c991f26398874f146e1b8e2889174844f07ac1224053942600a4517814100ea01640298a0f0f92164451386bd106a11fc34f8699044a1cc4464854f044e286c122837503d607843d4867f0dc61cac0798a3f0bf233e44c488bd121a27ae4f58d60844f00a451786bd02821a643988053141e089c5ce8a3e844f03cc6df8a37143e0e1c11348c9805228bc50987c90d7a050441a847f0d321cc434f8591144e01d402c867d0d0207841228b11146e1cac6f38759147d20d650987c9005228bc35e8591144e014c5078045028220d451b8c7f01e6) (ReplayFast.packedGroup 6 0x9360298701014a050403b870514661f2c12687310dee1bd457b8477098614ac1e28f4a849b1acc28880a508c6014c3828a33255e25ac47584a3095a391c4b28c2d0e361c6420d8087133209346cf85e10bb62104412877f1152216463f82e9070640a412a832906620c2c069424d80a61c1451986b30e361c64288841b255e25944b5896317ca391c4758b090efe3b443598511014a118c25184e708fe12b44e9808700ea01cc4cc8077108220e458b88a918fe21148a882e90bea17ec0cf8383205209345158a270696283c2988a1b021e2e5a63fc47f005228bc0a082dd14261afc8a14c1d81860cb22a5ca3b00a6274c0438999147e4abc4b2896b12c6305c5f28e47173e3b442a58a370a221c6438d86b301e60d0c41c85ff108a1e1688a92c88a9728ec51f92af12ca2f947688963173e014c2a58c1d0f0a3a1260ec0530e0200a45178097012a303e35d878c92670c1c782478580a61c040148a2f028201d403980770e621e1467c8eef144e28ac29887d50cfe2bb40fa89328a97014c3808029145e274c04b8095010e266435286b90f1a284c3988c7f0a961fa43f38a3314360fbc2fe85ff0e2230263878b18971715dc3df4b318b2a0eb43e249a9808a0e1c13148df828201dc00d81e108bb124434f43c3828201dc297852d092223ec0f0869e814b02940148a2f02820a5c33e40a5805228bc05283c2874b253449840f18f7a051a052c0f1144e00a4517814100ea01cc02c80770f561afc35d8a13146e0e9433b88c91466117451f85f9014a16642ce929311be412410d8feb002e258c5cf87d31b2e42a472048df805228bc10980e10ac214bc29688fa88bb00a4517814100ee1d643e586f70dea0a7c0f1831508ba3932464c70500a51bb62fc8d4c874b00a451781410749143618d850c81e300a451780f10d7628da266c313021e0e541af44cb85c2109220fc01701c903c60148a2f01e20f0e35e8a3a81e31a9460480f0874b1a0c14bc70100a503c6029851100ea01cc03b87050e321c6c51980f10f961f4451f8a2b0be60d0a078c0530e021c14519871b0e3214440148a2f02821a0c0788a3f0eb21bdc0f18297078a3932078c5650dda050403a807300ee0d0c2f685f3145614c42de85c1098203c21a1c98901e6248c4e9808713323b4c31a87e7162e48a426640f38bfa3002049c97b213a25fa048c6b71ffd014e1d283d301e6107c4bd8c171bae107c4c0883112fe388c4ba8881173e25ec4868d69120203cc50f83a5064a0d0c0298a230bb600a4517814100ea01cc03b84cb0426024450d8093144e145c2a283c30f52237c51585ef238a18c489b81c7037e02740688fc902a90f0e1e187cf17f22e2c51f40939436119c5098a1f0282159414b90410f52071c022813501da0f0c5fc4091805228bc1d280531446176c1a18a1f01e6107c4bd8901121a25d45cf897f1c46260441884cb0426050403a807300ee024451382970f521f3c51f8337119102461d280531446176c1a18a1f01e6107c4bd8901121a25d45cf897f1c46260441884cb0a2e15140608b81147e00a451782130282024c048807500e601dc19987cf0f52237c51585ef1372358474444cb88ce284c50f8a230282274c043899913521ea428a8b3106720eb450781c71a6e15142a186370c62109c16d82e10196132c58b8bee9663145451180c10a8926a6511807500e601dc1e187cf0faa28fc515833714360e5c5fc833901da362475540f3874a0d0c0298a230bb61f841b28a1f005228bc04a809112f6305c0798a3b0712284c10b8df704f103ce4bf8e2312f624344808365143e00a451781410126024403a807300ee119c509838706de283c8208d130182051419c80ed0426418451f87cf0f52237c51580f30bde366c51b43a580ea01cc03b9049074a26a45988a1f06f60d9c5098d5114352cc60298a230bb61f5c4bf8e2312f624044d4836500ee01d4039904900a6288c2ed8c0f14360dac1b48a0f14264a9c2ca8b31144e28fc6aa85f91ff24b3a607c97b121a0d9403b807500e6412419d8dbf147e3544509838120822ff45c5c0ed20c126a603b807500e6412451d837f143e107c4bd8c17255d107e029841e8a9700a4517809501221afc65943a5874a014c51185db15f50e960298a230bb62edc79a8a3b00ee01d403990490686014c51185db028222c448683a5144e339c6898d55141e0304231854b17161ea4513807700ea01cc8248a230126024402c80570a72303c4d4814501da418451f8dbf07c1303e0148a2f0282024c04880730746286c0908307028e0ca43de81f50d012e2e5138029145e0504049809100ea01cc03b8a2b137203b40a28147076a1ef47f4853b0f51152e0298a230bb6289c28b87cf147e1f5c967897f1c463e9c58643a580ee01d403990490686014c51185db02820e940668ce5242e14547418a2a874b159445e88b11e6a28ec03b807500e641240298a230bb600a451780930122283c8208595060e4a9c1da83b31426287c3f08329065625f40fa80c11c8e051c07683491d02092c1248a3f0d7a38dc82c83a5146d0d0e0298a230bb601d40398077068628ec18a90490636286c1b68dfa86870c8c1a14357819a0dac1954343862a0d5c0298a230bb600a4517814100ea01cc03b90491b0a0d0c50780cd163e1a04231854b06ae))) (q (q (ReplayFast.packedGroup 6 0x451a748c029002a423a746c7d10de93a2601486150c2e3a9a743c5ed10093a1640e8b170612283a741c80317660d8a740c029042e49cc8b94e7b95b20fa454f4e79805249da739c7ad12da388c4b18b9f12ca2f942fc85170bb633e47688631199a410c3f592290582288a738c5db1a3d399632786511229398e01480609cb700a400a909097df00a41af869f17de1a6a72bc5ed1b35394605681189c831e9434f8e6f1c7f0b4c1224e39863e005c5b18397015a276a02dc3b11022016a71ac01b097a0a3a718c6c50d35389e08a83629c3b08347ba4e1586460c8448e4e1380fe020c24880190235381e3b288089bef1c1453d4def8d761a6a6f2c9651bb72f9477a4dd79112220a6e5c5db1c5936fe66d8a7a9b6b1d544004113822601e26d9cfbd203136ae0d880be9b53176c6e34da58f221e2c28187011b4343ec3174d9789de144a6c8c1ab03620f426c7c4bf1e6d362e28b8e209b13104c4024d858fae159c6334d81853a0bfa670cce10b8d35d6121869a9acf1cc46b1cdcf1a3d35465178a729a7b13dc7574d3b97ca336a65ecb9f11021fac3f385a70582139465e4d31895e3cda693cca90fb1348631d8f5c9a2b0abc1104d07a32e1f5a680c05f0bd533de27b8457098533b601480110015339e1008074997732ec671c5c70b7a33860c085ea91ff071c47f8ce499a306140e74ccf846e0d6a656c0cd06fa4942651c18907c131fe0fd8328989306cc5d94c458c321d7c4004c1b8ec2200a607c7010dea32a25f7c1b1167d2ece16980878052021a5cbc0290c363e1c009801124a600fc01e836296773c5c3eb4b1f8f2a3e9a2a6c3810a992c461b88e7295ef1af482c4a1f8f42287a51fc36b1cf11c363868e3093ff0c7c4ff4a3b8d522cea51bc37b235528ce3898ee0945f1aa45d9402d8d6200b22a6c6b10a9911ae012846a944f0e0c69e4a23811642ca4f9c45513e5287e3d28c1a943714b47c54a178c7649f2509c37d1d65283e1bd921093a71e8c7c249a58a5a38524cdc63b19c126663a99262924f1f4491648fb8fa647fa46fc08f17dd23263288f7290531f3c75b46718caa365a2a5c7d11e7515263ac906a88cf19247e043c38ce215a21a1c0b522a90a5e3269152849f00a40098011002a256a0a0c0b5133502960148011002a004c4f74097847629aa04ac0291889021e009902c80ef21bc4834073916201d202bc9a50ae5014e00b82131d8100a60438297028200a4517805314761b1c33f81f500ae287c04a89891162025c2ed8a2300e6286c03a824f142d01d61b38dae80e700a451780a5012e176c511847500e601d403b85cf145615240a08e86812f371c04ac0531476021c14b854b101628fc04a8097005228bc363878d0e62015c50f80a5028201d4039807719f21f9c3f48a270be60fa41e18a2b1b96286a127c053147600a45178087052e0504363867f0426119c2a5880b147e20a402b8a1f014a01d403b8475068623ec06e8ea90aba124412782450d3d20ce62484768897173c6dd4053810e0a5c0148a2f012e0254607844b00ae1eac029808710263a12225c74f010d0f0e229852908ed021e51b8087119239421a1c5290785093619087a8810f28dc1268029145e029446f8475147e0a5c03b83430986363c0434343946e232451980530e361c6402b824d102a00a451780a511be11d451f82970a22050404387310dee112c67188331476330460b8342906700a451780770d7a3f0c5ec8490810f093451f88df146e015c40a8a1f0a22021c51d892700ea01cc03b87e7131a388c31a81c7141e381c4198fb32092284c8fe8a1a924f00a45178a3f0bf242345134087946e014c38d8719049a28fc02b8a1f0a220294231808713321acc660900512d6305c1f591cb11d60d0c2f0915b0945237e1268a3f146e14440528a23124e118c03a807300ee232451987d111be28aa493c0a508ee11442298a23049a28fc51b851108c6050403a807300ee237c51587a9078e41e246fc5f30a32172c7ed862e89cf146470e921c849b0a5c1268a330f9602940a080770eb2249c37a86f708ee130c29584e71e9509364648a3680af0a5c1268029145e025c04a80570d8e20443c94057946e015c4648a3289cf07bc58840599c46095202bc0a500b211dc0148a2f049a050435e867f00ae14bc2738e4c80af00a451786bd1052015c47d821311be164475487c507660392273c1e51621016612680a50282114414b805909ce20443d08a3700a61c146ff8a3289cf00a451780a508ea288c22984e7147e0934231814100ea01cc03b8059102228dc28880530bb61c1451987a90fa228ac28c8fdb04a9016600d8029145e09340a080590d7a1f0433f83a717ea086a493c7d315ed152e0148a2f012e025471f44e7805228bc12680a50282025c04a880d09ce114c22889270f521f2c51980530e02152a493c7a1078a0a5c4068029145e050404b80950dfa28cc029854b8e0a38fc51b44e7849a00a4517880d17e620a4052805708ee139c2a587a71b0a249c66787bd0aba02c496e4927805228bc0a082970cfd152e0528477049a20340a08097012a152c3df854f0f521f2c5198cd100a5152e58f824c89cf20340148a2f074e30bc49387c10aaa19e419c434b8a521ea2126c24d1a7509562f985cf0c5d093651d80530a96093451b880f1d09) (ReplayFast.packedGroup 6 0x14e403d53319de21faa63ecc7d1be54cbe2bd8490a65b0b9c54d532b850e07ca994c4110826004a599cfa70f5d18b65678b3314da18b4551532785aa0b3437b53259f1e1eba2e1c92d16522e7c4b587eb0f5e2b6a2dfc5bf0f3e170a991c417082a004a990c6a303d61ea2342c6850f5903a60a5814d030603a298fcaad0a2e2ae298ec5310b0d4c6e2ed8aa8a6332b4c6908acc96672ccc7b04e73883a39ca98bc5f915694c5656c85f915714c4e32887a8a6233f347c1530fa61e2af2983d30715ad4c3e91c8ab0a60f2b4c9838aaea61b17e455d530b95a229a45658ad714fa4c2631d8a26a60f176c2ad53059952206a5d8cbb10e660a5a981c36506da0d7c9295301862a05f297fc2d10831320e0d580b502411bee3ce86c119051be637d879d0df14bf60a78f4900953b6e3e98edaa5f708041bd825e9cc31f4429b8e60965714e459552f9837a18c40cf8134a2b7004c8ad4d3f8e2634fa97bc2fd0d8609da4f5c90b117627aa97ac52b23263a742e2433f8ac2030419f52f38f1e1e24161829d0d920bfa978cd550a8614645594e539ca62c0a96dc75925b54bbe3d28338a3c3191411a91e0a5db085439552eb8c8a1a6435186bf04894ba62e9855aa5cf191435f92e5841a2d42971c4631c754b86753859325094b7e2c38589091e043467652dd82ea288a96dc7cb10114b4e0708eaaa59304242c752c58c8a1afc34d52bb85a20912957c61b255d4ae6328864f12b14ade08480bea55f186404352a78d324a4e59790dea513041c1dd503992ca25ac5f28e471da243fc81c516da24a1c0c8b65287835e0c6c4fbc3d105420a3a005c00b0c3618644fb87f90fea434c5cb87a50149434e30d861919e6090c86987a5063a48fc35150d384860d8c91a8585119133ce18f80110486389a4fbc00b0c32186c4fb8115063e004420a8e8293ef33cc00586110c32186c2f687650e9e1ffc7648b9721a6412472d801d1d3e0e0c3da896d1c4627dc6cd400ba50e002c7145287802e45549438415082e437a943d155063e202434b8e268017002c4048e07247a306491f858f1eda1e9c244c03f06c5002e20a84170fee434c86f800b00fa193c24483590d45002e00590b0a5070c7403c527d8f0619fa93dc5cb19c949de1cd8360a4eb071c5818540a4e7157c50180e48277158409d8558a4e30e7c9314489802a12247b6526f89fa2022931c41724a3042c1b052098e9e482291fc48d008148f608b905ca46b48b41b18e2720ba426c8e3803ca45b105c04251ff86360d6a8fac39f0096051a8f9c40b0025479e5d9869e95df191457751e18d7e1a7a075c0bf031203aa8e5c11708060d8a8e3c48d0d4546ae0c480e8a3370e648025197822a426a8adc011002a250a8aac1150a6a163a8a9c403012a0c4c1c8840119da0d7a8a8c75d0eb633b28a7c7510ea633b28a5c7910f120aa417f4887910e20f28a1c61b022e105c03f8c190d2e3db42c7853500f144563a78b2ea1fb1d3c4078806a1eb0c4c1c98ed6a1bf123424780110081434e120865100261d8c79f50b3802a0044009895ea1633ab405286890f46163a856c2431dda163a775c7cd1dd542a613b8275054a0c0a84ec7cb0ebe202284dc6510c9e00f2073cec101ce087602f821c98430e3402287b5184204ca848c86f1301423e1c6804516e1423612184151c0e1e7434d508b89e2124283cc213067141ae121841506b541763b1876519d941660c685609edb3b24299858e9baf29b45408e3b159d0ae62078f6c83ab075415c82951bad414e6258632a0a31cfc8f9504187362ff2816c409100540ae28b91e70f59404641488030eaa33b2802c23b06bd10762ed87db0bb617e44bd897512fe305c5cf8e230f62315c20e8630a0070f7c1ee8e629fff3aa47edc1891cc53f167e285c09f9332dc7e2c1611cc5092615984250652470c1248dd7845a375c103417791aa25ec4c48425084e1f643ed8299246a05dc8564c37884a30dc1944fc18b2238f27d3cfa7148e0dcc5224fa787160de45414f8b8b9611c47ed8d529f0f1ad48ba4f858d7a3f0c34d8cf703d21bfa7c1c2e721e93dde34d8fc50d3d3dce3b288029d4f14a4753896517ca14ac7b8cb9515653dae1eb83d51cc53d7e2588b189ebb1e7c3d186f71ea70abc39746dd8c76336c38586dc9d4f3a9c35285290f463d7434f852d1ea53d76294852f0a5a257c11a86b914c13d4e7e2869a9d4f3a9c3d74f3b8f3e1e8c3b1880909fa1a8a753c5291d4e2a1c1b68f3b14e93a9e1b285290a5e14b44af87a71d4e29d41c1837f14c22a5c119923e9d4f0d94294852f0a5a257c3d38f5306be0d6c8cd83f901c22a5c753838914c13d4e11983d314c20e2454b4f3b86e60f4c54b422986de0c3411491be805300a48014f2b805249ca78dc02924e9002e014800a9e1b00a48454b6180522d82776c02920a13ba601490529db700a47b84ed580523e0a009c029002500460148010802b00a400a4ec980523e1a5a9c02916a53ade0148ec89d6700a476d4eaf80523caa4c2c029130932ae0148caa969f00a45a74b5580522d52024c02900912cfe0148b3e963700a458d4ead8052021c00880150026010435040618052179c0304eab8a52164c2af4ea78f4e14b42978339041600f26f9c63b1be53a8615582209d330f440bf816a9d2b0e7c7f24e9386fa)) (q (ReplayFast.packedGroup 6 0x179c2a893790032118c3528efd0b8618549b685130eae0bd4177827f23160b5c11286c3009610840a3936f1a4229fc5668aa114d61c2c66d93d9a2de25ea2e1cb8d26fe0f242d885b300c245dc18d831508ea4de422a844f003617b42e484630d4a3d849ec807f0d8609143518f6b0e6210842e18d6315994f661e480610c4a0a9c7b5881327b94de65c683c916260a140144e15850a01825c6c3c926fe2e3423b85b326f216c42d685c900c20a048bb83231252255c661801d08c61a9435d8e1485030c8414083d09c2b01ec9b69318971b0f249bf93791cf216bc2d885ad0b92118c35293d927f21e94191831b1c2a49b437e89571ed20db4142895f00c22e344ae53f98b6616c42d683d127060a14030847aa74f0e8c9d353f78c264e062c89380a7eb14043b353f388aa113c00d8aed23dd4fc62ed8a84a7df32a44c489871cfa2f949f693ef15954fb69f68f5b14f54fbe78c8ac8a7db3d6c8108a66a7d7299c55b8a7b1556294428b81cca7d31f4491853e78fa24e629f1c455089e183c309851327c600529f2ca730402297a9f1c7530f1e0b14351511d95a62b3456b87032239348e53d8aab153a32b452843c9879214dc3ea84511a461712690c7ad12ca258c4978b091a422ad45458a4f14f203dc1174d2388aa348a88ecad3159a2b5c88e8f5aa7c31fac9ed8d4d2785391655693c11c8a2ae29efca9107d22a82880ca9b18ce2a2a571c743127e4402316cf6b1025170e31685c315c64e1e1b9837714b9170e9c385c2a7bb13cc280878ea7b72a746338a8ca46314dc85a9231273200529dfca7d15722ab49e08a8f164a294a1e4d3bf0faa0f249ed9359166e4c4a9edc7d5277e0f2480e85c5078e4e0c23c5377901620a21e4d3bf26ee19341e45377a1e61af49bb53d98faa19c42dd93bc9cef1e943ea85bb1ced4ee6191831b078a255c4a18f8f27723b621e4c7d507914ef619093bca7af3e443d742f58eae203c17a53d58faa3f129e9ca8d07d22a729e8c03d007e0d941b6836112b14f2e0b383d0a6ef11e49e593bf26ee0c847265377a77e4f2c00787d50c9a2bb49bb86bf0d7639e435293d10bda39341918957003a250c7c78bb11fe14f469df93cb001e1f543268aed26ee39e435f86a516563f140208957007a250c14293251db2258c3988b9f0b1e33e44af5377a6fe1d64775937688432b4c5648a7b14ce108454653cba79611e277bcd4d0e663bda9e7c4fd0a021a8a995c3210ca24cac9e6c23f00254f2e9df87d50cde1aec23b92f502d24f2c98187a8a7970f1c055530386424f1a686c957123a00fc01e807b122e01f403c801d12524c0c68653c9803a2454494895b0e6245b29e3c07b00fa01e49a853c59e322b629e1ce7b151d4f062ed8aaca77f14ac23b4e5995a22a7472c8a66a77b0a341e853878f5a259449793871e6a0fa49ddca9b0e162a729dcc7311fe14ede594897d1a4d4ed62ed8aaa8c5b18b456d532ba656004a9d3d3a702353d5e0418f56a767090c1ad41e786260e5c9a487a903ce276a519c2e714654ec60858ceca75f0d6c09c8362a75b2adc91c8aaaa7571c143bc40b5816a00f26fbcdf714f94ea65ba8952978714c45e153a783664e9a150c2a103e54c369868adaa74f06ac2df5055a0aa2ac2918c7d1097e48c29d2ca8106fe2a8a9d1cbb306c10a663bf82990eed4e865248a5f1fc62a529cfc3b902893dd63d38f752665221e2ed8aa4840b221c102532da65a29929cec0a5119227ba9cdc0ad00794e6637a82cf0df94e5e5458a7906da0caa9cac20903e54a0e18f92828a974b6c326854b001a185c3fa85491db20b2c05253938eca08e4351539189f63a72819c15d02ca40cc731528986c60d6c944803ca71f43cc3a3864d1d1940ce8198078847b0d741ad803d047a33b27b0cadb18ca3d828f8c14f13be47c40a5538d959e2b547b08af91a3d4e1e5458a8d1ef63d6a17ac2f50f1d4db630a861726d94e062958fc1270e162a9bfd3810faa14dc22a937ea6cb2b34569863b26c94e2e208861500294e2614286fc87ab0f5403053878c1e33b29b3c1b526cd4e163d4832306423da29c1c66f0f514e0623b84790cde14ac9c053718f4a19549b853818faa4dfe1de87a8a6fb0ef4055531d8c224c729bdca8d0e0a2a3a722c5171c894de62a88476a6ef19bc2a586bf1e961d6499d82270d454dd61c99348971b2e346aa52bf94d62b5c95f8aa0a6e70e549a4534386264d0a9b8c0bf00f14dbe7c88ceb15414db6744936b802a004c0088929122e1c2c6328f5aa6d318e43515367810206b474e85c6a6cb2b3434e8ad6a6c739e48245361951e29a454f91fd14f94d7e1e08cb6a6bb0dcc3d7533d8a624cf29adc1ad00f214e42e053598faa2cac9a585bca6af004427c8cc98faa14e4664504f8faa413a124c1dd04914d569a287aea6a7163c2c3859506854d463b380a4a0cf419c540534f88a211da9a6cad50e0a2b629a5ce9d08a201f29a4c31306714d1e5648a6501222b2a612cc2520514d16549836d15014d0e1c889daa6831c2c79a533f90222dfa99ec60f002a00447b4533b889e124298ccf691ea147be36291ee95cb2b94548836715412b9656e8ae48b87170c7b087eb1312305c3d79318a67318542de93378a6e14e403e5335959e2ac456a8ad90c7628ba983caaf1576145c98353338a6e) (ReplayFast.packedGroup 6 0x518e20d9462a77b1f4c9de4ae5864a2b927bac7a31ee94cbe27e932ea0f30c5c83c4e35810638d28f1c58323c551e622884c280530abc01454778bf651d60df8630a8e71e8c29b8b50a8e351b454e546f959629f4529854d14d15136a268acea8db1c0c51d44f58f2613d42894d298a4634a278dc2131e3551ae40687c0a8d322ec51f546783ea01d2a32c3b50f8d518ea2d83711485517ea2f8d5492ab226c4aa546184262d42a2fc1f520b551761cb87c0839b0e040e6545b86ce0dac52354598bf62bf2a2bca2f0f2a3882871d0e302ed51565518a811426295aa29cc632489514655a8a75152e29848b68ab6a89f1f0c0a2859aa89b2a04536854d14ad1e6e3cd8542a8970da41c08a44932f265c2ec5449a75212aa310c64b0c41511e1578682a88b0e9c7334053862e014aa21d39b13b551062388ab0a87f2ae45908aac9b0f00446c3529d901a4a72787cacb15924c6c55a8f0f0dd947c607083ad0b2e47c28a9c1e1007d08f61899153047950f62388e7115f23d6aa1dc019023150e607b8375069111ae067846aa86f071c5285375842e4dd2a1acaad153e29f46568a52a7fb2a145378ce51489134626893fca867069c0d8814c975700440098bab122d4dfe3e6937ea0231f34209941100f12c1e10c806101f106063e684bf2022060458342a3897e0a8a8d6ce7914fd404675791ac9d070c6c20790111d05361e0098015122d16ce2d98d86841f46ec4ed8339041e0182a18c4111daa01ea918c653098248c2a17c7cd0c2220024cec537133950b62099329002a00444ae542b821200f2235c0c708d540be3cc902ea85305a403e42a385463f2295bc52b02d20c8c95b5427855e0182a12c3d314f9508e1b68cfca8430a340f9541f8e32177c3eb541d8caa07ca1eec3dd00c10a8619082a0a8374bd48dd54198a2e2a12809c92f185a404c46e5417811e022c31b4885863a2212a04d4090e194ade06c92b6a82b194c26082a29f931f447e44dab8bb62572595c323165636ac008541382ce45dc9c74bf78fa205a41918b2b17ee0f44309828b00213b5632a83211da950461918b2aa81f25ec0bb88f187d623c2a06c40d08163a42a05caf92341502657c9160a80f05e41984fc980c23f22a02c08b011a10a272dc0111cb5500e15382fea8033dac54a50479cf229c215ed0470fd20ad415e825a933b194c4ce53ff8bfa17fc57e8ed1162d4ff626a8664a7f70a1473153f9811a022c21552c192de20c44b28be525821f6a9fbc4d30fad49062ef871d0fad23c6956924088e711cc38e8664887f23c421f53f39cfa37ca9f3d229084d4f8e1008df2908f211c5f28d1f26de2d129efcad11fc21dda9eec10700793cae33b8f2a95d314ac57441818302171a9dcd38f00c243c20cfc19f032e04d29cfc8470db54e469ef8adaa71f018465b5383898a3322686cd0d26714dfe30a8db4a3e710348f948c5918a1fa29bcc5371f894dbe2e484af0b792cae0b48b2b22ee01847a0536d82fe398a748c0111d214d961ed8e62a68f1e9c1e8526d863649b2983c16724ef3d042e051ad897e1d2c746519d87f249da8aac40b00213d8673c8a8081f3156407c85608a9745542a54d87a2ee0182176c84511460bb2686c4bb00f9170e1558e628b6f12ec00a454b85ea163a23dca3113fa270c0bb434f85560f8217ac6490c9600f2140c7d505020d3c29586bd0ad21ea487982f51b0d0f264bd897d1cfa391c9f6934685034dfc17a828125b61f3440493910ec6381c1e484630d4a25a423e847b0a56171c0b3919c87934dfc17a828125b61f3440493910ec6483c70383c90b9225a423e84770a56171c9c181670642382c748447d8a6e00540b385c685031f5414090f308fa14ac17a83c90502449c2a8858700c239e42e484630b8e05a42a585b70f4a115432686511a1916de352938926ca4e342e19315235a4c5a2a5c47d0a560bd41e48281224e15442c38e790b92118c352938f0d863d842b48aed1ed638b45358aa115762a4453f91fd170111f623e828185ea0f249bf86a50cde1afc983852b0aa2018423a8e79270a4db42db8281050a152a9b6c3c9260e11d4295866f00c21aec17a85c7271205a49819382a69f17e4552531d80964e7a983c2f507924d3c23b853719c146769b58e909c170074690ccc3125116b63858a9a8503171c140917706464d2a2a5c7d500c21bf42db828122ee0c8c9dc895f0bf2250a1a7c6bd08f90bd669083c90aa20bd42a586130c224c1c2d785b10b5a17b42e484630d4a4c7489384790ad24fdc2c580190f524f9c362834f1ed620521a7c7c31c160d3c08c83ad271a4fbc9f0511d94be2aac5548a9522da29ca2a5d11d0c2a4cec9bf82f5260e0f242d885ad0bda172423186a5263a1b142a585690f5232a418a8cc527da4674565531d8d7a0bd288ec3c91e823d5c1e4930705ea16c42d68061263a44749fa93f2a23b0f24030911d263b0f242d985b126fe0a048bb83231ea14c1e36082f4a23b0a145894efd859e0b2c3514e458c2a185c7b9801485eb0bd4690cf4107912e369838e450f5a25945d48be510564eb217ac3c9171a11d49bc8455089e172423186a505ea1b3c2f685c327264db22e1cca91ec2310c88e42f5879215445c6844f05ea4c747b5881327c50bd69bf83c90b6216cc030917706360c545c684750aae)))) (q (q (q (ReplayFast.packedGroup 6 0x1cb47198aad0e662ac2396ca9d19d61cb2719d44d0e6651ba51dd11d29d633ac396944d28de514451d8517170238cc89489889c672ad45679317151638cc5274b37966e1ea2a99c3a11e8954c6328864f0c720a5c4a1801d12ba245c399946ca8e32a6c54e863b28e128ee5428a8d151618ec51d552f95522ad456793172199549e34f8bb30d31546e36284911692546aa6dc7d50c8a1af4a938531209e09343d4832329ee48fc34f869929b6390411c84fb09821d9aa93c6bd0c8a54bc27f95290d7a3d04a93552f902a4f843ea9524aa5b39e41db55258d7a1f045bb86450b360eb4a3d8fa32a56006c29b8fe92a4a1ea2a95c6450922548c5a8552989f613dc34c55278faa4a2c2de853722a651ca27fc69b09fe1a7aa92c47726763902a91d1530d3d546e248803f0d3d51f6a31947c8797171c0b483cb2a361ea25c7cccf19da2e3a667c3a1199d32063ea8c80aa43543453e4f9f860e3e7aa8fc67d2a1e1caaa8ec5171ac1546e324864b00f94faea5994c499030c8c640472da7d62b2217dc78905f61cb22d6cf7b27a60fa42d6551781ee291a9a3c7d52a2e4d1c2e0551980363fa2a8bd28b050e09fc9bc807aaa2b0d3c5aa55138c8e0a1478686fc971f0c6c1d08b8f012a0d72a0cd419150d0d5e1838356aa23543c73144899cf2531217ac24d06362bb432482f50911543e34082ad0cf95436183836718ed542ea85816727c24ef403c550b80fe0204a4e5509876a3d22a83c4fb19c55416a178e5b23b241242a68d86aa07017c39755018f7e53fe21d87c481d70c8c0b480eaa9fb16542c354fb938627f45188b18a9f326fc4fc8a2d163153de020803d0b1d4c6698c859529eb257448a891712b22464a74891c9b3b0dac6ce54f38762204436687c0a987043c1d194c31fc908de179823704ed53c636694d2a9df1e941b1424d8c960932a76c7930f120b2417f54eb9506291c52e8a9b14e253a6183854ca9cf176ca2954e58f320732a71c1090b1553863858a7aa9bf045c67654dd8fb61f649da870b2635536e29893530b8d14fe18383e906ce2f1c5f28c2d11ba14fc3ed50b9864242e2a29d4530fb5535e5458a4f29ae29e2a6cd24500ee32b2a2ad4551501535e1838a12a9ab2d4c33e54d3876a040aa68cb63012a2fe2a67c087215153361d08ee4a8ab0c1ca2a511da23a2ab299ec60f0c26004c99e4ccf8636102c66754cb86ce0dbc52c5471953e51c454d4cfd86ce33f268dc0cd1a353bde5468a83151e3bdc52d54c9855a088aa63cf412515531615783e09853043c61454c3812a0d7aa60c03d007e0d7aa5fc5db0bf21fac61e8d12a97b12fc99b85c4a9771efca5cc3b30b3552a63ea94a8a96f1c2c6c25437a43e34da72cca9d286e3962442c40f110952d61878820980f2a545548aad15622aac6038a5e991b145c64654b380be1caaa58c05f04322d5277bc2e71ded52be34182810cfd3a3e043801519da494c9368e8ea32317e42ed85170fb646444bd897512fe24044868b9f1c4641c4888906118ce51dc7d6886085bf0f9416f8428a9571444a5554ad92f6482aa55c2e50efd52a630b8d88a94f0c1c42654a58bc2177c17246278856234c46b8be51c8e1f84313877c8eeb0ad43ba8afd032a18d2a51c1c30c6144b6656912d2061528616f8778a863104ca5048fba8620c8c0b488faa943059c9de807f0c2e5274808549f8822104c127549d898211f2a18c7d50ec20a2ca1886532937130437f542d882250b2a4cc46b00e9525e680872ea92b1f5425f874b25222d3403e54918bb65242a49c32322ee328c05f54918fb625ec480923aa91f1fac3f383e30e623b52948c6532521241655885db157a241451e8a09120222c4987846b065152367a085c4a9172ac482a8a931ec6176c1838d06a91317e441653078faa4c1aa43caa5152a2a145588dc717012fee2ed8ba917ca2fec91c50c58c8e4312a42cdb71b355196366946499972a6c6658a4ea907144c3c84c1b880e306aa40c40728fd50be0088015285d51fe4058757100514fe29f832aa8fb0df4522547b876a3b92a17c01312b93ede1b38075065607ec7db53e9854e1e3a26fc4eb09be1df22eec0cf0bba151241dc73f10752cae3ea8b2a980f1c0c603530386464c0a99ec6132679434e20a90d2a11f1ae4847522f836a48ba9bcc7d526f14f863ea9410a5cf194c973508d8eca42329b8c4c127d13ffe0148ffe9c4f0c7c71342cd8eb250bc32687cb001a3144400861b012a1a8c05282cd19ee1bfa1e4c939079149d61be9274960f14ac58353218fc64f82595c16916553e2e28b8f8a9f0b19447c24e978d5e25ca4cbc367132d0e463e78e9683b318240ec423d872208f2176c08d05d94c0e3d29302a1a71d9486952878ca24c82610c6b9184142c667690b09ebb0a347ae522f80fe4a1a5cbc619172d3a0e2ee922e975700545d545b38f9e3a0a0c0c615030116c62d885b288fb1f5423e4e458f9a39129adc1b526b54b9e3d19370a3eb006c9734fc58fa63f120a4d1f5029134fe3538d3e9c83006c7204d538b96354a774c2431dd150c63b09430a7d3194c9f453898fa64e22686c7cd1a19152e3d1854aa6731f3499c5357a6ae4a2a9c5c1b527153ffe1578ffea4f7146493d4d198ca23462970c56525c138763258e1c988b1f2c6224eed84863bb276dc6551db5) (ReplayFast.packedGroup 6 0xf84148818b278617ac21f8977146651049f6443f8fb225f449e8e4712f639f488e8bcb1dc2445c2f285e3265a19b421f93ec8bd71f644ba8b9f0bd62edc4bb418b9272062a2f5c9390bd5343e556931f1596294c0e68a68980f4f2c556418b8316301a665caa91c66332a671c2850e461bda0c5c18b12ee11c49f64bcb83164f0c3bc932d168a4f4c56a4bb7a78628cc55890551c4128ce3f2932092ef40f456745eba23a062c9e194511dc2362c996418b83162a044bb8a78831717ac4bb8ad91546062c53649778fd2261c4bb93608bd72a6c5678a8b1a1e2992217c7310a6e14e448a891714663dac4ad418b8e2628da078c18b0d8203c4a6387a30b6e359a078c18b0d8203c4671801b195e17ac0408751180a13fc34c824121161064408842f0f2117ae078818b0d824e340b385eb120b1f547a08ea28bd7338c0c586c101e20f8c3ea8e790e8e0a341fd869b0dee4e348f982350e021c841fe85eb0a2a14c45e58ab115462a045498acf29960c1c2ed8905176d2f2e5e594870fae4cc44bd9317120222c42a285430bf228944f88a8714ea526454b4bcb9796221a687d1fd0fd1338e0c586c10faa4fbc67187512a521a642e3848b2851338e0c580f10d824c1c9c64b8395022b54567863b2915088e3608c9b0cfa099c3c187c08317062c111864f0ca20f36a63807c8447062c07883e304460f341fc8b830a620fec67186c50d7a3bda671c3fb0a62145427f823503c20f4ca39933516564f049da93f11e1e18ec39987e91f3e3dd21fdc4bf07f52e0e11183210faa4c4a595cca9266a3c3c3eb897507922e7c3f58471269d0f36111818b0106020407883e30832090415084ff0d8a1af41e685150a620fec6549335180e3c3c2ed8d0e87f71d6c5a643cd86421f546ae85bd0b8e34041e692ca854313ec27b8d188447062c04180f104460fe415084fb2a5213dc8f742a183164cdc3ea8ce2844703c40c587d5266e020c0408aed0831062e0c5864d12d240fa0c5c0f10316088c1fe83fb0025088e15086bd0d8a03c40c583e3165632a499a82230a623c3c60394dd266225ec98a8e7d120211c44cd93ac8447006c3ea8d5d260e4cac1118d0117052cae15086bd0d8a062c190828d0bd63d7434781f3055639e411145eb8faa357498380132656532400742a181e2062c00d938d260e14c4150849114750d3e5518fe714d90a869c683fd23e60f8c40a87c106ca14c400d8e7905423d7439884910d3e2d24112834f0fd226244c388bd17ca17ac1a287971c660c1c6a88a7c8bd74fc43ed42a18036005ca95418ba89e062c15085370a724f1a150c0f107821f5493b418b831614dc29c853100f20a820c5c6bd01e2062c0b38169079a4b5c73094971625062e35e80f10faa171c2e084c1292e17ac993818b165601e496bd4f725ad513e078938d260e4fbe29b853926a54e36a938095167e1a6a9bcc2d50ecd0d3e56c8aa315022a4c1a78a6c88bb0b4435140f18faa03c436093e108ba14c42db8c0526f23566190931288bb03c49f086c10faa359c22e80830ea213fc34c848b00fa0c8476a8235048207a41e881611ed611fc36094031d962d4c3d485151ab22ac45368acf0bb611c4650938c9ab353744bd8975120224345cf952f27de176c6ac53ef954a2a545c08a84a09b4134590cb211569359e32786510c8a0a5c4a1895d007e257c02089170bb617e46b386a088bb1b043ea937900360c84657801302ce0f440f4845ca74f04740e881b6a6f34f8436093530a6e3d049a35353807e010434f53478faa16f42e081672a4e115c020519599762c062458b00a07f1914a984ef7a66a3c3c65483d329ba25d41e48b9f08e22a9455686ed155503c67b580f09a23084473142a18a6e01048f386bd25ad03c60788f4105412ce600a801329ed0a863ea85312516170415085b78c9e1944a7b42a18f522bb4190923f26a503c63ea80f10542193c328941100f916d6a318d10869f0b9c4cb42a19e8203c43ea85b50b6e4c0c3d485151cf2536c07885b5266a3c3c65487d50b6e4a2c03e9303167213dc2df81611cc60d3ca6e82a112ea08d41208b9f07924c848ca87e508e2301a59cd3351e1e32a45a48b3912723bdc8ca9067060e1f644bd83c91cfa213431d865d207e2aaa8cacca912723bdc787911d28e211c41f493ef0fd116de04180810a6e16dc2de4f7594fa29cc833946c9def2a1c2fc8ef69c6729e41838a8a99072ac45408a6d14ae07345674b398482346460c835b09f64e9a2dad28b0eb6398476a807c81e3536c9f0953129b603c4a4b85c927c21f546418ca9266a1f5c7878975173e16d4248853715da4c8498a86a9290e388423887950d3916d699a8ca90b921f5c78787d514761b142da853715da1ea418a83c908e2521a2dac7d526064f1c3d48e330b6a2ce43b34c83a7c2536ca85800f002a4b5a51dc69f0d320b4c3b340f18faa03c424884570a6e16f2078d4db28de32a49f088150faa3dd429b937915da1ea42e0805f060a0c548ca816719063bfc00a93470096390451d80f1289d4d1e36282390d3d3dd63ea9303278e1ea47198767268e3dd40b085c2a8df4f84a6d950b1cc24b5a8f3d1e727394b5e248939d0eba004ca1790b31b0e4b5c00e53cb8e662aaa894c7d50d3608fc0f493cb1d5938ce3ea86a3273a07a49e54a3b9476)) (q (ReplayFast.packedGroup 6 0x51607583fb0c2a1f540a2864526a64fbca938d5d002a2d3c227869b04723fa20a2c0eb07f6184409086150faa17943b28411266601ec7378d430c9e115c34d8d5d0472012c590814513052c863ea948c828b058477f8d51231605122f2c015285e3ab46c3801d26a61cc431c946d052d0fee07587d51b16531c59086c50d7a3b04328832100261d8c62783fb10121edc3dc87a907c6145429881211cf2179251bc94b12611796654804b01d2179451b8aa929ae2a6a51bd1b3152a297c51b8a729d831af4a638ec10f46193c14b85b7003a257448b895f08e2145c6d5855a9d83531c3ea80eb1b163b0400a80a5285e361c00e87310eb224a4787c63b28d93b063ea9337232a01f26c5c4111c0d2c86595865101d61f54009876309fe54a440481e1164251cc1e54b219656004c32880eb0ec61a6424787d510120f8c27f81e1046a0feca9483211952362c3d48515078216fc2e48ec1075a0ce40608f0f16422aa2787cca9287e24e47878a9514be14446fa8edd12613c3e6548afb20993b066548ec106ca1f844bd8981120220c471c854308e22a6c565932d084938e69d08aac9b172cac009865101d61d8c34c848f024213fc11a804b0faa54a462789831b16058477f8d51039e05163dd81449b173d042df4d5182c23bfc0e781469307166c4c14b2b81d61f541e486390c9e191414b801d008200fc4ae807b00fa361c350873128d90f269a98223271a381c00a42238ec6122c34c40eb8faa03c4111864f0ca219340758167036a34e2075c3c90d8203ac5958cf390222e22595c0eb07921b0411186510c9e1e940788b2b0c1e530c6a88011081633ca6a8c6510c9e426c01f895d00f6256c48c8b6329ce4122595c6251eae3d4427e84f30a024d5c3508d0104760bfc2bec0290f1903ae1e486c104461e8c0788b2b102253cc5b587c10f7e0ecc6a8859b0afa03aa6a8c6450ca2193c3d193191ea12cae111864d0ca2193c3d280f10bda1f5459581691d46020c640cf4127052cae32286510c9e0a5c95c894312ba245c4ad85db296d0f26111864d0ca2193c3d287d516560f241fc839d17074ecca60816913ed0f2659582230c8a193407885ed19021b141e98ca9266a53744ba83c9173e2e0a640cb2b04461934328864f01e235443078c810af654026a8cb2b04461934328864f0f4a03c43ea86251eae3d4427e850102d21a844fb824508622fd2595c2230c8a03c46c5868b2a623544595860f22aa389a595c2230c8a362ca988d5101e23d5c9ab87d504461e9432686452a6205a432880f11eae27dc1f185c90d8a1a2c71c8b2a9def22f467e4ea3883227da6a8c0f1044619143268d509b1703c46c584fd0c4a15ec9614d8b84461934328864f0f4a03c43ea8c810106140403e86a102d227dc20c83511acf20543e04c81990202549bc86a09903359c75686a100f60b2c6404d67a7ea0b3c640807a9a7301fc03c832313ed343ea5c87c097ef32bc0094b838fce25dc2388c068b77415464142239ed6062e07885ed0faa062c36085b90446006c1908caf0026184c0b381b503660f449de91291832078c0f487310d3e11fc2dd85151cf22fdc5588abd17062fec485856c97ef1f9c4c38be529ba1f645dbc701204d16ee3ea8f411a71088e078818b0d8216e43ea93ef1aba088c3a3901919c6398c0b08ef70b7528ee54394190ad916ee9c68d671d59088e3ea818b0d824fbc6ae80f10b76059c6c593530446115c75142238faa03c40c585bb00fe059c309922f0d824fbc6ae85ed0d321a7c7a08731048a171480e822317061f9c4c38be529b916ee36085b9271a16ec9a98011146632022ddc6c10b7200645fb45b989fa140434c445d95b21aa4567442f95724c7c2b6418b831603c43ea845d0f4e14dc29885b9085e16ec03f81b507a24ef40f4876721c116ee009828707a20b5424888c8885f117429c853727de27bc00e86a50d8a1af4217445d8faa35643ea8d5d031603c451d86a50d8a1af422e8f530b76059c6c58079098242d4a4b86f505021a344ce45bb80220054787445d94761af43ea80f10bda32a4394828108ba48bc687445d8d7a1f540c580f10c4a4d4422e857b091a4e1222ec7d5031603c42f68efd08ba320403d84610b762eda7a9cf53001d3c3e12780a51cb600743988bab244911769bc845c976f0f4418d8bb70fb128ee0c580f10faa205451d87a906462fdc309952497ef189491f95269477062c0788a3b1e1e1894a93938d17ee48fa787ca3b0faa357407881671def362c9a984c11d473d0485a4d8b836606d4a494a3b831603c451d8d8b00fe3d5c519938d190248fa6c5c7d51aba062c07885ed26a2184c0b3922f036a2e0c990898717ca362c98189f69b1732a422b917f2169359e3ea875d05161bfc64084c1008135462f68d0f976e349a5e5c2c9058a1a6a5dbc97b12ea39f45cf932115622b6456a899b159d28ce16582cf0d35062e07893cf0316020c04087d50f4e4cdc2dc82412529062e078850109fa1a643628fc30c1e4f3c26c808301021f546ae8a3307f6090420c818a94671f5407884fd0a023f0c34c84f91e6e183c04180810e520a045808f511e824d5a336c369151917ae55e8a81152628fc52b45e59a1e29f20c5c3210faa16840f483d102c2062a21fd3eb0cfd062e49c8ca90fb225d45cf897b1cfa) (ReplayFast.packedGroup 6 0x356401f83650d0e3d1c10785590abe32a42e480c11aa22ba41da80d91d6a3d5c3e68e451006245c9e4891c9eaf4e2c48e90dd12b13ad62e48ca90bda00fc1b287f90b620c143f0897b12fe22c4711832b1b3629f26a8c52b0ab201847a38d510d8a0eac3df92730ff2399619185b09aa30f641db420f8c2e18543e6852b1ab23d1c2cb87bb0f7a02ec3b287ff169e0044a9387a51cca16c44fb83ab21e102ee75a8eac807f14ac3e6803f041e191435e8bd708ea1ea42a892f501764d4c0f584ff26761a7a107c52b007e43cc3e689df1eae154485a859700923d1c6ac93592672083c99d8d509eaf3e7c3e24d518f9a14ac6ac90f31e8e15446648e650eca104403d8e450f6e39ba0d6c7cd101206b446d85c708ae39ba5ccc64f0921277e4058fb4807f3d1c29587cd1ab200fc32286bd17ae1ea46ae950f0f82165c1918fe900c246cc40587f500924b1468686170472533a01fc03f0c2a185c4ef93771305277e7ab803f17323d1c02486150c2e083c3e6852b1ab235446ae89df0c9e01ec7324d518d0e3d9c30b86151e8e14ac3e68d51064605a400880bf0822036c8bc4d518f9a14ac6ac86170bda3d1c73284111ee601ec3db864f1aa2402485b8560a01332a42e487e112fe388c6cd8a9f1ad6294a732c6170c2a17b48cf8d8723b2093c9818e5a973314ac3e185590ff216c4191831524e5083e36291df0f82202c3fa94cf047238c4350864f265d00fe3e6803f023f1d3c59e403f8d0e3d5c0249009007e1f342958d591e8e24e408f8d5d13be0c5432782971cca4ae4107801d12be24644ad891705ce0dbc0608511008a03dc3818781173204ca08fc7cd0a5635643438f472366404402f87b7023e039483685c923753d5e3438f470a56165c7ab91df1406185c025918b242941b602f87cd1b1641b420987f726fa3ab4327807ca0db32a43e68d8b10121cc43b1906d002a21a400e50118f9a362c7a38f5d29522014400932912d2361c00a824f1cb64124398892922da007201fc7cd1b163d1c29586c50f82202c8548235023e00fc98c864f0446179c9a3411f8a56006419181692022047c9458553017d4c663e6803f0c9e0f24209906d82ce4e9a804cf57220e477c3e28e790a56157c06085590b9224e47a38ca90d0e49cc19180ab260e18e498c900914e241b452e5319874a33ac86e8a7513c2269c50a8a4314f6071c8aa913d14f1437618390dc9eaf1a1c7a3852b0f9a165c574910723be15642af8ca9009617240608f57286620243988869260f465454f529d953a29c452e92778c7641b2434c86925393d5e0c192148d0f14ac3e68da30f9a14ac965868707460e841cb92770c8a1af48608f5726a549de34392770f9a14ac2b48aeca4ef0e5c1d1833b0f9a103c18d92770f763d74a5492d71d1d49de295855924e616c49f046878f9a14ac3439276a6074b6400e52d7882a3dca343c59717ae1a1a965c31d26254a7649c8d34a52b08ec8545277881e2bb418d865106ba41ac0a089f68d0f14ac2cb91070f8a1ca414085590a561f342078aed063616c43438808a4c30c6c2d851ef86f629028d9c52b27712cd618e8b34a33f185430b8014a32b5484547517f8a561f348bf513d925e2f9489e85c91a3d45fe30a875f097e0a8c2e386532851060e0e78183030e157286ed0dd0fc14556288892112963a6c31a86371a6617eca5243a594de2a2c52d85110e2645bc1d2512981b2157a574c5970a564a14a138597075a2ba414087c4a09b25ec5f2890d13d63df21e1d0f30df243cc1e186fea07f165c6ca4fe787860a027abc4751fd21ef49394ea19d4209ca7a3c7cd101a3d5c92e8f5d002a004404380131e8e01042a44f5d8f9a18546274f478f9a203492e92591eba3d5c02e80150022004c8ec8e5b00823d1c9c09253216603dc1ba8d7f0022004c00a801d12521c143988fe726a61a9435e87290502144402288e90eee17244a691bb1ad203040994fe78e62004c00880150c8a1a1c6c38bd30d563dd448e4f9f8e520a027a3cf57101a1f3494e8405073a18444018f4727453dd6288912522d61dda7aecf57101a1f349bf948113071b044c14f57901a1f3430b925e8ebb1d749304f538fa21d6c6c74f518922549a23bc4771fd13b0611d83a117de3b5a6a8d52908ae549a665c48d29fa25c2073c0e713b52cae3ae86fe9643010401f807b26a61a843268766828b03ac0a2861708264b6c482c1670c2e0204482414581d60514360880b26ee4dfc4c1c74f1d5905160758b21028a0cec6658b2b0032531c30a89831d1d332e20786511832090482e850d0d361ee46a14b2b81d62c840a2840f06360cec3ea8b2b1d821854747906b0f723dca595cb21028a0cec0758b2b0c2a3a3c3b2807b04863206327869a964303ac3ea880d07fe467c7b98e45001a17b430a942f0026004400e89290bb60feea42882a828b03ac1fd86110c2a232459081449193006c00984910eca23220a2c0eb07f6184409081450d8a012c35e86a50c2a17b43ea8c81082223ec999807b1ee6193c3db87b91aba03a49df872d19962a5452f8aa925b22922665cf1912f639f4458899b199629e2640c015010e50bc1278d871cb6007402085110a9224a4381899b22d624c20a2c0eb07f618542f2814516430064008898391f632022f2c6510642004c99487652251))) (q (q (ReplayFast.packedGroup 6 0xab617b8f308547140c6ab42118c96084433f41d7882220120d6c2f904f20ab43c6404787523a0201fc047007e1d6432686110f9a362c1518b2f216100fe02386110a5600fc32281d70e9e1aec7758c05035a4e320ebc03f008e075c3b187650f9a191429587a90c220934191891929ed075e3468046807f075c023874f007e184429587cd1b16211c59790b1091e163c2c3859312e20d0c08c85c1271e005c2e485e51cf21a9436182d6867f059446d41d7808e0cfc308803f0a561f346c581d70d1a1d8c4b485b710d21d8c13f8b4f23cd1a36308803f07210cfe01f87cd008e184419f852b07221d8c346858f10d233b2371c6452a523a74a8f46879f4e1ec20d6c081035919d63548acc884319d4140433f8eca381c4008407102d0bbe3b282390d36083e5cc86a0808f1f34023864d0eb223ec05d82a325b6104c05240bb8c2a185c0524047807e1f3405d86a5008e1aec361820f108e483c9af85c91cf20b5e71680e484ff193c5808014841f02ec02386bb0d4a00fc29586150c2e232410785c900c216bc13f82d71d1200446c38cd712510b5e2088e6500f509fe3a7864f2716467c6ef827f05de1e1c16b82810d221182107c6170c2a232405d80470d861aec3a7803f0a56083c248833f1d12004404380a51b0e396c49493691fce1c2c51380f912390cfe9c1807a841f011c05d86c30d7600fc3e6938b1bbe203c3c382810a5603e432786a515da1ea48dd830501821a1c4508f8f0f5a108419f89651a7629e2023c03f0a561f340238d8b041e191412687a906461b8c2e483910ec6246400e89291986255a48cc03f12311b8e3e6852b166d083e05d8f9f007e1f34023852b12761b8c2e483910e621d8c107896911b6059c4648e0a8dc700fc3e680471b1602ec352852b0b7a170494584af02ce0e44398876311921b8c494493b8f9a011c6c5803f0a56193c5808919802a21a61ea94a8808f02ec01f852b0f9a185430b88c9008e191435f8aed0f520c8c18a88691d12467c0528e5b1f1e007449485110e621c147c340478c2a02ec01f86cf008e4cec7f384792726467a023c0bb007e1b3c12386170c2a23242f686a50a5621a4744919f1d1e361c008801d125223e446780310a22011c6cf863b0e061eb42e4896512d6258c4b680f9125e391c5848e23209213443c08777217a18d44e0836d04063c1c39a92491e1121a601f87cd08220f547b9457d9a6629f21eacf6b102d02ee29587cd01760f240eb86150c2e4cec2b495268793191423a824d0afa1ea20ebc7cd1b1611e487983c8817714ac3e680bb1b16211c0eb874f1012104c756822310d21f342de928b07a921a6756852b00c235642f240e595a62b3453588a10c76347c35880e512f5179603e81690b8e13bc27b86a1048a0be4157878c8447193c11141d78176211c2f281d6908f1f346c5833b0572103c18d876328263a3a371cd871d222d1449d87ac8bcb1914a8f457d86464d4a1ead5290ca234320ebc0bb03ae0f4c05d803f03ae0ffc29583910ec625a43988ca90f9a362c1ea85c102ce179400a8e911b0e4124356801d27a21b8a107cca915ae2b343548e1883af14ac01f83910ec625a439887cd1b16205ca5485e524a600547488d87049e2b9c494884712c902ee01f852b0f9a185430b85e5041e075c3a780bb1d5a203c3fc857d23761564434859d0636090c9d748698a5603e48dd85590182167406c807b0c9e1ea44cc83050d0e21a4450cad30e162b32343c68715422a6c54e8a7126122972343c68710d32b7c3d88965185a4e5c35693250cc225945f28dbe8d0f2a4453f94cb236115f603082ef0a2615f2107c6170c2a00fc322950f0d02083ca938b070436467c5a783a584724b120ebc6170c2a00fc3e68f6b03ae0cec747881725ad075e01f86150c2e17943e6881701761d948cf80111efd039673e8c170cce4c941008a7e807f00fc3088fc1091a123c2c8852b0f9a356407289691ed100fe01f80e58a563d2c3ac864d0f9a42e447d832322fe27bc8cf949c807f00fc07281d6841f185430b8f5081cb1f3429586450f521af46ac8d5d06464d4c23a950f0d0219f47f4806104ce1f242b09209296603920ebc20f2352075c87987cd1f3e0e946c584790793193c111847c874b075c30a8617267615a439482812a4d083e3e6852b1ab2075c879803f0f761ef42a88f5d2952332499d80bb2a4e1cc43b2874f0c9e361c654801d0a221aa478541d78f9a075c405937f0d821d3ca5480ba83af1f342958d59007e0d943438f47041e362c1e485590abe32a42e480c103ae2ba41da80d9202209143dc83a5153e4a7454d43a5927246541d2886921ba1cc4640891c83af14ac10783c90ab20184148855f018217247a38ca9007e0d9434387cd12320eac939817d06464f842e380ab07c612bc98381d7152e2a0c54d8a9d148e29c4354913d28d1075e4ad88a10d52075a450ca8b21ba29e20ebc51111d21cdc31c8d1f227a1a746ea897d11a6009c237893d280a1b840eb827d1142473c420495b951a437453d49199ab20edc49c8d5d01ba193c14b8919122e007447c88cf0062256c4af8d1f038e2f948aa43c98f9a362c2958d59007e3d1c2cb87bb0f7a3d74a54880112d20f246c380152166093c8ec8ca90e62324c14b801d11f200c40e388470d524552107c7cd0a56) (ReplayFast.packedGroup 6 0xc427bfc64d19731b1476041f99a7607e2188ccb913b507e62e786570da232a4485863b064a0cec28f85ef138e28047bf8a6912723bd4683897b12ea39f444086670cca169c2d481f9088e02a41884f7f86260e8c4dc80ed20093d9e22b8f5daa5213127abc1b30c3d3d1e13b827505ee0882798c64518b62bbc2018b3e8c4b1e943d384608c3f187c01f86249e473c3c78b85449e1f146428b8ab285e308e417882769e17099434f4eeb958626e455c4eb58f421e74744ced704762fba60ec385061630724a1c52d0a5e250a071c0e3075a165c0c2814e9ce313d404182c92141399628c8ac6975f08045d789cd018e033c8db4e4581d60eac5408ab107422a4c1da8a57019a0ec45518ac70ba6543270dc565158e3e342fb488b954615943ea8ebd1f1a147c2fbc5cf1ad91216116888b111e207403885210bee12142b64e0d950217ac52b88bd2495382e1739203084934b61f487db02ee260445888bd10620ca469691be9bbf0df41f48b111b7f22f40bb4ce18fea1fdc0db4cbba0aa1cb455e4195832a064c1a346e184fa1b8264ec3d315012f3e5588471159d2d1648c8aae93f71c8c4fd878a81cb33b404380e496731afc8b94969842a2d52494c70f0e2220f2493c0150022004c494490585ba21123e6ce751d861dda2b9c719193912ee18391ac814b4c144b2403f807e0514052407380e625ea1ffc6c51a910f5622b8490879b21442b943cba28648b21c8c16711b502ee393878c814b00fc1c880a50a6202ec3e683cb07fe541c77543cb814a02ec1ea83910f9a0f2c77588050eaa205a1e5c53101761f341e5824d09760f3230ac6450d761a621eac7cd007e029429880bb19760e440408615091e1d8c13f9287079b02ec01f83cc87230294298861501760f54a188390908f08d490443d580222ce21c8c0a501761854298896907221f347b58e0c8723104c994801529ed0ace404920d100906060f48244814b029430a80bb007e1f340c08391108d0606052861501760acc0c043918ebe12fc5a6933719c24ce2159c33b081e249ca858e8e8303029405d87cd05661d7c25f8391169a4cdc0c085c70f4a05a4a4a42b38566104c30a9253007e50b41ff918f293d0ace3e680bb014a2024402874907a902967b580a483bb20f441c8821168a03ec8a640a583ba1f3405d8e0d007e241455d8aaf0bb6185456980a508263a446df8acd1ce225ec48089191aa9077601f8905155e176c53f8aa10fb625ec48090711576145c2ee88b10176377c490947711a622ec51c8a0513961f34052874f057220245488ae507c60c1c2ec8bcf2386077415985f720ad377e01f913f155d355e32889da920b355c19d803f0c2a02ec3e682b9081e201440b8755120a3a3a6e5ce7914e5355e01f861501761f34052874f1012104c6ab8aa5110e2a1c54b8ab721662b9c4b291b917ca29d47388ab51b7f1aec6ef4d578f9a02ec052874f1012104c30a8d571b961a9475682231c1619146df8adf0f622fec4b24e0b9c1638663568a9a9c1700fc8c793f1237237be73c8a6e9b97372c0524ddf844636fa6e5cdcb1aad36fe322803f0f9a36fa6abc7cd01761d3c40483e3007e2a54542942d06e62b9c4b18b091aae1d3c01f87cd0d7619144648223044a17645398dbf9aba2d4410993ee9aaf00fc1774cd7a5c6156a052c7cd102e02ec4008731189e00fc30a94a9014a335a6a8caef047634849388b4e9a4308ec9624b69807200d491989f0968b211440c80fb16d102963228011014a1cc45a24c3391ba30ca686c039006a40ac4f8486190c22a7266bc01111f5330e328823509fd26866498ad713422b2a649ce1b226629aa5a2c0130c8a3a4412780151ea2007466085110d7e25ac72d8e4722e12b8633a8ad70d5a2b2a33ac6b30ce924662388acc91f750bc00a80131b0e24a4787801c919319146f7486193362a6a3aecb55042a398a396c5fb1e451c1e1b98ae08c2f1c1ca55461581761f346c546118c8a438205dc03f028a02ea2ccc6bd0c8a549a072d049176a396a05dc0e51d1200fc30a8617285e004c8cf80110082021c2a48dab0b3200743a780bb1d5a1a943228d8708e24daa2ccc01100263482072c8fb01c9137601a8860858f1934362875c824b176c28b896512c625b460b8ba91916388c7698d13219a40c4888862f0c62137409240e59ed618543e68b450eae0394a3f880b0d820b1ca4141258326049451140e5968a039435d8645195e4ccc3e68d5d0c2a184430b8b4501ca1aec3229527267632bc4cc8fe881cb39e407242ef955e2aac9a08aa881cb00fc3088b450c2e18543e688c926660bbc20880e50636090c576864f2511039664983b90b321cb407294d729d5039638585db123203922ccc04b0b32334490a42ef8d860bba649caaf15562a545548a7306fe4d025a2c03f028a2d12640d16b1a652f3e28b88bd121a21341a290cd0c722f3a217cff9085d2e662888aac968b1d942088b37902e350a583c07f01064b6c326938c944f060c0a349ef81b615824abc9570b8d270650a9113142126863578a6892bf2b2c5278a65265a34dc54d495b95ca2b7c53f495789ee115c46d493b838e0dc44d0491d8c8a02aa48ccf8f1bf521a653e86a714f1211ea188e908d1b39842e0815d1d5e40ca2f2c6472a1d0d0e29585c102fa46ea16bc7010df1)) (q (ReplayFast.packedGroup 6 0x494c01d8e5b23e247f48244bbd8bde35b2488c6c100260054008895d177a245c238879b049e16cc9298eb91016456c6d58d9301d624426c9c5191b260cda75cc013002a00444ae8bbd122e11c48d48145145614642d99253002600540088041010e1a7c75c863920921f0418383b51096476447e9108a35300540098011235246b60a28910a353004c00a801112ba14645de89171cb61ac43cd824f0b66494c1b784710ba6150c4818907165222dc73c9049040249925dec013002a00440208ca28f37260c3cd49cd87661f023cdc087002a004c008803b139a1e6c9b149cd8d9a2ef23cdd15b002600540088041139a03ac515879b1b0f328c6c3479b80260054008895d0a3216cc9298307008211c42e5879b0c76249c63ec6c1203127360088013002a46cc8598e5b0082021c65186c10d42406448b8731124e08043588c7d19f116ce6768c6b0b6646b48ec824f038e00440098015139a46cc8598ced010e2d8c824837d2352456a8d9c59113a546a619d926d06c60f8c6088c56939b46a41d08ced010e2d8c82491ad23b2093c1be8e5b2092476400980150022257406680411946245c4e687992a0916ce40585b2a35b0e8c8d4c01500260044871c31b29813a7e1f48367060e438a64fc20121e1274e2948f68847b274c34f40e58f6208f4072824e847b1eb43528365002a004c008803b19da021c11e891525ee09d400e8c9f1d3e41241b6900512b108f600a801300223fac1bb9049047a2562072c015002600443d88ae707120dfc0728958a33f15642d78460a32f4544a4d4c2b98561f0a5d1c6cd174546561da8d95185730ac3e2518f88fe3df28c6c5db15613a061898e80a317144c8a55183821a04245fb803c8b6f1a643d192c90b6d45fe2898ca4a20716140d99526986f0fa41838c368e131c248814c2588e21ac42888c25133545ee5538f1728ad45e63628313189a465c7604e3f8c8a3f0c713ce3f0d3d3876577848d04761afc32284ff1a42389c9a9831d18323874a6f517187423d228b6c52d08ea15840148682a2a70ecc968513f945200fc51e513d8bf217bc549803f151144ce2f48ea88e0f1c1c3da51298a52165c0718ae90bd24a127b7cf6f0c4543c68b39182a1c33f0c24686450d7a2bdc0f0826708ed36363e58d8ca1bb017c2f450b78e62331a858cff9149d386e28f8e1a9f37173c5594f038f4614dc9f782411eed2c465c08989117a243458842298c9e42c2077c045038e35a445e8dcd026a08a42559029200203bc2228f9a96233c0c58850b1889e4632854cdcd205125264c48987131a263c4808be51c4620c45c392ad0fae18c431b94170852133c95185f30bfa17fc41c89f51292298a82ad055007e3b8a787c2450d413b8e7718f0f1549429e55f870b158142866538ab2a0db2a241f48a98a0c72f645a84ee39e1e3b8a82bca4b1ad62a5a819c5d3152932965e58ca49def020c17f4ca38c2a1d442cc407780ee04da58ac1451f19286e3668ba6915b45dc651485b98ce0fa477b898882631f5465b41058be62a22056c5910a5202b42af84790032113c50d81190366161a056c5910a5204142f68fc116b202b48939272820b0414458897b116a388c4568b9f0b221f141b283b1206604c44e78a09147a2a8c5678a5715022a4c0e38f431fda18d431883e707ca141c2f0884522c220e2098c17d0b221f141d88365048e415c880813122c2319c3ec87db13562864522871d0bc22c5493a413182621f6a082c5910f8a0d941d89033018240c482b81051b622a0a098c5290b92173c9348a9921e61f542e241058b221f141b283b117b20304819903120ae20543b482470aca4fe41958331060e38cc185820313ca29140e38f430a820fb41f588a310b621140829083214e04c282bca71148629bc0e383e9084d40ce06088d511a222c45cf9031206629c481acc6714dd40ce06088d5116240c446c8e2311a22e7c4698be520660c1c71987eb13ca26ac50c8a4515061f6c8b083ed07d6071c76885df21062c62819c0c1206940c65408db1152526c6294858b0b0e06cc4d8502ba7862a7c53e8cfd151d40262e49268936326c408c4ff981ee26e2744c33b064a2b3c60b8e8915b61ab49aa4e899d1240247fc50118b2e14bc89450099d121c542cb836923be29b2744cacf11620ed41d983a31d113fe638a8597159e4b448ef8ad91a2629b238acacf0e2a2b6c7c7cc1719dd1c564808ab1179e1c5428c8f87828a2b1a744ca931546339c53640e9821e03a2727c1e11eed344e10086ab0e26459a170cc9905c2032458b4bff8a7a165c8bd8c96824f0c1c49689371612226c45b822f04be049c19648f38ba2528a271c64311b90c4636287c083f3400c40a419987460c4c0fc8ad1033219343628e888333173c32b81f915a20c4c1d1851f0bde066400b801b0caa0c447d980e106721f6c8a9897506b6393c44088150b4e1f2c3fb8d308623195400d80170b9e0c4c1d185ef0aca1684556853b0f521f2c56c831101820ce48a9921d06b625d41f18bfe8623344ca5f88fd07c6322c18841998cae24e42e781f906260e8c19d81230a3e17bc4e38a0113b6030407080d7155a5304689844311fa22042d385a91a26240c59488fd1916323481880a309c6066407f885d11e6418c23984b886230c4c1d18bf922ba03b48308aad01c2) (ReplayFast.packedGroup 6 0x2c1480251db8f2a14645618a2f157d3b960a28ee507a629dc53e85f313a7274c6cd4fd19fa247544e98d9b239f4a6c8d94fd18fc617cc7e8917b15853b963f1814523b6473c2f98a7715860eac40a8ee522f63f428edc7e323b629c28e7c7e3239e476e1d591d9902a0c428eacac322f62afa8e7ca7d1b36247c5cf8c6714de1fac8dbc3e32a6546ce7588acaa35b0f8c7a248f5a8ee18bc0aa84db11e946ae54b8a7115062c945234c7b98f633928d4c3210a764c4a8c4ca77153223fc526515b98a23dcc8a0c413082200427b9cc51100a3dcc30d8010929f253c317512b94fa290c8818a70a2132a8c56c91038a22021a6e8c5f31ba1036e06d80789b3b0c1c6ce50f39cc24a2c03c50e395622a9c5cc825490f3146490b85432556032c06288789db3173c8958ef4853b3b6467b86f88413082414e9394a18f162c8818586a167295c3998a50a093004412293cea04716e4a934fe58f4e462266cc64d19ee33627e8cacf0be62afa7d3d2170ba62bea785cb990c5d09b61368f0a9f1748fc351807d01291d9e34d84ff0ecd3da629c8ea58a6e01e22cfc59f0b1101f60da8ea480f71ccc56b407980f201f403d801099b31b9434c45638ac61584294859c8c5b18b43808721159e33646778ada8c5b1d1c361862d0f1219347a9c7d31e67365c37a4eb98fa205742e2468d8fa21a32748c23b0d863862747c3b30b2a1f1a4e6c6c11399396e3a98751002138663269140839b292c5308aa5039a2ad26efc6c30489370e6638ada9b5720345c44d93957e1aac5314d8795862ae452985ef038e112a6bdc7d121e616f485a8f530c3d35b698085c499a30e547f24bb19e322a72515cbb11456374a64cc79d180a1e7c71e8589021204345fb923e98b3258c5cf8965115631620b9c30d061e208425a817297631f5454c4bad803249ca56fc1e1048928ae56f8fa714562a0c9c387a10252085c54d87d51532173c5d5c7db17ce33ba515c7d5152a28ac54c8dc30f592c8628c8d0694572a0c9c38adf1f4e1e843ce86a5008e38624d4d23716de00ba4aecaa3007e2a624acc88112e9249e6908e1d04762bbc59f81b106be123494149178c36186400849158f4e11d49394911806a00dc11789e491f71f9c16087ea91f31b2ca3548e98a22173c47448338d6e225c4758d6f1e6612a2133c67f0cfa099c2a88832919f299c1d08a8c8fdb1f2c401477f882e00423bbc5cb1b362f34758424f9eee116434f423d8e263bd2072c9a9208a40a2043c1c70c6d00c635793e2802b1c3c3eb40138d7e08f2008c01d1d2203944b28be50062456c01f8015002600448ed40319ed6093c00a8013002233b4043877f0eee305c00e8e911ed6093c0098015002223e4467803126c61e6e1bf81768eff0f8c1f4895924da0d8a3bbc01d01ca3a4214ec29d04e51dd682185b3944618c22ccc5cf1b810a5e2e58519175908f6322869e808301043f440e7a5420d8a020d1d5131d00ee01786011fa100760098011002a16cc00e851101ce42cc020803b010e166448b86a9047a2454362951b16421a8414b803f0e6249643818a2b0eee533c4a683a1076a24349298ff923b108f60098011002a16cc00e80410b32245c073861f216608f43ba915b007e28ac2f792d923ba093a3bac23d008a004c00880150b6600740208599122e1aa428880e7216623e446780310bf22ec43cd8775205211bc67c898b131a391c71182990efe42f431a82dd218d1dd62fc86a90a2223944758dcd173e24944a687ed217a0a64811877f0eee2c5c3ba479b83b22394852423d80260054008823d12ba476447d879b22b523ee0098015002201042cc824711f64124747830701ce42cc00a8013002201042cc89170b660074043803f0a9228ac493851f108523ee07380150026004401d8ced29a247c23cdc013002a0044020859901ce42cc2d9801d176233e40098011002a16cc00e89170d5214444c58e4717561dda11ec013002200542d9801d0082166448b851101ce42cc29e8f8b2359039e0098011002a01048d9823d0b2a1e6c48888fb0b321b14a7a831501cd244611e87bd11f700440098015236616cc02080871642166435087590e6223ea3cdc013002a0044871823d0b2a47640098015002246cc4ae8ced010e2d8c82480cd0b6600741ce83a1049e396c0e382e7193235a446a8d36847b1e6c488823d1d1d2446009801500220104676858d1222093c7b48531145646cc4ae85cb0bda00ec4e986310372071c0a691d893a72d6c490423d80260054008804119da021c4e987b90479274e009801500220104676858d1222093c7b48531145646cc4ae85cb0bda14544e98d950756476447f904893a70d9419d8013002a00446768911236600ec72d89d3076e46ac668814693a724441278013002200542d9801d05ce0104676858d1ed214c451591b312ba172c2f68da723b2071c6bd4911802a00440098f690a6228ac8d9895d0f36203480b8c2f16fe4764824925324f6241c45b83568f37005400880131ed214c40208ced0c4616322d9c011002600540208d870022004c00a8911236642cc4e991d91306456c3cd824f0b662c449294ba3860e377a588c5f91621274e32b898322b624443cd824f0b66494c00a80130022165c4e990b317022e8c0088013002a24442cb89d31306456c3cd824f0b66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cec14c40098a2a49b429985310a5208242bc80c511fe1ddc2f985cb03a605bc4ec8a0d133e294c5208d9b0a22248c4908925120222ac72385dd0a8641c42d3846508da002440c88f7097220e20b7c5f30b96033493d88fd120e2ea45cf888110de24842d385a9282e18bc3188d9b09b606445008a690702011409988fb1f2a05ba3bbc3b1019749b45a4857723bd03160e98a1513c2269c53e8a4314ee29cc54085110b9617cc6cd8777124624844928a79120222ac72385430a8a169c232846d01960314004881911ee20e425c8a5912b31b2c97244b98d6e1c2414c8739097123fe10485290a62256428a85310a5208242bc8f1711fe2e1c55848ff9e2e31ac47f85f31532514c52648ff91fe291c63d8a9e91ff23fc831c7db290a294a635cf17267236e478548739e2e448a2bcc2090a5249b429885150af23c5c4398a9514922ac499c8dbc90e7256478b8873170f295c9058c6319c921ce4ac88730be62a645a7d4e7149921ce0e989591e2e46246358b4f24f641c42a185dd170e1f6c4ec846512ea25fc41088811c4621cc2d48631037e0552635cf17187d256678b8a4314ee2a042f98db9264d15e629a85330f46204465a85770af21b1ca919062852f2ac45638a57052e2a4a2bcccb50af231ac4ac4c83987e3ac24acc53129e614a499685150412320c65a85771e2e14d4299926d0f4e1e7c3d186c1180a40648f3869f07fa07a41e881510be653744ac85a8a23b33942a18db5a612293a65cc7a70f4632e26adcd5b148e47bc5214d5b9ab60e041be8a5c9ab729c41c38a58992318646da4b4f952a339452349618e0a23a22c0c75f0ec20042104d26d0f4e1e7c9a88f7322b2160470380110412090491642098f3e4d447b991590b0208244058c910a5214c429a85330a2a1e8c1db89610d7a2f5c5a885772a45160629a85330f46160430d87f52739258699689391e2e202496d873125d232a488e87d729d625ec4be89011c8e356c8d942098f3e4d447b9852910163244024926d0f4e1e8c36291f5169208d410485811c62381c5a7830304e62584731815b07a14d4693693510fee4d4c991d323091e34629a9d3510fee4d4c3fc853524da4ca4209848f023216329a9c7a30f6e15dc34c53518f3e456a5c5d26d0d8a2e2c5a44c918f3e20346484297860e0a5a992ca7d264a29e24cdc5cb24f646cc4cd8a4ea41f483c5584f598b0e162c0d98f590c4613e437a52e58c964b925e6cbcd22054d3ea31945b14e14d1e1898319247e389a430c6450c9a2182639c7d32709238635b898711ce144463988e09ebf12cc7af53419ad204d299cc5f3154d39462c589b1036639442af5337950e147c5445333957a147c563532d951241a655f8a6314ee2934a748aa6839b073453a40bf817e01e2088d06914f100f6088803ca65751345584e659cca2ac2169ca8d153a0cdc56042c585a60b143c54e719ce213d2993cd6b14e115f617387690d6e15f26bfc7cf101a35fa992c99b14e54ba65348a6514be298c533847125d1324692e8c511ee6102400848cd862613340878ebf1dd121fe2988c9090c7299c3858a64814f17e467c8c5711f648a41f988cd10c621fc03881c909d23b4c48680a6a6333dac7c8530988e22922713ce270d3120be4179102a60f1cc458d4621899a18827cbca751f2e17e401f8a80a60711fc9814ebb8c8a0eac10b8b3904f20aa475d53059daa49b275dc2171d754c0e3988fc28c4314ec3104d498d963522980c317063201e2383c6b90e0d39c67389402a5c719147f48e3f08ee122c99d52c9844a1d3295cc64524da14cca3052138d6e484a6f1c6ed1bc60242928c5010c3d3f2e32387211f95487e14f86f6a1531b14a69508ba152248a191c32300f1314e248908b18a5453e27e81b30021384e70989f69daf1034205801097df08ec3618ed7200a06c45f7914f213619443508115020e422c02481ad044209d24a1c39f24a119ce00d86511eed08de36692b9024649fc1d0881100922a8c0e38237159e3a446588ad505b2336c17ad21f085508de93f881115461b341d087c50b22048c0248237257245240e38215041a0bd43ed897b12fe22c471186311f1a018433942f5928617247bc8673185a234c7a183e30faa0c6c17a94111c9a48bc9ab467383ea14ac19887d501822bb43398560a5730e141b5837d15b62a4c551881124fd4a865638f79230b3bd448acdb723910d3e5678915064a4a7429589431e2a0d947b5834e9e2b0a34323867d09f651e4338434f8e021c847868ad90fb22604418834f07c605fc9de49158fa60c941b28acf0c8e14f43e483a10762295c5498aa31e2a42e4726832300f211d448a867d192e3c3470d85e70982461278aca930c8e1e9c2948943157a0a3410680f70cfe07cc38082251e2a08ba94ec7d30c8e42e47268fe9064611d403c528b87923fa270dce1b158d035609a8137013603523a6c4ff0d3e3ddc99d95188e971d2c3a680109a1f1af46878b76a51349b46bc5287834e06941b1528594a62a3c55c80f713514a0e5818abe89f71e7c3d186f709f61bf279fc75b1e7d49d63d185330a62282a936c5350a6601e2932c801100620a40da8010a40f1f4c2059206a4a7165c1d680e10295492e24785b91f81492690e8ac6a467484c55140e585ce1adc498870101c9483e2e58ac6a41b) (q (ReplayFast.packedGroup 6 0x191459f48bf876a125445c8595117e271c5008a3515b229f424a8a8f060e2a7c73d8367076a29a42ca8b77167f2b2c578c20113ff3cbc0bb48bf8f7222fa0c5c18b0faa492c9c2848d218d22fe5348a8f14fa2a7c1b38e7b060e2b645e38be5185a22fc6738aca917f2b645478a7d146a28044e388ff117e27be3ed8e9f13d7172483f48bf917e29f247fc01b091a38fa45fd46716a122e624a8a8f0f4614a429988bf06ca0eb453e830711721af453e8aad16a2176c0fa8e02917f16545eb88b9959614a455685311586172c64144958746043c24a87a717e249b224ac3a30b2a3fd4578848f092a06d445c87a5298512564ff849491731654578848f1fea06d4a618b3f063a0c7c7c54585a71a13fc2dc83592159125691f8585183111ee0da938c887b172c23886b1197d10d656c931511fe2ae220cc59114350c0e0be8418859316445ec87c5054f0ec440a40b79cf202da110ccb1086a43d205bc1451ac2059402485910d8a02dc1d8820f04761b140a281650b22358402480b70762083c11a822529e6106c123803f087a09e40fa822105220a9c56a8a5715022b3c22e8a9317fe0dac6f988b9045d0a9e2c8803f19520a9c16483030d52293c4bb8ab5262e2a2c1b587e701ee3662181cad114a62b2c98a8ab9151e0dac31d8f1313d61254497866a859316441648ad114a62b2c98a8ab9151e0dac6f98f13125e27aa164c59105921ccc23d8de715690b262c88a311386294455b8a8d060617e407b8de7209a08bc39d87d71da20b242ef8f0888f74edc6f9443d816e10f45fa43038b2211ec1b58a5120fa293c1818a52854f29f48338a79054e29d223dca8d15162a1c54783038e660a9a164c8bb117e22f45f28e4713123c9413585111a661df4354897684d7280451a8ad1262a20ec3f3420f8ce63d1a05bc1451ac2059402485910d8a00fc05b867308f61eec107826b0592083a17cce5b0d410b26024827305f201842958e6305921a6c7bb869f1cb6115c3ea90b485932d242b489ee84d709ac68a84f4841f19cc024820f1d410a9e3548de6841f0a9c18180830592083c5e5447b8d8a0c4413a881485271b141d08c80816f05940a28d61044a08ec2c8803f0b6a02dc0ef829314e237a45404293807e16442da80b703be1eac183907705262a8c4f48a1d153a291c54b85f901ee4134117883b117a262476742938b2200fc14988bb117a2f944c490710fb2319c1f4847b0e164c5a149c307045e46fc5ff41df8b6a2a4c7bd89ab13ca28645468a4514de2a2c5438a83047218ec39f873d038e1f644bd897f13024cc4458890d1c4620c41f68e9321d23fb4318842b20a221242f088391042080c149830903bd16d69a78a4514de0df4541427584ee09d433982f9044102de01f8591016e3dec11c8fd10fb102de2c8803f16da2eb42da907117fe02da2dac3070b6a291c54b80f719f236666cc822e975b29c41f48a8096db2eb45b6830714e237a65218b1114e92eb67068aa2847344f454341658d8a00fc8ef87bf076208e45d688150ea61d440b24bad84721cc40a286c50f7e477c1d083b106ca49ac6b0852b007e20543a88e5b1bd238c434f8bad1eed38c601f852b044a3e542f681af1fa21f6c2e48e30a0e33d8c3ec4fd192ea2e7c3f38a57157a41345494f95846a059c3ea833f8a560cfc2e3934b24e50e463ea83909c63156420cc7d525e905960b2801084731b140a28de90832020c11c820f1c6137a68ef83a124d63584362803f015910660a286c523be0e841d8926b1ac214ac01f8de90f3a1e943278165083211e42af8f0f82fa22b20b2cb490ca21e943ce8165067e06d44fb4de98a561a6c34c82351bd202042488bada6762eb26f4c03f00224bfc2dc848b27c201e26b0c59723c926d62988595021a26d2696c6c50742339675a92cb009232068a48cb1054a088229cc69b04d21e4219fc5390032020419f4c7b8fb251f46f44c6b8742477a627c0831e1d312e18b9346986f2d440f28476984b2a8c6a28a6c970f2ac456a8ad914ae2b3c6128a6c9693193c3288078932f123473748ff81ee216a47bc3b50621238e4028c4f03ae210e209801089f718d46fc8d6089b71adc173870319024492236c0e9001214a4298926d0a2a0ecc8ab8f17020611b435e84db08ca2ac226dc4b9155a2a9c99c8a7314be2a145548307047a210c4ba8aab173e523a25ccf171fa111b6854800888cb2b647108ace83e70a343d387a303e619dc27d40e9801249b43d383a301d230a4025429987d20b9c1b483070aca03148fe8425186e265c60687e911aa07d401b824b0e62225445888bd15ee444c19591ed1f42031c55440e98b2a14a429a83a301d10646183816f86f634b2062c37b1606344c4bd4009841214a40048ab10a2a49b429985310af203145638a5724f624044bd920f15b205bc4158ad482df14a410480091562145493685330a6215e40628ac714ae49ec9078ad9120225ec3eb8e210e022b3c35e8f14801349b429885290af200240b78731180e3c5c55393390a2a3c2c49088ab0b4e12bc5a6416fa6723c5c6258f0a8013145493685330a6214a41048579018a23fc0048a4d1e2e14c456185150aca05bc3bb8a6282df14446728ba9124218dc0e1862f0bfa17fc48188eb1c8e28a44fa89bb0d6e40a4236816f11c6432a0b7c055104e) (ReplayFast.packedGroup 6 0x3c42f68f0d0e021c943b88adb155e46844ba8b9f188617b40b087d1291e1bac0c694bc988700fc56d87eb1ed64e423b8c725007e1c8473c80f10bda1c043b893310fb22b648c6897b1886305c35a87b114da4d144e893a48ee31c8473c80f10bda00fc3928c810e021f644bd897512fe305c5cf8e23197e29f454085db0f5a1dc43f34cbf8e423c3473c80f10e4a05b438083e30bda33243ec897512fe2e7c7118cbe999300fc3d88feb06ca4d147a28a6c997f337c47d8cc114024f048dc8631208648a451147718ee218ba640c70114e63dac54a837f1e691c9678681610fa21c9429580610b8a130456ec3231c991bae0b087d10636481c008840d031a0f443758eb919923a92078ce791e1a05843e8803f0e4a1c049c780f119024ef41f18f6b031a17042df8531097e47cc56e8adb268a1ec48c68cd495bb4cc4986823915ba3cd2640c02921e531fe28b8c02987b145c72187b086470c8419145c38aca17bc2e1931497e34784975412592c604945cf88fa96db170c56c4b5b8e6235fa5a4d29b242d2c3e18a8e4a95e32f8448548b981be179c2ae487b818254322e1c03f15850c6607083ad0b2e012c0718dd924a6069489481210632170c19c466981c24dca32dc7d315d910be2e78dd087e727cc23c426b8a32213494c4199914e15020a6c36f1171041e6df85d881d70dbc1838af0814f16a42d38171088e2c3a036c65b020e029c4818b2901d6165c6b0814d14d2205420d83b300da2f5c49c864d15964f8c56840eb814e2404a568aac814f029c0758ab9085e053653e83ad01d62ae42cb8d6115d22f5c0258ac3159606648f840a796b6106c1d98b6d0b2e2f5c036864f169211e4808406d8b2e2f5c6b08939009629a43e280eb00da05346dc8bd7159603ac083931515b22ae40918fed0c6230f40dc80a6829b17242e78ac30a5615646bd8f9e814f2f5c565820101d6041c98a8ab9029e053406080ed0ae23bac28a87950f321f5457686691a8e2a3a036c59717ae2b2c6b08a69040224e4025810715b203ac98a8ab9024628d450089c708c611bc8088c3d00da24844c38bf118ae06e491480a707c6053c0a6833b060e0da406080ed024206cc1968eeb2a1622c44bd826a80db048c0758ab9020e2b646b08a690b2e2f5c49c8acb08de30f42319011009628d450089c7125e2f9461693e322c23b445688839162e1f4c463893f10f632045f8891f173e33e462b88fb00da0fcc3a1830706d247e463f8d289903048c0dc81c9029a063c0c981210ae214545764bf188c618c431a85c909263ce42ac406d80da2fc261eca351402271c485890d125e2f9449189891da64f8c8b08cf911f620e483d893f17e301bc3a14b6d81d62ae4217caad247210bc2388aca885f4f0455680eb020e4c5455c86bd0c8a2fec4858921085d2d6e32d81071029196e32d80eb15723ecc55683a3252e524456547c78bb630fc91c465b820e03ac547865b143e2b2c3e38365076a0eb44e38a01146a2b645478e7b153e29f41838b5a8f8f03ac547865b143e2b2c3e38aad08e22a7c0838ad915722e0461e923896b72bc4534465b820e2b640758ab90246106c1d98fa5252e2ab498f8acb08e22ab450093c1247216ce2fc88fd175224045cf8c0312423b4c76788fb0b65061e35e8fa3143d041e08380eb0cb6061c50fcb7728f61af43228597025a4b8c7ea874c830f196c547803f1586173c565818706ca0ed41d68a69117229f245fc3071c05061e083803f030e1f1e2cb87c28cb700fc56185cf020e0e8c7d98aad252e473a083c03f158603ac55c880d153e173c3e7865b0f8e0e8c286831b081e041c5eb868b0d1e08ec1ae86a51596202453481991eae29f427c87db181e4f623e3cac30b9e061c3ed897b12fe24347118a8f01d6173c55c85ef137203b46b086310372012c3e348b9860e37aa3e3c14724a60304a90418781d62b0c2e78ab90bde061a32dc03f1586173c0758ab90bde165c0c3caad030e242c490842f253635520c3caad16b62b0a083c7cf0a1a0c6c207824306ba041c085905d19da426c937869881d7165424a8a8f117203ac01f8ac3030e1af43628b3f159629a432d880d153e0dbc2e787cf015635741828deb14f9196e07584b98f9e456a0c3c0eb0b2a061c3e38b77059a2f641da8acb12722b44654943d1559061ea698b3114fa12545478307117203ac01f8ac3101a2a7c1b385cf1c0607d4a8680c109721654534804b04022b2c47f867f16a2492c7549133030e52cc0a38f4b0eb2287ca1544b9892a2a3c5988a7d060e03ac01f8ac30b2a191485487c5159629a41b282010b9e380a084c109213503ae2ca84b924d6012c8948aad09722cc435e80eb15b112e653e865b215229a42ca83b317ae24e402588b9097226d456185cf117d26d62ca83b30f8a2cfc5eb8495136a4adc3ea8d59270a48fc665858b2702467c77e8281232e1ca245fc59511721f1459f8bd71596080424a8a8f06d20c1c45f832d01823aa40a781870bd122fe45988b1165225ec9f187d715a21c043e98c73091a3d6225ccad9155a03ae07584b88cb712545478a7d060e2b6445c8595146a28044e38a9f1cf60d9c45f8bd7159605dc5e388b117ca27bc3ec8aad0cb614fa59fcb490d12538a45fc495151e29f454f83671cf60c1c56c8a351402271c1da8a69117e))) (q (q (ReplayFast.packedGroup 6 0x15e44508ca90e9e3d8c72d8753233e045c39891b906fe173c3d890a712c62f0c5cf848d0d2e1fa406e8d0a8af332a472d8753233e045c24a8e790af2456c8af831b081a0d741b1839d0d2e4eec2c594e70b22469a3a9cca915e61b043a78f630ea6396c3988cf9130e0c6c2068be50fb6173c8538e1702ce1f546ac89f695e732a43a78f630aca396c39888a115e61ab459640e799521d440418f6301ce2654a0140e7a776228466187b112de20c44b18c8b05b2020ca01864f0ca21e943d1879d19521d4411d86a109fa039c07680b5005e255c85340e78476039a661cca90ea2465c1c5837f198626548ad915f0c9e4f746264e01977e33e25fbce5b012a1a825b7d4030f192dae28f85cf1c01236e0a287d50a56236a579caf30f62465c11d8b6b0216250c626840322be0dfc9dd4b6ba32e0d94654915b00920e2c97b93ba95e7258c5cf93170fcd02163d0808495c7184c307801093072f648cf492999e6462a20bc6c110164b5c3a7811f17da1e2420b84f3130521f665488110d821c0443e8e5b08721e2a43ecca91bda3d8c7bd919f01ee465c3608b6b22be02041fe887d003619cc3288491044a1a641178731117a262467c487d80fe3dec07b8ca90d82091443e8d390c9e389c34d847f0e623df45b78cf890fb1e743ea869b214e1cc401d482795921c3c3888a2d137e27e4183950d23720334450915b0b2a467c413851706ce1f6c741897b117a243481b884d23f6190c0ee485fa14e4aa419b46d58daa169a413c5f91f5600fc7b14663891a123c08b8bf70229138e18684e2892f0e7c24b41098cc6162c2c3810d0212408a331c7a315e649b224cc48d091e460a24bc10f241a40140e4c48d01b904ae39e904315923e3c49140ff8bf21ec44b1896d182e2e7c7118fad1da63fb407f9043092d03fe65487690bf21ec441390a712ca2f94a6e852b09aa17244b68e231f5a258c5cf87e7191625ac4758c2d0f5615942f0849700de21b439e8c03186a120c4e18ac90a4615d438f86ad107a209485284a310be21f409584630cc6072407f80f900ea457a24bc7b112c62e7c3f388fb0fd625b47118c8b12d6225c60b8ca90ed2474c91492c707e2067431a8f7b0aea126424b8ae3159226fc54d871112522c5c4e8888d114a44e44314ae38e161c7c4e18ae2a3a73164564871f29f53166388870b29f1209e4b68e231f5a258c5cf87e711f6322c28f860b222247e441389470e86173c62c460b8c164ad28cfcab70e162ad28cbd19f10c6465c1b28ca922be0e0c45091cf90223ed28d3caab0e162aa2200c401080600428cfd003232f218c8cf91971535467e431870b153a465e1bd91899cf2457a071c0e10b2e038c8d3515fa9c229e28adca510e16293a6f6c80f1bd92e865d08bc8a2af455c0d58016a2af02d40d58018a1d70284875513d891a11e25f3c7ad17ce4ab2891c36d060e47b2865c3e90f35181e30391d2a183033443950ad97f62482696d1791a59426e1d08926a0f719145fd507397f62484586504d9022343a809d0e11c914046881900b90662492392c64d0e4937e66fc8ff8977b147c5de4feb872e0c4c1208fea9feb0c4c96587a90c9e01e27f5c35b16c63f660d8811a9fab165c72f4fd18d6e24c26f1c7051bc539863e887251cc213042dc90b50c3d30060f0821a90670e1c0228645112e20cc7ec8c6c8c1318246004f9583ea36727c5c59708593d6674093751e36192403c4f4786fa1f6421392a307d62c62049c5ef0ba6024c11e4f398b2e1f12750c1fb1d42457a791c3df16a93c8606080be9e071ec44b28be50bc64fdc61e4eeb8e760fac3f44ecf86fe3b267908aea839348a40e44d418bfe3502752c0ed13713a863ca879920253a660d99150807b00f40acc159017d39ee382873311d1392e3458e43848238fe0b587a880ef01dc2a240a78046029a083c367020d31ee1928c7a9c6314f4791412786ea049a6f8c3071be1114e0b584529c372c4470d4e0b86f6382a114c01b04513456980944280170cec00545338a6634524acc01b12b135b63d38d6c8e0f091c3834e178a623c0a614c31d185134e60b18d3891733da49ac45378a5622e213fc53704fd2c0629b8b009b1b385c1914cd18636481a4c9c31319a114be3ac8d8c863f14b4839416b8a5a0c7a06ec31d02d501e606e807882bf057c03c415982b201e20b1c16300f1045608a807881b3036403c40d781ae01e20b4c16900f102c60588078817b02f403c40b3816601e218fc52f00f102be057807882d70c7c03c40b9817201e204cc09900f1006600c816a823b006408e4017802e05aa08cc0170231046e00b811a8243005c0904777892a45e43bb839d124e34b229ac7a7132649b429a87a70f3e00fc08b840f0a1a07a474c4e0d8b9651d26f5c06d19912eb65d68a569bb314448d24dd18b9e47226dfc47515b93626778948e9b0f01b45294d479ed62a625d6cc4320151f865d68a6e80e729dc5448a9900e61f826a2cd4514b5114e23b84531fd13456764858699db245c6c4801c98371f2c4068c1b100220143af8409003933ae074865a99cf0b9c665cedd1a652dfe4068b7e9993361c54f4cbf81be165c0a34c8199d6291c52e837515051dc63b88ad8988717cc5264771a50a2b0a392c7d1218242ec03c46eba3be0a9c5bb40f181e21c940a240f1807e) (ReplayFast.packedGroup 6 0x2284654812d10224eec0008f7b01fe3d8c8d3814510bd04b607f8ca900fa228436087010f12140c0cf8417028a3c5c654807d1142105c8d386c1025a457c0008f7b1f6a30ec47b83b310c64eec0a68826882f165c61d419f9ec646240bad15b00fa22840008ca9064a05d485380b7033e06f61db8fb4833f32a403e88a10d8200040ba90a7028a2f647da919f0bf221f20bacca900fa228436080011ef609544918901121a49ec7fc8983234d04ae7b593ba81ff32a403e88a10d821c04405878901cf202c3e788e309e6499203ecf6b277600047bd837302ea2b9c4b18b9f161203fc0738f630b5a2e0403e8f2518ce4b043f48c0d233e429c2f691d30a620ac415f8011254a123c67840e780023dec7b593bb15ce25945f280e681ff00047bd8f6b01fe467c095915b021a02049dd8ae712c62e7c65491151ec601f463390a70bda14c45e1848d072104ae0008f7b1ed603fc8cf818f27762b9c4b7883112da388c4b18b9f06e605d465481c7222a3d8c2d68c35258210a43f482b723a503fe9dd8ae712c62e7c4b28be517023d8c073c03f172a429a03ec5f30b9e258c4b68c17173e388c769904302ea3c9457940019ed601f48cf812b1ec6039c8cb800101fe22820bac71d0e1e2b220b1c4fd09ee16f2000c00119521b042bc807d233e058c3278e6f08b211fc0958f6315da1f54853860116d5058e36084911a321a64350879d048600442068d38800332a473c915f0d821eac0958f6300fa467c2bc84d902c6346434c8e6f013218e43ce87a502ea429c300851f0b9e2dac3ed8039090225ec4ba897f121a21345cf8e23005e182c18488fb282e000457f4175810604ac7b1807d233e05140b4919313ee17241f187db0ace315a0b1cca90d8201f48cf812b1ec611fc24584fd09ee17e45b590a71c2e1f542e38d5902d1039e095807d233e15e465487010d8626541aa87a50c9e3b2c24880e71cf20e845f7412b881e15e465487010256058c360841710161bec3c5879d09fa2f2c4ca892882c704ac2f6803f214e01f48cf8579195222843e791992776173c62091b922b6457c189839521ea0d74431919701da18ac6b2412b8af20ae203ec57900fa123406e812b02c63d8c15c833b21a62e5a0b1c07d091a03740958175022e0d8c11d88630d221a5460c926d06ba01fc247847f0af232a40b18495073a456c9dd918b038e1eec8278589214e17b4225416381ba045c1b1822524da0d741b28ca90e0222846b2896512d62f9444b88eb033e456c0b18d39017e1f5406c90a7243a469a0cfc6b9008a098492b84aa82eb067c095807d091a0374247847f19523bb4008836306b60ac40768663021e0d9435286c10d86456c4508863008a3594610896b12c625b44758b9f183e12ac09a9097099e21b40ba419f825601f424680dd091e11fc65481bd1dda00441b1835b056203b4331810f06ca1a9436086c322b6228443180451aca30844b5896312da23ac5cf8c1f095630343f58135099e067c0bac17523a506f603e848d01ba04ac08b83630d2a0d740de84951cf20e748ad915f27763d0c82788d317c2429a0dec07d091a0374095811706c608ec4318c1924da0d741b2848f114235944b18b9f0fd617b41c885f3214d04ae03e848f1dad01f62bc8ca91a3249b41aa919702560f8c03e83530b1e06f435086a50d8222843d78963173e102c2f680110c321fac7b141bd88821c0465485791a3249b409583530b16163c03e81bd2776090c3458095255e13cc3c48813092a39e42c8915b22be539c8d34441995215e468c926d02560d4c2c7807d07c60d548cb88630b0a1a8c85786c11dd24abc45090a7160a3d8a1a9cd19022a0d6432786a2825732a42bc8355037a346493687010256228436089970d321a8408a8fb90486162ca0187bb0f1504ae0de93bb195215e41aa919710c63464936833b02561ae43d78f6312da307c1a9858f0ea60c6c5cb43558d8608ec350412b837a4eec2bc8d1924da218c8cb8d6512c625b460b8b9f183e388c1a9858f0ea617b45718ed30fce23ec7f687eb214e0fb42e7812b23a50d4e076810f1ffa456a0dec5791a3232a41aa80ed022e043c08a915b0c9e265c4ca86a3215e1a943608863232e08941a983590022228402284d90f6625ac4b1896d112e2e7c60f8261026604d416c81b902ea11044078f631b8206f426a862915e723ec8e943558af234649368ca90e02163c57983e308021014279860f1ec6429c1aa919b10c6465c58288a10d8220443c44b05974235921aac7a506a92bce2bc8d1924da163c2f6875315c6429c58280110c363d8c18d818f178a457c8cd8ebf23960d74431919722b608941ce88a11aca1ae4847896b12c625b460b8ff1040223ac5cf8e231da6428c56488fb15e52c162bc8d1924da163c3a98ae3214e173c5e2915f0bda136430c8f630636466c1ae836310c6465c1ce839b044a22848ad8d65008a423c4b1896d182e08045cf8c1f1c463b4c56488fb25f22bce7f78c588ea7090ca7790ae8af332a43a78f630af2228472d8753233e045c3988b05165a4eec579915f189a218c8cb86b91aca3bbc4b190a7173e2f0c3f486971a152c1608b80dd091a2f0c8538eef0d4a1ae43568b0514c92cb62bc88a11952396c3a9919f022e1d3c7b187312336472c43186970d722f0c77790a695e7)) (q (ReplayFast.packedGroup 6 0x49b432d4c358b22051478b468d8d8a14c432682c70e8e3014571868d00212d5e3a386f68527426c696422187423ad465c92cb062208ec40a82f104420a4c3228e610ecd2bd63998a168cdf43e48b1443586f60b6c1f5873f008106ee1f681ba82eb05d445e8145007e2b6429587d5153e0c946c3866f15da2a3c81593c3086a2d5c8038c668cdf00fc40a8ad9028a2a7c51a89c71402361c03687a50cde30d40608af51d3e2a3a337cd87038e0514295803f064a01b40be8c410b921f6c4bf8e231986157c22a866f0caa05a2661c591262a18c2337c5510f7e19bc7cf4c41864a01b40be87a5028a14ac3ea856108aa4c4c0b44c358f4a051429587d5186a04c48c985c51d5215847ab861f25ce3a7261ac7d50b9201843ed917713020f8c9264af58faa0c940be88ad07c610342058f430022234c57a919282eb051401f8ad90a561f5454f8d8706fa28d44e38a0100da23544bd898902ee0fb49e18aed06362a7c3ed87d909aa2b6451a89c7140220540e385e11e8e21b43228b2302e930862948591140d30465288db922052d86579821916c12bce579833892bb17bc2fc895c97971f540a2852b0f512e8639c86051fe12e5e7f486810cfa07843c18e48964f00fc54c8a9f0a221af43228a5d008a048c7e1847f095623ac4928dd1152e265c5938c4b165b247435e852925712c9e1048b0586462472579c7a522da4c02578c4750d05289e52d92131505278e3e783d093931f541e849bd97ca3c5c3ed40ab864602aa4d8c7cf270908fe2ca8b7717ae19142c4861b122e1fd43f88e491af2438411f80b1144d25c64bc8322904f20044018411122d132e0778a7f14de29c452c89b113c6258c5cf84cb066e2a02265ca71148603bc53f89b114de2964a6589e3139229d4579896f106225ac723896517ca2ea426580ed15e1132e3e78d8b148629bca658a59142a269c4f089bd14f61d6432692db165e0f8c008897109963cfc19182450696209a4dec7cf1b1629bca658a59142a269c4f089bd10122cbc1f180110996123c582858f048a14a4413c1d3104e29ca4dec7310e9e26f2578c96d183e2bc2582c763091e1a8c3228b2714f12bce2f685cf18812bc67fe8a709393258c6458ff8937b29f417386b5275526c60778a7f14b229bc53894cb14ee00fc3f08a4313c625bc418909e8683123419140ef876e29bc53894cb14b22bc453a8341150227240778a7715e6419c326887f028a0c8c2c8848d137a26c44ce4af3876e441c4a4c591028903be53883b714de2964a658af114ea0d0454089c90fc2290c2d080ef14fa441c2c88f1714e6071c4a440ef934e278439c86b7066e144407789888683290c5388045007e277c53b8a7d038e0b9c35b8af30b2229cc2e5912b124624ac6b48895106204d46b783411f052bce4ef8a7d007e29dc5eb8a790e26173c4174af194de29c45218af1007e277c53b8a7d0a3e17bc0e3851109f52bc65218a6f14e22c44540494992920cda4f1ca7114de1ae49ae49c994861f8c3f08a7114b2272453e93110fd127261db8a4314de29c4a6587e30fc2441c2c881c70fd229cc2ed81451291260e5618d8724f629f2494c6490229227610a827290fb2a8c5678ad9018a29b210eca97244a2982059c7a913b63f94059821d24f121e62e98cd290c7512c521837514dd217e2278fe890873f5c3a648278ba621e23a9ca4d019a2a9a370c6c518b51a56326831b0cb61f4c007816b0ce20a3415091f30022364460c462b92f62624792883a8c53173c28f8ed90db2341a30cc1df0d8233ca2bcc3f923fd077e0008a8b03be20443608bf51f6a2f4c52d836514de1ac464f4275925e4f8a0efc57903be09d4a9645ad8eaa16164218804894317b47e04447925e2f9433287d708c6402213ac1df06ca12845418579148a27944d58a8d15161da40008247075629bc31d81c728121f644bd897d130239f44589167127a20c43328e9303f63d0c2a0842b11460ad444e8819088e1b820efc0010af22a2c25085850d9a441c4ef8e79016e1644549804915123e3413a85cf044a077c66345859506296c4b98dee89432a2c25086b114b5128625086a5151a2a2c2bc80491f6a1f144058e79016e16445498a8904ea08e42e7822503be358a250ca830af2291400083652a5a02dc54481c70b9e3bd48d1897b12fe12846b48e23026a18c407685ed16b208e22bcc4cf1516048c00092d107660ed41d68a8314b6278c2b3c6b112e5133e1d192d0829702e4059814a833f173c716412d87da4f9a095ccdd0fb503fe40593770f9e324467640ad8d9a1064a7880ac80fb2bc44e440018256067c03e88a1025a02dc4318ca901fe1d3c7b180011ef639e48fe915e833f04b40008ca901fe1d3c7b1873100fa228436087e70fd216b40a2881117b217e48cf412da14e04ac0008f7b195203fc3a78f630e6201f445083e90fd2261c5f28e7922be47f490e8b5710c6469c6b0915a81ff01f445080011ef632a407f8f63025a20449dd85ad099e456c0e38371033e429c6088336833f32a403e88a10d82067c0968811277603fc7b180011ef6133c8ad8b11233e16443e280b72a59133e03e88a1033e32a409680ff1ec6000440885ad27763dec3608d611e72218c1d6915f23fa2e0419b87eb233e429c2f690db132e3f043ea8d59088305a44ab419f80fa) (ReplayFast.packedGroup 6 0x2b02110c7e30cda419c85987330442299c1c0876f195225dc3558c9e8edf1f8c833873314ce0e0451889c313fa1ce439d87311f86191423f8e491fc2089435b80450956239c4778be511363b4487f8261220a1dbc2ff87d70bbe53ea110c7e321661ccc51889c313fa1ce439d80590e620b2455b80491fc217e458691050b923d9487f80b7044225ec7e18a8d121a463a336c7e321660f741e9903a890f17e458686310eda39fc4bd91a085c71adc171871b1a650f7639987e300b2106c40a83dd14ce121c83387bf28ba2a349e98b111f062adc46c8c351c463f8404344878e660f7453380c51fc640f446a88d70c8a22546e68e471fc203921eec7e3083620543998059048e0ffc83394e7180e2f643e08ab71622233a140cac30e662b02129ce471fa107fe2e591b280b3016401f82530d7a016401f8977090e18ec394828119521b1435287330e7e1cf450089c7146a361c53480450cda2ae4298881b27c637cc7ad8d2b14fa07fc2388aad0b22157c1ee844701822a3c433898706ea3c9409b8845038620e240dc4870e6619b455c86bd00b21ca41408ca9165225f43eb85c924d24f02336c4870e66361c3628a69146a271c5008059007e1af44bb86a5028a0fe45478b11153e19b473e862a8cdb4f8ca12448795a2016401f8ad50e721cec35e89770d8a299c51889c313fa1ca41408ca90d4a3f8424385c9276a49a42958ab70ab217e42cb90b30fb225f44bf8e471c4634cc1719104890f2b4401f8ad50e76299c51889fd0fae25fc5f28e23090e42cc6cd8d41161a1f94470448795a2515c555852b0fae25ec4588a6715d2165c53d855f040203046ea86390f2e1f54576866d0659016635e8ca90d8a1a9440d848715a22b24533882f14a2016402e8f651556476c710405995822b547b28fe10fae01644bf482f959220bc53d8201070243c2417cad1158220bc56a887b8b9e1f5c2f99484905f2b04a228f650fae25ec4bf89011c463ac48e48aab0b222ada2a5c5ef217a4322243c731103635fc2a5443d890e106c28885cf087a27e4527805d16762aa44bd897f1202388c3178637242e17d496e443d8b9e203411e843d1baa25fc1008e23239220bc02e907d288a290a417ca731492369c5524487957e2934517805d154d111602285110b9e20ac4bd897f1b9a388c25590291f5e47246cd9417088a20bc243454b8d7a1b1435289770c76094c399873f0e7a361c5348ac3146a271c50089771952173c77a85f3188e152c4bf8e7d03fe388c6958d4111e62c6240dc6bd19521b14352881b15a22b245338ac1153a339c11e481b8d7a32a436286a511fe206c34ecbad14c6299452e8a590b9e3bd431d8a2f0d3a25f44bf8a5f08c6391c71191032392290453084951d5621ec6a24bad93062d9c5ccc5cf157e136c53b4b678b9e2a624c1c983153649dc538498385ce2526665882a91ff361c5348acb15862a7c1c381c7008a18ec21e8ef50b9e2ab44bd897f1ad2388c09a863101da17b42e18b591571206e35e86c50d4a1cd439b80d5809603545318a6514ba173c31d8a2f047a297c4bf80e31c46440c52040d599520c94025881b1e2e173c2f085df0bb6038c51489bb15322afc52685111fa20e1c0e38045129a252c6b48be522c23ec406a481b8096206c54d8a99143a27a431d843d047a144454a897b12fe038c6e68e23148e47246cd9001105f17d45b3481b85ce206c4178a4f149a08f42888edd1fa1206e173804b01c6332c59d40e3875a038a2b5c7cf1ab9094e56a8ad90d7a25dc31d86c514da1c14352933504a63de44a442539036260c01f8ad912ee2b5431d80b714da1ca414086a5195214ac93491bb0ab22af406085970a22295c02288ff1a3e37544bd897d12fe35a46e68e471c4612ac6998d9b04a615ac09948ff8a5600fc56c8ad50e6e1cd44bb80b714da28f44e78a090b422e0c9f190671d7a23fa5c1c5df0bc2144449a892f1c46252c3848b1728b2441240dc983007e02dc5368729050232a454981450a5646ec2ac80c117fe165c52b804506ea04cc40d8866930700fc4bb8ca9016e172401f8ad915aa18ec53686a51293347c6ea897d0402391c833900318490f7601f83970e5214ac3e287c3050220541ee85588a9732a45688cc51be50fe62a580b70a561f5457683f902ea29f447fcff503cd0fe618d87d507f20e748ff81ed0c9e2e0a2a5c52b0fa2368a273c7d106364a4429587d10cb642ec879816919a217148c9801126b639da1efc6bd11fd0ce6398848d1f8504be4a4805281231af47df4053986a04bc561809110560ce4560892300a502460978ac71586298c4be897f1c8e388c0298ac10e0a024219cc12f1586298c35b85110b2a29340228dcd095a118c2c891d5186a1f5c41587011582191c35e867c825f30d42ca812f14ae310c831412f8b22165461a84e706722b645348aad0be601146238901112a485c4c180c1072e4d240fa921d12ea25fc5cf8e230fd618c431783e3025e127463c915c867316442ca8c3509ce118c5cc8bcf1c1217b46238a6d0d6e01142c88ab10a22240444a8dcd24f6485c2558a81018211fc18983970a960ce40fa8c6d15461af41ef9510973314446dc825489cf139c5248b99155a297c87186b72115014e61a8595175a2b0c8818a990b2247543238ceb073a191c2c8859500a6)))) (q (q (q (ReplayFast.packedGroup 6 0xfe45ad8ad5150214441d380790d3211fc2558d3b11cd10c655e9439152501e63d286510c9e01e46ab43f9959e2f5453c41c3825e1cc40e18d7f159d070e6548201127202ac0f3812f038616842e7882f0c7637520e1d13f04021cc46bf8ad51412273c55e87370e6a18ec8928b831ba902ae02c80ab07f2070c21d8bd8838702ac1fc83b303860ec409787311afe2e1a1fcc05917ba02ac0e1812f044351ac99a41c3815601640e183b30205070e3988059015619144cb81e7025e070c5ec8bdd101a0ec456a8a5714da1cdc39a86b7088a2b1c104c3231795070e39880590156191434d86570aca079c097820928d62b5450489cf147a463452b8ab10e6e1cd4288882b12f625f44bf89011c8e388c6cd8637032e070c422883f1236183428c927b0ab64aac231883905c6375a104c3a721c102ae10480ab00b21cc494b8221132e2c1440a4299953a440c52840ab80b208245ee8299007e3c5c6548cc500b208245ee80ab02060a6401f8ca903ce18e41fc8aab145e2b221fccf1707f2292454a8aa91a76248488143f990c21f5c4bf8e2328ae440c52740ab80b21cc41048221132e02ac14cc05904122f74097933484431e8c34c85770f8908260f380590e620fe439b873504420a6401f84310a8e1e8c936869b046a07841048af70945151e21880590e62151c2be864521c21a6a2bec547053200fc2188f1704420fe40f38ca90afa4c9457d85b70ccb476c88e45b79492376454a457d9e2e33122a3c29900b21cc42a38997260224722a3c3ab053200fc0f383f90e6a1cdc251c93901a910c614c80590e62265c5ec84310f3a1e943228651090e02bc9cd807916b21fe445644878a5216442b4855e8863164414c852900b21cc44cb89b0853308841fc805903ce04bc52b881517b246344158db7221108fe2558b7b1add08862ca83ad076a04bc1108a8110fa20545bb42218e620ed402583ad07f201644cb81e7007e088452e87050d6e2eb43228fc30d36123c8708529047e04349e6942a84430fe40f38705007e0eb41da873100b2265c3e78b2f0646088414c8a631af21adc5cc898287f304bc56a803f15820fe41d6822087f3079c0978ad5007e2a747b28c1085031f6c78c8f6484430a042e787db12f6240473e82210e622cbc02c899705320fe43508fc30d3207b421889170b6e3f04528899b149110c6191897f1c4625d444087cf0aca362c20882cb0bda0f440a880b5226e162c83e8f0a87f31cc459785cf0fb625fc71187cf03ce123c0088e571b150cce4cb938485331e8c93686990d36123c9e642818442173c01f81e700b21cc45218a7114f637dc4cb90a9064629642be86b71296260c5f2891d0a522cea110c5cf0f9e079c0918281044244ac5af89208443079c3e785cf05021cc4415897b12fe26044808e23106249ec1108a950b2214a46cd85ed1012161c247949e84430df4110428194f62a743ed837d12fe2604711883104431cc40e3842708560f8c3b988090bda18ca0f3c12f00b21cc46c38ad9007e2b0c2e781e71b562a7c0e387db12fe388c68482b883cf04bc56c8e790e6229f401f8ac30b9e361c547836b1afe2a7c0e387db0f9e151a0bac315165904be0ba8c070442361c3f1812f20ce03340a28b49050104be0ba87e3044201b402c8731025e079c1e993c3028a1dc46b3833315ed079e1108d87025e2a3c0f38ab901ee05d46038ca9028a0a0443c802e83cf0c940ba8c0703ce0eac8ef8c351dc9079e3f1897702ea301c110847115a218ec654893928161992097c7e300b232140f39179025d079e0ba82991952016460382210e620fe434c86a10f3a1e8c11d81e701823e9c0a28ac287f308840ba8ab9053232a42438c0685331f8c02c829906732054a2e429980b20e5c78d8c8528ba05d4110806d053210c45e281150b350a66110806d0672166a0bac17520760f4c1108d870fc6016414c8ab9262a2b4451a89c71402419c2518a8f0cda248c4bd883b1a82173c56187d5063614ac6bc83f88cdb088402c8a01138e28d46c38ad10fc605d481d829915724c5483384a3151e19b473e890d0eda11fc8da85748edb088456887e300b21cc43508fc3047625dc49c876ba7c629a2251c7310c560dac251466d9b0e28d44e38a010e620d941ce8a8f0c56128e07b88bd121a08bc457857485331f8c02c817520760884568873d0e7e361c51a89c714022f742c8852905920d941ce83a714d22a3c833862b060e22c445e8cf523d220ec422897f17ca388c5e387e51fda484441c41758fc6016420d92c30fc605d4833841b0442361c02c859115722054588945d151d05d620d822100da0a642c8817519910a6620d80590fc64b0a110c7e300b2088414c8c071e72165c3df83b31029121e23f92ce85331ccc24387330946299c29e822102461f8c02c8b310b2a12548338a8d053240ec1d993b517ae515c4bb44a3844201641da81030e66121e55b853d0e6601649da851128ae2c3481e8477a0f624821eec64f0ca201e2110c221124624846e68be50fb21cc438080010eda1dac0488fc308c611fc25142218e661f8c336906721660f7481d8221180e4ed40668487156e11dc3bb8a8d060e1dbe1b58c7688ef016439887330fc642cc1108c070cda419c9da8487156e265c066876f0002191457b8e4903c211da3b7cfa7028a) (ReplayFast.packedGroup 6 0x11e42c485ed0c8a11ec1b18243267a3de46dd476d808a2b640fc86b70e4a12a456388eb1ef224943b69109159e0e745eb47738d3a14a42c89269140612343b981f90e4a17a23b9c5290b22157c06092690b9229b452b80450ee239e45518d5b038e04dc84887da8d3b1a7432b859116ee2f5c38481f90cda0e9c40a470997ae39e438447718b2232d23b6c5111bba08f234ec7350d3a172489392688e6b14a42c88e511f811a765368ca114ae2a4c1ba85290b22011423f869d15b2144425588ef11d621bc492848d08f2157c060813301da395c2c4469d8b2239e434e8709996a0eda34ec591220d11de23b8a928cdb2a0456786bd069e2f5a306c7d30cb60c6c7a6816b051a16da059c39706263fac05945fb851a2c6a2dbc6f71fbe1bf22bbc601198d152e38283e91a2d11de183884a83f32b5456c870503f22a0423b897f1c4625f4723897b120203542a5845d0d6e29b43758577156246346cd8b150b2a295c93d8f868aef035423b897d1c8e2b5456c87050a96117435b8a6d0dd614443be82d90d4a1b8c32281f9150225ec45e82c91ac2295c0248d4f15260c1c5ff836b0692089434d8f7704e64bb44d2455ba94e2a4a0fcc0d515aa11dc4be8e4703f229b456c86b70e0a152e69a8ad883f3152c0fc8d488a972b5456c80d5159e02dc3818ac708ba23a223bd3c515a90fee21e895284a7118c04842218f9e020c03f861f1b15079e5528e21156903560e1805903ce02ac11080d5007e152c23b8ab715662a1c7cd8a970e0a14441fd8a7504a601245259103124224945f28e47047a3f4455a8ebb14c10fee2888a971f362adc1408367060e25fc70183fb1c4607d4552862f0ab638848768faa84a73e6c55b83ad1e72094c552855b1c42118c71d8ab488ef1cc40f381c3044200fc06a80590156152c2db85770bf62b0423b87051e2e094c553855b1c42118c55f8c9b1c7607d403945fb807e173c8e4892117ca0a022dbca9d15322d9c4ae91c9124624844868be50ada347c23f8fc3153515de0e181e70442035401f857715322a0c5238df91ba115de0f3854b044200fc06a80ab025e0a0401f897f1c4637444bd890d1ad22f9489f89bb13ea2b045448a4d21421c147668371038e04d424d91548a97070c398805903ce02ac11080d5007e04bc82a933707f6147c54c8ac10a2211dc52690a106e2071c75e8f1912f625fc6828e2307c6321a23bcac10e0a14446b08a631fa23b7414043fb956e3e6c54b85110e0a20ac4be897f1c8e388c7e8910314c23584525438f949a340c54c40d58e62016405581c301aa0ce40979055044200fc0f382539e2e094c54e8a9712ba0fea19ccc6b0dc208ec2a5859b0f4a04f41c742539e2e094c5558ac1156e38848e484771591094e78b825314be298453189151abd094e17386b70e0a252206ac1c30e620164110857d0092152c01f80ab03ce144406a833914a229045258a4d1ba21c14129892481ab070c52381e70386297435b8a9d0e6a1cdc110803f0e622c9c06a8ca90d390ce60f385110e6201642be80490a9600fc05581c70672299c5308a630bde18d44908be5007e298c26dc7051de90ce60f3851100b21cc40228387067208fc3d1843d12a632a47e8443d870e011435b81c70a22307c5ba8e23026e40a488180c11a4908fe35b823f0d310ce635b86451f8608fe11f869a8443070c09780591546088421e8a6d0aee15f452b8045070e0ce40f3812f14da1adc055851115aa0164398906709b62b3c3228fc30e9a08fe23f8225047d15f61d18f388aef04bc21e8a6d0442070c5518059152615dc52b8597258515de1b781e70d6e0b9c055812f157a071c02280f7026a21ac723934d1a6510f6110812f0156079c28881c3154601643988d610092295c0e3854b152613ec05b843d1d762a0227dcabd26663e3427d454ba2921b8411d83a119621e941ad82a5244d088611081c3015604bc99a86eb102a061c2cd4221825e070c05581e700b229b499a8aa3231a2054808818714ad070e05581e7025e0164398841b038608842518ad514122ac45368abd0e6e1cd42a585110d6e19147e1918d17f611fc41588e7124225ec2558d9b0c6e240402285fb23a2288a2a5c12f00b202ac0e1933509472034a5d946a8443070c0978059076208842518059076202ac0e1812f20aa106c0f387310c8a348447c8bd715262b54504918d15622af4833859b0e6e1cd4288882b17f6048c4bd890b1242240465d86370bba288a251c0590156070c097905503ce2f5456a9335231a335c55841c3825e01641fc81c324b2295c21e8c9c888b19148b9443d825e4d340f380ab157a016439892a10b4214ac05b8fc31a424b14371847f1526089407b8f13060e0dac1a485ed11762f9421e41c380b20fe405581e7025e1cc40e186451f861a6c23f8225088a0d941ce83a716b6128a2a3c68103c23fa2251ca5714da2af454990670a221adc02280f7045e23b4255444580b21cc41fc81c31f8611fc05581e7025e51ac3718ad51412273c51e8a5714da2af49a687370e6a144435b80450956239c4758dcd17ca24944a687090a96441456385ed21b610f63eb85c91d7a16f21fcc3b31e71070e0f3812f0386295c5288a4f148200fc39b87350c761c0c21e41c3825e1cc40e18d7f14d9070e49c81e7025e016439880450386)) (q (ReplayFast.packedGroup 6 0x1acc3d6896d1c4625ac47588971c8e14445518a3d141207d410b821914da0e24173923301ca096c39882bf14ae0894457887d231a367c31b819709d61c5a457c705147a28245638f791b3e17d42f8871690fb03843238e8d00c212fc8dd92e126761084350485795b61eb44b28c2d17ca28f44e7837f0ee621f40fa8331065201d46bb87db01820c2c549883d0b9246342ed88570a56034c2ae904f259921f656d87ad12ca2f9443cd4af0ee5218656d92bd15b120fe56d8ad90e264af2417c5f51c191dce7bc87da8d3b3da40c681891d72130405f466d8f9e00349178e288b774ecc9d8835c8b1303642af4465803619542db443185563f6a16dc0dd0f5109be5568f11155505667968aa48227044c0ac42538fa6082619187a881eb295c55e8a931c362a8a03bcf6114da09bc52b80450b120c941c080f5156241542dd80cd04122a8c0e3877300ed0826826881a81eb29b41378a570702162455e820903f22b5407a8acf1942000410093e3126e22dc16d8daf0c3103d610481f904de295c2c48abd01ea094c3808b5307ae0b6e5368381008a28f45048aa3038e1f644bd897f130235a471188311d36109c69b82b508c903d610481f90d8e2b54536826f14ae0e040228589157a28f44e78a091126224444c889717ca2c2460f8e2311ae10c48428aa3038e1f643318ed11d36109c69b870f0e2203d415a8b1884a708240fc86c715aa29b41378a5707020c940228589157a28f44e78a0904a62604477864501221d34813846308ea08940f081f5212a086c12c8291054a13d4765881119463b44551818f0fb20b6c6044253841207e43638a6d04de295c2c48abd147a282443788c3106210c48428aa304a60e040e384271a6e0ad4022809108c64254232443194da09bc52b8381064a162455e8a9301ee0c1c1a486452591094e4738645012211d41918bcb1ef22f7a104c2090c8e29b41378a5707020c9402285890cda1c0412988ef11361a7456c86b70d7a1d3433f82251e51094e1378a5714da10c456c86b70a22094c81444318c8e10c2336c2090c8e0c94536826f14ae162455e882f16ea19b441f429d8e8e0a7480c483f95b21adc28892a1205203c4129482f8412191c1928589157a29b44a9869d15b21adc9508d350fa203c4398921f295d1a761048647064a19b639084319f960a7c3e98b56841329b41378a57070201142c48abd159e32841008209086222642adc25f044a1b0470c443190a2162455e8a6d04de295c5678ca10412133c2188f8d266615b2218ca6d194209bc52b8589157a2b3c104852b0fa229b4100826f14ae0e0402285890c9a1b043d48e19060a089412f889116120c6c21844cf88fe31f2104c045147a273c5048ad90a221c4c950846f16ea12b4255846308fe19344ce820888df1c4c1008381126a25fc4a988b524aa199c81082e31da21e5c31f846f107a0cb4061882088cb198c7a180f501ee232a137ca6d04de2a4c232859706322a04267855b0cae3a244bd91531546336c56a87d90e0205342e48f790a564dc44eb455b84de2a4c2328319150229b41b48589099e0c1c2cb8acf0d8e3e2c551866d15aa156c322869d0cfe1f540fa8f791c05156e549830706d22af451e89cf14121c045a987d902da14dc4bd897f158e3e3499988b1117a24342ad8e2321d2283c8fd86431fde077234ec67f0cfa07d423a8e030b923de497a85371a2205a2336c46504de0c642cb866c899f3dac0fc826f08ca0c6454085970cda195c43e44658b1209bc267869d20aa2ac48c68815143e1192267c589105d09be2c484cf04de20be40d88111399206e82a8ab1157a2b640fc864d231a119435e8bfb12422c546cd426f899e1a741d18a6d15b2144435b8aa31562176c40a9297159e2f3c389826f146d1a7655886c11cf2206c4bd869c903716244808715261e191423187e58a8e1d32267c4cf25aa3ecc2be8589157a204456c81f90c9a1af45678713254214ac32d45898b1212542c487e5156214a42ca881b15460ecc1fc915317ae1a9459f8ad903f22b3c38989b50fa631cc563848d11d23f045e88731036627cc7b7481b88362a4c02585890fca2ac48948a810a52165440d86bd16ee19141ef88152496062c9c290c71ef2326424c950d0c4603040d481469037106c5498595159e21f474486c112f625e466d8ad50c9a31ca3f2c53d10362a8c5368589092a2a4c1b787e5231a1af432283df16622d4454081f5117d206e3f285890b2a47da3f2ca6d194214f48c68bcf159e162451e89cf141212545498145158e39947588903120239e4594897b150247ac8b08369175d1dce0a2920e8b1316247b083250ee62a4c183932b1562295c5368375231a05143f28ac7052e49ec0fa890112f62edc3eb47e583f216247b083250ee62a4c183932b00120f7c56e454da9ca15323b9c589231a1dcc5588a6d14ae01145ef88671ec20e741c080cd236a04ca3b9c58914ae2a8c5368387038e2ac4022877310ce04dc0668f608ee72ac45f2869d828a49222c4ca6d14ae01142c885290d3a16242c58fc101da045c2f687731546071c33188671ad22f9449187e519461b0480c90708fcb317456c47738a52164499f81f90edb193432d4663838e0e1c09a45898d3a1dcc22780dd08c611fc294859114da295c247876d196a1b045518663038e) (ReplayFast.packedGroup 6 0x1934046808b0cfe1c0478683d7143a1f641bd82f4832f065c4f34317862e0bac50a806700ca018c028804d009e4094a7c83c5017219341238e19146607a412280b91c320894181889712d6224c5f2864d069e28e45e58a290fb24874380869514410d3e1c19144862f1d1c50a80b90c9a019c032806300a20134027829d29f20c5c1a78303044a38621a7c08d0116225c46b87d31d662c6c1f183d7143a0dec211431781721e8480c8b4708ae0c8a181c201011a0224358825c85d7091c14f81f5142a02e4326808d0112022c7b58a1d06f610ac46a88951162096403a8329044a286418287d30d361a7c75b917c853b1c84326829c854f2e4482542799cf2285205cc279017228e414bc389070628748018a148173013c028806300ca019c02680b929f21a94046808f052d09e6027805100c60194033804d017253e4352808d011e09e451c82978d8228d43898edf0f0109e605c86a5048e0a5c4b5889704f10a5e027805100c60194033804d01724514a7c42799cf2270213bcc1327f1096e326848d0d46161c74c858a846f193458740b981721aec51a86bd14721a94326808d011239e450a83830f6625ac723889704c20894697911681731af451c86bb0d4a193423f869104b6285413b847f161e08dc22c8389071a0ddc05c8a1d141a467450c427794721a9418b827904ed096e23f8a390c9a0e0c12d427994721f2c3e8825b147a28a41b2838d06ee0e0c5068a19142a0d7c266835b01da28941f189a884ef1a9413b8a15070602240478b73095509de3528089011e084c25588eb12d635941b2838d06ee41e47958a0d14320384a57862084b728d451c808d0112023c6b2896b1c8e225c47587812096129c3809044846f02240478d65172612aa0fcc85f1c8107863bc87cd120905261df86fe81eb018412d407780ee078407a86c523be0a9c3df40f581ea078403b86cd1c8a1f1207ac07703c2016c8ca807703c2286c0f080f5150207e40a4852b0ab20c0c2ae41f980ee295c11b8a93060e078402d8aa306fa071c07a8ad50ed2091c4e78a09147a2b1c7bc827904ee1dcc70d812b1c0603244bf8981157a0f941f388310a5210ac67f855f05d63d7c23188a3114a211458b85050e1e135a07ac07703c2016c55186cd0ed2091c4e78a0903f22b1c7bc829714ae03d413b81c71502030c1be82370fb604ac549897513020f9470d830710622af4701842b17ba33fc175834f1146229c0fd911f103e11da14bc07703c2016c8ca427980ee078402d80c1232a09de7bc807703c2016c5518a5701ea2a0411b950d152503d603b86cd03c2016c20c8c8501e907e60f0807700b607e48ca8a5683f3052427381e10a561574549807703c2016c5518371024603043e88149143642e4540817d21e6171481884c1185a094c46992471ced078603b82970a7a165c64b8a570d8a07845518e79150207e411b8a931036386c44581490a5602dc6ac90f31c32133c2f682251e2507e673c8a81052e165c52b81e11546071c2c8807715b207e4288864d04ee0e8454984fb029214ac3e887a9103635ec8dd8253098235b213bc07723b207867b081e105b201dc1d886c5052e1c9c56c85970092295c29e8c970b220c9413b8acf08ba083c3898d33044a08ec4a68a93117a03dc183836b069109de0f082970e4e07e4326807715b21b1429e8c970b2209dc048867f08ea09947bb42778e0203c495041e1852e1c9c0fc864d00ee0ec43628ad90b2e012452b853d192e1644658827904ee2a4c0fa81e1044a03dc0b58e7915020c1c1b58349117623046168e23065a233c06087d3029246ec1e48d7a852f3d844658077052e1c52467cac71ef2472240dc2970b2e295c549853d192e1b2c4458a5715262a8c70d852b060e142632283c901221a0438081f518f50a5e3658ab1231a233c5498307052e2af42848aa30fb60d9c4bd8e030c8a2404a2f45098e4e206a14bca93231a2ac419286cb29a6295ca2a80cd06d653cc0fc85090c8e2b1c14b921703ea240433f897b1639233e1d089270742533436588cf102a19145778eb51a4232e416d88e188ae1e0c2278e10919f421440d48cb828a25ec3b948bf940a272c57f43f787ee091245bc7cb0c8e1d2437b447b8b7211ea457c3b11e9121f63e2855d06ca3c1243cc7d10c9a2d5a42bc03f13e90bde35c84a8829300fc03b81451ac200fc52b887915b2052456787130b920bdc6ec8aa285ef00fc03b81450d8a01841d882f710ad21e60a2803f00ee052403080b70e8e1f443268ce290c33474117485780920aac13c483f873e0502375c6b515b1099e3228aec829300fc0a485c91ed6099c5f58ada84cf00fc03b86450d96099c0a280610bce25a2133c03f00ee1914365881503f21bac94b80f104cd1c9ea7980768a1300fc0a280e4886f003c00842718a7a05120a4c029007e39e454082710c8a52bc10a8061028a2b6c35f81490cf909c603b8a6d07062b6a0a4c4210f560d9401f8325070a0e0c9d2934514ae29b42848ab100c211d42ab85510bce085417b80dd01ca09c43938b5503da13d49ee835d086e0522284c53d1e8113ae7b487d5117240742e242bf8a1217c4317425ba16a187c2de419797361e02072cf6b15462b6c56c86b30f5a25945f2883f159e218438087190e364d343238857150221e432387050e02))) (q (q (ReplayFast.packedGroup 6 0x23413b87b0825317bc2fc913e811b04a450e837f142a0dcc50c838b141a00c4508808d146a04dc51e823b189a1b0c26692090ce6193c9ee4137825228741bf8a1506e62864045808f032e28942fc8635123e2e7c0188a11105a43d2046c129143a0dfc50a837314320e2c50680311422023409b8a24811b07940948a1d06e62864045808f0bf218d449286b3011907960948a1d06e628641bf8a1500622844045808f227e065c51285ef0c6a248c48689b901da31320cbc129143a0dfc50a837314320e2c5068031142204de11d84cc811b391c475808d222d04a68018a1506da286401889d1142102e6045808f0be6173c87787da811b1cc40188a110112023c3998a310476193485586a280b304a4105816a8063019c032806300a2013402780b929f604dc1828059043e28540468a1d006228e41a793f905ea23540fa8f2e8063023450e821f00b2091c0188a350d6a09dc9eb4031811a287402c8031032e409c3808316832f087c123813703ca406a018c21f142a013c033805100ca013403180b9006253ea046c21f142a013c033805100ca013403180b929f6023451c8197006300c4a7c4197811a28e435c8197146a1aec0468a3900b204dc3d087a70f4a091c15381f515da0c8c1148c9a832f023451c8059009e019c0288065009a018c05c819729f5023610f8a1500b204dc3d2804f00ce0144032804d00c602e4a7d808d011e09641288a3501aa108c35e8459209607d464d867f08c61c0489d93a90ef509461288a0d043e285402c81370172091c3608811187633cc14b8a250b36097413a42978d8233cc4b84259843e04dc3d282470d4a09644088cf30d6228b412e8bd912f230da12ec21f026e1e94123874d0802151c113867b0589096635b8a3484a302e41d991cf146a035435b821f142a016409b87a5009e019c0288065009a018c05c94fb048e0234044842317ae1af422c85952592098210fc315026d016613c8137043e28e4027806700a201940268063017253ec1bd8a1d04a2204451a870500b1094609b821f14720d94027806700a201940268063017253ec3e092971f6a53e451a80d50e06106210fc38306ee28541898a18826f013c028806300ca019c026825929f2087c51c86af026e07d405c94fb18ca37ca10fc0b9009e0144031806500ce013412c94f9026e07d410f86b1009e019c0288065009a018ca7d904b052e224a10fc04f00ce0144032804d00c602e4a7d825929f204dc0fa808d011e087c35286c1146a0354381877b27e6253210fc04f00a2018c0328067009a0964a7c813703ea02e4a7d821f112624bc3588df2843f013c028806300ca019c026825929f2087c128830304f1087e1b28259026e07d4123808d01120974112845d0ca2193c10f89db1a2a035c5b18a0d06ea286222ec04f00a2018c0328067009a0964a7c813703ea02e4a7d8089011e1a7c23f84ab11ce0a5e4978df284b304dc0fa80b9011a02240478645052e28e435e8259146a035435b845904ba089434f847f2892445a12cc2971472117409b81f50c8a11dc12c445d9cf228541b2837b252e204450e425988ba39e450a86bd0c8a091c0468089011609641128e490e9a1a7c23f84a705d616442ca8923144228346b49118894f1af43228089011e1efc65a8783143a19f423193f911aa3734252447791262f945e58b9514511176322808d0112022c04787e30e9e277c89f8e4906ca173c112845d0c6d0a5e35c813703ea0a5c153445d9b5a096222cc955222d115e07680be826f013c033805100ca013403180b929f639e450a8137147200c422b8a2c80630e0c10086af006231548254457809e019c0288065009a018c05c94fb026e28e473c8a150706065c51a90270d721c0409b8a391cf22e7450a4197811a023c35a8705032d108e033806500c60144026804f29f2444c62a91248833013c033805100ca013403180b929f6023404786a50d7a1dec22b94f8826f02e473c8a15009e019c0288065009a018ca7d808901160bd41a78a1d00b2100420c86c110223a3c5ec8a0d144203342ed813721221f5a20cc0b9009e019c0288065009a018ca7d808d011e28d406a877d129a252c73e8be5224a136c5168a290c8a2f2a200c04f00ce0144032804d00c602e4a7d82f5144a10043608418880302e450a804f00ce0144032804d00c653ec17a834f143a28942008a2100b2023404783f9141a108ca7c8275146a03543be8457a2d6449213ac04f00a2018c0328067009a53e4a7d80890116186407b81350d6209d44334423944a285405c804f00ce0144032804d00c653ec17a834f143a100451083f9141a01641238089011619143a68225083233cc50c80f710c11066027806700a20194026806329f628d406a8de30d6e23a489f405981720d3c50e836506d20e0450c8a0d092a28942008a2107f2017496886a500b228f46f38a348803176c87d941687af0514514434f86f60c5e91193f885eb019c032806300a201343808c590c8a1af433f42eb947a3eb4a0b85f9186a2892153c2a70f5d02e673c808d00ce01940318051009a023c0278317146a0baca7c87130d561e0450a8317146a013c028806300ca019c02682eb29f208043558713017219340468089129a22548b7911304ba28741b28369044a286427f840123fd0bae1758a150172) (ReplayFast.packedGroup 6 0xb44f8806b00d2061c0fc8a011016464450441f98ed201344ec802d0836061c40a8039005a27c44f68511006607e4252846301221c0401f89f51e2e46120fcc03511ca23ac645892520c2354c074c857141102ae35e864513da00b44f8946b1412176c839404d805a048c02683650156166c5eb40ab809a0d940918049005a39e44f0837d07020dac4f489dd13ca1b1411d820e809b00b44f889ed04ea145c0198035019a04cc4328c8b222100b60198035007203a44fc80ab13b200b44f481f913ba1ac402689ed08e212a4477886f0cc5013601689e9015627640fc89dd070e013407489f90d6200dc01985910a5230ec5008d6f087a22620fcc02d015627640268037006600d41ff86c517160a4c4f08bd913ca16d420089ec805b01345fa80ab13b203a44fc89dd005a16444f6854d04e900b602680e913f21ac405589d9185e27841c0911b112624bc0fc89e5073a2f6c4f680cd005907e607489f90d6202ac4ec8381223622445848037006a08ba055c04d01d227e401b8033006a12542ca8da713ca27841838d9513ba0da435882011845013607489f9009a16442ca89d913da176ca2b8a01102239e44f494e713c101360748035009a280440588111cf228244f489e1015627d40fc89dd18d602dc4f2868d0b921bca0fcc0e913f21ac44058a09102227a407489f91cf2278405589f50a621b044b980010e8e19343e88332815703a44fc8037006600d42e785f30fb6216c4bd89e5112a31ac4ee86b125f501363b4804d13ba07e44fa85cf0d8a03a44fc87130ed21aa44749457015627b403282c883f300fc40a83b123bd013607489f90d5601344f4880d141203a44fc87130ed221ec4fa8faf11ce37345f2894d0fae468469a85c913da1cc405592690fa20fca026c0e913f21aac389876908360b9c40a803f009a27d2074c41904f21eec0fc839d13d20e5c24a89d92136277435e864501d200cc01a866310ce21ac5f2883314023014863848d0fb60374211c5cf179627d213cc41903f20e744f4839713c212544ec86bd006a2f64a6c89ec83f307e44fa89e508320d9473c89e1122222ec5f28c2d0fb648746d885c920fe27b20fcc4190d7a19140fc83ab18962f2a0fcc6bd0c8a00fc50489e117960514191832104f207e220cc6bd17ba10640a289f488331af408189d917ba27b401980350832241c4378e7913c20334099836b0702279484d89dc883349ec13a4401860e346a181c91106050f5e1b6830286eb00cc01a81c71dce1ec21a7ccc117263eba18bc39f18510a5e1c68377052d0c0e80189e085eb519c33f42eb88ea0372153c7a30bf649b214bc9d91326279213cc6cb006a16445ee852922e222bc1b289e5122227a418386f311761724616887c84ef3dac4f442759cf2278212ec5970afa27942168b8113d1096632586490b11094618694b482530a140ad8e628173520c278879080e7193434c8d8f07aa3cda033cf170cc9019603381230d8a1d641da89df1b0e0b1c92c864d0dc21a6c11a80651ac200fc78b8699017239e467b852f0e0205240fa812900e50526340844f16a104a6362864d007e1d6492c86e1058e1a6c11a806500ce358478b83b513be048c6c380b91cf21a6467b852f0e0204a43f1905508fe1f5c4bd890d138904a654b8a8715662a9453a8ef506ce0c1c4bd8e03120207d482d92f081731f8c82a803f1e2e079c3f190550c9a1d6434c847f0f96023c2f692db08260044a948148811f3f4c2b6408b9c422a2a044c0e70a71019e04486c50eb2496432686e10d3211fc34d8225058e08d4032803f00ce2a6455990a11512022c046ce7914ed022e0e38f13009e17b41f192da80cf0224362875924b21934370869b058e08d4032803f00ce4cdc11c8a830b9e071c318892117ca22ac2d384af1dea1c04297406781121b143268759058e496434d823500ca089434c847f01162a5c033904681170224362875924b2193434d82c7046a01943e585cf177a022c82b85ed023e440c55c408b8b9e36e2044c6c50eb2193434c847f0d360b1c11a8065007e292c03e8a4c80cf17bc78940658c9a1d649534063922e4b7a02dc31b1efd01462f18f98804300c40108033163101366998edd1de900c613c808d147200c45088051143201345128251236e04a2028c04d144a09443f180311422023451c80890116014450e83b100b635848ef8a0d05d603dc1b593411245016e0468a3914420f5c0268a250a2e0c1c12880311422023451c86c50116023c2e986011aa6414c4918731121a213478f86391df10146128804d144a023451c80311422022c1f48367084e013c46880f7173e283491b8d6107ad013e1b38df0809b09443f180311422023451c86c5017228741d8877717ba286451085db009a0bac2ca8923124228344588be523421c04a798a3528ae28b432284450cfe3e5450a404d811a28e40188a110d8a02e450e83b117ba28842ed806700ca018c028804d009e22bc02d94f928ae28d205cc251006228440468a390d8a022c12c8c6b174e286450a830707d20d9c9fc88d5017204ac4588a290b92176c298887d144109660468a390b2a16445068a211cf2539c50a41298116023c094895118ad094689f85cf0116023c127cdb90c6d087e3d1824e83cb3f343f4419782be398a09bc35b107e0d8a046cf6b143a)) (q (ReplayFast.packedGroup 6 0x210202ac03100a9097e018883c84bb00c458b420b806220e20fcc031000620ea0b7c95d152d04ce43b897f0fb504260188003136e29d45308a9703222a1a055c031000629e45458e33137e2a6c0b78a6480d71ab435c8a6480d300046fd405b86be3f641ad40598dfe13e4505404d809a3bf40c0404d8dfe13e43118a0b00fe006c1224039a60a2c3a016c80f192200b201bc7ab0f66324c5349145159500d600188fb1da61dd2019cac30ba62ab2016cc950021000e001827680171acc69a4003801600b4502803313ca0dcc001891113c200dc01a834906ea276407092a507d2282401f89f50f9e0c1403589f11d4e3aac6bc85690695000e0168a05000600cc461896f0e0d000e0168a05006627941b98037006a000c4fa803f14120fa442792a4800700c40168a05006627941b989dd0072276420d8003132239e44f08911060e22ec4618be5185a25bc3ed87d900ea33d459985d50536197c9024039805a281401989e506e600e402c89e1009a282401f89f5001603841d480ab00d627c42c9810925a62d8489e404d805a281401989e5006e00d41f4804d254901660168a05006627941b98911009b230c4b78ae6807300b4502803313ca0dcc0058035007214543d38ea700b2278448883cd118100ce005802d140a00cc3d3804d07120dfc1c589dd13c201644ec404d801600cc0168a051d4e145402d403380662824005802d140a01a44ec804d06ca0e241bf89dd13c208ec1898669176a49c4835820b00224f740558222809b01344f88033141200fc4fa806b8a3e00b402d8a0480d300cc504803f13ea01344f8851f005a28141c5805ba2624442026c033141200b450280690016164c7fb90d300c500ce0168a05009a27741c4803306ea2762019c02d140a01344ee8389006e00cc01c805b0c8a1ae46b2806b12d607d444b88eb1ade0bdc50084630d761a02035c02d140a00dc01986b916e1016e005802d140a00dc01989f9228a1abc4b588972236097c4f081f50cd101360268d210e621afc02d89d9092e27c4005839f1eb227840168a051cba31d202dc02d00b62812026c9f9009a31344f0806b13b20e7c074c31b200901ae0168a0506fe0dd2026c02d140a1ab4026806993b2016e1c58374809b00b4502810f13e21eb44b18c8b0099002e0168a05006600d44f6806b13ba07e44ec80e913d20e2c3d8896b12da23ac60f813300d203044f0800b13ca4dd402d89f8801700b4502800b141203a44f481f913b20e2c3d88963161200dc01a827881d301ac4ee825d13f21afc074425d84ba28044f6802d140a1a9c13a87ac84bb01ac4ee86c3052603a603589dd13da09744b18b09191603a45b48399124d0976322802d140a07e44ec806b13ba337c3d889e106ca0de412e4293805a28144fc8cef13da09d64b588eb00b507e60fc806b13ba002c50489ed005a281401b803512d6258c4758b0919162da402d89f90d7e09d424b89e913ca09e61f492a484eb27b44b588eb00d627744b18c8b16d2016c4fc8b09075e249c074405b805a2814019803900b503a64f280e9060507e60168a0503f2330450041f980d627740168a050d861ec43d683650d5a27e432281f913d20dfc1b989e104bb3a044f241f98c8a1b0c0168a0503f227941b689e1042e3c8a0fcc6450d8608ec4ca8f311286396a074c02d07ae2812035c02d140a1ae44f6802d140a34340058a09005a28140358377071a0e0c1c489e513b227844f488cd132627d41f18c27179101ae0168a050f5e2fa44f64069806600d4897400b93da00b45028037006600fc4fa851901d22774035800b13ca0ddc0fc400b80d227c407489dd0016278412e802d140a0a5c1c4840513d109764f6806b01d2277401f89f50a3200b45028037006607e66b286b912ca2dc45d48be503ea150c231847113f2191490c400b81d2277403489f1005a2814192838303f224443e7800a83f303a44ee802d140a0e0c461896f1ac903a60fc806913e200b450280e914021d3c35689f90c8a0e9430a8847252507e605589ed007e27d42e5802d140a39e44f0806913e2146466689d9092e27941b687b316162442074c02d140a1acc1a740ab805a281435286c3069e2802035c03f0ba627d2034c56513da00b45028b6910a225b4486892312162ea401f89f50b9635543d6849d1aa5016e3569064809b00d401c8575137217e4074402d805a27c40358a0900d2013401a803900b627646b089dd0d6e17e486a8fae80b701ac504802d13e217e413a8039005a27c401b8f1313ca00e401689f100d6282401a8575121a262448788eb00d23ebc37686b713fa016c4ee406b80d2013401689f1006600d401c803f13ea147c2f7856f121e244c475886f1f5e1aa435b89f913ba39e43e4925913c227644f4837d1ff501a6026802d13e200cc01a8039140201a4504803f1016277c4fa841706ca147c2f789d90ade244c4378135038e37b44f44069806200b44f8804d14021b040358069006a264401c85f90aea242c4868be5124626247f6825d19f2276405589f91da6458458b894119b61d0a055cbe5005a27c401b80390c8a39e44f08f1313ca0c6c21187da809b27b402689f908e200b44f88517006a00e491c88fd191615bc83085ef01d1013602689d903f227a41d991cf1402144405541f99cf2278402689d913da) (ReplayFast.packedGroup 6 0x19b23bdc7e31d791dd632387cb0d7a1dd47364773900220143af841303ad1c9e3b987271c491dde5608ac301aa1adc3828d348e4f1af45ea8b770c8a2fcc23d87270ff63f0c724932f089e151a393c6bd1b562f545bb864517e649747b987271086091411385470a9e4c4a3bac47b00191dce5f980770d7a2f4c5c4929706ca0ecc5268a8914ee19143b98bd915663e34850874d044a3c4c117847f117a3f0c4c48d4a8ee71af45e98b89252e0d941d98a7715120c1c78b875318ed1cb635b87031ee91c9e32286bd0e9a1a7c48b8caa8c4b18941914717810601fc30f47158c8a393c33f429d8d760a72383cfbd22951bce1d888f880b70c7402d46e1a24e1cd2355c80b167a462c279914a8d4f2d742ae469d8a524392339d1e31831192e03c8d5c8b871d6c37f45b1810601fc7a845af8b862ae22abc511129e34d227fc0830f52089c27f4555957e42c4545446788ce29c2275c3b717b913166bc83a90645119e6f48a6e83af187c0eb801087fb0ff452e442182d614a4120821e8753123423340e181c20ea410b8af2883f53b427a8ef70a250f661ec816a882b1adc55c43fd8d6e2a7a154c2a911390f6611a86728177017c05d82a516a90eae3228b968727085c93583ab1c76155457943918a5203841ca859316c10d06364833f87263d620f0c4150efd06c66028e5b1aea00420b2c9671b3501ee06a807a81af192432580d6827f0c6c1a08010827300043ec413187820d72078c7d500fe059c0d8801b072203c418a89f7036a0f649c740f187223dac0d8801b01e2059c03f852b0faa04fc09885ed036a48bc4fb87a5027205944c38be503a213ac2ac41d18b9208420b2c03f02ca01da09cc7d50362006c1c8816700fe04c40da89f70f4a00fc09f922f0bda01dc7b580f10a56165c09c90b50b9208444ba8b9f02cb02dc99087e7048a1b045e04139872206c4040852b0b5e3a742b0833f00be397a098c7d500fe059c1c8813f077200fc03b8f6b01e206c400d80810a5604c42e389570b92179c74e845f15da04e400081650b2e07440db83e3118a1cc406a86c11cdd059601f821112ea2e7c03b852b0abe03040f0803f00ee4c840b286c11c4d04e608e859702723cf43e143b98a562b8c4ab8fc0827f0e4409f80f11ed6059c29587d500fe2b8c4ab81310b9206c42e3845f15da00fc5e180ed021a0ee4343896517ca08421dcca91154229fc9c88e8a872306c429587d50982194c85a8061055e4e2209fc1b10036059c03f87d5027e0c6c1a0c40d13ed04fe01f80f11ed6000409f895b1e6904fe56d833d11424e449984139827e04e42af421180021f5a0d8c7d5064606c42958b2283c308e40b78b8103c106c629587d5064602041c881b50b62131485a407b80f62b4a0d3ccdb159903c60b380810a561f540d881a701e20c8c8bb8061271e42d40d984c50faa059c8bb93bd0d3a398a078c7d5042203c45898e152461084623a8649003606c40d3816700fe1f544fb8315067e543c35f8210867f14ac030856103123dac1f041b182ce14ac0d88061067e3f6c2b0433f8a561f5423a8add25e906c60b3852b0faa06c423a832315ba4d9c8bb41b18a561f541268167036245dc3d283152a1e1b2c108d01b288d06c629581b50d7a1a9a0d3c52b036a1f540b3938f067e084435386bf0abe10341fe8e790362069c1a0931d0b3908463ea8167036a4e3c0d8852b08424d9c23a80f10646084405f43418faa2f0c1a08d78867f059c20683fd036a04c43ea938f1cf214ac2a985570d4e0cfc35f804b077250ca19fc52b0faa059c09885530bce107c72f8add067d1a9e040950f0bca19241c844e1851a5072226c7d51ed205a42e241138f421e7c08943f18e221c3c105433d95764c342f7803f158903ee70d8a98806b165c4cf85cf1b8a0c1c2e783f10a3e43a48fc89b90e5a00d45f08986806b03ec62b88fb006a0cf414988b10606076c8b14035924600d21f8c51f09c2237442683f1121624844c38ff900690d3e226834f10e91a4653a851f14ed1a3617b820a84a309e410541e1936e13ec53a400380060942018c0030062078233dc031117d19960188f9c8cc7000c01890ca8c57000c018862a88df000c018846e8cbf000c0188bba814f000c01880a681d700c400180ea820f000c01881068c4300c400189fe8323000c01881908b67000c2d94617800600c44f741738062000c0b945fb8062000c83a456f8062000c38b45398062000c3cd42e180620b82282c00300622e92242c0030062121227dc00300623a7a273c03100062e8a102c03104090776001803103b9137600180310c2d135e018800322a9133e01884dc899b000c69444a980063eda253c0311e110b96001803105c911ae018800308d50bb600182ec894b000c018940e893b000c01888f0892f00c400193fe82ef00c4001817688ef000c88f4469800600c481c445d800600c48284459800600c465e44458062000c7424423800639ca20cc003103d101600188de880300c4001916887af000c0189104879b000c82f43af8006403a1ccc03120290e36001803108d10de60018f8086eb000c0188fa086db000c0189092869f000c411433380062072181c00310410bde0018818852f000c0188afc8527000c018884884f300c4001884480e3000c018807084ef00c441242758062))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc2a240a1800e2afc0668c3f1cd1014e0038abf1bea2b0a003c0071532014c1e98a770d96061c0508f17102202c423694d3149a1d4c0ad86470cb6393454483050edd056e05080071532014c1e98a770d9602c4a698a4d030e20445618aa71582357c4bd909b11620d5c544411d9e0e129a029ce790d7a061c0038a9910220284058815b02062934322805307be2d440fa83231512298c5538a7708da3674726811c82b7028435e8187000e2a64408864500a602c41ef8b5103ea2a245318aa7074e1eec1d98a7708da29346ce8c73023b22cc723877680a7061c0038a99101a2044058839d00a62f5a058c187000e2a644068f8d1566028478b8aa710222b0c6cd86450d7a42b2050c6bd030e001c54c8811101a2b0c03b80a10f761644559864501620e4c78d8a6302d6378c5878ac08163061c0038a991022203405085910c8a01dc55987bb07f201245268ac314ee02c417889d1023a2a248508ac10ece0dac37682251b3104760c3800715322034050859101620f643dd83f900920bc453b86450c3a2acc526807713a2393456e8a89060a047423a836b0cfa3c3466c862508fe122c6c1801107c6056c0e581b68163061c0038a991022203405085910c8a01dc5598ac314c61d346f185471582153c94e40a1830e001ca7f8a98800f001c04640438c8e4a740b5852d1e2a0a3466c85c30eb2282a003c187046201dc4058ac305b62a241b38043149a001c55985952a12298c17381ef016225ec4be89811162391c41887771b6210ac3e580c1037202820f7c187046201dc4058ac3008629340038ab30b2a542453182e705b62a24183836713762a9c78b87db1c065434705897b12fa25fc4c081f503ee07f406080cf018e0f941f389011c8e388c418838d06f210ac31781b909be4bf438087050f7219fc3238ac081431654a8485291d5644cc126804b08ea50ac65f4007800e0b6c54480a112f622c403a81f51202159418381ef154e3b8c6aa884d08c6433a0f7c187046201dc050897f1c4625f47238043149a202c56187c914c6382c3bb92131b360f8c3e5873123ad001e050897b1162010c52682db15120c1c4dd85df1e2e176c2f087c914c6283c00340a18086293416d8a8906ce061c118807710162b0c4dd87db050243fc76885c90bbe3c5c2ed87c90b2e298c18f82e7000e23544a6842524260f8c3988add1daa05aa003c27710b20c1c1b388b1117a24346d8807523f6034c0fb800701420772021c2db1512061c118807710162b0c4dd8123038e07bc55990a1009e0f941f380430fb643fc76885df06f209741b682970c6a120c491890d2301010e1188077038e0c1c1b3818710162b0c4bd89811ad222c445e8831026a01d41a48fe30856010c0fa822514c60b64365827283df08c403b818705b62a241838a13154e0d9c4058ac30a52164419f8e23016225ec4588db1018215742e49102816316443ed82810fb217243e586470e023aa418f834b0b6e07bc058433f86ce25fc45a87db13d636c216dc2db15661254526833f154e3c5ca29433f846201dc24a8a4d030e202c56185290b2245c45318fe3087a236216dc33f154e101423a823100ee191435e84210ef60b6a202c33f154e061c118807710162b0c35e80910afa1c0452687d906fa071c4c088311fc6109c8db8a62867f15940c3823100ee0c944058ac30bb61f6c4bd897f1202388c9228d551c62293423180c10746144431b81b925fa1edc3228d510fc908c620d818713760cfc5318231080a2b0c36384571cf229dc1d5846309362a242be8495154e13763e38ab2893747f408387e9044a1cc4464445787c641b41d1857d0636040c553835d156603b4830907b121510163f1841b030e1da440a437184ba1012118c33f14c629341c387e30836061c40a81c70d8e0dc43228e7914ee0eac1188475008a108406e838f0e022d4c3c187d90d3625ec1208d6901b6057c22b8134871f1914363842105b60e3c38a8241249606c48f98084871f39e480d902686e3293424d8aa6867f023419f8aa70d961f8c1b894d315663b8c78b8f8d0fb625d45cf8c0311f646421b8c33f169e2a9a19fc6cb0f9229341b883a1067e2f7453b8ab3235a3f3a1b8c7c904620e4c53b4231949a2a241b8841b20da26ec192830709ce2acc004859121ae185a0c3c187149a08c41c780770e4e2a6426e8b111565137639386bd17b22a9c0c38a4d1532126ea73808c84632a24a66838f093608c40298b7684632a241188397252d08c654494cd071e126c03b8a6315861c9c54c82310fb21f6c78c87011582191c3068f1684632acc4ba8b9f258e3bac4bd889514ee0dec35b82e715120764038888f09ba3ecc5268045046113765598975173e3bac0ec9191154d126ea6686c71f4651745268a770d8e1f041b28a63071e01dc3938a991376539c5538bd915663e3422287d90e0239c2222c1c71b7617842ef897b12ea25fc458890d173e388c8a390e911f648ac74d8445052d11ee3f18ebd26ee16b4400418796ee16540c3438f8ef6238c32286bd08f61dec5f6877501aa2b0c3368a89252e0d9432286bd08f617b45608727153226ec4018f7324a22acc0c3818f194e29340e3952d1a9229dc1c78923124a35a44868e47038204d47be849b09061372336c6450d7a16e423d877b10063dcc9288f571832) (q (ReplayFast.packedGroup 6 0x8ac10e86d1025e05bca2e87c11f2e08c401f8077049a19143a6834d1795093698b80010acd08c62f68f8d045f1f3c714422b845604d4368812f0bda1f540a2852b01e249fc11780830ea202dc1e48bf1049a09fc220422f80220bcc72d9482845704d42f681ef83de3e3210ec1d714c104d609a812f02de17b410e803f0faa051403b93150a561efc115820f1f9242e487985c90aa2179498b86a90fae25f40398e471cd508ae10e803f00ee05143df87c106ca4c5439981d720fa071c115823907422984173862684571ccc2a5421d8bda056c7c6420f83ae2ada09ac7010b5e1c14389813503af17e42f78077007e001a09ac5ed156e2ad43e981350ee63e3209ac135028904be0eb80770d8216bc09787130d7a4c5a09ac52b1b1a3932097c0770bf23e342f687d5028a14ac09790b921e617240a2852b0faa1b14326813515da0422097cf8d0b5e01dc2fc812f041e02dc09a9450841f16bc03b85f90d4a1b2c10e41d7807e001c2f785ed0f9e201440084130e62075c3aa875f0b5e2adc38286a511d107be3e788051002104c3aa81d6839703c47e4874b0e460a1437c8d9727d1056e3e788e2826b0c5435e86c5028a2f2c2958fe707ba01e43de855e824f43f408f84070812004436086fb239e088c2198c5281730bf436180b90d31038e3d1825881430e7c9ee835e80430e241c181271531001e0ad80a1000e1d646bf4007826a2b0c0038abf22f600845318007157e2a6409a8ac3018a29dc0e5804b01c5072e0108a63000e2afc09a8ac305ce1c4c52694370fb104d609a802114c6001c55f8e7914ee07bc54c81cb214e25ca0e5c02103de072c050880b0e922df4414926509e61b048a541ef9bda02820e5c77b014107060bf8cd083271f4c1ed93071dc1061e1e98a9882b7023400390a7158200845318abf026a42249f141358042298c00386b1157d03362f0825081430334050812787a629da050c053154e0284561802114c620447d28a4d008a001c55f86b100ee08041c08127026a22542ad413580ee014c55380a1024e1b4456188111f4a29340108a630702001c55f8201008a1ac420d89bb12f626248b08ed1248209744528941221a22645ba877115663e3467c90a511f61d0a093cac310223e94526802114c60e040038abf04020114358841b13762b0430c940927c624b449b8e7d024e2e7c44d862b04563c9413187e70bfa0bb2066c077000e2afc0108a63153239e453b8135019a429c2b341359532001c55f802114c626ec544906d01d5033673c8053154e00845318a9914ee001c55f86b112e61c0434a40a180a62a9c03b802114c6001c55f80cd1532031453b804b0142038c18a87d30c9a29343d490db25b103360108a63000e2afc1e98a77040201dc3898d9300a62a9c05087d30c9a03340b58aed15120da4878404d8d1e013207dc5110ed217e46f3873107e615642e48da0819b01dc0298aa701421f4c28883d314ee106c0038abf0e2600846c98a63137642e428a852921b62acc6f38c61291e1cec4c48987131a39f44868be51c4615c48b091eb1da218d41eb81930cc9032e39c82968163011428888e71242252c2558d3505c63eec23f84e909420f5a050c007157e1c4c0108d930ed2298c56087771bc618ec4a584471565014e0508ab31f1a14f47718f1700ee014c5448007157e008453189bb1cf229dc0c88b250b6648ea050c0770a7a3c5c0298a890042298c4dd80a11532064404640a18a7a3c5c0038abf0142515c56140a180a614f45448021000e204480b83d320d1014e29e8053073a473c00391d480a714f40298495149a3c5c058808c80a72acc0039491157d00860108f1700a500860108d611499013e39887ed01a90086050812300a6001c1ff86c506222fd40618a7717b20d9454c8a89156642840e38b1100ee01940109221009d00860038abf158218ec18381c71586035435487031a6a25344a98e7d1ad222f4711870d09a2070409a91fb229a3a6c01040a1811a048c003832501422acc0618a890196204440580fa8197001c091832501862a2436280a115662afc56180cb15320ec440680771f1a1aa40248713041e379c112873101aa3c4c3268ef881972a241838007157e048c02989bb162201dc0328ac100020a042ef85e118f618ec4bd820303f62134266820a81871b141d08cb919c9028602985c90b223aa406089bb18d6477c544836507622a6427d8db100ee22c4405806512f60a0456140538d8a02845538053000e2afc0658ac30d5240fc5268e7914ee091c4dd8bd90f822acc1b283b107422a6454490a11622440c1838077124639f46b488bd121a24ec51f91fb229a08bc06183e3001a1214560870313a9032e0508aa700a640fc52686cd29e649fc5ec8a9915122acc07d81c708f617b46dd40539cf229dc0508aa700a61b34408880b153201dc3ed897f1302388c4188c0b149a071c7a1906d07422f747c6863080a7028455386c500a625fc7118ac301962a641d8880d17ba3e346cd40cb81422a9c029897f1c4635845269103158502860038abf0142293406584710a7a4754a32859509b9032e0668ac310222a6440580771cf229dc3ed897b1202028452683b5000e2afc23892f10a86165406584950f2a14fc54440cd800e515c55f40a181420232058c0cd15320df462389011162) (ReplayFast.packedGroup 6 0x18a0a5c64d0a5e1bdc25e828d0296094a148cd350e26484c532422b8d7a03541088edd0521056e029822b02b50a4635286bd05e108ae47b80530ffa0a443608e371f6a16541d9822a8523014c3ff8d7f00da06d42f688f7029e014c01f80070a32176c29e84110972004450f84f9127209c40f3808f03921c0414841c980a600fc00385190bb614f459d8ed912f625f44ba897f0892240472388811c4615142a18d350b52471404e84c901aa1b4447a414f80a6103c0298381101a202c0e4836906da125429e814f0d8a0ce20a7c1c9092a14f4029838110160da43f8836d01d60e8c01f80070a32176c025831b0a1a16ec1ae824109fa13e49ee8fc31cde193c60787b7167625ec4bf89011c46151431880c10372053a1c0c05303920da46a1836d892a0e8c3fa92511f461a3c931436983920e8c02983690ec607841b5c31b0b750da615c805285e3000469a41c980a60bc40e48359a1a6245a0e4c05305e20ae43b18765247a07840088c19228649b491681c90b1d0bc6029803f000e487429e805305e2166c5bf42f18bb614f4075897f1c46014c1ac82f10d82166c71b43598bb625fc71180eb1b350d5e8b28542869b014c01f80070bb6202c90e948500d90cfe2ed89d2863f433458f8d5285e3361c6b58a9e84e3176c54f9457153505ce207831b0f9e0e844ac853506ba24a4576405380ee014c13882f1000d014e29e805300ee17cc28c81730676176c188cd73058b2e7c44087eb058a1f9a178c5f30a32176c29e87db12ea331c5cf888111f6181c2d385a909ca0a5c43882e310e50bb66638975173e22043f582c591f6169c2d4819b09ca197a0b9c53d00a636a40b982c50a32176c17687010122118c2a142ed80ee17cc47d87e70fd614642ed8ef51db225d427288810b52066c14b88710a8a0b8e04e8e2a858b176c61f417380ee09c400385f30a320b8c2ed83d305da1da4162897b12ea24045cf88810b4e12bc178800106223c9421787eb11f6116427286d9052621345b2817286233ac454542f190221b0432694f30e8e406470c8fbd194a2d3412242c590221b043eb82110e0253cc3a38e190f120b146cb824503d21be2176d20b00ee17cc2ed897b12fe24047118d9b03fd0b9606a8dcf04210b8e29e82e300a7051402942e39b5201dc2ed85f319064402049c09314f10b6e5218a7514de2fec485951c852b35fc406839d045e15e45fe850118910a462978000850329f45218a7314f2172c5e68eb084e7181c47d8296846708cc27041198a5238f42c581b3023102560da809484c71a54a8194c484b319147608c5b15de32e447080dc849b4c0c7aa418185960602118c40f1da908ae3a7811f0e2e1aaa08cc1192876345210ec80b0d821d3c4ef8c3b041e08743ce8b3d1922186c2bd8bf6843b301434d917f290609a48c5420f90161d3c61d8bed100e15ec37d42078036122c97541ef8e2e20220ebc7cf00fe104c4fb40eb81d62c5402d85ed23b903ae07583d300b503ae02d85ed01d647747c640eb80b603ac1d8813d016e1b2c3e48049055a018429585ed27a903ae01f80770a563e5c09e820f00b617b410e87d51ab2072c98b80eb10223e9435893e3165225f410885c911720d0a0e5cd590c8a1af4945413d80b617b460d8f8d0bda05147e4852b050a1f4432682530982170c595847c81d716bc38987e31f1a016c2f6820f016e08743ea81450a5603ac7cb9125125a2ca45a0897d15ea4dbc3eb40eb874e192a02dc0eb00b617bc003412f8c8e1f2c35e8759160e39247c282b9048903ae097805b1f1a202c2d780eb027a1cc47cd816f043a484c76e87da827b04bc02d8f8d101616bc0b780eb043a3e6c09e87cb0bda20241f182e72406072c21241d5913e0a5a0e5c36f057208e209ec12f00b63e3440585af00b6001c2e7820f02de03ac10e82e7025e016c7c6880b01aa20ac4be8e472756075c20a413582fe455a075ce790bda04bc02d8f8d01d608e4032820f10160354362824702de37ac7cb8705050225ec4be88b1117a24f41b380751b620c1c7ee8135142e1b6c36f81d50c82190c14a8349040e026c17b8882826b07d4107812f00b63e3440580d5000e05bc25985a3096a169431c863b0c863eac33f94b31cc60a44103888305ee026c200413185ca10aa063c0c7019e1a32075c6c510160e84846823b18d64a540248597027a0ce43fb836080b700fc0978815028a03c472d812f007e2054360812f007e20540b78145026a03ac098852b0faa2bb402d83971f2e087401f80770c8a093202dc14501d615f4097803f102a05bc09a852b0faa2bb43e281cb03da016a0e5c31b0a561f542f681ad12ae32dc2e3938f0aa6117c8bb80bf06b21a820d6c64f02d104c60a287d5063603c42f686cd0742302c5c78049035a050409841ad8a56171c9c784ef035903ae0b7812f007e20540a281350a561f5411c86c11cf23e5c18380eb1816142405b40eb9f2e04bc40a86c100ee05bc10e80eb07920eaa075c367060e0fa498b800101d6008c8d841358a5603c43ea85ed1f921d2c85c8723050a50548798d8d0df239e40b485c9097e3e5c8bb87db00220f8c4bd8cd1117a08e467e950d01da3c82097c5ed026a04bc1078b7d1f1a072c0a2412f826a17b40f7812f1cf23e5a097c231045604d40978325028a1f0420b83b68463))) (q (q (ReplayFast.packedGroup 6 0x165c6388a6f207e296c7d28a830f7e1b0403686bd018a2a2a053c04f1509010e1d985970f7e010c01f8815043e029c545421f875a14ac1da87d50395010e1da8a5b075a29bc1d98a83043e2a3c0628a8b1512165c3df88150b9e1f6c4be8e47151e289c06a87cb008505c63ed8c6902e1087e0278a85043e296c2cb8a89135610b479c8e3715060d941d68a9314de04142e787db12f625d44588b9f110205c411382011515089e0fb81f5150626ac7e58a8d0c8a2d540b68155998e1cf40aa41719c060cc43cc83090b52169c663817109ca0552053c04f150a165c79c83ad14de38dc5498365043e296c10086b121e21c7c38e8227151204142e787db1c0625ec4ba879906120c2c45892671102029c1984227809e2a1479c8365075a29bc10f8a5b0d62080487887010cae077c70c818110f1087e3668c0a841f1aa438987691506013c54289ab041e001c01f852b043e29140e3822714b61b1416487d9150e2f9426b42278a2210f44a98930843f013c5428d610632296c0628a6e841f144435487130ed22a0c0278a850b9e08f4474897d12fe03547238e231fa2440c8e48a5b148a41f41da80651855023e4b7883112c62c2404740d781ae4bba0ffc373060e2594616832b12de20c44b18b092386508c7a1825f0136430a0f5c37307d22efc60a8c6683cf1d8448b41cd860e4532069c1c51b75001613988550fb625fc711897b116205540028309065635ac06941558fb625d444087eb07da23ec139829310e210642d482e302a9072678786a682ab31dc1858154802b177c00a41a58fa606920dcc7d32a250696146846483470fa40834195aa520f520adc7d3168d053e04d8346828f1bdc6c0878e81df11c43588f5a812729d455a8a61018a2a5a047c1950afd022e4148c91122e1612033c5db28ad014e2aa8ab4809f053c029803f000e176c29e804f00ce03ac04781471cf2022c07791ab29ae4304522814d1481022e029880d0116019c027853d0b361efa045ce79028e023c027853d00ce03ac0a78053007e001c28c85db0d824efc0e6808b02b62c94049415b8bb6515c52741479cf2019c0a3853d00a620346874147811e013c29e806701d6053c029803f000e0edc4ef833f277d023e027853d00ce03ac0a78053007e001c28c85db0d8a023c3228e7905b643043ed8a45149625ec4bf830712022434711831f1099023e73c805300ca013c29e806701d6053c01f80070a32176c04791ab29ae08444bd897f120222c471185450a864ff46b58a4308d601d2047d25900a5019e047804f0a7a014c0328147000200fc00385db24b2087457d827100ce39e41404147811e014c379864500ca1b14027803f000e14642ed853d009208744ac8ebb0dc649b45828997091a11843b284631eda150c0768907120221bc4bd94351abe348a047c053011e203425c408f80a600fc003821d011e03540a386bd0345023e029814f009e087401f80070fc6023c35e815b243a318c0ff415b8da2320429e85190bb624e4138808b243a25ec4be897f130224047238e231062150c14882bf105e15bc16f81c71b69023e02987590f96053c10e815b0a7a023c4cb8699265e089c96d41a3811e014c10e815b007e06940d18759025e15ec34c41a580a6053c027821d0a7a00fc0038a53218205d407741a380a6013c10e80d5007e001c0d185db0a2206946af870512fe23a471186b7010e29020d2c29914a2402c53341a387fa258454e408f811e12342478053029e013c10e815b007e1f141db8c4b03461f2c3ac8a0b1e961a6c0f4926c8347014c0a7804f043a1f141db803f000e03540ba81478bb6051a047c053043a056c04787be82b7014c01f80070bb6193432280d5028f000449c821115f625f40ff81039c8e34d2047c14f009e1f141db80530d321a7c7138c4b0ec61fd43f78bb303d236442c6404f82b6014c29e804f00da202c3a786c1041e073c47b84a3100e1e742dc87172315013e02987cf0ed2056c029803f000e176c027822b25b648742f69484809f014c0ad814f007e013c03287590c9a4b6c34c869b0b72023c4cb891714660162047c1ef07ed013e02782d10ed20354029804f101a056c01f80070a7a051c0478b3102060a9c3229012811f053c029853d03de023c3228fc31c922b7c0a4414780a6013c2ed87630eca1fd40088147037206940d181c901d636ea0e4c76901aa056c029803f000e14f42ca8b3100c616343d187a70392052415341c9853e278a0a3c0530eca1d8c008804b009e14f40e48595166204340a38eff19c107260298765009e20340a7853d011e191442183ad1e36091410f856a811f14f4075876900a600fc00385190bb6000449c808f03ce0724138404f8ed2056c0a780530bb6003447b8f731d0e013c50f80011272155a0e7c80b17d9056e0ad81cf03d60b46a6980eb0699023e29e808f03cd07ae0e7805302b6202c03687f90fee1fcc406814f0bb614f411380d503d61a6c322893904e2084476e829083d7014c0ad880b0a7a053c3f987f70ff2073c11380d500da00fc00392bb05a22b7c0f593130a762bdc153c939000223a2113c03f0c9a2c1c34c869b2576089c989853b03d2123c93a41cf80a6056c405806d0ff21fdc3f9880d029e176c35e86c50f721edc02594330456052e6c580110296540c0e79215054e) (ReplayFast.packedGroup 6 0x61c286824102d64f7448e86cf0445011e10785df0bc23c5c0ec8ded1586011c53b831b081e33a4531800700422b140d589bb024608fc55f891d0ce605aa11fc7b112ca30b45f291610402082c60e84771a7d083e0038ac503b237b456181ab00421ec44b68e231cad07660038021158a2fac0d585ed06b22acc0038ac51cf229dc207831b0fc63af401087b112c6322c4b28c2d17ca26ec2f085df041e03b40d9857120ba14543cc85230a42200c3ec891d065217ec40b81d9214d083e0d585ed06b22acc0038ac51cf229dc11f840f063600843d88963191625946168be5125e30641b1816b0476298c48e8abf040235c4843820e847f001c56280210f6226f44b2422d800e1ec456241ab800e1f3c71482b90e9e06ac286822b8876205a0d5c007158a0ae43a78ac30476298c35a831b0f9e362c3b18011081e4b6c12089f703560d741b287b5031e2b0439889bb0e0a11a2113cd9122a1085e18d8197826a0f42083c107060e09220c3c39b06d504a616a81b50a02004206bc28b050a04a40088e35032d011e20d81868043001c56280470042298a023c007044e2b141168227047e2afc10b8007158a08ac78b836506260f4c54c838b149a035c6fe8046847f001c56286ad000e2b141158f171c5908ae0038227158a08ac116ca8906e6061a115c007158a08b45618cc112ca2f9411f822b149908fe11380e1250508b61138007158a0d0455f8cef12ca34ec7488ac08457089c0038ac50716061a113ca77000e2b141bf8d46843f27541868344843b2754116420fa2c2001c56289bb22c60ca466d87db1e6a34fc1838309158213545618a8904160bdc92a81df800e2b1435781d99d22298a0b1c5e306fe30f43d884d319a9056e4b18c8b12d6391c8378e751d8645d2098cabf007e2b3a093c7b112c6300c781825082330c84a1041058c860cca058d26d0b1d029e55791b9152901e64bd8975117a2e7c3f585ea80e754a4263406d8e8e1e3202ed06f0e6e0a5a026c0431522013452d86b90f5901360218a9119de2a2c0708a6f18ea33045418a8f101e1d3c32280b8808b17442e68130808701cc022806d009a010c360804f1cf213ac542404580ba01b40268a5b0086291402280a7101a20445498a8f009e1adc2888a850b2214a403c80b1095a12ac231847f0abe280c89a858a816323ac49282550161029e03681050d82029a082c06d020a2a2c35e80a797b2029a082c06d151e041403c80a6820b0174036804d14b6010c5228a6f0a9a2a1454785110d6e26ac2378e2301e212e45448255152502c6078800680db01b43b480739ed601ca036c23900ba2a3c73c804f150a02c454980f115124cdc2e78105216e01b2082ca8f0b9e39e40588a93009e2a1402e818f03be1b4422c8d728163013c542805d009a010c40589df0e9e0edc816806d0f96077a02ec0a700ba2a3c0268a5b00861adc0588a6f10c604145458713193d041602e8105151e013452d86b70086291402286bd0c8a144408c85910a522f641ef924b218e203423f8a93095623ac492825506462f2c003411980ba2a3c05885110086291432286bd009a296c43186b7008a26ac11c874d044a151c2318475095a3d4447388ef11d613645f2889b124a43fc13082dd07ad02c61e9810480f30e9c0268a5b0d6e010c52289ab0b2243447338119151601e4549848d0e2621ec0589301000e34ec43f8a8c820b0174039c04d008632045418a8f14b629140278a85044e1af432280450a22404411f85cf0e62001c513852b07f5017602680430d82396c0278a8500da077c3268e192032060473c8073076e2f7411c8a87032a0b5c02e40738d8238640c090190c9a32d42c8819502b501b60278a850d8201340218e790e1219147e188c90b223ef42a380bb0a9e08a499d8c01265e13fc8138701009e2a1402680430e12164454382391cf2017420d8811024e2a4c3ea8a89266e173c1768ef480bb013452d804310c629bc52289ab15060edc3ec89df088a2a4a026c043148a1b14026823900ba2a3ca798a83009e071c5428dbb0b92173c003852b0faa03c472d806d016e3f0c1e483a502c609fc248406d8d8a0b1c326901904a6113c13f405d8ed2013454386c500ba2a2c389820f0d524964549887b1bce001c39880d50fa201ca02ec04f150a0e4c3b48043009a2a1c11c851100ba2a4c7b5806c81f70f24580832280db14445378a4513562a0c2da81c70c6a36ec7e7891f1256177c2f083ed03b220c4098405d8086291401f806524b22a249bd8a830b9e4692026c043148a0134549803f00ca4964544821d15062a3c0e3851126f6173c8d1404d8fc61b140218a45009a2a3ca798a83009e071c54285910a520174322818b15120414225405d809e02b4542404d8fc61b143b482c9014d010e053859700da010c3dc91df009a010c35e8a8b045629bc10f8a8314b601b44088a8f151a0354396404d80da08ac537821f150620445478043014e165c35e8a8b0e26017454986a50c9a1f4c0268239150e379c07d87310a2a14ac0b58b4d151212bc76c404d8fa601742cb8529270a26d4246825b009a161a115c0a70632029c03680430f72165c8ef421f8836010c10f86cb0d9a089e545820f151d087e03680430f72029c2cb8bd714b6010c54580c50d822a3a021c0a70b2e010c3e2406d814e)) (q (ReplayFast.packedGroup 6 0xe3a059c077000e205406a8bd91bd6173c0a940938636002435e84211c9a19147608077073a473c5fe81c321a203b401d8ab914c22adc20a8e7a810b001c0048085073a15e48e7824102d61db40818076810b002418d80930d8202143e98e190c9a390a042c00700ee02cc73c87d912fe388c4ba897b1162002404986c10afa030c29e833b010a016c4408b9f1ab6173c0aa8a970a3e0b120aac5cf02aa35ac52141558b9e096c0b8815514ca2ad4564851f000905562e7820103f6299c52088f302a9021600486c10afa0c6c294859102e607240ac879d1cb61d440428697218d05ce360800917ba10342058351019a00720acc6c1132e11e46108008812701dc0038009012614a43b681038b9e17cc1724093801239e440a8fb30186083c03b80b3000e37ac04980d5020608b2049c0b300120c6c3e98b230a52024a0a9c1590d6e05640b98a9d02a62a5a0b9d2250e0a15dc55b415994ce29840a9c6011e2102ce00487010d2a0002049c769000e00243d580930166098c03d40b39de23d52004c19304de01dc138814502a61f4c0048259009e0564771817314be001c18d8b230c9a02cc73c874719c61b04539869904363f2c5548cf70dea1c042b340b3809e2ab413f8a4900ee2a9452f8281016620cc487898b049a15b213fc6bd01660a020c9c26f00ee09c420d814502a61f4c0048259009e2a940ac8ee302e6297c003831b1646193413f8aad05ce1adc14082830d7a2aa438981930fb20efc4bd8bf9121a03b42b84283902a3e8a140c04f14be29cc0628aa90d7a114a13fc6c1203209ce23f8b6a84e3013c0a2800904de01dc0ac8ee3000e0cec78b83108013054c3e9804f063609c454a89ad07a600245914271883609bc03b815302e6013c52f89b3028a001c78b93391cf229cc1bd87db12ea26045cf8881106205c413881f527ca2ab47e58aa884df054c3e9804f028a05cc14a8f1703ee2ab43ed8981106209bc138c04f092a4e82137c1451e2e1f6c0278aa5028a054c3e981f7155a3c5c48a800683ef103c0e74153809e051418d81530f9e103c78b81f704de073c556426f81d60514771804f0f9e2aac00384db12ea22042d48151044209c44fb41f7809e0a5454a8aab02e6297c0a2800701fe2ab406a84db12fa391c9094153828a054c0fb8077009e3c5c99c804f092a36f452441f780ee013c5558145152a0e7478b93391e22473c5564153828a05cc027807702b23b8c5558a5f1366001c78b826f02a600146e54153809e0cec1628a9512ea421410840058fb60dec4ba8cc7173e220439e80050b52169c0b8827302a612d40fb8332827f020403f813e84e305148d442598a7642ea0b9c3a1063605cc12c86cd1cf22fbc3278ec084b3013c61883a123b2103ca994173809e051400383a106361eac78b87db12f6243412c81df081e05cc1ae8ea5154909663f194cd009e30c43658259102909860df83ed084d096e01180250661092600d852d1c7e11542ac8fd50ac108b606a87ab03be3d54a288d6101aa030ca2841038206262a107c6a50f820e8449c41df80ee2b6a0a1c4b509621a32023c7372941001e0038ac51ed62a6473c8a772372001c5628f6b153239e453b837f041e2b040a18abf1d922b0c3e980470fc6204c4dd85df03d62a2411681df12ca305c5f281770fb245841f58701092e3fc4398864d1d22089e00786f51b2e051a107ce7914ee3dac54c8007158a011c4dd81ff86fe46e43d88f350bc2177c4b18c170e222e7c0bb825d24560fac10741439cf229dc11380211ed62a640038ac5008e1f4c32381ff15da2a2483681eb028507fe32387d31cf229dc1138021008e1f8c0038f6b10262b1454c837f13761cc40a78ac303fe2bb460b906d02ed053e39086470dee1bd46cb92f2813f19545a1408d813e053a023c047011908fe3ca865d0d090086010816a83ff001c6608ac483af192457840479ed62a640038ac506fe089c29e81d723723cd42f085df000e2b147b58a9906fe1ec44b28c2d0e02305c5608ebd158e26ec02387590a5e003c54484af060e01d40ff808f05360f8c1f2827504ba0acc4018297128a17b448b88170a0e2acc3b484830e8213b2111c30b0605075e56386d11ed62a640038ac506fe011c54481d71586088c8538f3484471aec1114227800e2b147b58a991e2e46e2111c6451ed62a640038ac506fe1ec479a89650e0230b417a41d7800e075c562420f841e17f414b420f92ca258c5f28b9f03f21f9a0ecc6f51b2e1e32016c7cf101e00b448b875724b500b6407925f0059033624782f88043001c56280210f6225945f287d9019a2b04294801b0e02429c3828ac30d761c520ebc7051e6906be1f887d883574ef40d7801782fe005a066c655003603343e5875903564b6c006805903d20a2414185490d364f3c48b8cf70c2214bc7a7872e83570f8c0668759035633dc5a641ab819a011c54487590caa001c56285490d32089411a86a514c60ddc3da896316120d14183808c819b195400d8007158a2b1c06683e300421ec44b18b9f0fd6436c12940cd958e06ac5448007158a26ec01087b112ca258c5f28b9f1daa523c79287310e8e17f43f48ac30fb21f6c1f787190e3603320d5c7d3063a306476a828d044d061e0d781d6808f001c18d840f03b233a46f6820f1e2e011c526839b2082) (ReplayFast.packedGroup 6 0x3dac54a8021155605140038009008601843858033106e01da019c0391ed62a540198a5f028a002402187cf023e073c40580ff0bda0f8c47b8ee3154a24245244061807200cc52f86a51ed62a540a280070012010c3d58aa90c8a3c5c3ed8975173e0cdc0ef874f13be202c04440398012010c73c8a730d4a3dac54a802115562ab478c897b116201d40fa86a91552191421f40339b96091c7b58a9500422aac0048043064a00cc38593e5235e01d2019cf6b152a0024021830706de1a940108aab136605143d58aa90c8a00cc0ef87cf1e2e1f6c701897d130207d40fe82571c8e20c433f8cfb0856109438081c507c60f940e780d5155a0de43be403387d206448fe849b221e00ca010c021009e30c401c40598c9a1f4c145800f19b22caa01cc021028a013c78b87db130220c4039805900c203fc3e980090c9a0b3403287591c722cbc01c804b0b2a0eb43fc8175029501ce010804f00b2018454a81451e2e00240218a73060e0d9c70181f500ca1d649f28af7155101860278021152a26cc0a280071e2e00240218ee3027a2a9473c8a73060e1f6c1b3950d12f625d470188bd109a22048fd81db0b52169c04e834f05c501660278021005f2a540a28f170012010c03b93391bc10086017806102d64ef429581510356008428a807300b204f473c80b3183601dc08180f70ce1040e3808d8881ef01dc09e8731095e16ac4558fc681674ef40bf810280c31f4c85c80610166057c0b485e90fa642e403080b3015e2b7423c8560816701843e983c71e9901863e98059005e02d47a6831500c21b9c37282af005202cc23a8b470e5d02ce059856080c31f4c0178059016a3d3485c810d026a03dc030856081ef03dc731406180c217a209ac7d3217200bc02c80b500c204347a683151cbe165c9fd86530fa61bf45ae84510ab101860308b12821b0624086412fa37e0d24a8b8a96821b00bc02c80b5021a114482c410d8fa600bc02c80b51e9a194c6ff4035806a00ea039c059005e1f4c004852921723ffc039810d02be02d2086c5290b22280c329847508a2113c39a93990b16161c29b8533021a140431140b58fa602d2039c0731cc502d619186ef04a501ce7ff87d30a5242e42c8802f050a01cc2ac8ea9016a03de3d2832308a24e22039c02f1ffe0a143e9807322ee0c8c58985e880e700bc29482850fa642e41e380730bd1016602c83c5005e3b543e9864d1c7d00d607b80351485018614582850fa603c47e48061002213e48c9844d079e4a4202cc02f1daa1f4c02c80730f4a526c19140738fa63d340b489c880b300bc76a87d300b201cc05acf4d015e0f42039c07300b200bc76a816b0fa61e9418a83230dfe1144059c5590b2e062472f407380b200bc0c68e63055e3b543e986f71cf23dac3d28653015e22b202cc073031a0162039c02f1daa05ac3e985611b7e0f0a02cc02f1daa05ac3e98e6300b2094c67189f30bd2158202cc02f0fa63b540b586470bd20f0c2b0402f87821f4c059802f051a11947b5802f0e021f4c85c8529051a195400d8e7901660f8ca62807326521d7c02c8b7d2a0601940974073827a01ca017c7d3005e0ef47a6402f82d600ba059cf6b0fa614ac078803f0012480405985c5098200ba059c7d30a560184a0a802f8c9a094a004c31b001200bc3ea852b01663d3439240b3805e1f54004831b01660e5c1ce83a3016a3c3c09a917700c2506a09ac02f06361f54004852b0f5204ec059839d07460e5c05a8f0f090e05041b181ed035902d60598397005e04ec1d1831b0faa002429587a9007e01dc07883e30816004405a816102fa121c0758135049211e48dd40b5807e01dc1dc91930b9203ac05a413b805e0c6c3ea80090a5635e2059c31b005e1f54004852b0f5202cc5ee8fe724d21a24004802f01e24e047e0840b24c102ce004802f06361f5429587a90c8a00bc075831b0faa002429587a9007e01dc07886510c9e05a405983e3081600748c981358b9202d684c821081670c6c9d989f680e74cc403b402f863600bc3e7840f01660e84667888506ba01cc042c13513ed01ce003802f0f9e0a54207831b01660e841ae80ed001222147a6808527ba016c2e787db12f601cc4bf40b3801202d40b580b3005e103c14a87cf063643740c6811922ba2fe48ab89e305962c8c4fb40b5816600bc14a90dd016a04660c683e0816b00bc207831b22ba030c5fc40b3805e103c14a87cf063602cc05a8231277a0a342c0817f1b222fe4081d4c5034902d6004802f063602cc0b58f4a816700bc3e7840f00120c6c0598e3f020602d408a845524d102d60b58119016a050422a813a82331f3c4f1917713ee3b1c0f74103805e1f3c004831b1c7e05ac207829517f20d741d18f0f03923aa42b087bb08aa38a44018d3924a1030e0f4813513c502ce01787cf03ee03540038295081e002418d8c190ca209046ac834b0a1a457479d8deb1eae0d941d18217045e09ec0f187b927d619fc0008d271bb625f4469893d1cb22d2c4af40938caa0462042c52906361f4c7a690b9022901ce4868e231372415a017c00700ee002418d80850d7a19142be84211d82393404980b31cf201cc02d874d0482151c23a838f0e022d4c06d815f017e173c07687dd12f625fc4868e23005e415a039c31b00121af42108e4d0c8a01cc76083a91ffe)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd401f947909f2427201ac0331f1204ca019c009007e001c55d851f067a3e242d340198e4222da00bc40f0636005c0258017007e1f3c2078217050e0b2c18d9235002e00fc3e7840f042e0b3c021401786361f3c2078019007e021400b81f104f6030c019804f006a1cc415c8917279e3d5a027c31b007e103c00c87cf010a030c2868365006600de0008f34806b002456986dd15990066207831b06c608ec01980190e52461c6f684888033002418d840f06ba0d941b180330f9e00fc00380190f5207b44fb868b0c9e1a4c69c80af05723ab427980351952268401093432616013c6f28036809f00245698acd14d629fc26d8af927c500d66f68b6e80330c6c20787cf183227dc936816b017a4db4004840f18320c6c1ae8365006600fc02f8019030e0ae43a789a11e2e2e340348b44806700d4019804f0636103c1ae83630d1e490c21d8020809f002418d840f00660d8c027803506ba30641218011030e08ac117404f8ec619142dc82b8806b103c019804f183200d2027c0330636103c025c24306c5010e38b82b8806b1f3c3a786150d760ae427e922f1d5900ce207831b0f9e00fc0cb8033081e0c6c3e7803f006a0b3c15c8717022a160c3248aec8073002495f8ad2806b27dc147805f22ad00ce207831b0f9e00fc00b82870065005e6c880168067002418d803f081e030c2868033057208bc01a811700221d541154035863600fc20780c30a1a0d940e980ed006a1ec44b2896317ca322c7b880ed007e26e40034035801200fc00389cb15a62aec7c4833d0a3e3e4c485890d1156376c2d485a70e221b5c46e8ed30152050a019c009063600fc20780c30a1a0d9407680070bda06cc48b811b07360e540198abb1f121f6c4bd890d1f2500ce01f80070f62258c6458f93152e29d47cd91b8802f005c1e8402f8dee035c37a402180122cda006c009102e003200ec03f000d004e0ea827c80130024010800100121c0473c8013005e191435e80910cfe11d421882ab04363dac38a81191d510026010801d0066001c00480d5006a1f3c2178076806b3dac00e86bd005e39e400981cb0a5214b40b587150066002401093ea806739e4009802f0faa14ac0e540098072004c017801d00961af43228e7900123dac02783ab08ea0c8c01985290b2235e49258709218e126464c8623035232fca8a4033805e007435e80131cf200247b5804f075611d401c804b0c8a1d342d88225048a2b7c38a8b550f063f0c2488081024200cc0c28cbe806703ac03087d8803b002400e80390d82004c01780210066001c3ea852b01e2356401a805300862f7430f805b02d2236a02dc02f0012007401c8033000e03c401080130d8214ac3ea8d59006a014c0218bdd0c3e03ac79c8e5b1cf2193c114869b068608942e480610fad010e004802f002639e400e8035009e14ac021803900ee1b0401087bb00b625e411480eb0ab217240e880ab1b0a25ec52e8a9d14e21ac473e93e280b7002400980351cf20edc017804f0f7614ac3ea8d59064616242b48bca80a71f5404184ff0f4a193c0b48ea2809f105c0de4035805e03c472d87d50a56356436080130012204401a8791290613c462740358872473a019c035003a173c3eb897b007201dc36080330836013a019ce79002600bc010800900860edc26580ab17ba0c1c0198108807337b401c404f804200742e787d712fe388c36085f3085e1cc4027881104aa369428182fa809f00240218e79003a10bc2f980350b9e1b04009802f00420edc2658a9d17ba0c1c3148108806b008473c801d0b9e1f5c4ba8b9f12f639f42d086c1002600bc00480430b2e0fe471b807705a602ac19b8a5d14e21ac49f1401d8042035473c80130fb225ec4be8e7d1c8e24e469a93df14fa1dac56540139cf21b140178d610042004c20d83b129e649645ee91df00ee01241ec801d0c8a1b8c15680350faa2f2c07d80f4806b008407580d50fce261c5f28007006a2adc55c8f9b105500d600480350085007601780130d8a0ec45ee800924b201dc01080eb29e603543f3898717ca477c20d8d61008602dc1088007006a3e6a009c013009e00bc3628bd90b2214a40048815015a1914602818b1332281c00e847507921d740298235041a49f4962405381b6044a027c02f0d8a004c5ec85291ac200242da8021008600fc0038039009e00043ec897b12fe22c471180531266164429486e10abd014e2e7912a8027008400980b700a5004e0178d610012010c02d85b500ca00e403b807308ce002401c807700b600bc6b0802100861eac1839077002626249ed862b0fcd004e45e890d025e089496280131cb611fc0788f1f000d01ce53a8a970a1e292a032c02f0d8a016c1ec8d610042002402186e300e6019403b4073805e00843e783c927d60242032c645009216d49908989117a119c183812f044a4b147bb89a505521caa029c02f1ac20084004804300021f644bf8e2312f6016c029800714e21a4453a85f71485014e183890d000e173c029905700672434019406192f622f400485b5008601dc03c812f060e1f82027c6450d8a00bc01088150f9e0f24a8f40338a3e3fe4426863b14a100be0278f6b00422aac0a28007006600bc01c80d512c22ab201cc7cf0d821d3c08f880b26ee4994073914b13be1e4427e82690d4100be7b5802e8067) (ReplayFast.packedGroup 6 0xc1838077006a005c0ef40038bb6034c091808502f601dc187800301a21204646417b8bb601e400b81df1b8e33e439e804282af018403c80851da20fc487482f6828701e4388804f0f320214184830b002e05f40ef85cf0be6055c0a185a7115621dc490898712fe1f9c6a081f882af1e64180897501d6220436a40cf864a020404287e9245630343f581c903961cfc0de85f3041621c41cc8113019e055c0bd88d283971fa439f922b181a0a5a089c081010a1fa460687310e7e06f408941c9a45611743f441c38a7a013c07c80ed195906460ca8191002107060298077021236c20dfc31b15da1944327816913ee1c5c0cc40b38cae02ca0dec1c5037e0942089c4270147014c1b280a3013a044c04441bb834a1bf20dcc6b30d7229a2058c1e10ec60d64247932306a602c20dac35922b2202470383cb002106ce03c870500e506b67b5805301d206b45f1801c835b1ec402941ab8b32007202ec05d006106a600c8138819b1b0c11d80cc82e317bc0b840d38bc2034a092c5f9024900be04f802e82b31d8c0ac4153874a054a02fc05f0371069e2d084c6834b168426140078b8a001a0cfc5bd000d06662e0800682d305a400341978bce001a0aec15d000d05860b0800682cf059c00341958c26001a0c9c4bf000d064630780068317130400341899ed2001a0c3c531000d0616295800682fb1f5400341758fa2001a0b9c64f0036123471341718b960c7a041c08322fd05be1be81ba816f1f2c05b402f8fa600ba0b2c6c90eb905660418206818f008c06340a181ba02820aac6b302c900f606e803c82a734845f84151804e14120a6c0250409052e1908232828b14a41ec41418fa6338a08fc39f023d027e3e9809e827b1d3c464413b96f2021209ac7cf104d03c600c80f08267191459c412f90d2014a094ca2b0101043698c80888217396c08940e99f2204241b2803f06fe0e14523823b021a2a7c6608963173e322c08f816f01d2143455140e9823e2a5c11d86ed153a03a4076810b22a24a7c2ba410d82123e4401f837f04760e1452383650226396c2068942812b3a5404a810c824316fc003403f825229d4090803e82533e44084836514e20e2c521811f821e0c5c936823b200a0d843d280dd091a471c094858e807f29c47c881090aca3e5c08f803f12c633bc6608a7914fa396c690403f8aca3e440848365173e322c01f857101da03a201fcf9102120d94348803f274a46b43f541219f2208ec084411f82120dfc1c58a4302160d941b0840d0211046e2e3800682271b0c11d8355258a316c22d87a517dd0436087839f06bd029e3d286510486193c08a83628013002405341098012256a081c009067903fe00481a681f700242b140f98012167a07bc0090cf5039600480e481eb002485f40f1801218b2075c0091b85039e0048ae081af00245a240d580122462061c0090ce902f600482ee816f002415940b380122282057c009281902b6004931c815700249c840a9801203e2051c00915c9025e0048096813b0024885409180124202045c009077502260048a6a810b00244e5408180122a8203cc00915a501de0048a9080e7002456b40718012204a034c009102d0196004859c80c3002455d405b80122aba029c00914fd013e0048a54809b0024566402980122abc2ed801903be013c2f685f3000e00a4398874b1872542a014c0190836013402781df0be6001c2f685311cf2014c3e88655013e338c0148fc480a743cc6808118809f002455785db0032077c3688769009e48ac3f388fb00a6016603889450e85014e6dc9042809f00246d48aae809b0024557801903be2aec19e8034808748ac47d8278806b145c2ed87db1b7625ec4ba81c7037e24044868b9f180615142b8908718ce23ec267401980321d243e5803f013e003c01a8b2f122e437c02182b91bbe152201ac009003214bc257803f006a00643a4864d0a5e00fc003804b0d4a067a025c1950d3100663a487cb007e0064597808b0f0e010e32680528033193400c870100861d243e5803f000e0884025869919b211fc5a6804d22823ab440481b30bda013c18d92b106b9013e20d804f19a63c745438ddb18bd013e0048f171f3605ac28f856d046e21444ad8c6e809b1d2401f822100961a6423f80190e02010c00384fd0572173c20d87d712f6243460b8ae70d0e08e40268a3a80971d243e586c30f0e490c4009265100606d427c8b4d209100660048eaf02da1c0402180190e9200fc00386d10ed22b3477a8f8912f625d44bf8981116224344408e231062013c025863d00b22aec19e80330b52028c7f688f480b3002400c8acd0ed21d240218eaf007e3e2400387011dea25ec45889811062013c02586390f962cbc045878700a701646028010809f00240b6803f000e147c55d805300122a4429285270a321e644e5841b1cf229fc4ad814d00ea12a40fd8203038e10640cc404b801200fc3808f891d5e1d24683804f0096014e15c81c1122d013e0048701007e3e246838305000e3bd44ba88810e920cf42d48151009e103c92189e30f0e1ba4004833d157600fc00382730d31013e0048701007e3e24683804b89762a42021c0090086127c5504043807e127c5b3801917562a6a00cc019077e1d2439087cb013e191c02190c50d061b2473c901a80871f2c3a487210c8e)) (q (ReplayFast.packedGroup 6 0x29cc5548cef12ca2f9460b89b3017a00645588c3100122a543ec85cf0cc614e43808a8507c6037c9de81890ed9012605c836501d202cc0638a79015e06d4024823b0216100c4a140c78bb62eaa05cc10126362faa028c6c30e9e203c05c82fd0f3a520c3c884f31001009e3d88965175230b45f2916100a224bc01380c680a31e5c02841018bb64702063c1010f6101463ca863f0c7a014406341bf9b8205e4330415182c23abc06f410192ca3a843d6896517ca45844978be708e6082c1d78c33061605440808334837b26cc7488c31150a198c54a41278f62258c6458b9f0c16049a0dac2fd0d8632ca0d3c195204506860c3819102bd046e0c5811a82bf057c0cc8167002105a6539851714e9051e0a3832882030c9c34240c7818e0cb432c823e81f317c40b4403d807a187a07bca711f2e40d206ac05300b61e640ef804d0102021405580b301ee1fac4c4898d131e39f448088b11c4620c40d091c301aa4034335820b03f60eba07bc0770156016c28b80610a3a1e6428a804d03be02042f685fd0bfe03e409180d501ee07ec335892d173e2c241ba818081ef147428b851b010a0f3407b885d039604044c488bd039903e602d81c301f221940768b0919f903be08f80ef0111068681785dc804f009c01180252502269a09dc13b134d060605587e8828f05cc12f410f8d86051a045d2891c3a090460c835b021e022a009cd4d221e1ccc73a81a10025056635f8115028a0f2206ec159034e0ea2025c6470eb21bdc297804b22421afc2a4829f0302075c06e8e4a836313dc97541738612088a022c04f038e02140b981c7008a440a0cfc2f3290505ee0e290ea80830c6c0204143835a0d94059837b012e143206fc14302ce1d2a032c16102de15842ac80df00c9004e0098b4a82e7141c2f8863482df001c80e8198809714bc3ac804a82db068495941698bea0a5a0afc193033d055e2e98b20828705840a18edb02d1050e0ba818b0ca61bd20a0d24115f234aa099c6511ca904563228e2e821b1f3c14587610ded032e39d80ca817719343ad80ba8213050473140e18fce0a8c31740db8eca0e92005ccc11736002a069c103266102ee0c986f481673dac08440b182c2001a057c32507060432054c6450d7606c2016c3ef04f1001628f802d00c1000e059804d0c8a000c0ef8701000a06cc35d9027027a1d3c30a8fbd01761e341328c00808302c40da4005816601340d986450d7652c49b24003836602cc02686bb0c8a01e40018005008202a402d80af0a2a14640be80bf0411033e7ae811a817f05cc4c28195036102be02686bb0e02016c2ed8c3f0bb619141ab40a980b601840818517015223f448f85db1aaa3ea431787e709261b4c6be40a9973e212c36987e6808301040d9409184761d9a020cf6b01660134380813300a61afc3228005010a02040488041132a01dc34d8099844a068a020c2d901020134099805300b61f8c3988e5b0ea20264055810900810266040823b063602bc70e894306c60184081804f01da44b2048c7010166013435f87e301220264038879281331d4428940918d7e1f8c038878a800b3dac00240138576004a021c5291fe50016059804d0fc6000c03c80850e0206cc388870f00e200142e485e10416024404c804300a50266040837d013202a41944099838e22d46168e2311a6420c0b78f4307d609e2048c04d009e1f8c03886450d76409c33e84f508ea0a9420f8e6304ca037c34e8f76800b01e43878711036602cc026853d0006021438080050122014c3ed897b116202fc04486c90c8a409c0b2867d03ea08340b68475065e0264861825e817f027470180a983ea409a048c7e300e2010a002c0790e1e1c440018e790009010e0998042800b02040e3808500a60df46dd812b18ee17fc2fe83eb01920942001c0b3009a000c7b58005037a1c0403881b30087409c35d817a80070244029830700ee02cc0268043000619140a185cf012b0614576409180f23dac001804f037a077c002870f011202440298081070e071c04284350fb604ac4bd897513020fb46b48b9f106221b421582e1052d02460278081038e093a021c003009e3dac02d8e7900a6539c04040058006013c7b5808101660134380800500b6539c0998052800b39e4059804d03663dac12380810006013c3cc830500f21c04029830706120c2c1be8077204e083410a83e102d61c3c3888705009e071c042816d07e209d417b88a90886150406d815f11aa02fc48680ed022a018408185708007033c00b80cf067602cc026800300b6048c7b580810f320c1403c808503be0244021852919120e447fb84fd00a6191404a87a9011205f42e780048087018409180cf0676000c02d81df012202cc0268f6b01021e6403c80850e0201c40d987110e1e034c105804312ea02a4029830906161f6c0ab85c90b9e24340c2817d131252240df40a981c219a410987db02d639c42e48679015105ee10c841e819f01dc183817a800706f40ef80031ed602043cc80b300f2021438081b30e221c3c2ed81c906120c2c3ed897b12ea25fc4808b9f1c46177491580cf20860fac1c641c980e2013402981330c8a1aeca588c050a2653b20dec0d102f739e402940d1860e005c03b4043973e300c0214003820601847b5808100f20214388870f01a60fc413b825f10b2) (ReplayFast.packedGroup 6 0x3d406882111a0e25ec4c085270a4a20c4002802b010246c47018201040607ec20c82f7002500ae3588050800b39f400e85cf0032000c02980d11a0e149429380790ed2021429e80490cce4f8c0024013914e214c009400583f6106417b88a710a6001404091b1002705ec2a040058032000c029801d0b9e03440028d06800f00040268f6b000e009c073808103be014c0398b03130220c4130897f1c4625d45cf80c501121c4c87881f50026040c63387eb0fce01dc1f1873100f6025c18d814b1e8a19343e981370d460d8c0b5839f19a245dc8a780450232057a009c1df0e2643c40fd8b0312f601244ba8b9f1dd62604418826112fe388c4be893d1c8e39f40628089010a14a400980791a6a1ce4149888d043a068c03b811f008a0332003cf6b00e2000405d8027000201340ef8f6b00e2026435280810056040c0308c670fd61f9c03b83e30e62029c3ec8975000e02e418d86a518b608ec1aa81330f3a193c09b83630142384a003c7e70e621fac1f187690da21934a478d75014a001a015c08103be48ac03880530aca029c3ec897b130222c445e8831007a00ac2f985fd0d6202240368077015607040c08307011a3d0c1ba402b805602e63588088807b1a940428e190d62089404b81a300ed001e0b587d30636054445691771cc606340af80070316064c01e40999ed601c40008053009a026405c80bb930e2f9407f87d900f21c0400740b980c2040c038808103be33e462b873107c602ac18d80a712e61f64044809712f60d541b1890d08fe3812053c701001e000a04ccf6b00e200040ef80530132261c0534099809a2f9407f809900f1029e0008f6b00e202040ef8053009a0264001807901ea25cc3ec940901122604418802b0be601b40a080ab022500ae3618c670fd61f9c03b83e30e6226541aa8133132e1e74053802a81330204042800f0e0225cc04486c31d22386404c8076801f1f4c3a3864d001e1bd40638d97021d02962e7851f014900b679281f90fce1fa42fe802c814b220422c819b0b5101ae3d78ff11b9225942d1939e801717cc05c40018016039c0008bb90351002e0d580018002002c7648ace806f00dc08e8778806f09d44a28f27094e3bec3a2400b800201ac005803701861ebc4b2896b12c62f947238b9f21fe3b4407985110f0a02ec3ec400b8ed232a40528977001502963b480a515d502ee380871929f2063c05d40cd82ea368a05dc17d019901ae00085cf0be6055201bc0010ed2039c729401f8e3217546e44001805e000456c8acf19de25944978be5185a3b4400f80f120e1007e56791610d5a273c536820123d649540a3400180d63dac013801f030a00dc4e38a9f01ce1ebc6e08c170b9207ac79a8177151e1c0400083e302fa08ec18d80bb001e0d8c0d08f5702bd033605d8436806f01ac7b5801f0d8601c40be80370c9a1d1c8de80c79e661e22036c6c3047601b472d80cd033e0042036c31b02ce045c0ca840d250e06da035cf6b003e01b40358aca817b0fa4083406d9ed6007c017806d1272271c5348a9f0f5e05f41008e9712ca25ac4b18dc10e02000438f871d17ca30b444b8b9f19161724a03800f22c60ca415e825f03420cd40b9849721b22ae2036cf6b003e01ae038806b0e02000432681750e8e089a033c6f713f61e2c16182fe805734e486f401f805e007c0158a9b0b9e46e2015c067003e2b2c3618acf05fa17cc05c87b0803f019c00f8ad901e200ac838401f803e019c4b28963182e2f945cf8c8b00da02f436180710fb204e4380864d0e8e3d4c3c440bda2c20c044e38a9f0fb205dc3038d270e021c741f183eb2786003c12e829704760c6c26c860506c600443f3811709d23c7c55c406d805e25945f29161060225b4711896316122e7c033806d138e27442e785f324822a3c47d825d2246410c14b406d85fa1b0c4b28be50fb21c040008db300d902e64b68e2312c62e7c4b28be51dea173c38080e080b3322c5cf851f00b205b491b406b80d6486a033c06b0b3100be53c8ec90172091c0338a8114f2031c7b587e10d5a29c4013818514fa29bc53c89a70f5e25944b192c1125e2f945cf8b0922c2319c3f48c0d0bda1cc405e8dc9043e17240be819902c200bc268814d0ccd031e53c85cf238102e653c8a59228a25945f28b0314f229648a28963173e25945f2806714de2a044d38a7d01723dac53887e122c2319c3f48c0d258217b405e87d8805f18e40888eaf005d02f63988027030a0004385871d0c9a05d4105893f0e860ac4084819702bd02e653c8a590d5e1662033ca790d5a1ebc4b28be50b321f6401381850eda000202ccb9f005211747aa402999162e7c28f92371eaa182c8fc82c100b1009e013804d005201cc033805a815f03d4068884a8093080c8b340278052009c5398aa9155a3b3ca00402780523dac0138a7901d22b2c02481310ba6387a024cacb0d662a6c4df8dc10f5e178c2e9896512c6305c5f28b9f02ee198c09c90ff093a2a2c3b68609030e2ad2013c0291ed6012407380e9004d0126014812f14fa1c4c77940298092016c0298f6b010200a400180f5015e00740688156815f0124040805300b6176c3ed897b120249140278e7d005203d403c8003009a035c2a1803501de035201ac1df020600d4030405180a20222024c049015e30c407440af8092))) (q (q (ReplayFast.packedGroup 6 0x2a5a012cf6b01d205f418d8001030e35e200fcf6b01d2000c3d78965153e2f9487f896319162c244b58e4700b206fc4d7800100be007c02a820b04ba251c0158a83025200f45518063152e147c012803714ba00c454e870500b900c600087af12c6322c584896b1c8e1b4402587010062056c793874480c73dac0018a9f00422ec2015c0031ed62a7c07487af12ca2f9487f8059037e26bc02f801f04ba00044b18c8b173e00ac00387951546018c54b8f550c16032a031cf6b01d2000c3d7896500022a7c5f2801b1761017e7b580e90002000c3d78965153e2f944b18b09173e26bc00e803515462a0c016d28f224600b202cc0031ed62a7c3598f6b01d21e5c1838a830056493c54a402b9ed61ebc4b18b9f0002001c01a8aa300561db4753805182d61804a47402b80063dac54f903b153a1c1403540219ed6000c034802a802b3dac00180208013002455640078636005c3e7840f003a3d3400a816b04624ef43af817f034a001a024ceeb170a182414b404780062f943ec801b03650116775802c80671afc0a2803302fa1b8c2624041a51a049a01ec3070f5e06fc4b2896317ca30b45cf8b0921fe008c9479123004d00de00e851f0f9e1f8c12386bf02b205143808b05006e110c27181dc806b05f432280948067061c56e818b075100b687f8ed1005303cc14b941f04b9009e5d0801f04a1009630180fd1f25008e0118025191e26aa00dc31b0a52393200cd0ff0ae64ab412e4015906a005a003c05f1cc5000e00380b31ed603a404080a300a60dec1be87470e9e396c0448097009e000c0ef8943023e0f8c0694007800e007400280150e9e185423f801900fa018200cc0070032005400181ad01a23dac00e8027024600140038565027a08943a786150d7600547b580810032000c03c81ad01a2021400e87d92362173c4bd8e03117a07d40148077003617641a4805b033a026c8738157206e041442e40298c8a0d647fb8148804f013c04080850fb246c42e781c712fe26040648e030256388c418842b19fe0ad404386310a160dc200dc005000e1d3c30a86bb0932265c294859300c601fc06d8caf030603640564015800e374c00e40138c8a108459a87a905d63fa2008c7b123723cd44b185d7005201641f8400b956200262e991b8800f001c0ef800b0be6173c0298085000a1aec32286571ed6020403887db01d625ec4c08731116220c405e800900ed002e00381df00a6021400286570016016c2ed8f6b01021f6c4bd8981116220c405e80770022003e01a805a8017001c0ef8053010a001435d8645030a3dac040817d04ce01dc05583070c4207d48128c9b00662d52004cd211aea1c1c30a40079ba63dac005801300161ec40038f6b00e2001435d864502fa003c01e896517ca1f6438080150012176c9da89b303fe2a52004d1b90012049454b40158e8e019a007c963173e01c435d8645180a0044041918b001e1cc43f087e8801f04ec4b28be5182e1f64380800f008200540ff8a828023061c35d8645008e02a40ca801a8017001c00286bb0c8a06140138011150229b475e86b915da2a4c762800b00dd00460028007004e06147b5864500221ec44b28963182e2f945cf817d15da04ec07b804103fe01140168a82802306140028051000f3dac0038011002746340248a808023001c7b580050d7619140098011007b29cc538841d14e90046002806d0f6225945f28c17241606f2003c0050c8a06140b2800701e23cd438080330229001e002864502ca065c0c28f6b000e1ec44b18b9f007a0192003c0050c8a05940cb81850d7630144cc8191002205740cc812102ea3a747b38c9b04da001a037c1f516a9006e0be8167027e006c067401393320644009406582fa0192036c7b112c6322c5cf896517ca1f6c2ed93b5110e26cc70085f918ae1cc40fc8615033a3c02028c17d0d76191405f83231af1009e14e829f2049004e0be8c05030e00440b38f410331002e35d86451d7a065c01980650026009a003c7b1000a1aec322800b032e001c0be8161016201940cc8d3d034d001e35d86450e8e001a024d1b91545011e0a8817d19a23d040d040459da206ba00ac96512c62f945cf8ed1002900f6038803d02d6436ca47404194f64f4c29c8a9c807b1f4c0a787310fce1fa42f685f307c6054408d80b4802b43dc00a802d0415001e3908006806705840be819702dd009e3d88965185a2f9433e86810e022d4c0fa8ef5032e323c06080fa802714a42c980e314065352003c17503b1001600280e700020134003801d000a01cc11e897f1c4625f4723897b12ea1c4c2e78053010a009c29e80130102459c0fd803300f2034405780472362149c29282f70666214c07c817b0a2218ca019c06900e6007411e897f1c46173c01581031b3500ae62281352282079c05b401380020134029800500e61c4c003801d047a25ec024897d1c8e39f44ba80850836004c03c80af224a37cc293852503f60bdc4518d351a661cdc1744013800201340298007000a01cc00e823d12ea220432687590f96004c698803280271f2c368841b009a01cc389801d047a25ec02487e3008201dc1838d13047a25f472387131a6634d415b897b117a39f417488a31112231c49f821d0e8a0d1403783f4800b0004003801d0b9e014c0268085004e14f43b480190006) (ReplayFast.packedGroup 5 0x269c00687e12582473421492290051003600087af12ca2f940068a73243a1ebc000800914b225ac723800b030e1db2006c7af12d6391c000800914b2002c0d6801b005d002e001800114fa3dac53881ad1bee419c7074009800206b45408f6b0f5e258c5cf896517ca00bc0048a7501ee000c7b5800114fa06b4540860914e2269c69087310fd243fc7aa803514e615cc24e40098002000c7b581ad005e1afc53e8a8114e21ebc4b18b9f1dd625bc418896517ca269c01587e10fd24b048e68731074a054c09990df031e00a2003c31b1a4208ec5778eb708fe015a000c003001a0004008800700122db2000c001000f1acc003801d1ed603a42cc400780220082000c01100163dac0748001000e003400189c715b22a3c55c801d060e147c3d891b91e6a25944b1808f0baa175c3808be5185a23745848c8b004a01d433781db15a219040ee4011802e1acc00b8007001a3dac07487af12ca258c4b78be5185a2e7c41880230059002e7b580e90002001c294800b003e0044010c00301c9007e01080dd1609004600580110d66005e3f18007001a3dac0748003138e4f0c80f817680231f8c003800d1ed603a400187af004e305c4e393c302ed002e2948f6b01d20004001817d006635e40dc83050646370433084750b92030402180fa800f003400f80070022002c00ac40f002e1d6400a4007803e3dac07480010006004418d80071e6a1c049a687d30eda3d340b5867105420692012c7cb0095004600f80110d66009a008c025003e00347b580e90006271c0088ab8804f00347b580e90f5e37044b2896312de175c5f28c2d173e20c487f825b025a3bac01340259ed603a40008003004a06e4015cd2115de3adc70e40259ed603a42cc801f80060074015803d003e1bac536401f9ed603a400f8025007a1ec460b89630056003401886b5006e29844d1816318fe4a34252403d82fa0c6c01586a5004a00740068f6b01d2000432280031a4208ec5778eb706c604dc8dc83d10b9228cc048914f0de2048201bc02b004a007c01886b51ed603a40008aa514be34843988e00806300340018aad083a2ae2015c01f004a007400180e5003a3dac07487af12ca2f94006802b185a096c4b7883112c62e7c016c12d008900ae0018ad9155a108c55c401f9ed603a401a8000801b3dac0018a9f0d66000c7b58a9f01d2000432287af12ca2f9400f802b150600b4819803d0fbe20ac5518701153a14bc0868759001a027c0d89140805b3dac0158a8301d2000c3d7896517ca2a7c4d7896316122e7c00e802d154500ae7b580e90f5e25945f2801f152a48747b5801f152a007455180250846)) (q (ReplayFast.packedGroup 4 0x13ec0bb88b1117a041c8fd88d311a22f945cf87d90fb643fc3048eeb0019002e00287e300123dac0008081000e002c007831b0fa6191401a80130f523d34725816b01260a340f986770375001e322800100c2000c0398f6b0102021435f8c5b0e62004402d8517000e242c4868be51312006402440118002191435f8c5b0e620c6c11d8aef1d6e0d8c0768061007600d2004c7e31ed600040408053010a002400d807701560c1c0d181770c420894458824b0112004432b92c5017a1cc40f2401b8002000c0048073002200ac00bc6b70111004600180e680131f8c001800100e63dac0408053010a002403b80ab000a0c1c27d81770cae22c445e80bd11a623445f28b9f0fb21f6c87f8eeb181a47b4006c71902f20942004c005000600040398f6b010200ac04482e70012234c21283e300163dac18d87d30115002e0008f6b000601ec01c400980022f9402387db0bb6016a000cf6b000200fc000800314fa1acc0008f6b035a00bc54087af12d6258c7238b9f00122964005800d14ea005c00887e118ad005e000800d14ea000c53e81ad15023dac53887af12c62e7c775896517ca269c5398169255a0102008c31b000206b4540803500a23932006cf6b000229c40018a7d0012296417381ad15021ebc4b18b9f1dd625bc418896517ca) (ReplayFast.packedGroup 3 0x1cf2000c7b5800100a60204039800506ca02cc04e837d0112013c08f81431e8a077c1f18007009a1c4c0694005800200240ef801d000a016c90e897f1c4625ec486890100a6002c03b8307001a01840b8826a801b00047b5800300d2001402d800903be00743e7807318a24504743833e800b0004002800903be1f3c322800b00ee007400180731ed6020402985cf0a221f6ca86897f0182388c04391c9009e018429485931d5611d49c2400b8002002400a81de8013000c0008073001200140068007002e002a006c0050cae000400480610fc6000c0398f6b0102014c04280770156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h36 h44 h48 h58 h59 h61 h62 h64 h93 h94 h100 h102 h112 h115 h122 h123 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3258 u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,Z3971,Z860,Z860⟩,Z1565,Z2394⟩,⟨⟨(R u71 Z312 71),Z3481,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u93 Z1035 93),Z4062,(R u93 Z1035 93),(R u93 Z1035 93)⟩,(R u36 Z1748 36),(R Z2591 u122 122)⟩,⟨⟨Z496,Z3710,Z496,Z496⟩,Z1212,(R u71 Z2004 71),Z2753⟩,⟨⟨(R u70 Z668 70),Z3879,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,Z2207,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3321,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3993,Z896,Z896⟩,Z1604,(R Z2431 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3524,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4099,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,(R u36 Z1818 36),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z526,Z3759,Z526,Z526⟩,(R u121 (R u93 Z1260 93) 121),(R u57 Z2078 57),Z2780⟩,⟨⟨(R u7 Z706 7),Z3904,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1410,Z2276,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3378,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u115 Z939 115),Z4015,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1638,(R u57 Z2505 57)⟩,⟨⟨Z421,Z3578,Z421,Z421⟩,⟨(R u7 Z1130 7),Z4135,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1895,(R u115 Z2678 115)⟩,⟨⟨Z569,Z3820,Z569,Z569⟩,Z1339,Z2126,(R Z2828 u51 51)⟩,⟨⟨Z751,Z3926,Z751,Z751⟩,(R u94 (R u93 Z1457 93) 94),Z2325,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3427,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z976,Z4038,Z976,Z976⟩,Z1687,Z2557⟩,⟨⟨Z463,Z3645,Z463,Z463⟩,Z1174,(R u7 Z1968 7),(R Z2725 u61 61)⟩,⟨⟨(R u93 Z616 93),Z3854,(R u93 Z616 93),(R u93 Z616 93)⟩,(R Z1373 u123 123),(R Z2168 u122 122),Z2847⟩,⟨⟨(R u65 Z821 65),Z3947,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u94 Z1533 94) u126 126),(R u62 (R u48 Z2345 48) 62),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3263 u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3977,Z872,Z872⟩,Z1570,Z2399⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3498,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4068,Z1043,Z1043⟩,Z1783,(R u115 Z2623 115)⟩,⟨⟨Z504,Z3716,Z504,Z504⟩,(R u57 Z1225 57),(R u48 Z2019 48),Z2757⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3883,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1393,(R Z2219 u123 123),Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3331,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3997,Z900,Z900⟩,(R Z1612 u64 64),(R u48 Z2439 48)⟩,⟨⟨(R u1 Z385 1),Z3550,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1099 70),Z4116,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R u36 Z1823 36) u44 44),(R u36 Z2659 36)⟩,⟨⟨Z530,Z3763,Z530,Z530⟩,(R (R Z1291 u30 30) u58 58),(R u121 Z2093 121),(R (R Z2800 u102 102) u126 126)⟩,⟨⟨(R u71 Z721 71),Z3908,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R Z2299 u61 61),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3385,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z952,Z4021,Z952,Z952⟩,(R u1 Z1653 1),(R u121 Z2522 121)⟩,⟨⟨Z433,Z3609,Z433,Z433⟩,⟨(R u71 Z1146 71),Z4148,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1912 6),Z2686⟩,⟨⟨Z576,Z3826,Z576,Z576⟩,(R Z1346 u59 59),(R Z2142 u58 58),Z2834⟩,⟨⟨Z760,Z3932,Z760,Z760⟩,(R u94 (R u93 Z1462 93) 94),Z2329,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3434,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z982,Z4044,Z982,Z982⟩,Z1698,(R Z2565 u58 58)⟩,⟨⟨Z472,Z3654,Z472,Z472⟩,Z1184,(R u7 Z1977 7),Z2733⟩,⟨⟨(R u93 Z625 93),Z3861,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1377,Z2185,Z2859⟩,⟨⟨(R u65 Z830 65),Z3953,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1541,(R (R (R Z2379 u102 102) u112 112) u126 126),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3308,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3981,Z878,Z878⟩,(R u93 Z1575 93),Z2420⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3508,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4074,Z1057,Z1057⟩,(R Z1794 u100 100),(R u115 Z2630 115)⟩,⟨⟨Z512,Z3722,Z512,Z512⟩,(R Z1237 u29 29),(R u48 (R u36 Z2028 36) 48),(R u62 Z2762 62)⟩,⟨⟨(R u7 Z688 7),Z3895,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1402,Z2252,Z2910⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨(R Z924 u51 51),Z4005,(R Z924 u51 51),(R Z924 u51 51)⟩,(R u94 Z1617 94),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z402 65),Z3566,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1110,Z4122,Z1110,Z1110⟩,Z1860,(R u36 Z2663 36)⟩,⟨⟨(R Z550 u44 44),Z3778,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1295 u30 30) u58 58),(R u121 Z2102 121),Z2806⟩,⟨⟨(R u71 Z729 71),Z3914,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,Z2305,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3401,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z960,Z4027,Z960,Z960⟩,(R u65 Z1673 65),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z442,Z3614,Z442,Z442⟩,⟨(R u71 Z1153 71),Z4158,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1923 6),Z2700⟩,⟨⟨Z580,Z3830,Z580,Z580⟩,Z1353,Z2154,(R u115 Z2838 115)⟩,⟨⟨(R Z791 u112 112),Z3938,(R Z791 u112 112),(R Z791 u112 112)⟩,(R u93 Z1480 93),(R u48 Z2333 48),(R u121 Z3148 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z4050,Z999,Z999⟩,(R u36 Z1707 36),Z2573⟩,⟨⟨Z478,Z3661,Z478,Z478⟩,Z1194,(R u71 Z1991 71),Z2742⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1381,(R (R Z2193 u44 44) u59 59),Z2865⟩,⟨⟨(R u65 Z837 65),Z3959,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1553,(R u48 Z2384 48),Z3240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3985,Z889,Z889⟩,Z1585,Z2425⟩,⟨⟨Z368,Z3514,Z368,Z368⟩,⟨(R u6 Z1073 6),Z4093,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u36 Z1806 36),(R (R u115 Z2641 115) u123 123)⟩,⟨⟨Z521,Z3739,Z521,Z521⟩,(R u121 Z1252 121),(R u57 Z2070 57),(R u62 Z2767 62)⟩,⟨⟨(R u7 Z697 7),Z3900,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1406,(R (R Z2270 u100 100) u112 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3372,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u115 Z931 115),Z4009,(R u115 Z931 115),(R u115 Z931 115)⟩,(R u94 Z1624 94),Z2488⟩,⟨⟨(R u65 Z409 65),Z3572,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1122 7),Z4128,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1875 u5 5),(R u36 Z2667 36)⟩,⟨⟨Z556,Z3801,Z556,Z556⟩,(R Z1319 u122 122),(R u121 Z2109 121),Z2814⟩,⟨⟨Z739,Z3920,Z739,Z739⟩,Z1423,Z2315,Z3096⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3417,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z4032,Z972,Z972⟩,(R u65 Z1681 65),Z2545⟩,⟨⟨Z451,Z3618,Z451,Z451⟩,⟨Z1163,Z4164,Z1163,Z1163⟩,Z1958,Z2712⟩,⟨⟨Z607,Z3835,Z607,Z607⟩,Z1365,(R Z2164 u122 122),(R u115 Z2843 115)⟩,⟨⟨(R u1 Z800 1),Z3943,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u94 (R u93 Z1512 93) 94),(R u48 Z2340 48),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3469,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z4056,Z1003,Z1003⟩,(R (R Z1742 u100 100) u102 102),Z2583⟩,⟨⟨Z487,Z3677,Z487,Z487⟩,Z1202,(R u71 Z1999 71),Z2749⟩,⟨⟨(R u6 Z651 6),Z3875,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1385,Z2200,(R Z2881 u64 64)⟩,⟨⟨Z849,Z3965,Z849,Z849⟩,(R u93 Z1561 93),(R u48 Z2388 48),Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3259 u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3972,Z863,Z863⟩,Z1566,Z2395⟩,⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4064,Z1037,Z1037⟩,(R u36 Z1751 36),(R Z2592 u122 122)⟩,⟨⟨Z498,Z3712,Z498,Z498⟩,Z1213,Z2011,Z2754⟩,⟨⟨(R u70 Z670 70),Z3880,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,Z2209,Z2887⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3323,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z3994,Z897,Z897⟩,(R Z1608 u30 30),(R Z2432 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3545,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z4101,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R u36 Z1820 36) u44 44),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z527,Z3760,Z527,Z527⟩,(R u121 (R u93 Z1261 93) 121),(R u57 Z2080 57),Z2783⟩,⟨⟨(R u71 Z714 71),Z3905,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1411,Z2278,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z141,Z3380,Z141,Z141⟩,⟨(R u115 Z942 115),Z4016,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1640,(R u57 Z2506 57)⟩,⟨⟨Z424,Z3579,Z424,Z424⟩,⟨(R u71 Z1139 71),Z4136,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1900 u69 69) u102 102),(R u115 Z2680 115)⟩,⟨⟨Z572,Z3823,Z572,Z572⟩,Z1343,(R (R Z2138 u44 44) u58 58),(R Z2829 u51 51)⟩,⟨⟨(R u48 Z752 48),Z3929,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u94 (R u93 Z1458 93) 94),Z2326,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3428,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z977,Z4039,Z977,Z977⟩,Z1693,Z2560⟩,⟨⟨Z466,Z3651,Z466,Z466⟩,Z1176,(R u7 Z1971 7),Z2728⟩,⟨⟨(R u93 Z618 93),Z3858,(R u93 Z618 93),(R u93 Z618 93)⟩,(R Z1374 u123 123),(R Z2169 u122 122),(R u115 Z2849 115)⟩,⟨⟨(R u65 Z824 65),Z3948,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R u62 Z2346 62),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3295,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3978,Z873,Z873⟩,(R u93 Z1571 93),Z2401⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3500,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u93 Z1045 93),Z4070,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R u115 Z1784 115),(R u115 Z2624 115)⟩,⟨⟨Z506,Z3718,Z506,Z506⟩,(R u57 Z1226 57),(R u48 (R u36 Z2022 36) 48),(R u62 Z2758 62)⟩,⟨⟨(R u70 Z677 70),Z3884,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1394,(R Z2220 u123 123),Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,Z3998,Z903,Z903⟩,(R (R Z1613 u30 30) u64 64),(R u48 Z2444 48)⟩,⟨⟨Z391,Z3559,Z391,Z391⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4118,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R (R u36 Z1824 36) u44 44),Z2660⟩,⟨⟨Z532,Z3764,Z532,Z532⟩,(R (R Z1292 u30 30) u58 58),(R u121 Z2096 121),(R (R Z2803 u102 102) u126 126)⟩,⟨⟨(R u71 Z723 71),Z3909,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,(R Z2302 u61 61),Z3052⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3386,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z955,Z4022,Z955,Z955⟩,(R u1 Z1655 1),(R u121 Z2523 121)⟩,⟨⟨Z434,Z3610,Z434,Z434⟩,⟨(R u71 Z1148 71),Z4149,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1918 6),Z2688⟩,⟨⟨Z577,Z3827,Z577,Z577⟩,(R Z1347 u59 59),(R (R Z2143 u44 44) u58 58),Z2835⟩,⟨⟨Z768,Z3933,Z768,Z768⟩,(R u93 Z1466 93),(R u48 Z2330 48),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3436,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z988,Z4045,Z988,Z988⟩,Z1701,(R Z2566 u58 58)⟩,⟨⟨Z473,Z3656,Z473,Z473⟩,Z1186,(R u7 Z1978 7),Z2736⟩,⟨⟨(R Z628 u69 69),Z3862,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1378,Z2188,Z2860⟩,⟨⟨(R u65 Z832 65),Z3954,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1543,(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3313 u112 112) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3982,Z880,Z880⟩,(R u93 Z1576 93),Z2421⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3509,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z4076,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u36 Z1800 36),(R u115 Z2633 115)⟩,⟨⟨Z513,Z3724,Z513,Z513⟩,(R u121 Z1246 121),(R (R (R Z2059 u100 100) u102 102) u112 112),(R u62 Z2764 62)⟩,⟨⟨(R u7 Z691 7),Z3896,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1403,Z2253,Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3341,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z4006,Z926,Z926⟩,Z1618,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u65 Z403 65),Z3568,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z4123,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1866,(R u36 Z2664 36)⟩,⟨⟨(R Z551 u44 44),Z3780,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u94 Z1306 94),(R u121 Z2104 121),Z2808⟩,⟨⟨(R u71 Z730 71),Z3917,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1420,Z2306,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3412,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z962,Z4028,Z962,Z962⟩,(R u65 Z1675 65),(R u121 Z2531 121)⟩,⟨⟨Z443,Z3615,Z443,Z443⟩,⟨(R u71 Z1155 71),Z4159,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1924 6),Z2701⟩,⟨⟨Z587,Z3831,Z587,Z587⟩,Z1356,Z2156,(R u115 Z2839 115)⟩,⟨⟨Z792,Z3940,Z792,Z792⟩,(R u94 (R u93 Z1508 93) 94),(R u62 Z2335 62),(R u121 (R u93 Z3149 93) 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z4052,Z1000,Z1000⟩,Z1710,Z2577⟩,⟨⟨Z480,Z3663,Z480,Z480⟩,Z1196,(R u71 Z1993 71),Z2745⟩,⟨⟨(R u6 Z642 6),Z3868,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1382,(R (R Z2194 u44 44) u59 59),Z2869⟩,⟨⟨Z840,Z3960,Z840,Z840⟩,(R Z1555 u29 29),(R u48 Z2385 48),Z3241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3986,Z892,Z892⟩,Z1587,Z2427⟩,⟨⟨(R u1 Z370 1),Z3515,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z4095,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u36 Z1809 36),(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z522,Z3754,Z522,Z522⟩,(R u121 (R u93 Z1255 93) 121),(R u57 Z2072 57),(R u62 Z2768 62)⟩,⟨⟨(R u7 Z700 7),Z3901,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1407,(R (R Z2271 u100 100) u112 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3373,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u115 Z933 115),Z4010,(R u115 Z933 115),(R u115 Z933 115)⟩,(R u94 Z1626 94),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z411 65),Z3574,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1124 7),Z4129,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1889,(R u115 Z2674 115)⟩,⟨⟨Z557,Z3803,Z557,Z557⟩,Z1322,Z2112,Z2815⟩,⟨⟨Z745,Z3921,Z745,Z745⟩,Z1427,Z2317,Z3097⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3422,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z973,Z4033,Z973,Z973⟩,(R u65 Z1682 65),Z2548⟩,⟨⟨Z454,Z3619,Z454,Z454⟩,⟨Z1168,Z4166,Z1168,Z1168⟩,(R u7 Z1962 7),(R Z2721 u61 61)⟩,⟨⟨(R u93 Z609 93),Z3837,(R u93 Z609 93),(R u93 Z609 93)⟩,(R Z1370 u123 123),Z2165,(R u115 Z2844 115)⟩,⟨⟨(R u1 Z802 1),Z3944,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u94 (R u93 Z1513 93) 94),(R u62 (R u48 Z2341 48) 62),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3470,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z4058,Z1004,Z1004⟩,(R Z1744 u102 102),Z2586⟩,⟨⟨Z490,Z3683,Z490,Z490⟩,Z1204,(R u71 Z2000 71),Z2750⟩,⟨⟨(R Z656 u30 30),Z3876,(R Z656 u30 30),(R Z656 u30 30)⟩,Z1386,Z2201,Z2882⟩,⟨⟨Z854,Z3966,Z854,Z854⟩,(R u93 Z1562 93),(R u48 Z2389 48),Z3251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3260 u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3973,Z866,Z866⟩,Z1567,Z2396⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3489,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u93 Z1039 93),Z4066,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1757,(R Z2593 u122 122)⟩,⟨⟨Z500,Z3713,Z500,Z500⟩,Z1216,(R u48 Z2013 48),(R u62 Z2755 62)⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3881,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1391,Z2214,Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3995,Z898,Z898⟩,(R (R Z1609 u30 30) u64 64),(R Z2433 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3546,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z4113,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R u36 Z1821 36) u44 44),Z2647⟩,⟨⟨Z528,Z3761,Z528,Z528⟩,Z1269,(R u57 Z2081 57),Z2786⟩,⟨⟨(R u71 Z717 71),Z3906,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,Z2287,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3382,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z945,Z4017,Z945,Z945⟩,(R u1 Z1644 1),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z425,Z3581,Z425,Z425⟩,⟨(R u71 Z1142 71),Z4137,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1901 u69 69) u102 102),(R u115 Z2682 115)⟩,⟨⟨Z574,Z3824,Z574,Z574⟩,(R Z1344 u59 59),(R (R Z2140 u44 44) u58 58),(R Z2832 u51 51)⟩,⟨⟨(R u48 Z755 48),Z3930,(R u48 Z755 48),(R u48 Z755 48)⟩,(R u94 (R u93 Z1459 93) 94),Z2327,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3432,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,Z4041,Z978,Z978⟩,(R u36 Z1695 36),(R Z2562 u58 58)⟩,⟨⟨Z468,Z3652,Z468,Z468⟩,Z1178,(R u7 Z1974 7),Z2729⟩,⟨⟨Z619,Z3859,Z619,Z619⟩,Z1375,Z2170,(R u115 Z2850 115)⟩,⟨⟨(R u65 Z826 65),Z3949,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1539,(R u62 Z2348 62),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3297,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3979,Z875,Z875⟩,(R u93 Z1572 93),Z2408⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3501,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u93 Z1048 93),Z4072,(R u93 Z1048 93),(R u93 Z1048 93)⟩,(R u115 Z1786 115),(R u115 Z2626 115)⟩,⟨⟨Z507,Z3719,Z507,Z507⟩,(R u57 Z1231 57),(R u36 Z2023 36),Z2760⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3885,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1395,(R Z2221 u123 123),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3335,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z921 u51 51),Z4001,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u94 Z1614 94),(R u48 Z2450 48)⟩,⟨⟨(R u65 Z396 65),Z3563,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4119,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R u36 Z1825 36) u44 44),(R u36 Z2661 36)⟩,⟨⟨Z533,Z3775,Z533,Z533⟩,(R Z1293 u58 58),(R u121 Z2098 121),(R (R Z2804 u102 102) u126 126)⟩,⟨⟨(R u71 Z726 71),Z3910,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,Z2303,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3388,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z4023,Z957,Z957⟩,(R u1 Z1659 1),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z437,Z3611,Z437,Z437⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),Z2691⟩,⟨⟨Z578,Z3828,Z578,Z578⟩,Z1350,Z2144,Z2836⟩,⟨⟨Z771,Z3934,Z771,Z771⟩,(R u93 Z1468 93),(R u48 Z2331 48),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3437,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z4047,Z990,Z990⟩,(R u36 Z1704 36),(R Z2567 u58 58)⟩,⟨⟨Z474,Z3658,Z474,Z474⟩,Z1187,Z1979,Z2738⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,Z1379,(R (R Z2191 u44 44) u59 59),Z2862⟩,⟨⟨(R u65 Z834 65),Z3957,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1544,Z2382,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3314 u112 112) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3983,Z884,Z884⟩,Z1578,Z2422⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3510,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z4091,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u36 Z1802 36),(R u115 Z2636 115)⟩,⟨⟨Z516,Z3733,Z516,Z516⟩,(R u121 (R u93 Z1249 93) 121),Z2064,Z2765⟩,⟨⟨(R u7 Z694 7),Z3897,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,Z2259,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3351,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u115 Z928 115),Z4007,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1622,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3569,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4125,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1869,Z2665⟩,⟨⟨(R Z552 u44 44),Z3782,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u94 Z1307 94),(R u121 Z2106 121),Z2809⟩,⟨⟨(R u71 Z732 71),Z3918,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,Z2309,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3413,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,Z4029,Z963,Z963⟩,(R u65 Z1676 65),(R u121 Z2532 121)⟩,⟨⟨Z446,Z3616,Z446,Z446⟩,⟨(R u71 Z1156 71),Z4161,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1925 6),Z2703⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3832,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1359,Z2158,Z2840⟩,⟨⟨(R u1 Z795 1),Z3941,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u94 (R u93 Z1509 93) 94),(R u62 Z2337 62),(R u121 (R u93 Z3150 93) 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z4053,Z1001,Z1001⟩,Z1727,Z2579⟩,⟨⟨Z481,Z3666,Z481,Z481⟩,Z1198,(R u71 Z1994 71),Z2747⟩,⟨⟨(R u6 Z644 6),Z3873,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1383,(R (R Z2195 u44 44) u59 59),Z2875⟩,⟨⟨Z845,Z3961,Z845,Z845⟩,(R Z1558 u29 29),(R u48 Z2386 48),Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3989,Z894,Z894⟩,Z1593,(R Z2429 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3517,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z4097,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u36 Z1811 36),(R u115 Z2643 115)⟩,⟨⟨Z524,Z3756,Z524,Z524⟩,(R u121 Z1257 121),(R u57 Z2074 57),(R u62 Z2770 62)⟩,⟨⟨(R u7 Z703 7),Z3902,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1408,(R (R Z2274 u100 100) u112 112),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3375,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4013,Z935,Z935⟩,(R u94 Z1628 94),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z412 65),Z3575,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1127 7),Z4131,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1890,(R u115 Z2675 115)⟩,⟨⟨Z562,Z3806,Z562,Z562⟩,Z1328,Z2117,Z2820⟩,⟨⟨(R u48 Z746 48),Z3922,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u94 (R u93 Z1455 93) 94),Z2323,Z3098⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3424,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z974,Z4035,Z974,Z974⟩,(R u65 Z1684 65),Z2551⟩,⟨⟨Z457,Z3620,Z457,Z457⟩,Z1170,(R u7 Z1965 7),(R Z2722 u61 61)⟩,⟨⟨Z610,Z3839,Z610,Z610⟩,(R Z1371 u123 123),(R Z2166 u122 122),(R u115 Z2845 115)⟩,⟨⟨(R u1 Z806 1),Z3945,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u94 Z1518 94),(R u48 Z2342 48),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3472,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4059,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R (R Z1745 u100 100) u102 102),(R Z2588 u122 122)⟩,⟨⟨Z493,Z3707,Z493,Z493⟩,Z1207,(R u71 Z2002 71),Z2751⟩,⟨⟨(R u70 Z664 70),Z3877,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,Z2203,(R Z2883 u64 64)⟩,⟨⟨Z856,Z3969,Z856,Z856⟩,(R u93 Z1563 93),(R u48 Z2390 48),Z3253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3262 u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3974,Z868,Z868⟩,Z1569,Z2398⟩,⟨⟨Z315,Z3491,Z315,Z315⟩,⟨(R u93 Z1041 93),Z4067,(R u93 Z1041 93),(R u93 Z1041 93)⟩,(R Z1772 u51 51),(R u115 Z2621 115)⟩,⟨⟨Z503,Z3715,Z503,Z503⟩,(R u57 Z1220 57),(R u48 (R u36 Z2016 36) 48),Z2756⟩,⟨⟨(R u70 Z674 70),Z3882,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1392,(R Z2217 u123 123),Z2896⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z899,Z3996,Z899,Z899⟩,(R (R Z1610 u30 30) u64 64),(R u48 Z2437 48)⟩,⟨⟨(R u1 Z383 1),Z3547,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4114,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R u36 Z1822 36),Z2658⟩,⟨⟨Z529,Z3762,Z529,Z529⟩,Z1277,(R u57 Z2083 57),Z2792⟩,⟨⟨(R u71 Z720 71),Z3907,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R Z2297 u61 61),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z162,Z3384,Z162,Z162⟩,⟨Z951,Z4019,Z951,Z951⟩,(R u1 Z1647 1),(R u121 Z2519 121)⟩,⟨⟨Z431,Z3606,Z431,Z431⟩,⟨(R u71 Z1144 71),Z4139,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1902 u69 69) u102 102),Z2684⟩,⟨⟨Z575,Z3825,Z575,Z575⟩,(R Z1345 u59 59),(R (R Z2141 u44 44) u58 58),(R u115 Z2833 115)⟩,⟨⟨(R u48 Z758 48),Z3931,(R u48 Z758 48),(R u48 Z758 48)⟩,(R u94 (R u93 Z1460 93) 94),Z2328,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3433,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z979,Z4043,Z979,Z979⟩,(R u36 Z1696 36),(R Z2563 u58 58)⟩,⟨⟨Z469,Z3653,Z469,Z469⟩,Z1181,(R u7 Z1976 7),Z2730⟩,⟨⟨(R u93 Z622 93),Z3860,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1376,Z2183,Z2856⟩,⟨⟨(R u65 Z828 65),Z3950,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1540,Z2362,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3299,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3980,Z876,Z876⟩,(R u93 Z1573 93),Z2419⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3505,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4073,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u115 Z1789 115),(R u115 Z2627 115)⟩,⟨⟨Z510,Z3721,Z510,Z510⟩,(R u57 Z1232 57),(R u48 Z2025 48),(R u62 Z2761 62)⟩,⟨⟨Z686,Z3886,Z686,Z686⟩,Z1399,(R Z2222 u123 123),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3337,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z923 u51 51),Z4002,(R Z923 u51 51),(R Z923 u51 51)⟩,(R u94 Z1615 94),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3564,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4120,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1852,Z2662⟩,⟨⟨Z539,Z3776,Z539,Z539⟩,(R (R Z1294 u30 30) u58 58),(R u121 Z2100 121),(R (R Z2805 u102 102) u126 126)⟩,⟨⟨(R u71 Z727 71),Z3913,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,Z2304,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3390,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z958,Z4025,Z958,Z958⟩,(R u65 Z1670 65),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z440,Z3613,Z440,Z440⟩,⟨(R u71 Z1152 71),Z4152,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),(R Z2699 u100 100)⟩,⟨⟨Z579,Z3829,Z579,Z579⟩,Z1351,Z2145,(R u115 Z2837 115)⟩,⟨⟨(R Z789 u112 112),Z3937,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u93 Z1471 93),(R u62 (R u48 Z2332 48) 62),(R u121 (R u93 Z3144 93) 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3439,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z4048,Z998,Z998⟩,(R u36 Z1705 36),Z2570⟩,⟨⟨Z477,Z3660,Z477,Z477⟩,Z1193,(R u71 Z1988 71),Z2739⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1380,(R Z2192 u44 44),Z2863⟩,⟨⟨(R u65 Z835 65),Z3958,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1552,(R u48 Z2383 48),Z3239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3316 u112 112) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3984,Z886,Z886⟩,Z1579,Z2424⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3512,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4092,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u36 Z1805 36),(R u115 Z2639 115)⟩,⟨⟨Z519,Z3735,Z519,Z519⟩,(R u121 Z1251 121),(R u57 Z2067 57),Z2766⟩,⟨⟨(R u7 Z695 7),Z3898,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1405,Z2265,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3352,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z4008,Z929,Z929⟩,Z1623,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z408 65),Z3570,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),Z4127,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1874 u5 5),(R u36 Z2666 36)⟩,⟨⟨(R Z553 u44 44),Z3783,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u94 Z1312 94),(R u121 Z2107 121),Z2810⟩,⟨⟨Z735,Z3919,Z735,Z735⟩,Z1422,Z2311,Z3095⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3415,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z964,Z4031,Z964,Z964⟩,(R u65 Z1679 65),Z2541⟩,⟨⟨Z450,Z3617,Z450,Z450⟩,⟨Z1158,Z4162,Z1158,Z1158⟩,Z1926,Z2706⟩,⟨⟨(R (R Z606 u5 5) u29 29),Z3833,(R (R Z606 u5 5) u29 29),(R (R Z606 u5 5) u29 29)⟩,Z1362,Z2161,Z2841⟩,⟨⟨(R u1 Z798 1),Z3942,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u94 (R u93 Z1510 93) 94),(R u62 Z2339 62),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3452,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z4054,Z1002,Z1002⟩,(R (R Z1741 u100 100) u102 102),Z2580⟩,⟨⟨Z484,Z3670,Z484,Z484⟩,Z1200,(R u71 Z1997 71),Z2748⟩,⟨⟨(R u6 Z648 6),Z3874,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,Z2198,(R Z2880 u64 64)⟩,⟨⟨Z847,Z3962,Z847,Z847⟩,(R Z1560 u29 29),(R u48 Z2387 48),Z3246⟩⟩⟩,⟨⟨⟨⟨Z35,Z3320,Z35,Z35⟩,⟨Z895,Z3990,Z895,Z895⟩,Z1595,(R Z2430 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3519,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),Z4098,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u36 Z1812 36),(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z525,Z3758,Z525,Z525⟩,(R u121 Z1258 121),(R u57 Z2076 57),(R u62 Z2771 62)⟩,⟨⟨(R u7 Z704 7),Z3903,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1409,(R (R Z2275 u100 100) u112 112),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3376,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u115 Z937 115),Z4014,(R u115 Z937 115),(R u115 Z937 115)⟩,(R u94 Z1629 94),(R u57 Z2497 57)⟩,⟨⟨Z417,Z3577,Z417,Z417⟩,⟨(R u7 Z1129 7),Z4133,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1892,(R u115 Z2677 115)⟩,⟨⟨Z563,Z3818,Z563,Z563⟩,Z1334,Z2124,Z2821⟩,⟨⟨(R u48 Z749 48),Z3925,(R u48 Z749 48),(R u48 Z749 48)⟩,(R u94 (R u93 Z1456 93) 94),Z2324,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3425,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z4037,Z975,Z975⟩,(R u65 Z1685 65),Z2554⟩,⟨⟨Z460,Z3642,Z460,Z460⟩,Z1172,(R u7 Z1967 7),(R Z2724 u61 61)⟩,⟨⟨(R u93 Z612 93),Z3840,(R u93 Z612 93),(R u93 Z612 93)⟩,(R Z1372 u123 123),(R Z2167 u122 122),Z2846⟩,⟨⟨Z814,Z3946,Z814,Z814⟩,(R u94 Z1519 94),(R u62 (R u48 Z2343 48) 62),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3473,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u93 Z1032 93),Z4060,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1746,(R Z2589 u122 122)⟩,⟨⟨Z495,Z3708,Z495,Z495⟩,Z1210,(R u71 Z2003 71),Z2752⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3878,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1388,Z2205,(R Z2884 u64 64)⟩,⟨⟨Z858,Z3970,Z858,Z858⟩,(R u93 Z1564 93),(R u48 Z2392 48),Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
