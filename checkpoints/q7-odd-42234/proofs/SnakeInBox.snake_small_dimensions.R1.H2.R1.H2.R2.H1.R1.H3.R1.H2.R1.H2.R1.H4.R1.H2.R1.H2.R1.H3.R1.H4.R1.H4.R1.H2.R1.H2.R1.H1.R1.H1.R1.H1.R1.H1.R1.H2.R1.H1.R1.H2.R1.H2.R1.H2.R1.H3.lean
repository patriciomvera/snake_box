import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2439673 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 8412670172895966150788) (lf 139104127590605)) (node (node (lf 1695889) (lf 15436128358) (lf 1695889) (lf 1695889)) (lf 91277957943850287122169894) (lf 16040714443) (lf 25233924152)) (node (node (lf 18143619768329) (lf 1916945) (lf 18143619768329) (lf 18143619768329)) (lf 3825639449) (lf 1024085) (lf 3178765)) (node (node (lf 14966579351) (lf 15435874376) (lf 14966579351) (lf 14966579351)) (lf 4228341807) (lf 61029808365607) (lf 3473719))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (lf 6789194545579406164104) (lf 1035945575395639430) (lf 13503521126143398363182)) (node (node (lf 1712273) (lf 11274616839) (lf 1712273) (lf 1712273)) (lf 11215841098488869093392) (lf 131955422757008) (lf 17181941996)) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (lf 16711622825) (lf 52232909938767) (lf 3277077)) (node (node (lf 11208532131) (lf 125358687682646) (lf 11208532131) (lf 11208532131)) (lf 12819341497) (lf 132506789404901) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 129207314768067) (lf 140203773485231)) (node (node (lf 29139004497941) (lf 15435874311) (lf 29139004497941) (lf 29139004497941)) (lf 417827) (lf 119311307415701) (lf 140754602934462)) (node (node (lf 1286173) (lf 15704850472) (lf 1286173) (lf 1286173)) (lf 103366643761306) (lf 1144036915261587614) (lf 3227941)) (node (node (lf 99517145063587) (lf 131956697071716) (lf 99517145063587) (lf 99517145063587)) (lf 855787295642878112) (lf 131407546245291) (lf 3359063))) (node (node (node (lf 1417349) (lf 11275378728) (lf 1417349) (lf 1417349)) (lf 15906218155) (lf 15906480325) (lf 132507192107241)) (node (node (lf 1237015) (lf 12080021521) (lf 1237015) (lf 1237015)) (lf 101167217803412) (lf 119311374647448) (lf 3195139)) (node (node (lf 2214846491) (lf 139650057355316) (lf 2214846491) (lf 2214846491)) (lf 12685107357) (lf 59930162274341) (lf 3457327)) (node (node (lf 3154452519) (lf 138555109113976) (lf 3154452519) (lf 3154452519)) (lf 1663171) (lf 13429788193594314162220) (lf 3228003)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (lf 10920724715757726105608) (lf 47834058006599) (lf 8855504637150434525356)) (node (node (lf 1433759) (lf 16107217008) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 8781650092566125297862) (lf 141303956185305)) (node (node (lf 10330428896601853558792) (lf 16643981329) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8120639513) (lf 8389304397) (lf 3293453)) (node (node (lf 2214846489) (lf 16912449608) (lf 2214846489) (lf 2214846489)) (lf 69823216705567) (lf 13208364209366475784230) (lf 3391803))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (lf 8560118009301034123400) (lf 44535120437257) (lf 140203907735787)) (node (node (lf 1812127763) (lf 12482723847) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 1745043) (lf 140754468831420)) (node (node (lf 10404368998033204142098) (lf 131951596797976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399003) (lf 69825364418639) (lf 3375385)) (node (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (lf 12819308721) (lf 132506789404841) (lf 3211591))) (node (node (node (lf 684626317392527492) (lf 3441023) (lf 684626317392527492) (lf 684626317392527492)) (lf 3020251173) (lf 630859) (lf 9372026984762366017710)) (node (node (lf 83417800140907063963435012) (lf 16107044871) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834789) (lf 1540282755446259734) (lf 141304359002353)) (node (node (lf 270365) (lf 139649252048936) (lf 270365) (lf 270365)) (lf 33539064504349) (lf 663585) (lf 3227943)) (node (node (lf 99517413531813) (lf 15705358438) (lf 99517413531813) (lf 99517413531813)) (lf 1153025970560958624) (lf 1071986469458493610) (lf 3490135))) (node (node (node (lf 1679533) (lf 12483338298) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 6376005711) (lf 141303419347177)) (node (node (lf 47830836387863) (lf 589841) (lf 47830836387863) (lf 47830836387863)) (lf 4228325399) (lf 1558297154224209946) (lf 3285391)) (node (node (lf 2080595991) (lf 119859250413626) (lf 2080595991) (lf 2080595991)) (lf 139100906021045) (lf 13134568224772871192612) (lf 3260721)) (node (lf 6912532515) (lf 55530505150531) (lf 132507057873101) (lf 3424613)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (lf 101716705222823) (lf 56630687948871) (lf 1957999)) (node (node (lf 1187857) (lf 16912523388) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 7583965263) (lf 140754200363192)) (node (node (lf 88520954912905) (lf 17046683665) (lf 88520954912905) (lf 88520954912905)) (lf 66524279021593) (lf 6376087639) (lf 3244303)) (node (node (lf 10805813401) (lf 125358553464916) (lf 10805813401) (lf 10805813401)) (lf 12819325103) (lf 131407277777063) (lf 3277117))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (lf 1342097980676988962) (lf 1477224663142137864) (lf 132507192058063)) (node (node (lf 1220755) (lf 14227767303) (lf 1220755) (lf 1220755)) (lf 16174686381) (lf 1794243) (lf 210015244632126)) (node (node (lf 120407060603027) (lf 98967321215016) (lf 120407060603027) (lf 120407060603027)) (lf 11584834533905444192282) (lf 140202699612367) (lf 3522841)) (node (node (lf 55528357404707) (lf 126458467762266) (lf 55528357404707) (lf 55528357404707)) (lf 17248542881) (lf 136904835899561) (lf 3424585))) (node (node (node (lf 630801) (lf 1089543) (lf 630801) (lf 630801)) (lf 4094042157) (lf 630853) (lf 9372022478413690945710)) (node (node (lf 117110136283283) (lf 16912449543) (lf 117110136283283) (lf 117110136283283)) (lf 33538661720085) (lf 1540282755446259734) (lf 17249067249)) (node (node (lf 10805813403) (lf 117659824472116) (lf 10805813403) (lf 10805813403)) (lf 68723570810925) (lf 6778806307) (lf 3457321)) (node (node (lf 6641602578041397330052) (lf 139653412798566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6644342851) (lf 68727060930661) (lf 3277149))) (node (node (node (lf 647185) (lf 14228168788) (lf 647185) (lf 647185)) (lf 3288719399) (lf 7449731143) (lf 8892402629997261095088)) (node (node (lf 84023517438318590189256710) (lf 14362001425) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228177943) (lf 745557) (lf 3482023)) (node (node (lf 6375858207) (lf 131953878499386) (lf 6375858207) (lf 6375858207)) (lf 12685058205) (lf 128108474179749) (lf 3391797)) (node (lf 127004935774371) (lf 55531042086981) (lf 130307900350637) (lf 3408231)))) (node (node (node (node (lf 873787397950718084) (lf 3424627) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289445) (lf 127007486173379) (lf 69826572574799)) (node (node (lf 663569) (lf 1105937) (lf 663569) (lf 663569)) (lf 1450033) (lf 7583965257) (lf 2072701)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 8523604055) (lf 3522835)) (node (node (lf 2885984291) (lf 136353669906516) (lf 2885984291) (lf 2885984291)) (lf 17114325151) (lf 1071984270166769830) (lf 3350935))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 129206375243971) (lf 140203773485287)) (node (node (lf 29138736029715) (lf 14630469639) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 5704818709) (lf 141304358887647)) (node (node (lf 120409073901723) (lf 117659019165736) (lf 120409073901723) (lf 120409073901723)) (lf 105015911211163) (lf 1144036915530088654) (lf 3178785)) (node (node (lf 55528894308389) (lf 138553095848026) (lf 55528894308389) (lf 55528894308389)) (lf 12685025441) (lf 1117020816129425576) (lf 3391829))) (node (node (node (lf 1286289) (lf 1187973) (lf 1286289) (lf 1286289)) (lf 7315365933) (lf 13758980293) (lf 1657386792662171696)) (node (node (lf 117110136348821) (lf 10200743953) (lf 117110136348821) (lf 117110136348821)) (lf 11363464594523139899412) (lf 119311441764505) (lf 17249018097)) (node (node (lf 12684894365) (lf 15704948788) (lf 12684894365) (lf 12684894365)) (lf 11658900734477227950108) (lf 1876069) (lf 3195179)) (node (node (lf 1368103) (lf 17047568510) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 68727060930605) (lf 3440993))) (node (node (node (lf 647215) (lf 14630821978) (lf 647215) (lf 647215)) (lf 7449468971) (lf 14966989007) (lf 811059)) (node (node (lf 963857191810515078) (lf 15301640209) (lf 963857191810515078) (lf 963857191810515078)) (lf 1396149973103722518) (lf 8389353557) (lf 3178761)) (node (node (lf 10671579287) (lf 14227767368) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 129757741613220) (lf 3522869)) (node (lf 1035920284480454790) (lf 125908377247941) (lf 132507057823949) (lf 3539303))))) (node (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (lf 31338833174565) (lf 1630279) (lf 139104127590573)) (node (node (lf 1302663) (lf 1916933) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 14966972615) (lf 25233924152)) (node (node (lf 18143619751945) (lf 1917073) (lf 18143619751945) (lf 18143619751945)) (lf 8120639541) (lf 696349) (lf 3195149)) (node (node (lf 14966841503) (lf 1917000) (lf 14966841503) (lf 14966841503)) (lf 4228341791) (lf 56631493189671) (lf 3506487))) (node (node (node (lf 565253) (lf 3375481) (lf 565253) (lf 565253)) (lf 8560118009301034123428) (lf 44535120453701) (lf 13503584177088541343790)) (node (node (lf 1204243) (lf 11275395112) (lf 1204243) (lf 1204243)) (lf 11216124826914795126800) (lf 1761493) (lf 140754468831420)) (node (node (lf 50031738724379) (lf 125354526933016) (lf 50031738724379) (lf 50031738724379)) (lf 16711622809) (lf 69825364451415) (lf 3211543)) (node (node (lf 11476967587) (lf 126458199326806) (lf 11476967587) (lf 11476967587)) (lf 12819341489) (lf 136904835916005) (lf 3293509))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1053944579064430763) (lf 981897982156300482) (lf 140203773452495)) (node (node (lf 46731190542357) (lf 15436144742) (lf 46731190542357) (lf 46731190542357)) (lf 417811) (lf 118761551593620) (lf 1153061708313116862)) (node (node (lf 4093878299) (lf 131952670539816) (lf 4093878299) (lf 4093878299)) (lf 104466155389082) (lf 778321) (lf 3309861)) (node (node (lf 125905424130211) (lf 136354743648356) (lf 125905424130211) (lf 125905424130211)) (lf 1153025970829459632) (lf 130307900137643) (lf 3408215))) (node (node (node (lf 1679493) (lf 12080021509) (lf 1679493) (lf 1679493)) (lf 11879686309) (lf 1062963875027697860) (lf 141303419363561)) (node (node (lf 1677910035) (lf 12080783412) (lf 1677910035) (lf 1677910035)) (lf 103366241058964) (lf 136354006220952) (lf 3219847)) (node (node (lf 2214846487) (lf 12482838586) (lf 2214846487) (lf 2214846487)) (lf 16980091067) (lf 1603340847750594628) (lf 3178801)) (node (node (lf 56628003282983) (lf 139654620758136) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 13429788191944442740780) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (lf 10920724719606218145800) (lf 56630151028807) (lf 9298240007368015970476)) (node (node (lf 1695903) (lf 16643981317) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 1712209) (lf 141303956054201)) (node (node (lf 10330428900450345598984) (lf 16644186232) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339638497305) (lf 8389304349) (lf 3326221)) (node (node (lf 2214830105) (lf 17046683720) (lf 2214830105) (lf 2214830105)) (lf 8523341871) (lf 1612345298024710182) (lf 3440955))) (node (node (node (lf 1613957) (lf 3473785) (lf 1613957) (lf 1613957)) (lf 8560118009301034107016) (lf 1477224663142154308) (lf 132507192090831)) (node (node (lf 10109040946669330530323) (lf 12483354682) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 16174686383) (lf 1794263) (lf 2089087)) (node (node (lf 102815008792731) (lf 136349643374616) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455804051498) (lf 69825364418591) (lf 3408153)) (node (node (lf 29139809902627) (lf 138552827412566) (lf 29139809902627) (lf 29139809902627)) (lf 17248542905) (lf 136904835915945) (lf 3227975))) (node (node (node (lf 756683911430455428) (lf 3473791) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094009387) (lf 5436448837) (lf 8855513644349823500462)) (node (node (lf 83418980732527781374738436) (lf 16107233392) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 29140480991253) (lf 188022797295638) (lf 17249067261)) (node (node (lf 4093878293) (lf 102266661453876) (lf 4093878293) (lf 4093878293)) (lf 68723570860085) (lf 193520355377184) (lf 3375401)) (node (node (lf 125905692598437) (lf 131956831289446) (lf 125905692598437) (lf 125905692598437)) (lf 1153024871049330848) (lf 129758144315562) (lf 3539287))) (node (node (node (lf 918828892453732484) (lf 589829) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906349229) (lf 7449747535) (lf 132507057856689)) (node (node (lf 5838675991) (lf 1187912) (lf 5838675991) (lf 5838675991)) (lf 3825524759) (lf 14967070923) (lf 3350935)) (node (node (lf 4228112411) (lf 125356808634426) (lf 4228112411) (lf 4228112411)) (lf 139100906021037) (lf 1603340847750348836) (lf 3309873)) (node (lf 6912598055) (lf 55531042021443) (lf 132507057873069) (lf 3457381)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 98530627489893313900199942) (lf 69826572574823)) (node (node (lf 139273) (lf 17046683653) (lf 139273) (lf 139273)) (lf 16040452263) (lf 5436448841) (lf 140754200232120)) (node (node (lf 119307817394325) (lf 17046839422) (lf 119307817394325) (lf 119307817394325)) (lf 12416622761) (lf 8523604059) (lf 3260687)) (node (node (lf 725166411895472272) (lf 126458065109076) (lf 725166411895472272) (lf 725166411895472272)) (lf 12819325087) (lf 128108608413863) (lf 3309885))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 1663051) (lf 132507192058031)) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (lf 16174686377) (lf 1794195) (lf 210015244501054)) (node (node (lf 120409073885339) (lf 102265856147496) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 140202699612319) (lf 3162395)) (node (node (lf 55528894275619) (lf 15705260122) (lf 55528894275619) (lf 55528894275619)) (lf 12685090993) (lf 136905372803241) (lf 3457353))) (node (node (node (lf 368669) (lf 1106053) (lf 368669) (lf 368669)) (lf 7315267629) (lf 7315497029) (lf 1974385)) (node (node (lf 99516339658901) (lf 16912539772) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782372) (lf 122610110881991) (lf 141304224751857)) (node (node (lf 10537361557) (lf 119858847760436) (lf 10537361557) (lf 10537361557)) (lf 68723570810909) (lf 6913024067) (lf 3506473)) (node (node (lf 8412490009117514285188) (lf 16108044400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5033746499) (lf 62129722662989) (lf 3318163))) (node (node (node (lf 385031) (lf 14362001413) (lf 385031) (lf 385031)) (lf 4228259887) (lf 7449862223) (lf 9445818464107209818288)) (node (node (lf 118207768879251) (lf 14362484822) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973103820838) (lf 745549) (lf 3514795)) (node (node (lf 10805829787) (lf 136351925076026) (lf 10805829787) (lf 10805829787)) (lf 16980091061) (lf 129757943210180) (lf 3424565)) (node (lf 127005338443943) (lf 97926090784102505085681668) (lf 139104127639757) (lf 3424615)))) (node (node (node (node (lf 1089541) (lf 3473779) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 127008023044291) (lf 69826572574767)) (node (node (lf 1187977) (lf 1187975) (lf 1187977) (lf 1187977)) (lf 62125695688749) (lf 132505178595533) (lf 8389500989)) (node (node (lf 7969822186296669536392) (lf 10201137176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280873) (lf 6376054815) (lf 3178773)) (node (node (lf 6644080675) (lf 138552693194836) (lf 6644080675) (lf 6644080675)) (lf 140200551866543) (lf 127558852591782) (lf 3547567))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (lf 129205167055019) (lf 129207314784459) (lf 131407411994831)) (node (node (lf 46730922074131) (lf 14630838362) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 186922681532436) (lf 141304358887615)) (node (node (lf 120409073868947) (lf 119858042454056) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637226) (lf 1004422578034032798) (lf 3211553)) (node (node (lf 55528894341157) (lf 139652607492186) (lf 55528894341157) (lf 55528894341157)) (lf 17248526513) (lf 1117024664621465768) (lf 3424597))) (node (node (node (lf 1417361) (lf 10200743941) (lf 1417361) (lf 1417361)) (lf 11879686315) (lf 15906480331) (lf 13577312605488510795824)) (node (node (lf 6641530511650192507012) (lf 10201735192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464596172608667668) (lf 136903762043033) (lf 1157564759124410608)) (node (node (lf 12684861589) (lf 131953475846196) (lf 12684861589) (lf 12684861589)) (lf 11658900734477227884572) (lf 59930162520133) (lf 3244331)) (node (node (lf 25841275035683) (lf 136355548954736) (lf 25841275035683) (lf 25841275035683)) (lf 1614019) (lf 68726792429645) (lf 3473761))) (node (node (node (lf 9961593105864873607174) (lf 15301640197) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 16040730831) (lf 24831082546)) (node (node (lf 1253401) (lf 15302008932) (lf 1253401) (lf 1253401)) (lf 1396149972701069334) (lf 8389353549) (lf 3211529)) (node (node (lf 12819095707) (lf 14362001480) (lf 12819095707) (lf 12819095707)) (lf 139100905971869) (lf 1062977070777794724) (lf 3359031)) (node (lf 1035923583082487942) (lf 954875284410613892) (lf 132507057823917) (lf 3195245))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 47833655337027) (lf 9298240007368016167116)) (node (node (lf 1433735) (lf 1917061) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 16040714439) (lf 25233924152)) (node (node (lf 31337759285257) (lf 16107044881) (lf 31337759285257) (lf 31337759285257)) (lf 3825541145) (lf 1024077) (lf 3244301)) (node (node (lf 8191210140627843104918) (lf 16107044936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341883) (lf 1612349146651181126) (lf 3522871))) (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (lf 8560081976655523119240) (lf 40136939708425) (lf 13503584176538181550126)) (node (node (lf 1543675923) (lf 12080021511) (lf 1543675923) (lf 1543675923)) (lf 11216124826914660876304) (lf 1794261) (lf 17181941948)) (node (node (lf 50031738707987) (lf 126454038577176) (lf 50031738707987) (lf 50031738707987)) (lf 136901614182553) (lf 69825364451407) (lf 3227927)) (node (node (lf 11476983971) (lf 15705227350) (lf 11476983971) (lf 11476983971)) (lf 12819341473) (lf 128108608659625) (lf 3342661))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1417261) (lf 1053955576194228418) (lf 140203773452463)) (node (node (lf 46732801155093) (lf 1916935) (lf 46732801155093) (lf 46732801155093)) (lf 3959840803) (lf 1761367) (lf 140203706269886)) (node (node (lf 237595) (lf 136350717116456) (lf 237595) (lf 237595)) (lf 1548349) (lf 778273) (lf 3162407)) (node (node (lf 125905692565667) (lf 138553766936676) (lf 125905692565667) (lf 125905692565667)) (lf 1153025970829459616) (lf 130857723322570) (lf 3424599))) (node (node (node (lf 1417373) (lf 12080685108) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 1695823) (lf 132507192074417)) (node (node (lf 47830433718291) (lf 12482723857) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163456660) (lf 136354006204568) (lf 3227907)) (node (node (lf 4228128799) (lf 116560715481146) (lf 4228128799) (lf 4228128799)) (lf 103916399665325) (lf 1603340847750594596) (lf 3211569)) (node (node (lf 6912548903) (lf 139654889193596) (lf 6912548903) (lf 6912548903)) (lf 46734143692867) (lf 132507057873125) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (lf 10920724719606218129416) (lf 56630687899719) (lf 9298226494919463764140)) (node (node (lf 1695919) (lf 16644087928) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 5436465225) (lf 136904835801273)) (node (node (lf 10330428900450345582600) (lf 16912449553) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279119913) (lf 12839492371139302883356) (lf 3162383)) (node (node (lf 10625473221738958618640) (lf 117661971955796) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8523341855) (lf 1612349146650951718) (lf 3178813))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 1477220814650114056) (lf 132507192090799)) (node (node (lf 10134659219) (lf 589831) (lf 10134659219) (lf 10134659219)) (lf 11879686313) (lf 1761475) (lf 69826438225983)) (node (node (lf 120407194837147) (lf 138548666662936) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455804051482) (lf 122610245099727) (lf 3424537)) (node (node (lf 55528088969251) (lf 139652339056726) (lf 55528088969251) (lf 55528088969251)) (lf 12819243169) (lf 136905372803301) (lf 3375433))) (node (node (node (lf 237585) (lf 3506559) (lf 237585) (lf 237585)) (lf 7315234859) (lf 663629) (lf 9372026984762365821102)) (node (node (lf 83418980840616371454885892) (lf 16643981319) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 33538930286629) (lf 188022327394326) (lf 141304358969585)) (node (node (lf 237589) (lf 12080185396) (lf 237589) (lf 237589)) (lf 68723570860077) (lf 6913040483) (lf 3408169)) (node (node (lf 125906229469349) (lf 136354877866086) (lf 125906229469349) (lf 125906229469349)) (lf 1597507) (lf 130857655943338) (lf 3391835))) (node (node (node (lf 253969) (lf 1089608) (lf 253969) (lf 253969)) (lf 1433647) (lf 7449731147) (lf 9445818464107210014928)) (node (node (lf 5838659603) (lf 14227767313) (lf 5838659603) (lf 5838659603)) (lf 4228276263) (lf 14698504347) (lf 3416479)) (node (node (lf 4228112407) (lf 126456320278586) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 130307766132933) (lf 3326257)) (node (lf 88859811084653856798556166) (lf 55530505183301) (lf 139104127639781) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (lf 128105521160359) (lf 98531217785703672605851654) (lf 62129856897103)) (node (node (lf 270353) (lf 17046741118) (lf 270353) (lf 270353)) (lf 16040583343) (lf 62127843418185) (lf 136904768684216)) (node (node (lf 6789122479188201341064) (lf 92369177608216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622745) (lf 6376087583) (lf 3293455)) (node (node (lf 1335331) (lf 15705210964) (lf 1335331) (lf 1335331)) (lf 17114325179) (lf 130857454854342) (lf 3277119))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 120410416455883) (lf 140203907735759)) (node (node (lf 1237139) (lf 14362001415) (lf 1237139) (lf 1237139)) (lf 8855234388183685070992) (lf 981902380739608722) (lf 1720444884026638398)) (node (node (lf 102815008776339) (lf 11274879016) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 140202699579599) (lf 3195163)) (node (node (lf 29140078370853) (lf 131956025983066) (lf 29140078370853) (lf 29140078370853)) (lf 12685090977) (lf 1117024664621465828) (lf 3490121))) (node (node (node (lf 630829) (lf 1187845) (lf 630829) (lf 630829)) (lf 4094009381) (lf 893005) (lf 62129722499121)) (node (node (lf 117108525703317) (lf 17046683655) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608782356) (lf 999917878962077846) (lf 17249050873)) (node (node (lf 12684861595) (lf 125356405981236) (lf 12684861595) (lf 12684861595)) (lf 11658617006051033448476) (lf 6913024035) (lf 3522857)) (node (node (lf 8412526040113556504708) (lf 16644915320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6644359235) (lf 62129722662957) (lf 3375457))) (node (node (node (lf 385055) (lf 14362386518) (lf 385055) (lf 385055)) (lf 7449485359) (lf 14027448523) (lf 9445818464106941382832)) (node (node (lf 118208171548823) (lf 14630469649) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973103820822) (lf 1024091) (lf 3547567)) (node (node (lf 10805829783) (lf 138550948364346) (lf 10805829783) (lf 10805829783)) (lf 16980091053) (lf 129757943210148) (lf 3473717)) (node (lf 127005338427555) (lf 97926681115943859833552900) (lf 139104127639725) (lf 3457383)))) (node (node (node (node (lf 73733) (lf 3506547) (lf 73733) (lf 73733)) (lf 128104447385737) (lf 127008023109831) (lf 69826438291535)) (node (node (lf 1319057) (lf 10200743943) (lf 1319057) (lf 1319057)) (lf 62125695688745) (lf 114912791199888) (lf 208915598770236)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 8523604047) (lf 3195157)) (node (node (lf 2886000675) (lf 139652204838996) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 1071984270166769830) (lf 3178821))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 129206509461699) (lf 131407411994799)) (node (node (lf 29139004465171) (lf 15301640199) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 14564368581) (lf 140754603065566)) (node (node (lf 837756402579759250) (lf 125355600674856) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637210) (lf 1144036915530088606) (lf 3277089)) (node (node (lf 88255274378863047984037892) (lf 126459138850916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17248526497) (lf 1117024664621449384) (lf 3473749))) (node (node (node (lf 1679505) (lf 10201636888) (lf 1679505) (lf 1679505)) (lf 11611234469) (lf 14027432133) (lf 1657386792661942320)) (node (node (lf 7822122132367603810436) (lf 11274616849) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366442524836) (lf 136903762026649) (lf 3162371)) (node (node (lf 846764701413228692) (lf 136351522422836) (lf 846764701413228692) (lf 846764701413228692)) (lf 12685107381) (lf 59930162520101) (lf 3260715)) (node (node (lf 2751782947) (lf 138554572243056) (lf 2751782947) (lf 2751782947)) (lf 13624729795) (lf 68726792429613) (lf 3490145))) (node (node (node (lf 1302673) (lf 15301910628) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 13893198023) (lf 2039929)) (node (node (lf 18143619768341) (lf 15435874321) (lf 18143619768341) (lf 18143619768341)) (lf 1515577) (lf 8389353501) (lf 3227913)) (node (node (lf 14966579355) (lf 14630469704) (lf 14966579355) (lf 14966579355)) (lf 9298010295745849426076) (lf 1892455) (lf 3408183)) (node (lf 1035923583015338118) (lf 1026932878448541828) (lf 139104396091597) (lf 3309933))))) (node (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 10920724719606218145828) (lf 56629748359235) (lf 9298240007368016167084)) (node (node (lf 1695879) (lf 16107044869) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 16040845519) (lf 25233924152)) (node (node (lf 10330428900450345598996) (lf 16107315312) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 8120639529) (lf 1024029) (lf 3260685)) (node (node (lf 1318945) (lf 16643981384) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 1612349146651181094) (lf 3359035))) (node (node (node (lf 1220741) (lf 3424633) (lf 1220741) (lf 1220741)) (lf 8560118005452542083208) (lf 44535120453641) (lf 132507192090855)) (node (node (lf 1812111379) (lf 12080701492) (lf 1812111379) (lf 1812111379)) (lf 11879702697) (lf 1745091) (lf 16980476092)) (node (node (lf 10404224882845128286226) (lf 15704719384) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1531963) (lf 69825364451359) (lf 3277079)) (node (node (lf 93469629776035) (lf 131955757547606) (lf 93469629776035) (lf 93469629776035)) (lf 17248542909) (lf 136905372803303) (lf 3162439))) (node (node (node (lf 79791760605864921497911300) (lf 3408255) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703019) (lf 1679437) (lf 9372026984762366017742)) (node (node (lf 46732801187861) (lf 1917063) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 188022797295686) (lf 141304359002361)) (node (node (lf 4093911069) (lf 138549740404776) (lf 4093911069) (lf 4093911069)) (lf 33539064504365) (lf 6376005665) (lf 3211559)) (node (node (lf 125906229436579) (lf 139653278580836) (lf 125906229436579) (lf 125906229436579)) (lf 1153025970829394080) (lf 130857723322538) (lf 3473751))) (node (node (node (lf 1679517) (lf 12482723845) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 5436465223) (lf 141303419363537)) (node (node (lf 2080579607) (lf 12483436602) (lf 2080579607) (lf 2080579607)) (lf 4228325415) (lf 1794139) (lf 3260675)) (node (node (lf 6375612447) (lf 117660227125306) (lf 6375612447) (lf 6375612447)) (lf 103916399665309) (lf 1603336999258325028) (lf 3244337)) (node (lf 56628003266595) (lf 55530236715075) (lf 139104396091627) (lf 3391845)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (lf 101716168335525) (lf 56630687883331) (lf 9298240007367613317292)) (node (node (lf 927837191354318982) (lf 16912449541) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 62127843434569) (lf 140754200363224)) (node (node (lf 119307280507029) (lf 16912621692) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119897) (lf 1826911) (lf 3211535)) (node (node (lf 10805829785) (lf 119860995244116) (lf 10805829785) (lf 10805829785)) (lf 11732696719070832476190) (lf 13208364209366475784230) (lf 3195197))) (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (lf 32438747504683) (lf 1477224663142154248) (lf 140203907735783)) (node (node (lf 10403094675) (lf 1105992) (lf 10403094675) (lf 10403094675)) (lf 132503030833321) (lf 1761427) (lf 210015244632158)) (node (node (lf 102814874558611) (lf 139648178307096) (lf 102814874558611) (lf 102814874558611)) (lf 11584825526706189451290) (lf 140202699612375) (lf 3490073)) (node (node (lf 29140078338083) (lf 125358956118106) (lf 29140078338083) (lf 29140078338083)) (lf 17248542897) (lf 132506789388457) (lf 3408201))) (node (node (node (lf 368657) (lf 1105925) (lf 368657) (lf 368657)) (lf 3288703013) (lf 7315529805) (lf 9372026984762097385646)) (node (node (lf 99516071190675) (lf 16644104312) (lf 99516071190675) (lf 99516071190675)) (lf 31339638464533) (lf 1540282755446259734) (lf 17249067257)) (node (node (lf 499741) (lf 116560312827956) (lf 499741) (lf 499741)) (lf 68723570860061) (lf 6778806339) (lf 3424553)) (node (node (lf 125906229502117) (lf 138553901154406) (lf 125906229502117) (lf 125906229502117)) (lf 4765294659) (lf 1941613) (lf 3178845))) (node (node (node (lf 385041) (lf 14227767301) (lf 385041) (lf 385041)) (lf 3288719403) (lf 6375989319) (lf 9445818464107210014896)) (node (node (lf 5838725143) (lf 14228267092) (lf 5838725143) (lf 5838725143)) (lf 4228276247) (lf 122060489179290) (lf 3449251)) (node (node (lf 6375596055) (lf 15704997946) (lf 6375596055) (lf 6375596055)) (lf 12685058221) (lf 130307766132901) (lf 3375413)) (node (lf 96218610196643) (lf 55531042054213) (lf 130307900350669) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (lf 101716705222821) (lf 98531217821735768159698950) (lf 62129856897071)) (node (node (lf 401425) (lf 1187847) (lf 401425) (lf 401425)) (lf 8781505959783715651750) (lf 7583965261) (lf 1153058409375531192)) (node (node (lf 7969714099905612644488) (lf 98966247473176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622837) (lf 6376054863) (lf 3326223)) (node (node (lf 2617548835) (lf 131955623329876) (lf 2617548835) (lf 2617548835)) (lf 17114325167) (lf 130857454854310) (lf 3309887))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 129206509478091) (lf 140203907735727)) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (lf 434227) (lf 1744981) (lf 1720444884026638398)) (node (node (lf 120407194820755) (lf 116559507521576) (lf 120407194820755) (lf 120407194820755)) (lf 103916399583387) (lf 140202699579551) (lf 3277083)) (node (node (lf 55528357437477) (lf 136354072559706) (lf 55528357437477) (lf 55528357437477)) (lf 17248526521) (lf 1080992019110461608) (lf 3539273))) (node (node (node (lf 9887797121271134814212) (lf 1089553) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315234853) (lf 14027432139) (lf 1657386792662171728)) (node (node (lf 117110136316053) (lf 17046757502) (lf 117110136316053) (lf 117110136316053)) (lf 11363446580124630417428) (lf 136903762043093) (lf 17249050865)) (node (node (lf 10805813397) (lf 126455917625396) (lf 10805813397) (lf 10805813397)) (lf 11658900734477227950124) (lf 13060754226330580041762) (lf 3162411)) (node (node (lf 8412526040113757855876) (lf 16913350780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13356277955) (lf 68727060930637) (lf 3408225))) (node (node (node (lf 647199) (lf 14630469637) (lf 647199) (lf 647199)) (lf 4228243499) (lf 14027448519) (lf 9445818463007429755056)) (node (node (lf 963853893275631750) (lf 14630920282) (lf 963853893275631750) (lf 963853893275631750)) (lf 1396146674166186006) (lf 745501) (lf 3383707)) (node (node (lf 14966595743) (lf 139650460008506) (lf 14966595743) (lf 14966595743)) (lf 16980091037) (lf 127558718357668) (lf 3506485)) (node (lf 783718705347707014) (lf 125908377182403) (lf 139104396091621) (lf 3506535)))) (node (node (node (node (lf 172037) (lf 3539315) (lf 172037) (lf 172037)) (lf 128105521225897) (lf 963883583311200390) (lf 69826438291503)) (node (node (lf 1450129) (lf 10201653272) (lf 1450129) (lf 1450129)) (lf 62125695672361) (lf 131955422773392) (lf 141304224653501)) (node (node (lf 7969822190145161560200) (lf 117657945423896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416524441) (lf 8523603999) (lf 3227925)) (node (node (lf 6644129827) (lf 119861129461846) (lf 6644129827) (lf 6644129827)) (lf 1144019321196232862) (lf 130857387475110) (lf 3195205))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 129207314800843) (lf 140203773485263)) (node (node (lf 46732801122323) (lf 15301927012) (lf 46732801122323) (lf 46732801122323)) (lf 483379) (lf 14564368533) (lf 140754603065534)) (node (node (lf 981871590655615122) (lf 126455112319016) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 1144036915530023070) (lf 3195173)) (node (node (lf 88255274414894044026257412) (lf 15705342052) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17248428193) (lf 131407546245323) (lf 3490133))) (node (node (node (lf 1286277) (lf 11274616837) (lf 1286277) (lf 1286277)) (lf 12684992683) (lf 15906513101) (lf 1657386792527724592)) (node (node (lf 7822230220957683957892) (lf 11275477032) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366442524820) (lf 136354006221012) (lf 3187075)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 12685107373) (lf 55531981545509) (lf 3309867)) (node (node (lf 56627600613411) (lf 139654083887216) (lf 56627600613411) (lf 56627600613411)) (lf 1630403) (lf 13429734148748914294828) (lf 3514795))) (node (node (node (lf 1433745) (lf 15435874309) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 14966972619) (lf 3080313)) (node (node (lf 13745439023113) (lf 15436226662) (lf 13745439023113) (lf 13745439023113)) (lf 3825639465) (lf 696397) (lf 3293449)) (node (node (lf 12819095703) (lf 15301640264) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 61029808365639) (lf 3424567)) (node (lf 1384489) (lf 1026937276495052932) (lf 139104396091565) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p2439673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ae379885b0d2a1b545a4888e8f7b222c55087bc8fd71bdc3f7858a8f7b1bcc42d83230046007434886930de32d0c43587b90f7a1bb437887af0fd62c1c2184b4389ba2c8a579c629146d2a864458b511686218c379885b0daa223c5a4869510d6008400f82b715422bca583cb45160d2d46379832310b52d3e28c8b1f169b29642634b4790521f125a1cb43161a1bcc42d831d0d221374437886b168e2b1a5a5c8450f812d0e379885b063a038442a884f00361b544478b490d2a2d0c54cc04b0236035c54c4b4989ba2bda5a3c7b90dda2bca5a1c5b10b5621ec43f886b14f22c0c5794abf8b6216ac5a1887b10fe0bc42a68613157e29e25a2c5a70b5a2be25a1c5b10b5621ec43f8a790c261fac35886f110952d060c3811c8de703ac37947958e2620143ca4b37839a16bc2ba478f90661e3a3dfc40d0b091bce37987bf11160c3c589c021003e0adc5514b118bca15d2559c46916251bce43186f31622140443784a310e51c5e1898ab28de71efc445886310e61bcc44786cb06e6224c1848683109e006c41186f710861c5c359837f070a219c4418adb867608f44f346f38f7e222c184868310561bc43d986f311261b444438023003a2cda3a8c35d05b91bce43186ab003a007c3df888b06121a0c41686f30e5e04340c3882b0de21d4441186f710861a6401086db0e2e1acc1bf82f1070a219c1ae8adb167f0c4c15983c08e2f144c25588768dd701ec37587168f7f03ac3df4b3b86960cb2582c4990a952be643f8a7910f51efe43987bf15f221ac17e8023003a1a4459d88630616217c56b85b30b622c1443f4b3b94c6135c437850116231d544474b05910e21ec24c8a79160a10c2531c2fd0d251efe4398b3b167e135c437886b158e1ee43df86ed0de61ddc579869114c60c5c5a04af38f5e1d340118021003a2bcc1048b1096830adc4314b3f9676008c010801f003a2c3443182b705ae1dc4376872b0f5e04344358b3d8a9210c259dcaf910e52ce615b82d6966f2a144354b3589322cce287854a966317e4035475586e61a9237ac6f50ea92cbe30e86ae8e9f20a43a74b2d953a292253cc023004229e2580c5fd16012cae4f687729653184c593c54d0b092c962a6858a96472b1c4374b218a9a184c2c34b1f8a321aca58ec5350c87190c35e4b1b95121f52555c6bf15561b0258cc291011d1bbe37787d8962f169c3474b158a3a152c589c46b0d5d2c4642f84310b662c1a587c78d06b52c3618b8692961720e43b84b09954a1aba531c021003e298a579c023003a2bcc2188b078932221a582c7af160720e43f34b018bfe01aa57fc3210d292bf64168afb8fbe1cba57cc6d5111e128c57bc50110dd2bd637788268e6720c43994af38b4e16cc43f81e510bd2bc635984730d612bbe1a286a495db01ec094870f0e6b20cc39a4aeb8d062a2c3594ae9898e11c43574ae78c321aba572c6f710861aca571c36906792b864158a270b0d2b7e378875095bb180c0354adb8412217a56cc6cf15af16ac56ac3210d212b4e3b886ed0e9a0822568c62f0d7d2b3e4128acd907220da565c4d70d292b2626b8692958f008c00f84ba958b168c34a4ab98ef61bdc55c4ac3862e1a42560c39513f12afe3f38587157b1bb43f84abb8a261aca53aca750ea12ae63a58208956f0bcc55aca6d0ef52ace15983ca9563293c16947798dea1de2557c321155b0acc1144aab8a6e18dc0474aa9904a1a0a553c37500d52a96545868295471a144128aa190721dc416b4a9f8daa1a4a40ac6f7102a19ea54ec4bb0fd6204c3de4a9b8f7e1f7c3bb4a998daa21bc280888e952f20e43dc4a9586361a52549ca1f0ee92a463098a8f8d0e2a363588a8b90462a264228842950315345404a878ba221ea542c49908612a0e52588229503008c010856714ff28bc3424a7d904e29ee414880e8dd31ba40944a798a9a159a53bc7b314eb204c4154a738ec629c636f875704611d26410874894c7298c3484a6f86561e1e37b878694db1bdc411868494d71b2c3504a698572299e010801f05ad299652f875294c70c5c16b886294c3168c3474a5f8de61ed252ec5ed0d45296e20884c708e6161252cc7c514af20a44244a55862e294e36c86908f5720843d54a518a4210442634a4f8d0a28b651687708ebb0dcc1e546e98e6e1ba43ae8230949b0ae41a582d2949721143f74a4987de159a523c54d0ac929162eb85d900ad290e2bb857508c217ec0354a418aee15d423083fa9473121451c4a3f847a173251ec1f10b56166a51dc6270b9928e614a808e946f1b3435e4a3588b61a82519c39d0736023a518c6350d921af2517c7e7145b20e44124a2b81de03b44fa4a298f02289e40987f4944b06a42bc4a23873a14dc3624a2187260cf250fc6f10fd5287607582f48d73170435c86a2943714cc298808e94331b840024a178af215cc2d881d0940700140dd8a02942b12cc258801894270db44fd4a118b8e1734135845b00d5283e320863f011d28363878a0b80ae282637187028dbb1b740024a078882172a502c0051407015c36e88310e01280641189ff908a1dea4fec7ef0b0927ee2fa85f300d527e61ae833c93ef0e1435849f583d207ac4f9c00500f61b84419870e93e31b8c4f7c70f00f527b6377883a93d719ec3408815108a208a4f4c3d90b89279e25684af0031) (ReplayFast.packedGroup 6 0x195c2e785c71329328e30888b311de14dc29a808f05221afc650c52f131e13d4365899a9663173c32f46078bf62cc2302c60500d2181a64fc2a100f631d43b147a790621e9a64ec9930c72265264dc2bf070a0cb264cc06700ca182264bc40d1927324c33f4c958e0e201439e870110621c3442486b30d5e09fc3ec838d00f62c54238818d061203ac3418c939752133a648c38d0a561aca647cbed13ed323628b854b1917119c2634c898d022a0c2c54bc185c20b740ad80dc948329040158576974300a40e189e69727117c24e4a31978228c445383731726179c4634aab8b662e62518ca3117421b3455583971911205e40b867a99132e845188399011d321e0e18574963300ec58c4c7d8c6e0e6c35f4a318a6a28c25e0c6cd17822e4c2f38ba118f9320e01d829103ed31f66428c7d0d8228c41cc8c82990b18dc640c3970d7d31f629b853519052f066408c7d0c6e18d43148ba1178214dc641c8c7011d2f063668ba10c6a18dc15b862f068a1b041d083990d261a4404784d70b5a230c45788a3116622fc2a682ff178132063668c7f8b662b5263ecba10d9a1af435f85350a6e0e5c1bb808f10a62c043504ba18d9a2e82519c08f146614dc3604a9383722a4c5ed4c7b919e023a63cc629132931de2a689c8957b103433d8abd0b0931d6418870c95272a4c169444587b211125d9c67b1766131a639c62f18951bde37b87c098e30ae41694bbb8d962eea637cc39098d31b651482f298d717542b24c698d8e1af2633c6d90ced319620688ea98c707942c64c618bca240a62fc68f18bb2ee43484c538c72314a3ddc8290f75316e41487e898b30dcc1714c4d90521cb25dacc4d10951ed65da87b498af1b3c3604c558d9e1a4a58bc6d9162d314e36786bc98a31b645864c4f90521ec25ffc37f17fd1e163cd8784989b289c2c24c4b8da21af2624c6cb0d81311e53b842a988b18e435e4c438c22171a620c31f07812ec617e8309176130fe1bf86b0987b103461dc4c70b0a30e651387c694db29b43f74c37864216da5dec0a1013e2ef25c2c09f013a2e1252bc54d0c2619ec3578a57103130d608b88da9827028404f85cf182619c2619c1f10b2d30c62d18596985f204c4084c2d881a30ae24c842a9853020402e80170346110c2e54c278a262f92612c1cd184716942bb4b27881a2c9a610c5ed1205307e309840d169b2d34357475d813e027418b875c896b004c00b84b4983b16942b94c1b85e2163260cc2f514560bca388c71100f52b3e567867e982f16842b94bbb86062eec4714c159052209c3434bbd8c222ef43394c138c4e240a608c0eb11e5303e42287c1181b14445d34c0b80f61c4c402873d031930263088672980f0c3c3414c05870a0afc3598bc705e9300e31c89028fbb1f7c3ee4c018c521b125ffc0e105e92ff604e809b063a13745f44bfb835215925fcc30311c52fde5a587d497eb173c339862912052fce2a68b7e97e319e42c34bef8d5e2fb632b8beb908621144054be981ae047a5f3c61317cb2d443574be38b56237a5f0c37f0d7d2f7e30886be97bb1b245d04bdb8372291a5ecc4db0f791bde37b88230cfd2f5e2d3867497ab18443574bd3840219625e8c5a30c9d2f3e377867e979b031416b4bcb83ca161a55ecabd102d2f261798bc790921dfe414877e978b21245e1c8290fe52f060dc82d31526292235bc3850d6d2efe1818682977b179c4814bbb813e027417e875c97730c8c2704bb78f922ed63ef878297671f0c41c881697432e844814bb1823a236a5d1cba3175f0c243414bad97461a0a377c6ef104d2eae1ae839e97532d2c4114ba39746208a5d3c0eb09952e9602c88590162037a5d1c0eb0dee1f042654b9d973a0b525d0c0a1013e18a42f38672973f0d141694b9d96961dba5cdc4b302792e6618d8690972f2d4c2b24b95945e15925c9c6c90d452e4636486a0971f14643574b8d81d6236a5c5c3ef150927b64f687e89713126432b4b878932197a5c2c37f070a0f1c1b188e69707035c1704b818b9e1a9a5bfc1e50b15030e3bd88450e5102ee44b8855012202ec0618a0494f729ec3964b7d89ae23ac1f788ee96eb18442ca4a1985fa0bdc15b8b748dc320cc37046e38dc60fac50c4a0d941a01ea5bdc0eb09992de620689fd8932195c405884513f92dde06082d496eb0c4c4714b738572239a5b8c70100ad2dbe1ca83c693e30fbc2b146df93e21c0a36ec6df0db92db620684c696d7031416a4b6980f6188438a87d3100d10061ec8459080117fe36b85fe96cf15344e6862713a92a9e1bb8aa696cb117c22e857296c718cc0fa8596957f107455f460d80b60174050860d0ced180e35086010c062d8a2ffc6a10bfe17f45b1c06b16c30ddc3524b5f86162d76020810c96b7144c4db4b5986e60b7a5abc2b307852d56010801f16712d4e517867e8ddb21bc3768ac68f7312ec376c7b90dda209433f4b5190922d2657a867e968b204c3d94b43951a19fa55fc6310b292a660ec859e94c70e1458f486b880607642ce47bd863a1a4a378c88b0f7a21ac379885b1532298c011801d0de12a6617e869090d71ef44458a9910d61b3c36c8893110e0bfc55f885e90d70bf44354b07951220d2550c4db0d292a6644587bd05fa218c43586d9110e1b3c449868905fa1bcc42d80e110aa213c00d8abf1531)) (q (ReplayFast.packedGroup 6 0x15c50dc25705a51e7e26a89970dae286c4cd40ff8cfe209441c88370a0e208c422877b056e0c0c6698611104e20a44248cc10fb220ac40987b30ee207fc476886f11622c5403d870f0e1a20cc41887030f3e1be466c85cf19fa26442d786710916152c35685050d360fd417a82d501fe010a1fac42f08620f3c1fa4cfd8bb6177402b4cd98d3a0d4c6854cd384fe09f41794cc1871a2b6e28f86b2943713d467f44d5820a266450d82fd063e0c4c48e894f056e301c41188450ef61f0426a8adb131a03ac17b81d91981332636f8a44998303ac66c85190c22184c26789930806167a56dca1b076e2b6a650c0c106a60b523cac38b14191356082899912f2286c18f891d0626253c6038823108a1f043bd882710521f6415b82fd064e23b4458899d093213544c680eb05ea0bdc13d84e589ca146c28b879489cb152c267818908121e5226ac9790932286c18f810509ca1b2c4cd8999123a0c4c4a78c071056204c3fa8811104a20e43b882b705fa07fc476886f19fa3284660865d0cae1b1412989950c72264c26a8cd503d63322661c14d05a9286e50d899d1986266c082899912f219fc41388290fb220ac409881109320d8c56d898d0a32152c0c383c105322e0432f4adb95b62652661ca1b020a330a384c0570fa61c22652cb49101d286e082899912f21b2c4cd867f1056208c40988450fea1f04665898d1436328e476886f116218444ca8639132610342c68585099a154c26385171455286e082899912f219fc41388290fb212640ff88b311de1b14287854b09ea061c4c78a1b054e32946518cd2999704144cc89790cfe20ac40987f51022209441c8771093207fc476886f19821b1430886570ba217642eb8995132218e46638993129e335415b830315b60d1416981bd0e861f4c384850700ad2b6e459887115b533163f9882910922e3a396ccc7129d041619081050e5a1a4265ac49917da2e3a4fec81110261f6a3f7c17707911cb619081051086266c396898d12f216c42d585b31322264c4cb840d13fa267459487f10fde20e44228837101633124fec40d0a9a210c4cd85d10d7e18444fe4ba18fde21144f3c80b17110416396898d064225e40ff88ed10de22c436786d90daa26744cb899b0932279c5c78849109620a440987730f62204432b85cf0ba2141c34d8991148a331c2d885750ae61c0c4a781a907c620cc15b82d908621bec16981050085279e367899d0db2265c3088613132616ac2cb81f113cd283e15b80eb06020bdc5db84ce93cf1b544cd88b310e22852396c32113ce32d419089e70d2225e468189e7141e26741908843133632c44c88ba1123a16ac6658993129e1264396484386c61a92396c3010a9a174432b880f101a202c4148839108a1fa439687f3106e210c2b28b210d3a1ac435782d10a8a0bc40834ccb86420d743a8821907852e8619084db0d25283e4f388b311de283a4f3cd03064225e436786d90daa26744cb899b093234144a782b71996136c3448ba113ce264a665cd070d2a16ac4c949e7916623bc438804919960eec4f38228999723bc4bc849919960a64687865c9743253c15b8979093222cc47788711a0e136c34480491a1e197432b82990ba208ac5d089909a1f202c42288430d5e34362898cfe9a170d4428280569a0f341c4c88d098b621a52683c5d10a9a195c40788199052206433d4d058daa266c19088b310e21d440e08a1589ea28544c74d03864223bc43886111a0634144cb85b3056619bc1e1867506c20d7c22f806a9a0b184435f899d0c262b5c4c94d038c2222cc43886cf0db226744cb8613132616ac2cb89e783e2279a225c3cf0895340637d86e18dc20012667cccf078d112e32c86570542112c3b583f30f471f4c3d14cc999920a84419876489ab208c422877b1056204c3fa82f70b1a038420184d4999317646644cd399a60a5a650c61119412826150805714121d923d0c8210f4133fe255898e99fb0bf419089990626253c3408823108a1dec41588131022209441c8837056e07fc476886f0d96266c2e88ca10c221a7432c865706a60d4424b80570e0620cc3b282a119f709cc13882f2994332843624cf98c262e3a67bc345016e0b5267ac8330f3d33ce2e785d119e3266c677c3630d4533b6057815301bd33ae0d181d499d3061c1e04ce7834a0cea672c61119c7100c2ca4ce194b22e9a583cb070d39337e41c88370d39337631c86c499b718443624cd9933214645f24cd783b20bda66ac1e90aaa161a669c23b1329334630a86170f2b01ec3ca838e999f32ec19e4ccd847a0cea665c33d19760f02664c7030e7e29140de80c105ad331e0e68750998b184c2e886590d3a0a641a283c29987194c34c86da941f1afc3608537141d33062978cbf89ea263a65ec303129d32ee0b98151032532e60c3854a996f2a0c33f4cb5932e32ce2d98690996316c43484caf868a1a72507ca0f132932b6413882910921aba655c6590d3a32a6566880c994f0d0c19d81551421329617e8303129e0d741e04ca3926e07cc4c986871056204c408828b0526328c4ce86131949328e49b81f313261a1c41188450f821dec41588130fea1ecc145829304da0764476886f1162329c30a8ca3131a10342c5842f0cf213345bd82f302da010c03d8c750df1328e149829119461b12653c811194b) (q (ReplayFast.packedGroup 6 0xac20047b38a262baa272c8271052212458f444b883a167a07fc4e501fe112c56b40ff81fe0c8427247b18bce1a8a3cac43f0b8903fe07f84e48e0306441e540ff81fe112c659447b890e11e433a44238cde11ec33b40ff932603fc1ca899d132e184c225837f0846266438082fd151d1c064c980ff072a26744cb861306fe1c044c8854d0d62212441487e9104e1a04181894f19e62fec3a8470181fe0e544ce837f0e021e52211c97908960c84658899119e6153407f8395133a184c1bf86b11092212c41488130fd21fcc40885631652108c32b479f83b22ada225c44b09cb266433f882710522124272472f887e18ec2e244e581fe0e544ce837f09ca2c7c4c644e586fe3434359444b889603fc1d58395133a22cc47783910726023c1bf88ed10de22c436c86d5132e266c3cf8cc7129e139441487c50f6216ac397859489cb20ec42484e50d611e7e07f8395133a1b644cb86d51336112c2d588b311de0e441c9808f06fe26442e8897909321e7c41487c50f662fb435847b396ea1ec6201841d131a1464263479f901e212432b8b1f16ea10744c6479593262a444cb444b81fe112c4cc8395133a0dfc33f88271052212458f86b31a1a26323bdc43f0911112e4c980ff07560ebc1ca899d07220dfc0ff88b311da21bc36c86d5132e266c30986b11092211c42588291072204c3f487b10fe620dc408844b132216c44bc84990cae173c2b9857507c6070c21881fd007e08a23b9c3011439112e3098b210a9a17445238b2903d6195c2b1869d04aa126422547719636152a082c1050d051cbe31d89948e5b0e2c358470f954a2e3a380c2fd06061cb2235c8290ee5109e0a883c4842317bc2e284590ae5041666f8824820705f419e40ff88d61c041088997056604144cc897901fe0c7c48e8313129e0bf42138103132d1c06421899a8dbf17a42f5806a842304144cc897901fe0c7c48e8313129e301c41188450ef620ac4098811104a20e43b882fd08d607fc1088700843f08d419d421181fe0c7c213846b0c22184c4c986df13361c3c10f82110b2d1c3e1b188ef199d1b7e2138105133203fc18f891d0626253c6038827105221244128839106e23b443788b109cb186430d870f19821b7c66c40ff820a2664213846b12f223b443788b111de21c433f8825104e20e441488370ee21f6442484e5132e0acc1e183c9068a0d741b1836106be061c4a7899b00d60adc18180ff05a61a7422382571982141c3588b150f291c0e63a807a89cb04144cc89790cfe208c422877b104e20a442487d91056204c408842708d623b443788b1093213944a782b706061c0c32b865d053233ec1e183c906c6061c4cd854b0a3a1c3a381c105133225e433f882b1026204424c882710522124213846b11da21bc45886110c3618644ca87030532197c2e78cf10e1f33042838cc88e0722cc477887107860d8c1b08a11133608f450a44e588d622cc477887106ba0f0c1e28299054e0ab432e865f13f218442e7817302a22654047806b086e171226ac2610481109e082899912f2267426a831f123a0c4c4a78c07105a1f7c3978823108a1f043bd882710521f6441588131022209441c877105fa11ac15b8bdf116623bc4388049064e07fc47688b10e02265c1598703131a03ac17a82f704f607642728427068a0b4c0d482250b52264c386c40d0999109e1e381870d82042c2878427099d1c0e3608c7d0a6a28ca380c2b7123a23b443784990cae19742e7825319f60a843b288330e0633c46508a4489ab04144cc8701129e0c0c340882710521f64235897909aa0d8c4cd870d0b9e1c3c4cb82b30792061c63c86c30ce6143c245854a8e1f25e4082899908d613541b1899b0e1a173c380894f056e0c0c340882510721dc41a282d303520d7c477887106c201ac41188450f8220ac40987f5199617444c68991132a328c2e284590af11c364bc810513321c044a783030d02209c41487d91056204c4088825107220dc235870d132e0acc65783c28e1b12645c38657053218441e486c3030e2cca380c105133211ac4bc835d09ab0f0c1e282990566061c4cb84990cfe20ac4138813105220443ec865d0a96184428786c288d704144cc897909aa265c15986d10dae26744cd879f05fa0c7c189891d129e040e380867f104a20e428382b7104e20a44248cc10ee223b443788b102061ac4357838b0a3a1c32081c2b70cfe209c41488491982208c422877b1056204c3d9882510721dc44cb80ff0e1e11ac238842f0d36040c16a470f856e334c28388ed10de22c4386c07b0e1e20cc3818cfe8e0319fc4138829109233044128839106e23b443788b119b21c04418870d0fce1ac4357838b0a3a01ea3f3c86f11da19fc4128839106e336438088310e1a0adc41388291092330441188450ef620ac40987b31162184407f8cd30a9201ec30e8471132610bc2d4810119ae165a3cfc105133213544cb86d7133619fc4138829104a20e43b888370da22674476886f11621e7c4c685190a0e32543f3894f056e0c0c68147e789aa265c368899d0dae266c082899912f219fc413882910921e7c4c68b1f071623b445885190a0e32545c78cc10fb2209441c88370fce21bc1ae8b3f198e061c4c88b150a9633f403d84930d3a1c5402b87d304aa201c52386209a07336467fc5050d36) (ReplayFast.packedGroup 6 0x251c68ec86111be345c4a04ced9a3a0ae425b8ced102a1c543ea876f0e3233cc69684ca99db13cc27b81b90a9e154469288d1121a223c4f28b1f109234bc2358b47125a132c18580e519da31c2692cd0b03722c7c424846b1a4934be26e8d1e9a5b19f437881b9057213dc27982ff174e03b463882d701960d1c38f87049a5705b46798035070e1abc23887070e061c84694c2b909ee13cc5b8834705b231c4052830b0195347668e838513c934761c28d0a9a2712642174d0b912a244c68b89d899e7026404a854a8973342c1bf8d1d097233ca66cc2b70f35327647b8011001a003c3ef44b98972344c66c8937129e266415c830d0d0620943cd8c9d0d79336666c84f11a4f21dc45c88f5127626dc0dc830d0d06341c41244b98972344e6898990897312e449b894f133606e415c8c69193a20543b78d2585fe348e5778c70993b153464e44b989e224ec4a989b903720ae46348d23102a1f943b784b89a4715344d88639136515a615f879a89731a8435285cf068a15a425c82d89a3b34746794d2185721e6a68ecd1b1992347268fc3230d25347627889bb135e21dc45c88f51276254c35981b9108e0bfc6834d0b8d82342c6794ceb99d6049a685ccdf1a16346e4cd8d1990e223bc4ca8d178d421a9468ac37713f5342e6858d1389e226ba688ca89151d1c9639287109a1713c46854d0f8f36211a686c5cf0d411cf60c686e70e79342e66489bb12760bfc0dc88f5117221dc6838847151d341e15c8b0b0f360b5c638854f0aa2031c05f83470dba13fc5b84d058a9a1e6a681c9530a22254267fc825199d33f64cc84f1136d33ce4b284f112d133c64ce8cef89e226ea676c347140933ae39a89ee99bf253c66cc4f112a5335e58a84ff141933464248af5199f1a0c665c307060624c2664ccc90a2614644cf4cc9935a14444dd4cc7857e0bca65dc4f5136d329e11e8ca69967125c2488a0c994703641b882de994303ac2674c9586120c1c48a4c89862201041064c7989ea26ea303c60700d631d61fc857897f70a3c14981a697e707d42cf4b93847a1b7c2e34b338dbe1712595c08d08fe1734130823e96372a3c4b74b1389ea26ca56ac0890a7d2a3e1c286b2948b1264020842e9473271c4a48bf313a114f6014802705c114e629e808b0a7128ce04380830a81235e33186690b89234e5db82f6919f060407c404b8136012a465c4f5135d231e0758920918713d44cf485390a61a741a588bf89ea254a45dc25b0b8d22de27a87de9137004c44d48b38b7a165a457c34b0ba2227c595869c915700f401d859e914f1714130860e9147171c2bc88918346224244fc1b91499226e068889985c20b7c13381d284c3171413085cc912309740e8485993d20fe422185c490a713d44b4484f836e291a00cc889003120e643a8838906721c44194831912220c2410c88d1041207e44a881e903b221440e481b90da206a40bc865102d204e42e8812900b220440247fb90fa1fea3f1c8610fc51f8643487e08fbf21e43ef408f90b2023a3e9c8590fa51f3642b87cc806f009401b402d90a200b23ccc01b0f31209e0148826809700940254049804a0122022c0930089010e0498042808f024c0234045805e0112021c02f0085011e0178046811f214c04740118022023a007c00f011d0036006808e8033232c00c4839916e0062419c8b3003120c646980189043233c00c481f91ae006240ec8c70031206e4578018902f229c00c4813913e0062402c8c300311fee45f80188fc7228c00c47e1915600623efc8bb00311f4e44d80188f9b226400c4085810a0062041c083003100f601e8018807700ec00c4037806e0062016c02d00311e664278018810f021c00c40398072006202bc79900ad1db63cc876c80f71f4c03d46ff8fa61bfa383c8050e0d1b9e40286e6800b20140024769900a1da22abc8210aad1b9641086e48e8320843a0472590421c9238fc8210e3d1bf641086fc8f9320cc3fd475990661d6239fc8330e7d1c76419871c8eaf20c43ab474590621d123cdc839102d1e2641c87cc8ec320e43c440ab8f3602aa398c79b0e611c663ef87c88503204c140467b903e19ea38ac81d0cf51c4e40d867a8aaf1f842ab470b8fc6155a140c761050102ae38c80aa80f71c5403d47078e2601ea02bc70b00ad1c1638280568dcf1c1c02b40058dce0012372c6e5000928ae3098cd0942b00c451549f5806627d2508c54d1911183604f860c908b1b1c35048378b622b52414c303162503c601880f08547025c15142a5812e0a920c6c0950319032e00f80ca819b007c06642a1812e0a820dfc021037d06f601081bc83db00cc0f64413806a104a20bc035082d105601a841487e7008c1f94045803a0112021c01d0085011e00e80468193007c064482784ba33aa408c6d519dd1fd618b87508fe70c4c663475d8daa1d723f4c0a11725127e050849e883f00f420f4421807a10821ffc02b07fd012e01b804a89430284250449d8142127206dc02701b5037601380dc81bf009c06f42b5813e0ad2024c0370091064e04e81928fcf00f451c40f7807203da0fdc03b03f507de01d81f681f300e407c43fb80560fea0ebc02903ad07e601d81f883fb00ec0fe43fd80560ff20eac02903a9074e01481d283a300a40e847c5813a32ea3e0c02719d9111622c84448803)))) (q (q (ReplayFast.packedGroup 6 0x1dfc5a388190996131c1ea84ff16e20bcc0ee80ed0db929c6447890d11a203ec66b8a358d0620945858d271b2620b43ee882315120b441c4838714e112e666f84b9146a342a6d4c8150fca15926d3c5430855335e1c28da494e329c40c68cd69b4b0ae434188251616349c5338823151220ac56f86b10d66147c28e8da11a45368e04980970419368613a827d040d1c2e13c8a0c87a31e6c25d83d10e150b46341882315121acc28e851f0d6220945858d930ec22a5c0da81ab0372008415c84ff1ad21c244f7879b0c3e09e438583d106560b4425d4d9987a21e6a691cd6913dd341e0dc8d069a3b0ae446689091a3a1dbc4ff878705ea1c94054832c9a3b0ae46c982d5017e233448487251a3a1df2392c2f519a61c940784d1d8ec20cb4576832a94e335a439d4a359a3a0bfc68e8a711b32348c28785190d5a368c15c86a5068a31c43b78787065a048427784ab146a21d45534d239b42348c6d28b850d4a1acc1a2884908d631c26d2cda1151e2d8415c8849108e213423587dd14ce33cc683885113f623126d0c6a3068a31c4688876e9b3f0fbc2b54d9983721a84691cd9d1a46308447d4d2396c2180c6cf4a7194e227dc424846b1a4529c64fb8d1d036a06e40108a710a32147c424884b08d630bc6c986a11b422d846cc8da3895623ca6d0c5cf10a2215c43e85f71b2e22226cdc8751a3e2172538cd1d0d5e21242358d271b36348c1c486af00ea01b4424846b1a4e364c15c8a67108e1d840d586a5068a0cac27f8a7116e1367e4fd89be9b370e146cd4d9d90fa17b44424d9b89ce34743578849108e1d842358d9305721a941a28c7105aa0cb40dc80bf02521cdc1bb8d9b11f630843504d9b837221242358d930572299c4258c2f1b3621242358d930572299c42b84ff0dcd366e3508d998b9e2c0430188bd11f227046cbc6590cae0a746594d958466171a6c9c2b90692031c16a4d918022003401d4d8f8082082a6afc5770ae606846af4d8d8bca361a6c5c4931b1301042184d878b4215d26c2c5d3092e195a229c1b90a9a2f6c30f84529b0706e46c0ca4f18e135fe2e783e30ad535f60dc856a99bf12e466f84a5133535ee4ee8613139d3556252899c99bf129468c4aed84f22bb225ccd550972337a6bbc5531a3715544f94cf18c4e165225ccd55097233c2395c5ed13b112e66aa84b91aea346c3954d698a0613fc5054d5d861a349e15c8d5c9a37346c2788d271ad226ba693c67d1a4d355e2798a0a8e57356c6bb8a8f0a26263c4db872b1aad35e630989f68e57144c2a28d79037223d445c887706160314683872b16be25f26bbccfd1aee144c43c4d779aee21e26abcd57135d35e64908d1f89b6347a6bbcd7709e226446a489949aef35dc17e830b0d26136c278891c9aef06e4424846b05720b5c533884d0fba211c6bc84db19e634640628d769af3212423582b905ae299c42386931a32031419188d91aef22746834d75927613c449b4d738b9e2e1a229c56713de114c5054d718bc2015c3ff4d6f879e105a6b6c4d70d1d35ae47e88c1141935a66ab89b89acf2a945474d65830e0f1a6b1c1a90ae935862bb85731abf09a40e84b6596ca12726aec347036a0b4a6aac4a30971155e4e98499130512e625c85571aaa356e4cd8d5989e226e26aacd551aaf35244d94d559a92354e27889949aa329643574d2989e2265a2abc4b91992155c69489ab13ca35345478849168e2e9c34784dd1259353e547838505fe07946a34d4d8b5a168c4ee89cf1a97307c4c44d299a5227646a4c5ed0d41351e5e38cc69a8b16b42ba4d4386461a5a694ccc91a7234a443c4d41870a0bd2694cd291a3934fe42386ae9a7b121420f4d299a5234ac2fb86a09a5319f45478849109621345a38c2f0fba131c2658cf3006a100c3788d3709321024206854b1a5213dc279816319da184432e829d053e283269bc98310da23ac68b4d2b93a6241c4448d169a53220447f8d17139133b62d185948aaf12dc25c8559199233b44dc895f13c226ac4a389e505720c34341882510462c2c3cd8a890aad33b66928ced1a1533fe36e871b09ee13cc69481b516e133b669c8d1d199233fc676884915ea34da676cced1616156468a8879096e155e1868a690d660e1c1c486af0d06208c4168b4b0fba131c2658cf3006a0f542bf84711a561c440d5855699ff0ae469e89450f3633fa69ec2b90f3633b64128d3691ef11dc24e44b9897223dc4e24b9f853a197247bc87d11f6345c4df44b98a720c9c25c84b7199233b447b89b912be278444789ab128e279454581b9173d23de47b8d3990ea34e247bc8f71a4934ee1c48387141934de68a8a8b861a1a0a47bccc91a162a2c43cc87911ee34da545ca8b1a392e7e4128823105a2c2c5a58a890fba131c2658d2b0d652a2e68a830d0d062a2c5cf4d15911a242c68b89d4973f1acc1bf81b9057212dc69e8d15161634ec68b809d013e242c1e3830d173d34ee359801b111a0c3434188231a7620b268ac8250cfe1a94350888d1216345269ec6b313aa220c1868683104a208c4168b0b1a772d2c3ee84c71a56132a676ccc919da21d44d58d3991e6345c4d24ced99da21e447b89b91a6f345c4d94d35819600143904d338b4e1a42676cced1a6334944af4d2d90920afc40c4d2591c6219468b8958824b04945024ced99da) (ReplayFast.packedGroup 6 0x132c3cd84c701ca03a41ea80fd053a33fc0d581db040d03f64ed830b12122334445884d0fba21242358cb309e6152c5b880fd1bde1b72701cb5100e537e66fc80729c0312640a4854a9bff212423583d09bfb0e1450e4dfb8bda27526fcc84915ea2a2a224c44909d101ce0398a8e9bef01042164df580822aca6f9c3d5098d36c625289b69b5b06e44e24d75894a24ea6b7c4991abb195c32e82530541355e0208d13885e35bc2184a35806a00bc68988ac908307943408a01198d01ce0398545894a128c66443d1857237ca039c4b90a8a01cc6ba86b30d5e28d418583d1133621bc47688b11332263c60386d7108220944cb8b0b0c322ddc6ab8dcc87a313c44db850309fe0f4251ac6b30d5e28d44cd886f11da22c44cc898f061a1b5c4cb86190d0237344128b0b1aba13dc6ab4a358d6613c428184ff10ee22e447a89b7061a2a2c57a8dac80e7144c28e8877117223d449d898f136e01cc4208a351ad237322a2c4b90a8a2a3a534c5ed0d4d0f46062830b0d660e1c1c482b9180e2104412882d152e2c2c3ee8a6905ae33cc0dc81ab1b621c2459783d09be70d246614dcf831a32cc2a545458a32151425589389a3b0cc4196824b04f2348a2a2c5191a3a373c1858545018a37cc0498909021a2bf45454df38a3201cc25589a89a3b14646e7851909ce347425588f09be323a4201842e9a3b146428e851f1be2278444588cd070a0bfc4fb8d1d068e35a436b89ef0c36276a039c51d0a3e36c41c380729be30ae4545882313fe0e1451a803100660bea51ac30d151620945858a69146937be0d582d69bdb17b42bc4b7785720d245bb42d19b4a0caa039c0c50616147428f82b9180e36c4412807316160b4416b4205840a16326d8c0c50616301c4208825105a2c2c57d8a691a4600c401781089b4b08b42e34a35861a28d46d24dab861a1a0c5168d9290830c346d844b9897221046d588be9bd70d3434e824d065537a66f28c9a973f186c5cf4dcd87120e1c4f74ab3956611c4217484f8bba213a6a0c2bf1a8136ae42084b90a0212944a74ab783ca2ada698c513151d305622b849c95db238c0068011001e205a537c1630319210625c8dab18f236ac25c8a6f05fe36ac25c884114df13d449d48419b5612e41c2850709ea21dc45c88f51b921a0c4db8a6f0ede1de454488411b9a1aca537c4f511ea22e443b85071bce0ae41a5832718e2349c0d58d2f12422bb43598847159a1d84429832d065611545374a4f936e23d443b8a4f182a34c26f3c4f50a02263a5adc83b106a2bd4544868316b61aca6e9c9930c26265a6d5cdab1ba635526f2c169015204a26f1c40d18c537862468409085d377e0b681650215377613b82309bb705346ecca4f05a9374e6d584b9070a374c25289369baf003c3f1470b857220944118b0b0ec22a24638832b0d62095c3854dd5801e20826e9c4a51ba129be3848dd48dd3139c15c834b0dd2139c15c834b0d3a14145378db91ba6375a6eacdb30ebe37526e9cdd31052222a374c83b106a11ac3c38a8918e2349c16a832d06561ac435981ab014e09e428f86e89baf1acc424884708d61d845338c71065a0cac5b881ab1b661d5c6eac0750461374e6e48dcd0d0623326e8c2ff0a0e23b443784e705720d2c6e886b31092211c235877f0ec20bd419681690a0a36ca6e8c5191b9f12ac4c64aed8a3a147c15c834b1b9a20ec41a846b0f0e2a2416a832d06561ac405c8aec9b9b147428f82b906961a742828a6f14161c244f787fd1b9a1ac4424884708d61d846d9832c9b9b0ae41a582790c360cac2ef878b08d6227a537c2b914dd372e476886f09ce266418686831b930ae41a5882510462c2c3b08a890a0e0cb435985050a3e36ca6e3c199049208c24f6c9ed0d39371605284ca9b7f282c6df89ee9b871cec4f7818d1b8312342a54dbf8a3a2acc6dec5050e7a152a6ddc01f003a1bcc0844db9894a23b26dbc43111d11dde3bb8afb021134c63c585050a0e0e1c1c482b9069631c46938db303561c24698832e9b5b0e1c1c48dac9b6b31c469381ab140936b634188251616349c50589ef0a3a36b26d9c2b91a4e0b5437380a70e6e04a26d6c8490fb21cec6d689ee9b63293c6ae4dad956606342a54c8d831a32326d5c501097134c63af823094df349c1268a6f0edd337e270869295d314a45744b5f88e2131a25cc4b91a612cf64ad861312ad1b8e1f7842c858b2c4440a8567058a1b8a588c5510a9e1b82538c519099512e666f84b9128e2794538892d018a0ae41858dab13c22c4416a877715f61dbc54483850d6615145af89888eeb1ddc57d8775168a031402083ef167a2d7a588c0c5061636b41c28b11135614646708b1e962306e44e28d47035212dc58886b110921eec25d83e30aed2c463088daf139e184c4ee8b1113ad36be676841b1481351e2d685a313ba273c30981e51a8e1ac26d6c30b018a0ae416b876f151227fc1a3888f121a23441c286b30d62147c28e8cd31a4536ae062830b121a234415c8c07104a2c2c16b838505a135360d2823e94e3251c17f8a7099af1dbc5448b1f095626aa538c94714e227841918cd70372271468f89ab0a3235343484cd79b56335c6384dab928e29c44f0876f1512347c685ca631355335e4a38a7113c20d1c1a4888f121a234415c8d1f135614641c286b31092)) (q (ReplayFast.packedGroup 6 0x384604c80970cb9383e1c38e0d8c361ac256ec60115b9382e6d181b911f13826588879a9c0f00d401884cc9c0b1be40224e03841a082413882a29bff36d46e84df982c206ac6fc4dfb893214142a585070dd137e628084f5129e12944a94df3853e197a6e8c5070a0a2dc26dac34d1b63176434e4bd3964217445e98a469b570d3434e4b6b8416082412782a287ab20243104161835612e44af86d50356257c4b084b916d60f544ae894f1262238445288630dae256c0b08da78a2614644a984ab12a1347615f82f50e4a02a468e4d83870a2a420b0c4990cfe20b43ee8823151220ac56f8c2f09fe1acc357850302c2186469d829f1912095c32f4d3583ca331a683c55503be161a67fcd1110452dae0d5895d0cfe208c54489610e57151454743d5835625320b0c6b30d5e152c1c483870c3205240b041ab80e60f540d5469f8a0226721eac501133a129463c41ab80e612e44f286d50355076e3d4842a835701cc4a4891111aa224c4f1830d03b6267454588250356341c4e341ab80e627940ed81ab1292278c545882310562d144128b0b07aa2672223c49913150f564f289491b561cac4ec830d1226244446a8893112a0ae45348345154e0b4c16a8447035202fc6da8579102a0f541f18da7131506ae03984b90dae06aa1a4c9e907f506ae4ce81ab09e212ac4dd41ab93be25244f1899d1516208c4128b0b105a1f741a4892f169626b426580e113b229a41db81ab13150d2615c834916d5076e03989e509721b5c0ed4405880a131a0edc54503b50d261a28d7483b701cc4f18949061a1a044128b0b1046279415c81db0d3e271c0dc8d8305ae0d245a584b711aa224c2518815135a153c2a88dc51a691a7e0398949094a0c3434088251616208c03989bb129233fc5a5891111aa224c15c84f7102a131c1ea84f313b229a41a282d51b8a36d20edc0731292278c1868681104a2c2c41184b71222235444982b903b6271c0dc82d7094a26ec34f8cff894626b234fc0b916960ae440a84cb0a9e154467f41db80e6278c4a4830d13be1a044158b45104a2c2c4f282b90972076c6d883450d3e28941694dcf814a03c20edc3e303b6262a6d8c0731b61372e139820a9b9311446be4db193ca35d653489d8833f067c11840fd8bae195a039c0fd00e635d428089369aeb01cc07e84f51ae901ce07e8073070a140427a8dd1131d35661fd857896d70c2c5b54cd18a0223b25dac61d08162ed459740738a8a01ca429c29f0bb21962039c0fd06960ae419384a51ab201cc5478849108e21343bf8acd0ec21f7428388530a0a13d42ec887711ea2dc43998db1065a37946684db18a0a13d447a887714161cec45c8389070e373a268cb4709a101ce25c807301fa129436c8dad89ea26d26acc34b05720c2c2838a8f109211ac5a382d514ce02e428284f5094622e447a88c31b6a37cc40c4d4f813232ca66bc7090372177e3fe85de8f532d2c3d6416199e6302c2a540fd80e612e407e86d5128d03f603984b901fa1b544cd8d590db22774447890d11a2335c424816105fe1ea20b0c84d0fba212c61788470ec221245a3877f111e243446882b91a9e24b419181611312126427f865d0a96140c14e829f1416370c1c4816319a10586496888f121a234415c86110c32186c4eb83850096262424c84ff0a96140c0c38c0b02c60584265832d066226ac1a3822d09b61c242e6811d0ebe11040798231032a20c26a7c84b185e212423587bb05720c2c06282d7035206e425d89c507c615e42bb85cf0b4626244e78d478932184c32b4cd78db22774447890d11a22a3c28f851d070a0bfc4fb8cd70c36349c6914cd185fe0bd2646c4990cb9105e1f2841681fb129407e89b90a2601cc25c86d913ba334449684dd0646353c424884d08d61f74025898909321a541c282ff1a8e36b449682b905ae02dc6464d4f894a03f469889b899a31b644ee8513111e243446884b71a6221242358c4f168e262402084991b1210bc25184a9094e0f3c4d58831099606540728cfe9973153440c4c8d9972047a552c54b09e61ba60c48a0c81fb01cc36a84b880e701cc374894505fe03f2527c5e50ae503f607e870b8a02266207ec94501fa32ea374cccb154a01cc37488a110be23741c286b315e2147c341850706962094566869d0a0a1c2a374c0730a021ba41c284f51b96263a374c073151e144c07e8a4f0d0621dc47a8dc881fb141c25b83850dd101ce0398cd1128a0bfc07e4b418af229be44885ca8357126402584df1682152a07ec4b900e603f4668894513c2266442481ab1212233444587a98a3a147c2358d270efe0ae41c282f303c2348a0d5c94513321b5c4ed82b9035626644a2884908d6364c6938909111621343ee877f0572261c24c8d690a961cec0c6838902c60bd20d5c84908d61eec06282d7035206e44e184bb07c637ec2bc40fd81fa144c0d58db083b712646c441ab81fa144c6fc8d7481fb01cc2528e03128a278407e8d4f139903f625c86d701fa25144ed81ab094626a20d5c9b7108e0ae43cd857d1212222c4248b47098e0f5417f8849168e131c265884d0fba11ac6938dff09e6282c39d87a90356105424c8a6f0a9506ae42687dd10922d1c03b8c8c81fb12e436b8945136e12dc25189db109211ac1858d2716ee2424466888b168e1d3c42382b91352) (q (ReplayFast.packedGroup 6 0x214400d8683104a208c3b08a8913fe2c7c56d86b115e23472272c009000e002c62c8817060622541c282bf004e00944198073063e2ad417a80e10236136434184e510e915ee0058009000e2084418857b0e5620ca2bdc895000e0024005883110420c2462c8817070a0afc0158029018a2ad4179886115de21f42fb8d870af620142d78e6290c3002c004800710420c2440b8895070a00ac0148019152221846fc8881184621f2577c68510da20941f78a97097521861848385057e215c428801b180e20944118a8913fe2a3c3588af105ea05bc66980e31c1227ba395c895001600240038c59102e301c4118a890e5512e600380090016395c4188169112a316440b84b910c20c045d6883910e313c4251883290c3001c004800b1cae20c425c86d510ba2bbc26e84f110e112e60b48895000e00240058e571062316440b86d510d20afc25c830105fe366c430851915ae2014436840d176620dc2a6887c8973001c004800b1cae20c436a8169112a1f7c252887118b2205c4348385057e12e4062885d1b360c8c3488df9163e16c456b884910fa32e44024bad90d20e1415f85191cb12bbe0138025000e0c8c68f811f110b046c0c780f889731b5400480070016316440b82bf112a221442e84b90efa2c2c57744b9912a0c8c36a8c59070a0afc012802905ea0bcc07081d91d4a233c1dc82210971233e36a86a4910b1b5400480070016316440b82bf15de0024003800b0fbe0e1415f876f13fe0bd407584ab107114f60ee823082d3001c004800b02d2395c41843a58f0a0bda0b4c8850d961afc0b48007110a2eb446783a50a7a2234004800b18b2205c180885d1d4a1b2c74e886115ae0bf40128029072e07f41d68220874b22140b48bad10ea001c46786cb0a1e002c0048c59102e0adc35f837f074a396440943a58d4a009c01283a5074204525d6c6cb1ce505a644286bd0012001c0058bad102e1b3c410853d0d0220944118b0b0ec227fc0b486c49d1f03bc2654e57801600240038db38a0220cc25288b682d3002c00480070d9620c415b8857004a006c014837f072a0eac1d782f305ea21a40ec834b0a0e0884196850509ea1f8c0b48db2975b009c01482e105c63a9c1d086c2910b221472b8865001600240038e8f10420e6475588751d5a1b0428780270016002400380290a7a0b8418a8bad10253ab675388649d5721941cc85371d4e1b02754c6e70f220d52753c02700520b841db82e29caf002c0048007110a0e6472b88390a6e1b043658831095622da72bce5711093a8e29986c09caf3a3c3088e5700160024003882106061a144118b4b1056289c42b801b10da2db42068517099a16142c6855314293a3e1cc800b0012001c36786c10a1e14dc0c0817710ea3a944098ba70f8e1f2c513878501d61b3c308800b0012001c7518817056e0c0417b8ea710c22b5c41b880510fa3a3c2c2840d10d93a9e0f28e569d4b009c012832302293a8e01380291d35398640a8822910b22147304ae183ca0c1c57086809d430e5474fc36306753166013802918b114f617e83030a793a7617e82ff0a7b14f44324e9b862e0b8274cc35d06750a2614482b495b70e2456d4e97861e28b274accfb0cb93a4e30c85290d693a4624c881a9d1f002c00480070a9a207431c88809d1b186428e86ae8eef14a43bb4e8b83e60a9c14b4e8986960412567cacf0d393a1e1f7881a9d0b27bc741c38b19a61ac2740c23b0b8d39fe2848b709cf700940148e7a972b06e45ca86809cfb060c0be833e9cf70acc1154c098a9a0794663877d0f022c0c56f8b45144e158c10584310b0e173c14c848b181139e62a785510db91dd60dc877505ad2a6e0dc83ef15360b5a577caef05a939de19286929ceb184c6554e738d7e14dc29a8397011d39c619186949cdf048464d4b9d818a2e745d34e6d8daa1a42735c5e70b8939a63cd8e678f862e9a732c6390d7d398e0f287e2910b19044424e61811e18fc4424c57872a315a72fc7f70e32328272ec5d10031396e1f883eb1409396607582f50f061c645d34e57910218e44424e558be217bc0354e5383ca154c17b80ed0dc9394606b82de9c9f0d141714e4d899a30e661c858a9c9710340208b7b0f5210ba724c40f082227ca723c37906f601aa722c5171941390e3cd877c9c830adc2a68bdb03ca1f9452589ff0b0e0bdc179816d145538fe32b8a7d0d0138f60e685749c772c0c4064e398aca38de33c82d29c6b07342f885ef05ba0b840ad806a940706cc5014e3386a2177434e4bd38aa20aec3cd42ed8c262f4c358854d1c66203c5e18b2105da2062717c0351c5d38ce3098bd30d5e17442a1865697a7184c2a685d11092211c4258c5b17862b346178a470ac629e45908bd30d3a384432c825508a209c40a78a089c6312ac47a4e2f941638a2716c9ff102a0bd4179855301c6039c4fa4e2b862a1d42714c46f1c4f05c44f74e2585ea09ec17b4e2381720af416a4e21801e004401c4db78c4e165a60bc3f9182d2d3604c80931b6d11262248d3a85630ac43394a2d818a301c51682d48eef18642048b4c8337066c0de46f1803e00743788a670eee216a70fc5d10cbd099613282b49c3b174432b45df8e12177a70dce1913dd0b1607182c49c332c4440a4e1787ba385623e841e95372a6c25d4e13805e00cc45e81b90411) (ReplayFast.packedGroup 6 0x383275ec5ab15293aee5a584c682a3054409f4ceb89d205ac0a28cea9d7327ec1bd86a49d6f07cc2cb4eb58a6e3ace1cc86c09d631b2c757c64519013ab62d4860e9d57008c010856a8f9f1f3c16086e49d4f157471b4a99870a27dc179861115313a9606880d9027d3a7646d800f002200344094e9197420bcc17a81e501d624925d0c9a31a6a259a275c1d90b6223ec2d588ff11d616cc4838ba10b66016c02e85b10c12183c2d5807f010231a40fe8017034a13ac2e64ba18b9e15343088ba10b0d3a1e04f809b044a1a3411043a1868a0dfc04f809b06c60e8447382b718e20bcc0d481b91cf7076411088de9ce70f3c2634e6380fe01f404084a5098e144464e4e478b8e240a003c0071c8d38860038e2095bb001c56e4e55800e395271ac0071c6936460038d908c0f001c3034d17800e345a5c9c0071725329e0038ca6810b001c0424a33800e28ca599c0071665020e00380828073001c01c4087800e021a01dc007007500f6003803c9157001c45546df800e1b7a5e0c00717812c060038b008c07001c3014aa7800e2a9a2ffc0070bfd290e0038a42942f001c50b406b800e01aa4fdc00713f5284e0038a129cb3153440a4e4185fe390272bc5230d5d38be22c84429c4f2d443594dc98c22167a6d9c25d047d361e0038d86919f0dcc46786a69b630c0c15b8ab09b3b11a471348cf903a001c2f687d313f60dec2f380190bea173c4674d9b8c72167a467c6a50d96233a6c3c6110c2622ac4024d738c26126464748cf86f6207c6b988cf104135ce33f8007007600f4412882316062a246b987e113ee1844309859f100935ce1bd8d730626074c17181530d4a0eac5714d738ff61d4465181a910663a1c2b54d1d8662280e0ce81ec87e30fc41f58a029973189c2cc4c59899a11bc2654a0583c636842c341ad836e06b45024c2383660aec16b4bad81d6041a440c0c511012ea62d9869696af18f4740488187de2a744404b35881a2bbe28884c69537149c3594a2d8c521afa44ac35301820b6a446c529165d222614986be910306e454d8679149121f61f3854f0acd21d629184ca90db148c35948698a22132a432c6cf0d21215e24385c490a318fc29886c482cf05940b386b2905f1b1433186c089d713ac22147cf85861e6a3b3c7490ecd1e761f784ba8eeb0da4171473989721c42395c741037913ee237858489731d240f6444d84760e6c1a141698a52102426340c397522db2055c54f0dc9018e28786bc803716ac34a400b89561f7a004cd0d0ac5001e25c80070012002c72b883106c6006c467888c805703143ba40298212030c17b402783ca1034507401b8972009c014801b10ca0d74171402583ee167a00dc4b902d222540058009000e00943f180ab10fa1cac4188303056e215c428802b0016002400d800700521a04412882b10462b346178a8913fe218422688810aee16842bc886d0032173c272869d06a6018c30c8cd313de282c27d85090fbe1294419444d86061a0441189ff151220ac5138825159a0adc42b802b0016002400d800700520794179838b103a15e42e785e50d3a00641a983510c2638fc357858d089a38ba395c00b0012001c3f180ab10fa367401580290af102ae193800b0012001c055883106c61cac3e7878d0e7206e418182b70d0220944158823105a2c0c5858adf151227fc3ee82d705a6052c1ad805504a209641068b951afa153c430879d19120fbc214818d0a96144c286479d8f3a1be402280c507e51cae0038009001606e418182b710ae214400d8681104a208c5858789151227fc16b82d310c21cac5ca85510a9e1b7405380bf014a20cc71284a50e061f7c28986af08da13a2395c14b000e0024005883110ae006c2e7825906b61e4c38485d311121b5c35140ab83720c0c15b832710ae006c3408825104620bc5818acd16162a244ff8e3305ae0b4c1a9885d16e21ccc430872b0172049c0554861871a0bd40b786b290bb176c6e4472b860606e415b8681104a2c2c169835305ae2b34719882d0fba208c4ff8a891606215c428801b0d362e546be85510a9e114436e80a51c4a36fa012c00b0012001c6d9802481570adc428801b0f362f4c2a786dd01c602e405544e586a236c21dfc38d011f039c17a406390ae214400d86af0d62195c0b8838b091e1254506406197521332012c4b902d222540058009000e20c40128813000e00240058303064e1a044118b4b00c220cc25287df0a262e9c251883880c30c0c340882516160adc42b801b018a28b416b82550a0613fc02fc35b0dce1e42012c3030d02002c0048007063e1cac00c84b906c60c0c15b867d00c2017c0138025005220ac411882d185e27fc3ee84e5022a061c0c7806305320eb415383bf067a0cec120808f14ba04fc21f885d044e16d431d886d1ae6171242ec2990016002400381fd0c7617142e78e910cbd018e0058009000e1cac00c84b906c6018402f802500c600a4110822b03b20bcc1bf833d067604fc1458241011e07f421f863b0b2621b42508b3509111cae25c8363004a002401482b31cf615ec11085a9072207f22bdc6d716ad139641189ff09720d8c18182b7000e038417a837f067a05e407c800700be0d8c19e8179095604fa25cc16910d2395c25c857b10ba22540058009000e20844188c59102e0c0c272838510ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2a244128b03078e1b5c4838313177a236c2ac88970122016c42a81a903a62e5c0d186790676330447389f7070a383c30c82f5058a27ba636cbbd097e0dcc02c875507560b7c05880dc977b12fc4778373062a0b7c05b8715121619fc4128a9711671e7447547a3862a394225fc7a90e2a242c1b98b81096e15643558ee5120e19fc412882b10462c0c6178a2715122ef43d188ff0952129c25f87d303820684459854517a91e8e2a68613148e2ca42c386590cae36141e78271049e0804150849907e61e8c3b54bbd8e2a242c33f882516061ea41b98b810ad606a425fc4bf05c52e36412854d1606158a3d4c71512160d246104715977a23bc2ac805900ba1ea42548bab18da1c5406d8c21098a2e325d5c3fd09852e361918b8c8e2b23ac38a86d5121e3c5c5de88ef17fa2eac610c4a311e52eae46d83170daa243c36c8907112e027c04e809110aa146465a86190c362eac1e0837f163e211c425884d159a30bc3ee869d170e09446fd4bab8daa243c1a2835d0d3a239c572cd1110691ea638a8bbd11de135c47987a90eba0c5c4878f1715ca027c04e83c907960dfc1a28b07163d2b965de88ef09ae1c540408b7517551ea65de88ef09ae23cc28c84dd11b61c54475809f013a01fc03e808115da1ea42018bab15ae237c0dc830b008203ac15b8ab903b2166c34683c907960dfc1a28ae50ede0b4a55ccab905ed2eae5de88ef09ae23cc47586d50db21a2448789070b2a3c5c3088cb48f532ef4477807f00fa02043d486d516e7243c27a8f1c8f532ef447784d711e6146426e88db0e2a23ac56b88df0082240c5b98907093210bc3d48ca096e7028404f85a70c4e19d238acbbd11de23fc2a68c21120612a447f84a311e61464475840d00fe01f4040805d17562bb425284a71cc630ec3e984430e32184438a8a3f16e52eae355809f013a01fc03e831707922eac1e54773856e1dca1fec4a707f931b66978b0d01b5308636a86d91d9d2ef66f78bbd11fe1b5456b88df010201fc03e875d15da1aac04f809d18420f2c1b18df911cd308617e832311b60adc01588ea977b30844838501121e1b545de854d11d6343470c4c21810201fc03e8501121e1d7457686d5170a2ef4355809f013a30841e483cb06c60e7a610c2fd18420adc6368f20977b2ef46f74f23970e18826e0c51d1b813c862a685869e3f144c3574f1d894a327278dc07f00fa020425584a31e33327427888ee9e2f174448385a718253c560d081d29e2717545b84bbd8c26241c3698bbc9e2312cc25887d29e1f08ac11481a103a93c362f386a09e17146450e8bb719413c262e78a249e0f02dc16a80d711c53c162918b6c9e07020402e84a50952129c2218a3f0fa53c063598eff82da132a056c09d0136016408f811d015a037a77ec5730af2086c2dd4c6198c223ea5ebc0a1013e18bc5eb4efb8b461a4277cc61b0e592d7e2398b5e95d32d2c5448ae89def071c17140bb8a9e154405d84ba9deb0fbc4f8879d0d3a15ac2a785510a12095405d4eeb8d5e184448185c708823baa234c46908e6195a779ca6912053bc630d89ee8b332d2c2658a89112e024435786b30c3618640b685989ddf167c2ca82150b793bb61f0844309661f4a723cd4d1c8d3bae11e87d29dd30fbc5174ee781ce06240854ee58dae1d52517c67f145e159a771c5cf14d53b861d086be9dbb04ec1a04ed98cfe242a76ac0c30cfd38ee28088ee9c3312641f786571c76158a6f7c501121d2fd6050809f17e92dbe04f809d16dd30d61e4839506f9308604f809b03b2079446f83210b6608a205ac0b501f12e3604e809b00fa3b5a1a4ced511fe0d245c685a1120e169446f8ed901c223ac44b809d0136024442a80eb01de03b418388db0d0e047408b8825104602dc5858a891696308428c8405176230d44f94c21860e308261ac38b0c361ad2610c07f00fa020416083151bde2bb25d8ca8915cd2e3647d867f10462a2428c88eb1db22d2c35986af04fe05b444b809102d216664f7889710aa03b41778e18869323ac76a88ff1db203845d8868310462a244128a97098a02041a488fb0a32166447786af0c2216545bac4a7083d1666070809d01360fbc5c6434991d63b5447f8ed901c22ec4341882315122d2c44b809100fe21545ba890f0a321acc357837f02da184413f83490b9e04141a2814f184223bc2848169098e27bc2018a0b0b320d441a688e311ce339c3f981f69843129c262808118410d26262808112060d242b983f71843107c2ca434980ba0d242b94b7598423b5447f8ed901c22ec434188231512209454b84c500fe01f4040857307c63b745768c3511de0fdc20f807f00fa02042528c9d0a462dd43574c35813a026c25d80b7018a30d276ec5750ae60f8c070809d0136071c76e88ef171b12ec05b811717193b7e0ec859a9dbb0fdc25487d29db730844874bb1813a026c5d84ed98a321bdc2654ed7823a047c05680f89dab146433f8823169631942634ed383e20892768c5670cf20b5a767c90f05da241a766c2b30cdd3ab62d28eac9d970ddc4fd4ec986d20cea762c23d0b95056e17082dd02b63b121b3c2dd06cb0d941b3806a9d8f0b8416e85750aee056c2308ec584d601aa761c27f0a3229c40b684c708e22da2404c6eb10113b0628c86af098e11c420a4ebf873619043624e0d84e6) (ReplayFast.packedGroup 6 0x244c365875515da2eec2e786a912060e8473241dd8176241c48785d1093202ac48980f10d0620ac6178e3f0cbe09d405d89070ba21264083857d0156244c0788683104a20ac411882d16062a5c5668b4513fe2d2c57d87dd071e1ea417b86791dea158c0ee88ee871f10bc2388ee709c509f6073810a83bb109413e40bb8156244c36880ab12260774485862f020e028404f86750ce616a42e788df0622010453f8685104a20ac54b8adf168a08240db838f11de27c41f78d8b01750e3e055891300fa020425184a50a761af2123c4a311dd07763668bd6820f02ac48980f111d6076425f859f0b2e100c08385a90b4e237c48581dd03c20104342882b105a2d1457d842f085a123424983e7071e091c085438f912e024442a80e701c627ca123c685105a2bec41189ff10562b7c4128761008202ac44b809110aa06240c589ef00f6282c3708797036e038c1618c8902120bd41288247014e0cbc1c7427d8946398c4794107920623ac483849903b202ac48984bf0b3e100c078871512161a044158b4508560fbc4778081020e173c2e283dd0946107a083c0ab122623ac483849903b212fc2cf840301e21c54485868110562d1421583ef11de208c5a5857d1c7e09f4083818909c6391461046258aa2065c2b244e3912e02443914107815615f447589070932138c3ec880f0e2a242c0ec8913097e167c20180f10d0220ac5a2842f1c7e09f43d4842b07da20b457d883b012221542a581070a1e11a40a686bd0d8a189436583951002243c4738dab14151ea644b809101ce04042a584690e4720243124715920e138c40788eb0932076425f859f0806165c2d588df008210bc3d78b030e2a02ac48985cf1e2e2114487471583b2165c2d588df11d612642cf80810cbe08046cf88ef09462dd2271c8eb093207640558913097e167c201859701e2313c57a842f0d0201045f1890a897f02ac6018912858b06e40558913113e31c4487834503571b2c35240f1860a0c2446f8ad9121502ae040807f00fa0b1457684bf11be06e45de8825159a2c0c44b809110aa06ac48785071c6621745e9870501560af4372887d11d502ae42a80910e2a242c040807f00fa0b1457680f111b60c3c5de8825159a06ac4878e330a0e2c0c25f88df10ba1c145e981b91616225c16b879b017202aa0d5c7151216020403f807d058a2bb435584bf0356239c46f81b901e2236c1878bbd104a2c2c58183630e460b5c5e680b711de1a9c6bf84c38986128c27147238e2a242c040807f00fa0b1457686ab097e06ac473836311be03c446d830f0cf22e045ca459986c61a9a25fc4bf177a2094040807f00fa0b1457682b91a0a1c544858bbd10462a2425f859901e2236c4128b0b010201fc03e82c515da0c3c5bb8adb057207fc4ff8761112e02441c28a8f13ee0bd4663851319a627bc38887350e92379468e45998a3a2a3a25fc08100fe01f41628aed0e2a242c07888db061e2ef441687dd104627fc544882b168a027c04e88e7097e243c2cc851d15e22c5459786af06fe23fc3088619120e16a46098105068a0f042cb88eb03b22acc0808a188b331c54485808100fe01f41628aed01e2236c5de8825159a12fc4878e33104627fc54485988c13187c358827b1e411666283830f112e024442a850514160adc1df8e84897f07fc040807f00fa0b145768715121603c446d830f177a208c4ff882b185e20945858559013e027402d805d06c60adc1df84bf0b320f1c36b89070f5203144778b810d4e1c6c3048b730cb21c8c5ffc1bb04a20b4a5b9c6111e051ea65de882313fe020403f807d058a2bb415b8715121603c446d830f077e20ac61788251616225c048885505ae0b540dd8b810e361c8c32c865f19a6053c6594723912e024467d8c9e8e37124430c8e3e8b330eac35244bf810201fc03e8aed06c60adc04f809d07820dfc50e8f1b11e503c6040807f00fa0b1457684bf0b320adc47780fb177a20b43ee882313fe2a244128b0b0e2a242c44b809110aa0c0c660871b063e237c0dc82d7018e02fc3cd8b110e461cec078818d1c4a2c544f7471b8e2a242c040807f00fa0b145768303056e2ef441189ff104a2c2c04f809d01361c6c0d481b911be08840ec82f305ee0dfc07083c119ee04522cccbbd10462d2c544851909962c7c1778519177a208c5a58a89104a225c0488b1f0d5e1e6c2a685991d8512fe040807f00fa0b14576871512160c0c25f8bbd104627fc4128b0b010201fc03e82c515da1c54485809f013a026c15b871b035206e446f822103b20bcc17b837f01c20f0408a83451e0d1c6e15b809f013a026c6d882d7068a02dc1e08bff022912fe3d484d911e6146438a890b177a208c5a588eb080a12dc07d882d0fba27fc4128b0b010201fc03e82c515da225c0488855063e237c0dc82b71b620b5c0a58dc501961c6c38e86dd03ba0bcc1c5838d1b850b1625f88ef00fa01fc04082c516e52ef638a8ed8897f37bc162c3730d4e1c5448584bf11de02741b9809f18da0f0417e868310462a2418988df078e1b5c4838bbd112e024402c8855058a34340db82e301ba02bc19e88e713ee2b6c70786191a4534362e78715121612fc477809d06e6027c63683c105fa1a0c4128b031b3e23aa162c5cf0e2a242c25f88ef013a0dcc04f8c6d07820bf4341882313fe)) (q (ReplayFast.packedGroup 6 0x23fc206806311f6194c2d780ad11be0c1c0ee857903521a1c0f2889710aa20ac4118adf144e27fc5a5858b0b1a19e42aa8b5f1b42188c729880283bb146406186868123018c47d8091120e16b42d7890b11be0c1c0488907048e238c03188fb015a15e40e381dc848f0244123806311f6241c2d6890b0b4223fc342882313fe16bc46f81e5056e0bcc6f780ad14d61b5c5c28912815b018c630409180c623ec03f807d0102024448585b10b46128c46f842515da0bfc47f81e5010201fc03e8aed056e018c47d80ad09263b6a056c08100fe01f457688ef00c623ec02d8a170af2004c0d4875d015a236a3aec04115a62f32212c4a3084a23ba35dc6171a4510963ae8dee81232d245b785cf162a243c48185d90bae126458a890f0ca6018c47d85790122244c21285c703460772212c06311f615e40d4867d013e027403f807d010218e42dd8efd039a2bb421286bb07822dce1a28db0812301fc03e80810122144c2558c9c8123212474687d9112e024442a85070a961abc50581671de12c56329806311f601fc040869914d6240c5348b1506e60d8c32788e70b4a05825b7c80f0932124c32b890f0c22240c58ac06311f601fc02d85ed0b8e29a42bc81a306c608fa559c5ad14a92a4e062830105a9138e3b582a2815b0c8c02c80df013a026c03e80ad09c6045250cc5b10d2522ce28e8b2e908b035c18c82e09013018c47d85a5013e026c0e18ed28f530d2c34e476d839a1c5618982dc8d271374306c3250d2913ae12a8251040d0f3e0d081f68177296465040b58db2350a055c6cf1a5d018e055891300c61b3c03180bb11b634bc05a890f00c613ac1e780bb11b60c8c05644eb80c602ec46d84dd1c750f3e05a890f00c602ec46d8bfd1c7502d603180bb11b60f3c05a8d2f174902d603180bb11b60c8c03180bb11b6027404d807d0d26045426d80b489c7136c07c448d8346074a031c0ab1226018c36584be858b0d2c34e883b15ea2efa101c23d0b8d018e48580bb11b6027c04e8063121e080c162831507960d1456742c58156244c040807f00fa2bb4181890f0176236c212831f11be0b145544425813e027402d8059186a0f2a162cb0b159a080c0558913113e0b1434e406380c623aa1e7c0ab0742244a031c90b0156244c35086a50b9e0d1403188df084a0c0c0dc8681104a0e3e5818b0b1c71018e485860d0d42173c483849900fe01f4040806315da0c0c34088251056208c5858c2f13fe195c308838e80c70f3c47780ab12261a842e780bb11b6027404d831901ae047c08a84d901c223cc5c181a90cfe2e5c411854d1696132c47f8c0300c50f3e30689070d42173c1e7875511c50f3e1f7849906061a04412882b16062a5c5a2843107de02ec44b885513e235f43ce85510a9e010c05f8d00817702ec25f42038156244c2e88bf5120d036e2e88e408177036c50f882b0cfe242c055891304061a8435283cf068a173c06d87ed0ef202ec47f807f00fa02041b9836315da239c15b8c71152606a446f83210919080e06d8a1f105602ac489867f0d9e242a06dc0bb11fe1534055891301b6241c10186d10156244c5fa856484071c5448780db120e02ac489807f00fa02043688bf509c6080c57681b911be16cc485830f0ed9080e06d89070156244c48184eb0f52242c18482028f5318a403e8081094628dc252853a84071c5448780ab1226036c48386d10f52239c05d88ff0a9a2fd42b1809f013a080c485867f104a208c56689ff0d3a0d141e3871706fe34d446f47a986ba2dba3d2c6290da21e5e1ca86be8edb3a2408288e7068a1b445b7471581b6183448344eb81b6241c055891317ba13aa306c0ab17ba244a275ce3b121d138e05589130ab2028404f86750c52183206dc0db097f243c249c07f00fa020428084f51e3a23ba162c8e7068a2dba101c1a9013e027404d83170fea2c341e483cb11ce2df41bf82bf068a23cc34e80eb10761dfc17a82fb040639ea06dc0ab12260b1448586c70d420e842e780bb11fe153407d80ab122601fc03e808115da2f6c523856311be06a424684930ab2016402e8e8711d60fbc4778bab0952036a249c0bb11fe15340ec82150d1e2df447980eb18ca3932246c09f01361a442758220879f01fc03e808106e60c0457642c58156244c5dd80ab12260e84040807f00fa2bb416286110cfe208c4ff882516160e3e05589130d963b8435242c5858a12dc05d88ff0cfe20ac5138c2f0a9a3c842c28d85071e2f6c52385630cae19640dd83cf093209c41f987a50eda0a82162c0ab12260b14212c8e307430dcc0d5438f81563b8c48942c591de19fc4128a97018a22ca05dc0bb11d5077625784ad0fa5041e00b81f681e30adc17b40bb83ba242c055891301e20e5405d88e71e2e0e3c48740f18156244c3678e65120502ee0ee890b084a237c055891301e21b3c083809f013a0dfc1ca88e7071e243c1d082c511c60c5c1e583450d3a20ec6278c03017510960558ad9122502ee473838f0ab2016c05d805d0c1e241c24c807f008210bc2018e470b3d0e863b789ff198d0e3e055891303ba242c078810700fe01f4040875d15b22bb446f804103722b4c16241dd8176241c24c81070156244c0ee8bbb0d961a1c412882b10462c2c61789ff071e195c30886bf06fe0e5466388e6871f020403f807d0156) (q (ReplayFast.packedGroup 6 0x1b2c66489ad0e361a04412882316161e245448c7109ee2aec1a3832908912f5e4a881a917ad304e2518c0b18230c0c4a84c0b894612a42538839094a070449c83a106e626b46648c0b05fa0c44728891e9817128c5df8d6712cd2f5e1a28d808c8b0694121808d17f6107c2cf437b8c8a1afa1bccc0b06f20dec5eb4c0b97fa2b743534c03868205ec09f4bfd81b20b8a5fcc4f513552f8e1b0835f00d52f5e0358add18e92efe5eb8bbf10462a245f14bf58a8a1aca5f1c4a3135a12944cf84a9094e20e46648abb0d5e0dfc3088b9d13492f5e2518bd717c63a844d54be389462f7625288c297af128c25484a7107208f44d24bbf8d06128c181895105fa0c2448f835d1ca12ef62068bb296d31ac45788b6880b30164765415b80b2056a1b3c05906cd2eee02c8ec6800f01640034add80b22b725d5c0591ca92ea602c8e348c0f01643034ba580b2345a5c9c05917252e7602c8ca696670164599400f80b2003a006c0590019004602c80108dbf016436f4b0180b22c02301c0590c052a9e02c8aa68bff01642ff4a4380b2290a024c05900911f9e02c87e680d7016403549fb80b227ea509c05914252e560dd8a4704b20b4a5c2c05900fa0034008800f007a16725c1c059002237525bec0590a6214cc63d4b0f80b2073471e857708c2056a502ca4b13fe2dfc33c82f686cb01641b2473993ee184c7078a8f08e60e1415f8cc710c21ce23f6c0d3062a0b7a19ac05906da0dac19a806b087613ba3bcc0590022375a081c183020511c617f81e50a9a06e42b387e50fda292c4ff86f50ef23c842c582f305ee281410382d305ae11c40b6825102961c0c5874b77852607da5bacbc51e4106162e585c5051e08fa07bc0f703092dbe02c800f001a00443f04b4980b218a45994b2b851a08fa58cc0591d721a8258ac0590daa345a569ca27109633e254cc519183d297619086d9175110f600b843d0481285e2d585969227191436240b382f202ca487c54d13e1242e2d08596920f0fbc21544918922195a481c49507da10aa47fc6350d7923ee1cc839715d911d623a8c1491e7211c4fb48ef870a0afc17d48eb83e2089a473c64112b1238e220841e91bf0afc4a548db92e225ac499896d11ca22a406d489792d606e449940b3816604f243fc3ef1855216602c800d1c4121562a685628cf72ecc33d8411081e1e1460c48098a6a18fc35e48038c821afa0edc40d07de12640ed8b6c8fa70a5432547cf80b2003c008800d10611d76149807d80b201f2346c6411391194615f8a988c9307fc25f402b861600aa039c2c700e50d2615b83488c8f168c6d746238c8e023432445f98cf21f3a25fc6ab1bf106b601081ac87e300841f84493806a3922212c2c71bf101ce355807287b70c345ca434986022e72126c0951815091e43f8d6a843717e460b41dd890e2caa0cfc0991b39038601a8e28814309340cf409f8516353204dc1a31b65024602c800f001a0044402408180b20034008800f115501fe02c8b1880fb003c6c8406393ca29c44d5405980b223aa02ec385198d016e00981c7178101660ee805b00c623ec050809f00b216b463340599206016403e80e100ba0fec040807f0122193c03188fb0102026a048c05900ba03841fd806311f6016c2d18575095202420b0c6d50d41024603188fb0b461f4c251809081c30f6c02c407d80b20f6c02c805d07f6016c367807d097a1a3a03ec05b010201fc03e805900ba0fec0708aed056e018c47d86cf106e237c05588db060a0f8c2d685a3120e23fc24c81e51b121eb44ff82f709463042070c6cf00c623ec18b8b0d0d2213042b882e08137129442c405b80b6238c25f806311f60dcc779405b92160b1c249890f01c2077404d890700b619fa04dc90f00c623ec050809f00fe020436b86730cee16bc2d081610ca2239c1b18a5c80b7243c070891303ba01fc02d89030136184430985c711fe1a9c1b188e7047e20240b0409b90462a2448780e103ba026a102c5191959026e48789130d4e0d8c04d40e183ba29aa056c0b905ad02760d48db0813727dc47340918102005c0d0841f0b35016602c806311f607742b9405980c623ec04888f3015a242c2d685b10b46241c46f88ff081a01640ee8579038e026c263840d093201fc03e80810f8e2d14217804111b62ff47888f18813701fc03e80810a223c4464e4059815a242c04888f300c623ec10d806311f616c446f85a311fe10342b7889100b2292c48185c70c22318a02cc06311f6168c47f840d0b5a241c2d888df010201fc03e856f00b6074400988910932027404d80590f5a10bc02088db040a1fdc38c84c7099a14440708c9d094a037c08a868d022d081620684990f5a10bc40589030b8e1844102865c815b0244479806311f601fc03e805b010219f405685a511be091c2b78903084a244c28c834909be188c57681d1151601cc009882311ce2a247628eeb1851188e03188fb038e12a425387d2884b020402e86390b8e17140d18eec848f018c10d88fa83bb077448140ad80c623ec056821b920615e40eec06311f617b425f40ad815a19f42dd806311f607345fc809111e623fc056806311f619f42dd81cd1206086c0d481dd1226020403f807d15da19fc4128b0b013e02746d88345048e243c52688e7072a0f02123c06314d223ea056c09111e6) (ReplayFast.packedGroup 6 0x192c2c883fb034e01a43224f378a663cda623c67f093210346234f7194ce218a7b5c4a51ed5109e0aa84269edf084c1e04f6d881a2dfa7b5c333096634e44288f690c823ce47244f69801e3d9e76187ce9ecb19fc4118b4b1ec714047b0c993131a2db44bc4bfb97f63922098c0650262021411f4f5f818a1ee27aec50113193d6e7728ef51e9a003a7acc3c3078e0c7c3e24f57829a1ee2730ce610cfd22ae0408bf311553d5621d8dc29ea703b42494f5186e637527a7c31305c136ce6a683851b6504f609e8449090e13ba7a6c5c5051e172a7a5c9f712d53d267a38613151e25c27a3ca8f12d93d16044864e9e8717443d44f419e621ac279fc1c905b93cf61a5832e9e770e1455b4f398892171a119c2330b953cde199882e9e6b26ac4e78b6d1311237e15b88de9e67276444dc9d50cfe208c5448b1a910b0e144ba411f823e226c4424f31870a25ba500c97513c226ac49682bf070a19fc64a8a0114393cbe31b86d10d7d3cb60dc895e9e570aac3394f298f8a0f1a793c31705bd3c9618189549c53258415b8e289e3b26ac4af877312591dee298863f0ef53c6e31485c69db33b644d64f19806e088278bcdf916dd3bf63678b0c9de30c1c55b46038daa180a76dc2950d7939564b2899d00e6253a69ac6cb0c052f463bf8af50d0225cc4a28d35139927a60088401801e395219cc6d51a3d0cce252833903063b6c2008e2d13d20ccc1bf8ee50b8a121c0088bd11de10ce676d8efd1dca0ce2788c61316851006252840093d30e5477e44019dfa3b6c19984011c4212cc19c89e90b8a121c00883fe93d30a544f48084867313bc19c85ca9de300347784efd894a3bf25e8c5ad17a13c1e0068f0380223b0a77ecedb066612c477acee507f601a40c24ef1903e143c7784ef39042389c40f4ef18d662d444104eed93c63a843404eeb9392184c4e94ee78c9a0202772c45907b20fea770c97313c601cc4ae4edb86663b3a5d0cba112713b664b3807312a13b4e6dd885a98cf319c4c44ecf896212cc40e4ecb92ce2e9c48c4ec790623b0e28088329baf375c4ac4eb99bf225da44bc8971295350e6a186b09d430c0c4b04e8787ae107a742c31905bd00962d580249cf7003400c4e63896212cc0434e55801a20726bfc0af1afd392625884b30109391e1c8800e9c8b272c4a189851252009c4d34333894a0cca720c237034d37be1cd839d001d0cce1998dee9c7737e466789729c731acc358852d0c2634f271ac97312ca3a5c48c4e2d852a0a342e34e299292278c4b0830d1292274455b89e29bdf005c1ff83fb0ae211646f78e21830605ec2774def801e01fc14681a69baf01cc4b74d7f82a604f259dcdf912e90cce2528332886b0ae459d4333802e0ccc21a83fa86670ccc046808b1afe0e7a6eacdf912dd370e55386a69aff0ccc0458017002635fc09e806707f5360628089909aff14c42774333894a0cca22ec1b912810cce199801708ba16b41ff445d8666005c6c083fb08b23b1422e8d7f0a1e17fc1bf8daf13ae36ce359884915ea19fc3854daf8d3e27926bfc3331b02005c1fd84590b4216bc2b8808d1afe13ba22ec5310c6a12ac22e4333894a0cca238c9c511a224344e7894712be0adc2384d9793ca14644d54d778a32268269ec519134514b64ef8519134d0cce69e8395002e0dfc6c085710b460fec6bb84590a1e14b47628d970d4e0ccc0d381d913a627244ec86130d6a21245e1858d130610344d24d978a1e275c4d2837f0d3e1acc4248b47098e365c6cec40d1305365e2d18d918a02264a6c5c9cb081a26126bfc3391afd360600b83fe98ef31dc4df4d7f83f6069a69ec4a5072a0dfc69e852d08fe3b142cc8d7e9a7b35dc69e4d7f93ae26944ea867f10462a2458f869e9aef12ac2b88395002e0fec22e84591d8a13bc31183390b22069a6b5c5191349353628c89a89a7b129469e4d4390922bd433f89d49a7b100476285991a73275c691c5011329347616e82e3063203722c9c2b7156d11762b8801707f6116422e84ef09120ce42108593034d345e25283fe9a230db40354d0d88ba0fea680ce2d102a0e2c6bb4cfb93ea0bca67cc06b08762cca67bc06700d20df2536ca6d1e4132ce1c0838313dd32b60e6831305c930ae0078c2a994f17445cb4c9f856616a41144c0b80d60dbc60548eb838223aa63dc5a518eb070c52047ff8df6010a092c5a50b2d048e091812480af015c3ff85e298db20944158acd185e141c2728d9698cf251c632c92d148a2772631c2a704413186008881c986b1f742a54c2b801a004440f47418e821c12614c41b083a003401e483980220034007883897832f0406e806503a52bf618880410d0e2bf40844c2188ee107a60bc1c705c1305602584df0235304e1cc86be80c3018433f4c0b81a60b7a1b7c37106de01aa5fec261013d2fe625884b310090dae1b5821e8bfb17f40034bdd894612944cf8bf909460ca45df89a897af165c69e859a977f1b5469c47398b9e2e22194c4a306522f744d5471b8c822692224c239001d0ca625183290e360dcc224471b8946254418184a3177e259c2ff84a9094e20e438d89ad0d9634e238dc9a7032a23c445a86810c92208c54489ff0e7111265fe86a713f62692194c4a3181625440d485ff134e12944cf8bbf12ce23c445a887318262f5c35386a50b9e)))) (q (q (ReplayFast.packedGroup 6 0x193a402c4b109661a2427681a9102e201400c86130d620dfc5b9833c9d9f3b1411e81a7087e171c149864e9a8727646a180b30af2071c7674d43940e3bac7cc837f1a853e664ea8f991f3638a40d481c31f3a0d0c19d813b068a12c46d888169f3b39241204f9b9f3202cc0e585789f33281c2dd4e29816615e2503c0b30b5e3e345038f911f2630ac7cd8f911f2630ac09c8e291db23e62714c37f1c513e662bc833f91220cfc0e84c0b862a302a503cf8d1f263e442d780b3140e378c7cc8f9b8af2071c7cb4f999f223e4c6f18579027222447cc81d107263b627ccc2670681378e0068b82940f3e340598a070af2071c2558de31f2f12c47cac4b30105378e7c98f91012200440068839103619fc4118b4b1f1d281e7c68f931f2216bc05984ab0cfe15e44158a271122281c2e38611151a0dfc7a08091001e003441c87e31bc6206a7c9c62d1d013e4621f862b0b893e3e28c8b6c85471c0c3b182a29f1b12ac4ec89d50cfe208c5a589a50a323d8a7c5cae9048d164e1838592867f099c19f4f898a3226327c3c49912f13e1677589d89f07079449b4f778a1e3dda147c28f0516167a7c0c5310a660dec00840b3896202ca7bfc9751312273c4d5840d0a320f1e15f8bb2805700ac4af42898d9e0f1c14486be805726244cd8947138a00ac4964d9d9b3a30ea7bec9591afa25027bdc33b05060f0a7bcc6d30d413dde4ec89d516a23d227bac94f037224da7b1cf6313053dae07580f09ecb14044eb4f6393922db44d2447988f2121c3394f519ea225627adc6cd18f93d464d28349124d0cde19b85ca9e933bac3574f2b8c6e1b447954f4182720d0a79dc30316113cb633f8a7d170d3c2e24184870b3d3bd60fa800e88bb27544ac89bf08ba36c2763cf2d128d3906042808701063b9a60acc15132d02ce77a84b3094a3b1c2528ef51dca39040594d179a2e207277ac5990165097e19e834304be0d840354ed9847a0d0a722c35d0f45345e00781ef1a2d39067628d389bbb18245064d59816e1ee268bce41001d33e63148cf88d133b1404385718b8a3d3432740b3894a02ca09ec2bf027902ce05983fe877b01cc4ad89571262245c0f28613060a0e145e489f686673ae476c8df912c624cc4b68971050b103456981e50467184c2c640b3894a02ca0bccbcb126104f61828f0a816702cc2d185ad0ae2345c1998d59027a01a403385b11baa3b942d8804b0b5a15c418b823305c212ac25980dd02f21a2408983c9056a0a0c14281a71c9105e618b87bd077a3b5c0bc811c846712cc1194d17816637742d18d1691b7236c4a54ddd894a377271ace4512b537761ff80b3066615c42d686cf0d821afc299853117f63d6c3254d7f9136264a6a6cf5d1355305628089dc913714044e7423385c60b7418e80dc826f185c38140df939e26ac4ee8c2d131102ce68b80b3026e1a9c06f82330b4a3d42119c0df13aa02cc06f81370bfe226a06fc2330e5e345c2d280b3026e1a8435383451b860dcc1ba8377076e11641fc81851eb637e400988df02f2252c06f84ab182a38d2119cd17016604dc35382330b5e04f41fc8aa6846717fc2dd41378166345c11981370b4216bc4ea89d911af27244b78f37128104de09b82330166235c68b4a778cfe29dc6c448d78956129446b4a018606256246bca011dca15c44ea89d9048619fc4118a891636143c2778d7f11ae0b82500c5a51a99226e67b89d8888b25c4039895a848739542808b3a826f08cc0598d170ae228042d085af094a022c222808907f601a412181fb034e020c09b84ef0a1e226c6d74db39ee625d2500c2330166345c19984a5140135364ec89d519ef3bac33f882315123d020bcc18102f1311e6a689e2940328042d289d91dd612ac4ea867f040a26920bcc17909dd2806045844507f6276425589d50cfe208c5448a0109de143c3598d231109280636d808900d20ad40b983c7079233dc46bc3151a462802332cf490d5d08ce2528d17046616bc2d080b306663b941fd8ef50b8a172c46b86110cca18ac2248f3b095636bc67b8c4709de143c0bb86af0792212418a8b471ec62802623cdaf02e60f2418a8a011b663d9428c8f5c846702cc68b83331bba311c2d2872f094a3b9477a8f5b0b8a08cc14486db1e770f1c0bb817309dd3cde15f83071e75215e21f88569c7714644b34ddd8166345c19983e3068a311c2d2872f1bba0fe41b78df91c762cec7708867115223944b18933129625dc4b8882b104620b466584991b622d1454487dd020a06d42838d8919823be422a8dbe9bbb1b6c77283fb1eb617140348cf70c220a242558daf1bba13bc287817707920bf418a8b090e1628026eecdaf0db605cc1e48315140237746d9cdb312e5377633f882315122e3c7ae4c478166129409ecee507f63bd42e285cb1e9a019c009813d0116193a542c32f0c8b0cac0b581288167345c69a80b28b23268c5d3892484a7197412986568167345c1998f6b0a663cdc2c88cdd094a12ac25980b3010504861978ddd065902ce68b857107c60fec2dd8ee500ce172c27780b3045a04840b9864513c227744e789ab188e2622322c4df0e1619fc412882b0ec22d1454288df0c8a3cf47b9c50112c92a161898f4f00b602dc08e87b9007e25e454289968c8b14044a745918a6602240458571094a12ac25986c50106) (ReplayFast.packedGroup 6 0xabe1cc85330d8507263148d9503920abc2e2844109663b3a7d6c39d1bde00440068832969310ec5a44fab944e30bc30b8f2104e219627d4c347049e31c21f8c54d148e0fc42b14d3f9a4234fa7d3c9f712cd17862a68b968acf27ec35342c9959a1a74164879a81c3178407085b485970b2c2b34c6397ce273a0f7c1ef18c53e9611e81a69f47265c176899a9f43269c17689aa9eef27942808d548d531b5c35483cb03222c022f0c5ff094a17846d74f37861224ba6e6c28d06792e6e5cd84ee9af70b2c3dc45e18bfe178253cc51912f5178625285e0921f026404988f1081a10ba3e4cbe31a2d17867cd8f3701c2194c6bd8a7911a224344e789c51312266c48789750a9a2ed4774867f04ae208c54486b31b9a1f2427f85e094f303846c08d7f1af63cdc2a68297176a19fc412882b104620b45818acd10aa289c54487dd14f22f443598cf30a02259469dcb531a7535ee0708d7b1312266c7bb89c49af735ec7cfc50101fd3e760f58f209f3726646d5c50113c12d4e2ee8daa921f2d4c4874f998f5236ca79bc4a51e6d3e3615c88149eef273c2a68ee90cfe2094581890f04ae0fbc486888f0ca613fc7ab8d709ee338cc5b84f378a3212ac6a64f099f22003c3168f389de712ac6cb4edd808610c2767c03700760c4c110490f939e2624487899a9cff10ec7624dcb9b0227126d0cf93001d35ee07085b88b0b00343bc446788ce1612688cd1706d63442003c0070d4d2f3e5e78cf29a77141c69d4d4386ca345e19e833b02662fe2103cda10d6209cc13d820683c7078c30f8f2099ef11542b14c61812e024c621c1e504152fe611a806a90ab2c0c2ed845110a92f4601a80330b151cb630f872c8d1310ec231445f84ba1232229c61d08a5038622f80e10ada2f442f686890af217dc6218eb897a3117c4ec45f797a229a222fc56d01c2117c2f685790bee2fe4621c1c303963d540c24bf98ada038422f85ed0af22fe460dc37314d12fe62f688911eaa172a5e8c2670bda071c003843b03092ea66178b8393a6155c32b445f88be2752546c2fd144a325246bc9f712e1117e22f85f719ed208618489168bef03843448add06da04cc22f85ed13aa2d44244837f0679117e070856d0bee1a2422f88210af2073c0e3818514d210ec003482193aa03842fb86890b5e235a22fc0e10bee1a242d7856d1baa17dc2bc88210d41038607089e508be25dc2b68a8d13b2207c4f189611d423bb44028824956f1c0c6ff478b8a1639fa070c78b139a03844ed861308be25cc2b6838513ee21244238bc3159a1d8466a8a8d156e207c4ea4ab792e627844ed8909111627544ae8db50f5210d440b84550b9e051411685c70b961c2421f875f0c9e09b41184a8d81c216ea0adc56f0bde056a512c0d305c9228e2a985848f171e2c22f80e10ada16ec67b881f839a15e41898ba8900b2c2c56687a91e1229323c5c0e1100a117c40f88df0cfe0e144118a890d622cf46bd8825159a2bd41a587a90b9e1e2a40fc45f01c2258c4b689711296184c18186811056208c5138a8916961ac438684ab12cd1c362068c1b0e19201622f80e119ed170e181894c81c3117c2b685c30bca03844028579039e071c0c28441103d20164f289770b5e17942b6896105720d2c2bc89e31292258418681a9156103862e185e508be15b40708579039e071c0c28441100a15b407085c30bca15e40e7845f038e16bc0c2844111462fe479b84b30fc5228e25987e081c3117c2e185e50b5e03844f0895d12e60ae41a583850f16251417f8bd08f171e2c424832b0d6208b462140e188be170c2f285af0ada038240bc34b05720caa31ac5551ca5188e0f18dca81c3333c4118a890c4603844b646238c4627da070c8df1996333c4128b0b1ee2208c4ff882b144e22a447289331296079455b82f707160384311c6111145038658485871a0e163407085530dc20294305ca2505ad170e4ec845f0b5e235c4ea4593860e24ca2b6c56d0165117e344845f175617bc0998be30b26143c25984b106820cf411e88168b2713bc2e1834088bf117c2c987f30b75122677586b088bf164c7bb85930b76188c344856f0c6a182c22d845f096613bc09c84b1095610842448d168c6b275425289d70d12164c2e789d90b7603fc12281ff0cfe256415b8eeb104a20ac5468acd161630bc1c5869d12b2274c0a785090606384432c8f711411164e34485e51f1911e62528d38852f14044bc40c38d1202cc2bc80c3038e0a5c1cd839d0966398c6304297816615e406181c7039e0d747ce833a818702cc2bc85af0d12030c36881d111220e540d083430272071400785310c69071631b82ab052d030e2d788910d12098c13381c51dba398c23c86d1018511e61bf839b073a02445c187790b262bb2061c8911dba0cfc417817d0a1e11e42978c7d01222e0c3bc801110720c1c34280c310352dce29888fe940f262420689aa8c6b18d436148218b5e198c44885c68d13281c6a18b7310421a2461fc4b1103f12cc40f4b739d8a08f4767843b087e171c0e2806b0c9e04cc7168ed8904312c4402c4b310411a266a18a07016620142bc81c70d11205e1bf8ef28d1312c42598bf90d12006433f843b09da184c4118365151230fc19e48058cfe350c50380b310462a242bc84b109661a2421f84ed100a08f476c85c71c5a)) (q (ReplayFast.packedGroup 6 0xae455e42af855e153470c896314f234fa157c98d15a60aba2fec9a70a5a362c5d944a19c422e6a199c12d01760a1636a8754827b17f435240bb894a35fc252812d017621cc05d84a11a7102ee255812d027a16c414280bb066505e646f893102f228a47484b29881a2b4c594413d894a04f208fc11f0d3d2e8614881fc9497277430989e49473270430989c6923f022c7a24285894a0a123e2cf4b138d193e3e283c0850b04b4142864f10e721cc4eb464f9a720a14250c12d0d9e1b0435e84b107320e5c31f84a0852f003c73d42859a7204b409e85b1017612ac14b89dd135626244a3828513c90a5e09e80bb025a15b4327856f175617bc2d8829713be26b44c5894909320c5c1b78e4b05ca034c4974297923e184c2b6864f0b9e0a5c51c8cb512cd28e62e78d728c9f15e40e781c7030a10fc724864f1a8524e65a38f8f1319247e4b889a7130a24561c28c7c827b12ac09e46bb87de262a09ec0bb027a27144cd80df935615344ee890d11a2223c4c483ef03b6037c28b851b0f5e1eb45818a4b1492158c59382570d7521ce36786c10d7a18fc2dc413d9a4604f409688730d3d241e006890690e71b3c36086bd072e0e6431f81e3801a003c781413d8176047e6c085011f4502ee09685ad0b66012c23c8af3017625b449f89d1027a12ac69e8df9023e3d1c1c282bf124a2124182877f1d2104f66bf80bb88f204b457985b3009616b405d898b12ee04f425589ad081a3ae44d68949023e28e415f81e5125e1fe418280eb074904f6096847915e636bc05dc0bb025a16b44e2854d09563dfa08fc0d7063a137408f40bb825a306425585b30b5a1b6405d897f12d624f44d0840d1a5e248c1c2813c817704b436c8c19095616cc05d893512c625ec697891b070a0794075830514c62f1c17c40bb8a9a04b436c8c190b6602ec4b38519081a24cc69789191cbe2dfa05dc12d0db230642d98d2f017624e4439891f070a302418283ed17421df43c0877f1606289c424884f0a0e078a05dc40d178a245428c80bb14c52f162a68bc4965b0fbc16f82dd016e06a45964cc5834200ea63ec40d169d306660c84ab1b660a5c2b487c31f1e35322b4c54d0ad12f162068a63178a2dfa0f1cadb03c6102e531893883c715345e881e316fe103420588f11419306609685ad1b011efe66287be981301041c283051811229e1c28964905f0e644f4481585fe25720abc0eb060a0bda096c15701c234d40968795894a3e6a3bdc3970d8904b609680e11a6a055a325c9a5143a249a2dfc993116223b460c898c88431b2c5d243e588a233da11fc08b0112192a0e2c63f0f2904b623c8157018616ec25281ff047e12ac0e2856d01c218fc32080c30b76129425884a1025a15e40e18f94825b2eac2df812d09dd07164c489cf135610344ee8499121a2344447899b0cfe0184415882301de03ac0768b45144e2d2c06f842f038a0f94021851713ea1be42c585550db908fe23c81570ada0384061823f096210842dd44a1801e003476144218d7a1b141cc8397075e0eac6ca807f001e00342b78f18847f023421f866b0b9a171411f85ef002e12843bd84ab084119ae21f82608cd30a541cc8b6f01220044007800d0ff60afc72c4663887e229a330c00d001e39743fd45b9872e0e643e742b18b7225d20e4c0671735055e2da80c381c20ac40e48c7d01c2055c0e482b10cc2198c06186290bca19aa331c157056203840e48b730cc3038433486630cc2394c335cebf0962171c6f1823d1f2919863348f911ca507260ab82b101c220bc29985310da207244ea448d8c6e0e5c36142b182ae038415886610a1e14c4299852f0cfe208c5a58f630bca20546d0848c8cc3055c15880e10b5e19ac72980c38186198435e4e538cd2030a335c6290bca3afc25885c71f2208f42558f9510720034048867f0f9a00b440d87e30f3210340f283071056208c0308a2713fe2d2c5b6816f16fe163433c85551ca6334c23987108563038441781570a5e14cc298850f1d9e19fc4118b4b1ec6072631485e50cd607242e38f3905623cac11f482f81c220bc0708ecf02ae15b47848399072e3c52797c9651f06331a78acb7313d13c2631485e51b293b3e36880e09b2b38b46a1c5c71903026c2bc4c7d96fa275440acf930cd231f20abc15701c21b44640881516fa3cbc0704cf98c6e1afa640c15701c20e641cb8de30da22dca40ac6c30c5227522dcc2bf1029055e25284ab02ae19fc4118b4b10562d142dc48fd91fa243c4744907801e00443fd45b9937e27244ca8983134a3d8c2068543120d0b164b6896716da258a157c993131a2c9c4bc415781c218a40ab85b90cd2179c3d280e1055e173c35e853119020b143e74b49863e0f22162cb6f058a2bb2420c39b173a021238bcdb1129516e607086290b721b4415986730cd607260e48531093919ae0338b48839318a435e41c596da273a0abc0e10c520724334866b0dbe17ac2f48cf90cfe208c5a582af06e2071418987170786055c1cb82e503821af45b9850f091b00340088d94838b350c31482af10823c540e9848d0b9a10fc0078397038921061b882af0d7e2dcc546837f072e00343bc8b6f108202426a1c3951a85365641c809116da206a67cc52f0d79072607086290da20abc78485b9056619cc0e480671cc612720e4c1c919f1) (q (ReplayFast.packedGroup 6 0x143c4538ecf0d65037e142802b0a1e14c429986cf0cf62dbc18b86cf1dfa0d2438d86cf01be32c428085b9128e3cd44c486bf03ca1f1c2068611144e162206fc501138a037c42b892c8cf700ac29985310a1e19ec67c883910360afc5de47ef8056143c4a587ef12b6239c6ca896091cf00ac29885330d9e23ec57688e70d7d1fbe7348df90b661fba734c5310a6633e45764d219a5a2a3a42bc2bf1cd102ee2e7866e801300244e68999017634842a689c313aa3afc6d585ed0bfe215c7aa85709d7f270c69a8daa9a4300246904d958c261abc42488df1031002605d80091a7e35fc69f8db31a9a36542a68ebf1e06143c2808d4b93ca352c4ee4f038a1e26744cb86130d5e3b3e4248b471ec13afe2ff82c71b9616b43f78df89cbb2edc3b947ef8db20c84159847b0a82060c3f74d958a6214cc66c8d3f8c062c5463b4b6f92de200c5b74cd98d9e21cc1cb86bf0c8234e2439c00d0fd300447b4468d8cea1fa433740098012264c44d8b1513910b16298853301221b3c1cb868d0d7d002605d850f058a00244398967135a34fc4d3487390e636cc569cb1512dd21ce4398009058a143c15c8ad3162a20643cd88490f862db42878f4913152b4e2878ad290e70024162850f132e267430988730d5d002616285310a660d24367850f00121c6e41c83970e3500263678cd90c0600246ca8b150d9e0e5c35f86111b3936560068011001e206c0ed87fa99b31b3c28085b90d7e184461d840d1311200e1cb880286931b3c74883970d7e19044ca42c58a1e0d241628cd90f8519ee298853319f22dba1a4c2c70bfe143c1a4867b1a9a2b4e15c85011cb919ee19186d90cf637e415985b308f615040c18d948cf714c42998cf91d210d2616385ff0a1e0d245698d4d05721404447890d11a2279449688850cf52b4e569898c8693143c298853319f220e474e8e9106920d2c2ff87ce99f30e5c67c4e91801a00447484cf98d9a33e240dc00d0022003c40d4009938226141f78b6d00121f0a38dc71b0d7d3a46007883280132c0c0044e5d977a2622729c40f176502ee0158999139a02ec72e854d13aa394c6d54e5d805634864cc8d2112e536560c783c89a4326a44e68909111614044f08f8d0fca397469087f11d7e34d44e18e911b293afe4f18c471a7f184c69f4e919cf635a272fc42113a9365646689090f86365452d8e5f13dd39ee2ea81bb148d397e30b81eb0b0d397628089e10bfe276a72cc9e11ca71de44e14e398d5638e23f6c3710fd938be3298e2e99f70bd407780ed19f516fe43785be976314a45d842a3812e0a8a725c3911ef528160f28a048c930b1c324466180221982546ca8d199531ee00b8c7a908319044204e2f8afa3e12098c1330261388615c8f3c9b431314194448d87621d5221ec6d1091905ce046843c82a305cc0a843d987b238ba0f3ca0b16e227bc0f386dc9b2b1f0c6c5c51b1d1d350e2f6857483cf185c0f3858699ef18544f74c998a9a39821f8c4ff172a35c41f84bb9814e04823bcc5ed0ae61de42ba4a538bda17dc2ba467781d629c2211c9a7125214b45d3402b80561b54096868f0d2212ac5dc43338cee108c24e42a7977607341158227054e07f2015c4ab025a00ac18b88650666294c63ec9cf183326ac44fc89f13b9294e096802b0a020c5c432899d14a626325ddc1c71775294e4b289931273298c439c849127225e2199c12d14aa00ae19989cf135600ac4ee8873113f27946cb8d4a80570ccc015812d113e275a199cf731a9a36445298c190d3e1404273886f11da253c4cb88a70696298c42488470a0e2b343b087a91bfe1ccc3ab833295a72b4c4ce4c19825a30263678c5e94a700ac096889f14a52b4e4a788a7123a298c5e3877294a725bc0158a5315a52f16191869095a72b4c6fc4b9b8efa1dca569c6d9106d294e36c86c1091a2dcc1cc81e2913f227c2f285730aea3b945374a29864a1a5a48ac5cf0cad236e2f285730aea3b940e781c70309227e2f28573110315d477281cb038606123e9c1c714811de677286699e9a026c2e543338efe0afc64d88190656379405081eb11dd05e61858880823f1534721402b825a00ac08f86cf0d821af41bf8611066625d44e7899b138a1534348868f01be12ac15f82fd062e0c8449682b102f23b1c3b78bcc8667047c19982fd062e0c8446d85011322253c4cb88af126d0cce01586cf0665037e4e784db01bd047e015812d0d9a28dc3608b730c6e1a4417e8317064216e41cc88fb0cd200340088b6f001e1dbc3bc889f0ff500ae6bf802b0956047c4ba89c513ca365c525854d1a5a1aba08fc02b023d1f067d1899084cf099c035402b8f821f4c190832311be3954280802a8cf70c0433d47d3825a294a3e0c12d14a90376057815301b9183626d860c8bfb35044a44333825a1a42157c7c1022905866cb8f34825b129405dc12d02c234d405d412d825a0ccc2d9816101761b1c3608c69174a1f4c24082ae8943031449343338b6e17fc05d42af8d8e1b043508c990941058605d812d0c0612ac19988df017604b451485b30bfa0abc4c989d1137a05844c042af91be17f4157896b12fe271c48a89a08bfb272c4e0854d0bf928a619980bb025a2c546ea41618ca6058436a8ba50b9e31dc7758e18855f153432981610daa2e942e789591f0a0abc4bb89ad1316) (ReplayFast.packedGroup 6 0x146c381477b8c821dea610c5531ca52a161168a8497f7035c1724b8d971a19fa5f8c9c9134a260c7b6894097930c645874bc1938a257c1ed8946977f0e640404913872e244a5dec30712792ed60c78c4097531b346994b918c5e28da5c2c5310a6600425bcc54d10ad2dce5668e6696df17445c34b638a9a2de2596c4dd1ced28ce2988642913310345bc8ca10c2e18543e18b47159a1f646da8dfa90e710345bd44018b4e100240ec6cf0a663aca31ec63d1d6d1f9e20f875c87f729046b081d100d20fea33dcbc11131193631e85cc86f703dc1bd853318ad10063178b8486f703dc05d86cf072a315c1bd8f811cca14c420044a180fa00f420ccd9b10390ed65b1800e81ef03dc1da8139030619ec59643b581ee02ec59684b1096612ac51983b50a810eb624184870b290abe4aa89a10ee6248a11bc2350bd6171a07bc0bb046e169c07b84a10026005c20c808b0c622afc242859503e206840d28c21009603e43fa86d90cea0eb41d483a30d2e0d0415784e0894302ec11b85a70669106611b80f70176169c1c98294876712844ac4237846e0ecc44f80bb1a720ed621f863b147d0ece731823781ee08dc1c98e46846f03dc05d839307223b9c11b84b1096612ac0418872866b12c4259803a852b1d7403f87e70b2d08de07b80bb096608dc00b84ab066a0a5420f839311550a5614a864c866b0cd411e86a7068204cc4fd4237896612c458a8e4081ef12ac11b84b30176169c07b8631090a165420c8477010e339c36c867507661a4207bc4b30176169c36c8b6f16c6003c09c833d0d220c8c1da80f696df12cc05d85a7096200ee01d803d0b3508de255823684cf1b5456b4237817608dc1338b2d913e34e211bc89f165a2dbc30284b10966127c20f823696df02ec25884b30b462dba596c89f09661f04439c4b110e602ea549c2b712a9099e259863b09622e740434237817639041ff8b2d0c9a2a4c11b8bfb026613b419d846304cd21ce20f88ab0c7a21ca596c59f115606947a043379a2217cc21d86a7066e13ba3aec59b0eba165251ec5ab083e28f45964b6f883e2dbc520447d890211f42ca44858b2e12142cd4b6f998a166a596c41f0076166a583cb070d6509a613481d4952708dc1a1484f802e358211bc4b3046e12c404247f1809208aa1a4c34913451c6e15b8a928c070e5436045bf910623144808a0c8ae321ec45e88f9141902ee25580ba873b37341a0439b933624b44af89c5128e05e44c442898b620c6c153411f9752212a05dc67d001202ec08f86cf072a1b041ce85310e35047e05d811f0bfe353208fc0bb023e26844d689a3177e3e8208fc0bb0c063532089cbc90d6102ee33e800902260a2405d87f506ba047c1ca8a4508be0cea08fc2890bfe35fc05d867d00120d743fa8113023e03fc4c88937133a117c2a6833b06fe2c7c4bc8849081a2f0c5bf411f81760c5c33e800906ba0a2408985ff0a0227144c4854d165902ee14485ff0db219f400480bb073633e45b9839d0a021f3a05dc2890bfe35fc14481130bfe19f400480bb01fe253c4c8899b126e267415b851905fe153445888ed10de25e4729840d176a047c5bf85bf0fe2289c1c68b031096141c4278453171d02ee14481130bfe19f400483270a0202ea0b0c6d918fd02ee36c89c51b2e15344c4816107de1f0c2388c3d16060acc2d986110176158a144c1130cfa00242b882890d9e0e54360850f13921b3c1ca86bf0c2231dc6ce49398d9e210a144c113051219f4004889f8daa210a2b8c67d00122c5449c8113162a0a260158501022600ac4e789c51b2e27740ed89888227227c559889f062e19f4004835d05be1fd40e787f30ae21b3c77e83950512044c66f4571913e19f400487f5038e180c2b889950c0619f4004889f0fea071c7b2857186ba15c468b83930722398c439489f913e1b642d68c5e913f227c4ca86031eca227e301867d0012227c49cc6cf072a11341ce885112723c1c3e7489f8cfa002444f899310de23b407f894f132e24dc4ce8f830c260bfc15b8b8f172221241c6838b0efe2f0c0788d071ea6163244fc603113e35fa2b8cb6f0ae12e465e48e38913f140444f45718bde10ec731857096df17bc73f489f8c06227a529cbf105e529163668aaa927311340078def0f8100ae015899291f7071c7d248e780ca073c52148db8b620c6c587436786ca0d9c16f81cf01a601aa451c579016615d220ace730829210620788a2808b1be45b88045036a08323f7c40d14890e76299839d0d8107f60d081fc87373d6c3668b7307363a8c748465584e619544f781650a9517de206887e889b17dc09d844c8f8304e433dced91f2d17de320823b108211042e6439b87363eb22c4c6b30d5e0dfc3088b9c86933e844d0413d81de3d4a015c7c113390026004802b133227344ae83490a9a270c4ea813d1b550d26015834913c625cc6238d20869300ac72f8f9a827b17b42fb8e2914a5037e364813d172100ae00480df1a7e35fc004858901be34fc015850f0a9a19ec1a489ab138a275c3f78d4a8693002406f8f730cf614041a4898c91a703ac46947ef8b5a236a33dcd3f005614c42998cd88b13037c69f894f058b14044af40df8056143c06f82c513a225b46968f4681bf037c3f743499272267206fc34901be0a142808f7f13c90d2606f899d0056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec0f88bd6902724b427a8921096212cc409489b918e267a43fc98907de2712428c4f9132921062d38a54905f279452586ae903b135c57f47c18a2626c23c5cf3f00d51dee2e98f128ecf1eb45a58b348e7706845eb472f880633b20c6c4991c02152c0b1824d031a1cec50585d50536197a35dcde71ab51506278899a830306041cf42278452089c15681d48a7719fc5418b24873f14ec004854083df03d4079831f095a00e40e081ef1c560e7a351c00901c119ae0e083731a39198e33f89e086930d244d645fb82fe0e7a056c30f057a02b22fbcbf7099517ae18b8ca28ad30dcc36a86a28a870c9400d4197832e09c412781ed0ece0a82297c00901c2128c05d451b8012276220cc99d0d76271a1eec2b113310a5e2f588bb0cdd07260088296838b169471e415b92321c6c4a540c3838e228a030c18f1691002625280c3001202ec6298009103a018209bc3dd083d018609b8009094a02ec03080c30c8627a209bc6cf001104b62fd867081bf16842ca40098956129400480df133210846d540df8186002428d854301be18fc03086bd10a20ebc1d58137025a0dfc21f84a502b6072433581c50b9a173c04d809f1656088c5dd8ccb0d06317c41189ff0a023cba0e4c4a50012146c2a180df018604dc31f88510d7a0eac1d7815b0cfe20946bf8501094a25942b4899082b7030c09680610c7e21441bf843f139e25d415f8ef1128e19ac2e6809b013e088a09bc0c30012146c2a180df087e18fc04584a500c233743978a3318e60dfc33585cd0b9e07241d583a70762026c04f8b2b0cc601ac2cb859f024a004c546840309be012c07c815b0d06047446f882b10462d144ff8c671eba287463f891681bf12942a18d4d094a002428d85430832037c06180610bee140409b440f9b6a1e2a06fc0c300c217dc25281370b723004061812d113619fc4118b4b081e27fc4158a2712ea0afc447890d0d8a184442080df0a5e33ea06fc9dd0cfe20ac4118b4b081e30bc4ba88d1111e24341c080df17e504de43788ed116226344cd89651d22264c0af83991802265c33f88251056208c5668a2713fe2d2c6ff844d0c2a04da226c2bf19aa210422686dd03d60e0407682fa88331dec28d87c10a02129428d854308311fa630b8f9c8f8312944b2899313221e5615f8c988ef7002403080c30bef337431c8bbe8aff06940fb45438842002228dc3950a3612cc00487c1094a018442887e88a37030c28d40098012079e28081e68a670c0c4ad45318e0a2dc4372844d01da389228bc129065d00264eb80090bfe274a004c9a5094a145c0618d350a36002433f882b168a27244ca89bf0bee260a28dc6cb0c05104612e8240881f1044207451780c2030c36586c10c8620ba226c7030dba03b462c440f8a2e131a1f8cc3306690df61f787b88563261c1f789c280c312941be8060851b100c43f406181861dec030426d929a21fc4aa40618956269425284c507e20184004844d13a90186061843d094a030c14683f1081e146c44d850104da2774486888f11a219fc4158823185e2d2c6c58bf30a2e27bc03082b08a5f0c1c1818309128e257c5e4892c80c3145c2a985550dc203b4030857f01bd146e4cd8965087a264c45888ed10de09b44cb867f104a2b346ff8a5b0a2e310220cc67f104635fc4e2854d0561103e252828d089a34e20e5ca43039601aa1f8c0c312250a3606183971891037e28d89ef0a86094c6b440c3894a14c429980c3170a01f4006800f007a037c20c80ba8363168c3ae40df8a6614c4061800f170a00342528f67018614c4299828d01222df434c84a50a6214cc748852f1072003c5c2800d0f9a1e64016850f0362006406f8aed06060adc341882510462c0c5858b4b0a06132c0768d3507e2241a0d8c4a50a6214cc748852f1072003c5c2800d0f9a1e64016850f0cfe208c5a584cb098e34d4483850301da104420780ef13ea19fc4158a270a9a13fc0d886171e410a36061828c8943366c4f4428d970a14cc298826b801a003c25040c3894a030c05d826b051a1b3c732428d894a02ec32085310a5e0a441468d9b11c61732061c26b0a5e12942108d4d018609ac226852f094a1e5400484210a1e09b42808bf3921a273c4478975057e19fc09ec82510461e6c5a58555098e04f426540c384d6113429784a50f2a0024210826d0a1e21bc47688b1131a264c4cd89650186296c4cb40c3894a09ac226842113361e542978009072e190428786d10556030c33786750b9e122c673867e94b719fc4128823105a2b345a587dd0a0e36d46ff8a5b08223a3c381479584d610845f987948e1712943854bf3894a09ac210852f1a9a19fc13586410a1e208c5a584c708062fcc7244a5b899e32840778d4f1b7909ae252826b06fb02ec3678eae84d7275429789a5094a296c2ff8d3882b30f0c1e48be306de09ac0ac837c99cf20944168acd0fba1a742a583451ac9296e2528d3913a6339c287826d03ce34d433f88231696132c41687dd19e6131c7038825152e2b1c4158a2718ee27244df8a5b09fe140c0d84ce7894a3ac469c41e7894a26520d8c40f01de03b40f384930baa06c45cb4cdf9f0e265a66cc8e11c162372662c9ab125a257c1878f6a98ff24b4744891898bf273c4ab8e8912d92086181882098af071c2bc4b2792c625ac59389669883) (ReplayFast.packedGroup 6 0xadc15f82c305822f2c57687e10c3e391474e81fd0dca1c441c680e705f107f60c9818d1bc600dc2c281e50cfe20ac51386790b16101c40d4193831a378c01b8585080230ac33f882315120c1c4ff88250022003c00687cd0f3200b43cd8ef10716064c32a41e3965e1874237858c8327218431a888d0e2104c62f68b4081c3208c4ff81e5060e20ac51385870cf20bdc179816d0aa616346838b4b15be1c3407580ed09261b747028622816706345a18de2806f0044007800d080230ac01b85190a26002e0058838806f0044007800d016600dc3f0835d026206346f184011856233c3e7867f10462a2418986b303c60dfc6518193078a2cfc36d4037831a378c2008c2b001a004400780b3119e1f3c33f8823151204c474e8309198227fc4128acd06261f3401b8799005a01f415f89f7070a184466986e915761c0c3ef80811bfe038455681c8826306346f1840118560034008800f0166233c3e7867f10462a241898037103604c43f089f7070a18440fe8abb13d2241c3ef8081103e15b4153413181660034008800f119e1f3c72281e2816706346f18aed06060044006800f15da143405987df026206346f1868310462a242008c2b0d5e10046158519095620e2098c9e9031a378c2008c2b0d06208c4ff82b719a60044006800f0a1a20943ef83bf161600f43e680370f3200b403e813103920acc25085ff012203843e7861d044a1c0c0d482d306a23742098c4011856003c008800d1b0d04561988c9b049608c2059caed031a378c34182b7001a003c0088825161600dc42c807d1d3a02cc18f834505a60b540d480b704420ee408a40b3801e0044006867b10623a7418f8aed0a1a1f7c0c68de3080230ac3418823151200dc03e82ad0af619844fb87e106760cf4098825d048201ac53489fb044e02cc24f86888cc31004615800f001a004474e831f0cc20ab61bf840118560adc15646e9880230ac008800f001a00dc03e861d0c32024464f81c8855b06346f18683104627fc1798a89104a1ac43088081012216043cd425d855a0974110467b801e0044006850d0fbe0044007800d094a3b0a286c4010a1a30aa330c57b1b0e0062286c18d1bc61a0c4118a890a261abc308808101222f9c0e485ff0a1910060c68de30cfe01f40078011001a00f4200881b00123274008800f001a291c4118b4b0012327459a8655894620e2286c4f50f9d12862d48cb888031284048429d98de1632135c8750a4635420d8c523183d063640d867b1072003c0068011080200640c6809103622a6461541b1801e003400884010032063404884990cf60e7c41c8009193a2cd43e38c2f116e20c43638c690d42184448a418d801e0034008867b031a28f43f1418d801e0034008803d00fa06342508c2a831b0634020800f001a00442008019007a06c43fd84990cf620e43e68799005a14646c3826b0a1a36241f68b8f1096213461787dd04a61974700854b053a1ba2286c51909321eb45a28c4f15121f6c40786b51c02094c6c2865d0cae282c32a426b97621eb46f0418d801e00440068401003200f40d887fb093219ec41c87cd0f3209ac61585191b0e063403b8bb108121f5440587ad120638046e082530e79063633d88390a320632135c01104d506360078011001a201c01e81b1080200646c386af001e0034008840100321fec24c867b10721f343cc802d1092212c4268b47185e1f741298d850cae38040c686610dce21d43e8850c900f003c00680110802006401e81b10ff6126433d88390f9a1e6401683ef09e21f7c0048c2b0a32361c3bb86af1092212c4268c4f168e30bc3ee84ff1b120634538467b8022003400784ab10e23272200c00f0022003436c867b0012327452d8401107235b451888068803206c33d8a5b14aa2bb4200809100fa0044007800d006e204c2c286d910e62f1474e4a5b80fa0044007800d006e204c2c2867b080202440f28009193a16b440d87fb14b620e42068b250fee1c6459a4a5b8cf60044007800d0012327451884a3100f1f3c27c88328cf701f4008800f001a00dc40985850db2201c57683171082296c2d6881b0ff62a0c41c8bd9094619ea541c09103ca30ac008800f001a103459287f70e323c143ef80bb1a5e2dec74e4a5b80fa0044007800d006e204c4038a5515d9204e2d98aae900f30ac409880701ee32740078011001a291e278883290e7079417f80eb10e628565db80f0900f206c36c8d2f1d3a00340078011094620e42c2803d0a32009c403809090270b1c78b48078b4e33c44f447b181da0bbc70443b58dae1ec20fec67f1056289c0078011001a078c0fe83b5185e20945668b030f9a1e640168cc10a0a141c4f7807b1416201c2ee869d04aa09445238f2283fb186c30481fc876b187474681fd81220724251800d0022003c01e807d10722e3c308859d0b52206c2c28b8f163e09fc28c867f105a1f744158b4515be20945668699001a003c00887cd0f3200b45478cc1060e1f840fe8e330bba06dc57681051c8a0944644881283fb14142838dd11b7e37d438140f583fa08aa079c0ed142a16342c586171a3500e607a80f3076a00e23f7cced16ee166a323c8f5001224421fdc7670fdd083e676841b0b46191c0d0820f07f528ce60689229227279428989b891c731e44f248bb918626aa01dc4b10966)) (q (ReplayFast.packedGroup 6 0xcca45bc4dd0a8522ae69c80f7894a02ec00480f70daa2b5c3aa8dd48ebb106c2ca464b934a249c3ae864a85230a440fd488d8956128c44686bb114f1b5468c488d8956128c27886bb10e31b5443c48598c36094a427c6d30d7520e60b08df8906714d447f48318c7e190400540378f16128c2f685731a861de4772803714dd20be4ca881b89e226ca403cc4d02151fee2068c3916d91ba61c286e88fc7144c4c747e1914e26723efc4f113211f6e4b789410f9a249a369cf7916021b4c5b0415b82b6259231bc00b073e18dc51b47d38d9e1e5a016c3690eea0d04057815300591f46360839900151bbe33f86ef16090b3e16784ba8f9f25446818519001225823e6c0eb060a2e9c5db8d408f77005c3e947b18b622e6211fc6c70d821afc11f8799890e0e7a3c5c6d5106d1d765db8c0c856b17946a24287878a0f2c14382b48e1b2fac35743e1802e0f840c2462d802e2f5a066c10b021a02940664485890a166c5eb8e87109d18ae315862d00150b6e2d18c5d14c1053e6038825161603142ea87b9018a0c3c6118561015a0b6c0a78e5a88cf1854233865687d31b841f48a0a8dd30afc7218cc68b0b171c24085ca889718ec225445b8b8e173422d8442895f12bc2c244cd898e133428888c68237137418e80d702351ae626e8e708d5326144c4897f05da2602344c6131cad19ee35c8e7c8a6f14dc005466b991a25f2330c51f156d195641789ce8c1f08f41a0460d8c3e0e1c35846058aa61e6a2fac399072e064a2b7c3ad0eb9081631c82051b351356289898a88c3271c28989ae8747043c06883a30b56183435d85ab00750e8e10c834501a2043c0a88bab07450ec6755887a8747173c1d8846107461a7441d87bb15ea12ec33f83dc88c3173c1d880b709aa27844c489c50cfe2094581846089ab173c1d8869d1076316c57a867f1386261c230cd9f03523d3a1d8c999159e266a1d1c9e1133621fc3dc42198ade0344087831305ba033c0e0808309621aea0f7c393067505fe1c9800a82a3019c032837101a632b4307410f88c2043c2f985f51815047615986a8821f0c4c1b982df0eaa1b2c23083a301a2034c067866b0106043c256803b07be33242cd81f309aa00b4799410f81a2118406980cf0cd6020c25680d106e60e8c23083130eaa1b2c06980cf0cd6043c04184b105ba332410c83c102a20cf4799410f819e020c18983b105ba0c4c10e810f023a12b426f410f8626043c0bf81ef1dad11863aa8461095e0dcc18982dd03821616256808288c31b2c1d180d106e60c4c2c2846105bd15ee5448b4b0af61aca230c0dd08c116161b9831305ba0704259c4b30962020a230ccfd1992118433f882315122d2c359837f15c615ee1c28eca8adf0c4c16f44a786fe389a230c92f174626b21d1c5ab054d034618984a901a20dcc25382dc854f1b5456140d1810e11842548c250626173c068834506ba02140f881c1108a069c28686050b82285c25284a3009208841dd83a31cca0a9a286c5a90566088a153c50d0cfe20944118acd15122d2c34e888f121a23444ee89c5137226ac4f288851d260a9a068c31305be0b7406884a7838202162538083810602122b6c84914c5021e1898ca306de1e2a042c087010a002a286c9e3125626dc4b989a90a46338454744a18772179c200c9e509ea3ddc4dd43b98b520acc1dc86270ce223dc2ca43b98c4e17a433884570b890d5619184db0d2d03d62d984dd009203d41144337933213e44db42c18c6618c400542ad8a4626e2153cc910a4621b443a80810f6227ba12ec6310da231143d2847f1e162ff451d425b84b60ad212cc01700d211840c24241857e259a112c86d14b221d2102c09f0b9902ce29b853503250246018803301e10206357827f0d6501f62d58072807b16c443240378daa0062016c36918063b2200cc3690d49004656e856f1449003e36788031012003675a818c8017002c2008c2a801727a401b818d1bc608943e7867f10462a244128acd03260244008800f001a1f343cc802d00fa02cc357817101020e2c313801909ca00f4005832913de20cc2858509141500f60c68de30cfe01f41024037831a378c33f88231512064c0488241044a1f3c0c68de30cfe208c544803d0c221abc0068aed001e00441bf838d07160964193882b185e20945668193012200dc2c287cd0f3200b44f4862713f20064429800b13de1e3c12e83551416175c34e425d8022003c0068141027e1294285883280170044007800d0a52149400542598022003c00687e1070a06346f1867f10462a240c9809104831ac43088080844b00dc2c2818d1bc60044007800d119e2bb45458823151201f411289f70fc108960068011001e233c57680370b0a06346f189e900fa2a2c4118a890d621abc1bf850f031a378c19b822483930b5c169814b04b2017a01ec00d0022003c0c98091007a22aa03ec00f002200340c9809100fa00f46e44193831a378c01b8585001a004400781931062233c576830d0d0a208c54484011856072412086ae8393003c008800d032620c42008c2b0c2617fc0e44241880230ac0c68de30022003c0068c270a32002a112cc27193907f618381e500b9064e0078011001a3b0c0c68de3006e16142008c2b0cfe208c4ff8a891056289c008800f001a1f343cc802d060e07940f181930cf2) (q (ReplayFast.packedGroup 6 0x11e44ec85ab1872310630889e706fe03dc61fc959128226cc17f82b70c9530e6363875488f311e4611483d907a20fc61787dd170e0a7c6fd4c3181d621d2552c5111c022a92615ce2f13a1308e58989d69497292c4e748f78b4623da605c5a30ae5300e26b8bfd8956379a5fbc6270b8d2fce32b865f049e09d45044bb9819600045dc4be98c3214945844bd781d6100c76f88ee9793185c67b4bc785fe0c1448b485190a226ca5e2c1d918612efe5f58e56976f02d42d980f89747135c6284b998946269229bc67f10462a2466045358a6a14da006ccf9106600320f3c4f503ce26ca5c2c009162501fe03f859c96fb2f1c5314b779bf22a325b9c1c10a1900e620d841d00712d862958f0096931b64699479780122792317c6d10c5e1e5a5a1c5131acd2cbe5b8877b037615aa27dcb2f0c3a13ea50dc35114361a725a0c5a50d452cae18182b710c12bfe15b830306a6330a14bcdb7052e027a57ac5a905662bb623a8670816717d405986c095cf1b6416d4a9f916e03e2546ca8d153e259427a84a512d12b4e0d081d0953f12dc2788a9f1b6514a62948ae6816b137405a4ab797ee2cd2557c4f512e92ab60f287fa953f04bc4b44a8d95a625d2545c4f112c9228e33488a29507258c59a89668b0719e42c182f694df2a246484a5b89322e2432f846904ea1c0a52cc5d5036e367a1bcc379148f071c0424a3d90aa377251bc2bd017e0b5a1f4cb110aca158c0d983e8944b135c1cf4889852222240fd49e78d8e1afa3fdc54d0ff5244e24c89dc81e703bc07946358cf218d2233c54d08cd08fe369823e919f002461f42058c720812461c01718e922fe15f8dfc90bf189c599413f8c721712097cb1501ed020e0978082826b04d404140cf819e020a09dc13b010502c60588082815f02bc04140a38146020a00ac015027d004e009813e8b0b2eac2c2469f97d62e2219ac69f09460cd2386cca517111c2e18988ce8d3f17b413089e102a2195433f882316963cd232ac9b90a2226aa14ec29d137518fe489865484c317b40a886bb004e16c440e85e50bda05440138321007a098427a85f1936a26ec4d8897d1532267a2e0c3211a1112a64a9807312d10d0e47f8928853b26d44d88d4712f9009e19a85e5004e05442f685cf053a27744f289cf1372292c1a18988853b0a7447143438a261c345c4429d9b5a0a7427a897c853b13d44d88a99031b128c4cf40278bda054401386ba83031b3c40186bd0d8218fc1cc818c804f1b3c2f88151175617b42f285cf0946012c01386c10d7e143c308863f0b821e640c0817d02ee0a742548e3511860d0c34f894d1236258c1a58b730d391a7e34f84f513611a7e2068ebb13cd12a606a84dd022d0a764e789471356262420681e50539009e25185f102a217b41bf80ab072a200c1cc800b0c7e1af4287847f0b9a08b4013895f139e251c4d5892d10e62622013c8bb09521f0c3b0869f117e205c4b68919004e24ca34fc94d102e258a254c59109962db4075891a810b12a404245f1975617ac19a45ef8a2624ea1d1c51312410cd62f681510d7509864ee89e51356273c4dc81b1131105664f289751356251c3e6892c82a30544463815102b2168c18b8bbb0669054625581510d460e8c0ac80090bda179413085ef094a12cc5dd82fd0d06208c544869f1c720e146d945ef801227344ed89e313522a644c3415187461c2c0a880090bda3dda0a8c26102a21404252896482a305642f685e5175617bc184830702a2056433f83850b9e20944118acd151227fc34e8e0f151e2bc41a285f110be1984018803311dd217e46c821911b917c642d821910bd17be2f685e50d062094566882313fe2a2415f83851ace27dc6a08af119a600c42528c150a0221bc4768660874700240ac85ed0bca09844f289e112ea221412189cf07463bcc6b343a386120c1c49683a3128d090e4f28a4b1685056625281590bda0984004824282b305642f685f10bde3ab401dc4ab0075056600485ed0bca09845d585ef144a129460a81410b9e056451e8a4712c2257c51b894a948f19fc4168afb10462a244158c2f104a2b347cc89e511a225d44cd8a4b1c1e2b6c32b892d05720c3c6dd8e97068e353a51ec92512ae0c3c62f41599afe36bc51e867d0db63c441bf8159063e140472a41598b9e06440ac83c505320d1473a4a3d8cfa1b6c2e789e514962cec33f882b104630bc54486590d620a6418f837f02b128de452886311c228c633f8be7104a208c28e8acd1512383c3304a25894a17b405d8f9a82a30c1c4a1830902a224a2296c4a506f509865d581330bde12cc5f1860e82371314288811b0a5908161308204940b0c1c415882301c2289c4ff8b4b140a2dfc07786790c6a2d7c6698710942f261447f89db1396131433f882316962cd44da80090a5a2db2509c6d51a5505d6308829c823700244da40f98096046c18e84dd17d205d425484a301f11346268884893db0c8c26e8a9e93d31a9450986a091ff27a436a88ff13ba13d425289b480ef01d403b862091ff23fc4f4cd2f1a56305248ac2b7037236a2483c3950789240e363868e91ff1b5460a4037806e03da47bc01708361fba467c37107810a560c18294918f129405d40f58b660c8452e86d9056603d4046868c91571294455426993da15aa113c62d044d075613481d500d2) (ReplayFast.packedGroup 6 0x2428388770d320d2c35d80cb119612dc3d484550b9e111c3b08b0b0572293416a82570e121c145b8875f0e3e1ccc4d98bb91c4620141fc83f7150a03ca065c00901961b4400480cb159a1ea40f386290b9e1d8435f837f1b4a205a197c5c9045a2f8419540cb959a1ea42e88dac80fb01f40658acd0f52079c14a8761065e173c1e88dad0ba2232a258c2570e82066a1e8c6cd15e618a435f837f0306205c11685c908fe128c31b432f852a379a065c0cb052b002403ec07d0735032e27a807d019631e434c86bb09ae13744be88bb12421b3c41b893b10e626c40d3c9b30b4639940c083ad0529032e585834b057201f42e0839b18aa0bf416a8a4d0352299c3678a610012111c3b08acd0d321ea412b84550d760f443738737010a22240d3822d06560cbc0b580a709ea04a203ec07d019612c40d4856300e512c603e84b106962c2c15c82d9003e156456687a908aa141c32984470ec217e2258cacd0f521154283807d0ca6111c3b082b9096221ec2fcc5df0b630e146f544b1959a1ea422a850709ea01f406584471c6612c443b87090dce1d7c39085b1035206e42b1893a8b6312dc3b08b0b06960ae4638829705b112c625280ca86870c04602407d888e1d845858acd06961ea422a807d1e8638cc1a1888709ea141c38486e70ebe1cdc64d83850602205c5268e231b8e0abe03a812880fb01f435580cb09ea0abc03985b1103a12942f842af959a1aac28384f5088e1d844de887b138228e42728dff0e661d5c1a583271e96326c1c288491bca205c3bf88ef03d207ac118407d81960b1c258838500fa01cc35c881d055e2df44d044b186962b343d485cf1616168c2ba81a918e212c418083428963032c1a58b0b159a1ea42e785a30aea06a463882b905b2007c2838455096e111c3b084e51bfe1b9c3ab8721052f0c045dc40cb8a02379c05d86ab159a1a6419387a90b9e032c7a18d39132e189c36c85a7052e171a065cacd06961ea42e785070a0a21bc05d844716160ae416383271322168c2ba81a918e20b6417e8efb0db2265c27284b11caa1b9c0e1872101460c04065456394ba16cc19082b309ba1fc2223c44709ea23d2223c5011b71066e2ae819a828f15ac2b283ed1c6e39e40a3825116e10fce183894887d7168435142f982722882161cef7095d06de57081e505ee0be415f8a2a81a3034427b85031aaa26ea068c9e30cfe2094581856308a203420d6c0e305ed03464f189df0cfe20945818565105630bc488889301a206e42238bf281a3277c4f1867f104a2c0c2b28563080225841f580d107ce262a068c4b70cfe208c4ff882b185e244444988d501a20bf41898315129224bc0db81ad0e0a0b0c07187a105ee0fcc1008f2c81a306a41b984b71222224c46a82e5016e035c068892f0e0a1e841f9849917e606b40718afc81a30dcc0d4824f036e19644a486a701a20c4c61582e501b2159a1f5c40112c20dcc4f1867f104a2c0c2b281a907d606dc38a894887d719fc4128b030ac626741f5891111261c143cd889311aa17e2347c4a51375176e1c88f4d08761f222cbc67f14fa197a02fc1b9061a017c63582511cf201120a3c1470296043228dc51313690ef646f83bc8187054406184b289c7169c6db44d384e2176c2ee870909c512362968a8c873712344ec8b15073512364ce8daf025e33ba240c3e31bd90e6e25288e2872f128c4ce420f81761aea0bdc17b002503ce2e385cb0902110a074cbbf0cb9039607480e513e501fe36a831706e60f0c24683ca804b01fc0798025041e30244ec420f872e083c56c84d2841f00941cb86b900fe274c0798611041e33b42cb840303b21a3c17e8317073618442cb8ced062e357c74386cf09061b0c1bf80090d7230fa1cdc98b125e25244d689590932010407580f10f6a10ba107c927128203cc012820f13b216044ac420f937e0b1c079820f13b201fc620420f93a603cc10784e71845083e10787971371083e1858611115e2a343e989d880ff03cc0128783072e1a3c1918025041e0c8418b80f30c22146c4ec807f10a20e6a347c02501e61a3a107c02501e6083c3c1cd6d0d9e2762107c611004a0e5c2cb80f3041e1a3e43289d8841f0c5c10744d381e6276203fc9030d8e31a44f38c13163a134c03f439793a603cc3088c2b0f06275c63489e7072e1a3c4e980f3185618443c189d713ce0dfc01286c70d2200241538321187d1a3e07989d318561e0c01289d70d8e1a3c00484dd105d1e0e07989d3170a30aa38cc4af0b2a165c20e8ef48b030c5c43240f381e6275c27a88ab136511e614f85d9170d03ce07b89b31aa6009436a86ab1dd639b41918ad701ee35b46648719134900960128eeb01e611e407b89b30b5616044d28523134a1b546978719913e1f6a2c0c4a301e7265423c80f71035009601289c918a611e430889d913ce0dfc634850f01ee0e844ac8c3901e61e0c4d2871916da260a079c9d908f224e454682bf18a6269407b89b31202220c46286110d8e304c634839f08ca279c1bf850f1306103459a8bb318421f1c2c08a2701e60bea61cc343136a30e44d34c5388f218444ec89e718d20e5e1cb8534804b11e430889d918d20094626ceb10a6931261a189b5134e256c61cce5d1819009623c89d90c221b1c6098c69073e023407b8c390906009405584b49873)))) (q (q (ReplayFast.packedGroup 6 0x244432386cf1592115a04ac095121a043446e844712120c8404b89050b661b641aa8837009205aa04bc6ab088e2424036806f009e01c402680510126091c08688dd012e0bb430988f91a1223a421a89fd19190256223890909460cda049c5170d56043446e8447121216ac2fc890d0c6e23c404988e1152a0c6c21a833901321f541bf8a890d5e2404308838511ca16541ae8b9d07be02c416f40938c6e23c42fc890d0a2e1aac08688dd088e242404980950642191445b801b11b210d40758301100e1f62322c63711e217e44868517088e2424476864511ea0dec472807d108e298a322c5f909f2243231bc5f9121a043446e8447121216ac1908acb19a117e608688dd088e24242d585f91cd9026604a809906721dc458f45f9821a237422383211211145e48884471212043456c88dc888f111c478851711da13c471845df82422aa22edc08300d516fe2888cf2888f2f3c19cc5110a32191a196c84503820212086c10d121219fc0868909060e20ac56f8446821b043419c832c88af13c4476433988ae243419c812f11e90ce62df88e900da01bc0278071009a01440868247067223c43b388fc8673115c19c890c8b7f23a4036806f009e01c40268051021a091c22b890d0da6241446c83fb0a2f128c47844fd8a263d2222bc4fd11e2115c482806d00de013c038804d00a2043412388e91532145a27ec10d09f9145e27a864688af043422b88fd09fb128c47680bb09f223d222bc45711c21edc37a806d00de013c038804d00a20434123809701260bfc6214457956601b4037804f00e20134028810d048e15c42a681e511d2115c5d1832d91da02ec196445791e2243c20687eb0f59111e036806f009e01c40268051021a3184123410d80e201bc0368051009a013c08685be886b24446798519180623c213bc1d91b6d04360868276852f17945fb410d821a0a5c47c8d431a9206a436a890918362384186868114ea368a14bc297162a242219bc12f11da0cb627888f4852f0c1c14b89050ab207fc04b80990d0220ac6178adf0cbe336417cc5cf055f0dcc3534297821a1b5c31385e70b8a19b422b8aa707690436086829712110436183810c852f09dc086829711c20c1446c87ed13f615a214bc2ff021909de223890c821b0a5c48485a7120a013c028806d00de01c402682770ae207fc0868cd90e9e203c1578b151219043614b89090b4e2414027805100da01bc038804d04ee15c404b8093013204340ec820b0e9e203c58a8e1f1219043614b890911d2169c4828093013204343a9874f14be203c21784030b3e1844708410d852e2424027805100da01bc038804d04ee15c40ff810d1b450abe04b80991c3d04360d485a7120a3a6c47480970126025404c80b7055e2d3421783ef0ac2100c476859f01f2184446c865b14f60432157c0b7012602543d787b7152e1cc408688d901ae1e7447642978d0220ac56f82770cfa07fc04b809304160764342882b168a16f404980990c4e37c42cf42778b4623a42d08277120a242404b809301321a144158c2f15be2d146d1843103520f8c598857884ef168c183890883ab383415041c386261d420d0c5db034210ec21f8be305f2002a0d0cec5119d066e2ba8199838602120b5c3210db20acc2d98813155608ac0d081d4828b10345a58b7a824302840908021088e2b343d4825708aa141c66b8acd0f52115409080210bf104a65448ada82432c2c15c834b05b2007c0508447159a1ea422a814d024215642ef8b0b069631c41818acd00fa0ae43b08deb01960e144f1412196160ae41a582d9159a05343d48455003e31c403e84470f36048418780b9119a270c73c8f7082430ae4585834b05b231c403e82c702423c944e14121959a0d2c0a687a908aa007c2238761057238cc5e986e70e121cdc390875f1772048427c8128814301f4223876116162b341a582b90f52139422a80a1096e051427384fd02d631c416c801f0dce1c24390875f17720c3c65d416b828a2b3406584e50f52115422384fd00421c243a182b9058e1e6c0b5819a828b032c163814502d707fc6fc414582d610d456687a90ba213943b0814482d70c9c1638acd00fa032c3d485cf0ba20d2c05084b708aa1394223876116160ae444589b713863b845a08575035231c416c814d0dce1c24390875f052d0286566844700fa05ac44580cb1332103c3ab87330a16278c19b834b0f521d8458582b90c920abc16c80bf02521e6c050832c82d70cdc56680cb0f5217442728761086a05ac4ce8649028b0abc0a28e2104ee0664395875a855f0084566863682d710d40108acd0f5217441a5845509ca111c3b08b0b0572142c20787090e661d5c3a1827702520b5418681bd000206643224129959a142c3d48761057202fc3cd812902d60aba21acacd0696032c3d4845509ca111c3b08b0b05720b1c63882d9061e007c0a686e70e121cdc390875f177202fc3cd82af1d4202861c383890142145a157c817086a0abc0504337959a0d2c03e80cb0f52115427284470ec22c2c15c84e709f213f419b899d10de1b9c38487210ebe19243618c7105b20c3c5dc46c3959a13f431bc7a908aa17e622382b90bf109de1a582b9065a388413b8dc68bf312c43cd4563919a222c4f944dd8b5e3b321e8c47f07b215e2065c4f5001201f465d8303159a) (ReplayFast.packedGroup 6 0xa40268dfa888f01346b4443d80522c4221cc04d0052114a21ac029009a36fa126c0290499109e0148d4e87d700a40268724800b00a400243df80521b821b8c0290dc90d5601486dc867300a402689ee866f00a40268710856b01340148702855b00a402686ea851f00a4026870680f700a4026807a84c30134373425b809a1c22115c04d0e09088e0268a0a842f01345b8412b805201345154115809a27d2086c35d03dd04260be8798820f0afc4b940d19e8e2742062c5cd08fe116a058c9d1138e153406840a981520a3c2bf40a98b9a11fc29f845b0112041a04cc9650fc62a3a04bcb51184e27dc4b4402f8da220cc0174091809a00a43b082bf13ee2a3c1c28d411d062184239872500f602a43af8114806f1b44004831506ba2b041ca8037084e063c00a8013019e0b7a03ec28304b500de1ae8906806b0dcc3f6856680670cac19881431bc900c60c883c0805f10f4005402980522334017867f10462d2c7038328805f025c458882b168a208c456802f117a27fc018402f805e00d43714031806200dc46a803311de22a403e88a101221fcc086409780520f7a048c07d114200dc46a8029119a00cc01888ef060622a43f988a480fb00a4466830700522334340802f006620ac56f8209105a2bec41189ff006e235401888ef01e222940d488a906ba00bc01882e31c5610e201bc8b100120242014c8ad005222d404b88d5006e00c401a851900f9025e01b8029116a00c401a80091172144403ec4c9042e1f1a01bc029116a025c4608031006a232436988d1006e23540048ba91172144426487c3062e18bc452807d115100de01488b5006e025c46088c90b4e146405a889d005222d404b88c1006600d44208a0f114900de01488b5005e00d445880370132227419180971182168c4588e6d0a02234204cc029012e230407d809905fa031405888bc813300a445a88b1005e00d404c8037806e22f204cc0fb116200a445a8097118202644528317018b13845624099805e00c4062810901321ca2058c029116a22c40178035006f0fbc058842c8053025c460803715ae228401484d7116212ac048c4f1117100a601b8b0d114a00a4048889d0616384c1aa874a8123025c4608037005222f4019802f0062136c5ec88a5056e04ac45082ff012104ae2d58a28812306e455c40378daa234428084a3116100a601482fd012e23042d18033005e00dc46886d30f16232445088f7012235b452081a9146a29941044091867200de1158029062e025c46085a3006e234401482fd114a02443be807d091900a604b88c10b4600cc0188acb025622e4004837b11aa22a401488a5108223244778781042f2d1451a4029812e23042d18acb025622e41bd88a91542227445880c5057200cc0178031060200a2095c0971182168c56584f11161025e04b88b50256088c2be8033006a0ab42a688c5117a098419b858d0c220fac46a8613119216b415a866f0d22085c559837087d71afc35e8e2d0a690dc66b685730aea3b9444885c8855b0dc45e88337117a1fe43c287f714be0ab44568097116a04ac111802f006a0faa1b8cbd1066e22f43fb8a5f012e22d40958223005e00d44528371063622b41f5cac90dc622c21b8c8a517a21fe44508223012e22d40958bd9113a1e1437a8033005e00c418283ea866f1fe43c286f50256088c019802f00620cdc45287b111420dc41f5c20903520bdc15f87f515190dc61118097116a04ac5ec889d0f620c1445043378ff21e14095822301220bf417f8cb111410ab617e8090825704ac46642338c5208ca095c12b11aa19fc1118033006200d44158823144e27fc2c5858d0cf2184435f837f05f508ce40485f50d7d05ae1ae86031c9614d2095c16b025623220b5c57d006600d41198303060e2294450811102d508ce156823311410ab601a8033142222f42be8031156a03c408888a48467088c019802f006a1a144158adf168a289c1058233164a163414c88c9118a22f430885e50ce622b4245842e8447088c21a882b144e08cc46a80090d960ab2111c337119a00cc01a816b11920dc411188ac86e30cdc46486d711a20fac115c4f51171088e19b88cd005e00d433f882b168a10b41f18a4f118904460e68313056616bc5dd822b04460dc46568ba10092044459f43718b5e07341b88a42887302dc084889c886b0cdc1efc67f119908ce019803504650d564ff8090855b0ab445c4337866e025c45a8033006a1b6446486130b1a289c42586af0a2612ac45c43398daa234219bc6cf11a9043604888a4812f043445c8097055b13d44684097812e233419b82ad11890cde36988c9021a22e42628031006a1b1c46a8cc909a21a22156c033006200d46a488bd0a9a3932086c031006a002446a810d119a1464649416b8a7622f2095c033006a184c65b858c821b15f446340b18f5a02665a58e06812f1bdc7034095809a2d2c26580ed15122ba4359808105de386a049c23d046a04d4095843900d501c636b8ba480df26d436989b680db1a3423b867480a30ab44d5404f809a00740178a0c809b111c4848093012e23d405d8647012a23c4036806f009e01c40268051048e043446e833919e61f545448b8f0c22184c07a8904812f0254478806d00de013c038804d00a2024c12388e9156e16fa04ac4471212043446e8321012a)) (q (ReplayFast.packedGroup 6 0x24ec01389af1a5e24840848953061622bc54687d30c72036c4d8410983021b3c2c08efd021216dc7328399040a2892084c3170d9e2b04301816b02121f4a094c12912a61b4c4dc806f0d9a05ec490818d133e26cc3d28629151a1afc065837f17350636037800f136505ee03780ab109d04a6369806f0e7625f442089b1018224ec3a5806f108226c43668233136503d628386dc80df04a44da818d131e01bc4a98841174603d44cf406f831a263c09489b512fa030449d86d91a5e24840208027135e19f403789b910ee06e418589b302f6316c3a7846b0412083444a81d909a62f6c27189b082f70e6c0c6898f025226d436c8d2f1242030449d830b004e26bc0dc897d008219f403789b910ee20ec4248e330a0e141411187651002380c3a6875316062bec52f84a3133e332458f8b8f1bc202046ef84390c4104a61cd80c1025212a40c6898f12fa02141cd818d131e21c44dc89b3093204a44a98027135e1744060893b10ee128c2a2899f196a1ddc2c4861b1092211c4268c5b168e2b343ee84cb1c662174283854b08a6058c3614129831a263c4d981290e2a0d740428e99068217ac0bd412992fa1264060839b004e26bc43889b90ba206344c7893b10ee2a34251899f199232d40ba8619063603e4490867508a6116c3ea812905690c6e23c8ca916a5089e30c8338831b063411389b30daa2c62146c28d0ca1089e1cd818d018212a433e8732831b12dc35d418b95122d2c35a8ce5098d030643886bb0182248434985b3136a22dc4d8897d004e26bc0c5839b165206320c5c0c112421b3c596414580861bf419b40c1844e25f42f889b101820c6c5558ac9136a267c3ab839b028a062c308802517be2c644dc86bd0a1e009c4d7854d10ee0e542fa8a8c831726d40138b63135d051601389af0b9e174435089b88183009c4a989af12fa17c44d8854d03fe21dc0b089b50932128c4cf81450fca202c3b787290f5a39ec1f28c2d07ce062c05c80c1042e02140ca835483170c0415b8bad05ae062c2b0868c8be32b5c113c18d044e254c34586cf01eb131401389af0736332407a85f08d1703ec113895300920c6c2d588eb0109089e36c802701f60b1c34589b10b56128c4cf89af136a0c8436786d512fa0e6c66489b9009217441138cb503b218446718a0e8d17128c4cf86d9136a1a2c3abc027135e2ca44be474186fe1cf673289b28d171b3c1cd44bd8b9e15a20d3cb750d6105d65cf8beb1c1d009e01386d50d76009c36786d902ea168c25185f082eb009c0ba868b034e2eec04241a7804e1b64367817509ae17c413180270db21b3c0ba84d70be2121425e8d5e82eb009c367839b0b821a5418b83ab076e12a44d9805b999a0212013c8371276016c4be81a713621cf44d98027001e267c20681e502ea304c2e2847f073d05d628781748e7b016c0c089b2834f069c02d473b92420b6e05586ba80b71cec4da85ad0d220c8c4908a5512a60b6c4d88837127619f44be805b10e635b44cf473b8cfa194c16d85f10946016e02d873b1361016e4be89b7106e1d0439e831700b612bc490893b0e970e944cf474187360c8c68f8691133e16b46648c1f13691cf64db883716ee1ccc35d473b936e0b6e41b839b0b462b0c77d82fd064624844a982db1ada267c664889b090a076450780f108061dfc676884917a90b6e44682da8e67227c4db4731811a02241cf420588fe120c102472b954e29a22bac73b0ae91c9640f83f9010d00f6190803c8e47355c390c7ab066d1c5611e80848e230544451470981ae305c04246c18c761732316c08d01121f9a08dc11b134d130651989ae863303ac50a8c0c85c30e7c0058edb0d81073606b8319039a0b82131c26301090a2650c804909820a22131c1f10c5904b6032812d04c6290a260c1cd1d7a0c6c61284c105c118be669862e8e0f03540ae470594d226ca381c6131056208c6178a891c1a196237ac02513a906d60da83511b611bae50089d48dcf0c0c55846e59352311c2888009136d1b8e6658815128911ce0e38e2a81c319e441189ff060e03842398cd3066d03d64d8854d12fa2edc206892119421efc3e38611144e03d45bf893a877b2b9454642a3877a2a32105c2090416093c15146e186aa085a36ec2b5042d158e2b18946874b10340f280eb060a2dec72687cb0cf20e922b1c9ab131224b4439895e812b268c4d8892501d609aa014c029012901360268562896301342584147809a00a40a341b7805201340db46c3809a1cf202fc04d0052017a072c029009a0392346c04d17e51a260268b2e89a7013426946758052013441e466f80520134552466d805201345e446618052013452d465b8052013451843e9809a00a41f44647809a00a451e464580520134502414f805201340a74637809a1dea31ac029009a1982070c029009a0382317c04d00521c8a2fcc029009a396a0e4c04d039104f6026813c889b00a4026844c8a6300a40268530881f013420745f5809a00a444c45c9809a28222dfc04d1ae1015e0268056808b0134022458b809a00a469d453b809a3aa2151c0290545145e026802916d1134602680291965048e014804d024513260148e78892700a40268c6c891b00a40268d0088ef00a40268cea833f00a40cf4473805218d222dc04d1bfd115e026849281b700a402680da88a7) (q (ReplayFast.packedGroup 6 0x9de01e827680a300f40288693116e16cc13bc9cf09463062028c947016a271401e89e500a2273c0f28d2f0db227745908a271096129431f40518d72169c07c803d13ca12944eb84a300a226ac04289dd1312251c07d8df9122625d43bb85891092212c4268b47185e1f746c58b9f041338040c5c24d0a95060613b89d6816b060401e80b5139e0a0460c81610db2295410440b58512251c2d1803d031601bc0c089ab0516295457380b512be12145e3892d03b20c62145c1811356262414489470b4600f40c5806f13ca1aec35c892d181a03ac3e3826b168a18443978c648513168c01e818b00de27940c089ab0d761ae4144892d12be303418080eb0f9609ac3c28611178a03c20c5c4a503150a060c0803d0b5a168c63e418b8176168c1bd803d13ca06044d5818b12be1eec4428b4f0806236c3f7418b9312060405d8ae71226277401e8d9706f62a344cd89e500e6170427080fb151a26240c089ab007a27943bb85a3111e22145318b4f0316212442584030faa2d1c27f85030b3633b42a58d8b03b2184412686c3053608bc1404181894612ac35d4109851615fa01ec2af1356002432a81090d9a060416d803d148a271418589cf1e6a281c2a686910f9630ec19287850c222f8478e430b95b20b6e0c081090d9a0b6c5c88ad1175216e41d4847a85b7160415781090d9a273c104c6910646158a0c0c989055e26ac0048655021216cc2d685a7128e271455689ce8213002416d8181021215f436782090d762b2461b8d6c84130b6c0c089c5021215344c480090caa26ac5038c3d0c221f4c1e38a8c8213273c18d898905b606044968009004e1b3c4eb863902121f1c104426584ca0f12104ceaf0d7a14d460689aa82132b644a38041138a244c56f8b45085e100c6cd81d90212251c4af8ec70616082218dc0090d750b6e00482da83032624496803d128e277400480270302273c1fd89ab055f003c4eb41818012009c2a0803d128e262448981810b46002401382af135612146af83e3015624b46c48c0f0f590abe2d186cf1ad906062d1858081870abc2878181199212942878181199202ec1bd8a8d0186210441c40c38a1e06041cd8cc906f6030c3e783870a1e060466480bb0b560e6c1bd8a8d0242211c4fb861107e1030e08d850f030233241bd8a8d0736030c6bb85d106360d141b7869d087620d43c38e6f09dd0e1e25f8a8c863700241cd8d77062e3c9c16e8a79016e06a47c483ef153a367a063c0bf018e1b8215cc29d13450abe4d2829d8a3214441cd8009004d01b615985a900da1652119c2eb1649081658a8147040a17b44fd85f3006a03641fe84c2840b0abc0a341a1862a2fea0bdc2050a35021e2cc8ba50bda27ec2f98ca301b2021c1d5877508be3b220a3cb150bfe06840bd84a5028e276c4c389cd136e184c28986af109630bc39c8598828f17fc0d0817b06c619fc4158c2f10462d2c25284210b3229a42e7829d028e26144e58f05065105ee2ff8b15174a108418d81a102f60ae433f8823151208cc4b88d31136908ce0cc8ba508422c540d085ff063605ec15c8233070e37e402485b5028e173c1d1c4610d4d0e1e21c896c8573012434c888b13b6261c4e689b70a26126430986af09ee13cc4258c2f1712094c32e85cf04b60a6435387fd06ea0edc2f185590b6a3c3c770417b83420c6c0248b150bfe05ec53485670d4e05042e782b913b6261c4e68d7312e50ae633f882b185e0e1c15c83e512b50e1e4b189711a8e25b215cc67f104a2c0c1d88823151220ac6178b0b05720e1c4c289291396270456d88b3061e18345c68b95056a0fb410b4387870e0c3c48d8d4712490e1e3248e0f15b63a3415a8763070e196432f8613093226021c3cfa903a908ce4be89b1136e254c49089690932184c603830f0c922c2441588231522147c28e8c2f15120e1c15a82530cba1d8c0ea417b974a0d142108b150d4605ec2308df91dc2225c38b41478bfe2e940d08b150cfe20ac61783e50b6a0c6c02484210746051c23082330282159a230c37507760edc78744398c26309a1f2c94d167a2e221d1c4e707462f9c492423389ce19fc4128b03076220ac617830f17d2051c0ff82330c261c0c5f386570a4e118426a8495056a39ec10b42338cfe20ac617898109322e242cb861b09e6172434682511b61051e187867f104a2c0c1d8882d15f62c2c1198981137a24fc24c81b90082165c05681468467139c5f3846117b617ba0d0c31b009208cc58a8421174a17fc351817b0162173c35381a106ea0eec1db8f0f1d710c6e2108b150bfe128c1f2831b13c6262c4e889ad0cfe208c5a58b350d1d0f9650b89a68637128c07d8b1506360f943098439130e25fc613817b0d4625f221cc439162a2f9c4d489c3036205ec35189b68873108458a8cc91aee1a8c0bd43e5833226f218dcb15063627344c08d3d134619fc377882302922a245d88be50c36059c126431b962a0c6c4c38a7917cd0c6e3098b15165226a433f882b104630bc5448b890b9e16647d34199962a17fc0bd8a690b762a9c1fc81991bd908ce2108b1513c6262c4dd89d10cfe208c5a58b350651081630987c0831b0dcc08786a682f717b42b9816b87f21caa094c30d03722a8a060c0270cfe26da013c06f004e26e43638878804f1a6435d89b300de1b3c09489b50182) (ReplayFast.packedGroup 6 0x55460089b4800f17b40034155804e26dc4dc80d705361a0c2bc882b07c62d14616897c8143009c4db8421180226e44da80d70141027600b8027136e333476c834502aa2eac07983f9078a02742bc418381ea005c01389b702fa25a45ce8ccd1db20d140aa8013175603cc48f8069078a181c04ec09d12a5001e0e3800707f237b20bec9bb02fa26e407a819882fb009c4db80d71552035c01389b701ea26c443b8acd0242254c3408823151227fc56d88b30c1a0ad422d89b50bca2cdc0fe893a82bf2b34082cb530c8d03160628ccd1db205f40aa8012818b031430880f5136225a408289b5030620c413b899f02be10844dc415f82be009c4db887701ae1a0c412882b10462b3451389ff1696113422d4183890e247c29f41058c52064a062c017018a08e40d18b9d0a1e03d44d8818308fe17140c98535133e10842e78969004e26dc4dc80d7020a3a241a2895305ba0a6c18a89af16f224820c1c1830327128c29c4183973a25a400b80c5047203d44d88193057e057c0d1850f0a6a267c0c185c507b2108407a89b1004e26dc4dc80d70d0620942bc8d05135d060e4b482bf01ea26c40ca8027136e21dc2e784211372035c34181051842208c1a7834d13fe2d2c282853081eb005c07a86390306337406281a50472366c7858535083d060e07a8639002e060c1bf80f50c72009c4db8c4509460f1c20183d5147e04fc4b485cf07e226e406b8e8907560e9c16d8e5112a50fc621080f487ab005c70a43c781ea009c4db8d9b03b207c449d83070d0e208c4ff8cc7078e25a207ac027136e26ec07a837f07aa26e406b868307cb208c5448bf487ab03d41bf8027136e26ec0d0868310462a2458f83288343009c0d089b681eb26ec01389b701ea26e41ea81a186120c1c18189211276254c1b981c103410f564dd80f51372009c1ea8969136e1a0c4118027136e2a24531832887ab08f474f40f5804e26dc2be887701ae1a0c1ea8825104625a45668a89173a33342c48cc10c22189c1a2851d0d6226d434e838b0bae176407a43d5857e0e1406b8027136e21dc6b38b5b0d06147c28e8823151227fc74186350a2d060e0628183034a3c2c22443c78c720e545ce43c586ca0fe45238578855b0ab41ea43b781ba1dd21d4c02715d626da079cbf901e50e9609088f28707009c18189b6822b35041df80e302290cbe15b8e82846b0cec66685c501260cf20b9c9690242209418c4093847608d4049800b086e05cc2ed4325804e2cac4db431981ae0c620bfc39102fd02860508aa88617020c19e40d7804e26dc06b83071275035e34c86bb03fe009c0db89b710ee25f41848921039a39144d789690cfe20944118acd0ec22a2418589b50566035c0f385cf1c8a25a415f8027136e1a6c6d0899f14c626ec3688629065e11d433940d781ae1a741a28e84861719fc4128acd0a0e20ac61784990ba236d470e8b870a0a09d42e442c98a9a13ec32341b7804e26dc1818952811f0bb44dd854d004e26dc1a288770592254c33f8ca7104a20ac41181a9159a30bc5138fab13fe119c18589211bce0c240db896908b60afc15a8383011d06de4908027136e0c240e18ac105c624ec7528ae102be18440db8a2311350c2e0d48345061606844c742c98a9a009c4db8b97004e26dc2a682cd0d020b24412431d8aaa0dc218cc0270d0626da185c4b71bcd0bfe4118b4b105630bc5af8469191638fa064c4bb1eae032216dc4a506521a0c4118b4b09990abe1898b0e8537173c5d5810501b2393a09bc5a71b6e04246788b1709ae04dc51d429393c22ebc4964291927600244a4401d803a0084106428b8622363a13bc6410a6907ee03d876a83f30c7c380417587b6250209bc47d026d02d60fc81fb05220a4c5ce406f89822682006c6cf0019014625a8c82807b00f405d404f81862a3a01ec37b02a21c447728c0a807704d419e401b816a01444cd887f131200f44e289e5003600ec4a3806f09b626ac14580bb06f62a340ba8841009e27720bac05105160dec546803b007a37e2037c05100361384255828a8077014435d82770b5600ea00dc06f003605d42a1894682eb01440ba837b0517014435d417582ea07fc01e8289884a2a320bac01b12be0a244dc805106f62a3401e884113ba279405a899b10fe26244e284ab1356013e3bb89ab13ba27944898d9714c605d4424884d18b6313c5a387dd14b213fc2188d8b1c02013a144c05103c3139c35d401b83c2006c4a3427780a2083a0f0c051133600f405a89c5139e153403789e510fe07fc0f281e112be11c417f86e883c302d418e87bd0d2a1b642db41818c3607840894179887a0ce2037c92d00de006e19080510036083a037c989016a01bc028899b10fe00f44f289470082244c21887ad15121aec1bd84ab1a162a32037c051133602d44e28a5d18a2251c0bc895e80a326242518181139e014449689ab00de0e944a3418180de06044a3406f82c201ba0c0c06f0b4e29544af80b5138a06e415b8051125a0c1403785a70db235b44c489ab008203ac0c08ab880df128c13b806f128e16ac131406f894a01ba135cb7d1a8101be33e89ab04d61bd4308806e82b31f1c5a38c2f0fb219bc2ea8df280df26ac01e806f03fe01444968d9713ca03ac0ac822505030dfc5ce808484d70144496803d13ca03ac252826b00dd))))) (q (q (q (ReplayFast.packedGroup 6 0x26dc016895300da022c1c18d67018a25a2045c00713620274050899f189a26ec016853f075a169425483630e0901b64d9808b136a1b5c00389b1013a02844cf8c4d005a189c2f38e6b00da11fc6fc8c9d12d20e4c1b182348117001c4d8809d0142267c626808b1366032c29f841d090e02a478540cb800e26c4016808b013a02844cf8c4d137612a4062c3630205022e00389b1013a02844cf8c4d137604d401389b7005a254c0bc861113660adc1818681104620b454487dd151e25a41b180c5199a05ec045817702e6032a0bdc0071362194c013853f185215bc785897d1dde084c6748b0482f302844cf8007136202746268027136e26ec0168953026a3cea0b9c41b0b3e1d7410a8f6e8143027400389b1098a14e43658741000e26c404e84c50a721b2c39e80071362131429c8027136e00b44a983030d06208c4ff82b705e607641cc839f0906366c4d9409d826a009c4db802d12a6001c4d883030d06208c07e89bb136602844cf8a6f1ace25a41b18877013a0c0c3418029104503ce21386c30a95028600389b101fa26ec09a8027136e03cc6b380a112d104d60798027136e00b44a980071362143c341882313fe2a24412876101fa26ec28e851f056e04d44b48073070a01746a08e8303fe0ce419b87350e92053e5018032826b001c4d8850f01fa3324050c0a1136503f63658eb10c861f42050c363000e26c401389b7005a254c15b8303018a0282065cccd067a0cec09a823b193903161bf817f0f3e112a003c9b30196053c00389b9018a0d8c0168953136a02744c78027136e21dc07e897c829f001c4dc80c506c60ed44d9414786c61b2c1ca86030d7e19ec3cc40d78b0e16342a98412818b001c4dc857d005a035c062898e81af009c4db867f01ae26bc4be8027136e1534016895310ee20945818a490376051c22386fa828f15344128b03149206e41f781471ebe010a0a3c54d104a2c0c52481b3037627c44158b45152e0fbc218842d089e101c06384ba81fb0fbc2a6867f09323ba45c6882b037206ec5a28431029e111c3ff40b38d96202440180b281e700b40db40d7800e26e469a897d005a009c4db89691bf207fc4dd80cb000e26e433f89b31056208c3bc8c2f151216bc3068adb116626d403d861309321dac6ae40cb800e26e42be802d018b051c4d94007805a254c0b9802d12a621dc06589bb063220944158823159a289c54485071166001c4d78e331982191a003c0cb1376035c28f8027018a26d4280898f0632208c54488b3005a254c28389b710ee1cb407e86b106fe057c49d85af1366001c2f28a4f07ee0fe4079808304bd057e19c81b502ab141411140fd805a254c15b8027136e18443568ef1136624ec2f282b30b5e03d657685c481af032c18c8823151226ec459802d12a62094566850713fe2c2c06b88770102141419282b70672286c11140cb818a26d41ca86d1145a26ca062cde7005a254c15b802d12a6009c4db80d70d02209456680c503fe032c2838b0b10ee03d434e82d30a0a12c44f540f58a0e185c34d802d12a6009c4db80d70d02209456684e503fe20ac61788770a0a17245c3897c819703140ff8027136e00b44a980d70d02208c4ff882b144e30bc4128acd0cd6036c27285070195036e24b80fc8197035c43b85c904e209cc52940c5864e24ec01389b7005a254c06b8681104627fc4158a27104a2c2c43b82b703ca036c0da82f305ee26cc4d7816d000e04ac66a8ae10aa62bfc24985cf0bae08ac1b880a3014a0fdc30540c18cf2160c071848c81433334257409786ba0b8c16f831303a5023e04786ba805b00b435d89b3011f001c042402d812e06344d9808f136a025c1d089bb06e6009c4db887712760c1c343882510462a244ff8b4b14d226bc01a8921014212bc01689691c1e0afc56d8d411d1a1e6c0718178805b0dcc666823d072205fc01683cf089502864cf889b14e1025e1d089bb1366023c4da8373004e26dc4d88613012e24ec18381e514da027653489ae812f26cc04789b5074226ec4d88613004e26dc04e89af0fe6025a04ec3131366023c4da83a1137626c43098027136e153404b80870ea2263c0d48ee912f900be368802f190a14d2017c6d11d6600ba047c3730769001e0478421004e26dc4dc80d70d06009c4db80f51362001c4d7854d013a398415f8968800f26e40478007072a25a441189ff104a035c01389b7011e001c1bf80f51362032c15f89531de20bd40e3893b0946211444d409d811e0e54003408f800e0dfc07a89b1004e26dc43b89bb011e08f404e89b901ae2a444da8319104a20ac4118acd144e2a24358858915e2184428f8b930b8e05042e785e50d3a26bc32382550bc102764dd800706fe0f9401389b703421a12047c027136e2d4407a89b1000e0dfc4dd896902fa26bc04789b90d661ac42ff817a811f009c4db887701ae0ea4340851f0a3a20944158823144e2a24283815e800f009c4db8007135e03d44d8809d1372035c3408825159a031405086c50c5226d42e8808f0d39028601389b7000e26bc07a89b1013a26e406b868110462a244128acd10ee26ec42a88b30652151458f85890b1625a204ec4210182208c54489bb01ea26c42ff89b51af225a45ce8ccd1db2247c1b68012800f031407a89b1030602744b480a112a6071c251899f000e) (ReplayFast.packedGroup 6 0x3e6006898681ef00344d440c3801a266205dc00d12b902ae006892a813300342dd4095801a2732049c00d0b6901fe00689c280e700342de405189ea257a01eca07005d00160028726805f26ac37b8aee8013003401e80730012270c02889cd0a9a00bc4d486e50f4a041c3cd87c316da261a039c6c91e1900263d28009000e2abc028803d018a273c3ca89c480a300bc368862918e60974609839e809f153c2a88530807b013c01e86290bca080c2e2809300120e5436884dd1582300419f83d0809f013c3148c4a809f00bc31485e50b8a00f4004847f0e620f64640403d8bca3c6a012c5c70126171200dc00d0cc5004600689e11356365c37b84c6801f2754006c00d094a003a006c007026a0a14006400f801a03e400780110da61b645598aab1082006c5ec8501018626444c689931f061fea008c00d050a19f4008831b0141004600d8501004a263406180f9001e23fc00889910ba2337c43780f7151a32d430d8619007a116c1c282b5163e21244268b470fba152c0b184ca807b03dc1de402597fa006a008c00f0022006c28084f5000e00f44ca4011801a0c5c1538373002215a2007c1a5001a003c3698841041d003e006867d004a028477e800f09c1009666f8997001a03dc012801b025e01fc14c8099109630bc25e865e804b32fc07c8cdf132e2474437800d01ee2a3405d80251092211c425884d189e2b3461787dd08b612ac061898d09c2152c75e8189126e01046f08b9f0569009625580f7009e2a32006c025012a00341338192804b00341cd802501ee2a3400d8501129e0484423804f003600945fe400d804a002435d80950d9e009408f80fd0a1e003419180510d4a26541a28f5080a3025407e811f15b21b3c00480250c72399460980511e160b82006c09501fa3ac408f8ad90d9e0024006802518aa1384039839900a20b842418d9b004a002441740738d9e279c0a8818f0f31003604a802516922c5c19184e1001a0094369801b0a02025436c894f073601cc2d3869718061382039c0f700e62a32037c201032d00962518095004a22dc2d58ad904ce0e6c081801a804b0094369801b012a04dc0f34025804a284c33e80f7088a02840048176804b009403789ed178e02aa0a8c2650791009601280ab81ee02ac1c38290815704d458a8940804b03e425180f7151a19f4012806f025e2c544f6800711be12644ac86f1134a192c4938381181a01043e38159168a3782037c0f70cfa006c1c380c501410096251802501ee2a344aa89bf162a006c09082890f860024055806e823f313407e4025812a03dc54685a3004a1b3c08f881d1bf1047e01286cf07361b5400d80950b461ae4081c0c3012a03dc5468a8f1092211c3bf8b470242254448b8bd71941009604a85a30d7235b477d82fd01ee237c41b848503b2040c08f8a8d02a21df401281210a1e332407e801a82a302542d18d6d1df60bf407b8837090a07640818007151a19f402e80a11a6a04d2012c0f7151a1df43bf81211092006c3698b151a6a009435b839a823f25443e7891711a62e9a081c0950b4620dc6b684851abe0fdc08181d91df60bf407b8a8d001204bc1cd8151003601743be812112b1025604a811f02c200240c9411f812a060c297811e83070254004812f00360e6c07c80c3030625444ab8a9912b5060e004812f00360e6c07b8a8d052a211c332411f812a00241cd80bb01ee1ae440e82a2812b047c04a88a70305003e00789948307047c04a8cbf0035025607c80f70cfa025405081770da62c5469a802518ee237c0d88abd030506c633e8095014205dc58a8d3518ee128c05580f7151a0ae44d1885712490256003813501ee2a341c284a3000e03e43698b1513da312401280950362269207cc0f912f20696280801b025e047a0d1c51d0c6903e607c84a312f501ce190807281f30a7407b8a8d034602ac4f68d2f0736006c36c83850d66211c090894d153e03e40e686a88347068c07b8a8d057e0a7433e8935123603ac18281a5000e21a43e687cb01421e143678a1d05ee0dfc0f289811cca260a0d2c0f7034a2a320d1c0f7151a0a7448d80eb034625340db800700120e6c1c286b310922d1c26541b781ee2a344348b47109206dc531839a836f13d41d0801a834703ac07b8a8d0602068c6068007034b0024135839a83470c0426280f7151a19f43e187cb02421e1400d8773117e2c54133837f047e02820d0c12309d106660048006832703dc5bb41839732002458a800f117505f6252800682f3068c208411f89e2001a081c575090a18b40fb40f781ee173c08181e71022006a07bc0f70a5a001a07bc4e701ee1b4c00d8103162503de0be8939020605f407b8179004a0e6c664811e82fb006c0be80c5801203120bec1790036030c08180250736047e08f86ae82f3128c0bc417b934a3034493417982f2140444f801a82f32654081c10306f61aec36a89e882ef031400d41738a46254209ac4f50035040e58a801b01971294062c4f5000d02a6546897281430e6c4f1409d83720f6c09482d3029618da047c6150921000657882bf012200041f5408d8abe1ee2045c2bd06e1001e4d98007011d01de28f80770d5d01b6746802d82aa0ce2013ccc10671001e00389b1013a02844cf8c4d004e023456a4027800e26c404e80a1133e31344dd8135004e)) (q (ReplayFast.packedGroup 6 0x20944158823159a289c544869d19821774167c5070c8d082607d867f0932208c41687dd094625443e78a6f04110a262e8832083f303240e98303054a25840fc85af0b4a2cf20fcc06f00b2066c0e940c9860619fc4118a89054a25840378b8f065101be33f830300de14cc13282a512c201644158b45019207e43088959167a17142ca8ee5080615cc13641f9860607e44af882315120a944b089f7129601642cc40c980de099406484c503db14cc0e98303054a25844118a891df220ac5138b45185e02bc07d81ff1d1a330419b807b0dfa1eac3b5804303da255c59e86b11ade0b9c06b41ed83a616941338b8b04d503264118a8900de0c0c4a882a512c21f3c06486ae80df09940e98303015e0bf4037811d058901be18182a512c207e44af836312960e146d38e2680b307b40e98303015e0164037895f09ea14040be826483db02bc02c830103a602bc02c806f020607b40fcc50104c907b60e980af00b201bc12e810301760bf415985cf040217a436f8191062215145838345069602a427a832e817b0e2c1c6843480df0acc58086d703f1016619180f9026a074c144805904ba01bc24c80fb0b9e07fc17680bd0f5e20344238b891982186415a84a30df2071c76e40bd864601bc14480f90176099c2e784a304ca071c05e41b38206140425180c281df002c224864c817b2c0c54b82cf1b3d013607780ed009901be191805904ba074c0ff828904ce02ec07b80f9056e04d409b85cf05da0cfc05e838d0a56324407788491096316c235877f168e30bc17d86250682184c0f687470e8a06cc3b1865f054201bc128856505b2371421e4341864604d42e781b30cad0cfe247861917da14a2176c5cf0c361a7c77c40bd8646016412e81d303fe0a2413380bb01ee02f415b81350b9e0ad43b181b3059a1c4c40c8a1f185e21242b2865f03760752166c0fb067203dc09b800f087a27ec0768141049a09a607b81cd0bee152a0d9c32301f2126409a40bd81f20adc09a81370b9e040c176833f151227fc5a58c910a523be415a833706721d8c3a480bd059a06cc0dd869d03da075441d8cab103210f407682fb0d5a132a05ec1350a520ad43b18339020603e409b85cf017a09a42b5835106a62c0c0ea8223101a125432f40bd820603e409a80fb0b9e0fb41f380bd00a638cc126883f0932146461a40bd856a04dc10b83530d3a20ec62d846b0aca0b642a88137056a013405e8216867f1f9441a880b1c661a7416683530ad60fb41118cb5170e1d9430d82a080b30c8c0cc805909ea040a02cc323001e01640d540b3823e0254059800e86771404081432f82660c9630782b086470bf40e981ff0606218c14480fb054a2584133853304d60c8c2e7895900b2061c33f8823151220ac5a28c2f09322c7c66086b304e6198425186f904ca010c1f78430864709ac181886303a60a944b085330b9e07fc4af832189321c3433f85970c3620942838505159a1724186c2510d390a26144830d054a0c0c18cc0c502050c3656e837703550a2614480f905120c3409a825d0b9e074c10085ed02060c640e6831b8a26013a18cc499063202543098bee8633169428082630185062e07b8d8b03150a2618685cf05fa208418185330632064413582890932257c097867f0b2e209414c8acd195e0f2a18ccbab04010c5e46182b083f30ddc0fc431186fe0e141e08be30151083e00585af058207dc107821b09390c362f28200830f0dfc33f882d0fba208c544882b185e12640fd8b05030e05240b283c10532165c32e85d50ba6186c07941fb8a3e1474356865d04a638340fd81d48603002410042a985be1712144c5ed0401032641080fb0a66099433f882d0fba058c4118b4b104a2a5c3098b5f0c36362c26384cb066e0c0c076871f0f561054064416389fe146433f84991c021bbc4158823051230bc5a58bb10996058c3618859049908d672b808116c23b045af8720842b0b1c1868214815f208405d83010155005600a80ae83ef169431981f30552167433882350ae5055e0f28156819f03740f74013802a004c06741ef86820e740bc413b95e20ce2044c08902f207ba00bc10903ee171c2e680170be611fc09d42f581da0f7a152c2a5018a257a152c6cb1a4907560ea82a485c71034322402584060092009c4e70025005627380148277139c22140078276001a099c133000d04e609c800685c313b400342df887e001a16dc441000d0ae621d8006856312cc003404f8956001a022c679009d007600e80448557194c5c142438486040a01ec03d020500be0178102854f0c0c197418187160602151ceab07d10a7619386648537331408142959782040a0e5c5af03950a4e1888b5c818f007c06340e58de60392148c0230bf1098e251826284b3116412c42898dda04da142c009094109ce60880f684d7170c07c42679e4a01fa132ccbd0185097e2c980a884bb3a84050423f905204da11cca81026d08d61eb8d0c842b332c0a8421393ba318c081420f855619c2006c00d0525080600686ea83a7003437141cd801a1b92083c00d020d0136006804c8163003405841c7801a0f720dbc00d056106c60068e58834b003422e4197801a3bb20c9c00d1dc1060e0068d1482ef00345b34161801a137a0a8c00d128904de006888a826b00344ed412f801a1b6a081c00d13c1) (q (ReplayFast.packedGroup 6 0x3940bcc18d040903960bc802d0d06208c5448b4b130602142a28329099605a40ca8405010203920bcc1790cfe07fc4158823185e2a240e18b1b00de155c0fd41c3905630bc2cc818d0b9e3bac155417986260dcc33f8823151201bc1bf838512e2070c74c8ae302f20a0c32742a186e61db2145c27b051502fe05f84ba8533256c4e582b71a0909de1f7837d017f1a2405f84c884e71a6405f8a3705aa09541ad41f781da21d2063c605063a1e6a046c0c7011a0b5a0e0c3690c1e07041db409b852e07dc04d40238c4e242a010c5ed0b8e17144488ee51bd9007e011801f00423b44431426f847e218a135c1bb0b7d099e4308e830a2d099674182ac84bb10f47304259950625b2101c5ed04060212045c2bb011504e66cd863903e201ce03985948007000c1e98476800f001c09c862a81cb039449342338d0e208c5a58be9131626b42048521098d08be48c8c0d12cd089e53f856a8403144428989ac82e305c477f41eb8a262c220d9c00f0d02208c544806f0b9e166479841a7983a0fe46e1417782fa02bc2ff8067001e159c4fd842106c6028411780a8815f0dcc3d1406f957605f2030c2b90b9501661ae826d16ae05fc00581390679001e09981a71726001a016c17700de06cc0e681eb0332097407b802d01f2016430882010c4e0254357840d00c2212202cc059040101865a38bc3044e133a02cc02d00de01640e9826503d60664037802d00e2040c07c81b3039a097407b80bb026e016405780fb03a6103403085af04ce141411987d9107621242838e33017a2c7a119cb47178608cc2674177805a074c0bb82590b5e09aa12cc1eb033201bc07c81b3039a097407b802d0c221abc4248b4716da0962135c02d00b2074c159867108ea0b9a0bbc02d00de01640e98267001e15340bb8265812a2bd42e24259812a189c100422785d6163a0f5c06f005a13d40818071040106ce037802d040201c40d941a785b617120a1c38b0c3e07ac0d34061856619c40388103056602ec23a814300ce126c03080a9074a18445994061856605fc599862b0cce01820a1c4750666199c2e2402d80de050c061817d044e0974037802d00b2050c0618599015202bc117c1350a262a3c42687dd108e1d844248b47070a03e424c80bb056e04dc07d84a30d4e03dc1a28e011b1605a42a584f30656062c11786c2828713c40a1802d00b2074c10084b70b3209b424f86a7154e0dd415c8463030a096463d83fe8287089c12e802d00de04d402c81430b3202a211dc50309fe0d6c1308790828701bc07c8499012a184c34c80bb056e04dc0e981ff070a35e46478849108e212c0078bc30ec230bc1028cd5191a094c11d826506620cac0a184ff0b921fa402b423b8cba094c1378a730541089e016805914d5083e11d86410b8d082629a82771d0100b603783190059067e77c86af033e1ac2016c25d00de040c05d80af03a600b40d980f683e730bc54481fa82e72d5c10185c505be0b6c15c817f00162f8c01d40c989ea013a03cc61b044d01d677c8cc1044e1aba021cef919821abc30c824c805b04d407c813701f607fc28c85070932010c2a587d70faa2b345448bb114de139477c802c8087126403c883510161eb42728505044608ac28086c30df61d943d0807500860a845b783f480f32a245d88a6f1df20932037c0af01f60c0c152896100f2257c135820912a21f3c03785330cfe1bbc71388230a0e0e2c1c68bb1049901be181806f129605cc064834503a6016405782fd056609cc0bf8bb50582002c10781f31d16209c286427383a605cc15980c9068a016405782fd0c622bd413983c10322217c1004273860608243e782a5094e2582104c30300de252c104817f00f2257c0b9805909ea2564136c63b0551082618181d3054a01e40b980c9068a02bc17e820907862ed409782c10b521c62104c26b0606074c03c895f01920a64159853309321a6c2cb411d9df2068a037c11d00dd07b62d48262823b2d4418182a50412258203cc0c906060a944b0867f10462a2408e853300f207b4104ca63041107b64b0869905b21e4477c8cc11d1a0a3a03cc30303a602bc0648265023a14cc15289610cfe20b43ee8823151220ac5a28c2f0d3205cc2be80fb03fe09ac24c816300f218444ac8273064e07b42ca8779080609b2139c1d306060a944b0811d0a6607fc05780fb019205cc2be86990cfe20ac6178b4510462a241328499105a1f740b180790c32186c139828f0f220b661ab805306b109ce18182a50a6e258203cc9f704a619741ab878d0f261e443d386ff0ed2010c1508431085e01e420b411d83a602bc064834505fa04720fcc34514d105ce1008303054a25840fc8533167a255c06483450cfe208c5448d790d5e1ac44a5837f199a12bc0b982b083f30c0c4ab820103a60c0c152896101920d1417e80af01f607fc0fc82670b5e04744af867f1056208c5a28a891166330439682b50df2010c2808265149e09ac1f1842d081a0826251827283f30c0c1528961019202bc43180fb0bfe19fc4af88251056208c4168855144e2a243ee860919821a6c2f0850704aa10d2064c30310c60a944b080c903f2099c104895705b22cf2104c0c900de0c0c1528961015e09ac17685330c36186410442ed83a60164064861115ea0b9e2e2820085b318742ff895f0cfe) (ReplayFast.packedGroup 6 0x741bc84a30126012464a868310462d2c0bd817c812701242518205003a333c4118a8902fa17b478f86110b8e17140848e170b3d012600e82a1009208340d98d6b012506ce106802d0d0620ac61782111dd606ca108c01d0b4a098a106c049005a0074341882315122d2c1068211045e0b0415442118a262f9c2c8420d834e1694106822f0ef1083678f861104221caa0d3c5ed034e08120fbc9811af2258a049c02d0d06208c54488251616024a0d9c1b317050126024802d09461a0c412882316162a24027851301272c6c547809301fd03960498994809300740418205005a1a0c02480e5035206e2024c8231512253c59e89f7009106e601682b70d062094585801d03f20b4a072c01d040a17b46f68ee50b8a18440f5804e810717b42d2805f990e12ba024c4f1045e252a00ec04901f6007402f89c112e20e14041867f104a208c7138a8913fe146428f88d700020c1c4a18795031a272a041c01d00be270401682810106013a02fc05f003a25ac1c2804901f6039433f8e27104a208c28c851f151227fc3e28d79000226f40c68bbc81cb017c00e896b005a043c25180e4821f35dc6b3405f803a017c0fb867f10462a2458d81b9021d07de02f801d16a22c6c289817c80bf012401a805e80df00044fb405f80de012407d801d005a237c340882516062c2c00f882b15be1a640fb8df9112e3954499894b1b6228dc27f85031cc209dc02f41f7803a00b434088df00de06e40ff8681104a2c0c585801f104627fc54487611d1a3be443082b506720cdc3c687350e92053c4a5820d12c906e64118a89157613c43f0406f803a128c016868110462a24037817d005a1a044118a89104a2c0c585801f1696237c2898075070a259c0fb825c803b00744e9801d138201240dc8315010e26144cb8b5907de35620dcc01d138208bc041c083094634a2041c95b005a269c0f58683104a208c14c8a8913fe29bc574857d054e0ab200ec083003a26fa04ec49903f50076041804901f6027400e83151c8a2d6405b898306fa265200ec02d199e20945818b0b003e208c544832712822564746801c813b020c024831f013a39145ac80ff016e0df44c1409d8106012401683270d022094581882315122c2c00f809d01fe1a044128b031616007c4118a891d1a3be466082b506721e341068958813b0c7c0ff836301f601bc0c38982810702740dc893d060e012411780830fbd06e604e804904e600b40dc4273853a08ba0dcc22f0452020e28984a3134207ac3418be70c361864411882d15122d2c53787dd01050276024809d006a00b204ec049006a012404e81b9045d070e0e18930841b2c2c15b85031cc209cc21e41b98d0220945858b03003e20b43ee882316962a2419380fb17d207ac2788ef91982184c0418937003a253a041c5130b120d8c07d84a30d4e27ec0a081910e0e020c12683cd160a08d44bd401d8d02208c5448ef913fe20ac56f8c2f104a2c0c34c82b7165606e409482b51b62052c3c6835b04a218dc02a820d0cbe35f4214801c813b08bc04e802d053b021c114c4f101fd0276340882516162c0c411822f009213c407f8087003e2d2c544831f03fe0d8c07d822f00de128c28981870d4e2f9c2c489fb03221c1c041897b079a08d2024c09d0092325411489711ace0c6c1404229813a012464a822912d61a1c1c2882315122a3c55d804f1aed08a60248c950d0220b457d8823169627fc5448825013a08a476980e5055227dc6a082bf070a298c56d800100f2038c21e879a81cb0c6c072828389e2013a114c049192a1a044118b4b1512027403783851232128c71d8ba712cd027604e8049192a1a044118b4b0506265449384f1009e08a2141c049192a1a0404e88231696128c49382298cee269204ec09d0a2608ba04ec09d045d070e59e8ae112ad027602481c30cfe208c54485890d660dfc11484f1013a265a114c9f906d6037404b409d992a2fa433f882315120204359882d15f63b4c4128b0b09e226444a78937123a3dd403a838d056e02b415a843d0139070e0438049199e208c54485890109053e6bc805d1a820afc1c2814e81cb1f84713409384de00b434c892712b20adc74b8bcd04aa08ea024c0e50cfe208c544804901260c4c0678b1b0a26043a067c3730ea2033c5ac409381ca19fc02488231512070c04981c19636043e28c804f1349024e072804901fe19fc4128a97137e260c1d9879c809319fc4118b4b15120a0c024809308460aa44fb8613031a34f414e4093809e0124072867f1516208c5448d3080930a0c18980e50cfe208c544804903822d6406e875513f20dfc1d78093021e2aec02c409381262e8411442a99c763b2a141c1ff01ca19fc4118825160620ac6178a270092070c11782831696108c15485cf0556024c15d42c193ee0a743568e3885770e8c5d242a995120aa43098d79164d0aae072867f10462d2c1418423038608bc4158c2f104a2c0c0ff857d0552173c136849f0d4e2a9c1ba82b908c60f841ff42a991be00b44ff8a890af635dc71d84691c1e017443083370c4a12e2141c0e50386013a117c363065e159a0e1c67f10462a2427880ff0fc22aea0cac513163503960728195094600b4341882316962a240e1817d005a3c7c55d86ad1ace08ba140c11b1ace25c20e1c17d1e3e2aec3088280832b)))) (q (q (ReplayFast.packedGroup 6 0xfc04a85a500ea06c201fc083002a073404480f7007e2db407c4089803a00540d3800e803b0054007801500fe00740418015012a03dc09a80f9040a030c0e681da807f020c00a80c301ee2d1c4248a6300ea02a200ec015001e005401f80a1003a03ec044817702f22a9c016817d002a03ec044817901760adc09a80f90932020c0e680f70eee024c058879b0f861f5c700818a8163005409a808301ee03e424c80fb011205e405d82b701261ddc03f85510a9e0134112826902ca0b3435340938716186c07482710225022600a813501f2126404181cd00fe03dc09b81ff0186071c04484f101da08bc0548a631a4221242648c4f0df23b7200ec03f031a005407c80a1010603dc05580eb011201fc05d802d02fa21a400e87c28113005404180f7018613c4538822f168e15b405440838bfe005404180891836003a044c015001e020c0bc80150106030c044801500fe02542a6813506e606ac050861301f20be470c4089831a020e00a80b3002a003c024c0150092064c25180c300eb13c41174049802a128c06180a1017604d40168049012a01d42ac84f1045e02a46bc8849109611ac6178d9301f2005409a8613026e1a6424c8b8904a613fc02b4075802a04d40508095056e01fc2a68075045e02a46878d7880eb144c52b4049805a128c00a80bb01060122033c4f10185012600a82b70186028409a813700fe03e40db84f1045e02a4022877d0f5e211c146404596062a5c3cd84ff0a0602fa00ec0150142144c15b8135026e2c2c3cd801d01520d0c27b80e3099210f431b8044803b0adc00a80a1026a04dc34c832706c616642b385cf028201143c7843d003a388c02a835a808b01d4424884b0efe30bc1df80791711007621e8223017206ec16b4015802a0e8400bc0151a6a01244df801d00920054152801714d6173c63b8174802f0054152801d0d5615f408f80171dc6085434289d3056e26fc4128b030762208c5a589ff042a3df42288941134a069409483db1b16052c022829f0125005e07e8eb10d96066431c8c13002e3c2c005401d803a274c024c421002900fe07e811f1d621b2c31c81471826002c241813903b900760ff801514d6173c3658d37054a1b2c0cc802d0d062094585826f09321c34279859709ee09d442186a50b92237c1a2824f05a5005601f801d06e600546ba403f802a012401f894913be007420c898b13b2126453b8035125d01260be8015003a0124057892e8093005401f8949060e1a04010c8231696008201fc015003a0dcc0c686a70b9e02c200ec01513b2007400a85ed007e166475c403f8092007400a802d034e0c7c4ce868310562d1427885ed0d4208bc00a81a713be262c01f87788093007400a8961125e301c412882316162d2c067899d009200866068328803b00544ec8015138e0074033899d0042277c4b08197104a2c2c58182b7005a224c11789771b2602244c54093904627fc4158c2f05fe18bc32c40899cc213fc13b406782fa008600a802109e22672010c0fb002a25840cb882d0fba208c5a589ff105630bc15b802d13be128c4d68d8b0402224c4c5823309322cd47008b0509e618bc12986c2803b00544978961003a267420c8f5e803b05f400a892f032e208c5a58c0d09e20e5c4d6401989320adc386859719a62ffc2e44015803a006401080930cfe208c544801503820c541b386010b31005618a8373032a11cc715836703de2d6404480670029024e08480218126274c09880931bae0d8c01680e50d062094585826f026237e404980210032007434c85990b9e2b740c8813312b225044ca855702ba0adc2cb80b7053e08ec16a413183fe024c01680e500420074341882b104630bc544813102b62c6c0fb809d0911056e2d283168263039407f8363064e00b413780930042006400e86990b32173c56e8191026625642ab815d056e165c05b8dd904a208ea049c02d0042006407d822f012625c41408385098a1a0c6b388251046147c54489ff0002235a049c01d004208bc01680e50032024c6fc8e550d0220b43ee822f01f6258c0b1804f12cd024e18f822f0bda1a843bc86830b4a20ac4118b45151207dc01fc499007e024c534403f807e0874240843081cb00840be4049834e29a455383f9057204c2010c021009234a2010c0e50092056c00e80210c22309a0adc15b01cb006401680e482b7144c016801d0bda0124341882315121abc30885c51dca37b460e81a903722cf2024c15b12b605ac10a804882d700740d3802d0d06208c544821109f9056e016815b0032039607d851301ca07aa0adc15b003a17b4667882315123c7c30885c7112205ac6f6415b805a144c00e81a7003203ec58480e58c3618644c186ef1c4e05940a4824c81272a9c1ba83bb00c20ae404f86690441006600c89d30126006449483090d0620945858997003a033c60d895a819f07e438d4093803224a41848049803a274c0d38379088a08bc101861103d5006600e8049192a024c341882315122d2c072815b02f607041b98019019e0eac19e813315ba16620bdc373032a05ec00c80cf07560cf406e82c282b70394084c37314d20072072c093009232543418825161637e40728093009237e464a8683104a2c2c00e810914d208bc1a2815a821300740498049192a1a0c4118a890a261abc30880208127) (q (ReplayFast.packedGroup 6 0x2a2435780170c221794527867107c6122c04681130855017e065800900be005a07ac5e501e9048e2d785e50335017e2d785e500bd007600e88248013004405980cb0011005600a8212807b005401e402f802a00ba006c0150019047e00a81e0822700545034109802a292a083c0150485040e00a891281fb005443f40ed802a36ba075c015069100ae00a802a81d300546cb40e5802a305200dc0150035033e00a8db28187005444240bf802a34e205dc0151675018e00a80628173005444740b7802a04ba059c015020502c600a895e815f005449640ab802a266a053c01513b9028e00a89ce812700544f2408d802a2622045c0151355021e00a89c4810700544a34077802a25d2008c01100ee021c0cc40278456383413d87ab004d01fe070879a80ef00444e38015002227143408825159a000c4de8955152601dc1a8869d04ae36c203bc015138a1a044118a8911661cb44ff88610a0e14142b84011802a000c008819900ee13d44e74077802201fc152401180ee004403fc2b70a9a27aa008c07700061a044128b0315f2004428389610a9a1a044128b03159a01cc4118a891056289c66082c880ef004400189d10012000c4ab84a31a7a268c341882510462b3454485070a0a38cc0408b4b15122d847c54011802a000c004895f139e128c00a89e50d0220ac5138823151218245a588250a9a1e6c5e982bd002a279444789ab00222d8422b4049802a0122039c5dd0d3a09542b2401f870a2a6a00cc9ff03f9000e00a80190006020c0cc40198006066427a80770d0220945818b0b003e000c152800900e6005c03f84a3002a07fc340882d0fba208c4ff8825161606644d58511131213cc700801880ff005431c868110562d1441286530332173c2e985d5027e171c219822d1312244c15b87890ec22c2c5e98e610a9e1574753855b16720724215814b0342048c237822309a20cc2039c01500ee1a0400181990012275c31c84a3002a208c5a5865313562bbc201807280ef01dc062800280ef0054001804913b9000e0018051802a1002001c07709ea00540018051111e271434081eb17d2144c412882b1046186c5858b45151227fc5a5807f03fe262437784f709e6059c15a8637003101fe00a8513111e194c2be89471312244c37784f702ce093403f87228113067c32e407f8a46101472b886d17a605c443a82f500f1019e00a89ab125a0a6c4358ca0800700240be8015010601fc00189df050a2762001c4f50d06005441189ff13ba01fc0288a89054e2cac4128789160602242d4888f0afa144c55d81eb151e0dfc4428611000626ac3ae8c33014613cc04584f700cd022e00a89dd0b521844619857d03760e3c4eb82ad068a18f4232803b0015019e151826106721cdc236812709d1000e5448abb0a262d2c577806715d2000c11a408980a2005428982b7111e1a04412882316162a2454784f3039213dc135407f80fe021e00a808389ea271203fc01500fe13d44f2407f89ea005403f8051128e3b1c14a8681044e19e44eb85510a9e2094094838f01121a044118a89104a1d840438082811300541f68988810f0054340882b15be251c0048245068e13ac0eb897503b23e940424083802a052c447825b042e1d7c3c9835506b6029c1c283310d6209e4118407f80a213d400a8681104a2c0c585801f1d8e0adc6fc8455039101de0be800880a30024028817c80e30e141334051802a0142033cb4b151221b472b8b6102d209fc15640098012011600a8066807f14040614027991a035a004c03f129e0c0c00a803f133626444a78009132e21bc340850509ea141c412882303322b3454489ff133a38cc7468223054e009a01fc03f002a372a01fc02d008a00fc0384045802a0024038801b104a277444782b710fe0112004c0150012019e19d80c28013005403f894f133619fc412812112ca019c03f899112f2194c4ca8009133a00544cd894f0cfe20945668e330a0e21bc282822310021d94115812112ca20b43ee8823151220ac56f8b0b160603fc49b8f751c06081c43e8041086a022c03b82d30d362f6a03fc02d002a372c03f800903ce005a03fc07100fe00fe341882516162b3401f407f8d06208c2788029809e00544f28a891982223c6cb8029135501c600a82c4807f38cc038807f007d01c634188250cf201c201ac035002d01fe2a8854f0a120232038cb03152e2b345e9879b1c66142c15e8291059612ea033c0ff042901361a98dda809300244eb400782661b7c003403f8d0a20945e9867f104a2b34719850b1cc20af41488d7b145d00d6554801d824225ba00bc9d7002b005c01a83a10bfe005405780ab0a8a005c01a83a1009217fc00a80a1010e02a454788490efe00741c28151020e0c1450e8bdc806b00fc06184f1009e073400b803f018601241b981ab009a02a400e80a109e200d40a880ab009e1f3407b404d809208bc01f80668093003c01fc5ff0029005e00b803f0d96060a01fc017003a012401f85ed0b32064a024c017014202ec15b801d02a200b403f803f00e204d40248193045e0604041854f0aa203dc0e6813701f212643bb804d10ea08941348b4702b20e3412687d91c01020e1b18b81122901d62788198807f003c00bc5ff002d00762ff8015003a00fc69a80a0807f005400780150112030c00e85590d32) (ReplayFast.packedGroup 6 0x256c3e7850701022534582816700da176434e8251170d00d63418825161601445aa882313fe2a24566803509ea05f402240359df22cac27280278a0e01b2007c68110462a24084800f0125009612981d50cb900762ec830d0cb1004629583890d6500160028025017202c405180af0cfe0c3c41189ff056e004404181e5003a03c407380e3004e024c0cc84f1065202aa013c67f10462a24459848c8023009405882b70012028c05380050cfe20b43ee8823169620ac5138c2f104a1d8458580af061e004405c81ff006a066460686050116009c01d8077072a011c12984990119011e00b8cdb066a082201dc2b7061e0d1c6d88e2304ae06bc124808f07be13441954027833213dc0cc81ff0ab2029c05180b9004e00ec66a84f304b608ac3a180568077066405380a3017219b42798222806b002405180a70cfe20b457d8823151220ac5138c2f01620c3c0288109020e00d45f3838d071622cc0fd8519066e151c37e87ab008e00ec06b40278a2a0624582808c804b009400288210012009c43182a512ae245c4ad89611262333c5f381c303ca208c28f851d0cf227fc0d6848c804f009400280c500be208402880270096301c3098be7152209bc412882b056e147c28e838b159a30bc026833909ca036c111405f904200244e58887128624a434082b71056208c513805f018a014202fc1e513fe0bdc07180e71512078c2464057837a02b41b84025818a07fc0028821001201440128b3d12ae245c4ad870f16121a04548838d071614744158823105a0ad419b8c2f144e2a2457d86f90f5602740fd804701ae151c01dc2f10215009602881ff000a20841378683104a208c5668a890a0e00942728e8d00be1a0c4118a89105630bc3098a9101b60e2c0314025801200144108683104a2b342838823151209bc4e5872d11660adc660833902aa0d4434e82570dcd00160128067017202c40518083042a1a04412882313fe2d2c15b81e51de20bdc0b68095033200140458a5100fd001603380b1056e0024012821501461a0441280950c0a0044041882b144e029c00b8335104627fc0f282f71de205b441687dd185e2c2c05c80fb098a015c193803b02560d1466a8dd9014a00146e74057833205b405880110ab2002405380fb00ee349c27b84f3070202e402b822301e611a426840958162085400880830012028c340882b144e029c00b8335056e208c4ff81e505ee3bc40b68a89104a2c2c05c8051021222cc77c8cd517960ce42a983df014a2ce404c8d6280cf03ec01280c5004d00ee1078395199a14d43628831095a00ea013c05103a600240138863167a255c4ad89311612333c548851f0a3a20ac1c58339185e214c06d85070445009e0e980670096184c3878026809724fc15b86810302013441181b515123304746804a804f074c3408613152220944158823105a2c245668c2f144e2a243ee851f0a3a141c27280db04de009c21a406783a600244e58887024e250a022c00901c90096016804503320a9403380a30d02208c5a5802504520664251808b166a0232012c199004a0226251803880cf0314022c1ff008a00d4046406384461724044404581f601140658f9e80bf3be4660804b8a0a091a022c00900a200b402580450186028c54880a6809700b4004895712b6360c4a5404591be0024028802d0bbe09bc341896d12e220944158823105a184c5488acd185e2a243ee804d01b6139405e4025804a028c04585111daa0232012c0250cfd00d60518009014e014433f8103020e005441581f31045002601680088063141c56d82c8801300c40248008806303140044025904a208c0908b4b04b1007615b8156801f030c3584009803a00240128031008a003a018c2b3006a003a00ec01d00be00c401cc4f1015500c600e809300be144c00480250b421a0c4158823168a2a244ff8b4b15761abc30880310072022c6718aee8073012c041808d0436168455f890b01be2d94201812d00d62b4c2bb83e31bee02bc26c819101aa00e408b403186fe086c2d082b30396030c5f1806300ce0c7c01840638436072c2d0875d18660c2a02fc01d001200940be805f008a005a02fc05f002d00760048025003a079c022c2971122363200ec025008a002427a805f1f3e007202fc6270bca05cc04d8d8c808b002401285a104c50076341801d12b100d62d0862701e900960128045004a03b4012803500be018c05d80b10146020c00b84f1000e0adc778837f1db20ac2031c025006a140402fc94f015621bc4c98127126d00d60128045004a03b4012805f006a03fc3418825152e2b1c4118b4b15121404051808b01d2018c58f808105de04f202fc035004a0a0c07f403580be00d44ac405f804a00242f285af1102293a012c05f001203846fc80a9012a028425180f7039a003c012884901f22d1c59a817c804b179435780250d650386091800e80bf017c251868301c227444d6894911260b8c4c540e180be37e425180090d0604bc4118a89025225643418823151220ac51389c91166250411f8cc117e203844d24129825205f2097c86712da259c49982e312c504a628985e515761abc012c58906fe184411b802503a2181c1b0833c824f1a044118a890a0e22cc660872d02bd044e0f4823080bf0acc00485af0196024c051805f01d21a0c4158823168a))) (q (ReplayFast.packedGroup 6 0xfcc12f8823151227dc308817d001e348a00ec00107e6007464a400d80060324088800d003a27444bb8795138d007600e867e801b00040068309123100764118a89007620b43ee88250ec22b3458180fb15f20044283860d15b6141421a82bf0b6100460008e3b12ce258c71382e9192d003633f8f37104a20ac4118a2715120c2456d8acd0a0e249442d892311660412000c011000201dc15f801d003e0664046808b014e1a0441687dd10462d2c4ff882b185e00bc0818c0d0a2238046c58409001a0934582401f802213140cc8329023d007600080490023000403b8093003a029c06180110f66024a008c093009e022c343882510461d8454489ff1762383c008805d1a820a3c03d87370ebe0afc019819d0462092c0298de8803b00040498653003e01da00cc0030b4a0aba000c0c5003a032c341882313fe2a244158c2f104a1d84566805109ea00042e7869d019e03941a68e0f151e27dc02e8d41070a0afc234816f066e01e43a487350eb2053c29e803280030074065868309ea01444168afb104627fc544882b185e20943b08acd0032000401180cf01ca383c5478d41017e11a40b7803d056a3b4c22d40238196348c065868300a2208c54488250ec21a6c011403d80060c540e280b700a2008c1a2803d00ca0644143403d800609b418a81c5008601a402082b9050e063c0774023819e27dc1c282bf0c220b4200ec01d0002006401180be803b000c000801d003100d6001801d84360dbc2d0801d00d6036477b80848047168400e8297013e008a00fc681104627fc544801f0001009e54383b0803f15f400f401989ea013c0cc817d0d02209454b8b2310462a2402880cf14c6006200fc2bf00e10076473800280331a0c41189ff1512209456689ad134209045a98adb0a0a141c1c28e83044604ea000c0190002066401c8019014600040cc84a3007900660628000801f000c2f285c505623b9462b4001803a003c00e80770002000c05181110106024c00d8019104500760288027003e0074341882315120b02013c01d168600d200fc4c5003a1a044128823159a2a244ff8027009e007c02386650a4a0afc4fb8e831a8201146e982b5066e1bcc071840f018e0ab2023c003009e009c340882313fe000408884f913261f84797404180d22eac15c8184806b1a0441189ff1512007432980410006000400e81110d02208c544860d13fe141c01a4045904627fc5448825070a01ba021c00306de01ac0e782dd000501060688adb008100d656d88b306721cd43ac81fd0069009e27a800100621a0441687dd15f6208c5448825159a00740138ed3124a260402189cb1b6a383c74681a308a5010e3408823151200740138adb13fe194c06880418a3a0afc13289f6804f000401884b70d0220b457d882313fe2a2441284c5003a15647698045008e010c013865b0081011e4118a89008e0e1424440478e4a000a022c00300621a044168afb1da612dc41189ff1512209426285590ca604440218027008300b43408823151218344168afb10562d1456f850715b622cc19c82b50e6a1c7439f875919ea1d8c01a804116d603340ef804500aa15241fa4045805a06fc7014035904627fc4128761159a17f46f282bf070a01741988deb0225009e0fe8934803b033c000800312da1a044118a89116600c448c882b15be258c00e8a910d621acc4b8861f0a3e044415a89330ec6009602081e516d5007601889190d02208c544882b185e2094566886712da00944b8849917ce027400e8b9f0a3e009a018c003062a1c2200ec61300390096001896d0d02208c54488b3105a2bec4158adf0ca604444998041004a188c0f2820a800300040518077006a021a000c0010062271c087896a806300c44e88977006b153415f89ea8063000401a868310462a24018803b9a7a0342018c68310462a244128acd16a620ac51382390061000601d84c50001010e04881e900b900ee2518d8100a2128c6c8868310462a244158a27104a2b3458184a30a9a08e40398031019d000605c80a300ee024c04380c30a9a0afc0a18681104a208c3b08a8913fe2aec3588af115b601746a0807b051e000408a875f0e6e36640198dc7145d00d64b6886712ee25ac2a68681104a20ac4118b03159a289c544807309f63304167402d858e000a004c35f043d000e00180b3007e000c06580b2800b1a0c4168afb10562b7c4128acd005a00140a4814d052500164118a890a52010400480050446208c544882b15be01e419c86b11c1a0a2a002c683105a2bec2958004805b176414f869d04aa3222012c16704f9002624a845114ed00166ef8e268007002401a80b1014e00b415b80030332001404586830a2220ac411882d185e27fc5a587dd098e30346c5808d02062c147008409049a00366698e94800b000c0cc80350111000e01680350012029c0288003011603a43418823105a2a245a587dd011a2c147008ba70085000e0048051006a02c415b8005005a000c053857d098a00ec057800d1056208c6178b45151227fc7468ef919820cdc15a87ab0ec602340818d571a26020c0128611024a076407882f302020274377403b8012014401a80a701f6023433f8823105a2a243ee804f0a262c1427b8042806b031401680c90012014434188251056208c4168acd185e2a243ee803510c6) (q (ReplayFast.packedGroup 5 0x840078001005603741ca801b0006005a010c009005e0056004801182fa003c05780210cfd00260658d2309ea0004004800d80360ac411e860f199a0b84360817e8013079c00680110002003c00d802b072a0374001c009199a000a008c001001a006c1ca805a801b079c00680150022014200ac00d02fa013c00a400d81960324006800f0cfe13e4411891d133a26345a58c308007025c00140339d32000a018cef7000500b6086800280572b04001402991f6000a011c7f30005007e4fc800280370d740014013800602d447d8084800f0ac40018007047a183c1b285e900c1003e00180130002391405584f1001d004e27a800f8006003c00084730561003e001800f0002008c7228038801f0004007801f0026008c043801b0052208a009c003062a0d740cc8ac1072a3a6422f807d05ca0f04069818f0025008e001800f003e00047228501005a19fc4158c2f00020c9c4378937132225e44cb84790ba21414283853b159d007e00180011c8a03fc03a802b001e021c00b800301260004722808d014e02e40ff831506ba03ec08f81870046007a015c003000239147cf402380060d7410c8058801f00c4007802b0045003e00180011c8a003c015802f810e00bc33f40318006000472280370056021c343802f9046047c014402b800600047228d23004f13d4006400f80060acc1ae8ac1072a1b447ac400d800600041ae8007064900060068001001e008a006c027001a06640078038804f00bc000801d001f0314006c027001e0034000825f0056008c1f9867f104a208c67f8acd15122bdc08e402b860e250a00ac05101d600ac28c85010029009e0078001192a00c400780010046003400780011b4219fc4118a89104a2b34581805104be141c56d8033004e383c6da806c8067046c547400f801e00640ff803b0066032c006867f10462a244128a97006601440678b23151e046c53c82891aed00ee000803b0192007201dc00d00a207fc07d8da10cfe033c4158823168a2a2406480c30156023407e80a702062b6c5788e0f028a10c200fc1070145004628984f50029003e0068051001e19fc4118a891c7200ec1c28010801f003402880c90146030c083400d801a000412f801f0cfe0fcc4118a89060e102a006c00d0002007c019803d03da1404007403d801a000417e801f005e058405f8003056616a41dc86df01a6064438581190c7a17ea019c093018603a4713402f865a000a00fc001003e0324011c3070105007e006800105fa12bc00181f116e5007618480ae801b000c006807701460004183808302221e54043400f86122472006c4f50192003400e80010cfe) (ReplayFast.packedGroup 4 0xc27a8001000605f401f4003816600060018005015601d400040058022000e0628001801e0014057801d0d0a208c0498b4b0002000c0038c310116002c00b4007800a003c057801d0d0a208c5a5804f011603a45d34001801e001405780930172000c00080a3003a1a144158823144e2a244ff80070212041c1c680230106079457081e301821632003c0050012000400b8039000d0026002800f003a000c00480930d0e208c5a58017001e02bc005808b186205f2004c0050006004c00b4005800a000c000800f00463252002c4f5001a2764002800d1a45001600a8003009e0064006800f0d0220b457d8ed3006a274c4d28009128200144c140098012003600a84f5001a0002005c001095e00a411e81f5005a002c00d85850c1e054c0184015802a00844ec401580060054010868110462a24244837f0002003c00d80230066007c03e80b71e51008602880010006009400a8023002613e40104025856200a401180b480431a044118a89132e264c4378dd317d22a4477c838d066e24dc007891d0d02208c4ff882b144e3e0c5708cd50b1a154c1b880e30b0500560138653130600244ec89c90002000c011868110462a244158adf11661cb466082b50ec600944a040138002008c0094009801e249a001c009002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439673 : (runProg 6 (evenMask 217) (s2439673,get4 s2439673 0) p2439673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  intro h27 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h105 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2439673 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,Z952,Z1744,Z2796⟩,⟨⟨(R u71 Z303 71),Z3928,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1132,(R u71 Z2000 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z532,(R Z4005 u53 53),Z532,Z532⟩,(R u27 Z1378 27),(R u48 (R u46 Z2341 46) 48),Z3372⟩,⟨⟨(R u71 Z730 71),(R Z4107 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1545 27),Z2607,Z3577⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3854,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z998,(R Z1796 u100 100),(R Z2829 u53 53)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3945,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1184 u32 32),(R (R Z2063 u100 100) u112 112),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z580,Z4023,Z580,Z580⟩,(R u96 Z1419 96),Z2393,Z3417⟩,⟨⟨(R u65 Z821 65),Z4125,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1614 96),Z2674,Z3635⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,(R Z1053 u69 69),Z1895,Z2847⟩,⟨⟨Z433,Z3967,Z433,Z433⟩,(R u57 (R u27 Z1231 27) 57),Z2158,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z633,(R Z4043 u53 53),Z633,Z633⟩,(R (R Z1479 u89 89) u125 125),(R Z2433 u112 112),Z3491⟩,⟨⟨Z873,Z4149,Z873,Z873⟩,(R u96 Z1634 96),Z2730,Z3716⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3906,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1093 70),(R u70 Z1950 70),Z2886⟩,⟨⟨Z474,Z3983,Z474,Z474⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2271 u100 100) u112 112),Z3319⟩,⟨⟨(R u7 Z688 7),Z4062,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1510 96),Z2560,Z3540⟩,⟨⟨(R u27 Z903 27),Z4165,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u105 (R u65 Z1684 65) 105),(R Z2777 u53 53),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z975 u52 52),Z1751,Z2802⟩,⟨⟨(R u71 Z311 71),Z3932,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),Z2005,Z3095⟩,⟨⟨(R Z551 u44 44),Z4009,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1385 27),(R u46 Z2346 46),Z3378⟩,⟨⟨(R u48 Z746 48),(R Z4111 u100 100),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1550,(R Z2617 u52 52),Z3591⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3861,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1002,Z1812,Z2834⟩,⟨⟨(R u1 Z379 1),Z3951,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,(R u121 (R u105 Z2100 105) 121),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R Z602 u5 5),Z4028,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1431,Z2399,Z3432⟩,⟨⟨Z845,Z4129,Z845,Z845⟩,(R u96 Z1618 96),Z2680,Z3644⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3883,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u6 Z1063 6),(R u46 (R u6 Z1914 6) 46),Z2854⟩,⟨⟨Z442,Z3971,Z442,Z442⟩,Z1274,(R (R Z2192 u41 41) u44 44),Z3292⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4047,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1487,(R u48 (R u46 Z2450 46) 48),Z3501⟩,⟨⟨Z882,(R Z4153 u53 53),Z882,Z882⟩,(R u96 Z1638 96),(R Z2750 u125 125),Z3722⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3912,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),(R u7 Z1967 7),Z2896⟩,⟨⟨Z481,(R Z3991 u100 100),Z481,Z481⟩,(R u27 Z1328 27),(R (R Z2302 u41 41) u61 61),Z3324⟩,⟨⟨(R u7 Z697 7),Z4081,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1514,(R Z2566 u58 58),Z3548⟩,⟨(R u27 Z913 27),Z1699,Z2782,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,Z982,Z1763,Z2806⟩,⟨⟨Z315,Z3936,Z315,Z315⟩,(R u71 Z1153 71),(R u48 Z2019 48),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z564,Z4013,Z564,Z564⟩,Z1395,(R u48 Z2383 48),Z3385⟩,⟨⟨(R u96 Z777 96),Z4116,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1562 96),Z2627,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1027 u5 5) u53 53),(R (R Z1825 u44 44) u52 52),Z2838⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3957,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u96 Z1204 96),(R u121 (R u105 Z2107 105) 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z613,Z4032,Z613,Z613⟩,(R Z1454 u61 61),Z2422,Z3439⟩,⟨⟨Z852,Z4134,Z852,Z852⟩,(R u96 Z1623 96),Z2688,Z3654⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3897,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1071 6),(R u46 (R u6 Z1923 6) 46),Z2858⟩,⟨⟨Z457,Z3975,Z457,Z457⟩,Z1286,(R (R Z2196 u41 41) u59 59),(R u96 Z3299 96)⟩,⟨⟨(R u70 Z661 70),Z4053,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1499,(R u57 Z2497 57),Z3512⟩,⟨⟨Z892,Z4157,Z892,Z892⟩,(R u1 Z1650 1),Z2764,Z3746⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3918,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1116 7),(R u7 Z1977 7),Z2908⟩,⟨⟨Z496,Z3995,Z496,Z496⟩,(R u27 Z1339 27),(R u48 (R u46 Z2330 46) 48),Z3335⟩,⟨⟨(R u7 Z706 7),Z4086,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1519 96),Z2583,Z3564⟩,⟨Z928,Z1710,Z2786,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3837,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,Z1784,Z2814⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3941,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1163,(R u48 Z2028 48),Z3158⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,Z1415,(R u48 Z2388 48),Z3410⟩,⟨⟨(R u1 Z798 1),Z4120,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1570 96),(R Z2643 u113 113),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1043,Z1884,Z2843⟩,⟨⟨Z424,Z3961,Z424,Z424⟩,(R u57 Z1223 57),(R u46 Z2135 46),Z3245⟩,⟨⟨Z622,Z4038,Z622,Z622⟩,Z1468,(R Z2429 u112 112),Z3469⟩,⟨⟨Z860,Z4138,Z860,Z860⟩,(R u96 Z1627 96),(R Z2697 u100 100),Z3708⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3902,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1077 6),(R u70 Z1938 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z466,Z3979,Z466,Z466⟩,(R Z1294 u58 58),Z2253,(R u96 Z3308 96)⟩,⟨⟨(R u70 Z673 70),(R Z4058 u53 53),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1504 u32 32),Z2541,Z3519⟩,⟨⟨Z898,(R Z4161 u53 53),Z898,Z898⟩,(R u65 Z1673 65),Z2768,Z3760⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3922,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1126 7),(R u71 Z1993 71),(R u57 Z2927 57)⟩,⟨⟨(R Z526 u91 91),Z4001,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R u27 Z1347 27) u59 59),(R u46 Z2335 46),Z3351⟩,⟨⟨(R u71 Z723 71),(R Z4102 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1525,(R (R Z2592 u113 113) u122 122),Z3570⟩,⟨(R Z948 u91 91),Z1736,Z2791,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,Z953,Z1746,Z2797⟩,⟨⟨(R u71 Z308 71),(R Z3929 u53 53),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R u71 Z2002 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z538,(R Z4006 u53 53),Z538,Z538⟩,(R u27 Z1379 27),(R u48 (R u46 Z2342 46) 48),Z3373⟩,⟨⟨(R u71 Z732 71),(R (R Z4108 u53 53) u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1546 27),Z2610,Z3578⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3858,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z999,Z1800,(R Z2830 u53 53)⟩,⟨⟨Z368,Z3946,Z368,Z368⟩,(R Z1187 u32 32),(R u121 (R u105 Z2093 105) 121),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z590,Z4025,Z590,Z590⟩,(R u96 Z1420 96),Z2394,Z3424⟩,⟨⟨(R u65 Z824 65),Z4126,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1615 96),Z2675,Z3639⟩⟩,⟨⟨⟨Z162,Z3880,Z162,Z162⟩,(R Z1054 u69 69),(R Z1900 u69 69),Z2849⟩,⟨⟨Z434,Z3968,Z434,Z434⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2169 u110 110) u122 122),(R Z3261 u125 125)⟩,⟨⟨(R u6 Z641 6),Z4044,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1480 u89 89) u125 125),(R u48 (R u46 Z2437 46) 48),Z3495⟩,⟨⟨Z875,Z4150,Z875,Z875⟩,(R u96 Z1635 96),Z2736,Z3718⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3907,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1095 70),(R Z1952 u110 110),Z2890⟩,⟨⟨(R u27 Z477 27),Z3984,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2274 u100 100) u112 112),Z3320⟩,⟨⟨(R u7 Z691 7),(R Z4078 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1511 96),(R (R Z2562 u52 52) u58 58),Z3545⟩,⟨⟨Z905,Z4166,Z905,Z905⟩,Z1693,(R Z2778 u53 53),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z976 u52 52),Z1752,Z2803⟩,⟨⟨(R u71 Z312 71),Z3933,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),Z2011,Z3097⟩,⟨⟨(R Z552 u44 44),Z4010,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1389,(R u46 Z2348 46),Z3380⟩,⟨⟨(R u48 Z752 48),(R Z4112 u100 100),(R u48 Z752 48),(R u48 Z752 48)⟩,(R u27 Z1552 27),(R (R Z2618 u52 52) u59 59),Z3593⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3862,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1003,(R (R Z1820 u44 44) u52 52),Z2835⟩,⟨⟨(R Z391 u41 41),Z3952,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u96 Z1198 96),(R u121 (R u105 Z2102 105) 121),Z3211⟩,⟨⟨Z609,Z4029,Z609,Z609⟩,(R Z1450 u61 61),Z2401,Z3433⟩,⟨⟨Z847,Z4130,Z847,Z847⟩,(R u96 Z1620 96),Z2682,Z3645⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3884,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u6 Z1065 6),(R u6 Z1918 6),Z2855⟩,⟨⟨Z443,Z3972,Z443,Z443⟩,Z1277,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u96 Z3294 96)⟩,⟨⟨(R u6 Z650 6),Z4049,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1488,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3508⟩,⟨⟨Z884,Z4154,Z884,Z884⟩,(R u96 Z1639 96),(R (R Z2751 u113 113) u125 125),Z3724⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3915 u100 100),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1103 70),(R u7 Z1968 7),Z2898⟩,⟨⟨(R u27 Z484 27),(R Z3992 u100 100),(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1330 27),(R u105 Z2313 105),Z3328⟩,⟨⟨(R u7 Z700 7),Z4083,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1516,(R (R Z2567 u52 52) u58 58),Z3550⟩,⟨(R u27 Z916 27),Z1701,Z2783,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,Z984,Z1768,Z2811⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3937,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1155 71),(R u48 Z2022 48),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z566,Z4014,Z566,Z566⟩,(R u96 Z1412 96),(R u48 Z2385 48),Z3386⟩,⟨⟨(R Z787 u112 112),Z4117,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1563 96),Z2630,Z3603⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,Z1852,Z2839⟩,⟨⟨(R u65 Z405 65),Z3958,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1207 96),(R u121 (R u105 Z2109 105) 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z616,Z4034,Z616,Z616⟩,Z1456,Z2424,Z3441⟩,⟨⟨Z854,(R Z4135 u53 53),Z854,Z854⟩,(R u96 Z1624 96),Z2691,Z3656⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3898,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),(R u6 Z1924 6),Z2859⟩,⟨⟨Z459,Z3976,Z459,Z459⟩,(R Z1291 u58 58),Z2201,Z3301⟩,⟨⟨(R u70 Z664 70),Z4054,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1500,(R u57 Z2502 57),Z3514⟩,⟨⟨Z894,(R Z4158 u53 53),Z894,Z894⟩,(R u1 Z1653 1),Z2765,Z3756⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3919,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1118 7),(R u7 Z1978 7),Z2909⟩,⟨⟨Z504,Z3996,Z504,Z504⟩,(R (R u27 Z1344 27) u59 59),(R u48 (R u46 Z2331 46) 48),Z3337⟩,⟨⟨(R u71 Z714 71),Z4087,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1520 96),(R (R Z2588 u113 113) u122 122),Z3566⟩,⟨Z931,Z1715,Z2787,Z3787⟩⟩⟩,⟨⟨⟨⟨Z35,Z3839,Z35,Z35⟩,Z992,Z1786,Z2815⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3942,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1167,Z2040,(R u46 Z3178 46)⟩,⟨⟨Z577,(R Z4020 u100 100),Z577,Z577⟩,Z1416,(R u48 Z2389 48),Z3412⟩,⟨⟨(R u1 Z802 1),Z4121,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1575,(R (R Z2644 u113 113) u123 123),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1045,Z1886,Z2844⟩,⟨⟨Z425,Z3962,Z425,Z425⟩,(R u57 Z1225 57),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3246⟩,⟨⟨Z625,Z4039,Z625,Z625⟩,(R (R Z1476 u89 89) u125 125),(R Z2430 u112 112),Z3470⟩,⟨⟨Z863,Z4139,Z863,Z863⟩,(R u96 Z1628 96),(R Z2698 u100 100),Z3710⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3903,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1086 70),(R u70 Z1941 70),(R Z2882 u52 52)⟩,⟨⟨Z468,Z3980,Z468,Z468⟩,(R Z1295 u58 58),Z2259,(R Z3311 u112 112)⟩,⟨⟨(R u70 Z676 70),Z4059,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1505 u32 32),Z2547,Z3521⟩,⟨⟨Z899,Z4162,Z899,Z899⟩,(R u105 (R u65 Z1675 65) 105),Z2770,Z3761⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3925,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u71 Z1994 71),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z527,Z4002,Z527,Z527⟩,(R (R u27 Z1348 27) u59 59),(R u46 Z2337 46),Z3352⟩,⟨⟨(R u71 Z726 71),(R Z4103 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1526,(R Z2593 u122 122),Z3572⟩,⟨(R Z949 u91 91),(R Z1741 u100 100),Z2792,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z957,Z1748,Z2800⟩,⟨⟨(R u71 Z309 71),(R Z3930 u53 53),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),(R u71 Z2003 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z541,Z4007,Z541,Z541⟩,(R u27 Z1383 27),(R u48 (R u46 Z2343 46) 48),Z3375⟩,⟨⟨Z735,(R Z4109 u100 100),Z735,Z735⟩,(R u27 Z1547 27),(R (R Z2615 u52 52) u59 59),Z3579⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1000,Z1803,(R Z2832 u53 53)⟩,⟨⟨(R u1 Z370 1),Z3947,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1189 u32 32),(R u121 (R u105 Z2096 105) 121),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z599,Z4026,Z599,Z599⟩,Z1421,Z2396,Z3425⟩,⟨⟨(R u65 Z830 65),(R Z4127 u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1616 96),Z2677,Z3641⟩⟩,⟨⟨⟨Z163,Z3881,Z163,Z163⟩,Z1057,(R Z1901 u69 69),Z2850⟩,⟨⟨Z437,(R Z3969 u53 53),Z437,Z437⟩,(R u57 Z1234 57),Z2170,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4045,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1481,(R u48 (R u46 Z2439 46) 48),Z3498⟩,⟨⟨Z878,Z4151,Z878,Z878⟩,(R u96 Z1636 96),(R (R Z2747 u113 113) u125 125),Z3719⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3908,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),Z1958,Z2892⟩,⟨⟨Z478,Z3987,Z478,Z478⟩,(R Z1321 u122 122),(R (R Z2275 u100 100) u112 112),Z3321⟩,⟨⟨(R u7 Z694 7),Z4079,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1512,(R (R Z2563 u52 52) u58 58),Z3546⟩,⟨⟨(R u27 Z907 27),Z4167,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1695,Z2780,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z977 u52 52),Z1754,Z2804⟩,⟨⟨(R u71 Z313 71),Z3934,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R u48 Z2016 48),Z3098⟩,⟨⟨(R Z553 u44 44),Z4011,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1390,(R u46 Z2354 46),Z3382⟩,⟨⟨(R Z760 u32 32),Z4113,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u27 Z1553 27),(R (R Z2619 u52 52) u59 59),Z3598⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,Z1004,(R (R Z1823 u44 44) u52 52),Z2836⟩,⟨⟨(R u65 Z396 65),(R Z3955 u100 100),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1200 96),(R u121 (R u105 Z2104 105) 121),Z3231⟩,⟨⟨Z610,Z4030,Z610,Z610⟩,(R Z1451 u61 61),Z2419,Z3434⟩,⟨⟨Z849,Z4131,Z849,Z849⟩,(R u96 Z1621 96),Z2684,Z3652⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3885,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1067 6),(R u46 (R u6 Z1920 6) 46),Z2856⟩,⟨⟨Z446,Z3973,Z446,Z446⟩,Z1280,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3295⟩,⟨⟨(R u46 (R u6 Z651 6) 46),(R Z4051 u100 100),(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1490,(R u57 Z2490 57),Z3509⟩,⟨⟨Z886,Z4155,Z886,Z886⟩,Z1640,(R (R Z2752 u113 113) u125 125),Z3735⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3916 u100 100),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,(R u7 Z1974 7),Z2906⟩,⟨⟨(R u27 Z490 27),Z3993,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1333 27),(R u105 Z2320 105),Z3331⟩,⟨⟨(R u7 Z703 7),Z4084,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2579,Z3551⟩,⟨Z921,Z1705,Z2784,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,Z986,Z1769,Z2812⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3938,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1156 71),Z2023,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z574,Z4015,Z574,Z574⟩,(R u96 Z1413 96),(R u48 Z2386 48),Z3388⟩,⟨⟨Z792,(R Z4118 u53 53),Z792,Z792⟩,(R u96 Z1564 96),(R (R Z2641 u113 113) u123 123),Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,Z1880,Z2840⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3959,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1212,(R u105 Z2112 105),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z618,(R Z4036 u100 100),Z618,Z618⟩,Z1457,Z2425,Z3443⟩,⟨⟨Z856,Z4136,Z856,Z856⟩,(R u96 Z1625 96),(R Z2694 u100 100),Z3658⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3900,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1074 6),(R u46 (R u6 Z1925 6) 46),Z2875⟩,⟨⟨Z460,Z3977,Z460,Z460⟩,(R Z1292 u58 58),(R Z2221 u123 123),(R u96 Z3303 96)⟩,⟨⟨(R u70 Z667 70),Z4056,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1502 u32 32),(R u57 Z2503 57),Z3515⟩,⟨⟨Z896,(R Z4159 u53 53),Z896,Z896⟩,(R u1 Z1656 1),Z2766,Z3758⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3920,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),(R u71 Z1988 71),Z2910⟩,⟨⟨Z507,Z3997,Z507,Z507⟩,(R (R u27 Z1345 27) u59 59),(R u48 (R u46 Z2332 46) 48),Z3339⟩,⟨⟨(R u71 Z717 71),Z4088,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1522 96),(R (R Z2589 u113 113) u122 122),Z3568⟩,⟨Z937,Z1718,Z2788,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3840,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z993,Z1789,Z2823⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3943,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1170,(R (R Z2059 u100 100) u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z578,Z4021,Z578,Z578⟩,Z1417,(R u48 Z2390 48),Z3413⟩,⟨⟨(R u1 Z804 1),Z4122,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1576,(R Z2645 u123 123),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1048,Z1890,Z2845⟩,⟨⟨Z427,Z3965,Z427,Z427⟩,(R u57 Z1226 57),(R u105 Z2145 105),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4041,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1477 u89 89) u125 125),(R Z2431 u112 112),Z3472⟩,⟨⟨Z868,Z4147,Z868,Z868⟩,(R u96 Z1629 96),(R Z2699 u100 100),Z3712⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3904,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z469,Z3981,Z469,Z469⟩,(R (R Z1317 u89 89) u122 122),Z2265,Z3317⟩,⟨⟨(R Z682 u110 110),Z4060,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u96 Z1508 96),Z2548,Z3522⟩,⟨⟨(R u27 Z900 27),Z4163,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1679 65),Z2771,Z3762⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3926,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R u71 Z1997 71),Z3052⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,Z1375,(R u46 Z2339 46),Z3353⟩,⟨⟨(R u71 Z727 71),(R Z4104 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1532,Z2594,Z3574⟩,⟨(R Z950 u91 91),(R Z1742 u100 100),Z2793,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z973 u52 52),Z1749,Z2801⟩,⟨⟨(R u71 Z310 71),Z3931,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),(R u71 Z2004 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z550 u44 44),Z4008,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1384 27),(R u48 (R u46 Z2345 46) 48),Z3376⟩,⟨⟨Z739,(R Z4110 u100 100),Z739,Z739⟩,Z1549,(R (R Z2616 u52 52) u59 59),Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3860,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1001,Z1806,Z2833⟩,⟨⟨(R u1 Z373 1),Z3948,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1194 96),(R u121 (R u105 Z2098 105) 121),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z601 u5 5),(R Z4027 u53 53),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1428,Z2398,Z3427⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4128,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1617 96),Z2678,Z3642⟩⟩,⟨⟨⟨Z164,Z3882,Z164,Z164⟩,(R u6 Z1060 6),Z1905,Z2853⟩,⟨⟨Z440,(R Z3970 u53 53),Z440,Z440⟩,Z1269,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3291⟩,⟨⟨(R u6 Z647 6),Z4046,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1486,(R u48 Z2444 48),Z3500⟩,⟨⟨Z880,Z4152,Z880,Z880⟩,(R u96 Z1637 96),(R (R Z2748 u113 113) u125 125),Z3721⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3911,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),(R u7 Z1965 7),Z2893⟩,⟨⟨(R u27 Z480 27),Z3988,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1327 27),Z2276,Z3323⟩,⟨⟨(R u7 Z695 7),Z4080,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1513,(R (R Z2565 u52 52) u58 58),Z3547⟩,⟨Z911,Z1696,Z2781,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,Z979,Z1760,Z2805⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3935,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),Z2017,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z557,Z4012,Z557,Z557⟩,Z1391,Z2382,Z3384⟩,⟨⟨(R u96 Z771 96),Z4114,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1558 u32 32),(R Z2620 u59 59),Z3599⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1006,(R (R Z1824 u44 44) u52 52),Z2837⟩,⟨⟨(R u65 Z399 65),(R Z3956 u100 100),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1202,(R u121 (R u105 Z2106 105) 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z612,Z4031,Z612,Z612⟩,(R Z1453 u61 61),Z2420,Z3437⟩,⟨⟨Z850,Z4133,Z850,Z850⟩,(R u96 Z1622 96),Z2686,Z3653⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3896,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1069 6),(R u6 Z1921 6),Z2857⟩,⟨⟨Z450,Z3974,Z450,Z450⟩,Z1283,(R (R Z2195 u44 44) u59 59),(R u96 Z3297 96)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4052,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1491,(R u57 Z2496 57),Z3510⟩,⟨⟨Z889,Z4156,Z889,Z889⟩,(R u1 Z1644 1),Z2753,Z3742⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3917,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1113 7),(R u7 Z1976 7),Z2907⟩,⟨⟨(R u27 Z493 27),Z3994,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1334 27),(R (R Z2326 u110 110) u125 125),Z3333⟩,⟨⟨(R u7 Z704 7),(R Z4085 u53 53),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1518 96),Z2580,Z3563⟩,⟨Z925,Z1707,Z2785,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,Z988,Z1772,Z2813⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3940,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1158,(R u48 Z2025 48),(R Z3104 u122 122)⟩,⟨⟨Z575,Z4016,Z575,Z575⟩,(R u96 Z1414 96),(R u48 Z2387 48),Z3390⟩,⟨⟨(R u1 Z795 1),Z4119,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1569 96),(R (R Z2642 u113 113) u123 123),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1041,Z1881,Z2841⟩,⟨⟨Z421,Z3960,Z421,Z421⟩,(R u57 (R u27 Z1220 27) 57),Z2117,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z619,Z4037,Z619,Z619⟩,Z1462,Z2427,Z3446⟩,⟨⟨Z858,Z4137,Z858,Z858⟩,(R u96 Z1626 96),(R Z2696 u100 100),Z3660⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3901,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1076 6),(R u70 Z1935 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z463,Z3978,Z463,Z463⟩,(R Z1293 u58 58),Z2252,(R u96 Z3305 96)⟩,⟨⟨(R u70 Z670 70),Z4057,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1503 u32 32),(R Z2511 u53 53),Z3517⟩,⟨⟨Z897,(R Z4160 u53 53),Z897,Z897⟩,(R u65 Z1670 65),Z2767,Z3759⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3921,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1124 7),(R u71 Z1991 71),Z2911⟩,⟨⟨(R Z524 u91 91),Z3998,(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R u27 Z1346 27) u59 59),(R u48 (R u46 Z2333 46) 48),Z3341⟩,⟨⟨(R u71 Z721 71),Z4089,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1523 96),(R (R Z2591 u113 113) u122 122),Z3569⟩,⟨(R Z945 u91 91),Z1727,Z2790,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3841,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z995,(R Z1794 u100 100),Z2824⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3944,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1176,(R (R Z2062 u100 100) u112 112),Z3199⟩,⟨⟨Z579,Z4022,Z579,Z579⟩,(R u96 Z1418 96),(R u48 Z2392 48),Z3415⟩,⟨⟨(R u1 Z811 1),Z4123,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1586 u91 91),(R (R Z2646 u113 113) u123 123),Z3633⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,(R Z1051 u69 69),Z1892,Z2846⟩,⟨⟨Z431,Z3966,Z431,Z431⟩,(R u57 (R u27 Z1229 27) 57),(R u105 Z2147 105),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4042,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1478 u125 125),(R Z2432 u112 112),Z3489⟩,⟨⟨Z870,(R Z4148 u53 53),Z870,Z870⟩,(R u96 Z1633 96),Z2729,Z3713⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3905,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1091 70),(R u70 Z1947 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z472,Z3982,Z472,Z472⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2270 u100 100) u112 112),Z3318⟩,⟨⟨Z686,Z4061,Z686,Z686⟩,(R u96 Z1509 96),Z2551,Z3524⟩,⟨⟨Z902,Z4164,Z902,Z902⟩,(R u105 (R u65 Z1681 65) 105),(R Z2776 u53 53),Z3763⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3927,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),(R u71 Z1999 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z529,Z4004,Z529,Z529⟩,(R u27 Z1377 27),(R u48 (R u46 Z2340 46) 48),Z3357⟩,⟨⟨(R u71 Z729 71),(R Z4106 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2606,Z3575⟩,⟨Z951,(R Z1743 u100 100),Z2794,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439673 ok2439673)
