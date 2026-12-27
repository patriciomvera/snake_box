import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2308517 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211553) (lf 286725) (lf 286725)) (lf 125905692598437) (lf 125908377182403) (lf 69825498701855)) (node (node (lf 647199) (lf 12214902838) (lf 647199) (lf 647199)) (lf 1053944578930204834) (lf 981897982156300482) (lf 15906709733)) (node (node (lf 819742003734659206) (lf 14227767313) (lf 819742003734659206) (lf 819742003734659206)) (lf 4026941476) (lf 696403) (lf 68727060930605)) (node (node (lf 14832607389) (lf 116561655005256) (lf 14832607389) (lf 14832607389)) (lf 4228341807) (lf 423388948615282762) (lf 1153060608667254972))) (node (node (node (lf 73733) (lf 3244337) (lf 73733) (lf 73733)) (lf 100617059360931) (lf 127007486189767) (lf 1008928926708908190)) (node (node (lf 663569) (lf 15704563818) (lf 663569) (lf 663569)) (lf 15906250925) (lf 15906480331) (lf 7047258185)) (node (node (lf 119307280490633) (lf 17046683665) (lf 119307280490633) (lf 119307280490633)) (lf 855785096552431766) (lf 414379549934518292) (lf 139104127590605)) (node (node (lf 14966595743) (lf 139652204838996) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 53332555817037) (lf 141304358904033))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (lf 468400752277356552) (lf 114912455614661) (lf 141302345490649)) (node (node (lf 10403111059) (lf 12482723847) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 7449862223) (lf 132506789159081)) (node (node (lf 120407060603027) (lf 102265856147496) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 48384015122454) (lf 62129856946257)) (node (node (lf 87046200935750735069642768) (lf 131956697071716) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4094042145) (lf 105181121531399715726917660) (lf 3350935))) (node (node (node (lf 630829) (lf 3252619) (lf 630829) (lf 630829)) (lf 32438613270563) (lf 8560262142083443769480) (lf 1876131)) (node (node (lf 954848893111279748) (lf 16107044871) (lf 954848893111279748) (lf 954848893111279748)) (lf 132503030833321) (lf 62128917192781) (lf 15772246187)) (node (node (lf 2214830101) (lf 125356540198966) (lf 2214830101) (lf 2214830101)) (lf 68723570860061) (lf 5973385289) (lf 1153054011328954544)) (node (lf 1351843) (lf 1630403) (lf 139103322218653) (lf 3326223)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195173) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 125908377247941) (lf 69825364451407)) (node (node (lf 1695889) (lf 13422862408) (lf 1695889) (lf 1695889)) (lf 3020251173) (lf 5167996997) (lf 130307766132933)) (node (node (lf 18143619751945) (lf 15033171985) (lf 18143619751945) (lf 18143619751945)) (lf 1499191) (lf 745555) (lf 110016824881924623630434348)) (node (node (lf 2214846487) (lf 15436677192) (lf 2214846487) (lf 2214846487)) (lf 4228309023) (lf 423388398255423514) (lf 8523726942))) (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (lf 8486285992611741450374) (lf 1646665) (lf 1843297)) (node (node (lf 1712273) (lf 16912523388) (lf 1712273) (lf 1712273)) (lf 8707709976289488486564) (lf 15906480325) (lf 7584161833)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416630936) (lf 121510330671253) (lf 8855504637150434525356)) (node (node (lf 12819095703) (lf 128657491050586) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 68725718605909) (lf 141304291786976))) (node (node (node (lf 79791760533807327459983364) (lf 3178845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716705222821) (lf 114912455614601) (lf 141302345441489)) (node (node (lf 1946329107) (lf 14227767303) (lf 1946329107) (lf 1946329107)) (lf 12819226791) (lf 13893198023) (lf 1080992019110232232)) (node (node (lf 120409073901723) (lf 123156577386536) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 6510288981) (lf 508967238281003056)) (node (node (lf 1008894837821505680) (lf 16108011632) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4026925088) (lf 123709890977997) (lf 3260681))) (node (node (node (lf 1679505) (lf 1105925) (lf 1679505) (lf 1679505)) (lf 10994520702001000833058) (lf 50033081278531) (lf 1925315)) (node (node (lf 2080579607) (lf 17046683655) (lf 2080579607) (lf 2080579607)) (lf 450611) (lf 101553901350691461298487312) (lf 68727060930667)) (node (node (lf 6241361941) (lf 138550679928886) (lf 6241361941) (lf 6241361941)) (lf 8389107757) (lf 5973286937) (lf 2072701)) (node (lf 1351717) (lf 55530236715075) (lf 9298167940976811278492) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (lf 10846892702916925472774) (lf 8412670172895966150788) (lf 123710025195727)) (node (node (lf 1433759) (lf 14630821978) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 6241787981) (lf 15638257831)) (node (node (lf 396334361072533512) (lf 1884177) (lf 396334361072533512) (lf 396334361072533512)) (lf 30239925518358) (lf 6107586579) (lf 139104127639781)) (node (node (lf 4228112411) (lf 139651399532616) (lf 4228112411) (lf 4228112411)) (lf 34638576148527) (lf 122610245001371) (lf 141304358756543))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 48933703852103) (lf 436900847076180048)) (node (node (lf 3422724115) (lf 1105937) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 5436465223) (lf 128108608659657)) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (lf 34638576115739) (lf 118761551593620) (lf 62129856929839)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 1144019321196298414) (lf 53332555767885) (lf 3195139))) (node (node (node (lf 7379382255801213173892) (lf 3342685) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104984289417) (lf 114912455598217) (lf 8302034753247350751392)) (node (node (lf 5704458261) (lf 15033171975) (lf 5704458261) (lf 5704458261)) (lf 7583703087) (lf 1712209) (lf 60480388161610)) (node (node (lf 981886983952629915) (lf 131952670539816) (lf 981886983952629915) (lf 981886983952629915)) (lf 499771) (lf 6510288969) (lf 141303419347177)) (node (node (lf 2617548835) (lf 138554169589866) (lf 2617548835) (lf 2617548835)) (lf 5570601027) (lf 139103053766869) (lf 3260685))) (node (node (node (lf 1417373) (lf 1187845) (lf 1417373) (lf 1417373)) (lf 129204361732267) (lf 12175328513094859710530) (lf 59930430971941)) (node (node (lf 3691241495) (lf 11274616849) (lf 3691241495) (lf 3691241495)) (lf 3959873587) (lf 123709085556937) (lf 59930565189709)) (node (node (lf 10537361557) (lf 119859250413626) (lf 10537361557) (lf 10537361557)) (lf 139100906021037) (lf 123709622395033) (lf 8389361724)) (node (lf 6778298403) (lf 46734412161093) (lf 6510338139) (lf 3227927)))) (node (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 5302198343) (lf 140202833862815)) (node (node (lf 1187857) (lf 15301910628) (lf 1187857) (lf 1187857)) (lf 12684992683) (lf 7315628109) (lf 1908841)) (node (node (lf 119307817394327) (lf 16107044881) (lf 119307817394327) (lf 119307817394327)) (lf 105015642742935) (lf 51132995510293) (lf 132507057823949)) (node (node (lf 3468267126628559306774) (lf 15436775508) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 69823216705567) (lf 120960977551514) (lf 140754602934462))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (lf 216195324652584968) (lf 3246987285079943315464) (lf 436899747296051232)) (node (node (lf 5570224147) (lf 11274616839) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 6375989323) (lf 128108608430249)) (node (node (lf 10404224882845128286226) (lf 131951596797976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270248416591036442) (lf 6376022039) (lf 69826438324271)) (node (node (lf 2214830105) (lf 138553498501216) (lf 2214830105) (lf 2214830105)) (lf 9371806279240076607646) (lf 68725987057693) (lf 3260675))) (node (node (node (lf 630801) (lf 3162479) (lf 630801) (lf 630801)) (lf 8560118005452542083208) (lf 8560262142083443769540) (lf 9445746396616225063072)) (node (node (lf 117108525670547) (lf 1884167) (lf 117108525670547) (lf 117108525670547)) (lf 91882494582086001678942224) (lf 62127843434569) (lf 60480320782378)) (node (node (lf 2214830107) (lf 109963377180726) (lf 2214830107) (lf 2214830107)) (lf 4094124077) (lf 729113) (lf 1153054011597586640)) (node (node (lf 3422871587) (lf 139654889193596) (lf 3422871587) (lf 3422871587)) (lf 13356277955) (lf 123709890928845) (lf 3211535))) (node (node (node (lf 253969) (lf 10201636888) (lf 253969) (lf 253969)) (lf 129205167055019) (lf 129207314784459) (lf 59380608049188)) (node (node (lf 100615985504407) (lf 12482723857) (lf 100615985504407) (lf 100615985504407)) (lf 4094058533) (lf 8265082710607389065360) (lf 68727060930661)) (node (node (lf 12684894365) (lf 128655343566906) (lf 12684894365) (lf 12684894365)) (lf 138551150198940) (lf 1794139) (lf 141304224522429)) (node (lf 6778363941) (lf 97926090784102505085681668) (lf 6510338127) (lf 3195163))))) (node (node (node (node (node (lf 286727) (lf 3244321) (lf 286727) (lf 286727)) (lf 774711505958748292) (lf 117111747322053) (lf 6376087631)) (node (node (lf 9961593105864873607174) (lf 12482723845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 1053955576194228418) (lf 15638241477)) (node (node (lf 1253401) (lf 14228267092) (lf 1253401) (lf 1253401)) (lf 4026941460) (lf 6107603027) (lf 68726792429645)) (node (node (lf 8117414157133615939732) (lf 119860189937736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341791) (lf 423388948615282714) (lf 139104060407996))) (node (node (node (lf 172037) (lf 3309873) (lf 172037) (lf 172037)) (lf 127005875298467) (lf 927851487757353094) (lf 1144037465621479582)) (node (node (lf 1187977) (lf 16107044869) (lf 1187977) (lf 1187977)) (lf 12684992677) (lf 14027432133) (lf 7047258153)) (node (node (lf 119309428007061) (lf 17046839422) (lf 119309428007061) (lf 119309428007061)) (lf 104465886920854) (lf 121510599237829) (lf 139104127590573)) (node (node (lf 10671579287) (lf 123159932829786) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 68725987057755) (lf 141304224686305))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (lf 128104447402149) (lf 119310502125765) (lf 141302345490593)) (node (node (lf 84672462880915) (lf 12483354682) (lf 84672462880915) (lf 84672462880915)) (lf 12819243183) (lf 14027448523) (lf 1080992019110461640)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 51682952658966) (lf 62129856946225)) (node (node (lf 123705863954585) (lf 138553766936676) (lf 123705863954585) (lf 123705863954585)) (lf 4161241136) (lf 105181121517887267174711324) (lf 3178761))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 58827831877675) (lf 8560262142083443753096) (lf 1925351)) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (lf 797232803100295312) (lf 62128917192777) (lf 129758144315562)) (node (node (lf 4093911069) (lf 15436529718) (lf 4093911069) (lf 4093911069)) (lf 499757) (lf 5973385241) (lf 9445818463007429755056)) (node (lf 11476983971) (lf 1663171) (lf 139103053717709) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (lf 30239321546787) (lf 7822338331541218279556) (lf 69825364451359)) (node (node (lf 1302663) (lf 14227767301) (lf 1302663) (lf 1302663)) (lf 3288703013) (lf 6241755211) (lf 130307497435301)) (node (node (lf 396334361072549908) (lf 15033573472) (lf 396334361072549908) (lf 396334361072549908)) (lf 34638307581975) (lf 680003) (lf 139104396091627)) (node (node (lf 4228128799) (lf 128656283091016) (lf 4228128799) (lf 4228128799)) (lf 8523341879) (lf 122610379350219) (lf 8523726910))) (node (node (node (lf 1220741) (lf 3227973) (lf 1220741) (lf 1220741)) (lf 8486322021408760414342) (lf 44535120453701) (lf 53332690051105)) (node (node (lf 1204243) (lf 17046683653) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 15906611405) (lf 62129453998121)) (node (node (lf 7969822186296669536392) (lf 109961363914776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416516248) (lf 120960776315076) (lf 9298226494919463764140)) (node (node (lf 14966579351) (lf 131956025983066) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 51133398294557) (lf 141304157569248))) (node (node (node (lf 79791760605864921497911300) (lf 3195229) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128105521160357) (lf 119310502125705) (lf 141302345441441)) (node (node (lf 5704425491) (lf 14228185172) (lf 5704425491) (lf 5704425491)) (lf 855780697969082534) (lf 14966972619) (lf 1080992018976014504)) (node (node (lf 120409073868947) (lf 125355600674856) (lf 120409073868947) (lf 120409073868947)) (lf 103366643761306) (lf 5973385289) (lf 508967238280806448)) (node (node (lf 1008894837821472912) (lf 16913318012) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1597507) (lf 139103322218715) (lf 3178765))) (node (node (node (lf 1286277) (lf 1089543) (lf 1286277) (lf 1286277)) (lf 10994736874783114616866) (lf 58829979639883) (lf 1925283)) (node (node (lf 3691192343) (lf 17046757502) (lf 3691192343) (lf 3691192343)) (lf 483379) (lf 123709085573321) (lf 62129722712141)) (node (node (lf 6241624093) (lf 139650191573046) (lf 6241624093) (lf 6241624093)) (lf 8389107741) (lf 123709622493385) (lf 68726792364093)) (node (lf 2751766563) (lf 46734412128323) (lf 9298154428528259072156) (lf 3326229)))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (lf 10846928735012479320070) (lf 8412670172896167501956) (lf 140202833862875)) (node (node (lf 1695903) (lf 15033171973) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 7315529805) (lf 128108608413863)) (node (node (lf 88520954929301) (lf 1884305) (lf 88520954929301) (lf 88520954929301)) (lf 34088551759894) (lf 1744981) (lf 139104127639757)) (node (node (lf 6375596059) (lf 119860995244116) (lf 6375596059) (lf 6375596059)) (lf 34638576148511) (lf 122060556427466) (lf 17181958366))) (node (node (node (lf 73735) (lf 3211591) (lf 73735) (lf 73735)) (lf 57727649128487) (lf 44535120453641) (lf 436900847076180000)) (node (node (lf 5570207763) (lf 1187975) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 6376005711) (lf 128108608659625)) (node (node (lf 17044376608787) (lf 125354526933016) (lf 17044376608787) (lf 17044376608787)) (lf 2287666513556575436826) (lf 120960574849172) (lf 69826572574799)) (node (node (lf 2214846489) (lf 15436873824) (lf 2214846489) (lf 2214846489)) (lf 1144019321196298398) (lf 68725987057749) (lf 3219847))) (node (node (node (lf 7379454313395251101828) (lf 3318163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6789194545579406164104) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 5704491029) (lf 15033491552) (lf 5704491029) (lf 5704491029)) (lf 62125695672361) (lf 53331750412365) (lf 60480388161578)) (node (node (lf 981886983818403986) (lf 138549740404776) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124077) (lf 794713) (lf 132507057660081)) (node (node (lf 2885984291) (lf 139653681234026) (lf 2885984291) (lf 2885984291)) (lf 5033746499) (lf 121510733455517) (lf 3293453))) (node (node (node (lf 1679517) (lf 1089553) (lf 1679517) (lf 1679517)) (lf 102815948431523) (lf 120410416455883) (lf 57731139018789)) (node (node (lf 84022336846697872777953286) (lf 11275477032) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405347) (lf 132505178579145) (lf 59930565189677)) (node (node (lf 12684861595) (lf 123157785346106) (lf 12684861595) (lf 12684861595)) (lf 139100906021021) (lf 123159866671304) (lf 68726725247036)) (node (lf 3020234789) (lf 55530505183301) (lf 53332690034767) (lf 3277079)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (lf 100617059377319) (lf 5302181955) (lf 140202699612367)) (node (node (lf 139273) (lf 1884165) (lf 139273) (lf 139273)) (lf 15906218155) (lf 14027432139) (lf 7584161893)) (node (node (lf 119309428007063) (lf 16107315312) (lf 119309428007063) (lf 119309428007063)) (lf 104465954168998) (lf 414379549934633028) (lf 132507057823917)) (node (node (lf 10805829787) (lf 128657088397396) (lf 10805829787) (lf 10805829787)) (lf 69823216672815) (lf 122060489179290) (lf 17114579134))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (lf 468400752277372964) (lf 3837319124235667931144) (lf 123710025212121)) (node (node (lf 5570256915) (lf 11275395112) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 7449731147) (lf 132506789388489)) (node (node (lf 10404368998033204142098) (lf 138548666662936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279255615845777434) (lf 5570617367) (lf 13503521126143666798638)) (node (node (lf 53328528777241) (lf 139653010145376) (lf 53328528777241) (lf 53328528777241)) (lf 4228358193) (lf 68725718556749) (lf 3293443))) (node (node (node (lf 237573) (lf 3285391) (lf 237573) (lf 237573)) (lf 8560118009301034123400) (lf 7969930299079227113608) (lf 1892581)) (node (node (lf 117108525703317) (lf 1884295) (lf 117108525703317) (lf 117108525703317)) (lf 97318524526761) (lf 62128917192783) (lf 15906726091)) (node (node (lf 1946378261) (lf 116560447045686) (lf 1946378261) (lf 1946378261)) (lf 4094124061) (lf 53332287332425) (lf 1153054011597586608)) (node (lf 225203073663139875) (lf 13624713411) (lf 139103322218709) (lf 3244303))) (node (node (node (lf 385041) (lf 11274616837) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 120410416439491) (lf 57181383196708)) (node (node (lf 100615985488019) (lf 12483436602) (lf 100615985488019) (lf 100615985488019)) (lf 4094058517) (lf 8855378520966094717072) (lf 62129722662989)) (node (node (lf 14832378013) (lf 131953878499386) (lf 14832378013) (lf 14832378013)) (lf 138551150084252) (lf 51133398278219) (lf 140754468831452)) (node (lf 88255274378863047984037892) (lf 97926681115943859833552900) (lf 8523620447) (lf 3244315))))) (node (node (node (node (node (lf 286739) (lf 3277089) (lf 286739) (lf 286739)) (lf 1026913085091496068) (lf 125907840344261) (lf 8523604059)) (node (node (lf 1302673) (lf 12483338298) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 1053962173398212802) (lf 15638241445)) (node (node (lf 18143619768341) (lf 14630469649) (lf 18143619768341) (lf 18143619768341)) (lf 3355738132) (lf 5704933443) (lf 68726792429613)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (lf 8523341883) (lf 423388948615217178) (lf 2089087))) (node (node (node (lf 303109) (lf 3309887) (lf 303109) (lf 303109)) (lf 127005875364007) (lf 1035937878814244998) (lf 1144037465621381278)) (node (node (lf 1319057) (lf 16107217008) (lf 1319057) (lf 1319057)) (lf 15906218149) (lf 15906513101) (lf 57731139051561)) (node (node (lf 6789122479188201341064) (lf 92369177608216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 121510599237781) (lf 9298240007368016167116)) (node (node (lf 12819095707) (lf 125358956118106) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 53332555816989) (lf 141304291885296))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 40134926082057) (lf 40134926082057)) (lf 101716705222823) (lf 128106595147973) (lf 141302345474265)) (node (node (lf 1220629) (lf 13422362631) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 14027448519) (lf 1080992019110461608)) (node (node (lf 102815008776339) (lf 116559507521576) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637226) (lf 51682550005782) (lf 62129856716849)) (node (node (lf 123705863938201) (lf 139653278580836) (lf 123705863938201) (lf 123705863938201)) (lf 4161241120) (lf 105181121531399715324264476) (lf 3211529))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (lf 58827831894059) (lf 1663051) (lf 1892547)) (node (node (lf 1677910035) (lf 16912449543) (lf 1677910035) (lf 1677910035)) (lf 1080961229026328720) (lf 101553310987325458780586000) (lf 1941613)) (node (node (lf 6241394717) (lf 128655075131446) (lf 6241394717) (lf 6241394717)) (lf 499741) (lf 6510288969) (lf 679987)) (node (lf 1368227) (lf 1613893) (lf 139103053717661) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 8412634141899923931268) (lf 8523604047)) (node (node (lf 1433735) (lf 14228168788) (lf 1433735) (lf 1433735)) (lf 7315267629) (lf 7315497035) (lf 1062977070777794724)) (node (node (lf 396330512580509704) (lf 15301640209) (lf 396330512580509704) (lf 396330512580509704)) (lf 34088551858214) (lf 679955) (lf 132507057873101)) (node (node (lf 6375612447) (lf 131954818023496) (lf 6375612447) (lf 6375612447)) (lf 8523341871) (lf 122610379350171) (lf 8523595838))) (node (node (node (lf 1351813) (lf 3260741) (lf 1351813) (lf 1351813)) (lf 8486322024707295297670) (lf 48933166964805) (lf 53332689952801)) (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 8707854109071898132676) (lf 7047028777)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 990910679573102740) (lf 69826572574827)) (node (node (lf 14966841503) (lf 138553095848026) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 68725718605901) (lf 3162371))) (node (node (node (lf 110512261243017) (lf 3244381) (lf 110512261243017) (lf 110512261243017)) (lf 128104447385737) (lf 119311039013061) (lf 141302345375905)) (node (node (lf 1946361877) (lf 14630469639) (lf 1946361877) (lf 1946361877)) (lf 1450033) (lf 14966972615) (lf 1925227)) (node (node (lf 837756402579759250) (lf 15436415016) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466155389082) (lf 729173) (lf 508967238012370992)) (node (node (lf 1008894837687255184) (lf 17047535742) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4765294659) (lf 123709890977949) (lf 3195149))) (node (node (node (lf 1417349) (lf 1106053) (lf 1417349) (lf 1417349)) (lf 96218878664867) (lf 58829979607107) (lf 1053968771944300706)) (node (node (lf 2080563219) (lf 10200743953) (lf 2080563219) (lf 2080563219)) (lf 417827) (lf 132505178595529) (lf 62129722712109)) (node (node (lf 3394471143134332141588) (lf 109963645616186) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 8389107757) (lf 123709622493337) (lf 8389492828)) (node (lf 55528088969251) (lf 55530505150531) (lf 9298167940976408625308) (lf 3162391)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (lf 96218610196643) (lf 1630279) (lf 123710025195679)) (node (node (lf 1695919) (lf 15033475168) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 6241755205) (lf 15503777959)) (node (node (lf 101715094462613) (lf 15704342545) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091735) (lf 51132995624981) (lf 139104127639725)) (node (node (lf 4228112407) (lf 123159530176596) (lf 4228112407) (lf 4228112407)) (lf 69823216705591) (lf 122060556427418) (lf 17181958334))) (node (node (node (lf 188423) (lf 3227975) (lf 188423) (lf 188423)) (lf 26940786647049) (lf 48933703852041) (lf 436900847076114464)) (node (node (lf 1812127763) (lf 10200743943) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 7449747535) (lf 132506789404873)) (node (node (lf 50031738724379) (lf 15436283928) (lf 50031738724379) (lf 50031738724379)) (lf 279256166205636650) (lf 990910679573102740) (lf 69826572574767)) (node (node (lf 53328528793625) (lf 128657893703776) (lf 53328528793625) (lf 53328528793625)) (lf 1144019321196232862) (lf 53332555767837) (lf 3227907))) (node (node (node (lf 237585) (lf 3309933) (lf 237585) (lf 237585)) (lf 8560118009301034123428) (lf 119310502109321) (lf 9445746397716005126304)) (node (node (lf 83418980732527781374738436) (lf 15301640199) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703085) (lf 62127843434573) (lf 495455339819909162)) (node (node (lf 981886983952621714) (lf 139649252048936) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094124061) (lf 6510288921) (lf 141303419314385)) (node (node (lf 3422855203) (lf 138554572243056) (lf 3422855203) (lf 3422855203)) (lf 5570617411) (lf 139103053766861) (lf 3326221))) (node (node (node (lf 1679533) (lf 1187973) (lf 1679533) (lf 1679533)) (lf 129205167038635) (lf 129206509478091) (lf 59930162274341)) (node (node (lf 87421443301523) (lf 12214255633) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 132506252353741) (lf 68726792478797)) (node (node (lf 14832345243) (lf 125356808634426) (lf 14832345243) (lf 14832345243)) (lf 103916332482716) (lf 123159866671256) (lf 141304224653533)) (node (lf 55528357437477) (lf 55531042054213) (lf 69825498701915) (lf 3326231)))) (node (node (node (node (lf 873787397950718084) (lf 3178801) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 12027628456416746422278) (lf 140202699612319)) (node (node (lf 270353) (lf 1884293) (lf 270353) (lf 270353)) (lf 11879686309) (lf 13758980293) (lf 62129454227529)) (node (node (lf 88520954912905) (lf 16912449553) (lf 88520954912905) (lf 88520954912905)) (lf 104465954168982) (lf 414379549934632980) (lf 139104396091597)) (node (node (lf 10805829783) (lf 131955623329876) (lf 10805829783) (lf 10805829783)) (lf 69823216672799) (lf 1810525) (lf 141304359002353))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (lf 468396903785332744) (lf 3837319128084159971336) (lf 141302345490653)) (node (node (lf 10134659219) (lf 12214255623) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 6375989319) (lf 132506789388457)) (node (node (lf 102815008792731) (lf 139648178307096) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559979) (lf 51682952757318) (lf 13503584176538449985582)) (node (node (lf 6509830173) (lf 15436906596) (lf 6509830173) (lf 6509830173)) (lf 4228358177) (lf 68725718556701) (lf 3318163))) (node (node (node (lf 368669) (lf 3309935) (lf 368669) (lf 368669)) (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 1925349)) (node (node (lf 702645114753925252) (lf 15704342535) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030849709) (lf 53331750395977) (lf 15906726059)) (node (node (lf 4093878299) (lf 119858981978166) (lf 4093878299) (lf 4093878299)) (lf 8389107771) (lf 6510288981) (lf 1085497268139327664)) (node (lf 11208532131) (lf 1614019) (lf 123709890928797) (lf 3260687))) (node (node (node (lf 647185) (lf 11275378728) (lf 647185) (lf 647185)) (lf 837765199746654370) (lf 129207314800843) (lf 59380406452260)) (node (node (lf 711652314142883974) (lf 13422362641) (lf 711652314142883974) (lf 711652314142883974)) (lf 3422855189) (lf 8855446076609906966672) (lf 62129722662957)) (node (node (lf 12684861589) (lf 138550948364346) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 51133398278171) (lf 140754468831420)) (node (lf 95119098552483) (lf 117111478853827) (lf 6510338079) (lf 3277083))))) (node (node (node (node (node (lf 548883) (lf 3178789) (lf 548883) (lf 548883)) (lf 1026915284114751620) (lf 125908377215173) (lf 6376087583)) (node (node (lf 1433745) (lf 13422362629) (lf 1433745) (lf 1433745)) (lf 3288703019) (lf 1679437) (lf 15906676933)) (node (node (lf 18143619768329) (lf 14630920282) (lf 18143619768329) (lf 18143619768329)) (lf 4026826772) (lf 5704933395) (lf 110016382146554406048989228)) (node (node (lf 2214846491) (lf 125357748158536) (lf 2214846491) (lf 2214846491)) (lf 4228309039) (lf 414381199000682522) (lf 69826438225983))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (lf 6715398561535624495238) (lf 1035941177349128326) (lf 1144036915530023070)) (node (node (lf 1450129) (lf 16912449541) (lf 1450129) (lf 1450129)) (lf 15906349229) (lf 14832738501) (lf 7584161865)) (node (node (lf 7969714099905612644488) (lf 100065759117336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416630952) (lf 119311307415701) (lf 9298240007368016167084)) (node (node (lf 14966579355) (lf 15436824666) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 51133398294605) (lf 141304291885280))) (node (node (node (lf 79790579942186610048679940) (lf 3342673) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160359) (lf 110514274869385) (lf 123709890961569)) (node (node (lf 1677893651) (lf 13422878792) (lf 1677893651) (lf 1677893651)) (lf 12819226795) (lf 14966989007) (lf 1049465172316979368)) (node (node (lf 120407194820755) (lf 119858042454056) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637210) (lf 1777753) (lf 508967238281003088)) (node (node (lf 725166411895472272) (lf 15705358442) (lf 725166411895472272) (lf 725166411895472272)) (lf 4161142816) (lf 123709890978005) (lf 3227913))) (node (node (node (lf 1417361) (lf 57349) (lf 1417361) (lf 1417361)) (lf 58827831861283) (lf 58829979623499) (lf 1892515)) (node (node (lf 30238650343447) (lf 16912539772) (lf 30238650343447) (lf 30238650343447)) (lf 1080961228892078224) (lf 101553901283135817486237712) (lf 62129722712165)) (node (node (lf 4093878293) (lf 131953610063926) (lf 4093878293) (lf 4093878293)) (lf 1024061) (lf 6510288921) (lf 671794)) (node (lf 1400995) (lf 46734143692867) (lf 8265136760400524181660) (lf 3227925)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (lf 30239724199971) (lf 8412670170696942895236) (lf 8523603999)) (node (node (lf 1695879) (lf 14630469637) (lf 1695879) (lf 1695879)) (lf 4094009381) (lf 5436448837) (lf 15638257863)) (node (node (lf 396334361072549896) (lf 15302008932) (lf 396334361072549896) (lf 396334361072549896)) (lf 34088551858198) (lf 6107586627) (lf 132507057873069)) (node (node (lf 2080595991) (lf 138551887888456) (lf 2080595991) (lf 2080595991)) (lf 8523341855) (lf 121510733373595) (lf 69826371108926))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (lf 1384489) (lf 40136939708425) (lf 53332555735073)) (node (node (lf 1812111379) (lf 1187847) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 1695823) (lf 132506789404901)) (node (node (lf 7969822190145161560200) (lf 119856968712216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487963) (lf 120960776315028) (lf 62129856929871)) (node (node (lf 8191210140627843104918) (lf 139652607492186) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 860289795624386718) (lf 68725718605853) (lf 3187075))) (node (node (node (lf 6198790635083801870468) (lf 3277149) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128105521225897) (lf 128107132035269) (lf 9445746397716005191888)) (node (node (lf 46731190542357) (lf 14630838362) (lf 46731190542357) (lf 46731190542357)) (lf 3288719401) (lf 999913480378728646) (lf 61030211084363)) (node (node (lf 981871590655615122) (lf 128654135607336) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 5973385241) (lf 508966138500743216)) (node (node (lf 1335331) (lf 131957099724906) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 121510733455565) (lf 3244301))) (node (node (node (lf 1679493) (lf 139269) (lf 1679493) (lf 1679493)) (lf 102816082665643) (lf 12175256455500821782594) (lf 1876069)) (node (node (lf 3691175955) (lf 10201735192) (lf 3691175955) (lf 3691175955)) (lf 417811) (lf 132506252353743) (lf 68726792478821)) (node (node (lf 10805813403) (lf 116560715481146) (lf 10805813403) (lf 10805813403)) (lf 8389107741) (lf 119311307448473) (lf 8389492796)) (node (lf 3020202019) (lf 55531042021443) (lf 1826911) (lf 3211543)))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (lf 100616656707747) (lf 4899528771) (lf 140202833862863)) (node (node (lf 927837191354318982) (lf 15301640197) (lf 927837191354318982) (lf 927837191354318982)) (lf 11611234469) (lf 7315497029) (lf 127558852591782)) (node (node (lf 119307280507029) (lf 15704662122) (lf 119307280507029) (lf 119307280507029)) (lf 101717107859607) (lf 46734814781461) (lf 139104396091621)) (node (node (lf 6375858207) (lf 125358553464916) (lf 6375858207) (lf 6375858207)) (lf 69823216705583) (lf 999920078253801626) (lf 140754602934462))) (node (node (node (lf 319495) (lf 3342663) (lf 319495) (lf 319495)) (lf 57727649128485) (lf 3837319128084159971396) (lf 436900846807679008)) (node (node (lf 3422740499) (lf 10201653272) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 5302214727) (lf 132506789404841)) (node (node (lf 50031738740763) (lf 128653061865496) (lf 50031738740763) (lf 50031738740763)) (lf 279256166205636634) (lf 6376071191) (lf 69826438324303)) (node (node (lf 6509830175) (lf 131956428636256) (lf 6509830175) (lf 6509830175)) (lf 1144019320927797406) (lf 68725987057741) (lf 3252619))) (node (node (node (lf 368657) (lf 3342701) (lf 368657) (lf 368657)) (lf 8560081976655523119240) (lf 128106595131529) (lf 9445746397715736690848)) (node (node (lf 117108257235091) (lf 15301927012) (lf 117108257235091) (lf 117108257235091)) (lf 7583703081) (lf 53331750412361) (lf 59380809154602)) (node (node (lf 1286173) (lf 102266795671606) (lf 1286173) (lf 1286173)) (lf 8389107771) (lf 729161) (lf 141303419314353)) (node (node (lf 2886000675) (lf 139654083887216) (lf 2886000675) (lf 2886000675)) (lf 369335856072785987) (lf 139103053766813) (lf 3162383))) (node (node (node (lf 918828892453732484) (lf 10200743941) (lf 918828892453732484) (lf 918828892453732484)) (lf 102816082649251) (lf 120410282221763) (lf 59380608049220)) (node (node (lf 100615582834835) (lf 12215001142) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 132506252353737) (lf 68726792478765)) (node (node (lf 10805813397) (lf 15436562490) (lf 10805813397) (lf 10805813397)) (lf 138551150198956) (lf 123159866572952) (lf 141304224653501)) (node (lf 6778331173) (lf 55531042086981) (lf 53332690034719) (lf 3162395)))) (node (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 127007083520195) (lf 1144037465621479630)) (node (node (lf 401425) (lf 15704342533) (lf 401425) (lf 401425)) (lf 12685025453) (lf 14832738507) (lf 62129454227497)) (node (node (lf 101715631349909) (lf 16912621692) (lf 101715631349909) (lf 101715631349909)) (lf 101167352037526) (lf 396363501956268052) (lf 139104396091565)) (node (node (lf 12819112095) (lf 138552693194836) (lf 12819112095) (lf 12819112095)) (lf 96114251522628260181950494) (lf 53332555817045) (lf 141304359002337))) (node (node (node (lf 1368199) (lf 3293515) (lf 1368199) (lf 1368199)) (lf 468400752277372936) (lf 3837319128084159954952) (lf 123710025179345)) (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 7449731143) (lf 128108474212521)) (node (node (lf 102814874558611) (lf 100066832859176) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 51682952757270) (lf 1974385)) (node (node (lf 6509830169) (lf 128658162139236) (lf 6509830169) (lf 6509830169)) (lf 4228259873) (lf 105180088500219139439820828) (lf 3326211))) (node (node (node (lf 630813) (lf 3342703) (lf 630813) (lf 630813)) (lf 1400875) (lf 8560262138234951729288) (lf 1876163)) (node (node (lf 954848892909928580) (lf 15704580202) (lf 954848892909928580) (lf 954848892909928580)) (lf 132503030849705) (lf 62127843418185) (lf 130307900137643)) (node (node (lf 6241361947) (lf 123157516910646) (lf 6241361947) (lf 6241361947)) (lf 68723570860077) (lf 53332287332377) (lf 1153054011597390000)) (node (lf 11476967587) (lf 13624729795) (lf 139103322218701) (lf 3293455))) (node (node (node (lf 385055) (lf 12214255621) (lf 385055) (lf 385055)) (lf 1053937981860438178) (lf 129207314768067) (lf 486445941139210276)) (node (node (lf 819742003801809030) (lf 13422960712) (lf 819742003801809030) (lf 819742003801809030)) (lf 4093943829) (lf 8855446076609906933904) (lf 68727060930637)) (node (node (lf 14832345237) (lf 139650460008506) (lf 14832345237) (lf 14832345237)) (lf 4228341815) (lf 52232909905947) (lf 140754468700348)) (node (lf 125905692565667) (lf 117111747289283) (lf 69825498701903) (lf 3178785))))))
set_option maxRecDepth 524288 in
private def p2308517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc0f488af10e2029c05180990e8a08240e882570d7223fc1f983e909c61d3c3a3828b05661cbc108880d101e20443d787b30f6e1f2c3d887db00c6002404181bd01de04cc2fe838903311d1633a85470ce62bdc07588ef01de03c448588af10e20264174830d06fa07c40fc838b070e248c57d8b03077e1d143a384e309b623fc041856f0fb2240c3d983ef14251d163a28a810f352c0e3a4874f07921cbc2478b01837a282e505808295f70df41a78367077a247c3c1879b0b3a17bc31949fd882a15023dec5470ce619d4489822f15f61ae447f8ad507e60fa4481856d11de03ac57b80eb115e21c404c81d10f7a1504215842f0e9e1d1c086810f05160acc0b0821100c627f440647bd915e21c43b2850d061e002415c87bb04221ef44094afb87ca07a42a380a9014e028c12b820915f52bfe0f4891307ca151c05480a701461adc12b8209043e23dc57f890b15f72bec1fa88ff0ae2117447784150a0203ac2a04aff8cde2b9454c892295cb02a4053806900ce2b94395875c95fb0a3c14583c895f7240c2b688ef15f303ac57bc2e906212bd6075831095e70ba41874af1819a0c0a577c0d114b52bb60df863695d70d441e24ae985d60d441804ae78bf61e22572c0a9014e1e743b04ae38dce2b52570c21f06452b7e3e580628ec702a405386990d361d8a56ecad511fd2b6e1758ad98a021d9a566c5ef0bea2b3256bc5b30ed92b563508ab295a71b943ae4ad18d362b3e3ae891a959b164c4834acb86fa0d12564c16b00c61f2c3d781f105f21eb43b3850d00112b1e37789f0940f1ebc5034ac58dde1db2561c5011583034428e47638ec6246a55fc69b12352af6372876c95770d9c3b84ab98d5e244a55bc0d106052ad6374876c95670fd433b4ab181061cec3ef885310b920e6431883886f30f6c24e841086ef0de40388376955f1dfc3be85e50e392ab610f825a8903288c240440b894e102a555c4a708212a4e5498aab12861a7c4c34aab8d561a744a54a9395262702554c89d0cb6226254ac04502212a4e4c686a512a1283e4c486a5129914de2eb8a0e847314dc43d8239004e00940118a9511460c1c1a78367114e1df43728717152514de529887f10de21dc192853694a3294c43f464d85be1d8211cc2390c9a21ec5568aaa8c9b08e4529887f0a6f038c18f821f113508e629b8a5310fe21bc43b802500460084192887b152a228c18283070eca0d9c45387a30f3a224c45585fb14d21e2429e8195071a0eec25f82388a6f21bc43b80e310e221a400f85470a9a154c2ab888b1126221c29b804d155204b409581770386193406b889b0d72118c23083d90806108400e8077012e086416d825a8a6f14dc43d8a51155b1a8c44d865b112d29460718025004600841828a4b047a0ba4441820910fe0c8c1be83a514a12aae071802500460084182823d05d2082418f887e955321bc43b802500460c9451a887e954f0e545344aa5913e1bbc44b4aa391162a862a68a5e953f0e2c3c54a95804a00843548a94953b082418f4a9b8dca1d2a54cc5fb152f0e2c3c64a9585ae0902549c67d112d2a46525888295071814433c3850f1908e6433823890df1564541886f11552a3e1a7830690df00940118021022206fc449830714960d3c1b38883114e1e7c4374a838ab200940118021022206fc449830714960d3c1de836711061e2c453886f0f46228c396889b0cc6227a53cc4b314f11f8601380210d4e2a0a3e0c0830f821f82546c35d066d2a2e271863690df21c40138025003e21bc3be877f02ea1b9425580770cfa1c8c44b4a898a1217c42c14a878296166a542c7650a3d2a0e271843e950317bc31b4a7782960d3238cc71900ed1c7638e8a7694ff0e941a34a7d8592025a53dc5ff0c6e29e625a878894ef1c7c03b4a75880614aa539c2f106191fde43187f694e317bc3c64a6f8f1a13043c54a6d810604ec3ec8a6b90ca1fe2534c5fb0f19299e1be878c94cb14f425f878894c71ccc3c44a618c0a1e3252fc0270046296a437c871003e21ba52ec40900ed296e280851e94b30d5c3b84a578e4601da52ac5ef0f1128ee01380231475294e0128023146929463c688aa949f00940118306949b171c2ca4a4b85d6292601280230609291e01380250cf528962d1877090df1dfc1a5877d0bc212ac512486790de0004433808304261f6c522c8611021290e20384629483105429e4a3f804a0084120483590c220d251ec7a30ef528ee281851e9473009c010843b096210fa40cc7fd10b6206251bc2eb06ba0c0251ac2e9060928ce1fa867a94631bfc3808062945f140c3b34a23893e288a516c6e70da528ae37786d09453199c00e4a278942289614d8076944712843bd4a2184de0d2250fc79d0f2528763738676943706041a34a198296165250bc0eb061d2856065830294271ec40044a11819614724ffc00903f227fa507c5d500ed28361b989f894171f64504c0630f661f32503c7ad00112816334866b0039280e0698a01801227fe03187ad13fb218c3e549fb8d3619e24fcc7150e2601da4fbc47d13eb186c2c949f38df227c61b3876e93df133431249ed87ea26124f5c00901061ec443287d893d31f6404149e7818a030a4f2c2f10ecd278e2a389db0a56101c4f0c5530aae26124efc9bd0d3627224eec5531361276e2a685531329) (ReplayFast.packedGroup 6 0x22bc04c859d0a1217c42a98b8b0d6e23cc3c485810b0618cc3c6853f097602d40c78159057a020c3ec88650ff207dc574813897172d241984b838152028c459808908c2118c1fe842696e302a40538ad2866318ec054815d014a019403485e90cae241c48f8a41121e16745ac891b0f42248c3b8834f06612d1e022823c9483290459e4ab986fa0e145a34a419482246c55c8b48948329043bc89070b3a2dc447f8b831713248c198c6050a120cc25c1c15d120e18ec05480a5014601940348b811216179c203845b082a2dfe28485f10aa614f25b8c15d120e18ec2ce8b830e7e29043bc89070b3a248c5b8890b0bb6240c281860506631d9c2c1878d02620df41988b4696e318a43d44a4182ba241c31d80a9014a0194034859d0cae242c2f38b7112362dfc5218a4111fd290e05480a314852dc605480a716e12dfe48986b111fe02a405286571216290652089230bea2d52520c0a9014a195c48580a30a1217c42a98b7f11fe101c520845a970f138c21b4b858ac2146a5c1c0a501522e0448585f116fd2e063cf865696ef17d43c44b75870a1e2a5aec2eb060528c648b86e7026619e23edc7db01050576483815d0c0a2ddc491415d96ea241c28486450a8e22bc04c88710b3a2ddc49185830f121e3429e853f057a12fc0ca80b501061f6443287f90f9a2e0448185db123e2d743b68771123605745184b81962a056c09c83310ecd2dde5ba86450c761e4a5bac9070c760194034859d1216179c2f48b770ade23fc2f88b7512462dfe5aa8b7d943e246a5bac10316ea16742a385090be229a40ca8789057a22bc04c85810b0614f425b80b501061f7442d87f3152e03ca5bdc717162d2de605480a70d321d825bbc8ef1216151c2ce8b338be22cca5bac5f50a8e2dce284853e96e31c5c3af4b6f872a1e325b6c5090be214fa5b5c4e30c712da600c814b16352d9e2ce876c96cb1be433b4b6383d219e25abcb57024d2d862ce8aba8c7718ec59ec59d16792d7e36088f28c7718ec04480850ba2176c3104b5d8152029c3b686e50ebd2cb605480a30d321a845964b5b921e2d6637c876c96af14a422d4b5589c615943184b5385d20c025a8c37d0f292d3e1de8632969b159c5994b4b83ee19ea5a4c0a9014e1d843ba875c968f0d1c47d4b458dca19da5a1c0d106092d060fb8300967f158c5604b3d9576247a59bc351066d18ee04280890c7618842c685ef0b3a2cda59dc2e90ecd2ce600b80190cd92cde481890b0a92140429f8b1501c603140618b27922628a645988750cca28a231dc9030b3a0294051863b164e153458a8b35818a049c06888ee966706fc3194b3183ee0c1a597c2d7047d2c9e07189030a0217bc5934b2d88c623fa595c54d1653140429f4ac38a9e2b0a593c54d0a7d2c96075853e96430b5c3a44b1d87ea146a58cc5010a352c3e396878895a3105422e47cb8ba2164a0eec6e70cf1038648b813301c223bc58c890303ba242c2b888ff0f5f1a8451941dd8c52245c09980e111de2c642b98429122e04cc07088ef16320314568891f024619bc2a380a70146019c43a87af0d321a8c58788f304b6077410347af92061404457887101322c5428f86790f7a16742da83ef0dca1bcc373806312361f2c58987af124620c42fd87890a7a1cdc20e4b19818a2b4448f856f0a4a23fc35086790dca0c1c56ec34f0f052b463778ad1120615bc47f86a10cf12b4656b890b0ae22b72070c133163203845684b11836a18da568c06900ce19bc39586790152029c34c8ad081c32c640998b1d01c21e744fd891a81c3040c588806510ea1dfc29280e0963f0bc456c4b1d963e2c445908b1d0efe01a40328b24963b2c4458f8b1d16432c844838b238b961dfa590c0a9014a02240428579164214943138654964315e406285470152029404480851206140c31386550b3a147258fc92316322c4406281330cde151c5908907163e242c2fa8b22964b14942f34b23837e1e3454b867902160df447b86a301c6244c57088f2963f01a40338645163d2c86588866f00d2019c58e85cb163f1e8c3948782963b2c6408181330152028c044808500d219e433e86990d420f9448988ff08ba15d4312841f0a4a120c2c94b199622040c48b86e50dde1b9c48f891b16321e8c3c185250ae92c6e241859a96332c4437289170dde1df448f4b178f3a1df258ac5010a392c4e3ce877a96230d3c0628133060d2c3e05380a30d321a8c12e88f2961b138c3a34b0b89c61d3a099c13303ee23ca584c3f30ced2c1e2858a06960b17bc2c94b0381d6284a57fc6e50b3a1e0a57dc6ef0edd2b962da8a818a0a141c5004a1386fe0c3a3dec6f1085f0fdc33b4133922607a448b80a70146021c0338133085e095c1048219043e09fc48b866f085e1eb448d8ae5124623dc05480a7010e02140348067076e0e2c18682f111f61d743b0872b0eee0d123d6c6e70d3619da217c6990d6e19dc373891a8267244c0f489170cde151c4578871014e028c04c806900ce2bfc48d8729026623dc10f825704a61ae419288ff11de0fcc1f481f103f21ef440880630f961ebc3d680090a1a031c2a0842f021920460dc80cd02151ef645788710132038c07280090f5a1ebc3e5806303720d941e287b786fa0c8a3d9c009101e1d1643287b08ce706fc1e441338f7a242c33986751226)) (q (ReplayFast.packedGroup 6 0x103429548bf917e1db2467c2eb1681232e1bf83c291870a5c10148bf92e6168c4b848bb8d3628c200ec8a5003922de44688c29167220445f48a9915222ea458c895116d224645688b290eb22844584869911221a2432c87910c9218e44e886290c32264430485b90fa216a429c88510a5212e448884a812f21d404b483f90ea20fa41dc873107500ee014803a806321ac0184827803e209a463c02d17a921b615f8c1880a700a4029404f8052013a028c02900a1012604d8048808f026c023404b8136012a024c0330091011e0198046809700cc025409790da025a00ac015012d004e00980968023004404b401d91c60072461c8cb003922fe45f801c9177239c00e48b791a60072459c8eb003922c646f801c90d3231c00e4865916e0072431c8db0039218646b801c90b722ec00e485391860072425c8cf003920fe459801c907722c400e408d811a0072045c08b00390106020801c807f00fc00e403b80760072018c0310039209e434801c811f023c00e403d807a0072031c82700c5002641380088feb209c3fa47eb904e1faa041c85301051eee42987ba905b214c41f47d190b61f423dfc85b0f7d1ee642d87b8902f216c41647c990b61f223dac8610f69202e430880a8fe321843f847e790c21f9a3e3c8610f8d2056432884a901b219441d480990ca205a3f6c86510111f9643287e48fbf218c40a47dd90c620323eac8630fd9020e3ef80828fa31f7404140638faa018a3e7c7cf00c51efe3e8806280131efc00447bb8f7600223dcc7b900111ed63da8008975b01045d64b798f3a2de23f0c5650fc10b6604f82d8838302740e040d5804603520fdc02503f503ce01a80f2842300dc1084213806e084a20ec03908390fe601383f887f7009c1fd44e581421392024c0210091011e010804689d3028427444e78142139a025c02100952f5614b8bd49833029c60c440b805e102a555c02f155513fe05484fe884f010421344238082108a212c0410849103e017840e80a700ec02944f9815213e227ec0a909f913ee05484fa81bb00ac06e40df8056037a171c0a705c50b9e05382e6838f02940e341cb814a072a027c03b009d073605281cc80a300ec02840fd807a03f207fc03d01fd089e01f8226820300f408042e5814e0b920e4c0a5039108ae01f822a845b00fc1164229807e08a2208c02f08211036017840c882700bc2094207805a081a102c02d0409080e016820297a700ac5e94b95893a2e521bcc02f06f127f62ac80eb06260c3c104876513fa1a5a60dc5591649306614a82e4982f06fc1e24c15830217b4609c07506f53046396878a981f11f42c94c0d94d22652605c47d099d30262fd8b0e980f01340974bf58c0a1e223ecc25f0da51f365fc873701061f6443287cd17ea1bdc37a8062980b069c1a34c038e1a1c3c03b4c0184ea0d125ffc1690ee11f5e3eb808297fb0a6c13f4bfb887a10fc1e683fa97f316e45fbc36f0ee12fd63b7876d06de0db42db806297e70af415d830c97e318043c64bef819a0dbc1814bed82d20c0a3e9c06310a61f4a5f5c60517d3142429e4be78dd21dba5f2c5a313252f8e166825c8e8b1d1400443d587aa1d9a5f0c5a315692f7e03183f90f9e20ae430882a97bb0ac4157830c97b70d3c1a24bd9869e03141814bd78dce266a5eac1df040d2f4e05f817101bd2f460f18344979f01342314bcd8a7e2f2e2f7879a97930b141a64bc789e219425e2c3e50cf52f0e2ce8ab497831be43b74bbf8b461db2393c50913251c6638d87188e4b1c9403a8726977b020c3eb881c9063218c4184bbb843e0c6a5dcc69f1641088e1118322976f01cc03887288767164c1538173144601da1d8c3b301220ec25dac0eb0a852ece2dc877102c618ca1cec39d1763183c3c64baf929226dc4dd897305ae0e141e14bad884613143ae4bab8bca178c03b4ba98bbe178403b4ba78bf218dc5d2c4b10a792e8e039807506e92e862a48b18973f0d5c4bc4b9d85e22e6e1bf830c94fb00fc53e4b99874e1e5258ec55b0a062c725cbc2eb05d2255a3ebc8630fad2e561ed8482971f00ac0be871c96af00ac017853296931eac3c94b3d8f622cf242cc86310b11ec648787b10d321a6c5a4891a8f6318ec0ae85cb1216244c2e889030a02276c05480a30b3a146c3d883e507ea23bc2ba88ff08b6118c20a86b90d6a14742a0853d11e6246c08285fb12461e6c1be8b5696fb2df449147b1922605742e889030a02172c4ed890b01520294051859d0a360f941fb83f507de23fc28e80c50f6217ec4918b9508b6049c20a8b8e8f6323fc48988af0152028c04c88710a7a14fc3188633082a02b4258816108ba107435c883311e621943e687b100c600240f9836305da0c025cac63b143e246c3318a309727020c07987dd10b61fca5c8c2eb06012e3e0718540971b0e941914b8b85d2285a5c4c2d70e9d2e06370859a96af0b5c1e345eb810e019c43a88b30bd52cce00c80c116352816370834c8ff31cb44898663122d17ae0f38a0504fd179e1fa843686630df43c5415d8c7602a4052806500d21674483815d0662179c2f5865717021de45c4433182ba241c05480a50146167419885db12161fe448d85090be2154c5aa8b3311fe23bc29e853f082a038c5ab4a4183ee0c123fcc3310bb6242c31d8913143e248c4838a41121e) (ReplayFast.packedGroup 6 0x317e6848c5f10ce31142f789b90ba21654690c13105d60e1459b4d1f8a16105c1eb4d1d89be1bac3a34d1b880e15da245c58309161622685c7371a1534660d385989a2f1f444024d158c6e12443194ce98d5a01146744d13892a18c2688c0e30219343e0b880bf01b9316e01c803318b62312686c5d116ae14ac29785950b2603140b880bf029a0f6c24e8303012602141a7848313f21e0a1adc2eb06b5342e0fb86a318c5342662f8867188a265448488d10af232b41c2878b14de0d44536c2eb06060cdc19a80cb032629b25f6c7110f050d6e1ad8bec9a0f12645044d0583d60c12578c2eb06b62bc267fc0a1013a18e267bc4d7083210f2674ca79097e10f266ec0d9030533562498a0a986b126c27c4baf87e210fa45fcbaf19aa22fc61a8a5897cb16cc5f248bf99aa2ebc45f894919ee251a45fccd5175e33741ae82eb0606268c484889311a20cb445f8a59093216bc67f8c8119c9337666a8baf19d233dc447890519b933a667b8905119a223c6744cf78b46296266accd519ee25544dd83d5175d340e0ca818b021d10e626b8419087134060cb85f913d10f5652c8bf90b3a16dc1ae89a1119e2714175892111d222ac63c83030f9e03143f3852f0a66151c1f2840713221ab467f80d519ca01141ea843a99ff02cc3b34cf799aa15e45d78c5f19ee252267eca6b027533ee2df8cf98f7e213a67bc35d1212224c1758a590ede2fb424c85bf10a231e40314cf58026216a679c0af01a9317662e80d499bb0bac1ae8a5917f20cdc3c685b70c02337263dc5b718f533c62a1853d017203ca677c0ad0a1a14fa676c4d70c6d33ae203868c99d329642db8bf9072e0e64175835d172231e466e81eb14121f4c19c89e9103617fc13587cd0f11339e203852a99cb2e4463c8ce383d62802670c50d016a14fa66fc4010a5533761758c7906061efc05787fd0275336e63c8a0899b3062c3194cd78fee2b7a66accd5175d29963068a6499ab0bac1ae8a59060632e628a8766996b16cc52c4c9f8bfe32d21f5c7d707d627a2637c77f0efa1c8c29b43eb95be0fac3a24c4b897e14f25d7cc4b18de26ec4dc889512162ebc4ca85d1193d2ebe4a489bb070a0d4446789b10a262424468832d0f161e344ed8cb90e2e2eba65cc4c106a232e40c683c499a726dc39689b499a332445608ccf8a0a141c3a24ccd83c609f264ac7b5031e1fec09d4c6f992a312c62f8c6f12a9332e1a88c1699930dfc4b54c6f924223a445582eb0af215746568c7906a22ba418181eb019633246378cb102760cda637c55d05d6248447488ab06a20c0c06880cb15d207ac63c8cad06fe0e041c18cbb0bf2140429f853d01e6106c6374cc98ff61ff43da87bf0b620faa663c5fb165133161fa851e9987026c04f8240998304c42ca4cbf85660aec11d4cbb8aba32ea65cc579197132f63eb89e915be32441fb852099771f5c3ed89e915be32441f58a110f6932e665682eb0efa1dec1a7859d066e0cd45368a118a0e28421f5c50507d6146a65bc131066d32d653c8630903304ec40c826a9967270439689be99630d44657c1b7078932b6175835b1937034c1814c959896325464d89d899570054008803e9953011411f4ca78da6123436c4c9b9936254a652ca6b101209ac19c80af0275328e022843e9937247447283850f161e342608601193532561968c5f115a248c4aa89a10ba21dfc3bd83b3069e0a9c46789c50e2232541ba4c638e72318a64dc2eb070a0d4464d4ca183ee19fa64fc3b30bde219a64ec06310a2170a536c2b714d9326e18183370786305c1e280af02b20b3c64cc0d50fce1f6a1d9c77f0ef60ecc2ca4c9793f21df264ac17302fa16642998c9389962e52648c5b50b62282263cc2eb18f1323e18285178a2e19ea646c5050a0e281a560c55f1581322e28887b499131c240318856990f244446c8a0a990b1ab44c34c83837e043a216c42d085618c2640c50f0ecd31fe1a8830298fb168463dc4dd0c6131e61ac8c7783e60c02109c241047e07441094831906220a263ac2d70ce531ce4e784e3131531c656d89a098df1ee43f9454b98de26542a5898498df15242a8898098db135c5054c6b85ae0f0a634c7e301a9312e1758c4b18c226ba633c4071321319635482d71615318e33c89e90de22822630c5090ecd317e1c28a6898bb1f9c3e74c5b89c610f262cc0a1013a18da483c907002a0044009884a9893312409c4c57831202d40ac813898ab0fbc20e4c5390621072628c039096e10740048836989f0bac3b34c4d8b620fdc28d4c4b988a219a624ca6b13d1311e1a888ce988b31142fd8605134531164dd85f1135d310e13886e29883131c2668460987f138426d8a0a987b1134229875c9877218457d8874987325943778960986f069c0a74c359376168c4d74c33938a1a8c4aa44ff898e13fa613c867184d30b66168c3193a61bbc4e24c2f834e0532616c677138930ae070890e98531bbc33b4c27952e255a612c67710c1306660c89cf0dde2702311c0910c49187e31180930c3d308e047808b0c4930860d580fc983f100c22d4c1d83560402029c0a300a5306637486f9137d2f564d885a3134928c62a98559126123ae334866b003922fe45f88e786ba1dba471c5531161237e039814c91b714ec18848c383be230a46bc1f7146d234e23f84790b16))) (q (q (ReplayFast.packedGroup 6 0x2c3cf8b23029e0d1c1a583a704fe38be33188629c5b2204035800b06fa0e2c1a388ad029e1e7c5914e2799aa21e4036806b005600a4007800d001622a41bd83671c56389c0934e2b91020ba4007800d0016038c08081a3061e06a41bf8e29868e214a713ccd510f22204035800f001a002c0d881c3078a0df41bf838b10a622b41a3814f1c4b184c3cd4e2399aa21e4007800d0016144c2b68d5711522d8429a4e19805600a4005812b025e06740804cd591023864005800f001a0ba466a88a91c3a2d5c45b4dcf9b0a1d125abc59d16ad33564408cd5112a38642ce82e91b9e0d3c3bf879f115a38861c58a169b9f0ba4007800d00162adc6e74e199c322b0c4464e1999aa2254007800d001637346e8c5db16ad3356005800d001e33544548dd1169a386445b8e1f9c0a17c44254dd18b3a2d5c70c888c99ab22040df862905d20d9c5f78301182e2bf41c383891ba206fc2b3887310d6007c5a687730c7212cc66a4e1d86ce2ada6e8cdd11129386e2fc8cec9c33220407585551ad706fc6b54d8b86c6362a70bcccf13d138563968a2c9c271bbc6124e1183e62822707c7370fad38363818ca1092a1db2705c0af02713826162827e9a7b0db469e40e781ce0c3a703c6b910c53816017802b1c0717442994d578016003c00688b70ada355a700ca6d19f537fe25d846f879e11ba5e0c35d178137f613c809699b317f466c4dfb81e214fa6fcc69b155137de025810c9beb1a7c6af4cb1870632c25f8c0e316550e661cc8bf09be71ccc306878e9be3153458a4def891e124458c4ded9bd60f140b28161162937ae0b58167162937a60de83650789379e104806d005200b4155820d05ca21f444e86b904ad2b761e186e515b937962f886309bc7034c28e4de186fa1e6a6efc7330bfe1e226eec0eb0381376e1688bf30e91298e3068a62821703ac0854dd981de0c3a6ebc1f906c60c026eac29114150e6e1cd8dd397e61e2a6e8c00f001a002c2ce85b31b9f2d5c45b4dcd957622a26e5c6b710c5372630b8a1e9b8f038c0d88124964b01b4014802d04b2097416082e491970b5c465454f8a02153c5924dc5825e04ac0ce81c89a5b117c69684629b871be400e4dc1942207e40f88dbf81a636f61fb83ef140136ee26585989b7306941d74db7834207226dac1f90cf136ce03980710e5536c61b88373175601dc254877a9b5f050c2cc4dad8bde14f26d5c5011a8b153c6a24da989ee11826d3c3d9084d369627b86589b470a6c1a54da1868e0a641a64d9f833619426cec2d70d521d326cdcd7d0ced35463b7876d06d60da42488d509b3306840e34d97874a0d126cac90b0026004445849ff83e227fa6c9c36d0e0a1dba6c8c2ed0ecd362e01c8a091b15363e1ae83029b1b199433388749b1712f46c4c19713d1361e18782b90621361628584170a81031e0638d8385de0c0a52ec52f0a62060452e4d81809a117a6bfc013002a00f229ac02b005e14d26bec3e50a5535ee050809b087e23f26bcc6090f1135de0fb86a30cf135d628185829ae702f406e4d718f461dfa6b7c5db0b8e26b2144c1d3051209aa6b6c69b129535ae068810a856f0adc4f444df89be1d1a6b4c54d1a61359e1ad8a589acb0a9c1ba4445888a0f642064d638b8e14ba6b0c3df0992108a6afc1f703b9357658789c69a9335244a883850f161cb44a786631299356e42184e4847b00cc01b88d503ee08f26acc0a1013e1d321cbc39719871cd43c54a578e42295a32bccc303ee243231dc63b0cad355e015802f111a176c29a463b814a02a431d86588caf029405486569aab176c3bf4d53807200d42a04d5189ca018c4234d4f87ee1bec6504d4990ce352417588e1114624641c2835115d20c0c19b833514de1e2c0f58193015e056c15b87d113d21d143fe8d4d990204ea6a5c55719e135261c28d2e9a8f0d4455b4d4581a2147a6a1c56b0b8e339a6a0c5b906c21dc269fcbb318f62b7a1afc35f1a7b1c043b74d398dee1dba68fc1bf078d34362958ca587b612742064c9d8bf62d521eacd0f0a65032662f8955019226ec65a83d498e31f1c3e740c998be032463848bf8a02268211bc4e1092e1d1a064cc5f12aa276445f8351119e271411b8c9d127a17bc1a882eb0606031457481eb18f21c5c289892111d222ac4dd832d188a15e42e88d0d0b26165429987830ade1194098817307ca264419b8ca5070203246808d1f0e89329609885fd065a0cdc1c08d010fca329406a86cd01562e54049814c993b0d441758303018a0cb408185ef188a174464e8d0c846f317c4dd895513b208dc69c89af1a770bac6304d3986a20bac2e8893d119e271428988e9115626ec4f18ae9060607ac0628cef1a6e15bc4c88c6701aa1f8c5038cdb882e34d2633c1bd02d218ca11bc351119e271449088e911560bac2b38b4d037e31e4574830315e218dc1e28673018a031c2488381070608dc6338ce519b6143c5d389e89a37031429948bf8f5222fa64ecd1b0a65319e2ce8513124222ac64e8495092214cc6518c669a6f17442974d358a1614f2169c2d30e021d2261fc0a1187d34ce0718b289a63140429e4cdb95e2336a697c35118d534b626284fc9a5730bc2cc4d29869e0c0a693c4c90905346668c85929a4b1f9c06a4c5f917e317c3b487a69a471f7c1354d098aa2138c5aa81650c6d) (ReplayFast.packedGroup 6 0x22344408895001e0034005855305d221f46e7838717ba0c341e182091bce0d9c44e88a91c5217bc50f4dcf90fa2204174806f112a003c006800b0aa608cc4468c9b0ae6191c3e4885300da00a40168dcf061e0c3407782091c36387c0e88301113a0d3c1b386b91152095c71485ef143e21b417283a7068938a635c8e278a02388e29e84150d2d387e280855310e621ac00f8cbb0bf214f43d9c41b0f66084270dc3630602381e14583c29b9f01bc1198573112a003c006800b0aa62234280837d177a14f420a8863112a00bc014800f001a002c35c845d09a218c42cf884b0f36187430d8097179b087434b4bbd86fa2f2a591c88105d201bc44a85530a02191c439886b1652150468085f90fb620d440b8b19079a107240bc873003e18ac648836308732bf418043fb8aa621cc00f83031b9e2c52119c88100de22542a9864719aa21e4174887310d615bc4448233070e2f341fd80050a1a03bc188853f0bf22c8c3ed43fb8a26154c439886b177a1f1468089e9008e135c20c8e1b19ee10e4318853d1c3e1a8424a850b0fd2205c1fd4bbd8a2621cc43587e51c3e386c5de8e069c3f06f41de80d50605381e3f2851310e6003c006801f00162dac06a830306ce0d8c4548a091c0a137442585f10c6d2dae02e836506060f240b48b6b05b12f364408233070e01bc44a85530c8e335443c887310d600ac014822f064e2f3468089e90832386c6e38542979b08bc193800b001e00343e4885304660df4289888100de22542a98cd510f20ba4036806b005600a43f28bcd01c6381c09283650392066c181834718ce384670f837a979b08cc1be888100de22542a982e910d6007c1888d8504161d142868bcc9c0f2204037800b001e00343e4885319aa21e4174806b005600a407180ef024a03540e4819b06060d3c1a34233910201bc44a8cd510f20ba4035802b00520c3c0718de9046608bc1938125172306c40e4819f03363842119c88105d201bc44a8553061e03bc18685130c8e21cc435800f001a007c005823306ce0d8c4548e05109614242f88c7d0a7a28243e78419082e27a410787b484672204174806f112a154c18780ef061a191c66a887310d60c0c11983c28f932204037889519aa21e4174887310d6003c006800b06fe0d4470388b71c46151c2b78889078a06f40db8b91060629cc18783c3015a08c4119c23317ba03543f187e90fae1f240238cf69c0f381c711c06d00d60cb41ba835111020dfc66a8879005600a47134e0791020d445c8837f14e6082403785130052003c006800b005a15cc1e182cd046221f470382569c232204007800d00160f14575834f1c5137e62fa8a969ba72d844544dcf86c6324268bc2e91425338e13c834c98e331c40234add8b662aea554c279074e0d32401c5a9157519161b383c283df09fc1a5406f9c462234440862919aa21e4174806f0ae2222432288ad1552326c32381ef070e2f741e381c11002200c3e38adc8c8f0ba41c480f1061d07be44082e91c462234007800d0016153466a887900de15c45548c9b11121404439886b005600a40f787c513d2106429e85410966038c0778437087a0fc41f38047045e0c9c092864b0c8e338c180834f06ce1dfc4544ce390e621ac00f81f319c507be44082e91c4622342a68cd510f201bc2b88645115a2aa464d88890a0221cc435801f15ba1f0c3e387d7083214f42a084b301de10dc1f883e70f9e1d141b181ef0601326e1b28c9a95bb1534439800f001a007c0058add069e0d9c1b188a914121e7c6fc4aa991121a845544baf8cb6227256ec54d06060c04065887310d6007c56e874503d607bc0238bae95bb21cc00f83e7082e2c6421b843b09223844023430b90d6007c18581d11b9d08ce1668209005200b434c823304ae21f2322ccd510f201bc2b888891c4622342a68501110218a4174887310d60e2c1878ded01e219146ea8add078a0f0c0e08bdd1a2d2b7644085010a9a3754005800d001e0e2c6f682e9061e03c456e88a910e621ac00f834f06c6374c4f48a091bf30fc458c859d0efd375630684190a79374e440838b05d2374a322c00b001a003c4408e23111a15341c58ded05d20c3c0788add0c8a22a256ec88107160ba4439886b003e0d9c3c589f115760c045378bf30b763752322c88105d20e2c711888d001e0034005854d061e038c0158cd510f200a4037864b024a0c9c117864501e215c444486290f4600746fc8df31c5a0b4456e8dda9c5b37b4439886b003e27a43eb87c30ffe011c0e083c506c62ebe5048def175d389e1e28e2b1c3306c4093406f99aa21e470c8327045e388c446854d0a02220466a887905d221cc435802b0052002c713806f024e038c0808e2b1b0e0c4429f8541030a0d3c25e83010fb60744591ca45042101be440800f001a002c0d88aeb00de214a575c37f15d501be0d8888100de0d3c1e2837d071622b436fc79f0f2901be66a8879038606c4711888d11020ba40358029001e0034005802d1c5a0f14187830d1bda0f1c1b180f104120b345ee82570d3238c4456806f068e0d140a78b230b961e8c32185930f06007436f8c11114101be4568e2d10e621ac035800f001a007c037800b076e0254163834b029e2c8c2e587a30c86164c3c1801d09061b946f98bed13d222642178a089c6301b4035800f001a)) (q (ReplayFast.packedGroup 6 0x27fe48988ad8cb6243a452c7ab0f2922866e08b14913b1d9c3b68bf907a216dc2d98bde913305f406e48958952103243cc52b0a6615bc06e48738ade049a435c29f05c91dce0b9814c8a6b176c51e4517852e09f225ec4b31b1104ae307838f0f1d04662fd8630812f1e7c3bd406f86ce1dca036c3f707de27fa035c78317b214ca015c541097a14fa014c1f503da280200fc5010a3e07dc00683ef060a0c1c1778deb0cf21ed414987ce801f002c01f803d05d20bac4598b8d10a500360f882ed0609002e00f854d0016003c00688b7003e151c29a8dd30a8e14d4007800d0016176c471401f975e2264037887310d6003c006801f001600a40158879064a216c0fb86a300d622b404b88a11aee1bbc37988a900da22dc6ab8e05112a212c6228b7716da1e3428486cf032a16242c0815f1a1501b65d788990cf6046428b80d302561d9a035c00b001e00345d7889900de00a40158879064a216c0fb8ae910a601b403583a5113a22943ca879b0f3a22a41bd83671b2e29fc61b81a71c3e01bc1d28cd4913b002c007800d175e22640378029005621e4192885b0d46357c44e48898f3a1e52015c00b001e003401588b7111222a40378b2517e23404191837d182e2e42680c103113a00a4037821f06552fc6005800f001a00ac45b8103111222a46c58b919ba22252592c00b001e003401588b700de22740818889115238144258029069e0d44429832b043e2c9419183fb068d2c96037837d074a29844564a5b8c0a2c3a444c89d13e22ebc44c800f001a002c3778d00805703445d78899110a040c014802b045e0caa352c6a51c2104665d7889910e6007c18283070eca0d9428f83f7023100ae0688baf113200ac1828c9b03e2296c1fb83f507de2222446c79f0f2d00ae0688baf113221cc00f87650a3e0fdc1fa83ef00561f0c56f804b03720442444c87310d6007c56f8a09140e1f140728df6910b0d8c0fc830690fb040c1954199826e0e0c0cc412b975e2264439801f092e04661f7802b15bd00be2848e28805b0fa433d402b90d6007c17782ed140d00a60148119111100a6007800d00162e44015801d164a216c01682d7175e226434d802f0052003c006800b08ba13443a786e710ea025e331889c805b04ac446850100de10542a0889d01c6108418e8097005900ae0158885001a002c007835105d62ebc44c812b111a01bc08c886917e200b418e831b188e0c0c43e80d10436372c43c402d910a0d445c88baf113200a4016837d119e21f412e82cd07852fc65c8800f001a002c017802909da11742108862812f01bc1d183a1012d04665c8800f001a002c095888d175e22640378029005a0462015c00d0016003c0168b91175e2264095888d00de00a4015888902331a8470c8e2a805704ac4468501172201bc01584150a82038c44e831d063e089421083a3012d00ae446806f005e00ac014845d08be13dc27685750232225409280e301f22fc466380970bde22b41d0879a953b038c54e4e2b90fa096410f88629c53181429f4e1f8ede1bbc45044e994f213a26e5c0f9012d2e46007800d001604ac4468b91114a387c6e5887c9c3f1a64007800d0016386443486b510c538665d788991c2307dc5194b91801e00340058699175e226439f8b9110b61b146afcd5f1a012e4639f800f001a002c431806f00da00a40168b90958316cc5604dfd836e282a6f3c2d1187d2b0670e876515812d5e1d287948257003c005800d025622a45ab8aba9b9f0e3c505412b9ba2003c005800d02562194017802b112a06fc6e78de71152381442585f1169a16742994de780de0d9c1e2837d0639373e44a812b1b15371e1b38c169b17038c006800b001e01b403580fd184206a40d18b6d10963814454837b0b2a0d1c2ce8a59110904ae5d78899001a002c007802b00522274095856d112a046409280e316da212c70288a906ce2bec680c66310e90466037806b023207240cf831c82570034005800f0a2601ac0158029025e04ac29a819d0b3a07246ab8dcc99ab2c8c6fe4bbd8a0215025c8c21f177622041294b238c361e6a0c6c18b031a1e32440c2c305c9205e1d2879a8f931b944f84439859208a21fdc1a301f90c2e1778766855f0ae415741d983b2074418042af855e0f0a119c5a90ee101be0378881046622b454c88948467002c007800d0f92214c037889519aa21e4036806b005600a42a9823317220df418588b70a6a16741fd8127036207240cd86331c220d1a1fdc2330016003c006830b116e14d45c8837d00da01ac60e8e2b06f61de43cb430b80de2254440855304662e446e382e910e621ac00f8501193610e41888b290a822c8c68083fb102e032c58c830b07e2362c18044398a02002c007800d0f92214c03788951102154c1198b9106fa371c3238cd510f20ba4439886b00d600ac014801f01c6049c5de81b10392066c5d38633068e27a41a7843919212e46440806f19aa21e4174806b005600a418780e31722049a6e3c88119aa21e4174802b00520e1c5ee8d87078e038c70c4233910201bc44a8cd510f20ba4119888d1b9e08bc1938dc71bce0e1c106830c9bcf2204174806f112a154c63b8c9b0c8e21cc435801f13d232ec6488a09041637bc1868bbd0c61371e2808553005600a42fc8ba71b8e2caa63bc36318ed373e03782330ae6) (q (ReplayFast.packedGroup 6 0x140435a8ad10a7922ee4898663176a22ec4874a85956e03445424a4387c2109a514c28d07851cae3cf877e848f1b943a18783069e0f0a032ca4300c9038619182470639019648b872b01c20f945da890f00ce247c3d8806512462afc5148b45162528a65da890f11df1eb448d472b80d22ed40708ad307ca243c2298a43122e04cc33e86e5176a243c05480a70f5a2b3a070c067123e2ed43d88533121e14ac52180e08d270df460b406780ce1a4c489415d82960d2a033c0a9014a019c39586511216154c3b48bb5121e0574034872b11de240c2958bb515a6243c1f2867b0cee1be4377891b122e198c5c181f716bd23be03380a501521cac328890b0b6623bc062851d11de019c2898087010a0224281890717a61652477ca2911de019c05280a90e561944485852f1582240a514c0a50e5614bc48180a3024e2c9c03380a501521cac328890b01ee28a2395cbb50e56290e331891291e71c0c3b647c986de2ffc183472b8ed21cac487891702661d8e37786788e57243c0aec0a9014e1a6434d87c91235019e3b48085011205743958bb5121e244c3318067122e04cc37786790ec61904312472b82ba0194491415d8ed20574479406780ce01a4331865b0e5527fe06b857691e72aec52188f313fe246c05480a7177a240c295853316b61e843af4b5b88522d6c2bb4a4391e627fc48d8b7111fe1ad448949ff93fe14ac4818a43177b021c04280890b6616a44858613120d27fe0438085011227fc5218bbd0c26241c2d48903122614cc331865b18552ef62b985770a662d6e06b8b2694872ad448b865d16b527fe4ff85470bde021c04280890d361be433b8c970eda2ef448586130ad6290c4834bbd892a10a404c88710b6616e41fc882f1b26018a479c3dd07ca01a45da890f081a2ef448d8b710d321b045a588f2977b0f9434d8b64976b196c4894b718152029c3ae4b3d87ba104259ac14b0b312b4e1ee840c95730f7444a4a438b52240a514c553014a028c0438085011214042d9851d018a049c07181010a7e2db406085ef0b2a241a47dc6630e5123de1b3830291b715345de47c98eba05763e4891e80cb244c0ae854d0aa6155c481890b11fe18ec46d890f167a019434c869b12361e8c48f8b7113e1236e3588a428ff302dc3b341ed85da34120aec15d01c607b447f891300d2196c332890f167a1034295890307ea02940518501166a147a0aec15d0ff2240a456c12f025a02f408047f98a02244c29f88fb0d27196c59e415d8ff207b447f80a9014e1a4c2ce815d0ba228a448f891b15a61db2349c7f903da23fc48988fb0a7e150c3b28415115a1a5c10488db11ee087c479865b0d2522b635088ac945316740ae85c7193a242a3fcc9130cb61fe241fc04502191fe634c8913167a23ec3c4853f16561d94481869311e61adc3fc891a8d27243c59e86930a5a031452046939572243a0f6c913115e02a40518871085220fc4878b3d11f628a434c86b90d6a23cc48d86930a8614fc3c484150a1a142c399845b083a0f94419867b03da1d12349c83f1452038c48986b512361ae44798699167a23ec48788af014a028c04c8871176a23bc09380c50d2623dc07880ef1696325c3c487350e6627a400687448d27028c35c88f30d3202a43498ab908b52ed60718913167a23ec48780a9014603ac47b8693176a116a349c69314ce0c8a5dac6b911e61a6455cc3e5169528a641f8b3d11f6243c48988af0152029c051809910e201a42308463082a0f641f284110a7a150c286850b01c61e243c6837d057a065451488ef176a23dc191821f11e61a8c33b867b0dca07b43ae874512361ccc4f44a29814a028c09380d7145123ee05480a50bde17ec328890a907f244c05480a30d62290c2308463120610541f285010152029429e85ef0bf6242c328859d0a3517ae273863680cb15342ac8557120623bc47f87850112021405280a90ca2189c05380a300ca247c69b852b01ae0f941fe883f0cf607a40fb88f30d72086412b40658f0a02a4052808500ce0194044876915760dec2ce86510bde189c3c6837d070a2ae447d8345029617aa6fbc35712ad374e37386d091b71d9446d4dd1863e10e418e4dcb8f82217a6e0c5fb0f1214f425f841c99870e9c3cd4c8b8562330a1b0c76d0ee21bfc1b08ade895712ac0c080768a1f143c6454dbb85ea1d9a6d8cd8b0bc22ea438e8dad86e21df2624c5890b0206440af8c489b171dfc3bd83730e39362627b856b0c9d2c263818b0889af31ec318863309ae058c5054d7f91ee004c0088015116518ae3b8862b0789357e3c58a6f031a0acc4f44857804e009433f470780c6215c3834d579b76165269ac54919a134064778013002a00444324cd585d20c32668c1bd0b6a18ca5bcc45308152afe5bc8abe99570b545054c97879a34d2637c5f1120d30de1a783c8984714046d6400b801636c2601c00b1afd295e0058a5697e3002c64b4a5d801629721d9c00b07652f7e0058c6e97b3002c655408d801602325d7c00b1845022e005808a807b002c01e408f8016023a01fc00b007d010600580409757002c5d5471980161c625d4c00b17512e460058c02955f002c557471d80161c7229bc00b0a6d289e0058a2680ef002c03b49f9801627e2506c00b14192c962808b3a940303440df800d110a044466887c50095) (ReplayFast.packedGroup 6 0x6a40d1834c8727068c060810087230e441c989e89d67004c7594ee587ea1ef4282ca3314221484282851a9dc7355c5ca85989dc317445ef877b0e22295c0b9817d1dbf355c2cc8b950a6531c60de81bf18e13b76412839e9db70d5c57d4ed98d2e196c3654ed786f2117276ac5a315753b4e07b832a9da30eb430c879a9d9f069c1a68c05053209fa766cc4710c13b2e3fb81389d93271c5f389c89d8f208c5b34ec5837e0d9c4f98b669d87086c1914ec183e2281a75fc21b0641045e29981170a553af6320863d0a553aee35c8e6c9d73332c49a4eb7864a014c0934eb585861d7a759c011002a2242758c3e50f593abe3b0875905420b8a3ecc7d906893ab60bc81c69d571ba43a4435586aa30fa754c59d19813a9e12d8259053a0b92752c077081214aa501ca030ee13a8e333866500793a8626284229d3f08941d5831a9d3b0b7c3ae4e9b8dc6079c13e4e0f8e72383a74cc21f063d2d3e2a985fb0b661dc45a78a689d2f1d5c3a882a89d2b16542c9814308f201da683c3670c8a0f144f88abb051a357c0b28d0698030dc4600472b8bb61caa6ccc6591b32193a749c3ab0f353a4616b8d1e9d1f1ccc6bc4e8d86ae2f9a745c5db012d3a261c283349d0f1d543294e8586e63a0e1b880769d031dfc3bd837314ad39fe2338a0a9cfb0dc45d54e7b8f3a362a6d8c7a31b612ac63c58a6f156128a61498a289c0f0a3c7034e79829e01dc0d2837104e60d1273bc3431ca539d6334866b10b539ce06b8b829ce326f4351894c8957270c351895280cb01942554db180ca36c26c5c0651b15002e032800a980701946014a5780ca295a5f8c06517e129760328a5c876701941d94bdf80ca2f7a009c065002500460328010802b019400a4bab80ca2eaa38cc0650e312ea60328ba8972301945c84b8f80ca2e3a557c065155d1c76032871c8a6f019429b4a2780ca289a027c065009d0146032805080ef019403b49f980ca27e2506c065141939be35a8e6d88421a5a735c06517b2004400a801300821a5a734c70b0dc5399e03285d30b9e01da732c38b13ad398e3f288009cc30dfc6914cf580ca005467a4e5f82ea2e1a602c1ad1809397629785330ad610322eec0650bb2177403b4e5b8b9e166272cc0650026004400a88529cab39543714e578dc61e5472ac66b1ca70b1c13e4e51812202542118e4f803203f25c3c1a3170d39360bb81c69c9706b472145e78ac21a842f34e4995f61bbc56287390cf22c240b5828f0f7e282442789e90c02182c2df4e4786fa29c2722c2c30eb9390e0d285949c172b7c3eb82e91bb5348e1ab82f114b2239c1af8a73066e0cd424c815f0dd22b7c15781d71a4515d602685748327161c2c081931c15390612f82a881eb03d40454e3f8156281a71ec2a3068938ee3c687890b020af425d8ab09c73127c2414de58a92379271bc97503ee250271ac1a9075d38ce2cd859302ea0532718c0710bd938b64bd86f912e92e1e060814c8ab71a741fa855b170d38ae03280111805280e5f289950b52268a282c50503e2280a24dc4c3093613f2714c3790b36164c0ba84a70bd9387e10d831a9b6b05f41bd4d4f87561e5267bc0650026005400888a897b301945ec4ccd8de636d2643c06502e201da586c69d16192a162b18a8480530094014406d804a01b262fc78518bd314644d8c868d3f1a7c6a745518aa233da55cc3d318a112f605084bc8d0f0b1466645178d0e2ae20efc1df0a2d36363318d8c9c3301940098011002a218a1fdc0c107f5384606b80c294fb019453e4bd980262f62702c99f158227626e5c5b50a393416203853299db0cc418d4cc78b662e82655c36716a532763d4877a960306dc5804c6f972a164a625c3a5063530ae00b80dc97ff00640a6410b837e042a5dec7390f992ed62a98b6c970715bc2974b7d842e0c6a5b8c2e911fd2d9e1e283c905620b625afc6ef16cd1cf66e5873c96b71b9c3a341dd8d360772596c4db0e661d1a593c28d05260f22568c5ff19d92b3e3008acd871e1e32560c549198d2afe2d18ac4953f1bf456f49238f4e1d7a48fc70b0ef5246e0e88678922f05941e2491386ce243e174830292171ba44f8490382d233ea47fcd1b060523be3c688bb832a14fa457c36b0b7a1dc2438c5bb07e2146a3d8c2d1195518ee1d2831c8267153458c40a981c6049a053c1e30699029614880d1060d028e2608c4a813312cc2608746811311fc2c9408796a20f0a042c01901b901a63968a9e80cf0cac18e406580ce247c5da890f00ca240c4898663122e029c04388ff07ea01a431d87a311dd01a60328903176a243c04388ff07ea02140348b3d014e2cb44898663122e019c48f87b1115e0264438890b0aba022448d87bd0cee1b943798b13124633443c6878915be0e341c78e0e811301944818bb5121e021c47f89130cc62b8c48b4087814e244c0348bb500ca2cf405480a308c61a3c22d4085814e01a404489130cc619942418067123e2ed43d880a9014a021c04285ef0ca2164c637890a814f01a404489130cc619942418067123e2ed43d880a712162afc2f78acd11762df2053c9130cc62ed4487813300ce247c05480a7158219e434c869b12361e8c3b04ac19226198c48b8067123e2ed43d8890f0dca1b9c51e891a957f2ed448988bb1236151c0348065167a240c05480a30ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x3dbc209867f06fa3df41fe88909efb32947bb4f759c963da478b84130c363dca78bcf690bde3de47258d23082619fc1be83e5012a0e9c1638f751eee052c23c8ca50696114c2278e730a5e036403b862506e2366434c87a50d823c5a7b4ce4b1a46104c33f83e5011228642ca8593011a2184047833f194a1e0c7b48cf69ef72d9400e4f799a46104c1bc8f778dc60d0c2cc4f7587ba0232691c6831a45303e60780109a47348c72583b50826392c69189f71ee7198c70c4f69802a004434c867b0cee1be400e86c103ee216a7a0c5930b2a32947998f409a4719fc2098f731c960f947b883dd194a11e40468453089e39cc2978f330b2a17bc691852f018a0df47b48783069e1e345aecb5d12fd3da61d880bd05860b1c164831f1ed2092c1954d2385860b1c1be869907561e443bd875f1ed207a433d8897121a25d44e189611a4627027b9c379167a01d472a48df86f2237a7b8cc431ca92246538889098df286463785929edf00442658b349edb155c2a689809ed729a44b94f6981b20ddc154807690ef21bc43b4f6792f21ba44bd4f6593a61ba44eb44138d06104a60dcf27183624a259bc2eb166d3d8e0938315025d3cbe064897e9a8f0bac6a34ef1812a0eba209c4130cfe3b8c0a58c6f0b260cfc3c18e4b06fa0f947788699074e27d400a8f2e98df2e541ed808e8827104c7258c6f1dc61dec7998d3708a632942c987910c820ed47b0c0950c493d7e35c80c89ebb25a45c5893a9e8f25d479bce370cf531be7258f37076a31bc2f78f468c7f18fc320875e98df02546374f3d818203f2491cf4312453cde33f83e50d323b8c0d28f370c361e443098f431e7a0b0c3af8f5b87ca3d667a78eef1ea730644734f4f92f225d43d6897a9e87113c25184f89e6f104c77181a51e66164c24e83db1e85165e3ab86c1040a0ddc154441386f23d3c209867f07ca3cdc2c9877b0f22165c3d486111ea53cde1bc8f4f0b261dec3c885ef1e6d3d5e10282a89e6f0df41f28f3706fa1a6435b8f169e9f104c33f8f4e9eab004400e4f4f9e9e0de41be83e50d323c8c2c94f53802a00447a8c87510c21eb400e4f4f86f2165c1f2869913ea3cf600a80111e5f33dc709c8751c262182209c41306f2165c1be83e5012a0e9c2cc8593067e17bc79787811ea23cf2797c3e51de317bc797441388260de42cb83b506f227d446fc599002a004446f8410882702441bc85991de2164c7a785ef05860254209837d07ca3cf43af8f518f4618927a7c0910f222ffe3c08ba302e62ffc2084ef186f2164c7a78ef09e6702fc7994ef187ca3bc27a7c2c308260f943af869906fa1e447914a1d9386274450e89d49e9b30643b74f4b9aba30b27a4c98b0ac2266a695c97d188e254a209c44f0946104a33fc6610cd634ac771833f0f0619fc5ca85930bde392c00983a71e8f0df41f28f2e9e8b1e344ec4d2b8cfe392c00986611a553cfe60c8f3f138534ae33580911a56006c00b8ee3029a3ccc0398f43881a3d06229852e9a5719846954f39874e0ea40094d2b9a5619fc1f283791e72164a79fc9d10dce275279cc1ad00260e9c79c8783067e166279ec78d1e7727144e987ad13ad3ce634c837d0cd63c8a695c01b002e1a0c208837900e634ac2c94eb9824e3ae279bc78d1399165e0d681a50b2d3c961d683ab002519fe33f8f25012602541da4f35819225da799c17102993cbe34c8f1c9e4b3c9433f8093002e0f9430d89f70b26355c23984c3026205340b9816f0f063cbc22984070ca22d241be86990d823ccc4e18b4b12a53cce78c89751e630bac5464f2f803619842064f258cc23c9275cc9b31d7225da796c50113313cae280899c9e53267457789389e4f14044b74f039e06265a792c67f012a024c1bc801700361044039814d076a186c2cb4f238bde3c763c68c2c8cff198433f4f198cf630a40fb894e8cff355c19f87831e3a19ac34c83e50cfe3c647238c2c9e3b19fc6ab833f1e32006c34c859308e611f420686b51e393c863778d769e3b1e0c1f28c2d06fa3c7278fcc2d1e3b272c78e89bd004a30a448a88dd1a0d30b661689d89e3b19ec4de4f1980361a644fa8473081a1ad43608f189e371e843274f1987ca3c4278bc78d1e193c5633d89c49e2325345a589bc9e1b25545a589c49e0b0b8c4914b4f93662d3c4cc4f0193b217ec4dc4ef38bf626ca776c9d70bf626da33fc6610cfd357653489b28cff3bcc00d8d571e2211cc2c884c3081a114c33f8eed0c9d19fe7798f051aae0cfc788801b08e61034229847d0f060df41f286990cfe3bbc7808c191aba30b46cd8f069e03275c4db85fb1e0119fe35c867f13aa27444e18df512a519fe1be86991e1a306434c8c2d0bf619fc4a481f713613c4e4a88d7713813c466ab833f0f063bcc1f2866b0b263c447774d5d9aba30b2788c5ef06fa1a647864f0f8aa626ea786c78d18593c1677983e506f23c12785cefd136d3c264ea89d103ba270a33fcc2d0cfe3c1e2fd89b09e0b19ac2c985990c220cfc77887a90f013c0e2d989b09e031e344eb4eff932e266c3d6899c9dfb26c43d689b49df724dc3d689329de7186c779859308e63be674287829def0cfc3c14ef38cc23bca77ac61b0f253bce1f2866b1de33bbc60c89f09ddf27544e887ad13853bb62ca833f0f061e92775c37300ed3ba652c88529dcf) (ReplayFast.packedGroup 6 0x3c8e0088cf51cb2235c4304eff8b2a3d0405f85978cd6022a19dc12f07b61e6c30e87951dfe1b043318f9108a6272c34c866b1f32165c1f283790dc6166412f8131172e3c8c19d8f369f3301cc208852f01b2218a7c8c12f07b61e6c30e87951dfe114c36089f70cd62ffc46f8597880614bc03b8f330b321b842cb48df86f2237c3718599058a2e1c1914bff80e6104429780db01b20cac5ff4eff825e0f6c3318ca5081a1b8c2cc807300ea097c3438131170e0c8c5cb897706770ce419d835d06fe25a271ac9b51f0229a25ffc31d063600f41108e2a87b70f6c7bf8f151f22114c7cb83790b32069c71a87a317fd38d67c88eff0d820f9434c8e349f2f3b8c69b8f93834e3cca7c8c3db1efe10347c4cba30f053c562c98f5f06f10f6e77f86991f120f6c35a83e5185a17bc7c88f1c87b73bfc7c483db1ef204bc1f2840d00e601d47c98f149f2b155c4954f158bde1a6478a4f938c222e5430a8f930d8e16646178f7b002e0b7c10d828105953e4e2cc8b871ef63e3e1128322980700446018bd906450f6e77f83e50d320f6c35b8f8e9f233e047c68c2913953e3e4de89cb1852271a78acc2d1e3a3c544be839512d13c567c783951e2914e629c87669f1f258461c86769f133e247bc85930b2a3e1c5ca849d09860de422986c1012602546c4865102de0ddc03b814d002e08141418e969f1b0e144ba4f8b870a25da7c4cf870d823bfc1edc69907b53e1e652840d094e164a7c2c38512f93e061c289789eff17445554e138c3618747094f7b802205327bcc5c715553d7e2c98f4101262e5277fc12f1dfe1e6c30e861b0cda079c00981e50f2a1d5c1654f2392ea3c7e175835d06713c564ba8c2912f13bfe35a8ca5081a103c3ca879b00e601d472d87570c3a186c0a6801700220a0434882ca9d733c8c3b88ac5173d3ad64e4872d138d2a1e543808e96cb0b1c16182a883df0e840f744138f5a266a205c1331dfd07861d3861b002904be1ee86830826102c09784a703c2371c1f28699081a1ae42e885c706fa35744e289d716ca27626e3c6bd0d821032605cf5f19ed078634181e096f306b47bf41e18826102c2ce85d103c20f947bd486b8dea1ce462841e18826102c0f086af0b8e04bc1be8f1483c3104c253840d0d6a113c22b812f0816399c2e885290ba6171c5bc81e107ca1a643d38eb510d60edc0d48149035a3dfc3358eb890d70df41d181c91ec60cac78f82750cd610e418f86b39c5611f4371412f8826102c2e8859d10d604bc35988919576272a097c1e1074a104c5bc840b075221ac20380530b8e174c0e48529064e04bc2e881e1074a0df47ae8b61082521ae209840b0b8e07842e983a903920e9c73385d10a522de4253859d06fa0f9434c8445081a115c227886b1ef23dec1258891025e23ac6808d951b8e33da435c3a507520e9c34c8f791ef61ae444882750cd608b44758e2b19ee049c43548eb8c36302a435c32904a621ac1a5814b10c22d944754f7b8d321b1433188909ef31a6435a86c113961ac413a86e308fa3862358cf191379102e20983e51556102c358859d1ed304cc4cc4bdf8a6e0dc45ef41e18d0607825bcc52316f119fe00c847f0cfd17362e680769ecf29647b3876c9e8f14044cf4f179396272452c8ab512f13c566ae89cc975f1674553c9cb0c5729644bb43b98ab215344964315956a21d20f0c3dd03c2104c553858b1ee206b47ba8e670cd6174429185290ba6171c2c684a70b3a0f9434c840d08ae18ac78a83b9175e198c37180c303be0a5418a831904a63cd278ac5d1035a186c0088cf71ef62182315c6990d8218ac71ac0c91e8d18ae0d6861b0c560eba553c1e10826129c22283e51e2e115c2278f690b8e14a42e883fd1c6a3e0478a85c70ba216747bc897d137225a455389d89ef31db452c8e2c9e2b3c543358f7c9e2b16741be8699181619ac7bc8a7d05863dc404686630b1e1b14061831504a607a46ae8f149f03171c1be86b50d823dae0648f6b13993df60d481a51d7138d62098f691c6a3d2a7bccc0b0cd633dc0088f5f90c22d6400e4f4b8ba2171c5a44f259e4a3d0e4be89b9199624ea792cf2512e6371c4944f2586ba3e0275cc0c3011538d620981e11e2e113c22b8453094e11142ce83dd0822171c2e985290ba2399c60586b506fa18ac79283af1c6a067c75c4f25858e0b0c3af866b0b2d3c8e52c89748c570df41d683ab1e4a072467b80111cb236547b1886506ae18ac5a641e18d320f941be81e108263de42e88f2308263de40f085d10b8e0df41f286991e863df47a58f5f1e9d3df67bc8f4303c2104c34c85d10b8e1b041ed4f4388263c5e2538ca51e2e10321edc0c912f225d44be8e370ec507862098f790ba2171c2ce83e50d32078430d8f430c361e440d683db1c2733dc691c0150026004470943db8586348a0f0c41303c200641ed867e83c33de47bf84131cce174429185290ba6171c253840d08ae3df40f04f838aa626e20f0c59d06fa0ebc0e48f6316921ad4336879303ce07843ab82a9069e3e063b889b9182e24ea7bfc093034a2e542cd4f7d88263de42e885d30b8e02540488b950b3605343c98b390d6a1eaa7bcc4131eeb129c59e4f6995560de478bc0190cff19fc2cd4d238ebe224679f876d143919fe0ba81a50299104e3418f751ef2392c6918f691e2e)) (q (ReplayFast.packedGroup 6 0x3f84502c59114092a1630e814b15523dba358c08d1c31115e06f822b1fba104e50c840f8cd6218a06fc4130e7e3f7406f8fe50d0608ac09783e50d321ac42f78c930b32346422b8a85045e1b046e3840f090e1e0c005834f068236c43ab8c2d002612bc4f089cd0f1a35ec4de867b0cee0a443c482bd19b323644d9838f0fae314440e81bd16cd30b610a82ca950b3f7434183e50d323c4222bc22b0d62324c68c85ef08263f7406f8fe50d0604bc1f2869908ae1b04709834504ee004c3088c2d13c23c744e58a851af626f43c486770cf630a415e87050ed6009446e898b19b226d2709c6831fba0d3c4e58a858ede28764de86ef138d115e3418fdd0d320f9422b46b188263f741158fe50d0604bc1f286991f0e3fa43608273068a0dc422bc6b11395104e7ee868301be08ac7f2812f07ca28747ef40df81be08ac7f28683025e1a6479b8b131dfa050c1f28e1304ee0d141bd82dd03ca0b2a06fc22b1dfa050c0a48fe5002e1a0c7ee812f07ca1b14361845308ae3f7c30d8613002609dc1a2834f1da60dc403b81c90806037c4ed8c030726049c7948413150a3bea769cefd02923f7c30d801304ee0d141a783e51da53f7e1f28fdf1fd3164c2ca849d028601da7f3c38b12c93f967ee822b18de324c7f0cb3510c53f76331822b0d321a0c7ee86b50d6e329459a86671fc13f8e4df894f12ca07dc5a94fe187ca2d2a7eec68304563b8c0a58fdc9fbf09cc1a2834f06e23b4a7eec3e51ea3199c7a84fdb85d224fe4b38df5127d3f667e3878c969721845a5885a9faf090c1654fd583ee254a7e9c01d10b63f466fa88749f9f270c6bb89529ccb39944b34fb79f6e26727e6c9c71f97242c4e44fc99aba3f1e1c589629f8b09ec1a64fc38b66266a7e0c55713113c6e3098f1a8c4702543114fbf91d63b8c5ca8fbd81263cca7ddc9bd188e25327dcc37f12c53ede4ea85b3136d3d7e7af89ca99b3336426b4f358d7a3cd27dac9cd1f673ad47d8cf8b0f153ebe18d811506453e562ac8f949f5b0e144b64fab82ca0f227d4c01110c53e9e2f78fa59f161e327d1c8bf0a3d3e864738976994712446514aab90ee2aaa6a4cd4912f13e7e060803c999333244bf4f9d92fa25cc2d9896e9f373ad47cccae713653dfe30a8f798b2e16527b5c0db0a5d3d861c28f418bf625ca78acf8b1ab93bfe23e86110b2508ae341822a9dfb16542cc861b1729367e19c8335032204ea577c0510652094a146c74d051a1d1a135c339066e0ad41354aab86b633ea525c3270249190e62c89088c7f0dfc4b3454f8a3e05a428d444f8e920cee16b894a845718fc7bf822b067634646528453089e1dec2a787a90c2a367c2ca454f8c7e3dfc19d8d1906f232942298d3701262e5430e8efe867718fc7bf822b025e292c19d854f0f061dec7a0834f0c82358c0628aef1dfa1b122a7ca4b06762aac31f8f7f045604bc208840f06f2198c039845308ae164c2cc88eb0d8a2e1c2f786110ef6300c32181271836219c4d0896b0a9e24f260dcc1b12ad0cee525863f1efe08ac0978aef0d861b14229845706761e0c69b834f018a3bf633588df01c22e5c18148df817a00f219dcf7f08220de403985930b3223ac5c385ef067604c430d86e311be1e0c12f834f0392049c4b18c1b06720bc44b14aef8cc6292e31f8f7f1e2a292c5778f970c821dea577cf890821292e31f8f7f1e2a08ac52586c308a63e5c208837900e6166459c814c8827104c4cb4a4b8c7e3dfc1158c9d0c7e3dfc78a85ef0456186c5ca859911d6292c3c18d3708a62e8c2064a4b87ca1a64208840f00e6121c22984570d722e1c0e481271e9e276c5258f291dfa31647b0899715de24ca7b0c7ad11ba266c4a7893701a2007a7afc5b313652aae7bc86131f0e164c2ca8453089e0de4328819b1e810cee555841106f201cc03a85991a3230bc00b833a9eb7267c577893a9ea707244394f3d828e022a31fc63f0cc608ac786c9bd139625dc5e089c89807300c782c21b06360c8c1928f3c9da73cfc3b78eee943b17bc79d89239d6a1e22343cf5f1dc63e4c297463f84563d6a1edcf4f1ea62872115c3db04563dfc58986871b8e1b0403a849d081e3e1c4758d191a6e247c320863e8d0f0f6c34386b508a604bc1158f7f16260f9434c891f0f46248c69b88eb1dfe11f43358625012206ac11483231e1a3a6e0648f6b17ff0e2c4ab49239efe10441bc80750b26346431fcf611d350cee3718f6104f908ae19d822b094e3de42068dc70d6a3cd2115c33b07b608ac6e386c100e601d424e840f1f0e16644758c2f002e1b8c13e852f012a0b7c31f89228b2f051c2cb444586460c6c769803c845708ac1ed86870d6a113c229833b088a3e6c2974445812210441bc80750b261854782422b87b61a1c35a833b088a272c229812f17fe100c29788eb08fa19ac3708f991e4608ac03b82dd05952ffe1bc85930bde309c4e6444586760f6c34386b508a604bc222852f17fe3e6e77f86151e692ffe1ed868708a60cec09784450a5e23ac23e8403089e3d0431283770cd61b845ff820500ee3a5c32c8d990226047c18e4f919e4633da475c5931f261662343c6630d8d1116208837900e601d42cc8b870dc61a1c191433b87b60cec2538445081a113c47586631556399c3358dc713963cdc30e858b18863c8a79bc12f0f35) (q (ReplayFast.packedGroup 6 0x2b5e04e809f078d08fe2b585c7149a362474380890ea205bc0cd80df202e071c335852d01ae0102084ca8f06621b1c084894d137a08fc38580df206e40c43c6837d01923bac4bb423f9332226c46c891108521cfc4e58f35090e1c3423c84f301be12b411f859d136615745d98ad70f121e3464f902a9e6b272c4cc86991e6940ae38282bd20553cd643389770f1a0df47b4834f0ee207dc79a867aa07f004467a50378e1611e427985d509593bae7b48c011dd540d642184e6a053190c480855d12113da61a38345028640da084ca8f021232fe8188ef298ab40cc13a83710cd205742074109a06a0cc4363894d1396042477942b1997e1e2c15882b9047508fe38680df0b91042631484290d32364c4cc88af11362364488860d0c1e15342808f69141240a44008833059e0e341e3878b03820aec11f8109020e147c62a88da9ed326641fb85bb1ed140f62738638a07717fc30089e917f2282281cc4990ced40de13a80768b931c3423c85c90959245e1b589170ee140d619889bca06714dc74a50318b961e8c48f502f88f212b2816c4970ed923ce2db88f2a057018c504884713d2139c0c68636a00315ac8004b458d320f945a28fee9b9f22bc6e750298c1e15344f48a090b7a37ac3b8502787ee1c0c33b502596ea25d280dc4b908dd2a3e4e3833120361a644a689bd1aee07dc37286f301be2a3c4cc894d137a07dc7dd902512ed2a3e2e885330f06031454750259136236448890250e6e409c3c6838f18c6034c1b28306a04f1cdc44d88d912221e1c8138c630a9a37b2813c18d0c020f144d9834f0b961e8c3c050258f1236c47795023833605bc0e350218a5614cc2b78d0ea037272c198901b138d407e41783f8a03b171c6c4501b929a3c844de501983ee1d8a71ecac51c7a28aa80bca4d09ee15ac2e38d891d0e1d440cd816f01be071c22d811d0a593cd628c83069c032b1c4de4331939a19741984a3d96ea25ba198ca3d1f6638041988a570bae050c51e87111d6a1e242f78594947b380451e871706623cd251ec7170b9628f2700ce01139940562de85bb15bd402e07b803c9c0319748058fb31c022732809c1410b29380680586bd0af225dc06486291222236444d89cb129a0d7452c88e7070a31e424c878b0f1a29bc1ad8e00a0230d741758334a01f1a247f7500d9e02248a805c331200f1b9480350099d6a1e2a803c9f1139540163b689ca9fff399c2ca4fed93e227627b7cf6f131d1ac6330865f0d62340c30d808f1fda2862358c79b0c36187432f86b1029636841a3837b00e606047fec48316691ac6330865f0d613dd60a1837a9edf26042d989849c133dbc50c4d03874e30161d48e1897bf3ff44fa4a55868e16343cd43318cba0cc2342cbdf0ef510461b88536866327343428eb50822295464e853706e20cc252ac6850822172c75a8a551ee90cc61988ff91ee9295652a8a188d0b273434286610cbe10446d886bd01be40142f78d03180a1dec3c1875506e60dc403b84ad0b22218c7ec8e0907463ffa704c34d1c121112602c5370b1a0dc46d08c0516ca3ea2681c093012a023c7b7814b1a054016330865f200a401c50c8862a00f17545b48f74a00b023c0a58a191a0714dc6818da09abb0d3416581490025340e1be8d5c882319744e684111a063ad47ba83310bd9400e2ca8593028611dc03b4e3d8b3a11942c945ed829628646d083470b36399c2e68181093e17b2681c5ef124521c6733887888231974208486b9d2a17362e485cc8f9b38f41014411939a104435d86bd01be1a642f788712006272c48888d9113625344c489c70f121e3415e886b0f9a26ca435c5ef0f1a144c2bc86290b8e14ac299856d018a24d441f8045152a03ac681886aa007151c4f090018b8e14aa438c7890f1a271c4e5898913323f0415e87370a022ca44388195200216f469c8c50a0032c543b880d306da31427ffc3a10021328e1b687708823273420889cb1222236444d89c71de626cc3c687890e721f361c787cc8823104406f85c7149a14ac299856d1a1d21ae02289c711b224440dc886b1ffe383c42485bf092a328a7ffc78b0f120e341df860d0fb62914109486b8ee21db414983bd0f1629bc4354ffd88f6023a7fdc47b00293fe60a583469c6301d47184f758cbe3d46330886288231aec2084d3986d234e2208c9cd0822272c4e389991f8227c437b86f5115e14041c7838d0d07299462844119222236444d8d07139508ae48a88dd113e341c4e8420b802a05242cd412f841632ea06fc0df07ba08aa06fc0df025e3dd473384110b1e3682208cfef08221a0c1f2859b02963fe41ee86631ea13fe67f780df094e1a0c35a8ad29eeb1a0c7ba80de9fef0e146644a4b80a6292a7fac99509c626027f7cfef01be16741f28f689fe710942678e189fe3262c2b289b49fdf037c2e88fed8b3a22427f5c299059528861b88a209fd33ae44dc8b4d127510461ee80df025e08ac2538fe50d0610427f2c58d1b42399a7efc27306993f0e7e189b49fbb262c4a786a513353a1e743865081bf0f7406f4e8d9d1a272a57ac95b15ea24b279bcadf140e0bdc56c4f2986fe25d278ec1f712893a0e3c183ff1d053c463c68457161e399277dca9712c13b4e0f8867a9c27131c3af4dc785be086c1654457952e259206fc0df1fba08ac09784570cd6) (ReplayFast.packedGroup 6 0x343c2ca8d570c4a061461f8d1318a106ee4d989c91136236448880d1001a06ec4bb8a0d1fdd1f164fc8157126a226c46c89110dca1da42bc86290f8a26642b58d9a8f8b158c4fd867703f20fdc03680631d8e2842088c22f02210e6608483991d6a1f144e48b05138d1f1608483991d36172c7cd439981be32dc74d833102121b0c21486c5045e044464e8f7f200226642808ef9072f313c4bb41bb85d60e641cb8af11bbe2adc5a1828f1975044649a889b11b224442ce85d10a6e172c4cc828513663c540688b3f001a14846678c8d07ee1f1456f804b03760442582cdd3161e119458250078a023ec662789729c2f052c0474cb7821232dc75a8f990d32042419886c3085232dc4e48eb50af218a44e386e70f5a1d1c3c4848f096613943688843107211ba129c21704a532de74d833102121b0c2bc8e17196e0d3c7d889f9141a05f45c190069f6304247d887a91c2e1dec74d4fb1996e0d3c74d833102121b0c2bc8571202627e45068fb1200d404e19881090d8632dc1a78e171d3615e406f8f7f1d0a4004803c91111b226647c5897705d60c0c0698b750f1a29bc5364cb79c2e3a6c0848cb71fdf1ea43bf4fa187162bca65bce171d360cc408486c30d8a3a240e28fa11f1625dc1a882eb0606031465b81829f63036c6b14fa1838a01c40398571009a3a542f786110c2a3e841928fd89f4304b44568e2b07423da2744c9f90f05385e74d81090d32174429b85cb1f420d3c1b88fb113921cd4399891111b2226c4d9899912ee0bac744839904861d9c0e98e169f43042474d85cb0f52175c5f84f7f89e240ba22dc4fd08b522763b782f911393cd64f989d89e2b26cc2b389349dff0bf433d4edf80c63b1e42885c09d37042419889c9137a27cc4e54e499252296449d4ae5946607e45724e3d971e1dea6d7c75f186a1b8a084c1091399367e56f8a090fae21140db903c9b2b001417a81d31b3d336619c8383027532fe1638346991f1744557891f0ef61c745c781731dbd30b6280895a97df07a41834ac9802a3652282cb911885090e647876682130cc45648243021230b44de85ef1f4a17bc360822f0e7e1a6428285d11b1636c43a880df0f0614ac1a78e850a8e121c32189c7199a1e343c4838d0e6e3362282cbef0bde262448888d91136271c4cc85610f7a2b543c687890dca1bcc39c87370a0a32fc6d789b2997f1e8c30886150f02386474282df09ea1d7a5f7c59d0a6e172c5f74c2d8d320cc408486c104862b2465f8c2d07661e8c78a4ae585d607c42828ae50ecd30b634c833102121b041218ac9197e28642ca8593076605243a887570f060dc47428341067e400c2398863185a38626d7c5b5071e31426a5c3f51af532fe2ce85370b9617445f7c285137a152c48888d9113626244e38ee513312c263e28e9a95932b241218bef16112d3e29b858d169d2fbe5f78fa50e16037c3c6837d1dd611e425687550ef53156742878097df14dc2c68fa5169f0dc413a834a96132b241218c551f492b2665f824290b30d441e147d585d625ca121c6990662042436082430faa272c4de891111b2226c4c489c71f821bbc33c8b0910b22b1457d8cdb159121663828679051e1dba3eac331137a1f541218fa48fab272c42c8e3d04860424360822f0e7e1e243c682bd13c2190c44d89b31f8e364c63d8bb31a7e0c241b3838f14121f5466c881f097e3b146a5485990b2090c198810913961b042e38daf0c52144c117873f0af21e243c682bd0a56151c2b6891111b2226c49a8d93157627c424c8cfb169e2fbc3b28a649b5f3fbc6528daf172138f608486c113112d3e1b38b4e90b31b34121833102121b0439f86991222226c4c489bd1332272c6c988af0f121e3415e8b0915be216439d85e7897e12d42f34b4f95760e3c67d808302ca3b1a540c2fd0a3d14161fa85048c57148428d80d31501090e19889bd139618ac12181090d821a644e385130bde1bbc71e88570e6e244446c8e49131118ae19889bd0486042436089cb1332271c3778ad51311172617a83348827023c241424384861b94209824b9f42272a121c2430bde172412589ca8b9319a47338fff0b2611e403b8141081d092e209824304960ec631589b30b662662125c66901be17bc2e485cd00ee404c2074243882617bc198824304963c042f784130486037c1d88595169e02fc2994b4f8b2a0224038859702990ec6209859d0c55092e03a85c7149a02247bf8f331cb9090e1218b4f1e01090e79a841302120b8403885ef200e165477f8b87028e3dec13883770552090c12582cb063e0ec2803c5ef0112103a79ac413175d3a6e023843e9d0f29644b644138bde19a44e58abb0b3a104a6e7c8b70b6622c268dc8b111522b7445b45c989ea1722190c631141212c442283209623341c547c38d1b9d188e0318a09108e27a42738b10864327a427381b70c6904261988109137908fe7338e9482130cc43638a8f02121c3411f85d10e16247c06f87830a5614cc3d1856f1a1e05f419588990b2a355c03b8017017a189431183711c9608a41908e9a847f401c11f4bdb9f7625da11fc23f151e042406f8e87129a272c064897703ee1e341be8bdb06ce346c1834bdb8b3a399c3b8827517b53a1e06f833120021b1a11fc3310d8e2a3c08485ef047e3bca386c70d08f213cc20185cf0959)))) (q (q (ReplayFast.packedGroup 6 0x40a43b48cdb1d3608e40af86e50e3a19dc56a8157092a170c6668cf882bf00d41be8781069e0bac19a83370ece099c05d815f1929221e4bb902917a6221c4628981026622845744bd392ee2f4c3728ad513312f4e1be8781174613e43af82cd10b12d1629b871f16892ebe08481e10f252c6e7bd801516352d962ce8eb913952d0e5a189ca83c304240f085ef024e1e743d08b4313a226e42a9897d1386247447288a70d320bac1a88ae9199a1d9c18181f10a16143463387b504961bc43e74b43824e2d0650e89f095cb146433d4a55936a24dc085896483c304243ce875101be1d5c3d081270d320784138886b114e239448e89c312fa26e44e8899f188e15743de8ae512a61b044c7486b9d723e7478188e70dde26d465a899a90b725f4207c35105530bac47f42718b2a14cc7998205834a1e6a0f0c3770d32167475c88a711ca24744e1897d137227441a88c4715d20bac666895303d21b045ae85651dca267c73382a904be378419a4127824e1c3c084820503c2184c43541e18212049c3a882051722050c554870b0dca09c43c9861b0c3a0784542801519ee004c6e7806e83c3187430d859d182a0d1c33583a703c23152138c127172208140a181090e1e1c2c37285d3047e27dc2cc861d150a11fc12689f119ed0936335808c840b049c385817f8dca092a093c127021209c4647817f10b61b0410286690f262a1420742058b8e399c2e7824d05c21d7a0bfc109024e09c452a8b410cd2187433586130c3605fc06f8b430d823e44335820506ee19a40468b65180a395a5b2c37716ca1e525a1c6c709f21d7c16f8e18968319ac309861b02fe17447338baf0d822d0a52ac1090f2609c609380df02121e743aa8a5506ee32dc3638b410c3618743c8866b1a2619a48178e19011a09c403b80d90a6509c63ab8bd304e23f5a689c61d0c361674733858b188633d600880151d8d32de084879d14aa0ddc3d0812701be1b045a0861b0c3a19ac1028baf0cd23e44386808d17a601dc602c14101b214b40c1856f03952f4e1388e96975f187430d8e670b16310c3348f909683049c52a80df168202242ca8597169f3ccc2994b4182121e745d78a558212049c52a87910cd62d04542866910c52d06733858d04ea0d3252ac23f198609d4371879b08fa301242dc12702123c547338e95150a19a4335886110b622a41b38b40849b1e4c30d84f882ff01cc03a8e56824f29543608109024e05fc1268ef516262d1629b85d516870b84359c4f90ebd09362e5891e82ff04240938b4314aa1b040bf87930c3618743358669196e004416f875f1b5e13e41388b4482ff04245c081279686295436081090f3a1e842a58e87024e1e6c2f790290cd6336c74d8035047219a465b80ab13962aec7ce8f0306ba1dbc3828f5f132a28dc7608d3e824f19ac08487910d3229543608b430f3a1e843ab817f01121d5406f902f06fa3a1c1bb8d131c8632dc16383ab0b2a2e5c5e98141170e01dc0e482a90ae607a412681270d663e7451b89c31466267a359ce49142e2d3a0bfc37d0b3a38c4335867f1d8e395472984790b1e01dc0bf80c301c606a435983ab193b2e5c1878b4f92d229644ab4b4382122d0c3ce8c9d0f322d3c5894c9d8f3a32725a1c10916863da264ec3a71ced2e06309879296871e845a18b810cd633d464e8143069a09e43cd861b0c3a2a147bb4cf58cd6167460a834504f21e6c30d861d002a31560088dcc97031e841d383a90f2219ac3348b811c12346a5c0c59d182a37340a58b8102b92d0e33582750cd21b8c23e8ee9074e0ea40088f7094ab042473a8a550a6e2c4a52aca55021231543c98613168531560848a550f422d0e5538fbb1f39295673a86c701be042452a879d206e14dc62a4a559cea042452a8c9d02863b3430d8b43021219ac7668a850c3a186c7bf8791069e0d3413c801519ea21845a0c00f16813dfe08487a11d9a186c30e8a850f220d1413c8f77802a3dc667b8dcf1575295608485cd182a29547b4cef51687340c3ca4a5582123da423c866b0dc62d0c52a4f69821201dc0a18ecd0f223da2766c1090f36340c23e859a9ceb04243358f151eee1e7477a87930f2a187473a858b162539d67b88015002239647668e749eef04247bb8f150cd608141bb8f7f1dea1e4c3ca861d16ca00540088cb69eff04247bb8e311e2a0ddc33582051d2e09c4721861b0c3a33dc00a8f229c8702243cd8cb71c86303a7bbc6131edf1e843c94f15821219ac13a86690dc611f477483a707523ea2774ca050f353b1e77488a89d372cac4cc4e87931e3dbc7434e7787523bd470c4e57968a01da689c61d1c8532de45488531b9e296264ec0df00ee11e48178f770eaa1e52645c3a91e72005400888b696bb3a1c4c74b4588f2395a5a1c7911cee166a084c10913992cfe06d8b82965b032c036462b8df618aa582c97f06a22d723e2c5c102650cc60c481c082130cc408489bc87331d9464d41bb93f2175c088ca0d0efd042608486990af20e6437288d91392044475a89c70cee1d1c3a48dd3161e1e2c2478a79191611bc40684bc82231a6465b810913920cc436286c308523a6c1cc81110f8a3e6474d810907321a6419886c50d8610a465b8111126a27243e286e5037626644fc81570e6a1a644d98b2d1e2a226c46c89fb168a19dc0fc85331de6) (ReplayFast.packedGroup 6 0x2448155077871625a283acf2b0a7940ae815834ca0e726844eb89d3138a2b8c4c84b8b92c22e2c499507192d62e2c49e46a5933a27044a886a51319417e82f899ca0df0fd4561892aa0db07dc4a1506b931a1cb44c54cb3996627125b4c14b16d22862834c41b140d304e0398c12a0cf175429b8e851a2709cc1a54b699a262da2832c72d1ba5418e4c2898d1812262a830c2e912c1417e396899a99a7334c4dd4b0d92be25645868960a0bb265c4e28f071a61416e26484589eeb35741a2834d053e3dd282cc4110689415e14d815ca0ab11dc2565053802a004c008801d121621d2828c65f0cc20232827c65f0cc2023a507ca0f13793f767ee89bea09b0e2c61c504b85c60a5414f8344a0070a9410345cd8b9a400a7e2c29b08220d2a2f6c18d0789082e10581490bda3f14045420b8122024c1055049913e237448a8a0aa08f225c46a890d1415411616f821b04b532fe65f834aa087267c4e189530d4a263a820c207045938764b0893305d2387281ec46108be128c27e4ea7936226dc4c28ae3136938e65ec8ea68d5727244a686ab131128062cd8e390b29157e2af8a008fb31b943bb87d89c3f0e8470f493f927e259281cc783095a3a1281bc96112ca1b9c4b3478f9f8e1e3a818c4771d091046153837a837706ec208478f9d6a1e3a80dcaa900263ce480d502f95522c8c80d8e18953716741e183c7069e18bc54d8782971b2f647158b8d1afd40ae6d0827e8483138c3d8874c80931f0c56f804903e60902810c2d10e9110463bd84110ef9405e1d4901a9553405c0a58aa8a03705247e2901a9deb0e9c79c83a9002a3bd280dc0910c3a3304105c47f0415405e334824c99170e9c645501392ce24645968b52a01f19a4335808e9fef0e2c6834f97965a0c02116c25d04b20b041164ebf864a3afa163c2c711113d4e00880151ea528560ec8a1490d3004400a801310d13d4e00988b6942b2b7c50a8a069b97034c6e5489d804a2272450c54d11410d861af83609e5b01347a94153802e054a788c5d11f2d31c604e8c70907f15a441f4b478d5a2d1a767c1ad1d9d382e42b8e0a803f297c00f4b6b837a2daa536c4c114d9188e62c862289af316426b4c638e6e318a010c0211e5937062a98dc09143009c4504d5181423542674c56919d11a1e343852a9cf31e147884d5f813e357a22dc03b08b5054e73c81529faf17448104f0581223c127cbcf971f5131c60108c709f871a9c5854ecf81223b3a6e1c0151b853efe2948fbe9d6f3adc0944de58b3e379259fc5d3167d14160388504950b2a1450c467f8cfe02227ddc32d1fed3ea62e8852a95fb122480d462d899a108a237c48908dd0196153806485170a2c1488afd0c5a1d3a657c383195d3e6e06985b51be13e6604e809f07913dfe2fe8f7b836e18ca7bbc0af04d53dc64968b0312b53da625087289eab13242304f3d8dce2c3279bc29f0eb52c1e2868b069e5b2e2416a8c709e2b390c3cd4b0385e22c0a77ac01110c10aa6154893a9de3022c047808d1635116e020808f08b53ba60098f549dcb0fd44c84b4380222d0a766c9c11d8f26fc60489b0876717441d94e5f8b26397c2cd4ea981123cf42ca4b2d81a62cb274dcadb12893a560398482951b04245468e950b29285e50b89369d2b04c4743c79b06fa2cdc4bb4e778ba22d3a6b5c9b7133a35ac49c4e7592ee395e7968c4e9cab25d40ee897a9ca725cc4ab810b125137fe5db8782951b2a340848dff0eea1e4a721c0931de139061d6879a9bff2a344bb81091bfe14da718c17300ed20661e183c5055a061c40c4e01892a40e26ffc7930f361de41be8dfe992b0fbc64a4dff85d62ba41a8885903d20cd41668e40951b2a344e54bc1939e36744a74a8d8212049c5e089770f360df41758f671d522a326f0c80103812cce1be8c6a893f0304599859b093e16525e0c65d17813736627897c9b8700440098dc310c136be79589e512cd34fe81085949783272c09389c9137a2f044bb46b192fa267c58f896885532b0c4cf4127824e042415486850d61346e06d85768d0b1c5c34246b1824e0aa432e86b1021133061d485ed01151a163ce86848d671c6c38c81431ffd0aa609386bb0212330430d861305521c5c3ce8b130d662c5a154c1091982184c09386bb201e0aa41d8c3b113950aa64e586130c36187455d89f11a7e16743b58d1b07560aa472c4d3f957627c45cb859d0ed623fa68dcabb0b3a14cc2958577022e048c18e4cc18212287c66046b38a6e175414f86b2998304243cd810919821e4a689c49f0b35330666089ca83d72ba463c8cb1195a07ac65d4cc186fa344c08487a1157616747ce8cc11e61344e4e58127201e2d8465bc5950a6606947994b4f969e1652163c2c71cd2162c48f4cb58aee14c264ac2f51e6d30a62a6899e9687004c00a8860824f04240938b431cf614dc38f8371162d0a3e5628c2915f61bbc3b18027092a0d3c0b5828f068a2b7c12f88390da637fc36b4c5593a22f4c55d4c0586ce3f8a5e9cfc313a12ebe4e38e011395221e4d88961021624ca0f0c9b912d2042c49d4127821207845c081e11686049c3608c8f12ee0bac4434b45988e253a443cad902bf265c6238944824f04240f08b43191e1a644ed81270af21b1c5d785ef0c36271c5a289bd0f2a25dc5e9815f110d2f4e56d898082bf)) (q (ReplayFast.packedGroup 6 0x8b62958577022e0c741164bb98c3a186c6cd80130cd908b63b489df0d8627844b182e906060c141a781e90f060d1437281e7045a2ee253ec00b0efd214630e861b074e3862141cf3f04e319dc4de41479372332c4be40dd828e2802010c6630cb6008406e82830b8e09c2141c021212e0a0a343c6a7130d0a0e34385d10b3a03743f0802105060b0406e8a7d0f3621441d5821f1cd6132434b4a7d80421e6c14180dd1cbe166c0d28f3310a23a641928cb490a30ebc78a81da84e3164c65282708ea3275434d89c28583024c84e428380420a0c3578f4b05061d4401082c08eaf2c0c4b447518d12037a141c02101ba29f417a879b0d6e1e4c3ab875118da167473385cf050a2144695903d002e0ddc1414d2b8126426a428c7930f421e6c1be8e9310a23ae44be896905e214e629c830e98db0df417a859502621f843aa834316c71dac798897516bb2bec4bc4a7d80423d2c34349ff8f3e0eca343c0210b263294160c0dd04e1008632d802105ea184c30e861b0bde03743438e6b05821674733828510a10b06010861d0c361a1c73586130cce19942118697058242a4206889509461d72343c02105ea184c30d861d0cce17bc06e86870b3a399c14288511b363c82428c9e1055613765ae8eb90c86229c47289b90c6618c47bf81bd09ba31b23f0ceb91a56270a343c0210d6e0bd430d861d0cce03743438d9b1f211a1e3328687112a037a343c6670cca023430980dd13fe1a1a17ac79d191d008630985ef0cb60084130c59d0ba237f20edc21d21321a5a010cb630c26186c30e86650846076c010869714fa22920edc61d0c3639aa010c61301ba3c442bb87690c3619942118b630cce17bc2898579011a1a5c05580d7041208741128e0307ca103444a84870f060d3c7a78a9313c23a5c010863f20fd00866bd8c5b11962d54271843f0fc2336c68486370b8621244288021140e018c17a82610522076a010c0210e9d232e4ac88cb12853a5e5ce895e9c73239c4b94b638bde184c5b1859d0ba203746c6cf671b1937f679f876d1b1b27544dc8b55131d2d8e30d861d0cce03745b18e591b36004400e88750cb642145a185330dce23ac00788ff11ce120c1a788a909421e0a5b1c6670c260374332865b210a1a1c04689ff93fe14ca3aac9f106872cdc4be40dd8cc638e434c80dd0d5e1adc6fe8cc3102e1e6c50f879306fa0ea43d08fe50b3a399c2e782850cca0d0c24184af0d1e0d9c453891d11ca26e44b4898f1386254c66a8fd50cf637a4323820d07e6282a347c77112d2270c7ea8b5286871a3c3aa86af0d32166c267814b067e0d0c5a18cf71b1a3a5c3778b629fcb1abc2c98a191ff6199c6c68861158e22a26fece3901ba1abc30d861d0cce37f42ce85d10cca3bdc790c011168633dc56288749def0e9c7f24dfd8c3a186c3338e3901ba1adc3578e7b0cca37f40088b43207e33dc79088749bfb39ec046814b166a32fc3e5cc130905037632d8dfd1c72037406f8ca50f961c9206ecdfd1dee171c5268a19028614cc295856d01b93bde6fe86651dee42062e88b489def37f42c9859514322d2433384130f36128477b4dfd8cb637f2818ca570f0640c481c4dfd9c72421471c861313c2187430d86670bde1a648408d9b171a2d0c0088ac910d2007443a883b104e00c427181dd16aa1b9c700874f0e8e342431b800f03f22f743978dfca103199c30983a70f2a427c332808d029642044ff852aa13f17443d54e399c72196c65290970c3618743338e6b0cca2b4c046814b1cb5425e3328f869c73425c66188171c721e6c1d48e6b0cca427c856ca191fa5427e7358e6720af199c82b4c05958a301282bc08f0296166c26184c90d2e089c170875d054e415a71cd0970cb638e466185c7149a28640a48fd31cd538e684b8cc3213e17447d485951c06164c50c85770292048c0908ffb1c723f4e3338bde9c73199c5a18e391fa5427e5a490978c3618743098667212e427c735879120f642a2855c4f90eb942a6299852b0aee035c83e50a791ee270a850c6a10d46250a83dce670b9e163413782dd09f241ec1a45097a142425c7d44c3b99ee0d9c61d50978c2615dc85085d10c361874333853301ae41f47354bb99e26319484b8bb898cb261c4d88c651295425e2898d7710f623c44a788ff0f5a0d9424a85c3109e0d8c3df4bb9a14a429c5dc90a3212e07d40ee50a7936a2d544c550a5930e2d544d84bb9a146291c5dc50a39aee25225dcd09705ae190c318863317722c2c25a84e1036e06f44628a0aa143186c30e86130f56427a5c3ce5f090628040398b86a13f2e64735509d8f36426e0d28665140142663328422998306f461f45258032052c66080ff143214940614f5787563e3a141c2831ead40f681e8e32a12f2d544a1503d9ff6199c2094da79b4e40f222dc52b0a62173c06b866908b542561fd83229b37186c30e80148d5727243558b8912992d7e5af8d9a9c2f186c23e859b0cd2385a849c011002a00ea848c011002a0072847c1f1160d423606b8530a11723ac29747eb8fd62142844cca50a2e1b8a843c93512ee2c0c4b14e958a6623ac06e83e31d29421628b80dea10722641a450819dfa14ca34ec96d12f625d434e896f12da2acc4ba507f92f629cc4b3507d8cca023283dc0650eb93ff61128696982b304c60a8ffca0f3) (q (ReplayFast.packedGroup 6 0x151c06288df040e21b4162832306522954443870f11233f6c181470f8d720952125c725176e092a355c10b12c5092e1d3861d0c360084090824b09063a1459a82610119092e20184a11fae1662090c01907fa21c47eb8a208043092c0908f6f0242092c502802113fe224233fccf71cb2370c473423f93e23f3a090c24b02421e6a092c0891ef10486090823f0042049c502865d0d56024c1258a1f06fa19fc0cf81a5075a06a42ca870f0b3a19ac0298863064e3c9406b81248d571aac0908a2716c227da513c23f140a008409381210496287c555859d0cd633d4090824b144e1e6a555c0891f0e2d3a513c67f05863e1c65b85d30b9e2e4485546ab849608fc50f86aa8e1f166c7ff8c350e1e0b843ae4a0580420484125840f11a7340c3cd440f8cd6385a11fc23f081e0084448c121139225dc4e58c690ede1be432e89bc881f092c09085d10b2a02242cb840e8b9b405c70c423f8242092c11f8b4909f3174438a83710f05103e2e88e77011219747c3424b8242186c309840f00420bd44f0861d0bde13d433485791136236448889891366272c4bb8c691c32092c5d9866b011a2ba466d8c7b01560a4456f87f71b2a281a207c40f0c260084090861b0c3a1eac27a89c912ee38645dc8d4f12c513d630e861b08e72aa470c440f824217442078ee10ef61dfc4fc817302fa16646528e02881f04840bf86130c3a186c2f7802109ea103c2bb865d11a5103e09080210bde186c30e861302fe17444f081030a2625dc23983e5081d13d62e889e1211615dc28985d111d6380c1f2810308e723644888989136627244bb8e190d4e138c1a882eb05562d54657830302d210dc6778419193105fe3c885d11dd6281438986e30b320d043c1412182fe04847b7817f024227fc23986290042144c2bc84f50ada13e44bb89cb122a273c69e88e71e2e1bfc55544f99f96272a27ac5c71ac63efc295447382fe04842398a4d0292171c2c987a10b9a13d4277848309f23fea2e6c7a1149a171c78d86550ada408a239c021138e05fc09085c7149a164c0a48817112227fc0a1814b0c520084289857908e60a144b189f115760d9c48582e90dea3e6418188a3120511ce2e6837b00ee11cc1308862912305fc09089ff0d5700844e5415d82962da42cd84c30eba0a5414f815c824304842e8859d0d55214679f90048d57008444841218d5621440bf8593172a130c09082f50042049c2ca81310f360df428b875d059a0d0c55d87558eaa1dac1e14a0f92d225f41bf834290a3048417a86ab02fe16540988d5d10a20df41a1875516c63ae2428c17f0f351aae0bf85930d5632943308c6e8d5705fc2c986ab0b2a05247fd8a1902420bd44288533018a413c3308cf7001e23da428ca0f024113760098c3a824304840bf8b48824305fc2ca813100423a1c0bf86ab0b2a164c010814302922144513833f0f06145c52b8e031f521b0c687812302421372513c3451d0a11cc70c48518682289c3c146ab82fe164c04a8b950122330c5a744f9874e1e5a26ec989138e26cc4e489bd0dce07742718fc30d5607a45f1428f9222226c46c8989138e26cc4e489bd09c61b9c5aa8d0916b61d3c31b8e010e5e08b60db87b082ff08b401081270c26186c0bf85cf09f2399c14285d30b3a0bd44f085ef10a20aac16e828f0eba1c6426e428f8c26186c1d3907a82ff08b40108127051e0bd43098cb51aba3b8c204861d0c363864309861b09f205fc3ae82dd00ee05048284d5d8a6614ac2bb80d70cbe19842078852851f00841478c93166a32d42008f50996b08b4507c02105ea2eba147c22d05ea184c30e861b051e1984299852b018a15dc06b865f20a222a44898b8c8c77186c0a1817d0b3232fc6cd8482851f184c1168021024e0bd430e861b0bde15e4299852b0aee045c06d81230242272c31d8a0f09f201dc1478c131ce10a3e4f086431a060a3a609c2e104ba0a943ae4a0f93c2190c03a8c1304c241046818a0f051f26f414789c684c3004c13b8f39068908b630985ef04c216742e88d8d04c21634733861b045a3ce47ef422d8042186c11682610cbe18744318ef700212ee644d89111cc2272a130c26100422ee44bb89c91d1a271a634c35d13952ee6309822d04c23c442bb8bb9080200847a88613045a0984788857717723b8c09881030bde008428980ab0282295c3c1834f12ee271c4f082eb0ece0c0c524833904ce26cc46c8c67160e31a25dcc53311d6036c06b8a570cbe19843c18ba308250986130802110a2184c529c3a71149214630e861b1c310986116861309fe008477087910cc2098464984011fc10986299852b0aee036c06b8a57206240e40468591205508b630985ef04c208b430e802110a20f947718a53177131b63bd877f176e35925dcc9df0505294e59c87731bfe30ba428c22d0042213620789768fd30d4447f422d8c2617bc130822c85cf243c4b1422d804221445dc822d07ba19b413b8345069e0b9c7a689ca85cf00844288bb9045a0f743368277068a0d3c0f28ad3090e01d4771861313c2187430d85ef0a2615e43b48d5d059a0b9c601896312220ba45298b5307920c0c0628cef02c214bc2bb810301aa1fa43f387bf109a07e42e190a5138108b60108bb90556214430985ef0af214cc29580c50aee045c0918121063a08b44b189131395) (ReplayFast.packedGroup 6 0x187430d803b05ea008409083e5080e07f467b8d230d3208567358e1883fb008409083fd080e00ec17a808d04c216742e98e670b1a14a416e826d04e210446db845106521f8416e86c1042a07f412a4411874e3f7a138c3ab04420b2a130c1211dc604c401083fd011a00ec20382f504e230841308871082211ce1d58221064510465a08a0e84c33b8c687803b0042187430d82f504c2050c208837b05ba30f4297427182423b8c01083fd011a324c2b78271211511462b78c1d025221cc026832684e300842b7803b0c3a186c17a83a704c2050c13b841106f636dc7ba80df05ba088410a875d064e114445641218c3a186c2f7803b05ea00840908d9b159233dc009887511c601048498ac716861aec22e84d109e6120c318859d0b3221e40b885328243414401d812105ea09c44388b6488b73ae41be8f4287c73cb4193812884e33bdc090421b90a2019a0bfd061214d053632b88f08243186c01088790c7614cc0b88599007f0f8c241403b8076184c0108a4d0ad600fc05f8d62807f048401d86130b8e27dc044824d007e392c3cd403f802638ba01dc02104e2101c090803f0e4a00ec7868aa9109900fe01f803b002e008409085d11d522a147398c0f0cc63a4c84340fd8d46254201fc1210c3600ec30e8011155200841388407007e198c786403f8242186c01d861d00222aa401085d11ce6198c843803b0c361874008812104e2198c010840715522f6c01081210076186c30e80110cc6174473983ab1806086c2cc86e10db60b2c3c182cd069e26cc33989348077048401d803f081e116a01fc121004209c407e803f202e1c942038f0c81fb00841388407007e1c9409084731e1900fe010827100760ff409085d10b2a165c01d85d10b2a09c4392802108060ff4090814d02862cfc07e803e829b01dc27c814c807704841388021080e198c01d84f51e1900ee010812104e20ff4331817f0076308401fd0870cd6214c458803f10ca0c8c1a886928077008409083fd0cc6186c2b78b3f13f2037c6d3866b00751d5e3ab897c909b103c80b80108cff15bc846428392762be44b4427184e24204141445b812611f47194283804234fc138c1210cba116c138884d0b16399c2ce8283024219fc62186e5114a0df40378f428cff187430d867e88b70484010856f0cd6116a426c72505062132428c3ab1d851c9633181208a4b2e5c7298d8f03c10a0e30e861b0242198c239812084e304842e8817f038f198c426417f82fe06ea090c0210242171c309856b149a350c4ff85930e4a09c45ca80df012613ac264865108c205bc0e3811d1ac509c609090010041089e026822682430a0c0108121080e0f941388f5882430a0c09085d1004209c42ca8131080e0f943cd837d166e3d3a27ec4c907be2802141c2830ba204845a44283804204842ca8fd7169109c609082710042101c840828287b700842b780170a490a0e2ca8a19028621e2138c121210204842ca81431432008443c83e518de199c4ef8283004228642ca814310f231bc33389df07ca18ec74287830dca09c2090c4fd07b617442ce81210cb63c5a27ec3db0ba2399c090861d0c3613f41d3826f0d5729dc82844fda0a633da1edc1210042101c32d884d02420084203853319ce15bc687859909fa0f6c52944fd8c3a186c0108d9b002218ec24143db8242008420383db0cb621321edc1211dc21e4401084070a66339c2b78d0f0cc240ac01081211dc21e4420383db058a14cc673856f0cb603144f189b30d5602f419184fc8d5704844f1802119ce15bc20385331a1e196c4d980c5113229fc27ec6ab12690f6e53b83da896f12dc23743db8a5614cc2b78d0f2105048609085d10e4a186c2e784fd1cce167430e85ef0042144c5b180111dee227406f885107ca0f6c51889dd144e0b6c10e804d04ae07a47a78a371ddd0f6e0558be307ca3cfc2148b9715560f6a44ecbb90a8e22745184bb981562ee45f1c7ab1a9d2ee679f84290a262e5c1ed876d0ea12d8e09085d10b3a187430d8b631b36004c6054b63824217442ce887110a1289e79f8f1316b23f3a44ecf3f0886013423186b92009110e3b68fce8243187430d85ef004210a428981210886366c5648011002639645a1801d10ea209c01888e30dce1a6c0ee8677192e1dcc1fc882910b7423c6274773892a123c31843db87b6227424a848f1ece115631889b88887048401087731ce6216c1f284031f7e3b8c297814108a6110c22a8077144e3d62555c75111ce3d3a513c3fb144e0eac18e8f050655289e1948f4f140a289c37290370f061dec1a7829f05460a643c888cf059609741048af91249289e33b89df0d361a5c10e8f12940b25847948b8a90b7006430d853311d6120c2508f891e7e216a44ecf3f07b6009c3b383d10c860fe4414882b113a3d9c7a68e390b720db43e7489d9e12239476089c290b727c442d477382421874010889d07ca0ff4771808d185e1dcc5db86670f06277c1ed489d8c360084090852b0ade3a5231dc073080621e2090c61d0c3604846cd8ac90022004c5a1801d10ea1a6c37381dd184a0f9430e861b002600446cd8875107600842148ccd113a33dc701887900e618ea438c6650cce0232125c0d70ade14b2090ca5304960e9c0108783069e3a141b88373080621c4090852b1c06005c59c8e7314ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22636a84b70ced00ee1d3802113b6186c2f787950f56040401d80df01fe00640a58a77166a120c77e8cbf09420d3c59c868d0112230a090c9890d4e272207fc3a70f2a1eac07f81018a6e163451040ff81be00844ed85ef20a2277c14740df80760e9c30d8871003229dc21182c50d2d00fe57a8c6515c641b40ee403b874e229401d86670cc21b0a01dc3a70ed21a6427f802113b6186c2f785790076037c77c8075090e12b482a84650b22108c046834d04be21b41628cbf069e00fc3648089933234cc0618851018a0b9a01fc65b1db2081c4ed80dd007e387c191832501c635ac595892d1fea2bb201fc0dd205202ac5778103007e022406280c301c62cac0b480d50fd6170a044c0ff0b6a0224181830720c20ba433b88bd00d903fe487895a81bb3a9c4ca403f93b6102c01f80c50186038c06e863118e61b5c36c8741133a238480989c081bb2cac4ca403f807e18c463986d70113243c81b403f962a265201dc3a70f2a1ddc7fc803b0d022eda01dca5710e21b0a010c021007600fc30987a1203900fe044803b007e167407f80dd0042049c17a81010cc62a9a080c03b05ea103c80b8e6b11a5022601f89f701fe037401d8125002600840938e6b181e022443140ff81ba00ec01f82f501222aa474981010b3a399c33485050cd6163c046879b06fa03fc70880e3193903fe07f8a310186031429241018042048401d80dd0b2a00fc0448aa901223ccc386852f020205041264121807e2aa404880dd169d04065c8807705ba30f206ec03f0076040406e8e670b161412080c0210076187430d81270429037630e8021007600fc06e83fd028e072c17a812106ee04a40ae810104990576010803b007e03741fe814702422e443358c3d011a14bc33180bd0436421a0a3ce73049904a638682dd0cd601dc0468b3f03960402090c0210c3a186c01d8127007e2aa410a40dd8c3a186c010803b024e00fc17a80dd0242174c733866b0cba162c5c886690a0a1b8c5ec8cf72126077c14a82571e45048606e81c7007d04060a08cdc81bb187430d85ef004200ec093803f05ea2aa480d884d1b362b2484988e30082117422f84d10ade2bb4680406f821e23b201fc06f004200fc203803b05ea048406e859d0202116c3cd4101807e037429185d30b3a01bc7df802107fa101c090803b05ea1e6c5bc81c90202092c7b141019c862e1c1f140dd807e01bc7df803b05ea00840908595026203743cd837d0686101c297814713e21b9461e82cd0ea90376010803f00de3efc5c1406f804200fc1fe840700760bd40908127102e01bc2e98e670a52113408083e30f360df41d380dd102e00ec82b8e6a8203205c01d82f5072604047e2815c80df048440b8021007e101c1f2803b05ea049c2c9859514322e542648fd30292050c276839300de1e6c1be80dd96823d72037c56f07c61184062804d139639c478c817e807f01bc01f8121004200ec09381e10ba6399c2e781290e321984346865f053a3bc406e84ed0eb9037606e8b1a825304843cd806f03c21674094803b05ea116a0a3ce491d72051a0ffc21f1cd904a60f085cf0ba601bc09080210252198433f865f1de104a6010856f03c2173c2e9859d00de00fc090803b024e0bd409481ff1c822c6a0ffc4ed0496118a094c02103c21674037803f024200ec09382f50252024c16087e103fe09b2101c4fd0b3507fe01d81e105ea16740378121084e0f7c2cd81311d72283a094c3af0f3501be090806f0076008409386b31a7e196c3468e6703fe197c0ae886280df008401d81270242078440b8203025200fc17a844d00dd080e01d82f500420f6c101406f8652399c2ce8127082213b414182e10eba1b941528255041201ba141c04f08ba10843478367139509c613f8d9680df01bc14141298242008401d81270ade080c226812884072da40a582030b3504a6090803b0042049c01f856f04e2205c2e9859d05ea04a2226c3a90f3504a62b781c9082213b4231804d089a0c9c0628101025111360bf8c051faa28d44b44411802a1372138c5930b2a28640a48ffb0406004c2418041212613cc60f420389da416a01fc03b05ea04840108095012207842ce85d304063a4c01f8019093e280479983e304e2196c55343e3839215bc1f1403f840607842e78091012a048401f8e3284e3392475c875684db15bc6c042038242330a0f0c1211a7e0082090c0210076048430d861d002207841018ef70b3a101c2f782f51fd2080c01d82f50242005c30d861d0022006477b8e6703c216740108407024e19b43f082dd043a098434b82a508821d72130c21d047f013412b41278d6a049a101c03b0c3618740908011004207842018ee3028201dc16e826105ea101c649908b089a114c61e87610dca0a6c3c882cb1672087411f41e1804204840f0867f146200ec35d861b0c3a00442f782f5040616742e98e670e320b743ae84d115761152101c03b00421aec00c801704c214cc06c88eb0e32120c346807509e63a74101424b809a1f820f0c03b0c361874090801103c23bdc2ce85ef05ea008433f8fe883c3186c090861d002209840f0421b8756086a0f0c0210242092c518861b0c3a004401d82f50a66031405e81e11eae2ce2130c01900760bd40a58b35074e1f2c1a341fd8d6a1a5a0f0ca0514aa078476d8e528243) (ReplayFast.packedGroup 6 0x196c5a183f51a4508560088013062905fe0bf861d0c360c245c68e5900422b6c7a9417f8c3a186c0108f531afe05fc58f8e5882ff187430d8d9b0022004c10a817f003908565ec8013002201040108f5303fa1a144348e6b16860fd434c86b7169505fe30e861b00423d4c2f7854919a2366c00880130cc621d441d80311afe2cac0778e6b0cb61a645a181dd15c61ef43d68869192e1ae4014903e81e300d45c9403b804200ec554817f076200ec10a821b004205fc4ed822d01e217bc69883ab004240a44d98b2b01c600e418482ab13920d441758d4719620c0c49a8cef1d7e2e4c4a684db097e3672116c03b02fe2aa44bb40f19846272401085ef00762aa48148977136617bc6688b2b14be0aac4b1837f05e229cc07780f1043b00e41a88e1b1a5e07643d98cba843700840bf8998842b1e74163417f8cc600ea021c53d0a16150c33b817f0ee620bc02183f880a736bc4bd403b8042014c01d8e7483eb3d7c55d41db9312040635089bc8077186c01d810103b64142080c03b0202014c5d74101874e040473d40538cb6014a0e3c99b12de265c76d899e81ff266c4cb8afb133d014e01d861b0042014c093866720fa00640ed80ff03ea08941d5844481ff199c16f821d038e085413082570e1e0ca422483ab1b8e03fc3ae4215918e081c16582a50f221d6a0edc01900420e9c0a58889182a32fa029c0210076187430d866703b6014c0af821507562224280886b1b99085601081f582be07ae5cb8ad882df25b471b87ae82bf057c4b74053874e222402982250cca1112029c1e1064e014c7ee90431c3a1bbc85185b30885014e0298573115a07240b78179068d076e35b81da83c3266c4cb8ac7133d077e2718419161608b431b40ed855625d472a86e715c61eb43de896d07de071c4a08029171207d40768c3e839725cc3b382f11eae257a0bfc2f106fe03bc186891b0011010e5aa8d091616170c16a8cf88077010c4e4803b008602260108e74807715e401085ef007610a4021808913b60e9c0f0869913321aa444d891111b2271c4d9894d0a0234d47e68d311656272c071810103d619840e5817f03be136c3978ba70c6206fc2d889351d7e258c07782151c360c3454d8adf078207645034215877a0efc5a9874b03d21b9434684051df1078602181e1138d077e1e583cd03bd078601089db008615e42f7803b011202a44d98f9b0bde2cac0718d310a02354c52f802120520e9c21481eb02fe072c0f084db0e5e2e9c20d86310e9a0a341e085b1142907ae16286aa83c32cac071850102fe072c26d872f174e36743a681bf077e253449a830d1d7e258a0e5c0e31a6214046a98a5f055619840bf81cb083a0f2c64b81df811a147c0a589e6839720cc41b87c11efe065470d8c9082ff0ba41918962815300844cc408993b6277c73a82ab1392271c8148999137a07740f886e710ae1ef466687ad065a14046a98d3116562cb44d98f9b00da2b7c07687df107232f4134872f0111010e021803b0042196c054815d0d36265c56d8974815302a40aecf2b028f313c4bd40a98bde276c81480a902ba0aac0a3889f11ba26fc4bc8ae90a023e6c698835105d607c40fc8c4d15be2824658830313d2032c83441478556051c0bf889711aa25d44a58d35196231e40f58c3f0e5e36720bfc1dd1bea3a6c71b40a98556222c46489951336265c4b780a9199a32c43198cc10c61010e32d83a70042276c2f780430d32199c83e8a77058a1a5c20a90750d3634c44cb4043804200ec21489db055617bc8148043133a238445189b71e56273c4e09075189a372c66684150642007c0e38950808700842f789db205200ec02180a902ba16c40bf88dd137e140429e8415003e253c0e3c6b91799007e0fb8ae5003d05fe01085ef01520e9c0bf866720fa29dc1628e2682ff00842f780a902fe1404594851f01c60314438814b018505fe35c80210bde02a41d3851910e2005c00c814b0d22111465f834f06062244830415d807e051e28086b9043a388a054c429111623244cd89970f5a38040ee81f1192e0fe44388e3f1051010e01085ef13b60e9c3ca87ab020202a4333907d14ee2cd412f82c508ca1a5c20a8d31008504a603681dc808726544cd80430c6102a601d83a70f2a1eac01089db0bde040435c803f0c6221c405480170032052c3488445197e0d3c7f140a9874e21c453b8b3504be1194021c6d70e821b6201fc9b5136237d44a4403b8042276c2f78573007600fc0908977139226cc1a882eb133226241818ab716aa138c06285190c6e10fc0d88043126a02a4594403f8042186c2f7803f0b3a196c092869903b62a4a092c9db08160374814863118e604940ae8147025105764c6842d20e9051e37390a4825304a40a0c98d15aa2702094d0a518b6228433c41259fea267201fc03b004200fc3d58d4f0cb62e5c79f869d11ce037e56c899e807f00ec01f80df0f22196c636403f8cb6186c0ed861d0076008402985730cca108c34b8209044a0c9c09288ad007d04960e481791bfd00fe5cb86a51fba2814373803e81bf196c30d861d0cce00ec01086cb01be087443886650f062e8c241859902820dd416d8fea81bf1b2c10e85ef0dca2edc6db80df059603fe14d828081bf1b2c34c8573049e094474f88ad172e281460d867706a23dc4181851920dd)) (q (ReplayFast.packedGroup 6 0x11741f28cc6844f010c01d879b07521a647358add007626c4562859d2159073e34c803b0f360df40108969138612ac4fe86a11276263c026842109da38a422e41278042276c00f8089024a04bc62a81250cb600ec3cd83a90086073c56e8a5f0a020df448e8969138633dc11684af024e146c33d86770a3e0a4464889e905d22f7417f83c2824f33dc4b4837d07ca0fd44c781271cde108427689fd0cce1174113893a839f26e456389b0824b00ec3cd837d004226544cf899b12b6322c48b865b132e049456286a30d4216744a2898114322f7c10c8eba824b12bc010899b133e2324480888b0af2265c07f86ef158a19dc1b4859d0b6e28645ef8a0900c62b7c0e78841160e11bc1168a2b056e1b5a044c01f0f5600ec3c9401f803e049404442818042395a130c3cd0a3d093e7208e18824b0494125c03b102d083616a86ed0e9104a66ac8a5f0e921d1c6f787b0824b007c0548b2512c5007e01d8a1f0042007c0ae865b0042049400f803b008608347208128805703cc015420d8042007c01d8a1f095e1e6c1be820d15b6092a126cded14be2b5c0ee87ad0f7a2b647038c948497222c46489951336265c0ee82eb1bd20d44665885b166e0c0c3f18cf2841b276c56b896f1e4e25cc44188c112f225d47a78e55189a37b41068ae307de381c03185fd106e1074698412982523d4a10ec7d7140e03bc0154125803e04920e5c2f106fe14045f980a3039508360ee8e070d361b9c42b87bd15ae14046f6820d14121cc405189e8841b1b9c5ad8de70e9104be01c803511b504a656d8e58824b010c01d879b1a560eba00fc03b102e196c00f40538d4e1aa44a1401f8042010c01d8a1f04da0df41d48125025210a44ed8053025e246447088a3136e273c4b389c112a2093c2578ded0d461ef46668cd5003e08346cf412f8076287c13683a9024a014c097837d043a23544b089b1112e252c8308de918ee367466a864704990876097803b143e09b41d4812500a624fc010804306fa04a428089db154200fc10e822d1aa6092c7cd82e91fc6253c5e0830d06c609361068c3e825f00ec50f826d075204940298021025e3cac126424f87523ce4848424d9382273c7ed8766825f00ec50f826d0752049402982610042276c021837d0252053401f824d168623544b089bf112e252c83084af1bda191c3988c77025e0c32126c37d043a12bc1258fe312ca253c6f6864706c60ba434f8bf32091092e3c986e7050e28640a587790b360d2c232825f0dad08761d48f39002200547e8903e80a7010c01d80210d7239ac33284210cce014c54341299ea6266c4ce895b132e077478e8cd504123aea092c02104da0ea41be803b143e276c0218281024a26dc79589c1131a0fd435087af0816147c0fb81f905fe16c41e2862f18e210fa092c21d004200ec50f8125049e010c136837d07520a044ed80dd1ab2316c0948b43137e225c4c384af0a0237a411681fc8253008401d8a1f043a276c021826d06fa0ea414080dd18b6049412580ab143204a42ce840a84970ea401d8a1f00860a1c1254125824a09b41d4837d0076287c01080430502093410e8021008600ec50f826d06fa0ea414089db01ba316c1d48e6b0cca00841be8a1f0506199c04785950b3613f4055859d0d2e102c104812919aa2582092c03b143e008413683a906fa010c1408125049b2c944b341258042010c01d8a1f04da0df41d486990502276c14185950b36419c2ce85370baa3fec20582850906104c013824d095e02ac0928c5b025224344df89871bda17f439883f1141504a61fa898b11fa37b4094428382960a0c143c6650cce023a141c3a91e72005477a886915c621d2140c88b120223244ca8f53133626744ad8997130212bc37387ad1bd23f0c1f986470f6109b601d879a81fb098407e89c084c31aa46b64251843a2704350898c849f40dc586424d932a27b44d8424b959200540098869168621d479e801c80a70de424d80530aea116210ec69b0d0d010e10e8043049607d60fa89ca84970874054422d8bfa37ea10ec021008600ec3cd8cc30756196c331821b90d61ac20bfc99f12de0d5c33180fe8087010c0bf821b007625dc28089e51d26258a0e5ca5f039627a2076cb970a0224444d9897712c60dfc5cd8647195a3764076821d0a79086e01d8cc283fb3474120417f808602a2029c49b1dad010e010803b0f36330c0218a1f13b605fc02985f90bfa196c28083ab06fa0aac2bc8871015603b44b38957117a21fc47a896113d231340e5cded039503b62fc85fd0a02297c6a98ded15ae1f444f487d70ffa04ec07682f114e608540fe8ade842b0d4c1e18287066507f603085b107d6074457441cb95ae1ec45048353078503b64bd89750d363134504828b0dfa19e2029c17f008600ec3cd83ab0592287c66180210cb614044ed8053189e255a029ca5f1a62190c20a86630d2e1a640298d31082a2cac66885011aa62c7c076897882ff010c280803b0f360eac1be8cc312be25cc178830f01c6072a021c03b0f360eac1be8a1f19861da401089db0af226544b7899d12b60bc432d89970a720bc4464890111161a6c187817f008614ec3b3417f8dce198c4cd403b8076186c30e8e190076008430d861d1ea62b240098d9b002201045ec866302fe33dc6e78215003a07f44348e6b0d32) (ReplayFast.packedGroup 6 0x114666b8c5681b30364045427b84f60d2a226c41f07fa1162221c5dd1d49023e04789a4885b215c44b408f8d3626aa046c50913c9022e045808f011a003a213c37d0c8910861649070883712445c44413932e1a6c4ce44118ad6339a073c2f10e8e1d2426c8bdd0722039c4f4440f8ada0de20b3c1f1000a0034180816718b909863a28ccf04c107fe1d583ad03fe003a01bc035006e2bdc45e43eb8f120af43c643bd8aa618ca093c00f0c2e1e4a020c22d14ae17841b9877e80771d0c1e44031875a003a00ece430f290056295852f0952321a009c9870dce262a008cbd7132d003e0078b430cb63862007c01300220054007801d1c32198c01d83bd1bea40fa007c0311d66007c4838013002a004470c83bd207e196c430804111521e740078a2f03ee0c0445b834f155d01061de903f17b2004c00a8011008238643318697081e00ea018c013002a004441d8827006238ac5ec812719ee0fac683440f8d321abc80c8860824f3864331801117b2004c00a8e2b1c320fac1de80410076103c3968697024e1a6435786b510c221a45308a6910962b243d18c8f16960fd445b440f87d61e2a1f9c56b1b510f6e0f8850f0ecd0b9615082e4877b0f6c1de8eb2814b212424c8adf014a16fa1f8c5090c0a312429e83d308e10fae1be838b064622ca1f1c1b916cd0f6e715801500262f6400883e311661edc0098011002a0f6c00e8c111ee600ea1edc3db1c310f8e70c838b002a004c00883db003a198c608803a87b7004c00a801100822f6435b869687af168c65143bd803e241c009801500220ef21e0c59f1be10ef6284800f0ecd0ec61748e20875f1cac2ed82a7012d0de62ed852e86ef1c5c58943618ad6176c673435f8a161d9a1acc5d9178d033e067851c86af0d441758303018a199c7be4343935e34dc7df8fa88673241400f8920866717ec2f8896b003e2572193c2b7003e0aaa190c26506690c667378e2a862b14044ca42f5917e0b9e00f828685b737dc4b442cb86fa0d14164ccc91f762ffa163c97516ba25f2160cc3912d10ade61889d8855726944d686ef13510a3e4c783f513850a2e1c5895c850f140439342839b4236d41a342818bb629f2136c1790336072212ace85068d093e7d0895e849b3994579896684971bec54f422d8efa1dec1b88ba8844f281c1b28ade843b3e8c4d0421b8c42007c3124109803e042210ac503135d0846108880f10261d14041850b0bf2106c29e41cf8f46362205ac18b03120c3a010c9a11dca271200fc1cf004202d410a801f14b216744fb401f804202d4207801f0f4208544f8865d1c59049e00a8ee8816b007c01080b50f3e049c0eb86630501085600f879f0cc6272a0ebc66312ed049e00f86131552049a05ac01f0f42008410d89c9003e1e7c10a85790d9a272c4b180b505e225da05ac97706ae0dfc1af8b9b1426245c19a833703ae02d440c421b8cc6008210acaa90cc61732105c81b04d1071e2688b88804300840e7415f8dea1bdc3e740ed874a1e5a010c1c702be082c010403b802a00440098874804325e444f801f0f42273c48a802113362e7c30985790ede34f437c86ff115e00ec3e787f7101603b46ca81fb16661e6a105c15f0416007c3d080211e56007c3d0814683d702645d2874682bf057c0f589c6841f15344cc41eb82be007c3d0820b1391057e0e38b6102be07ac0498e091fa5082e48581c683eb35445c441eb838e007c0af81eb075238920f5c01f0f42414a0e3c1c7039f2e0400f41c7803e1e7c4e581c7003e1e7c3d0801f0c2600844cf8c2912fa27544e888e50f360df432d8751049a270a0e3c1c7003e184c40b41c7803e1e7c010817f933e2c944b4415f803e184c3c9801f0f42057c7e6801f0f3e272c0afc021003e1e7c3098cc31d26196c0f5817e824b2e5c3b340ed95d225e2021cf970a3500ee1af901506c1007e010801f024a082c1d8401f803e197401d812500861e6c721802113b6082c54680ed025e25dc01d879b06fa12bc50f89b314be140448889c9137a31346f68cb103e903b64b7837d02be071c07682eb06a221640f4832506060f14166825504ba03140d88319009a15cc75b40ed932a332c4964043803e010c07641c795d225ba021c03b0086198c12740ed803e09b40e7820b0cba258c01089db024a00ec50f80431b7204bc2cd846506fa25dc5398043075e06144e48a5f0af2071c10780ec8417198c00f41f58f6221620e7c01f0042072e3318998838f297c48889b312ee27244b18fb9137a37b42808c4d0396071c1f78b1907ae2a6c20d87b0838f0bc418780ef0f7202a43fe813b0429049e18483a51646082c5c64125803e00ec092847d0b36052c8074125824e0ea4092804315920ea467b802115ba322a093c125003e198c81741258076007c0218793089a198c70c847d13ea40cc3ba82750dc502a63e78adf0f6a08740778d868113281c3da8adf0ff6098c1ac813b0671007e00f8021015202241d840a98152007c0448021024a2aec5e985b31f3a0d5c3b786ef0cb626c2092c0a9003e022456d897c8153007c04480211332008432d81c68113092c00f808903ea02a2044c021003e022432d821a81130224010801f13b60494093865b008600ec3cd83a90d3239ac1be81cf044e26d44b289bf13fa1a8c3508937129e262c026842109da))) (q (q (ReplayFast.packedGroup 6 0x2e4171829f052a412c1a5837d0296298415541458ed215440a282b7003e0aac17185a3052a0a7c6cb8eb8828b1da43c287a68053199460c861d0d6a00a40a28ffd001d05160a286670746053a0a2c1850ed20d5c1aa8eb90ed602e415b801f05562894768855081733ae424c876b0ed20b1c43383850c1a245c033c3c3059e194a014c61d07e61da41ab835518321ad437284150052019c27b80b904460c8c112800f0eb21d743d082e3056e0a5414f81ad028a0d220d6c367035a1bbc4678978835b235444b890d1f1a341a05ccc190ae213dc35a86e50172391400740b9838606b45b0865080cf0d5c1aa855102060c243b4855316fe0aac00f82b70c7629a46b48bb30a8614f401a80b904720654079850b0fde1f943a280d503d900a620a861d0ed20d5c1aa861b00ce15442aa8b7f10ee0aac00f82b70c7635a45d985430a7a06d432180350172142c38287030d4600a4031901f0cf5019e30d80670bde306427b841507e61da435a86e50ab21d643d082b70f1a14f41be850906460aac1128615001d019e60c84f706ae186c20a83f30ed21ad437287590eba1e8416682b708ba18842b5862f06fa019a317ca61078e0aac0d885c70ca111762ac85010a8235a406780e90c1a1784329838d078e0f0c082876b0a390fce1f98415083e148c30d80e30ed215642a085090556150c00f82b708ba18ea291c667201511763b485010a121884155856b0cce237c6b143f38cce0fcc332803c87e7306435a866706ae1b943b486970cca08948058f9f001e013c276845d08c21d741718075167a0fcc29185511aae2aec2d182aa86af1da43728c190c5e0d9c10f86670cca00f419183a306ae0b1a317c21f1cde1ad400782df0eba1d6c27b87a704363a4a0dac9bf0dea1bdc486889718321cfc3b48bb300c62b7c42381b509ce12c453c8b7f064d06d648688d5137e1da431886370b4606d4155801f056e383c57342f385e61d9a21bc5570c7615445d98c7b086e327c33f45518c5e26c221bc63b0aae126432187890b7219fc0408a790e6e299453d8419113e26fc28685430e0a1a843e78551086e1fc40838675195603ca33fc3eb0ce7174c329c653137e1c1482446538dee1bbc823463b8bf63c1c317c6ef1369189630788ee8c43266c37789968c3b262c37789868c3724dc37789328a431ad427687588927124c0d1801689273e7c0d18018892318c431984931601042635c8108887f018424c849107223284584404787ea1a842b0867b15aa07dc0fc81f1191a1f0c56f84990926148421f80d1008d18661748c608c17182c56646179be2146c5088dbe8a8b038c2a2424383e2090c6c846138d8219322fec01f12e214243cf8127024907ae05181ea8bd7130415987d68b7b1a8433b40cf8b7a033a2f0c5bb205a04ca2ecc6fd03f227ea2e9c38f1761173e39a838d0f15173610387928b7f06fc53d418d8c02063431945b185de032c18242438eca090a2cdc79f024f049c6a78455840e1e5a1c8c6790cee07c422a432185e21ed43a287db07220c82218c42b0862146a2cbccad14d908160d382048b231a6c5ad41cf8aca2a2a085c5550215053e0a29078827f176c0e7408b827e022a0a2c1450115035e06b808a8297052c04540bf817e022a055c0ab0115006600c814e82ab00640aa4017802e053a2c7c953168e263a2c6c9470b5225122c5c939124a34bc49445758b3e3dea2b9d07713b115264dc81bf1275049e6a783ad024d14ee465896c825f04bc46445378a02153453240a58b760d9c58887d7164e1ffc05281c08a4b1e0c346834f17dd13fe31485f109fe3bb2282cd150bd5058e0b1816b077913ee32986590c2e13ea27fc01f135513f63bf85e517e113e6071802e89eb01fc040873a89e706f431b44c3994a2e54261804d1ea90cce199895e89bb0d2c65f827e89933a045d587231b5912de4d889b50dce26da235c46b1cfd1286284895c893f14244d7449b955e176c71e837888df37244448d4f0061116e175894088970e144b840c38186022a224c64d001d03ee175897e807b03ec01e4215842a2682223c4b904d2206c41680830c162bf21dac0e316d90d564a786ef1295089e0068885044e0c1a1a9c98d13163eb4608434387020e0c1a9835484af06b410d42498e462ea2103c6170c32003a0d4cea10ec1030626681ab001d02f635b8663043e199407b8325127a06a419180e31d4603ec06085590d2e105405e897f06a2116c2a082f50a1226bc1a18203191e19044f740bd843e1adc33281a90646198c07b8325127a3a8c34b84150ab2030405e866701c640ac6d082df1ca2081c12b844b088e14c417a854083530df433280f7064a24f410f86b70cce06a47378249001e0b7c1d0897f06a2305c4dd84f70ec21d743d186e511ce2762124cf7d0746031458241a98cca06a41d1835712fd06a64e2866501ee0c9449e866313a62b1c4ec80510cce0df410f86b70d2e06a412b82cd05be0ed46d88d1f137506a635b900304922eb207bc21f0d6e2eec74c81a91d46199c34b80f708923a840288c13040e0962224c21f0d6e1a5c737800f05be4114387844920061d7222dc9d9056e1dba22cc885060a003418382ef06ca36f20cec19f033a0c8a22ac74507da2822229c3a119c50ede06d81810a5d07be0f78346834b0d2c1a281a5076d) (ReplayFast.packedGroup 6 0x28dc012835d0ee2239c24c876705221f4c40d86290606145467d82b70afa000c464815f04d50ade51b88e705220d743b88499004a164415b835d0b661dc2144c289202115564d582331339057e47385130dee0d7457d87710b3a1264314859105d6292451b830306b623fc67d80c502be0f94640852f1016151c2b685b3000600cc45a855503f516ce17585b48627313c1ae877111ce126418986290b220bac2f68ae914920c0c1ad82910a2a33ec3e788c90b6517b628983130c520d743b888e7093216441758ae914920d6c148850919f50c4e189801f06ba1dc45ea85ed07b517de32e89a88bdb0d74512889311a21dc42d788e7093216441758a3705221f3c2dac7670b6715f428781d31e3d0f6e32d89a68627007c2c8835d05d60f6c44789a311ae2fe447387711b262bec24c85b314121f4c3e7881f10361f9c1818ec506250f6e2c8835d11ce1dc46c98a25093216bc46888930f9e0bac1ed8ae88b23027c04e835d079115561ae82eb0606031455b80c711ae2bc41178ce5119223542c888d10072155446284070ad612ee25d8aba8b2318a40648a250aeb007c46645558d5a10ea1e8c3d10ecd14462ae8a110a36372c6de43fb864a0fea283c96b164a268226dcd190436164a25dc59d0a5905b60b689d90976271426d865d1ec9136e0b68fec897705b479a89d6893f1dcc64b8489883a20c41fc43b38bee15d21cfc4db042b1cbc2c8416d872a05b20ddc5310cd210320b6c9d302da26ec3d480fb037626844bf835113ae082c4e287ad06060f943b380c51c06127a0ddc97f06a20c0c065823712fe32b4574855d13ae248445588e90d3617640f8806d0376167433b86e50ef506ee315867682db1ea40b689d30376044410a89a113760ecc2ae839f13ae147425d80cb091112ee08880d3134112260dd8111042a271434d89a11376157428d89af065a248445588e9189a14742ec82430aa90fb63b282ed1b7a146a088c1111cfa13f21cfc16d0cba274a0b6c9bb0f520ecc0b68237938a082e32d89cc82db275c373869b124222ac47487ad13f605b41968921115623a43b3820b016614442838303135e26841a785d10efd082e3d6869b0ece0f4437389fb03e207e46bb87bb0012206c411882f0416186c1b28c9b037a0fe41e4856505a22daa105c237091217b20b6c1f103f21b9c19682e905de0bf417c816d0c3608dc1f684890e621eec10586d682db1b9c19681bd078a0f240b6837d05a204c40c8834d073e097c41286d70da612ec04143b3865a275c49088ab11d2167474089c502221dec3bf89d30dca0a9c1a78e851ed2121c25489fb0f5a07e40f885b5134223fc177861b0b4a06f44d78e0307663ea472d8d0f0bde15bc0e789908c371f4c3e7881b0f6a0f3c6e985ed8dae1cc413445b58b6a14646c1806c822304443bd45558f7e1f3c3fe87b5079e064a2a8c0d70a6114862e8878289d324e4581896689a726a42d4899a88bb0df43ec44518a5e14ac06d89f91d05110642384e4886f0d141d184278742003a074c0950122189a072c0e901ca27aa211c0950122086c66143f393561cb44d4419981d206621d6c4410a590e5633189cc86af29844eb43558d722ab2197c60b0fae383c6bc43279a1e0a0a189c0d5000a3dda124c77f04921df2171c83f153a2d1a082c5670be22db408283bc859f1bf44fd42c78be6168426986308583275470a89d0856f16bc3e74293925e03444c9422b8a12181c074853e84070e3c2f641638be2168c3b882930aa6142429f8163077a33fc3b38583031202dc56f832f1d9507b62ee8d88836b16bc5fb4029943a1da401482c1183206d42a88203056e0aec115837f036a1da410182b700520b0460c8551122e0aec1158aa503da2b5c5148a0910023ae43b58d17078a03ac19842bb8f4208d65cc85cc840700a48268917005241340f68a6f040601e403d8652840700a48268a2903da06d45528a0910021da401482c1209a1e2c101807f05760acc1898ddd078d080e014904d14de07b433941b58ed200a416081b515320ada0dac1b5065a1da42a981ed003e0aac2d1877119fe0a4c1b585f10a122db43198583047211420dac7690c523ae40da85a3064d06d63b48029058208ac17883950aa20e6c537878d03da306439f86010ca601546a08203036908ae4bc82038dde25d20dac8dd1561019e0b28a9480531da403382b7005202e40da835483db1c0c37a89be836b174c21b86290d5a155c55d8657093206d41c681ed040614dc6ea8a390eca23dc63b890284072aec24c86ad0cae08f41b38c190e7e1f5c32988291086016c45787c902ca13a40fb83c9046a2fea0f6c4990a1216bc5328652836b2aec24c8769122e08ac537878b0e72194a05cc067005210a460c86e50d6e06b43328bad0172108a033c02918321da400f82ab036a0df41d683ab074a003c2578067035a105426687930f422dfc2a840678aae14241aa80671d72181c3b5853f03120f120dac769003e0aac60c87950f423b542a840679d72245c3b5849900cd06b635b8145843e1a5a05cc769056e174c01487690aae0b3404a86670cca051405c8354828b19943338769043e1a5c266814501c63e7c01782030555051610f8427064500a660c86e50c3a1ad41ab8029012a148427686670cca1d740a287a10ed20adc1aa85d30173)) (q (ReplayFast.packedGroup 6 0x148409681c9033e066c36082e1052e0a8c1a487d518fe25ca360c0750d81148651889e1009a151c4ed817b1b8a14a425d8075018a154c2ce852105c21b0669686b913650b8636082e104b914862a989db03d20a5c15282a315763e0c2908493060a0d2c3ea44bb8b3a276c5d581a395763e0a0bdc0db02f6301a0cdc19b034604b214ec367060e031433d83e50975096e12c829d04b502962e988af0a0215345328abb0b2227c41c680a480b31ad402c8eae8daf1ccc11b46d591861f32365c0950122086a262c8350299117e203845f08c6131452141fd837a06dc0fe46c997561de479b407b8d7e179452b807a8d870e9484a8a7e8d671dd47b589f8849f24c44af80eb049d0eae4068236862f0c5c0614031875600c2358c1451ab51abe35d8cea8d5708ac0df8621078e0d0c1e4426784ca099c07246a58cb63ad234ec69d001d1a7e24a816b07591a761d1902a8d2700a44f8468f8ae63d1208ac11b022a14c2343cc3313a627144aa901913b11a16330865d029d1a0637b86f50139143e2c485850a1e169405d467f85860532339c31b0ff90ade11e809c80ff051404e405580aa01fa019c03300aa0ada32bc0550e0d144601980550a210fb602a803307d9011e0198055008d10fe0198055087d0396019805501c91246019805509210cbe0198055065d185e02a80330c2d029602a803301490c860198055064111ae02a803308d50e4602a8033072117ae02a80330bd5111e0198055088d09860198260868700cc1a1424b80aa092a0b3c05502cd089e02a8033044d116602a803308b1039e02a803301cd194e02a80330e790fc602a803307e1190e01980551b79084601980550421022602a8033011118ee019885a815300cc02a80a880870154019804283bf015401981de825300cc09441fd806601540fe40f180aa03c2317c033160d09060198055048118ae02a8c8880930154024462380aa00cc7fb4621806601543d8461d80aa00cc596461b80aa3b7a2afc03300aa157a2f6c03300aa2c422e6c0330c4516d60198055151d16ce02a80332075165e02a80331561164602a80331a0d15d601980551c1d15a602a80331c15156601980551c75150601980551891143e019850e89af00cc26b45238066357a036c03300aa01b225ec033097914560198cce887b00cc646443b80aa00cc631441f80aa00cc2cb43b78066015465d43ad80aa33ea1adc033187d0ce602a80331a1500260198008863700cc3dc431380661d12161c0330f6908f60198a06846f00cc02a89e8829b00cc02a87da828b015401987d6825f00cc02a87c0822700cc02a87d0810700cc02a8082821f01543df410d80aa1f4a031c05500c502ee02a87ce81430154504409d80aa2b7a03ec05500662ef203cd0a1190a252a01cc837083900de604899c806b26ac2d4899c806700dc03c88b5006623a400f88cd0a12236401a80390a82155c462865b00fa22e410f83250d7207fc18d409b8ada1e7c1d785db0e5614ac1db800b06e901e601988e9003e23342848078806700cc45c88d90cb601f646a86a3047900ce46c865b11aa01f446286a111b200cc45a832501363a62019c8d500fa2314350812f11b200cc01a80390ad210ec08683e5018a2fac4668e0311ca27c433180b8813704bc01980350072155c21d843d0136150c5f583e509a223442f788cd0ada171c32881130a5901f646c809d083e028403e8523116901f60978033006a00e403e855911a215ac5f5810d119a03146b140a191b204bc019803500722b8474c837d064a22d403e855914c22344466856b0b8e150c086810f0bde03140d883ad0ca1027646c86b90289026e01a80390a862db42fd857511d101f601980350ace320a03dcceb04022eaa03cc5591aa501be330865f0aa1016635a876105861e5202bc091012610dc0d2405580de23f42ab8339121201f403d807900b2015402b809d208e1a841898d7b1222026c1f288ed0ada027e33386650aa1027632d891080df0d6c03789191222027c03e807b00f2016402a80a100ae196c82386630d364124373874e80df02ec4788911013a01bc490409d89ee1ae43d0864d0b9901be03788f507162b5a04dc06f029a23d2037c09f013a08dc1e3837d0a2a02ec478809b013a0c6c191832500dd145605d88f100fa01ec03c805900aa015c10f8c5087f70c6c1fd8322846f1534480854706b6027c04e8f99078e08dc1a7835106fa247447c85db0f060d141a3835d853600521adc9090673154c19c406f81c601ba19ccc590be217ec19c4313920223f43508d4a817701e403d805700fa015402c80bb18a10a262fa8922846f0d9c7cc419187fa14aa0a6c09b013a053205dc05700fa016403d805500f2196c05d904682bf00a43b6414d81d6043a05dc22f0cde1a8c0a6407f80fe16bc2d687d280ff1dc43b6836b0e061f4a001c31302be000c4aa88d7046d000e6b380031ace08bc189815f146e00942c8835d05d626ec51288e70ee20a4424c87bf0ffa1d9c05d807f000a074c66c415f83220d743b8815f18bd06461ae8771045e0d6c1758767070a02ee1ae8771146e404479881d30afa01fe51b88e705220d743b884990b2200943e9881b0f9e202c3df87fd05d607ec57d826b017604ec03f819105110ade01287bf0f9e1ff46a687b482bf0d6c001c2eb0b22) (q (ReplayFast.packedGroup 6 0x196c4d241d183e227ea0c3c389046d04ee10387aa8167251c14983251776269a057c79f046900ce1968003135a02bc225837f135e25742cd81d1065a02bc22589af04620df45e583db134602bc1c0838305d60d441818ae903a2223c4d281f103f204ec0b083bf06b61d3c12586fb0fbe1d9c373826b016600ca09dc9a3111e0424633841a815f0d441e282eb060605840e88d2f0786386c574888f066a2cdc0e98187015e0ab440c813b0ff61ff4405810f022607ec26a821483a326ac19681d0855f2b644c942318e7e0f6c04741d192e2000c4d681d10bde287c108c97105d60d4418189af0896183c1e183c5166e058429180af19f907464b88003135a0bac1a8830315d2223c1088867135e0b344ae835f173a345c5758b0303a203bc0b0833106362012108c9710422000c4d68867059a26ba108c62906a225741bf82f1111e04246578ae906062e741e18cef03a208c41578210859b1e743ca8a1f0062131c1be879d08de268c0848971111e0bac1a88de915d2386c1e182cd05721d8437287170d32269431d86770ee6027225ecafb096b26a4250c663134d127e4d2801f138910d60cb8b2a886729940a285e101390ea62f78c451cce34fa19ec52b0a5e100c06c8076810f151c19e80870ade15ac133c33312be2594133836b92ce007c250895d12ca0dac5f0896886d7259c493801f12ba08ac4b2878510fe06fc5a6859d0b4a16845d386370c421aac1e383c9069e1e0c372836b0e620ad4369436b81063b72146c39f093e1eb2133c01f094210cc4af801f12ba0ccc250887f02c7168c2c0846702c5021e00f828d0942021c3b382bb172d021e00f828d0ada249c4ac833d12ca25742a38967010e08ac13342db8e6208da133c9690d4e2f9c00f895d156a16bc2d6887f06d6190416d879b1a7a330c1d480a1001e12bc31082370e623aaa043c959003e0a34250856d067a2594745872b0dca0d3c3cf86a7124e007c4ae854710fe08ac04382d104ce1d1c68e84d90c4206e45a883c484cf1e7c43f80a30f261e5411a85ef06fa255c29f8cdb04ce1724072428d8aee0cf44b2854702060ccc00f84a112be25644ae8b6d16fe258c20c828d12ce196c4b08abf08671d9c2198968851b31f443f86a709c634240e781890ff203cc07887ef0e620a3405044338f3a2e5c143c287155d058e0b18bbe88370d6c31b436b846a0b6a1b4cbbf0e06058a19ec66312c50b4e66f852f0cc2035a037c56f00dd0ae67098a1e850f39f473d41f587520e9c007870b143e132c371833d0ef9062e53584fe820f287c3ca81ad099a00c2040c0810edd02d61c480b50789020637c89a50dd21974269403b85ae191416b80810d52106c51f8be500760b4c6ce8b2101421dac40083c9031607040838845097a12cc15c8ca909c9041e16b86a9010200ec590876b0792062c20d8a3f05a602844008be50382040c04e8d9d050e0ee429e853f0962041c0a282b9165d02061b58faa80770af4354841b05ae28fc5f2803b010206540c5819707120f243b58369171207d404e87dd096a10cc21a8542896b0b5c354821288371bfc20d403b857a00ec25a81451a7a027225ac993098212fc6b4403b8d5216a401d84b502062e24380809d028a130425f8287077214f201dcbe51116264c2d685af0db212d45c4876b0e0200ec0508de0896b1d0425a876f028a0da404e46d985ae0b4c59080a10ed620040e083c88d830ba41818e1b15e6305c05d80ad1a490ef62f883bc8bd3000c4bb45a789c216840df86388aa3020c41145258a66031429242018d76101c2b584f70a52118c100804e8a5315ac2ee8ce68a43272c5df89b2894f119c2d38580838b19640d881c50e3a1d7c3c082cd186d0c9e39b89c683870c9c29781c30a610c3e1008cea8387129c2f48175143504b6056830e81f3070c07c812c88e3181453284bb0b0629ac09c419388e2064a27fc0af02b604e226dcdf912b10736042889482ef05dc0e644c387ee169c58c44bb8c160fac11b434994f2051481a42e1901208da0e4c4ff136d068e0b9849282f7032c06982b682a71ddc153817d046a0dd2084c54d13c210a42a988930212054c1e5854713b628c403789b107fa14c406281f70d46290417682ef1aee19ec11e849710520fe20a9c17b0b3a04242a98a3113b627842a381c90faa01bc4d886a303ee068c2f28153178a15420a9c5e31756174474281531a2507260bd855313b607242e88c611345072608485531462276c4f085471f0607244d8806f880e01ba0e4c1f706ce0c020bdca3113b605ec06b85530cce26ca0bdc9db0a8e14ba084c54713b6154c4a4817b146204244f081c90aa6151c4ed894902f614aa0e4c4031ed601da0cfc32520160c7a084c553129204247c1854713c2276c0bd8ce71362067c56389b4833f19a451889db0cd6035c2a389db02f614ba0cdc663136504262a389e113b605ec6738a31009a066c0848fa91a6e0ff406b866b0986136c62085928337154c2a389e113b605ec67389b11462067c0cd89b4833f01c403a8e89069e3a1433587d511fe14bc1fe80d68337154c4ed8547033626dc6be87ac833701d42a9871f16261e0c7878c451d0a219c4b9417b8aa6276c518817b064a257c0cd85d10c32268a0cdc59d034505ee2a389e113b628c40bd804d0aa6371406285290976) (ReplayFast.packedGroup 6 0xe7c0a642818dce0e22124c3a5111108fe157823b8f3a0a1a118c78303eb0d1413a8baa83db1e740fa8794838f065425a419d85de0b0a0cac9a70d9a0d9c3b4865b05561dba03ec07d0bfe08da0c8c60109ea1e2203ec07d0f1105962b78152818326a42ba8788817305cc00b40a580560422040c081135a0d9c32d84bd13490206040802b0d960294060803312e20c8c33186670171030610f89470412029444489ab0d520b5c11d81f703a502e63328f9f205502961d282ac8103205c156405d8ac201741b28c9b01a60c1c3b282ed05de147c28e83f507ce059411e83c9100e0b5c0fd40458bb215841fa80471a8a147c5c280cb087e186a021c14d05ee0b0a015c081135a00ac05c854d0a020294447803312e237b402280c1134a010c02085df0e421e7c3c189af069e37cc1e283c30c42183c0c4853e8183011405c802b014a15346f680810a0218a444785d90c36364430b40458172029439f84870086269404786fb085d010e052803312e202044d68e85005609243cf819d135d00ae02180a50e7e00ac3d2837d008a1e6a059c195086900ae1ed80430f3e26bc1c7838d07161da405c80a50a9a1404314888f134a02cc2ec86fb046a028430d87ef046e2b0c508802a8167010c3cf89af071e0e3414580a506fa1cfc4d2808f0165010e04089ad0462010c0c88ba880870df402280430f2e26ba021c231018202044d680b9014a0df42a685010e7e18a4447828b071a0e3c2258e811d0a269404784870bb202cc11a81c703da37c450883ed008508d62a780d30cea1162059c0b9014a15342808513111e02ca118c081135a08c43bf40b383d605140a6867903e207dc05981b0846302044d6837d008a08c2060c081135a0df4022834f018208c65d4879906fa029439f89af08960d14600824904be26a41f98a2d134903061a780810efe26b2040c3670ee2029405c8513010102964d580c112ba02944d781a18f42049a052c1a1017218a444780a4842710f43b382ef0c86084677f851e834306844d641ed8a32221430d41c78a3619ec0fc861a834303044ae89ab0f4611bc4d781a11b62112a0d8c54d1be2221428f849507de027416182ef193506864d580c112ba1e8c23789af0f1a36c410840c1935600cc4b880c11b6226b2060c2e901722aec65c891281730114314888f017226bc0d089ad06ce00cc4b880c113561e84076895d16a60ba455d876f08360c0a060c1a1018226b20d0c993017226bc02285db0e561e7c1a7803312e20a040768b7112b903061b38be7096902e610a80b9130619bc35081a1094203020d0c03312e219bc4c989ad1ade36c44d585d903420d3c4d3866313520fcc14986e70f5a1e2483286d30b9e0bb422341a1806625c44d689931ade36c43c18d55094226ac4d483f308ba30420cfc0730ada036c29684510819067660885f6817302e44d3419186e20ab20a9c191067904fe46f82131ba103a635f830e8173264c022865b017204fc4d68663055627c2060c9a50c52364c4d2888f135200a40af8afb0d3e19da05cc0b91326196c06080e9128e26ac4d28df5071103a6156821f0d7215ac02280e91d0a0d6420184f1033a2f3c75640e9808a176c0a980e90f05054e10f86b90ad6024c27586670ca211340cf8e4d0a5d03a610f86b90ad6196c022843710da0a6c463823f01d20d6447d40e9833a408c65f8906818326ac32d89a513e626b205cc9930cb626942b580b90d6a1ae44d5894713e626b40d8837d034102e64c980c1017226ac0a980e88343068463589af069e1caa074c65b134a27cc4d68d6f06fa025c07489ae82a726ac1be80e90cb626944f98d6f135a15ac4d7872b0f3e054c1568a7d0a5902e64c9804509ee04fc4d680b9135e1e843ac81ed05421d82060c95d1326196c4d2888f0182251c0d889ad13e626ac0e38623135d071e27b87a100b106c62b58045027e26ac0d0888d135d068616b85db046201141458c6b078e0d3c0d887830ca21b940e340c1808a1e6c4d780c109ee06844d540c18ad6011406089ad1ade04fc32789ab0f3e26bc0d0c28b01d330441c440c18cb626944f989ab017226bc3d0864d08a902e64ae888f0c4501162f78383077e26bc18d8045134e196c4d286b509ee03a411a8d93152e174c1f5895d0172264c2b5844d03421334060800f04460c8c18e8ae1034e0c5c109c0d7065506864d282cd0cc626a40148b5e8173223c280854d115e10ca022c9a7077e26bc18d898313e217bc54b895d034201144a386630cb602e20d0c3bf135e17bc1c1831b152e25744478629014a264c4f8886712e21e241f585d30ed203a411a892f0ada084c257800f0342069c0d582831d6d084e39f812f10be1cec366865b0051011635683bf135e17bc1c1831b152e1e241f585d30f1a1cfc0228ce9029a04bc522885f0cb6084c39d89a507762bea18dc9ad077e26bc1c185ef1b620c6a20dc16909320a441d643bf87061e8411a879487070e0c4d789ab046a0f6c4d289f30dbe26b21d3c72b1d1615ac0a983788713198c4d44383935617bc58784b484d710dc0d1c1a3069908d62f7837d046a09ac1d382ac86b707041e2431b90ce25c2166c6a3128e06b44d342ad806625c2149c9a9134a1b9c3d6830313f60f9430e88ff132509ae1038e47135d08d63c689ae84631a8c10ac9a703a7))))) (q (q (q (ReplayFast.packedGroup 6 0xab66498b951f7a0952155c6670cca035a14cc56f14e90a5681586cb04a906de0de81b700fd0a0e5988b6680a7014c4a886ad131909fe008899c848f163c49d40e18962142420e88370fea038407941fd8dda1bac0de81fd01420b6a120c5650d4e073c0db8b550b3a138c279828118fa1e145bf841903be090432982bd048d09de3b385090501080603782010a521c6c35740f581ea003a0b1c50902c505ee2b6817a80030bb4000418183660602083c79d020d09be2bc8626802f15e400b40198af200620aac57902a909ae2bc848482a315e40a8425b8af2187a015c599005509562ca802a8297052c015424588f600aa114c5d70055050e0a1802a8293052401542178ba200aa102c477005507fe2ea802a83db185401541e38c2200aa0e9c5cb005507462e3802a838711f401541ab88fe00aa0b3c479005502261758088809328fc02440018002059a0d1c9dd110d068642b83908333009c22c405d93ba417202dc05b00b906063038198819f158c067417b8f46126a0bac503094d008e011817a82770f3424440e590de039208dc0270c85045635c81fe81f3167c58e40f7809a15c407c821f009a03da05cc04d0d7202e207fc593005503de35c8e990172411418c40b9843e0d5412d88811775024e0d6865b07c203da046cacf07d6051200fc6630126023432e801f017200aa070cce10b0502e64d9889b13960da44de40a783a204e2049c70b162e1e7448f870b03da007c0c08375053e0a6415c8669090239a2046c2bb0342198c4b18977003e0234015403b806a0e9400f8093012200ec1918473058a08941a2834d0cda05cc00c403b812600d41d288170d962d5c320863d0bde038c01d8f05068e0a0c1a7852f165603fa01dc093006a007c04a83a504d6205c36582bb1e7e0b146258277005611141958f131f9e19941ee89bd022a27ec284876705f200ea049c01f0126038c01588170bde081c08d4093806a0e9400f83230126087c10b902b040a19b40e9801881270e94191801f0126078c05c834d034e205a049c035012636cc1d28bfd20b1024e1d28323006a007c01581e504521a44332814f102e39ac10384c701263cfc7898fcf177e00fa049d04b0eb900d61d280350646024c5e88d97058a05d401a83a50646024c5e88d97058a2ff413f829501c2029c10f8fcc81c30e94191817501c2197c342800f102e131c3ae4093874a00d4191809303c60b141a0902a812704ec1d2834f006a0c8c0538093043e3b22049c13b074a0d340b9834f006a0c8c053801f0126081405c80190f2a02fc40b821b0c7a1904297803a81270e9400f8093012a02e40ba413b874a0d3401a80a702760aec1d28323034605d4365881683470e941a6801f0172069c3cd41758cb608a209dc1730e320aec1a783a5063a007c192837b027603a42bb81c28277007c5014035874a007c01a81a3068900d609d83a5003e06ac40b803505761b2a01ac01f074a04ec0d58b57058a00d41a3834f1896205c2f7826f01c6029c3c287ab0c7a19040ba83250506297417a83b90a7d05d600f832b2016337c01dc7710076155201ac01f074a04ec0d588170d9604ec00f849302ea3e7c09883a503562d5c40b85ef014e00ac3c282bb0c82337c78282f50b0600d401dc03b0b1906ae815827f00e2124a09dc3a5003e06ac13b813a83573b9c05c413b8276081c40b413b902e038c2f7801f0056046e0848b72814f0e9400f802b014e205c08d80b904ee078c103832313723e0c1da411b874a046c191813b179240aa09dc3a502360c8c09d8225139504ee1d2811b16ae205c053800f040e131c0d5834502e604ec32d8719048906ae40b8207014e003c26383a502362d5c5fe865b0489046e1d2801f04aa038c40b85ef014e0e9400f809504d60b141378c4b035613747cf849302ea046c72741ab803e0e9404a826b04de0dec5ab801f074a0254135826f102e05f4155411b8236337c0d542ab81c61b2c2f7864114ba06ae595899e81730d1405c834c814f029c0d58816814f0e9419188171d9e069c0534245863a0c8c11480e1048a1d743d5413b8f2a04ec3cd4293825e217a145c9b90a921412143c56f08bd004e009898c8503007c01542718a1e16842c2426985c209a212ad02b0926074e038817304e107463fb809c832b133c00741538126024434e40c193662b044cc408b8cd21b74045834a814b11b423382b681072eac0a940818c561c246f481bd10aa0e3c1c68ad1010501f6398902080c318c42798e01013900ae25a802b032a26b2019c36715761dbc2dc85b70dee16440508acf071a01f2015c9a703a602043c2802b188a07441c5838d13462b3c44780331656140429b8d91028a05340d887f1019603440794033810200ac4d18785188a1e24019897103a20a2c1c6837d014a2b3c3b4888f0cc6199c33289a9018202ac58787371086212411b8215047e0184243805f067209544a38f9f15c108fe273863109e6170a10accdb0d420c4c666800d03e2319c21d41d18056268c5348080825b02c409641c785ae159c0df8e9118ea0d3c1a1874f15fe18e2047c77307f102064d7803312e2071c4d689a7010225741748215047e26ac047828103a1023e01589a3006625c4040895d05d208fc4d5888f0cde023c1408ddb0cee0f4433189a90cce199405582c30c8e) (ReplayFast.packedGroup 6 0x12a42998d0f185607ba00cc07705360d2c21b80571a1e397400c824480a3176c063872b012e1e7c028871d02f2014c2b58da480a7031c02885db012e1cac5c785170a65014606383a70bb6031c04b879f0e56014433189f9141a1c4c0bc84fb0ada421a028c0c70136031c2ed80970dca1cac1a7879f05020ca452880d514ae1c847408179172e17f41f684fb0606021c1bf8a17061a04b419b81351902076409b805106421a6439784d50e8d01461868209060604b418081e900a2039c12c805281cf0fb45288051142e0c3419b8c810412076409b825906260c842c5853b0e5e039a06ac0c70e560d3c3cf85db012e0ebc3948bb7095212946cc8b71010d031e2ed80c70ada03540c387a309ee07120c3c0d5018e15b42ed818712d60ba41b08331070d061e06a80c70ada176c1b08187034a2e5c198c5db081e031406d8d291d11069608882990d663be20c3c0c70ada176c0c3819f87e606020c3c0d5018e15b42ed840f053214ac06d8e85073e0ff43c1829b01ae069400b80950cce2e541a2878e81ab03540bd80c681ab061c32e8187018e040c3148513080225ac174819f059225fc579835115d60c0c0b083311cc603520cfc56d0bb6067c744834f060603142974401830e031c2b685db08020b2461385ef14c2108668680fe880315b42ed84510cd6035c20743e78cd6035a0c3c0c70ada176c16980c70ada176c0c383879afa3cea0c3c0c70ada176c1f3852b194a03fc2f78e78818f176c063856b030e1e8c188c4f71b3219640bc8d70849b3a141cf8da30f05061e0c380c70ad6176c1268311084109361268187018e15ac2ed8455062314bc041cd0f062205f41b88c2b01050c46744827b00e2020a126c187018e15ac2ed83791a1e00ac12a81c30bde07b4007824d184e1082126c00b197d061e063856b080203ae2ed852b06f2343c13940c78bb6031c3d18db1059241c43c685ef14c20a9a063c445049a176c7ca8877070e2fb41a7844b127a26444eb896b20e2031c07582e904ca0c446c2818703b20c4a1c3cf9510ee111412684470896271449e89d712d6108483885d90456099407583871d0a05144088487013911561648a60889718143318fd8888f3e5422286cd049a176c3b48e8909fa1e0c0ab86e50896298422382c8889709447ca89c5127a26444eb896b20e217641158265070e15a432984de888f055c3148513088e2984732852f0c96060c098850917ea1814312858306aa122c40a85c4888f343c530837d068d1116200824c839b2edc0e6440187ce0f4630c896a849b093432e85db07a2002c2108c270bde09541c5c0ff1a1e0e2a1e8c24d0bb61dfc74483c30842309c2f7825502e203fa1e1c0e902863294172cebd04a909361e1824c84bb05f40b982730a65093612680510652176c3bf878307a2295c39183d51a1e050c00a85330592190420086890d1603fc241809505ca097421083ed182235221eac25504e63af2126c24d0787002c164842107da30441e1400b8bb63a141e88a2300160f54015424d8bb61dfc12687828597343c12a426984d228b2126c24d12b224ac1d88990849b09441e8872905361b94165824d078724dc4b289d301d63f9c579424d971641c433b878b14de30441f486790e72093449c81f101c90cd64dd838512e50ab64eb838512f506ce1e181b3078906e6530893c836706cc0dc42659d1e264420c860317d1098e31f897a826b0bc419a8337142e098c1328137026a11ac04e81450e5e1b420c0c2ad0a5d010e7ca825110ee0fcc4c8893d12fe060402141c7939226cc4bb894d038e24d2139c02b1926095200bc2731a26015c00b4435886a3fba21fcfa51ec2298221ac71d0f0510ce534816c885f0fcc79d42ad855e0ab4295441b8eca161a208c97319a62dd2021c50913ae274c4e28f3b0dce1d9c6dd81eb07d201f402143f38c0a29844338f8114b625ea143ceb517e90916122828687db13a44bd43e78c0a39e2162c6c31b2e0e945e882c517f90f864948a8312790f7e627897e87bb02f44e643db832e22ea0dcc1b90c410f461e88d0f0056095424e8ebc87a314bc2998641093a03fa1e6c98b0f0a227c4da87a91fe21cfc04043c78dca14d206ac12d01a9061e1c38186877f37a436043bb8ef639f43be43b592721eb449b439f8e5201dc5d5852f02fa1e0a1c8c3fb068d05c610b8e8917da05c41c5cca50a650e262e18383821e213a1bdc2170f0a1ea453882a78ef61dfc15380ff04aa288c71843698cd219ac0a543598cd2052c1a543558e6a1b5a1a2c5ef01fd0d0e32f866106310cf637f80a0850f078c07f40e9828600aa06cc5090aa62fd41f586251b82028c262404d809a01ec3308d050cbe036452b8783069e1afc203868d03d20314183404d8cb6013414380e908223414687816d1d6a248c2f78bf504a903a619e865b01d2272a19ec65b050e101c19e40e98b3a177455e80e8867b0cf4074816d0752248a19ec59d0dca05b43b6900c850f0a0432d89cb0cb6271c4e486e90a422f0c208404d8d7e196c026828686370d34330814a85bf1af416f875a8633052c12a431787d60cba187c4ef03c6195217bc3df1a4d0b86740877d03fe3a12134c2b504d1097e243825f194d0b6e0a5802a84bf097c7428344859b299404642b989ce18c20a8c1a702a10abe07f8f930055)) (q (ReplayFast.packedGroup 6 0x1674530837d17ea1e1c284858302620d1a039cc7d036e18ca038ca9712bd010e013800b00861c2c3c18e8506e600ac12d8395005629841be866b0cd201c429785330aee329425190890cc609e41a084250186133c07a40718cd6035c2bb81771a1e02146b9852b035e329425190890cc609e47f9402b82ce0da40154043804e002c4f080711156274c4e289bb13221a8466680430be231f45da850918c2336c05b8d91058602ec1b28c6700e5010e03889d3001627844e289910d4233344dd88ab004e144c0218435069e3a142438073018a14bc2998577194a040c07f80010bde336c6338cef056d01ce4e2830316620ba44aa83dd12d501c6005808b04b62fd4530878706fa024429785330aee0f94652810300e60c2428b8783069e3a141ff84a3012e26f4193898900e2040404d867a812f199c0a7900b0646089434a819480e7002c4f08a6117ea1e1c77d80970d4219ec33b86e50f060d3c039809b85fa318204bc4db1309024600589e1011629845fa8787018a024408180db086a0d3c039830905560c9c0384091818a002c0458a6106fa2fd43c382bd004e362c19687690aee343c29583e501220d1c1a6834f1d0a0dcc3bb848707fe128c6158d73205602ac15f875d1f1e1a644de83270cf619dc0fc83cd06061b3c3b285408123278443b8a6117ea1e1c15e81a3049e115c442831709b631f439b85bd013a1694248408b8016009c021871d086a3a14048852f0a6615dc65282731d06128c07f826d067e052c31685ef0d96022c333809720961b1c3ae4097864a2df2045c39314963f6435b808a8123002c0218435069e031403281030122329413980ff029217bc365800f095e025c184807193c20fac181876505de1894038409793c201ca048c06513c20aac4d98ef3113626f43c483eb064e174c4c4823711fe271c17782148117086434b407388ae1e343c483eb0e6e0c0c3b282e905de0e3c038c0f10a7d01962bb8d0f00a709cc2954043828609cc2998d1b0a55009e005816d0086009c029821680a3198c7d240278086002c3d48c6d09fa1dec5d189f902fa009a021c00b0f5205b41dd8043042e2eac0328a6105362b2a021c00b0f5229f42998111008605b40288bf505563ad2028c00b0f5229f42998111008614ac091811702da0a9c1bd85ef06fa0c7473c4043801605b42bb8051042e178c03880430376031400c407180a2178c5d5800b0aee1ea474283bb053601c4569853080e3343c1a54051801615dc3d4852f0a561dec0e689f902fa13f2005c0510b36002c0bd800b00e601c438b853480e71e8c2ed856b062101c60058db100e20f946528073002a002c6d886050f1a3eb47c686a1078e19da03ac45b18c101ce6d885db005635c429a81730e3e0dd2038c00b0bb614cc2ed8d71171e14d200ccf950a120f845308605005e29947d68f8d19b60fac00680e4802f0c9405c400b80a2002c00b85db0ad614ac1fe8379018a2c1400c80d70cd6002c2ed856b06f2014400b80c5033e2c1200cc01900a701d41f9401986f2343c2ed80eb04aa198c7d340178bb615ac29583fd08060de41b08e850f06014c0d280db01ae0aac126839f0032005c15282a109d6078c07f865105ee047c08e846104a61b12029c52b0806020c687824c802b03ec630400b802a197400580150cb63ed2005c0150bb6002c00dc56d05a5002e02880150cb6176c00580710e222fb41b88e8506e6102422180530a65002e26485db00162fb43c183d50286295a00ac0150ada176c207852b01b60f94652801b055e10bc7448ba315a5006e2ed80150ada103c00d82ab00e211441f34071850e273200dc5db002a15b42958051194a103c210802b03da078c00783a100323a141ff80d704423eba00cc78306ba10da00ac0150bb600645d1801b004f2b4c299401b802a00645d1817d010a103404540198032005401385db09fa3a240398071012e0314299852f1cba192c00d818302aa024413e9088812f006400a802700ea2c1204ac6051f49022e00a85db011603ec3f4897e8117005400c802700eb298402bc6631f15009e2ed802700ae2e8c4fc877b15a614cc75e82ca80af05f40b98533194a00aa013c5db09fa009c652817105c9009e15780ff0c8214ba00ac019004e0cb43668f9500a2176c33180150f060d3c7428373090e27345308057018a343c0428c2b08a602ac029852b0946022c726800f0ca212bc2f783eb00ea12ea045c6cd030a0c0c3b2860517ea29944e483eb06aa01d640683f080a704442ed864b0c92190402940578032009c33185db002a1e0c4e683730a663a0c3358f9500ae13e4061405786824222029c78306e63a1468785271ae6114c81c8475001e0e8c0d74015803204442ed871513f2283438980531a1e04f42998e5d194a0f64844801504f21924320819480a709ec04540278222176c00583c31d1100662ed801901d635f402b40198032010c2ed8c6d0c820e2c1ea401984a2176c00c822d0f0619240058057004e0f94029853280af3e5479d860517ea00bc5f5850907d632cc83580a3082e364407283b480a71e0c742848706e60d3c6878527010a30ac81c805304d50066372842d176e01442ed8019069e002c3bb8e8514fa121c25285331a1e30ac0a98e4d0caa09bc029c095095e40ac1be8357036606e200cc01900ea) (q (ReplayFast.packedGroup 6 0x197c3308525175601ec3bc829706561b541a5837d08723e7c530831f20e1025e032801d00e6002c00380830e2e025c08485f10992273444d8989159e2fd405285090146336c1f58e850ef20534204808f00d5025e08485f1139a226c4e38989159e2fd439b8c7d0126336c1f58c51029a0a141b18bab0f063a1420488ff011f0bb40ce408380e6002c4d940759c360b62032c007003a1c5c005821700ea1e0c1a78e85081214cc062830703d2197c33086af01ae0192039c65b000d0076005800702da1ea432e84c9003a0e142198410803b25cc4bc897b0e5a2ddc3c48217001317bc1534007803a00240038977007f0bac13b401d8cc6007201cc351016a0efc1798c81058e0c0c57980ad064100760048007050200e4333801c807334ec4ba401d803a002c0848009000e0a0401c879d143e041c3ca85ef0062131c02c80790cca02ac54885091b221d9c17587d512da25e40498cdb18fa333415b40398012001c140850900721a6c0a34039801604240048007050214247d8828116fe17c428481471522144c04b828d189e25e200ec00700120a045cb8c60802b1e743ca8a1f003a095a004c073137a001c039800b0212226c01c803f002a0024140850908520cb46c8808f01060e94335809b0cd2300405581650a1214f455c8935012617642c4822b0b4e029a041c2810a121d9c14082e90136021c29781a50105023e00382810a12364411d89df11362ed407185130ece0ba41778963074a0c8c0f2866d079608f4414808f0cee024c12540738072002c08480070502142400a853d007e00245da80e3085208ec19684230cc608e403980930152364404f40a98a122584830864701de0bcc6408ab9058616243fd813880e70a045da823901c6142429e84291b2201cc04fc281074a088c332902b015604c455c858880e70a04284876705d20dac4b280871d62027a01cc00b000e005401f823b05020424284853d139208ec6c884290846198c45182810ece0ba417789671572199c1d28589026240aa004c9b302120a0428484290476198c4d88d910a7a26dc34d88931e1612dc3b38c9703d60bbc0048038807f002c003823b04a2278400a803f00e6225c4c38097138101ce00580070476094400a803f13c201cc44d89c91312025e1408093176a02345bf40738016001c11d8251002a00fc140842300e6198c1d286670cca02ac8158131017e14245bf8bb501262a246c8848b0b1208e42ce83d30a6608f41f2809d03f219ea039c00b000e08ec1288015007e278411d82810a1236440398093837a16941de40738cc60a045da8b7f0a122944039808d16762562046c28118fa073c120841903be06240fe40738a1229444c689cf12ce336c63e8ccd05d2191c054403f93c20a044db8b7301c626cc039895f0cc60e94191821f007d01ce30c8280802b001c00585ef102e0a0430c8332800f00540398007138a03ec4bf835100160c0c0628dd702da1cfc797822f13763c3c6308cb106a222ac2898769042e14bc2b7893d037e332c578801916ce0e042fc855080a315fc59b4007801601cc00a8429021201445308bf5066a0af43c3886716fe1424051800701b10146005810900e6085c048801500a2085c214800b0a261da40c08e350ade02443c68789161e0cd439b8867011a24a44218849037e345411f40918bde3d046908254811705340038835083901ce005809702da26ec19680150852042403985f101160e544e9408b96e62dfc2848d910ece0ba4177896b139a271445580bd157230cc2c08589199a16842d2818f014d01ce0058109137622ac2898769042e01cc048893d037e022c1be8de90126305a052c78d06fa08c204dc1110b3a2eac3bc858304ea04c41a5402f97d600bc20a80e301e606b443e831c812f025c0058015085204245308bf501360cb405240279b22009c2a040a5857a1e1c2848beb07b629940a688351b82001e00383d30a81026e5fa82bd0f0e182c2848beb14ca053441a819b057a0cb44da89b30cce107433280ab08da150204bc00b002a01cc533808a81270d8c00c40918ade0a642978e8501b610d2045c075042e022c742837308060a642998d0f18560a52045c217086a02260a1834680eb085c08887a90e161e0c0158e8480e7085c2f78255028610d41b88e8508060ea2021c9b10d422612013c46d062500663198d15071100560218089002a0064044804318c20bac0eb40198112010c00589e1152218145fa8a611c6a0fac39b8fad1f1a1a8466680190b3a01cc19a40198086002c0448a611f1a3eb43028c27012a009c00c86a10a5e14cc2bb83e50cf607dc03a8325012500660218089012a031415580188113010c00589e1042e024404588ab01f625fc4e989c5137626441a886a1195e23fc3b3830306be0f94652850d15d219dc07f81f10de217bc63380888123085c021802700161c2c3c18ba315a614cc29582af0aee06ac1f3408b8016010c10b81810aee009c045853307ca329413980ff034e17bc10d8fa5184e1e3426681ad1f1a032471b80790cf5022e00582170302149c06d871d01160aac7d2408b842e3d04175806a8087010c0458395042e2eac1b88a6106fa07d2045c04317560a1410b859d0016278404588ab13a626ec2f8850918c20bb41778a890b0218cc0ac80a48117010c10b8bab06e2) (ReplayFast.packedGroup 6 0x3a142788405095a081418c81e7063501460288038810f001c042c65b133101fe28186051ad214dc2e9878d0b9e022a037c9cd0cb600e2034c4b1096635a201cc039072a00e4037806880e7125c24c8b1880df01bc042807f000e2a8c09585010a9a1a6c29b85cf028a0534039854f07de023c3b3406f80de00e2042c07f007201bc03487350e66198c44d854d0a02174c0268145046a092a03fc0390cc6272201cc085003a18a4003876900720bd41ef40398072104c4ef808900fe011201cc0870072266c4bc8f8106a21e34302808d883e2dd201cc15d08521b9c01c40898d36021e659902480731cb43c487ad0e8e12cc24784e5108641941f9883915f9004607e8f13002200e44df8d77129d00e6396874905aa0cec1218038810b00743148007006202144e989d70dce2712042c769000e18a400e803104fe10a403f80850a9a26fc65986ed0dd604ac29b85cf208e08dc0a28deb1936034c3f68843060e0bb42728d9d03f5021655085010a9a1b9c37e86fb046a020e29b85cf0ba6412203fcaa10a0215344e789c10de61bc46c88617046a012a03ec671060d012e04e861b0c0a0c5a018c32d0852012c4e689c9006226f2025c32d009622ac4e989a113ae271417a854d0d363cec4fd81eb03f207c403e876700cb0fbc2a682ef011e046c0a680b31bd9012e0228429006226fc4cb8cb30a9a14dc09580151822173c0a6837d0f8e012c07e844e809710a4117801712662b8402580d11a2100c634d80650022153428087490e8e04ac1688def006101ae34d81dd0ece075401c40118022266a032caa320be013634d85d90a021cd439982430ba60d540a681450362034c06581a0808b228c4ce89c11e2608bc5928ad912ce0bbc00b89391b5603441f78199110a023c17c806d10420f8a018c1eb0d6100863b38a8114650076010865d0039008601889d7009a001c01089c5134226442b088ab0c520bd410e854f0166011426185d91b5609940878621100a1ebc0e082ff079101360038021138a26844c88561115618a417a821d0a9e011426185d91b56043c40287af05fe0f1402681c0808b1a9c45586290ed20112018c01d0cba0194018801d071a0e3c037800700d501ee1fa850100f501ae7b68a63028a01aa03dca630a9e0514039c24b025101be00381ca80d7198c44d89bd13120fd456a85010a9e092a032c01d0cba00740188251000e072c003806500d3198c4de40659eda18a40328663131101963b48aa31bda29840224031803a00c44bd82ad14de2dd43c686cd0c1e009402dc2b310b100c6003801d00620df41c7838d1802016c32e898d133a18a44e083f5133a15843b48f2b1baa04cc5fa854f0226213c2e084871d0a022403b405b933a19744c686cd1382179c0124031803a001c32e86cd0ed226344ce89c107ea15846f68133138209444c688a30f5e05047008e070c550096149873a803b001c00e802513a6262c4e78f4913363e043c586a5113e26fc1fa8a6f0b9e14042e9854f028a092c56a40258062082c012405983a61e0a026c60703122caa018c01d004a00c402686a706a50136003801d004a00c43968353147a1cb46088d1d070a220c02c4031855a275c32d9008804b0074003802520e60d4c3968c111f1a2b8c51e402584a2007431480070ed2275c4c6899d138215841fa80310f7a1bcc4ce88a307e63cac205854f0c350046008899713f607e40f88038802726344ce85610026270200ec01d041601340128120809b001c00e804100b6074c012899915462724804837d007a1e0c7428487138e298c026898880b71a945fa405994c601365878c11032e1cb4026403d94ae1ddc04440258cb600761968629000e1da47b6907300b2009400e8503002700f43b380130f5e0bf4662405984a241cc44b89bf130e27044cb8cb31a3a174c29b804d8b9e016c106807e804b3db401e801304fe1ebc1fa80250522102c2808499009308d430d403d84a219e40fc81f1006200e44c58ad5133500e65878c110e5a02640cb8268806305044ce401d9336296c4ce4015937e27144e0806912c1002e4448015022a00c42768058800f001c32e8007001600740248039007a0144026865b080e2a444bb82eb06a20c0c06285310ade253435481c680a3196c4e4403d86ee2dec38b8bab05461aba01cc0390cba001a01cc01d001601cc4d980390e7e01944c4403980160074024807313660a04003803900a21e741bb8b7b0e2e287c5d585e50d920a7c32f81511c26086c35e8661027e00f4061405180ca263201cc01d001601240848a9100e626cc14080070a262e5c01c8b7b069e26242f8809312c631f44bb8fb90d8100e6451897b139e2634131896706a2159401c83bf00a231f2024c0070cba01ec0418007003a08ec037804d0cb610a4196828100d616744e4894d05ae1aa42a985f116da024c1de8a890c622d3462b84e10fee0122035c0070cb6101c00e878300d6339c299837305d215bc0438c2b010a04fa03dc083000e007403784c900161dd43bb81090cb6101c67385330ade03141628267021624d2037c0731312007403980830476019614080930242159414085f116da2dfc44d808d1391007600e807300ca2734005843e80cb01cc4e6800b00e6007410b80911f490076003801d0e2e01cc2648065012e101c35d806f0d5e)))) (q (q (ReplayFast.packedGroup 6 0x1b34008873f001200f402082c9006e26ca020c005007a3f1c3c685ef0cd219ac18c822903fe01dc742827506b100f63318004806f258c4bb82f116de180404440158a060052002c009000e276c01b80050cb6271a01bc03d00820c2401b80050012001c32d8aa11de626cc1f58789159e030439b8ad91ad202dc078823705da03441304041808200f601e89cc808300247e4803d8cb6001201bc007010a0012017c5f11375009e01b8ccd0486084a00ec03d0ecd001600289cd000a274c0088009000e007405e8955186626844dd855d138a0bd43b380311b220bbc66681f7023619ea00ec007000a141a00ac51d09fe35d2002c0050012009c3c480070c16219c00a89b1132e26fc2cf855d0a061cdc00e851c802b0014004860b004e004439f8007002a266c4da85030b3e156200ac00907d61e24008873f065e1cdc421801502ea010401789b28083167c2ae80f9057100be00487890e6e0fac54b804112bd0056004860b07d61e2439b81130fe62a5c3c6837d0022001c4cc895b02121424185802e800b00144de8009004e001400380110e7e26647ec89b3002a271a00ccacf0ece0d2405b8637037e03c200ac3090f121cdc44d8acf07d6157466880c10a020052002c009004e011400c8051137e3bec00880070f1a1e241f58acf06fa1cdc2ae8cd10612225c02d805d1582040c20a80f1035a00142d8894b03e60eda028c027008a0064028802700221cfc02f878907d62b3c030c5370049017e2ae80110f1a1e241f58acf06fa1cdc08987f300b60c240818ac115b202dc079405b958234c40718415063a06b4195405180221cfc00384570aba3344550878907d62a5c5678737185a2b0400ac767189a02dc00a80f115aa06fc1a486368033011401380071336001c0048109132e2a5c4ad80110e7e1da4433878907d6174c534896f0e6e15d4089837d108621243f980190ed21a84351823f128a121c10f8e85072100662ba881d0e6e256c445873f199a018400c8cf1082a06b44a28f1d067219ec02f842b027500660df8b4d003205ac0b48282808b009c3c48009004e01c44da87370e720106004800702120c541848009000e265400887670ba61e345948d3106fa038c05b8415063a03c40d6887c804f181401340378f7a0102013c5fb001226d40048007132a401c004860f0c1a001c18a89b1132a224c3b4802715b20bb43c5837d071a097c089814d028a213c04781b107de034c3e240278012183c3068007062a04244ca88930e7215d43c3814d0ffe2b6417681b11bda034417d835a8023004432e802680630e646e54027800e00240b680271366226c4cc855d0062004c4de40319392009e3318010803b35d40c584ba802300c4004816d00221ea401b8289004e007201bc009002226ca018c007001205b400889c913be3ad40188c09138d00c65ba89b513620c5425b820d00d500460048011003b05b42088e3518120724433897a80271a6c2ec85cf159e377c1218237076e14546e54011865a00243d4816d021200740088503002600c47404013803a0044281800902da0424196801300631674508851d14c2034c1c78470802300243d48011004f3a04170822914ad004600e800902da001c009859d045207fc03b82851d9a04240b68011096e01cc5d0811915423e6c2fd83f507de01a404e8c531ad1004e00e80090f5205b400380130f020d3c74284871d9a04240b68a4f002212dc2808f9b002a273c2ec8082802b17ec37982cd0139004e00e800902da001c3728ecd002305b400a832d002208bc00984290062005c43b855f1272302449b401384a2215c009401582da0cb40848a51002a14040098031008a31347cd85d90d3630240f58965073a15a2009c501021203741289063002631347cd855b0bf6077a00ec00902da001c4cd8037132900260048395003a00240138db10d9a1cfc043860b1f1625dc2cb805b0f15009e33180098012273432d8009004e273201ec2ef02360842013c009138a014400e80bd12aa00f4623897e804707dc281876705da0bbc666867b0072046a004c01d0f46002438b80230cb636c404a402383a61dea004c0270012008c04a4027800e008c0048999004e10a4196854d0a061d9c51d82ed05de29843028beb0a6e0e3455c85408083333404e40398a0616ac6f140279eda182c4cc89c714c20e343028026801300f4011801d0f46074c0048fa4804f1e2444d8ad90e6e1e1c4c4814d19b6023a011c01d00a2009c6d8873f007201045308f8d070a008a020c21f14c20df43028b2b01c60c8a01cc007150625ba013cdb10082009c0e987a30ef635c4372834f007201fc7c6403980fe00e44ba407f9aee116c56c4041843e1adc0e987a30ef601fc27b87530d2e19940d440278f46001c4b788670bde0102011c38d071e140c011854d0c0a299401287888047009c35181f71aee1bcc37882430cf60fbc0118198804f0e34281887b15b218141778537004e12ea044c39b0b2d021e3d181d3123d01fe3d181d30efe1dec38e8179061e19540f6844880df05240f6825480b30d4420f4051800e141c01e801d184e18142f787a30083074c153403d9b62007600e806e807302343c6401d8072197401c801d0cb63eca00ec32d00720074214808700a201fc00e80390cb6074c0208923201217bc1be803d00b2) (ReplayFast.packedGroup 6 0x2fd4532862507d60092014c011000a275400285090c0a29841be8573043e06b419184150a8900460028011004f270c01389f0801b155c284800d07b62982013c0050026270a008c00b002230cc00289d912aa364c4558e0d036a02ec0fb8367053a2aec18085a30cf6023c4dd83e90ad62642008c01113e200147e780118022004e33180288023001400585130956254c7ea860b004e00840088013037a00642fa86350c660fac2b28348804f125c33d4021800a1bcc00ec66313a1004e002860b114e004c008836516620c0433d80b102b605843b282ed08360f142c183cf071a182433f4011800a182c453862b00220272009c005114e006400940078d6a13dc003401982d205ac183401387061712006c00d002315d45fa400d8aae14245308bf50c4a375415e802480170014006899f132e002c4f9899c801b00340088005004100460028011001600344ed80190d363edc55d4011800a002c0068751137215744ea88a700220a04009816c8023090c2ae85030b3e0f0428d85110c3a0b3a006c00d000a002c00889c306ce00144e1801d0466127a00ec9c1000a270c44b87710b76164469e8a630b6900460058011006e005e4f989c88023002c00882811006001414085030ea227542ec8c29003900460058027002203f4128869b1146275c1b38031002e188c4b340318d3624e4068807d0edd009e00289d9000a002c3a889d50c52009c00285cf114e30a402685370ba601ec3a3812f1bde1102013c00500161d444ea85d90c521bec0028243114e30a47a3801d0092185a008c54d0031002e006800500160044010c9c31e062aea008c00b0022152c010801915ba010a010c005114e263c14789b90d4200c402380208033291c01c4011802200360e5800c80230014005873f0022225c4e18f03115e1dc40af876d06da1b342f086568023002c4ed800500160044140801f0a061a4c3b382e9008200ec4b44011802227c40148aa11b26009c1ca40118016004400289b908521cfc3b282e9189a00144dc89d91e0238141f585370031010600282eb0faa25f41e0802905f61dba008c00501bd002e008800b133100be285850d00c60274417823d07f23b4a008c011005e0a0400f8a2f000a4184175803b12e90046005802f0022007c02081db00522acc4c44041800a076c1408503131e0a3c2b08020802300bc00882810b5200f600f815e80230014017801f13a213dc14085030f4218a461480110c261d9c627820705d225f40768968805f002c4de800b007a00bc4e64039848600e2017c89b005d00f6002800b139500e66c988af204e084c04e4037800a272a005c00b0cc60032017cd93004f1784011c5370bd9002e331854d0d26001400589d11e8e00144e186290022008c147898f0d420082011c005164a25a419280f6802300144e188a70956254c7ea80231aee1d9c37886f305da185c33d861b0a3205ac598400b800a002c15d8011133e000c4b7401185021e8415d8127005d003600281e080170044331800b134224b41d8895a80170ee401380290ede29441b6836f02be16ec04e803700162c94493400b81a2003421e800b0a3d009e002817e802318a433180050022009c0f04011817a0042013c693000a0ee400a887713a224ec7a382a91eb614dc3b380d11b2222141fb806500960e346f64015800a1a4c4e14011800a1a1a005c767019e0bb4177811a801317fc39b8788800f15ac2314005801200f4002800b0502001c281804506120042005c009136600142cd8009002a26ca003c009000e2662004c65b0082001c4ed800b137a0144020800b008a00141408009000a0a042818249072d002601c850313be015c2cf83c10766284428d806d15d2009c0048dd700390026281859f0a360fbc26180391476023c00487fb107a17cc0c94027807228ec01340578a0601644db4051800e2664005c045061201040028281000e0b9c028800b002226c2005c051000e001402280410502015c3ce801f020e2d5c0058a3b007201e40b780271689015e331805680b3176400ec0391b22007202bc2e705020c2402b869b002200e451d80271369015e1848281002226da028c007000a01141738041132e001c0028051133a1e745ab8c4f12dd0146331899b189e07744b78f1d074a087c21183fb0cce40aa022c0450082001c4ed4045800e0014020878505ea011400380050f0a0bd4140876705d200444af40459676256a020c0050b36005201ec007041d00de5928960805f140c0924015800a02bc5cb8785000e0bd43b340118766167c28d851d0be22dfc5da8de5020a325c21880e08013284400a40058012001c4ed8009006e001400380110cba26844dd85030b3e146c1e080cb076622ac4e2861d15d200bc00ac5030a360fbc6c88673002900460038009006e0044002865d008217d43c483eb0d9a1cfc305803d193e009201ec73f0d9a00f44cb888b0bea16942d080450eca15f42bd8dd704e2028400085bf0975011630585f50f120fac366873f14ca0092020c9950c1618143c483eb0d9a1cfc030403d8b3e140c2fa818d0ab100de0028395000a00dc01e805714d2010401b8009000a00f44b9878d00b22dd2020c009000e303201ec369007a07fc015403d88a63a141a3834b074609d40078077038608a40744037806e00f44e64037800a)) (q (ReplayFast.packedGroup 5 0x197401b889b0066271a002c0050069000600389bd000a001c00480010502272c4d985a316b200f44e44001800a001c0008017139500060028009000e002c289873f1396273444d89b31de604245d988f31b260fac05d809d105600443b2850b0c5e07c4000830100261a842e683f9193e1dac33e40138eca2ecc6c988f3013a18bc0f88301021a21741f5802f13e21d8c0c8876b09ad004631286828013001c00480051396005c00289cb003e2d02004c0070012005c0048007139a001c1b3889b0c52002c289800315f6364c4f88abb12ee271c381859d00220eb403783690056055c12a80770c46078c6d0842712c50046003889b0e7e364c4f88703036a043c3fe805510ba02ec050836715f6000c30285090ece0bbc047878909ea04e425d84690b11002600289cb000f198c00a801113e6001c3318005001100460098007000a275400f8009850200fc4be803b0c3225a2003c005000e00244ec89f31389002600380110012198c4f98ec68013198c002800b000e002400889f30e7e32cc4df8f3f03a22c3c2f780ff08ca1b42008c0070012198c00289c30e7e274477782c120ca2c3c60882b509722bf40cb83aa8013001c00489f306ce225c0038605036a34f43b78a63067a12ea004c005000e296c00e4007800a001c00989d8800f001400389d506ce198c7a640078026001c11780190012004400289b91e0229a4347837d043e198c1fd8bbb0646199c0d683251ca240aa008c005137210a47808f830d1e198c4e88acf14d21e241be87370aea2eec4218325051500260088007045e006400581d10012198c35b856b09ee11340e886670296014a00cc00512fa3e14175835116ea219c42c8203056617ac40e80748013001401481ad0cce19946b082da800f001401380050022002c289800701fa2754451895103ee0d9c4f887710e0a1c0c00c829d06020ac41d680bb0a8e19ec04785b3192d001e00980051f9e001400880070f4e03244be81091e0200b44c783eb0f1226e45678fd512a6229c0108009004a020424c8c9e80130fac3c48acf00120ce400c8490805b00144dc8a6906fa002c01686e51f9d00b600286b513721d643ad84d120960b7408c86370cce16740b28548800f004c0028fcf000a174c00581d10042198c003802992d215cc1748539152d001e0028fd50016001c0028fd50956263c01688a70016274433d86f107ca00a42b6852d018a0c141778226805300144c78fd512a6229c195893b048e0b8c0668209087633b2003c00509562f1435a856b09ee1134003852d009e199c06b4011802200a44eb80bd07a100a60148013802627c2018c5090c0a) (q (ReplayFast.packedGroup 3 0x294400589b2801b04244da889f0b4617c42848bbf17660f5c2c0848d0cad000e0018a9112e625e4005c5f102c5001e000865b0016001c01b89cd0e7e0d9c44d89891f822aec3b785af006200343404007806e001c000800b0402200c4cc400b8002196c4e6800b001e226c01b89c713320d9c2f0876f0dee008a007c65d0001002e0038001001600dc32e8201001e0744289862900363e5443b8989138e24d44a68d39157627c424c83ad02d2019a007c1d100de197400887190286097412a81e3197e003a008c1d100de0d0c330865f03c6052c00783d505bd002e2f480368013196c00040078002196c4e680011366) (ReplayFast.packedGroup 1 0x2401b80030002242c32e89c68007272400480370006001c15d85e88007000432d8007003e000439f8037050219bc0068003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2308517 : (runProg 6 (evenMask 217) (s2308517,get4 s2308517 0) p2308517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h43 h51 h58 h59 h60 h61 h64 h90 h96 h107 h113 h119 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u60 (R u32 (R u26 Z1388 26) 32) 60)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2308517 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,(R u1 Z6 1),(R u1 Z6 1)⟩,Z884,Z1727,Z2392⟩,⟨⟨(R u7 Z296 7),Z3910,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1055 u69 69),(R Z1900 u69 69),(R u113 Z2568 113)⟩,⟨⟨(R Z526 u107 107),Z3993,(R Z526 u107 107),(R Z526 u107 107)⟩,(R (R (R (R u26 Z1291 26) u28 28) u58 58) u154 154),(R u57 (R u43 Z2067 43) 57),Z2768⟩,⟨⟨(R u70 Z679 70),Z4102,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1536 32),(R (R Z2297 u61 61) u173 173),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3547,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z935,Z1778,(R Z2430 u107 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3930,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1099 70),(R u70 Z1941 70),(R u60 Z2661 60)⟩,⟨⟨Z568,Z4013,Z568,Z568⟩,(R Z1373 u123 123),(R (R Z2143 u58 58) u170 170),Z2796⟩,⟨⟨(R u71 Z721 71),Z4122,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1571,Z2331,Z3298⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z977 u28 28) u148 148),Z1826,Z2467⟩,⟨⟨(R u65 Z405 65),Z3951,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),(R u7 Z1978 7),Z2692⟩,⟨⟨Z613,Z4034,Z613,Z613⟩,Z1462,(R (R (R u43 Z2194 43) u59 59) u171 171),Z2862⟩,⟨⟨Z761,Z4149,Z761,Z761⟩,(R u32 Z1601 32),Z2353,Z3328⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3854,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1009,Z1850,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R Z473 u90 90),Z3971,(R Z473 u90 90),(R Z473 u90 90)⟩,Z1202,Z2025,(R u113 Z2745 113)⟩,⟨⟨(R u6 Z644 6),Z4070,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1491,(R u60 Z2237 60),(R Z2910 u119 119)⟩,⟨(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z1682 65) 113),Z2371,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3489,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z898,Z1736,Z2396⟩,⟨⟨(R u71 Z303 71),Z3916,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1063 6),(R u6 Z1912 6),Z2579⟩,⟨⟨Z538,Z3999,Z538,Z538⟩,Z1322,(R u57 (R u43 Z2076 43) 57),Z2777⟩,⟨⟨(R u7 Z691 7),(R Z4107 u51 51),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1540 32),(R (R Z2302 u61 61) u173 173),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3632,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z947,Z1799,Z2435⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3936,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1105,(R u70 Z1950 70),(R u60 Z2665 60)⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,(R (R (R Z1424 u90 90) u96 96) u124 124),Z2161,Z2802⟩,⟨⟨(R u71 Z729 71),Z4135,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1576,Z2335,(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨⟨Z163,Z3742,Z163,Z163⟩,Z988,Z1832,Z2478⟩,⟨⟨(R u26 Z427 26),Z3957,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u71 Z1153 71),(R u71 Z1997 71),(R Z2698 u124 124)⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,(R Z1478 u125 125),(R u43 Z2224 43),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z789 u96 96),(R Z4154 u51 51),(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2357,Z3355⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3896,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1025 u5 5),Z1863,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u43 Z481 43),Z3977,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 (R u26 Z1220 26) 57),Z2035,Z2755⟩,⟨⟨(R u6 Z651 6),Z4075,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1496 32),(R u60 Z2243 60),Z3158⟩,⟨Z845,Z1696,Z2379,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z921 u51 51),Z1744,Z2410⟩,⟨⟨(R u71 Z311 71),Z3922,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),(R u6 Z1920 6),(R u113 Z2624 113)⟩,⟨⟨(R (R Z553 u28 28) u140 140),(R Z4003 u51 51),(R (R Z553 u28 28) u140 140),(R (R Z553 u28 28) u140 140)⟩,(R (R (R Z1346 u28 28) u59 59) u155 155),(R u57 Z2083 57),Z2784⟩,⟨⟨(R u7 Z700 7),Z4112,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1545,Z2317,Z3247⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,Z952,Z1804,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u1 Z376 1),Z3941,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1118 7),(R u7 Z1965 7),Z2676⟩,⟨⟨Z580,Z4024,Z580,Z580⟩,Z1440,(R (R Z2167 u105 105) u122 122),Z2810⟩,⟨⟨Z739,Z4140,Z739,Z739⟩,(R Z1582 u96 96),Z2340,Z3319⟩⟩,⟨⟨⟨Z189,Z3749,Z189,Z189⟩,Z996,Z1838,Z2483⟩,⟨⟨(R u26 Z437 26),Z3963,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u32 Z1172 32),Z2011,(R (R (R Z2721 u49 49) u61 61) u181 181)⟩,⟨⟨(R Z630 u69 69),Z4044,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 (R u26 Z1482 26) 32),(R u43 Z2228 43),Z2896⟩,⟨⟨(R u1 Z795 1),Z4160,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1649 1),Z2361,Z3376⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3900,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1034,(R Z1875 u5 5),Z2554⟩,⟨⟨(R u43 Z493 43),Z3981,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1229 57),Z2048,Z2759⟩,⟨⟨(R u70 Z664 70),Z4081,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1516,Z2267,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u26 Z854 26),Z1704,(R u43 Z2383 43),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,Z928,(R u43 Z1751 43),Z2418⟩,⟨⟨Z315,Z3926,Z315,Z315⟩,(R u70 Z1091 70),(R u6 Z1925 6),Z2647⟩,⟨⟨Z560,Z4007,Z560,Z560⟩,Z1365,Z2135,Z2791⟩,⟨⟨(R Z709 u143 143),(R Z4117 u51 51),(R Z709 u143 143),(R Z709 u143 143)⟩,Z1550,(R (R Z2327 u105 105) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z972 u28 28) u148 148),(R Z1821 u164 164),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u1 Z383 1),Z3945,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),(R u7 Z1973 7),Z2683⟩,⟨⟨(R Z601 u5 5),Z4028,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1453 u61 61) u157 157),(R u43 Z2183 43),Z2821⟩,⟨⟨(R u32 Z751 32),Z4145,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1586,Z2345,Z3323⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3818,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1001,Z1846,Z2487⟩,⟨⟨Z454,(R Z3967 u51 51),Z454,Z454⟩,Z1186,Z2017,(R (R (R Z2726 u49 49) u61 61) u181 181)⟩,⟨⟨(R u6 Z635 6),Z4065,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u26 Z1486 26),(R u60 (R u43 Z2233 43) 60),(R Z2906 u119 119)⟩,⟨⟨(R u1 Z806 1),Z4167,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1670 65),Z2366,Z3384⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3904,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1045,Z1886,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z506,Z3987,Z506,Z506⟩,(R u26 Z1274 26),Z2059,Z2764⟩,⟨⟨(R u70 Z673 70),Z4085,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1530 u90 90) u96 96),Z2276,Z3200⟩,⟨(R u26 Z863 26),Z1715,(R u43 Z2387 43),Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3471,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z892 u90 90),Z1730,(R u43 Z2393 43)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3911,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1056 u69 69),(R Z1901 u69 69),(R u113 Z2570 113)⟩,⟨⟨Z527,Z3994,Z527,Z527⟩,(R (R (R (R u26 Z1292 26) u28 28) u58 58) u154 154),(R u57 Z2070 57),Z2770⟩,⟨⟨Z682,Z4104,Z682,Z682⟩,(R u32 Z1537 32),(R (R Z2299 u61 61) u173 173),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3550,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z939,(R Z1794 u107 107),(R Z2431 u107 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3931,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1100 70),(R u70 Z1944 70),(R u60 Z2662 60)⟩,⟨⟨Z569,Z4014,Z569,Z569⟩,(R (R Z1374 u89 89) u123 123),Z2154,Z2797⟩,⟨⟨(R u71 Z723 71),Z4132,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1572,Z2332,Z3304⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,Z981,Z1827,Z2471⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3952,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1144 71),(R u71 Z1988 71),(R Z2694 u124 124)⟩,⟨⟨Z616,Z4036,Z616,Z616⟩,Z1468,(R (R (R u43 Z2195 43) u59 59) u171 171),Z2863⟩,⟨⟨Z772,Z4151,Z772,Z772⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2354,Z3351⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3866,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1013,Z1851,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨Z474,Z3972,Z474,Z474⟩,(R Z1210 u96 96),Z2028,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u6 Z647 6),(R Z4071 u51 51),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 (R u26 Z1492 26) 32),(R u60 Z2239 60),Z2911⟩,⟨(R u65 Z830 65),(R u113 (R u65 Z1685 65) 113),Z2372,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,Z900,Z1741,Z2398⟩,⟨⟨(R u71 Z308 71),Z3917,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1069 6),(R u6 Z1914 6),Z2586⟩,⟨⟨(R (R Z550 u28 28) u140 140),Z4000,(R (R Z550 u28 28) u140 140),(R (R Z550 u28 28) u140 140)⟩,Z1339,(R u57 (R u43 Z2078 43) 57),Z2781⟩,⟨⟨(R u7 Z694 7),Z4108,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1541 32),Z2304,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3635,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z948,Z1800,Z2439⟩,⟨⟨Z368,Z3937,Z368,Z368⟩,Z1110,(R u70 Z1951 70),Z2666⟩,⟨⟨Z577,Z4020,Z577,Z577⟩,(R (R (R Z1427 u90 90) u96 96) u124 124),(R (R Z2164 u105 105) u122 122),Z2804⟩,⟨⟨(R u71 Z730 71),Z4136,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1578,Z2336,(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨⟨Z164,Z3743,Z164,Z164⟩,Z992,Z1834,Z2480⟩,⟨⟨(R u26 Z431 26),Z3958,(R u26 Z431 26),(R u26 Z431 26)⟩,(R Z1158 u119 119),(R u71 Z1999 71),(R Z2699 u124 124)⟩,⟨⟨Z625,Z4041,Z625,Z625⟩,(R (R Z1479 u89 89) u125 125),(R u43 Z2225 43),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R Z790 u96 96),(R Z4156 u51 51),(R Z790 u96 96),(R Z790 u96 96)⟩,Z1640,Z2358,Z3372⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3897,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1027 u5 5),Z1866,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u43 Z484 43),Z3978,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 (R u26 Z1223 26) 57),Z2042,Z2756⟩,⟨⟨(R u6 Z653 6),Z4076,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1497 32),Z2260,Z3178⟩,⟨(R u26 Z847 26),Z1698,Z2380,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z924 u51 51),Z1745,Z2411⟩,⟨⟨(R u71 Z312 71),Z3923,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),(R u6 Z1921 6),Z2630⟩,⟨⟨Z554,(R Z4004 u51 51),Z554,Z554⟩,(R (R (R Z1347 u28 28) u59 59) u155 155),Z2117,Z2787⟩,⟨⟨(R u7 Z701 7),Z4114,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1546,(R (R Z2323 u105 105) u125 125),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z958,Z1806,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u1 Z377 1),Z3942,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1120 7),(R u7 Z1967 7),Z2677⟩,⟨⟨Z581,Z4025,Z581,Z581⟩,(R Z1449 u157 157),(R (R Z2168 u105 105) u122 122),Z2814⟩,⟨⟨(R u32 Z745 32),(R Z4141 u51 51),(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1583 u96 96),Z2341,Z3320⟩⟩,⟨⟨⟨Z190,Z3756,Z190,Z190⟩,Z998,Z1839,Z2484⟩,⟨⟨(R u26 Z440 26),Z3964,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1176,Z2013,(R (R (R Z2722 u49 49) u61 61) u181 181)⟩,⟨⟨(R Z631 u69 69),Z4046,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1483 32),(R u60 (R u43 Z2229 43) 60),Z2901⟩,⟨⟨(R u1 Z798 1),Z4161,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1653 1),Z2362,Z3378⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3901,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1035,Z1880,Z2557⟩,⟨⟨Z495,Z3982,Z495,Z495⟩,(R u57 Z1231 57),Z2049,Z2760⟩,⟨⟨(R u70 Z667 70),Z4082,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1517,(R (R Z2270 u107 107) u124 124),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u26 Z856 26),Z1705,Z2384,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,Z929,(R u43 Z1757 43),Z2422⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3927 u51 51),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1093 70),(R u70 Z1935 70),(R u60 Z2658 60)⟩,⟨⟨Z563,Z4008,Z563,Z563⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2138 u58 58) u170 170),Z2792⟩,⟨⟨(R u71 Z714 71),Z4118,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1552,(R (R Z2328 u105 105) u125 125),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z973 u28 28) u148 148),(R Z1823 u164 164),Z2462⟩,⟨⟨(R u1 Z386 1),Z3946,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),(R u7 Z1974 7),Z2685⟩,⟨⟨(R Z602 u5 5),Z4030,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1454 u61 61) u157 157),(R u43 Z2185 43),(R Z2829 u51 51)⟩,⟨⟨Z752,Z4146,Z752,Z752⟩,(R u32 Z1589 32),Z2346,Z3325⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3823,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1002,Z1847,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z460,(R Z3968 u51 51),Z460,Z460⟩,Z1190,Z2019,(R u113 Z2732 113)⟩,⟨⟨(R u6 Z638 6),Z4066,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1487 26),Z2234,(R Z2907 u119 119)⟩,⟨(R (R Z814 u49 49) u145 145),(R u65 Z1673 65),Z2367,Z3385⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3905,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1048,Z1889,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,(R u26 Z1275 26),Z2060,Z2765⟩,⟨⟨(R u70 Z674 70),Z4086,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1533 u90 90) u96 96),Z2281,(R (R Z3205 u122 122) u125 125)⟩,⟨Z868,Z1718,(R u43 Z2388 43),Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z895 u90 90),Z1731,(R u43 Z2394 43)⟩,⟨⟨(R u71 Z301 71),Z3912,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1057,(R Z1904 u69 69),(R u113 Z2571 113)⟩,⟨⟨Z528,Z3997,Z528,Z528⟩,(R (R (R (R u26 Z1293 26) u28 28) u58 58) u154 154),(R u57 Z2072 57),Z2771⟩,⟨⟨Z686,Z4105,Z686,Z686⟩,(R u32 Z1538 32),(R (R Z2300 u61 61) u173 173),Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3611,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z942,(R Z1796 u107 107),(R Z2433 u107 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3932,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1102 70),(R u70 Z1947 70),Z2663⟩,⟨⟨Z574,Z4015,Z574,Z574⟩,Z1409,Z2156,Z2800⟩,⟨⟨(R u71 Z726 71),Z4133,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1573,Z2333,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨Z161,Z3690,Z161,Z161⟩,Z982,Z1828,Z2473⟩,⟨⟨Z421,Z3955,Z421,Z421⟩,(R u71 Z1148 71),(R u71 Z1991 71),(R Z2695 u124 124)⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,(R (R Z1476 u89 89) u125 125),(R (R (R u43 Z2196 43) u59 59) u171 171),Z2869⟩,⟨⟨Z778,Z4152,Z778,Z778⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2355,Z3352⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3868,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1019,Z1852,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R u43 Z478 43),Z3975,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1213 u96 96),Z2033,Z2753⟩,⟨⟨(R u6 Z648 6),Z4072,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 (R u26 Z1493 26) 32),(R u60 Z2240 60),(R u57 Z2928 57)⟩,⟨(R u113 (R u65 Z834 65) 113),Z1693,Z2374,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,Z1742,(R u43 Z2399 43)⟩,⟨⟨(R u71 Z309 71),Z3918,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1073 6),(R u6 Z1915 6),(R Z2593 u122 122)⟩,⟨⟨(R (R Z551 u28 28) u140 140),Z4001,(R (R Z551 u28 28) u140 140),(R (R Z551 u28 28) u140 140)⟩,(R (R (R Z1344 u28 28) u59 59) u155 155),(R u57 (R u43 Z2080 43) 57),Z2782⟩,⟨⟨(R u7 Z695 7),Z4109,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1543 32),Z2306,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3637,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z950,Z1801,Z2444⟩,⟨⟨(R u1 Z370 1),Z3938,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1113 7),Z1952,(R u60 Z2667 60)⟩,⟨⟨Z578,Z4021,Z578,Z578⟩,Z1428,(R Z2165 u105 105),Z2808⟩,⟨⟨(R u71 Z732 71),Z4138,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1579,Z2337,Z3317⟩⟩,⟨⟨⟨Z187,Z3745,Z187,Z187⟩,Z993,Z1836,Z2481⟩,⟨⟨(R u26 Z433 26),Z3961,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1163,(R u71 Z2002 71),Z2700⟩,⟨⟨(R Z627 u69 69),(R Z4042 u51 51),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R u60 (R u43 Z2226 43) 60),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z791 u96 96),(R Z4157 u51 51),(R Z791 u96 96),(R Z791 u96 96)⟩,(R u1 Z1644 1),Z2359,Z3373⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3898,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1031,Z1869,(R u113 Z2537 113)⟩,⟨⟨(R u43 Z487 43),Z3979,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u57 (R u26 Z1225 26) 57),Z2043,Z2757⟩,⟨⟨(R Z656 u142 142),Z4078,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u26 Z1499 26),Z2262,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z849,Z1699,Z2381,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,Z1746,Z2412⟩,⟨⟨(R u71 Z313 71),Z3924,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),(R u6 Z1923 6),(R u113 Z2636 113)⟩,⟨⟨Z556,Z4005,Z556,Z556⟩,Z1354,Z2124,Z2788⟩,⟨⟨(R u7 Z703 7),Z4115,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1547,(R (R Z2325 u105 105) u125 125),(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z963,Z1817,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u1 Z379 1),Z3943,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),(R u7 Z1968 7),Z2679⟩,⟨⟨Z590,(R Z4026 u51 51),Z590,Z590⟩,(R (R Z1450 u61 61) u157 157),(R Z2169 u122 122),Z2815⟩,⟨⟨Z746,Z4142,Z746,Z746⟩,(R Z1584 u96 96),Z2342,Z3321⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3816,(R u6 Z255 6),(R u6 Z255 6)⟩,Z999,Z1840,Z2485⟩,⟨⟨Z443,Z3965,Z443,Z443⟩,(R u32 Z1178 32),Z2014,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z632 u69 69),Z4047,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1484 32),(R u43 Z2230 43),Z2902⟩,⟨⟨(R u1 Z800 1),Z4163,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1655 1),Z2363,Z3380⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3902,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1039,Z1881,Z2560⟩,⟨⟨Z501,Z3985,Z501,Z501⟩,(R u57 Z1234 57),Z2051,Z2761⟩,⟨⟨(R u70 Z668 70),Z4083,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1528 u90 90) u96 96),(R (R Z2272 u107 107) u124 124),Z3198⟩,⟨Z858,Z1707,Z2385,Z3430⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3545,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z931,(R Z1769 u51 51),Z2424⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3928 u51 51),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1095 70),(R u70 Z1938 70),Z2659⟩,⟨⟨Z564,Z4011,Z564,Z564⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2140 u58 58) u170 170),Z2793⟩,⟨⟨(R u71 Z717 71),Z4119,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1553,Z2329,Z3292⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z975 u28 28) u148 148),(R Z1824 u164 164),Z2464⟩,⟨⟨(R u65 Z396 65),Z3949,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u7 Z1976 7),Z2686⟩,⟨⟨Z609,Z4031,Z609,Z609⟩,Z1456,(R (R (R u43 Z2191 43) u59 59) u171 171),(R Z2832 u51 51)⟩,⟨⟨(R u32 Z755 32),(R Z4147 u51 51),(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1590 32),Z2348,Z3326⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3824,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1003,Z1848,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨(R Z468 u90 90),Z3969,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1193,Z2022,(R u113 Z2733 113)⟩,⟨⟨(R u6 Z641 6),Z4068,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u26 Z1488 26),(R u60 Z2235 60),(R Z2908 u119 119)⟩,⟨(R u65 Z821 65),(R u113 (R u65 Z1676 65) 113),Z2368,Z3386⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3906,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1051 u69 69),Z1892,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨(R Z522 u107 107),Z3991,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u26 Z1277 26),Z2061,Z2766⟩,⟨⟨(R u70 Z676 70),Z4088,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1534,Z2283,(R (R Z3206 u122 122) u125 125)⟩,⟨Z872,Z1721,(R u43 Z2389 43),Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z896 u90 90),Z1733,(R u43 Z2395 43)⟩,⟨⟨(R u71 Z302 71),Z3915,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1060 6),Z1905,(R u113 Z2573 113)⟩,⟨⟨Z532,Z3998,Z532,Z532⟩,(R (R (R (R u26 Z1295 26) u28 28) u58 58) u154 154),(R u57 Z2074 57),Z2776⟩,⟨⟨(R u7 Z688 7),Z4106,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1539 32),(R (R Z2301 u61 61) u173 173),Z3231⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3613,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z945,(R Z1798 u107 107),(R Z2434 u107 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3935,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1103 70),(R u70 Z1949 70),(R u60 Z2664 60)⟩,⟨⟨Z575,Z4017,Z575,Z575⟩,(R (R (R Z1423 u90 90) u96 96) u124 124),Z2158,Z2801⟩,⟨⟨(R u71 Z727 71),(R Z4134 u51 51),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1575,Z2334,(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨⟨Z162,Z3696,Z162,Z162⟩,Z986,Z1829,Z2474⟩,⟨⟨(R u26 Z424 26),Z3956,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1150 71),(R u71 Z1993 71),(R Z2697 u124 124)⟩,⟨⟨Z619,Z4039,Z619,Z619⟩,(R (R Z1477 u89 89) u125 125),Z2223,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z786 u96 96),(R Z4153 u51 51),(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2356,Z3353⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3895,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1022,Z1860,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z480,Z3976,Z480,Z480⟩,(R Z1215 u96 96),Z2034,Z2754⟩,⟨⟨(R u6 Z650 6),Z4073,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 (R u26 Z1494 26) 32),(R u60 Z2242 60),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u113 (R u65 Z837 65) 113),Z1695,Z2377,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,Z909,Z1743,(R u43 Z2401 43)⟩,⟨⟨(R u71 Z310 71),Z3921,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1074 6),(R u6 Z1918 6),(R u113 Z2623 113)⟩,⟨⟨(R (R Z552 u28 28) u140 140),Z4002,(R (R Z552 u28 28) u140 140),(R (R Z552 u28 28) u140 140)⟩,(R (R (R Z1345 u28 28) u59 59) u155 155),(R u57 Z2081 57),Z2783⟩,⟨⟨(R u7 Z697 7),Z4111,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1544 32),Z2311,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3641,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z951,Z1803,Z2450⟩,⟨⟨(R u1 Z373 1),Z3940,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1116 7),Z1958,Z2674⟩,⟨⟨Z579,Z4023,Z579,Z579⟩,Z1434,(R (R Z2166 u105 105) u122 122),Z2809⟩,⟨⟨Z735,Z4139,Z735,Z735⟩,(R Z1581 u96 96),Z2339,Z3318⟩⟩,⟨⟨⟨Z188,Z3746,Z188,Z188⟩,Z995,Z1837,Z2482⟩,⟨⟨Z434,Z3962,Z434,Z434⟩,(R u32 Z1168 32),(R Z2005 u119 119),Z2703⟩,⟨⟨(R Z628 u69 69),Z4043,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1481,(R u43 Z2227 43),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z792,Z4158,Z792,Z792⟩,(R u1 Z1647 1),Z2360,Z3375⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3899,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1032,(R Z1874 u5 5),Z2541⟩,⟨⟨(R u43 Z490 43),Z3980,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 (R u26 Z1226 26) 57),Z2045,Z2758⟩,⟨⟨(R u70 Z661 70),Z4079,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1500 26),Z2264,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u26 Z850 26),Z1701,Z2382,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R u43 Z1748 43),Z2416⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3925,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1089 70),(R u6 Z1924 6),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z557,Z4006,Z557,Z557⟩,Z1356,Z2126,Z2790⟩,⟨⟨(R u7 Z706 7),Z4116,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1549,(R Z2326 u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z964,(R Z1820 u164 164),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u1 Z382 1),Z3944,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1126 7),(R u7 Z1971 7),Z2680⟩,⟨⟨Z596,Z4027,Z596,Z596⟩,(R (R Z1451 u61 61) u157 157),(R u43 Z2177 43),Z2820⟩,⟨⟨(R u32 Z749 32),Z4143,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1585 u96 96),Z2343,Z3322⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3817,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1000,Z1841,Z2486⟩,⟨⟨Z451,Z3966,Z451,Z451⟩,(R u32 Z1181 32),Z2016,(R (R (R Z2725 u49 49) u61 61) u181 181)⟩,⟨⟨Z633,Z4063,Z633,Z633⟩,(R u32 Z1485 32),(R u60 (R u43 Z2231 43) 60),Z2903⟩,⟨⟨(R u1 Z804 1),Z4164,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1661 u49 49) u161 161),Z2365,Z3382⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3903,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1041,Z1883,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z503,Z3986,Z503,Z503⟩,(R u57 Z1235 57),Z2054,Z2762⟩,⟨⟨(R u70 Z670 70),(R Z4084 u51 51),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1529 u90 90) u96 96),(R (R Z2274 u107 107) u124 124),Z3199⟩,⟨(R u26 Z860 26),Z1710,Z2386,Z3441⟩⟩⟩,⟨⟨⟨⟨Z35,Z3546,Z35,Z35⟩,Z933,Z1775,(R Z2429 u107 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3929,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1097 70),(R u70 Z1940 70),Z2660⟩,⟨⟨Z565,Z4012,Z565,Z565⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2141 u58 58) u170 170),Z2794⟩,⟨⟨(R u71 Z720 71),Z4121,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1560,Z2330,Z3293⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3668,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z976 u28 28) u148 148),(R Z1825 u164 164),Z2466⟩,⟨⟨(R u65 Z399 65),Z3950,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u7 Z1977 7),Z2689⟩,⟨⟨Z612,Z4033,Z612,Z612⟩,Z1457,(R (R (R u43 Z2193 43) u59 59) u171 171),Z2859⟩,⟨⟨(R u32 Z758 32),Z4148,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1595 32),Z2351,Z3327⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3825,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1004,Z1849,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨(R Z472 u90 90),Z3970,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1196,Z2023,Z2736⟩,⟨⟨(R u6 Z642 6),Z4069,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1490,Z2236,(R Z2909 u119 119)⟩,⟨(R u65 Z824 65),(R u65 Z1679 65),Z2369,Z3388⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3909,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1053 u69 69),Z1895,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z525 u107 107),Z3992,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u26 Z1286 26),Z2062,Z2767⟩,⟨⟨(R u70 Z677 70),Z4089,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1535 32),Z2289,(R (R Z3207 u122 122) u125 125)⟩,⟨Z878,Z1724,Z2390,Z3469⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2308517 ok2308517)
