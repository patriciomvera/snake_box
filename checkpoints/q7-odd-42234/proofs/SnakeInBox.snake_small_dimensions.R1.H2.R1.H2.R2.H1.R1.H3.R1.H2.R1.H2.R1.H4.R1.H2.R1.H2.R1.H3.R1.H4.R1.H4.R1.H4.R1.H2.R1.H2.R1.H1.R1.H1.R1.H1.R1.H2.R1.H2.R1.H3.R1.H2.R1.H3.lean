import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2307197 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 139104396091565) (lf 286727) (lf 286727)) (node (lf 15235063971) (lf 15301927012) (lf 15235063971) (lf 15235063971)) (lf 846779546229620890) (lf 8855378520966094717072)) (node (node (lf 1695889) (lf 2023603) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 128655075131446) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 105015911309471) (lf 52233044189259)) (node (node (lf 100615582834835) (lf 3326217) (lf 100615582834835) (lf 100615582834835)) (lf 35737416622121) (lf 117111478853827) (lf 140202699612319)) (node (node (lf 4093911069) (lf 3195211) (lf 4093911069) (lf 4093911069)) (lf 279253966913847318) (lf 129206509461699) (lf 60479716769830))) (node (node (node (lf 1220741) (lf 69826572574799) (lf 1220741) (lf 1220741)) (node (lf 10773348923201055662114) (lf 12483436602) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723839311901) (lf 981901281160872082)) (node (node (lf 1712273) (lf 68726725247036) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 125357211287616) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 292768064666533936) (lf 999920078253867210)) (node (node (lf 3246879176145877778452) (lf 3277077) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 132504104607919) (lf 4899528771) (lf 827491)) (node (node (lf 2214846491) (lf 3178861) (lf 2214846491) (lf 2214846491)) (lf 4362543159) (lf 7315497029) (lf 495455339819909162))) (node (node (node (lf 9740205152083120300038) (lf 1144046262788374734) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 88858040197222780681601030) (lf 16912621692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1564735) (lf 134704470204565)) (node (node (lf 12013723795) (lf 17114783935) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 138552693194836) (lf 15906218155) (lf 15906218155)) (lf 1597507) (lf 12839492372788570325020)) (node (node (lf 7969822190145161576596) (lf 3227941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3691405347) (lf 396360752573235268) (lf 59930162520133)) (node (node (lf 14966579355) (lf 12214902838) (lf 14966579355) (lf 14966579355)) (lf 4362543145) (lf 7449747535) (lf 62129722712165))) (node (node (node (lf 1417349) (lf 16175177961) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 102265856147496) (lf 128104447402149) (lf 128104447402149)) (lf 69823216672799) (lf 5973385289)) (node (node (lf 117108257235091) (lf 2072769) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 139654889193596) (lf 4228243495) (lf 4228243495)) (lf 14161633475) (lf 139103053717661)) (node (node (lf 102814874558611) (lf 3326257) (lf 102814874558611) (lf 102814874558611)) (lf 4094107685) (lf 8560262138234951729288) (lf 128108474179749)) (node (node (lf 12953329821) (lf 10201653272) (lf 12953329821) (lf 12953329821)) (lf 279256166205636634) (lf 16040845519) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1161964990027153414) (lf 9298240007368016167084) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 12013887651) (lf 16107233392) (lf 12013887651) (lf 12013887651)) (lf 35738222026797) (lf 5704933443)) (node (node (lf 1433759) (lf 1108019663920054450) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 105565599039546) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833775) (lf 423388948615282762)) (node (node (lf 819738705199775878) (lf 3260685) (lf 819738705199775878) (lf 819738705199775878)) (lf 62125695672361) (lf 125908377182403) (lf 14967054497)) (node (node (lf 6241624093) (lf 3178833) (lf 6241624093) (lf 6241624093)) (lf 135802505339063) (lf 1053955576194228418) (lf 132506789159081))) (node (node (node (lf 73735) (lf 7449960495) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 13422960712) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187757) (lf 46734814781461)) (node (node (lf 3422724115) (lf 16980484285) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 139650862661696) (lf 3020251173) (lf 3020251173)) (lf 292766964886405152) (lf 999919527894007962)) (node (node (lf 88520954929301) (lf 3277079) (lf 88520954929301) (lf 88520954929301)) (lf 132504104607913) (lf 581699) (lf 876643)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (lf 35737953558569) (lf 14832738507) (lf 131407546245291))) (node (node (node (lf 7379454313395251101828) (lf 1144045712696787118) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059360931) (lf 100065759117336) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956091) (lf 9002984002601856041108)) (node (node (lf 7748434236364146507923) (lf 140204310388927) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 131956025983066) (lf 12684992677) (lf 12684992677)) (lf 6644342851) (lf 14832853149)) (node (node (lf 1269787) (lf 3227943) (lf 1269787) (lf 1269787)) (lf 12550856883) (lf 128106595147973) (lf 59380406698052)) (node (node (lf 8191210140627843104918) (lf 14228168788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719513) (lf 6375989319) (lf 68726792478821))) (node (node (node (lf 1679533) (lf 132506789224625) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 119858042454056) (lf 128104984289445) (lf 128104984289445)) (lf 96114251527134608588390430) (lf 5973286937)) (node (node (lf 954846693886673028) (lf 3187075) (lf 954846693886673028) (lf 954846693886673028)) (lf 11879702699) (lf 55530236715075) (lf 6376087583)) (node (node (lf 120407194820755) (lf 3162431) (lf 120407194820755) (lf 120407194820755)) (lf 32989107339284) (lf 58829979623499) (lf 8707908163813707907236)) (node (node (lf 2617548835) (lf 12214919222) (lf 2617548835) (lf 2617548835)) (lf 105016045559987) (lf 62127843434573) (lf 139104396091627)))) (node (node (node (node (lf 1204359) (lf 1957999) (lf 1204359) (lf 1204359)) (node (lf 2751766563) (lf 17046757502) (lf 2751766563) (lf 2751766563)) (lf 4094124061) (lf 679955)) (node (node (lf 1187857) (lf 138554908639444) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751548574) (lf 122610379350219)) (node (node (lf 18143619768341) (lf 3211535) (lf 18143619768341) (lf 18143619768341)) (lf 91882494582086001678942224) (lf 125908377247941) (lf 1810641)) (node (node (lf 14832345243) (lf 3178845) (lf 14832345243) (lf 14832345243)) (lf 135801968320663) (lf 5436448843) (lf 131957033337000))) (node (node (node (lf 1122439) (lf 8523735087) (lf 1122439) (lf 1122439)) (node (lf 1026915284316102788) (lf 14630920282) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 139100906021021) (lf 396363501956268052)) (node (node (lf 5570224147) (lf 69826438225983) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 128656283091016) (lf 4094042157) (lf 4094042157)) (lf 12953575585) (lf 51133398294557)) (node (node (lf 101715631349911) (lf 3277083) (lf 101715631349911) (lf 101715631349911)) (lf 8855301943827497287824) (lf 113263121064070) (lf 7181459491)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (lf 3825655833) (lf 15906513101) (lf 131407411765419))) (node (node (node (lf 368669) (lf 62129856716849) (lf 368669) (lf 368669)) (node (lf 819750800901554310) (lf 116558433779736) (lf 819750800901554310) (lf 819750800901554310)) (lf 69823350956079) (lf 5570617367)) (node (node (lf 46731190509587) (lf 17114833137) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 131956697071716) (lf 1433647) (lf 1433647)) (lf 6644392003) (lf 139103053766861)) (node (node (lf 50029859659795) (lf 3195179) (lf 50029859659795) (lf 50029859659795)) (lf 12550824083) (lf 119311039013061) (lf 130307766132963)) (node (node (lf 10625473221738958618640) (lf 16107217008) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105565532897432) (lf 14027448519) (lf 68726792478765))) (node (node (node (lf 647185) (lf 679987) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 138549740404776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405471) (lf 5973385241)) (node (node (lf 1677910035) (lf 3252619) (lf 1677910035) (lf 1677910035)) (lf 11745452199) (lf 46734412161093) (lf 8523603999)) (node (node (lf 981871590655615122) (lf 3309887) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 12175328519692063703115) (lf 7449894983)) (node (node (lf 2886000675) (lf 12886007872) (lf 2886000675) (lf 2886000675)) (lf 103916399648923) (lf 12396716465226540220432) (lf 130307900350669)))) (node (node (node (node (lf 1597587) (lf 62129856929839) (lf 1597587) (lf 1597587)) (node (lf 3020234789) (lf 11275477032) (lf 3020234789) (lf 3020234789)) (lf 4362575917) (lf 14295916739)) (node (node (lf 663569) (lf 68726792364093) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 139650460008506) (lf 129205167022243) (lf 129205167022243)) (lf 1581121) (lf 122610245066955)) (node (node (lf 48930482233367) (lf 3326223) (lf 48930482233367) (lf 48930482233367)) (lf 106114751783085) (lf 8412670172895966150788) (lf 1777825)) (node (node (lf 14832345237) (lf 3342685) (lf 14832345237) (lf 14832345237)) (lf 9076626847213796245654) (lf 5436448837) (lf 59930565173291))) (node (node (node (lf 1122313) (lf 132507192090799) (lf 1122313) (lf 1122313)) (node (lf 3691323431) (lf 15704662122) (lf 3691323431) (lf 3691323431)) (lf 1135012671898730668) (lf 121510330785989)) (node (node (lf 10403094675) (lf 69826371108926) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 119860995244116) (lf 7315365933) (lf 7315365933)) (lf 12953526449) (lf 68725718556701)) (node (node (lf 101715631349909) (lf 3277089) (lf 101715631349909) (lf 101715631349909)) (lf 483379) (lf 40136939708425) (lf 15772442819)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 3825541145) (lf 8707854109071898132676) (lf 1071986469458493610))) (node (node (node (lf 1286289) (lf 62129789599792) (lf 1286289) (lf 1286289)) (node (lf 252227970163589156) (lf 131951596797976) (lf 252227970163589156) (lf 252227970163589156)) (lf 69823216705591) (lf 48384015122454)) (node (node (lf 5704458261) (lf 17114734785) (lf 5704458261) (lf 5704458261)) (node (lf 7449485359) (lf 138554169589866) (lf 7449485359) (lf 7449485359)) (lf 15235326147) (lf 14832803997)) (node (node (lf 10404368998033204142098) (lf 3326251) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825623061) (lf 128106595131529) (lf 130307766132933)) (node (node (lf 10805829785) (lf 1187847) (lf 10805829785) (lf 10805829785)) (lf 34638576115755) (lf 14966972619) (lf 68727060930637))) (node (node (node (lf 647215) (lf 2007251) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 109963377180726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117047) (lf 119311307448473)) (node (node (lf 3691175955) (lf 3350935) (lf 3691175955) (lf 3691175955)) (lf 16040452263) (lf 11953868503918762827842) (lf 14967070879)) (node (node (lf 1946378261) (lf 3195205) (lf 1946378261) (lf 1946378261)) (lf 34638307581975) (lf 120410282221763) (lf 7382777926)) (node (node (lf 3615787041520735256611) (lf 14228185172) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 105015911211163) (lf 16174948559) (lf 139104396091621))))) (node (node (node (node (node (lf 286739) (lf 139104127590605) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 15704342535) (lf 11476983971) (lf 11476983971)) (lf 855786745484361882) (lf 1728595)) (node (node (lf 1302663) (lf 1859795) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 131953610063926) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551866551) (lf 52233044189211)) (node (node (lf 100615985504407) (lf 3178765) (lf 100615985504407) (lf 100615985504407)) (lf 62125695688745) (lf 125907571876035) (lf 1144036915530023070)) (node (node (lf 6241394717) (lf 3244363) (lf 6241394717) (lf 6241394717)) (lf 279253416822489110) (lf 129207314800843) (lf 132506789388489))) (node (node (node (lf 1351813) (lf 69826572574767) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 12885426193) (lf 95119098552483) (lf 95119098552483)) (lf 8389107757) (lf 1744981)) (node (node (lf 1204243) (lf 68726725247036) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 128655746220096) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 292768064666533920) (lf 999920078253867162)) (node (node (lf 3246879172297385738248) (lf 3162391) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 106114751766697) (lf 5302198343) (lf 7181475939)) (node (node (lf 2214846487) (lf 3195245) (lf 2214846487) (lf 2214846487)) (lf 3825655849) (lf 7315628109) (lf 486447590205374506))) (node (node (node (lf 110512261243017) (lf 1144046262788374702) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 17046683665) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244535) (lf 9003002018649834406084)) (node (node (lf 14161207443) (lf 17114718431) (lf 14161207443) (lf 14161207443)) (node (lf 11879686309) (lf 139652204838996) (lf 11879686309) (lf 11879686309)) (lf 4765294659) (lf 14832853205)) (node (node (lf 7969822186296669536392) (lf 3309861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405331) (lf 396356904081195016) (lf 59930162520101)) (node (node (lf 12819095703) (lf 12483338298) (lf 12819095703) (lf 12819095703)) (lf 4362543129) (lf 5302214727) (lf 68727060930667))) (node (node (node (lf 1679493) (lf 16175177905) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 105564391079976) (lf 128104984289447) (lf 128104984289447)) (lf 96111964126363120197550110) (lf 729173)) (node (node (lf 117108525670547) (lf 1974465) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 8338874188302428700867) (lf 1826911)) (node (node (lf 120407060603027) (lf 3178813) (lf 120407060603027) (lf 120407060603027)) (lf 4094107669) (lf 8560262142083443769480) (lf 130307497435301)) (node (node (lf 12953329817) (lf 11274616839) (lf 12953329817) (lf 12953329817)) (lf 279256166205571098) (lf 8781650092566125297862) (lf 110016824881924623630434348)))) (node (node (node (node (lf 1204357) (lf 8855504637150434525356) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 16912449543) (lf 15235113123) (lf 15235113123)) (lf 35738222026781) (lf 5704933395)) (node (node (lf 1695903) (lf 16980549861) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 109963645616186) (lf 129204361732267) (lf 129204361732267)) (lf 140200551833759) (lf 423388948615282714)) (node (node (lf 819742003801809030) (lf 3293453) (lf 819742003801809030) (lf 819742003801809030)) (lf 62126769446957) (lf 117111747322053) (lf 1827025)) (node (node (lf 10805813403) (lf 3211601) (lf 10805813403) (lf 10805813403)) (lf 135802102669479) (lf 1053962173398221003) (lf 131957033566408))) (node (node (node (lf 188423) (lf 69826438324303) (lf 188423) (lf 188423)) (node (lf 774711505958748292) (lf 14227767313) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115557187741) (lf 51132995510293)) (node (node (lf 5570207763) (lf 16980353213) (lf 5570207763) (lf 5570207763)) (node (lf 4094009387) (lf 116561655005256) (lf 4094009387) (lf 4094009387)) (lf 12953575613) (lf 1810525)) (node (node (lf 84122774184073) (lf 3162395) (lf 84122774184073) (lf 84122774184073)) (lf 7084346957107568115856) (lf 647239) (lf 811075)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (lf 35737953558553) (lf 15906480331) (lf 130307900334251))) (node (node (node (lf 237585) (lf 1974385) (lf 237585) (lf 237585)) (node (lf 783718705347707014) (lf 102264782405656) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356211759) (lf 9003002017000365523092)) (node (node (lf 1220629) (lf 140204310257855) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 138553095848026) (lf 15906218149) (lf 15906218149)) (lf 5033746499) (lf 121510733455565)) (node (node (lf 32437539397651) (lf 3309863) (lf 32437539397651) (lf 32437539397651)) (lf 12282388643) (lf 128107132035271) (lf 59380406698020)) (node (node (lf 1318945) (lf 14630821978) (lf 1318945) (lf 1318945)) (lf 101717107875993) (lf 7449731143) (lf 59930565189709))) (node (node (node (lf 918828892453732484) (lf 8892402629997261095088) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 125355600674856) (lf 128105521160357) (lf 128105521160357)) (lf 96114251522628260181950494) (lf 729113)) (node (node (lf 954848892909928580) (lf 3195139) (lf 954848892909928580) (lf 954848892909928580)) (lf 11879702695) (lf 46734412128323) (lf 69825364451407)) (node (node (lf 120409073901723) (lf 3211583) (lf 120409073901723) (lf 120409073901723)) (lf 30789681315860) (lf 58829979607107) (lf 9003056068993060733092)) (node (node (lf 2885984291) (lf 12482723847) (lf 2885984291) (lf 2885984291)) (lf 105016045559979) (lf 62127843434569) (lf 132507057873101)))) (node (node (node (node (lf 1335431) (lf 7584211051) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 10200743953) (lf 55528088969251) (lf 55528088969251)) (lf 8389107771) (lf 6107586627)) (node (node (lf 139273) (lf 17114783927) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 128655343566906) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751483038) (lf 121510733439179)) (node (node (lf 13745439023113) (lf 3244303) (lf 13745439023113) (lf 13745439023113)) (lf 91882494649641645491191824) (lf 7822338331541218279556) (lf 14832771233)) (node (node (lf 10805813397) (lf 3195229) (lf 10805813397) (lf 10805813397)) (lf 7010591510958326464662) (lf 5167996997) (lf 1925227))) (node (node (node (lf 1237127) (lf 110621361578709332567638062) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 139101174472877) (lf 414377900465750036)) (node (node (lf 5570256915) (lf 8523726942) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 131954818023496) (lf 7315267629) (lf 7315267629)) (lf 12953559225) (lf 68725718605901)) (node (node (lf 101715094462601) (lf 3178785) (lf 101715094462601) (lf 101715094462601)) (lf 8855301943827363070096) (lf 113263053914246) (lf 15772459235)) (node (node (lf 6375858207) (lf 3219847) (lf 6375858207) (lf 6375858207)) (lf 4362543145) (lf 14832738501) (lf 129207851638955))) (node (node (node (lf 630813) (lf 62129789829200) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 69823350956063) (lf 6375923735)) (node (node (lf 5704425491) (lf 2089213) (lf 5704425491) (lf 5704425491)) (node (lf 3288719403) (lf 138553766936676) (lf 3288719403) (lf 3288719403)) (lf 3615931174303144902723) (lf 139103053766813)) (node (node (lf 50031738740763) (lf 3244331) (lf 50031738740763) (lf 50031738740763)) (lf 837769598262853778) (lf 128107132035269) (lf 128108474425541)) (node (node (lf 10625612834976808796176) (lf 16912523388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 105565532782744) (lf 14966989007) (lf 68727060930661))) (node (node (node (lf 253959) (lf 6577340466) (lf 253959) (lf 253959)) (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117051) (lf 5973286937)) (node (node (lf 30238650343447) (lf 3260675) (lf 30238650343447) (lf 30238650343447)) (lf 12819226795) (lf 55530505183301) (lf 12913288357382577569822)) (node (node (lf 981886983818403986) (lf 3326271) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307680295) (lf 113813212455107) (lf 7449894951)) (node (node (lf 3422871587) (lf 13422362631) (lf 3422871587) (lf 3422871587)) (lf 103916399583387) (lf 114912858317001) (lf 130307900350637)))) (node (node (node (node (lf 1597603) (lf 8523751535) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 12214255633) (lf 55528357437477) (lf 55528357437477)) (lf 4362575901) (lf 14295916691)) (node (node (lf 1187977) (lf 8389492828) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 109964048269376) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738356260913) (lf 122610245066907)) (node (node (lf 31337759301641) (lf 3178773) (lf 31337759301641) (lf 31337759301641)) (lf 132503030849709) (lf 8412670172896167501956) (lf 1712289)) (node (node (lf 14832607389) (lf 3162463) (lf 14832607389) (lf 14832607389)) (lf 9076653869361651826838) (lf 6241787981) (lf 61030076801099))) (node (node (node (lf 40134926082057) (lf 140203907735759) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154436131) (lf 16107044881) (lf 3154436131) (lf 3154436131)) (lf 1135012671898730652) (lf 121510330785941)) (node (node (lf 12013707411) (lf 69826371108926) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 125358553464916) (lf 11879686315) (lf 11879686315)) (lf 12953526433) (lf 12839352759550854397980)) (node (node (lf 101715094446217) (lf 3326241) (lf 101715094446217) (lf 101715094446217)) (lf 417827) (lf 48933703852103) (lf 15772442787)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 466985) (lf 1695823) (lf 1062978719843958954))) (node (node (node (lf 1417361) (lf 62129655382064) (lf 1417361) (lf 1417361)) (node (lf 252224121671548936) (lf 138548666662936) (lf 252224121671548936) (lf 252224121671548936)) (lf 69823216705583) (lf 51682952658966)) (node (node (lf 5704491029) (lf 2089153) (lf 5704491029) (lf 5704491029)) (node (lf 3154468903) (lf 139653681234026) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 16980353229)) (node (node (lf 10404369013426501156891) (lf 3178801) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094058533) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 12953329823) (lf 1105937) (lf 12953329823) (lf 12953329823)) (lf 34638576115739) (lf 16040714443) (lf 68727060930605))) (node (node (node (lf 9961593105864873607174) (lf 2007219) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 116560447045686) (lf 1400875) (lf 1400875)) (lf 140200686117039) (lf 14564270233)) (node (node (lf 3691241495) (lf 3178761) (lf 3691241495) (lf 3691241495)) (lf 16040583343) (lf 11953940561512800755778) (lf 17114587343)) (node (node (lf 4093878299) (lf 3227973) (lf 4093878299) (lf 4093878299)) (lf 279253966913945638) (lf 129206375243971) (lf 7382777894)) (node (node (lf 11208532131) (lf 14630469639) (lf 11208532131) (lf 11208532131)) (lf 855787295844221098) (lf 14027432137) (lf 132507057823949))))) (node (node (node (node (node (lf 548883) (lf 139104127590573) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 15704580202) (lf 12013854883) (lf 12013854883)) (lf 1548349) (lf 696403)) (node (node (lf 1433735) (lf 1859763) (lf 1433735) (lf 1433735)) (node (lf 10994736881380184383522) (lf 138550679928886) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 140200551866543) (lf 51133398278171)) (node (node (lf 100615985488019) (lf 3195149) (lf 100615985488019) (lf 100615985488019)) (lf 62126769446959) (lf 117111747289283) (lf 1827037)) (node (node (lf 4093878293) (lf 3293515) (lf 4093878293) (lf 4093878293)) (lf 101717107957927) (lf 129207314768067) (lf 132506789388457))) (node (node (node (lf 1613957) (lf 8523735147) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 12886089792) (lf 125905424130211) (lf 125905424130211)) (lf 8389107741) (lf 51132995625029)) (node (node (lf 1543675923) (lf 16980549821) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 131954281152576) (lf 1417261) (lf 1417261)) (lf 292768064666468384) (lf 999920078253801626)) (node (node (lf 3246879176145877778440) (lf 3211543) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 132503030833321) (lf 5302198343) (lf 6778806339)) (node (node (lf 4228128799) (lf 3244397) (lf 4228128799) (lf 4228128799)) (lf 3825655833) (lf 14027432139) (lf 495454789460115498))) (node (node (node (lf 6198790635083801870468) (lf 1080995317913600174) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 17046839422) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244527) (lf 8117540287063797563540)) (node (node (lf 12013756563) (lf 17114718399) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 125358956118106) (lf 12685025453) (lf 12685025453)) (lf 5033730115) (lf 14832853197)) (node (node (lf 7969822190145161576584) (lf 3162407) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840803) (lf 396360752573235208) (lf 55531981545509)) (node (node (lf 14966579351) (lf 12885991488) (lf 14966579351) (lf 14966579351)) (lf 3825541145) (lf 6375989323) (lf 62129722712141))) (node (node (node (lf 1417373) (lf 16175145169) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 109962437656616) (lf 128105521160359) (lf 128105521160359)) (lf 96114251527134608856891422) (lf 5973385241)) (node (node (lf 117108525703317) (lf 139654890127552) (lf 117108525703317) (lf 117108525703317)) (lf 7449600047) (lf 1613893) (lf 6376087631)) (node (node (lf 120409073885339) (lf 3277117) (lf 120409073885339) (lf 120409073885339)) (lf 4093943829) (lf 8560262142083443753096) (lf 9003074085041039229124)) (node (node (lf 7084274890716363292816) (lf 11275395112) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 270248416591036442) (lf 1712209) (lf 110016824868412175078228012)))) (node (node (node (node (lf 1335429) (lf 9298240007368015970476) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 16912539772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311931) (lf 745555)) (node (node (lf 1695919) (lf 16980549845) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 116560715481146) (lf 102815948431523) (lf 102815948431523)) (lf 7084410014100092207262) (lf 414381199000682522)) (node (node (lf 819742003734659206) (lf 3326221) (lf 819742003734659206) (lf 819742003734659206)) (lf 62126769446953) (lf 125907840344261) (lf 1826977)) (node (node (lf 10537361557) (lf 3244369) (lf 10537361557) (lf 10537361557)) (lf 105015642742935) (lf 1053962173398212802) (lf 131957033566376))) (node (node (node (lf 319495) (lf 69826438324271) (lf 319495) (lf 319495)) (node (lf 1026913085091496068) (lf 14228267092) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 139101174472891) (lf 414379549934633028)) (node (node (lf 1812127763) (lf 1139544861982818492) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 119860189937736) (lf 7315234859) (lf 7315234859)) (lf 12953575609) (lf 51133398294605)) (node (node (lf 101715094462613) (lf 3195163) (lf 101715094462613) (lf 101715094462613)) (lf 8855234388183685070992) (lf 113812943986883) (lf 811043)) (node (node (lf 6375596059) (lf 3309935) (lf 6375596059) (lf 6375596059)) (lf 4362543159) (lf 14027432133) (lf 130307900137643))) (node (node (node (lf 368657) (lf 62129856946257) (lf 368657) (lf 368657)) (node (lf 819747502366670982) (lf 105563317338136) (lf 819747502366670982) (lf 819747502366670982)) (lf 35738356211743) (lf 9003002018649834291348)) (node (node (lf 1677893651) (lf 140203773386943) (lf 1677893651) (lf 1677893651)) (node (lf 15906349229) (lf 139652607492186) (lf 15906349229) (lf 15906349229)) (lf 5570617411) (lf 139103053766869)) (node (node (lf 50031738724379) (lf 3326247) (lf 50031738724379) (lf 50031738724379)) (lf 12282388627) (lf 128107668906183) (lf 55531914428452)) (node (node (lf 35736342749209) (lf 15301910628) (lf 35736342749209) (lf 35736342749209)) (lf 106115288604825) (lf 7449862223) (lf 59930565189677))) (node (node (node (lf 253969) (lf 811091) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 128654135607336) (lf 128105521225897) (lf 128105521225897)) (lf 106115691405495) (lf 5973385289)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 12819243183) (lf 55530505150531) (lf 69825364451359)) (node (node (lf 120409073868947) (lf 3244351) (lf 120409073868947) (lf 120409073868947)) (lf 32988704571412) (lf 12175256455500821782594) (lf 9003074083391570215076)) (node (node (lf 3422855203) (lf 12483354682) (lf 3422855203) (lf 3422855203)) (lf 105016045559963) (lf 62127843418185) (lf 132507057873069)))) (node (node (node (node (lf 1597575) (lf 69826572574827) (lf 1597575) (lf 1597575)) (node (lf 3020202019) (lf 10201735192) (lf 3020202019) (lf 3020202019)) (lf 68723570860077) (lf 6107586579)) (node (node (lf 270353) (lf 17047675062) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 131953878499386) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588483047582) (lf 121510733439131)) (node (node (lf 31337759301653) (lf 3260687) (lf 31337759301653) (lf 31337759301653)) (lf 91882494649641645356941328) (lf 8412634141899923931268) (lf 1810593)) (node (node (lf 12684894365) (lf 3244381) (lf 12684894365) (lf 12684894365)) (lf 9076653869361651925158) (lf 6241755211) (lf 61030211084331))) (node (node (node (lf 1368199) (lf 140203907735787) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 15302008932) (lf 2751782947) (lf 2751782947)) (lf 139101174472861) (lf 414379549934518292)) (node (node (lf 3025491222364862709779) (lf 8523726910) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094009381) (lf 138551887888456) (lf 4094009381) (lf 4094009381)) (lf 12953559217) (lf 68725718605853)) (node (node (lf 119309428007063) (lf 3211553) (lf 119309428007063) (lf 119309428007063)) (lf 1466419) (lf 1646665) (lf 15369789635)) (node (node (lf 3468267126628559306774) (lf 1089543) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4362543129) (lf 15906480325) (lf 1071986469458690250))) (node (node (node (lf 630829) (lf 62129789829168) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 125354526933016) (lf 26940786663461) (lf 26940786663461)) (lf 34638576148527) (lf 51682952757318)) (node (node (lf 1946361877) (lf 17114833089) (lf 1946361877) (lf 1946361877)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (lf 13356277955) (lf 14832804045)) (node (node (lf 50031738707987) (lf 3260715) (lf 50031738707987) (lf 50031738707987)) (lf 4094107699) (lf 114912455598217) (lf 130307497681093)) (node (node (lf 10805829789) (lf 17046741118) (lf 10805829789) (lf 10805829789)) (lf 1531963) (lf 16040730831) (lf 62129722662989))) (node (node (node (lf 385055) (lf 2023669) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 102266795671606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691372719) (lf 14564368585)) (node (node (lf 2080579607) (lf 3293443) (lf 2080579607) (lf 2080579607)) (lf 16040452267) (lf 55531042054213) (lf 14967070927)) (node (node (lf 981886983952621714) (lf 3350935) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307680279) (lf 120410416455883) (lf 6644359207)) (node (node (lf 6644097059) (lf 13422878792) (lf 6644097059) (lf 6644097059)) (lf 105015911276715) (lf 14027448525) (lf 139104127639757)))) (node (node (node (node (lf 873787397950718084) (lf 7584211023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6778331173) (lf 12215001142) (lf 6778331173) (lf 6778331173)) (lf 8389140541) (lf 14698569923)) (node (node (lf 1319057) (lf 8389492796) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 116561118134336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738356162593) (lf 122610245001371)) (node (node (lf 18143619751945) (lf 3195157) (lf 18143619751945) (lf 18143619751945)) (lf 106114751783081) (lf 1630279) (lf 999920078052524192)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9076653868811560468630) (lf 7315529805) (lf 495455339820105802))) (node (node (node (lf 9740061028098951421958) (lf 140203773485263) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3691307043) (lf 16107315312) (lf 3691307043) (lf 3691307043)) (lf 1135011022429847708) (lf 119311307415701)) (node (node (lf 14161191059) (lf 17114783983) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 128657088397396) (lf 11611234469) (lf 11611234469)) (lf 12953460897) (lf 12839492372788973043740)) (node (node (lf 6789122479188201341064) (lf 3178789) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 417811) (lf 44535120453641) (lf 1053967672365564066)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 466969) (lf 5436465223) (lf 1071985919098699946))) (node (node (node (lf 1679505) (lf 16175194345) (lf 1679505) (lf 1679505)) (node (lf 252227970163589128) (lf 139648178307096) (lf 252227970163589128) (lf 252227970163589128)) (lf 69823216705567) (lf 51682550005782)) (node (node (lf 10182981046451145187346) (lf 2072817) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4228243499) (lf 138554572243056) (lf 4228243499) (lf 4228243499)) (lf 14161600707) (lf 16980353181)) (node (node (lf 102815008792731) (lf 3211569) (lf 102815008792731) (lf 102815008792731)) (lf 4094058517) (lf 7969930299079227113608) (lf 134705812644037)) (node (node (lf 106113677893785) (lf 1187975) (lf 106113677893785) (lf 106113677893785)) (lf 2287666513556575436826) (lf 14966972615) (lf 68726792429645))) (node (node (node (lf 1302673) (lf 2023651) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 119858981978166) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117023) (lf 119311240331416)) (node (node (lf 84022336846697872777953286) (lf 3211529) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8781505959783715651750) (lf 11953940565911115702338) (lf 17114587295)) (node (node (lf 6241361947) (lf 3342661) (lf 6241361947) (lf 6241361947)) (lf 279253966913945622) (lf 129207314784459) (lf 6577242150)) (node (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (lf 855787295844221082) (lf 16174948557) (lf 132507057823917))))) (node (node (node (node (node (lf 548899) (lf 9298240007368016167116) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 16107044871) (lf 15235080355) (lf 15235080355)) (lf 4362575931) (lf 6107603027)) (node (node (lf 1695879) (lf 1728691) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 139650191573046) (lf 96218878664867) (lf 96218878664867)) (lf 140200551866527) (lf 52232909905995)) (node (node (lf 711652314142883974) (lf 3244301) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737416605737) (lf 125907840311491) (lf 1827033)) (node (node (lf 6241361941) (lf 3342667) (lf 6241361941) (lf 6241361941)) (lf 105015777091751) (lf 981897982156300482) (lf 128108474212521))) (node (node (node (lf 1105927) (lf 7449960527) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 13422362641) (lf 125905692565667) (lf 125905692565667)) (lf 95509714830349899919622172) (lf 51132995624981)) (node (node (lf 1812111379) (lf 16980484317) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 138551351017536) (lf 3288703019) (lf 3288703019)) (lf 292768064398032928) (lf 990912328639266970)) (node (node (lf 3246879176145877762056) (lf 3227927) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 132504104607917) (lf 598087) (lf 6778806307)) (node (node (lf 6375612447) (lf 3309933) (lf 6375612447) (lf 6375612447)) (lf 466999) (lf 13758980293) (lf 131407546245323))) (node (node (node (lf 7379382255801213173892) (lf 1144046262788145326) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 92369177608216) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244511) (lf 9003002018649834406036)) (node (node (lf 14161240211) (lf 17114587327) (lf 14161240211) (lf 14161240211)) (node (lf 15906250925) (lf 128657491050586) (lf 15906250925) (lf 15906250925)) (lf 5570601027) (lf 16980353243)) (node (node (lf 7969822190145161560200) (lf 3211559) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840787) (lf 396360752573218824) (lf 59930162274341)) (node (node (lf 14966841503) (lf 13422862408) (lf 14966841503) (lf 14966841503)) (lf 106115288719529) (lf 7449731147) (lf 62129722712109))) (node (node (node (lf 1679517) (lf 16175145137) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 116559507521576) (lf 128104447402121) (lf 128104447402121)) (lf 96114251527134608856825886) (lf 729161)) (node (node (lf 702645114753925252) (lf 3162371) (lf 702645114753925252) (lf 702645114753925252)) (lf 4058562945784431853606) (lf 46734143692867) (lf 8523604059)) (node (node (lf 102815008776339) (lf 3309885) (lf 102815008776339) (lf 102815008776339)) (lf 32989107339300) (lf 1663051) (lf 9003074085041039229092)) (node (node (lf 1335331) (lf 12214255623) (lf 1335331) (lf 1335331)) (lf 279255615845777434) (lf 44535523156041) (lf 132507057873125)))) (node (node (node (node (lf 1597573) (lf 9298240007367613317292) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 17046683655) (lf 1351717) (lf 1351717)) (lf 4094124077) (lf 680003)) (node (node (lf 927837191354318982) (lf 16443547861) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 119859250413626) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548590) (lf 423388398255423514)) (node (node (lf 1253401) (lf 3162383) (lf 1253401) (lf 1253401)) (lf 91880723694654925561987088) (lf 125908377215173) (lf 1810649)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (lf 135802505322663) (lf 1679437) (lf 128108407095464))) (node (node (node (lf 581639) (lf 8523735119) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 14630469649) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 139100906021037) (lf 414379549934632980)) (node (node (lf 3422740499) (lf 2089087) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 125357748158536) (lf 3288703013) (lf 3288703013)) (lf 12953575601) (lf 68725718605909)) (node (node (lf 119307280507029) (lf 3244315) (lf 119307280507029) (lf 119307280507029)) (lf 8855301943827497320592) (lf 109964519030918) (lf 7181459523)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (lf 3825655849) (lf 14832771277) (lf 131407411962059))) (node (node (node (lf 630801) (lf 62129856946225) (lf 630801) (lf 630801)) (node (lf 819750800968704134) (lf 109961363914776) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823350956087) (lf 6376022087)) (node (node (lf 1946329107) (lf 1148553160883421374) (lf 1946329107) (lf 1946329107)) (node (lf 8707709976289488486564) (lf 128658162139236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644359235) (lf 121510733455517)) (node (node (lf 32437673615379) (lf 3162411) (lf 32437673615379) (lf 32437673615379)) (lf 12550824099) (lf 128106595147913) (lf 59380406452260)) (node (node (lf 35736342732825) (lf 15704563818) (lf 35736342732825) (lf 35736342732825)) (lf 105565532897448) (lf 14027448523) (lf 68726792478797))) (node (node (node (lf 385041) (lf 811059) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 131952670539816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405487) (lf 48933972287513)) (node (node (lf 30238247673875) (lf 3227907) (lf 30238247673875) (lf 30238247673875)) (lf 16040468655) (lf 55531042021443) (lf 8523604047)) (node (node (lf 837756402579759250) (lf 3277119) (lf 837756402579759250) (lf 837756402579759250)) (lf 32989107224596) (lf 12175328513094859710530) (lf 9003074085041038983332)) (node (node (lf 6644080675) (lf 12885426183) (lf 6644080675) (lf 6644080675)) (lf 103916399648939) (lf 12396576851988690042896) (lf 139104127639781)))) (node (node (node (node (lf 1335443) (lf 62129856929871) (lf 1335443) (lf 1335443)) (node (lf 6778298403) (lf 11274616849) (lf 6778298403) (lf 6778298403)) (lf 68723570860061) (lf 14698586323)) (node (node (lf 401425) (lf 2072701) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 138550948364346) (lf 129205167055019) (lf 129205167055019)) (lf 9371806279240076607646) (lf 121510733373595)) (node (node (lf 18143619768329) (lf 3293455) (lf 18143619768329) (lf 18143619768329)) (lf 97318524526761) (lf 8412670170696942895236) (lf 1777873)) (node (node (lf 12684861589) (lf 3277149) (lf 12684861589) (lf 12684861589)) (lf 9076653869361651925142) (lf 7315497035) (lf 59930565173323))) (node (node (node (lf 1630343) (lf 132507192090831) (lf 1630343) (lf 1630343)) (node (lf 3154452519) (lf 15704342545) (lf 3154452519) (lf 3154452519)) (lf 864795044787617948) (lf 119311307530437)) (node (node (lf 10134659219) (lf 8523595838) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 139651399532616) (lf 7315234853) (lf 7315234853)) (lf 12953559201) (lf 68725718556749)) (node (node (lf 88520954912905) (lf 3244321) (lf 88520954912905) (lf 88520954912905)) (lf 450611) (lf 44535120453701) (lf 15369789603)) (node (node (lf 10805829787) (lf 1106053) (lf 10805829787) (lf 10805829787)) (lf 532537) (lf 15906611405) (lf 1071986469458690218))) (node (node (node (lf 1207006484530167824) (lf 508967238280806448) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 26940786647049) (lf 128653061865496) (lf 26940786647049) (lf 26940786647049)) (lf 34638576148511) (lf 51682952757270)) (node (node (lf 46731190542357) (lf 2089201) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 131957099724906) (lf 4228259887) (lf 4228259887)) (lf 13624713411) (lf 16980353237)) (node (node (lf 10404224882845128286226) (lf 3309867) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825623077) (lf 128107668906181) (lf 134706081112293)) (node (node (lf 106113677910169) (lf 139271) (lf 106113677910169) (lf 106113677910169)) (lf 33539064487979) (lf 13893198023) (lf 62129722662957))) (node (node (node (lf 647199) (lf 2007267) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 105565330604086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372703) (lf 14564368537)) (node (node (lf 3691192343) (lf 3326211) (lf 3691192343) (lf 3691192343)) (lf 12819226791) (lf 55531042086981) (lf 17114587355)) (node (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (lf 30239992635415) (lf 129206509478091) (lf 7449665575)) (node (node (lf 6644129827) (lf 14227767303) (lf 6644129827) (lf 6644129827)) (lf 105015911276699) (lf 14027448521) (lf 139104127639725)))) (node (node (node (node (lf 1122437) (lf 7584210991) (lf 1122437) (lf 1122437)) (node (lf 6778363941) (lf 12482723857) (lf 6778363941) (lf 6778363941)) (lf 68723839311917) (lf 14698569875)) (node (node (lf 1450129) (lf 8389361724) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 119859653066816) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 35738221944865) (lf 120410684874907)) (node (node (lf 48930482233365) (lf 3227925) (lf 48930482233365) (lf 48930482233365)) (lf 132503030849705) (lf 4899528771) (lf 1859683)) (node (node (lf 1302559) (lf 3342687) (lf 1302559) (lf 1302559)) (lf 1515577) (lf 6241755205) (lf 495455339820105770))) (node (node (node (lf 9740205143287027277830) (lf 140203773485231) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3691372583) (lf 16912449553) (lf 3691372583) (lf 3691372583)) (lf 1135012671898615964) (lf 121510330671253)) (node (node (lf 10403111059) (lf 17114783967) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 131955623329876) (lf 12684992683) (lf 12684992683)) (lf 7121298999747529801888) (lf 12839492372788972978204)) (node (node (lf 7969714099905612644488) (lf 3195173) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959873587) (lf 44535120437257) (lf 1876069)) (node (node (lf 12819095707) (lf 11275378728) (lf 12819095707) (lf 12819095707)) (lf 35737953443865) (lf 6376005711) (lf 1941613))) (node (node (node (lf 1286277) (lf 132507192074417) (lf 1286277) (lf 1286277)) (node (lf 252227970163572744) (lf 100066832859176) (lf 252227970163572744) (lf 252227970163572744)) (lf 69823216672815) (lf 1777753)) (node (node (lf 86321931657363) (lf 16980517057) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468971) (lf 139654083887216) (lf 7449468971) (lf 7449468971)) (lf 15235342531) (lf 139103053717709)) (node (node (lf 120407194837147) (lf 3309873) (lf 120407194837147) (lf 120407194837147)) (lf 3422855189) (lf 8560226109437932765320) (lf 134705812644005)) (node (node (lf 10805813401) (lf 10200743943) (lf 10805813401) (lf 10805813401)) (lf 279256166205636650) (lf 16040714439) (lf 68726792429613))) (node (node (node (lf 1433745) (lf 2023635) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 125356540198966) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309487) (lf 1794139)) (node (node (lf 87421443301523) (lf 3227913) (lf 87421443301523) (lf 87421443301523)) (lf 1450033) (lf 112713432342723) (lf 140202699612367)) (node (node (lf 2214830101) (lf 3162443) (lf 2214830101) (lf 2214830101)) (lf 252231819058266134) (lf 120410416439491) (lf 7382548518)) (node (node (lf 12013838499) (lf 15301640199) (lf 12013838499) (lf 12013838499)) (lf 855787295844155546) (lf 16174948553) (lf 139104396091597))))))
set_option maxRecDepth 524288 in
private def p2307197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf44444c63904a1de2630c8250ef523b6476821d1431317e12a84a098bb13cc3a44c5b89d2316628f854298af183c58b4c558dc61a82629c0f7189931463e4889c989f08e43be4c4d88860df2625c7230f96312627b8748988f03dc50a4c458e462d1a621c1cf01aa0482475c9b311d52c86590807a92b3227452048f992b215b447c898698830ad415784a8987b0cdc1bf48f181ee0dfa476ca390e4623c451e87c11026083c32f87490ef621540f482af04a6276404f809b01221dec3bc885310aa08cc26185990a6e16f4137839f187a23b4475890512f2002402b84f9067a03443058369031218ba61ec2d513b20244488894712ba01ec120830f089a03ec4a4c33706f923c61078a390e46085c10f8c3d148a209412989d9013e026c048877b0ef208cc13987891452148429288b3116a0b840d9807b1222244c47688f111d625444c089490012090419e845910e609fc30a8c3f8f4a1e7c2cb856c987b234446c8a41144a1f2457e4c3b904a2fa261cc09f013609bc13c82330f1230c45144c3781aa0da25c9c0d9172530d61d38a1c98670edc5124c318a4e1df2617c407094530b61398811185708cc3bd4c29876e23a619c840706cd229647488a5184f234c5224c25841e308e3df8b60983b149c51448a591d23074512888b146a229451c872310f621d44ec809100fe016c412877b0ef222cc45a823305c217240d98441089e112403d8a1d1442244c1ce839507f623c409a829d12920f4c0f38253048130863e08c00914b22944744c1f8dc61a8a481c90300ad307647088e8983718144394c19880a227a60bc413113d23a6383870f0cbe23a451486750cf628b450a8605145a290443b8a39077a0364448862f0c62305c44c84e50f7e1f0c1b78a3d041e1e0c3b448e98e0e1c3c51c8a4110f621e4048808100fe01f402e805b00b214d44748a35111e28b433e810f182e1f0c3e88a3d11ae238c5228a25087e10741db8c090d5e1ae451886a30d42162400c801b0f9e015c0b7829d120a0fec4768441126a22dc25186f103a1305e4478a2d147221ec43c808100fe017402d889b113a1abc202841d082628c45128a210d42236c4718589148a28f400d8815053a305645a844107f523a64ec80910e461f243a4874b1136227427984e9056a062402b890311d2085c1ad88e710e618440044b1791d22c5a609c5270ca930463e4889a981f1814606c0d90c5d302e3df889a9813107444f4c0790222c22602c0d906d1300e3e1889a980313d43a4497f936225fa21dc4d70b4e146221cc43b00ca10e221ac6170d4510ce21a843297ff0f1c1ca4bfd8b66144a5fdc5b30a312fe61dc8bf78076049a368c6d30da12fd61e68bf383c60512389c7130c992fc6121827497df204445a4bed902222ca5f5c6d70a1e19325f4c44f11692f9e119839897cb113c45b4be380f6118c5f0c915135625ba5efc2330efd2c8e591899297bb112445b4bdb880a0dba5ecc72916112f5e3998888977316fc5dc499b9362266a5eac31d097d246603d88f912312f4e20983e097a322143db4bcf82da1aa25e6c8710c612f2e0b684028ff71fec0354801905e22ca3ffc7ff10012f2640d8bc78e421de25e2c7210ef92f0e2368b9a97830d2424183fc977f20c445a4bbd85ee023a5ddc51d0ef12ee62e088b2900320040354bb7904a1e025dac6d51767142c3214bb1867e0dea495c9b112552ebe37188b6975b22dc2e688b497571aac3514ba980f60564488892d936624b25d3c349085a0ff25d2c441116d2e8e32a85cb11652e8641088b2973f1b9c45b4b9d8dea160c3524b9b86920e5a5ccc41d06dd2e5e394877a972b14440354b938c0a18c25c8c40d113d2e3e402806a971b1b8c4594b8b866e0daa5c4c61717092e1e2c286a8970b1b0c3514b838dc622ea219c43300d52e0636b864296ff180c4394b7d903622d25bdc50300392de6292877896ef0b8445a4b75869a0d2c00e4b73935e25225b8c52b0caa17343bc4b6f8e5221ca5b6c5270a852dae41288b496d31834372852b0ca9255649889ab12a92d9e19c841306cd2d96395860f10e52d8e27a874c96c31c843a54b5f8fb21f6c02b4b5d8ed61d9c2da87fd00d52d6e3b587670b6a144a5acc2990f792d5e39187c10f3d2d5639187c90f392d4e2c2829900392d4639187a4969f16ac160806a969b0a4c2014b4b910e0fc43514b498e6e22225a3c7c10e912d1607d80f915ed2d0e107836696830d9c59fc20f0ed92cf6065836a967705b43514b398a3a178a59bc0f706f92cd611c837a966716dc3da4b3181a60da2597c0d30c5d2c36004821f16192cb630f861d00391b46368806a965710c45834b298f6e1ef416685ab00d52c9e41f883d011d2c9602b81d1120a2c8e4d989349643244458fc057163b23b44824b1b90261dea58cc8e901a62c5e4738008962b1ce42c287ba96271ce439d801c9623036c587c009161b015c47389b112052c2e48789b113112c262938778960f1fdc3fa806a960b160c37f86a0960722344564b0188b222d257fc7d315fb107444e4afb90f221dc57cc52d0afe138a57bc23d047e2bd6004807b11d626cc4884af3922201ea578c0cb01912bbe19f887295db136426b87b495d70f2c0a24ae98cce29e2573c3a7076e29da572c16f001601aa571c021017206340b7807d00d5) (q (ReplayFast.packedGroup 6 0xe9c40d876f066e22d4230845f12091dbe11e872d0ef51da63b488770edd359e5618a2b13ee22cc45a8bb90bde06cc22f8b0a97c317ec38e4b5f903a207c03d8be108cd2c2e585807a92230a641fd49059036215442c87db177201ec48889b3120a24fc5af822101aa0daa59ec3a7066e0dfc119827704ea12f41078b3d028d33fe20284b506ce083c1384bcf86a233fa5a9c81b17192c9e390874b10aa1dec10782ff046609ba589c3c716a60e4c1198b1311262b0c5938aab0a4e359c3bf4b27878e2d4c1c98245048e2c4c4498ac310fe359c1c9823313f228b43bd88b30efe1b8c373851d15722c9c04781db02d60722593c729157a27e44e48b270b062f3c00e4bab8086078c33d814496f7197c3358a5100862fd25a9cd1d16260e4407683c711262b0c43f834913f2272440d8d77157635e445986e30dce2ae44708ac11ad214742938aab16f62eac0de8b530d462af43558c02975727e45168d7b020e2af405f8bab18052dee33d8b7a96a70d245a94d7b820e02fc20186a9052e160c0474b7b8f0e040402182750ac208945bd4d699ad21de26bccb1307220f1c1a489c90cbe199c3358aab14a21e1c08081e3008609dc0a384b501d606341fe4d779626224c561881b0e4222cc4708bc91582193c3e988730e9635d61ad889c9ae717942ae4d71880a22726b6c7d311392c4e1e38349072a09141238bc313f228b44e48b130cbe199c3358aab14a204040218d4303c600740a3808f0a5a17dc2b18263097e2cb621580ea964f1c7c390872915762af4281858109c52c4e5968ac3078e0d241ca8233178603b45898aab0a4e356c37188cf10221dfa589cb2d15860f1c1a48395048a091c1198bc301da27e451689c9164e06f40e281051782100c5d388cf003a101421584291582204446c889d00d60a743bf8abf0f7e1f4c2bd84ff1626147455d84e30f0e21e43b24b2793f228b40478d6d119e2044593877b1adf1ca455e4d6d8dc61bfc32b8d6b8c1a2ae26b4c86d0cb12cb65968d67903634764718abe965b0f1c1a48395048a091c5e18349072a08cc4fc8a2d139222cc37186e715722cb43bd877f0e3e1c8439485271a3a2aec55e8aab1ace023c5a9c16b020a100c5a986a89acf2cb42c186a902da00742818afa9acb14343b24d6388060fec0c78b2890131dec3bf886f0ca60dfa3fdc7fd0ff5201e403806910113586390881b0ef5357e19f845907c1357658088b50923112453b448f80ce0194405439b892202242474393873622041c94d5b8a4e196a6acc0f70cb5355e2308d558de222da6a9c0f70cd219626a8c2f50539353e37086df00d5353636d86dd00d5352e2de86549a9312cc25583949a8f019c03484369a8b071c2494d4388ee040c1cb4d41952610345514b5b96b600943b54d3f8e42300269ec33f1a77110c1bd4d39844a1d9a5dec035177934de01080250c9134d619c833714e9138635186a509c21622699c9b1121d34c626b85889a5f0084012864a9a5b1b1c1ed4d2b80f603f448a89ab125134a61db84a69a4f0ce41b34d2589060e72691c337166d3486186885a99ab028404d851d0a4e335268fc6530a89347659688889a370c342534d198e4232ca68bc6c31459343e03f805b137627746874d158e5220946524d13866e0e9c1be4c67803202fc6334d118f66100a687c20b16260a72686c07d00b2342e062816e9a13036431a4b75937627745ba4d0780fa01641a4834d02dd341640887b69a0713d431a4d01888222d267fc0bf07f933f610e836a99f7028404d89dd0102158c2b285010a6533e64128a3899ef206c3bc4cf58076096a658c673194300ec2a1479b88820e521edc3db194229121edc79b14821aac44f84050f36290451886ab18160f6a656c441089e112465848ab8c1a304a1edc6e70c1a0f6a3cdc8d3114e22ac51886ab148a1b5c51686070dce0f6e3cd868b116e0cd40a4844107b632b2679c66d0c5914fe29f825e99e313943164cef889222d2676c44116f933ae19c836899d3083c6144ce794721f044768c6a99cb0de43bf4ce386fa2d141bd4913922601ea670c5270cb1337e076813c99bb1cc44394cdb8f0a286266cc459116d335e00c816d18cd33562ae8a2899a71efc668c6ab1135328635588d311b63282667c7d30e9133362028ccb8d56227a623cc4706f9332660c8bc0998f1aac6044cc584720dfa450c7bf1141330e42387b4998328d465fc7d3113532f62068a20997711b45104cb990261ca43bc4b598e762d6265bc33706cd31f628e8c7c996b08745b04cb3843a1d32658ca21143a0d241fe4caf97da1ed2656c3fd144132ae3df87489953206c4594ca781b20daa652c2390ef5328e10e8366981b19c4606479b8d1221cc45985670e3e1e6c40887b5147132865208c091449327e20383e0993b0cdc4394c9b8c0a304a64cc41d192f08741b74c95861a0972649c51d0ab932463318c8f8c0a195a646cc8b142930863918c20991719946074c8980fa01640638170990f03b432b4c8580b226ec05e80ea990703dc32b4c81861a215263fc6050c5931f6408877898f720544594c798e461f043a54c7789ca18c263ac405115931ce3918c718f921d2a637c33f183531b641288b298d331a44768a3918d71c8c3a54c6994721f243e08a4111ba28f2633c5890d513196302862e8e7b) (ReplayFast.packedGroup 6 0x28062c284e293fb1ed416087bc93f30af411543a9867e110c1d48b3493eb2bb439985110b0e1ed24f4c21b16c127963308c9a803b274400e49e1939227a24eec9c513c9276e4e089e093a7274c4ee49cb93aa276a4d9c9cf136526c64e389b0935f26f44d749ab939a26aa4d1c9bf134526764e1899c9327272c4c949f188da2e9a047c9bb011d26164dd898492eb26e44ba4031803e00c2013c9b5004d27b60118b2c936f0ba46de4049803e0122022c01f0089011e00f8046807f024c01f403d812600f2020c093008100fe014803e807b00a401e404180520102047c9b7011d005600a808e8027004c04740118022023a00eca09003927a64fc801c93cb27c400e49e193d200724eeca0d0039276e508801c9367281400e49b193ea00724d7c9e1003926ae500801c9347279400e499d93da00724c9c9fd003926164ee801c92eb276c00e4085810a0072041c083003900de01b801c806b00d400e403180620072013c0270039021e043801c806700cc00e405792ea015a004c975001125ce4ba897292c325d44b0493b92ea24ea4a6c975129924064ba890080f7267403d48f5933a23d24c0c99d130924264d5890891ef26ac47b48f3935623ca477c9af11dd25064d78940924f26bc493491f935e247a47fc9af11fd25a64d989a292a326cc4c9494f936626024a2c9b312a124fe4d9893e923b26cc48e4923936225a248bc9b1129d24564d88944921b26c4491407b922e01ea484c91500f5015e4868056920f241c02b48f79212015a004c8f7001123d647a800891e723cc00448ef91de00225afc81b16bd356e3338d5a968b00ac5a24af7805a2bda633c61f18cd335e30f8cd69b471ccc6d14c43876a310a6e0c81317b12ede3948bb69a870f246a14313812e0c4a188c09706210c5604b831483a702540e941d1812a0742187c097061d03f601580fc848300b412045ef813217ba2f8c0990be12cb615e8b2c9b7b027c6de4bfd804a2ff25fdc02517f514ce01b85328a5f00dc2974531806e14c228bc0250a2d012601880488c03028430040e78042039a074c02101d103ae01080ea865b027c196432b813e0caa198c09f06610cce04f833283cb02740f2404580620112023c031008d041e0198106821700cc085410980660422127c035049d0436019810c8a270094289432f813e0cba118c0230461093601a824c84a300d4128424b806a092a28cc0250a31145601285148a37009428d422f804608ba116c023045908ae011822a961700845854d318b4e34c221dc0250875239e390872b0e5a002411088e7136224f26dfc66b190536f615d832e9b7701a421f4db9808605126dbc815116936d62c186a09b67160c3dd4db18a4e362a6d7c5830f69202647188089b5b160c2f14809901211cc5618ced157d36ae371871c9b53117c45a4da78086051a6d2c6e71165368e3f887b50b4e1d926d0c1c107f9367e3f587ed00d5367614883fa9b37061c44f4d339a6601ea6ccc2c10539365e07b8d1d8a4e35a2404c8091a39365615b83669b2715142a384c309f93646212889e9b1f0b94171837a9b1b0354212836896cb0cdc1d38b13884a227c485c18706d1241602b899d1215202646d8ac3162629ec4828aab145627dc333881b11661bbc19b83a70a4e2d944048b451ad1362e3738d898c1a19526c3c86d0e91361644383fc9b071efc3b64d7d8f8622726bbc4e50a81359e19b80f7074a0dfa487c721157523ae4758008920b2c4c53d8905066e0f34528839f0a6a12641298a2b13ee19ac07b837f06fa0b8446d8ac308c235f445986ef11c6238403d8abf1582243c6bb89b10fb61f644ad8d67061e21626c0c6ab0d4135fe06680b49aef2b044298d7711352c761878057163a25726bec8b10eee196a5e8cbd107f525ee4d7897a9aef166c6b34cff85ae0b541bd4bcf852e0fea5d5c98b12f326cc4bc4b7b8f822af2596c1fd045d2c9e021813c961702e40c680ea920b2cb45898a7b04a628ac4fb8b2705fe0ca418e84bd096a2afc5858abb11b62b0c5bd8a5111c224145604b7b962629ec1d38a7b066e1e1c4fc8043027a032c1b5820f04ea094459ec20504060fea585cb2706522afc17f8b1314f614d451589f711b62b0c4708ac10fa632fc42d88551aae166c5dc85ef10462c2a593cb1314f62c9c3c38337167a101467f4b3d962629ec59383370f0e2cb425f81cb16f60e9c59e827704660dfc07b8bab14a12c9e5898a7b15762c9c5e78405066e33fe1d3836719fe083c119827906fe010c07b8a50979f2aec5938b2d162629ec25f81cb16f62cf413b88db158634741198d60964f1e2455f8b27080a10b46b68ac0964f2c4c53d8b2d16f61e2455f84bf03962cf446d8b26967b00e40218a5101ee0ec40924b2d962629ec596878701da27e46bb84b5179e0424021867b167935de5898a7b165a0cdc3c380ed13f20e9c1bf823304ee33fc02184bf0372042a596cb1313f22cb425a8bcf021a06f46bb888107f935de59684b513f22c4c5e7810900860ca455f8abb1afa2c9e5938ac2965b2aec68e89f9162635fc56089c90fa62cb408581b91aed2cb6021867b03c6051c25f80b7165935fe21684bf179e06e40864b279036238459387d3158135f658989f911aa2f3c560810d0fa607145938d7b9022233a6bcc811171935de6b884be920b))) (q (q (ReplayFast.packedGroup 6 0x2cbc77d4f739cb60eec51f8a0b067230dc3778ee71dea38ac7b38ad31ee319ac3738acb181e2b047b7c6751edb1b0c30b8ec29ed322dc22488b31ed23dae40d8aa49ed322cc4708e629ecf08743ea836b0e9603347544f658a4e3d8e3bc886d0ca93c1e1a58f069ec325ec4834f5f882a3d763ed889c9eb70adc44e4f598a1e223c3b24f578fa222727aac34707c13d4e39682350ef53d463218f4f89ae3d362d385149e971a8c782864a9e93149c2a04f47888a111c57a4f458c0a2b0a743c20f1d0d3d0e39788729e83189c48388730e5e23ba79fc51f1e613cf6065864a9e770b8416b825c9e73184c79bc72b10e53c2e44686170d9a191a764cf0b03a107de0fb8ec89d7324144ab841306723ae279ac30f10b53cb61dc8c049d732d9c75c8f2c9e67143c3244f318c1e1952797c3090fb62152796c3e504220a02795c0ed191d3ca630286549e4f39ec5d44f25869a0d2c4ee4eb7877230dc75b4f23880e38c2790cde10d4d3c7e20283689e3b175c2c44f0d9e1a1a8278dc7e70ec93c6648b82809e2f17b43e288529e2b0d2c39d88889e2709ec1ef4f118d1616543474f0f8ade1a3a786c1c10d4d3c2e48489389e13133c32a4f0784920e52782c18d0172039a781c88f15a53c0611c8bb09dff223430b86cd1a5e190c32384350d42032c0c680b902de135c2d38369011601f42028589160e2c0a485c33912153bf639387250b462c3a5d4c33906d20f841ef80d3035a2ea277acee71dea166c58f4efb88b6117475686050e5a21ca77ccca914dd3bde44587ef1159242e208890a9deb22c477388531de7168c58f4ef185020f9a777c21106d53bb63f7876c9dd70a040f8825a986f0ce42088c369dd3105444e82ad07bd38b64118e2c9dcf117422d8af29dcb2ee42e585449dc71f7c4f44ee181c6067276fc4f10a8d3b762098339182e3b6e1f08683116d3b663578c169daf206c55f41a9835202b40ac4ed58e421d3275cc1ab1d713b4e35d88f7132d3b462d186bb1332103c02b4ecf8026268a70fce1f01b93b3632d8655016203f2765c0a50c22195a764c79905013b1e28787689d8b151c5134ec3911e143c3214ec19a4e103c75fc211161d3af630880ad0cad3aee28486429d730ce4207836911ee029c49881589d6f103c58f4eb581b60db25d1c6ef17453ace37788009d630eec19c8413182e227472d8d271cf60da42d1821101a6189c481890711de21cc49589170e5e0564757c28107c93ab66998ead15e5035e06b81269d5b240c27588ea9d57172c32a4ea98e4e1c944754ea798ca167c3184e8d8b9a181437888730e4e1c947464ea58c12182c4754ea38e661d9a750c20305353a7e06d80d31206241c58b88ff046a00fc12d4cf18d5633c274ecaa908862a1a74dc34b069a272a74cc4f50c613a5e049809704bd3a560a486a29d2713d4316886d16c53a4616c82e304b13a3e26488729d1b23cc47789311226056416f83e69d1718bc31a8e5309ee240a597c60b165d13ae30484eb0c593a26351814907c13a1e272876c92ab05644aa82809d0b27343f787f9139e20544e84e8395a220545674e81954620545524e7f843a1d2a73ec73b051e1eda73dc339082239e606d83689cef005400880349ceb00ec12e4e738fce1e42738c79f0b2e1e92737c0a702b139b64a28af29cd71ccc3f9876c9cd300ec2a34e4f843a1c8465a88311c9d399e10e8d269ccb08743a74e6390362b725d4c2df175139862ec8d309cbf1cac72ec72d15e9396e1dd840f8672103a72cc36b0c5321b4314874c9caf206c5804e5583fa1db2729c6090c162c5a728ce4910e6185630a88ee9c9f1d3457985a1163d39363f18e4b80ae26a2724c72f0c2621ca723c21103f1391611b823515e9390e272876b0eca0b2c1154e41861a1282207c40f1c7f08641b34e3d8ade38ee4bf89029c7318145b74e378ee222ca71ac60d16dd38ce22c8b349c630c341d984a09c5f0c0c5904e2d86062162715c45d08b62c82714c60d10e5389e44283969c4b1c8c4394e2382aa2c3a710c92501f9387e48f8906946328c400a80110026264a70ec4fb001225f270dc9830add386619c88729c17382c0ab4e178696092a70ac4f70c59384e3068e1186723832707c6051c1b1c844394e0b925a2bca704c3b70776298a703c3bb074e297a502c4071409381614587b88bbb174c2ee85629c07110c20684a09c030a646b14dff95262a8c22183e09bfb2a043e48a7e9bf707040b84df9878a00ec12f4df78ff601ac288876c9beb0bd417c820c9be70a646cf87b69be3367c3da4def811a17643de89fd053537b62ee853298c31ca46304ddb8922376a6f5c44908b229da248c8b719b212426efcddf1bd32b6c3e48ad49bcf33645418c7b1501379656d8adf1bc7204c3ce4de1838205ba6efcadb1bae2b526eec7210f921d226edca8917ca29d26ecc9b31356375e39187489b8f371c56b87c915a1375656a8a73150e1c846274dd390ba21843da4dd18c321ce44444dcf838a041a6e6c50b0ab9372e280855c9b9307140864049813601226e3c7c30fa62b3a6e2ca5301ee29f26e1c01b0412161c3de4dbd8c9206643214ca3882622725d3c4d70a0a2832596c353006600d41c94a1180ce05ba328c8730efa19441bf4a0d8f6a27f440749f983fa27e2504c21d16cd281619c83b31945) (ReplayFast.packedGroup 6 0x14ca801c5290a562bd2800c1650d4d3ffe3028f778cca3dda7fec5ff0ac53fee26a85329fef14742938ff69ff30b042004ff78ac22ada7fac3fd057e100a7f9c1b70e393fc616d81f104fd3fbe18688589fdb1c7c4418fbd0e913fae21081cf09513fa61be8fd11fcf11346994fe5913a226c210841f0b3639a271ec74b0f2f21bc1b346eb89060fea268c8730d161a3426887970dd6165c71e4fe390f21a8c354819b0b5201aa586c21716193f862118fdf8fbe22727eec727067621ca7ecc72110363f643bc4fdb805e3f727ecc81b116617247ed802f116a3f640d987210fa63e0c4298d3313121d242e485990bdd3f7658f8fd49fb7206c39087d310a614dc3a44fd985c235827ebc87306fa0dec39580ef01e62bda7eac5c91fa706cc5794fd186fa0b841bf4fcf8c1e147c32c4fcd819a0cf41b44b958c8e19240cd8b949f971e1c02185609f932b6c58dc72916353f0e3ad87610b713ed6009801500653e960f181469f3f1bac4004ed191c62a82758ceb11da13b664718a9a9d633ed4224845b08ba3f0c76c89ef14463ac2768cfb5082611247e183bb144627bc60b889d081e242c7688f9f1f4a20027e3c20f16cd3f16287888f1d86193443f8887027604ac1cb4fc391c63be2733c3bb1ccd3f063738f969f7f0084012864c9f7b13943214ec58132024c7624fbb8dd622ca7dcc1e30792051a7dbc0b701cd3ed677c844911ba238c5534fb391ba2b2a781c88d1e053ebe3a68ad29ecf1b5c3618aca9df307d47578a6f1df23d9a7d6c4130672305c7af8fad116d3d9e7b388b713c6285c2098339182e3d7c7d6c6b70d722c7c1f08f7d175a06b45794fa183d60aa41404f67942e3eb445b4ef994de3be47b38fa11f66299a7d0c9e3142e0ce433b8a470dde0ef460b8f5f1b1a3bd27b3c6e30892298c53789e3142e104c7d783bd148e1bbc3738a691ece3e845334f6783c6227453787d30f8629ac5368f6d1ecd3ebe7d78fb393c6285c3778fa09f5f278c50b8413182e22747af87d912163eba7d8c1ef04413eb62098339182e22747af8fad07c21f640be8ed29f5f3b4c3758e2a9f4f06b416f8af29f471f4c42d4eaf83ea3e8c7578fa69f5b104c19c8c170d060f827d5c7d310a53ea62f688529d73223c7c74eaf88260ce41dd8c17113a3d7c1b38f7d0fb21f0c1088b7d12160ce420988b11f06240c75c89170d063aba7d3c4130672281c51d83bb1cce396c60b889d1216168c48289a70fc23e943cac3df0f2a22d27d2cc17082622742d183bb1216117422d8e2b0dd63ac47684fa383ea32a42098a0714760eec7338e5b182e227445b88b31216168c71589051056269c3f04fa1982e3d7c35c86b71c553e7e35986b51c553e763318f289f3705540a680dc9f331aac60b4f978c1a3e563338c129f270c142504f91876a30127b4cf6915e53e3e30b86c30c8d3e360c181d29f13087463c41f583ea29bc7c48a631f1711245be4f139e261eda7c4c1f511c229c27c3c9890bdd3e1627280cb0c613e0e04c809710b13e060658f7f8cee191a7bec45b1ef7208c45a4b8f90062e3a7bcce97043a28ca7bac1a303a53dce27885409ee31ccc3f78023004a1db27b4cea910e53bfe010802513921b5c3264efb8e52318a775c6070672034c0aa80b49d6b00bc01586589d1b23ec01f4e698bde015c4c74d1f8672104475a4b199632240a5f5c4f70faa39920fac1f51dd623941dd8ef11ed22fac2078e691d4e2eb445a8a9b149a20544118aa313de288c19c86e307aa199c37886e715e62a7c3638d1f153a181473d8ba9163e10142788ef70c622a840698e8c9cd3112452689ef14460ce437183d50dce3bec54f8a9d1a3f19dc77f4beb9ed20eec2078c3717d63a9c51189ef1a3e2a6a5f5c449144627bc54d803b0ce639a45f54f6987760ce45038a3b154a1124203840f18520da41f083df175a22d410881ad014e05e416f807b12122bcc475895712620a0472481589de332a45ee8aa49dd7012424c88e115ba2ad435e8eeb0776103c56e8ef116f93d9e33b86170d861a8438e85830afa1802778c6e71596296c0f186e3147e282c19c844108b222c477d8a8515820f2433b86c3028e1c7406585e51eea0da2775c3bb147e282c68fc6731a3d39a65dc85c90a89347e61b803b081e1bc43778beb116a208c4848af312723adc0e985ed1a3e04925f5c8b11c5617b442985a11cd11af66548adc83eb3da40fa88e50d7a2fac45a881b0d792fae1dd8e5b089227bc51186e306720f543738efb17d62a7a753c4071c812fae54e86751dfd1af619c8a0714762a941dd8449080e1af41b483e107be2eb445a84a302fe06b416f8ec88d7b0eec55284071cce2b44445833906d23cb40658abf0cea2faa0fac8e115ba3dcc5d688b5102a208c35e8a5b0cf6396c1dd8a3f14161b8c29a83390de21b9c4898af3159623fc4a2803f03ea2b043618f6d086a2b4c0a4821d1dd60f9a0facaf3128a24b472d83bb0672181473d8663175221cc58f8ea706720d94069825b02b207d477846bd877630dc51f8a0b06721bc433586e712322bcc4cc8eb71ece2b4c7b8859f17261af27bbc0d90c613dce7b98459150a296c1e4867b03c622c42208e5b077628fc50586e30dce2b2c77d8ac10d863db438e8ad30bca399c7bac859080a0bfc25f4efb8dde0ce473d86631dea)) (q (ReplayFast.packedGroup 6 0x3b6a84fc9e1213b3efc43c86449db7104c22c833f137226d444e8c171dd222d466c8bad1db6242c2d1909b97523b4a84cc5c7098b13142b65097882635b284acc1907f9424e3068dbea1230fec3db8405114141f60b5907d0d51423e38086a0a11b003c03187a70b11422e3508992a10f05ac352907d8f62100a83cc7790efe1cac5a250658a4e271a82fc33716dd414e0768c90983f206c00e42df877a301208cd0651392198c005800f001a04644ed906513920d244e18c1f11a623844ea82df1389403e41086ef11710466006800f0016046483c4d378042007c0f1867b027d2cc63318c6482330cd41d3905f06fa41944e48b3120fa106c251811921050606253818109412cc619a800f001a002c69b801d074e414c843905f06fa03ec83289c9183e21ec44289b9136a0094011900f10a6422c5798b31139a1db43f78813139d2cc68078b31136a31267548c48a01f003c006800b1a6e007443d8885004a008c3df87d5201d41f619a800f001a002c69b801d074e414c843905f06fa03ec83e8c1f137226d44818d332112422c82f88b4a117307c007800d001634dc00e88212113234c4ea5087860a363c42c5053874e0cd482f837b047e0cd41d3905f06fa03ec83289c920fa307c4dc89b50cc6414c8419085120634cc2df8d4aa10b16642cd8c7e8bcf26f44dc89b50042007c0e581d1027e24cc49a867b1a662c7c2f389c6a1074204251818302fe3192840c189030a319283fc41b094531d625087bf18e941f682f800f001a002c1d38d37003a0c2c20c84a0a0f7036c317505fa0f6417c4ea507b801e0034005844f20f327744708c1ea03b4074630507587de0a6a82fc8d3183d37661828d8f10a9307e005800f001a274c60f899d0692270483289c91a6e007482f89b9136a2bf444d889d13ba062435b8423163e236c4ea8dd920ea1b8c45988b71046208483bc46115e541d6005800f001a307c4ce8d3720be0d244e08afd13ba41944e4889b0d5e264c46d89d51372227421181890d6e2c7c35588870d461a840b5858320e93766007800d001634dc4e9833510f62214030802500c6008c406876d1bb141d6007800d001600744dc89b5011e0b446ab8af317431bbc5d050739372181407b8c8306fa3f447ed8658a0e303dc090506d85fe179442d50638f6e26ca775cb6f139d2cc6007800b001a2cc44d7906313b60334775834913860cd41b48413080e274c47089dc983f417c6514b319dd6003c006800b20c6276c1a489c3066a221c43d80250042307c4e2840720da1924598506d801a002c007906313b60d244e18c1f138a101c77583350cee2cc659889c8983f003c006800b20c6276c1a489c3110e26ec030805f0042007c03183c903c6402c0a3813d15ca197c33b8c1e9dd7002c007800d20c6276c836865f1376017c030806306920e7c1db89dd077a26f48058ae51386221c010801f03c619dc09e8c1f939203b45978eeb183e3242837c24708ea0e4a836c00b001e00341cf83b713ba0ef44de8fa58042007c7d24c1f93261aac60f5063874e419483189c8a0cb003c006800b110e21ec01280210c961aac36b906513a54076007800d00161e1c80e5063801e0034005906313aa0cd446d88d3138a274c835c41d166141a63558b2ea0cf110c4e15065a0be226a831c33520c627141db844f01f20df2831c00f001a002c443887b11c2274c82f889b0d5634bc4e480d30d5e264c83186e301f23242831c87b110e34bc4e4860b066a1a8c0a480f90169418658f81b115e5417e007800d001634dc00e887b110a404601280232021416e6c78af29a6f002c006800f1a6e23744e942df880e0b7a7d3c21f08320d9a69bc88710f60094010800f001a002c7d389e11a6e1c3c3254fa7a0b6238c4e283b711ae2754007800d00160cd44dc89b51f4e26741a489c1083a302457e844f06fa0dec1b384a303061adc45a8bad03460b8c82ec2b716413e9e4dc89b5089210346778b911dd22eb41f083df0946060c35b8b1f1f4d416e47189c511ae2754007800d00162f9445b89db08920d244ce505988be363c45a5057852e1eda82acc0913a5414e443887b004a0084007800d00161834302899313c21b343254119839603b4010801f0cbe046409f89bca0a3113c1bd504f8e82226a6ecc9cd001e003400589cf0f921c8c44d8dd9209b1894439504b873e26e44da800f001a002c1e689af1fc20364481836b042e394c824c873208f1d1431850459cca0874821c62b06d51d0643987410c59410637389929a0b341445a503f8ff240f644e89d2a06b007c0119034a077071c0e083fe85bf11241db8335137226d41b483671cf60f7c1f088b5116e2eb425080d303d60abc16f81ad17521a0c7565039839604f281bc02500421b5c3255035865209e2819c7e70ed9409e351899297d708744dc89b517d6409c5b150318e4a1c9c58b502f80c2007c011827504f20bac197502d861a0962815c81b10a940a67ec801ca04f1c943938b0ea04b1adc58750239fb22732810c6e713a9407e30286651905407611c89a2a0371f4c00e5019965e087c10b901781b6405627b901389de2c3a808c7bf0fa6403e3b689cca01b1764353500b8042007c0eb8103027940263ef841f114531ae10f8c6aa00f1fcc3f8806aa00b08e4395837f01f223ba26ec4dd0ba2) (ReplayFast.packedGroup 6 0x383e4e0904113920cdc707504192ee26f40ab901d938a003c006800b0c463bfe33b8eff13a6331c7754fbf8042007c0058143028e06e40864eeb804a008484e49778cd627044bb86ab0016003c0068157138a0e8419b8eeb13a6258c4f080f7083a26e44da8fcd06ce36341be8fd106fe11340f4901d10f2180c7df8659190619d47ea89c7206f3f3c475501d8d5626e44da80250042192c322888f0cea27344e3821f1f9e23ac4778af3120e148c2794eeb82ae27144e083a1066e234c4ea8edb889e2cda723c8eb1fa925de4bb8c8b1391340e2278b7c92ef003c006800b13820cdc0ab89c5074226e44da8025004225dc4c990ad0c2e1b0c4e986450c96107432f8675111e271c4e680f7114640241b38fcd1b1a0dfc7e787dd03d22c3a4bbc9c121264084007800d0016055c4e288d320a9258e20e8c0491e30bd4201466f8fa6228a268c66f1a05055e4e088db13aa3b6c007800d001623c44d18157139a13444e98963111e272443c8877074e0cdc4dc89b5004a008c6e489770ed208e41bf837b18c2117c4d98eeb102220bc40d87b715e6274413d8783138e19b4723872d0e5623ac0698b2f06d61adc35c8f3584322c7a723c9b510e6391c7524eeb916634de329877e92ef0cdc1d38dc9137226d4007800d00161efc44d889d0d561adc35786b90846240c4c9897713a21f9c4e78d371b1e20ae4158d329a6f26e44da800f00c622d4459845f0dc634cc35085bb0b1125de4dc8b1f131637244bb88531a6e35fe5dc85ee92ef26e44da905a92c70e9c19b89b9004a003c006800b004608e41bd8c6108be26cc399876d0f7e1f9c44d889d003a1094211881b10a622cc3bf859b1fb5134619b800f001a002c4d1815709a2273444589630f7e25da4b1c9cd1116258c4bbc8df12ed258e4b1887292ef009401187690eda1ccc4e7901d0f21258e30189cd001e003400587ef1d0a229c4e7879d1166159c34386e3211513464e6888b004a008c38f886d0eda1fbc775415787aa13440ab8963043a0e9c19b849906d60d9c0c28427057232d24b3c97711f600fc06c84f882af002c006800f13a608741d38337136a0dac1b38157137a259c73f87270e4a2c5c0698efe92cf0614005800d001e274c24c89b90572109c4b389050faa237c4e84157874e0cdc10e836b06ce06146e4892b001e003400580d9019a27840ab888d1afe180c81b44d1843a0e9c19b83d5093226e47f0836b06ce10943a08b1f1206241c4ae892b12f6372426880d9019a055c6bf886d1cfe1d343e984c709f237e467f83129b9311841be81b1116d1d063ee8e650c53167c44d44d1874e087419b8367084a0dac1ea892b1b921344053815689a30e9c7f0833706ce10944dc889b0fba241c48f836b09a218a4331874089a326f44dc80250042003c006800b13c2037433b80ab09a2264c36186170c8937264de83a7043a0cdc1b38425080a0dac7f08119137226d4010801f001e003400588991cfe411473287230e4e1c944f0859f13662c5c58f80a506fa3f442208af307f60ff42dd829703c619dc04781bd027d35fe19b89b510e63f743928b1701de35fa478d0b10d56236c4ea90a713823b6c007800d00163cd432f904b139a23c433b888f135e34bc30186172082320a478c9c111b6275485390b11db63cd482589cd11e21aac19b800f001a002c4e486af132619f476d811900c20094010801f001a002c01183cd03c604f40868dc903861814044816b10e6100c35186a50e3e0a7443c87ad0ed9412e1d3865f11e2271c1298337137226d4010801f1fc2427c4e486b70d7213d48258b1f216e23f44de803d03c6151c09e8bb901da41da84fc8f1138e0e9c19b800f001a002c33b89af01ee0df439085271ab622c43bc4f3591e2271c3558253074e0cdc24c80250042003c006800b216a26bc3398d8d1e6a274419490b3139a3f8484f90b7937226d435b80d906d613d448182171ca618c2859c3a7066e0464030801f001a008c3c290af0fce09cc3df8233113a0dec202844107f6408e178829c9e6b0cdc1d390231b1a1aac4dc89b51e6a273483990b313921adc6028b1f113234dc82dc82120b542ce4478fbea0e7108c7ae4f35866e0e9c8118d8d137226d43e98fe11a6e20846c78af31a662c7c4ad859b1e69408e23080f306f913ce279859b0a8134de4dc89b5116622d442981b308be17ac2f68b2091e31aac007800d001623c400e9073216a26bc69b8787204534de012801f0ac214748598d370cd6196285ac3cd1f4934de07680f71a6e26f2859c0250042003c006800b0c06181432289e0a0e70e9c19b800f001a002c32f867b0cea26bc4e48c050d6e1ae4211907291e30e9c19b801f001e0034005802306521e2481a8273079a08cc47889aea163429c46d89d51382238c19b89b9136a0094007800d0016008c00e8cbf139a42c44e3889f1806226c212842313661efc3ec87331206241c3b6888f1392206c336876f165e394c79b88eea163003c006800b003a32fc4e6802500461e1c6058768a0ef0df47e89076a15f009401187850ed142b6446802500421b34855c6170c9541263039048a1531d144394edb9db6429a0fac1f513a9429e007800d0016429647089d29dff002c007800d13c2223433b8efe9db7270c4e088db1db5428e3ee90a18d6e226a76dc9d5074e)))) (q (q (ReplayFast.packedGroup 6 0x747388157078e018c06c903f138e18142938c13181e370432c86e30d5626cc0768f7120de274c82e8993202221fc35085830c02023c860c1db0e3942fe0ab83c70f0a40d2808c00d001e002c34389dd1ce203640ab83c7207e271c85990bd217e404485250bf82ae0f1c00f8023217209bc119877b10a61dfc43685370c6142f640d90bb91b6275285cc15702320bfc131885517fe206c23c89d4a167009400f80230ed21dac13c87bf0e660bfc858c9cf20db204c42a503f804a007c01187870ed209e42b287bf20d939c632f866b216a26f2343c3b7001e002c006903f080a107420c841b080e274c7b889cf0e5239c400e88130d0e1dea738c7f9215d1a1e007800b001a273c394899d02ae26e44da805f0ef242cc858800703e607c43cf8e710f4a21cc3df89030b8642bc4bf8d33003a15b40cf867f0d0e05c46548bc113a942c6129815706e242c485bc947048142ce0ab811900c2003416882e1053a22d437589d4a16326e44a28b1f1fe239c281fc00f00160034129873f02ae0dc44da8025004640fc3df876d0ed242bc38f87330f0e00744e789c70f8e204c3bc877b0a42429c84f8241128e24fc4758221067a0d9a84fc2e1213d39464dc89b5120e240c48b897f1fe21e942b688ef067a3942853c1f303d20d9a84fc2d5094140fe007800b001a094c0ab83711372007c011903f003a22744e98f71139e204c394885310aa1e743cf877b05fe0c1418581f1046609041378b730b220f2c4a98907135e30dc7f84eed8e663bb281fc00f001a002c81f90aea13b0d0c845c60b10e5421e2738b0ea06700940119032a0ef046441e883f210e023a808c00f001a002c3e187d3202226cc39989cca0cf1abc44f505d8c0e1abc3174e3f883238fa82dc44b047e0dea825c48507f5410620c8367055f0abc2504fbf81a602d2662c33719893cd6202904a9dfb331c4e94cff852e100a624c9410441310617887b693830a5c242840292ef1abc6044621883a128210ac29d0801055e82089c9138225dc4de833702ae27141d086210cf6271c62489d51cf23b7c10a844b19fe129c0e88935126e23fc6204edf866e0e8422680fb06f908560ab90411392198c4bb89bd0c4219ec4e38605137226d4010801f042a23f457985230caa19642df80ed0a8a00f412983cf1d7f1c6409e4e8584323afa10ac157138a27041d08337208227243318977137a188433d8c4913aa39e44e38605137226d462088fb11fe34cc29186550cb216fc07c854109e2139c48388eb083208541b34e79883639e2620c00f001a002c620841d1c1f234c4e94c418cc60da41b380d3137226d470788eb0422085401e8c409c1f26e4273851f18fe15042a1859b1e6a00f263ac6ef0a461952624c00b001a003c4e090411392055c4e283a10cc6113c841833706fa03ec70789d301f203b44bb89bd0c4219ec4e386050042007c38c813d079e094c46e8c75003a222c80789cd189213d41828dd90c6212843eb83651df9383e0ab89c51382113c19b83a1137226d420e88b515fa30241b38bad1b1e1adc82e4c7582ae270419b89c50742113c82089c9001e0034005866306fa03b40108977137a007c3108719027a0f3c129870f01f619ec4e388dd003a403c624830518ea3762624d083137226d45798d3311f624cc01e81d109461064620cb1f210a3b7a310d0411392003c006800b0cc627044bb89bd066e055c4e283a1137226d4010801f188221e443f86211c1e2754227837d210603b407c80fb027e072c25184a7080a107420c8cff13a61b1c46e88ad003a1efc8078af3163e42144298c491d09383e0ab89c513820464030805f001e003400586f71c1e110422188cf133a234c21f83fd07f605ac8454e0f92ee26f40ab89c513820e84030805f0042007c007800d0016234c4e9843f083a128c82d81cb027d31060ab8977137a3efc1e78e0f04a641044e486630c0a27044bb89bd066e055c4e283a1137226d4010801f00163104833813f01da043482d8fd106fe19640cf840506d20d9c06981e92005419e0ab89c51382003c006800b039630bc833899c985f0e842218c2ea0cf072c4e08157138a0e8483b840520ce128a845c2f5011e20f414e507792ee26f40ec81cb208227244e0833702ae27141d0811900be003c006800b20ee128c1be9083094e106407c80fb19fe234c4ea908b07fa0fec0b886c711ba1c3435088ad003a1eb46db89cea117275483b8157023226e44da805f001e0034031800b092a0234179840102e21b1c46e870d0d4222b400e85890f7e403c77b8af3139a312458f507782ae27144e09067889e4222620c157138a27041d090411392198c3028977137a0cdc4dc89b500c2017c010801f001e003400589d3087e10741b4836701b6034c82d813f0396128c2548c41089611344738b7115e634cc58f895b0d6e0c443ec88a2a0b7270419b8157138a0e8408c800f001a002c076810d037a0df40e1844320970ff44ce4e0f801e003400589c112ee26f419b8157138a0e8408c806100be008400f88751c1e273444589d3087e1074825813f01da04340de837d03860ff4833504b92ee26f40ab89c513820e8408c806100be003c006800b0396076425184410886113c4ce89d507fa0fec0b886f7119e0bd438a829d1b6a023a77ec9b9136a31fc3a78efd0e99) (q (ReplayFast.packedGroup 6 0x2b9637a86a086030034005800f0b86222c4e9887710f20c0400e8063011a023c66484250b0641cc5728233111e27244dc89b50f7e1f6444c87b5120e2cbc408877b1bf71cac39688ee9993160c44f889d0d561efc4e7c6a10bcf17843da408f870e003c006800b0b86222c4e98301003a01844e7829d0f8640ca031c5c3001e0034005888b13a60c0400e806313aa41cc2f389dd15ca08cc44789c9137226d466486b90d6e2c7c6fd808f05a2206c5be877f1faa22ca6fdc00b001e00342e1888f1392222c4e986af13261aac4ea8387060221e443a815702321be4351816b037a270c1cb83c71df13326006800f0016179c4ee8ae5070e170c44589d3111e272443a81570232305c44f899d080a40441fe82f1011e350c0b590b280c70034007800b0b86222c4e98301003a179c4ee8ae5070e223c4e4887510ee055c08c80631806305c4d9899d1f5a33240478d43181e26ba664c00b001e00342e1888b13a60c0400e8063182e267460189b3070e21d40ab805f107a39044678dfb19913eb641f82f12121179e007800d0016170c44589d30bce27540318c089c8320f437f88ce80c72b941c385c3111e2724005800d001e222c4e9887910ea055c08c802500461aac35789930dee233c03186a30d420be42ed81bd211a0e5c3b482650495179e030805f0b86222c24c843f15ca0e1c007800d0016274c180801d111e272408c89b9136a00940118afd181241cc3df87d90d721abc3b489031326179c229844908a2267469983fd07f616ec0b582f1011d2b961c3800b0b86222c180888f139221d40ab8119073a0e540768fad0cc6323c3718e41020e0f2447249bb834a069c45b40638b8621d41c388cf10f226ec030805f001e018c35186a115ca176c83b85889f5b003c006800b0b860c0400e8875070e055c08c8395073a03b444789c9004a007c30286630cb2323c28e85270dc626c446788111c82041c1e48135079627142ae89a30bca3fba720c00f001a002c2e1888f1392198c44589d310f2055c08181bd135e0364607905d0d56409a1c3c441001e003400585c31116274c180801d1f5a40f44e283b7083a0e1c72089a2870f018481f8157003e008c817838704e540fe176832ea07b008c0128fad0ed21efc007800d0016170c44589d3207a055a7d6c441001e003400585c31116274c180801d111e27240ab89b9136a179c4ee847908da27547d689c28bcf003c006800b0b86222c4e98301003a0edc20e84a1061a26fc3c389c7001e003400585c3111e27243368301003a222c4e9841d076e128418689bf0946072c18581570042007c30290830a4e196407685e7137a0f2c09e45e78b86223c4e48605001e0034005866d076e222c4e989b9136a03644b18c0f01e218c419d86b7210d0c062e1888f1392003c006800b1116274c43a8157023226e401280232172181433188e3138a107481f8769215e1e0c4d189c70a4e304c32c81b101da418c1ce839908820f4c25084a32106043c18383010bce07442a0893509e22c7a831c00f0016003443b823304960be43be82f10e52418a85ec85d119d42e6007800d00160edc1dd89dd217e26fa859c9af132642c606c905ca0cb120c467503f8016003400785c31116274c3df8afca07b11b465189c2a0672274808c00b001a003c2e1888b13a60464202841307f626727b8c3c9020d39c617b824a9b070f240f184be98bf06f4083468784660e722e1c00f001a002c34389a30776055c08c8025003e008c2e189c51b0600741868e710f7e1db43b4871f10fa1ccc3c889cf102621643bc877b0bca1474119855d18be0e541ce813507a539c6007800d00161a1c4d185c3138a360c00e830d1ce2215440989b31ee240f2738c5c3138a003c006800b0d0e268c6c1801d061a10744e98f712161360e2e189c5001e00340058025004639c43b687bf0ff2360a738ce7111ae2752738c733139e1c7c2e189c5001e00340058687134626e44da8825116a22cc6318c6108a6193c2e485291c8a394619e88729b072bf44e94c5f82ae110445a89d50906270c2038c5f1851170e007800d00161a1c4d180250046360c4e88e711ea6404438f87330ef21dec4e785c30ed21e0c83245c3801e003400587bf0ff2274c44d889d08261e7421184250b86132c7285011801e00340058687134639c47a98d8313a20094011876d0ed640cc3df87f90f06273c4e989c70e52226c44e84130ef21dec3ce8423084a14842928e518b2a3942738cd8313a200940118e710eda21843b54e718e66273c41288d913a9360e46d800f001a002c34389a3109612640ab8371137226d4012802313aa206c7578b7d116606cc6c18e7108c6214c4b887bf00f61db42e4871f0ef1360e007800d00161a1c4d1802500460b84181877b10aa1c7c6c14e7182ae0dc44dc89b5116a2ee445981b317c51a1e0ab8025001e003400580230d0e27741e390bf003a42cc3c389c71ce2149c6e089b30e663dc43b689d30f7e404443f8cd11a5d40460ab83c7003e008c85c826f046642f43bf4e7182ae0034007800b0d0e27741e390bf003a39c485987871392404466fc9c9138e008400f867d0c0a149c0f18cdf0cb14046006800b001e1a1c4ee8e71217e00740ab83c70042007c80889bd028603b481f860520ca1962808c00f001a002c34389dd217e) (ReplayFast.packedGroup 6 0x48429484f901aa3d82012c00f001a002c00f815706020f1c1e489af09321bbc37386f11326008603189cd001e00340058721134639fc10e815706e226e44da8021011e00943bd88b5046e2f8a012c81b0049023e03189cd001e003400582b91fc20dbc4e980d9011d00964dc89b510622bcc4b4882500c6273410e8ed50b42393c3f18023884a03541b74021915e003c006800b00c627344d189b9136a3ac461b8e5b1c9e22d200fc0210046003c005800d02ae007c03189cd112627540108fd92149008e47189d0803f008485d8063139a008c0128021001e003400581f5003e1e2481441f5801e003400589a300c627340fa801d00461f4c0128535060226e465f889d03123f843a08e7f1cca015c437872512fa411427c41198232092a011c00f001a002c1c689d2803f018c4e6801f001e0034005802304ea40d41198d6100391a365be801c871b2384010408fa15a2782012c0250042023c01289c900c627344e384f5001e003400586050c6203644d7411985f23102030c6af0c590096010802500bf19dc7d24025801e0034005802500c600840ab8119135e1a344b280ed020e373c1c681bd0372017c4f889d300c227542758993086a1aac84a406191b21e2a02fc00d0016003c010830100c62734030805f13862c9c4ea88d513a610f450484bf04c626fa593c00f001a002c2758993215a10d47cc89d289d718342754965801e003400586230602018c4e6802102ae04644dc8bc3072e270c2208479186e27545cf8993215a274c7f08413113e40e4651468d82ae04640058395073211dc0834025938e018c4e6801f004640f44e3802503eb238c010417b85fe21aa012c2530602018c4e68021001e0034005801d004a278410e8f89164e1f543e987d713a642b40bd84e90e4a1d320bdc00b001e00344c989d3136a07d44b2836b06de21c419e833b02f60624345868d11de171470d496582ae017c007800d0016061406a8d27137a2674805817113e107d64dc890311ee259421381f506cd109e4da833d06762c5a0fac00b001a003c4e98499084e23540fa4b2780c632d44e6402580c6273427a8e6500c6273427a87d7043a2d8c436863101a6036c5f54021801e003400589c500422f9c00e902f134633240128b27138d00964e2800f001a002c0108be7003a40bc4d18cc91a5e27243028f49004a007c2af87170ac1332603189cd02ae009400f800f001a002c44989d510362f242938fef0a3a26c42f2855e964f008469789c9138a0c0403189cd003e008c27a8b27137e09d413c82ff0e4230045b18217043e40cc06c8365137a33247d64be79b0234bc4e486051d26271c2938be69d2734bc4e486051b0200847498f498a3a2f9a749c025003e3a4a5f3c063139a055c08c8659178a03b45f34d81801a002c00780211a5e27240ab8025003e21fc44989d50c0a3d2482a89b10abe159428e85331bda19ec32a85d7135e1b9c6078d811325415603189cd1a5e27241808021138a007c0118b27207b149c4df8bc5046609d27a4c063139a17942ff89c709ea3d22749c5ff0abd13ae373865680430c0403189cd1a5e27244e289b50042274474989bf0f12271c27a87210e922d8c15b82172066034c06c80db207a16742d184eb0a8e2c5c829c8fb007940f64dc89b5163e240c47e8b17007a3162819c9b9136a18c431a88711ca6168c73c89029d27018c4e689b9136a08745938cb51daa13dc2778cdf067a0cec58b88ef12ce0dbc20c841b120d259e03189cd09de13dc10e89b9136a03644b38e9f0566097a66fc063139a08744dc89b506d638fc06c8e9e964f018c4e6821d137226d427a8b631d263994436886f0e4e1c942d186311cf238fc58c402180c6212c3c6884b0602003c0058d2f1392018c0ab811900c2009400f80230f16008466f8b27072a09bc44982ff065e27540468089103614cc08388590bca407633d855c964f018c4e6872102ae08cc1c8877b1ac220444ea88cf0dc6414a010c84b00c627344e2815700c2008400f8023088240fc1378233071a35844ea848313860ce42038c05094626f40e58b26a0231aac36b90549a5f003c005800d203a26bc03189cd0c46271418089b92022274c20e8d2f0882128c0e7903313aa302457e8b9f1fc240e63ee8ed2a067018c4e68aff11ae2742697c00f001a002c03189cd135e055c08c8d2f13aa224c1cb83951b9e08cc4678811204f1c843bd4d2f801a002c007862300c627340ab81191372302457e8fe10d561f747758675138e409c4c98ed30c2e310c69780ed10ea0e5a813c9b9136a18345cf86b518ea1144810c45316414046007800d0016055c08c80250042223485686d71326192c306887f20220e5c076865711a64082808c00b001e0034856899308822e7c8444387883a429a180c3870016003c006830113c20eec4df83bd137a19dc85a4fad82ae04641cb80ed0c0a338279ac8370f69337e03189cd02ae04641c983970466224c6b089d49993055c010801f08820e3481c84a48b87181432c430186020e1e1db89c48603188c1cf800f001a002c04783bd135d023e7d2867b19bd018e2e1888f1392198c1c3800f001a002c2e1888b13a6223c4e4811900be018c045808f132605c43578c171e6a227a047c5c3001e0034005888b13a6018c046808f10f2160c180889b0d56))) (q (q (ReplayFast.packedGroup 6 0x290469688dd0e3a28f4371881b179222e428e852719aa113c51484e50ac61d3410b903c9a1f289445780a1013a01f402d80590102225c20e8afd1812314421f87bf0d5628e438e86e30e062f9445988b7143a20442208449195a2884683869d07f605b468787b4a08b23844718a411fb228f281ec73f13b2028404e80911a5a237438e8a3d0f1a1b8c40d8d611792094c45c89c30a56114481cc07b206b252c1205033978a149c5148d610f1228f2817c7f10a0e40663da85df09c540463e0879c9e9b2bb47a6500d94ea2a6468a8a92a0170e647388396a00f0a643dd4fe3869e0d444ed4fd3890a0a5c41f88cf10fa1eda7bdc2d71ef5105e44d889f0fb2105c4814fb591020ff4201819b057e01aa7d6c2b706be015c481887313521d0c0f787e10e5e2c5a7d2c4e70c560dbc1b482b703da0cf45874f618c3e18744ed46158b6e066c03546138c261852705c34510e51a3e3478689035605f47054c5d8fba31727a4c4130846118c49189029e6328740098011002a276a717c8531e5e215478b85eb1c5d3bfe39a873713b53bf645a8bad13760b645794eeb954e2a5c69d8a849d2742741a088ee9d23015c4d487e09d171d0c3cb4e778c2e403421a4dcf8186373a727ca150026005400889ae89bb0cdc1d0837a81d3159426e8560817b02f40744e4786162c8270dc4c31e61002e0058fe29c03002c7da4b8f80162e3a6fbc00b200d2e560058b949be7002c73b4df1801637da6cfc00b1be5358e0058e00810b002c0424d4f801637c2041c00b010500ce0058032965b002c59640878016021a01ac00b006900de00580369a9b002c6a747fb80161fea66fc00b1a992fae0058d6297cf002c6cf47ff80161ffa219c00b08651b4600586d0969f002c5a74b5d80162d72035c00b00d52ca60058b28960f002c5834b2b80162caa4f8c605193927560cd819107fd218e80c8c648973002c4ea8beb006a337c4d587bf010a00c45b0820f13e2019465a89a304e609d443184b9065d27c600589f117d626ac4ea89850ffe2f9a6c0c5b50a2934be28a864a99bf27c45f589ab13aa21845f3c01d0e0e2f9a4f8c9d5110e21ec4f8864317d613944d58cc98f7e2c325f5cbeb19be19d46644cdf8016021c4ea87ef100616244c28b8f13e2221c43d80830c8e063435388d30e0533264d889d50ff200743f78c419b8226ca5f5c00b13e2275440180870fde16244d988870d42264c306833516dd2f9e005888713e227543df887b010e26145f5860d13261a8c35085ab0b122c1c0c68be70c952fae005873f110e27c44ea887b130a2fac6208b070fea1454325888713e2063435188d31326272c62cc81b1b49310619a8e2513652fae44389f113aa1efc43d86750c862f9e2728b0d8e421d224f8c8a713ab1b5c4ea49e98cf204fa4eac00b010a21ec4568b0d13aa27a44ee88dd003a221c442808713e2192c2728b270f7626cc62289ab0a1e37044d84b278b4e161a586c2bf20e92756005887b115a27a44ee808313aa1c1c7c789f1880a0cd406583b706d127a600584ab096610b459649d5910e1a8c5a589d1831e05ba4e6c7d316c1272615e829a938f0e9c65b49c58b7e3f4a4e1c6f108a622e24dfc41d114526f627b84ef161926d61708e46870f2dc4294857109a5086e390821b070e259c4da49b98cb2172432b438796c227a41c349b59c8a2bcc12c82b3163d259e11b8e910ef5109e07a8657034e048210dc21b070f084c58743018c0a18c410e801f09de0dac1b7886f067a42043a588ef0572241a0abc38d1205017e005803500660cd419b833913b626744498d24803f085c19d836a801f0f1c1c9400d86723892005c01f0cc6002c006800f003e278402f83011389017e0ab866b137a0f2402f43018016003c00689e1003e197c7758efd0cbe1b5c77540638fbe009620f889c80431b9c63d401f803e0c0403189cd02ae003c006800b004227140128253079626bc1c389c901b20e34213836b0016003c0068157003e009401089c5079626bc1c389c900c62734180825301b20e342138e7912c61c844dc89b5042e3a2c4b390330e91259e03189cd137213dc47b899720921afa213c0d900c627344dc88710c6213dc27a84ef084e23ec4818041039e049a1c6c419043e0dba1c3c063139a003c006800b02ae007c01283cb135e094c01089c50e420c041b889b9136a0e347758675138e149c5e2877905c60e1c4c990ad13a610747e690a70482251c4a588eb0c1e3f3c5b88c13036201ea1c3c00d0016003c4e2815706e226e44da860d16d2304c37386e913aa244c4698b7313a60e1c120438d801e00340059010804b003c006800b004a0e344d74025801e00340058021138a009477f89e0871b00841c6801e92cb08cc076839c871b043c1e941b582a6111c0da402580c62734007800d0016268c01089c50e420c0473f821d004a3b545b185a109de259c2138cde804b018c4e6821d196a3b541b7836b0572106c01241f580763162047c4210d6a227a012c063139a26e42d084ef084e240a010d0bb00c62734007800d0016007c0ab83c9135e26e44da8025116e22cc1728021132618342758fdd0caa03d407890028043018c4e6800f001a002c00f815709320f244d783c71346087439083011cfe3acc0128ed50b4226e4010808f01ea26ec6ad865b191e) (ReplayFast.packedGroup 6 0xda465d8a24983b1c7c3fc8a35109228b43318061148234b4442887d10ee2764048807f0466081c3bd824b04a21e241329033147a0e5c5228ce7088211e439c8a25130a420c0518c1d185b2d844de8748983b1efc42788ad080a1282424c7f9146a01845208d2d110a220c43e88770e3e028404d805d1092139426c9091183a191c0658c2d0e76261405b80e1142a0ef43a4874d0f7e08744568a19080a0da419c833714422874631856319b629142418c69873a09941cb4c638ff228d44248c2d0e761c7c272874d043a286402d822f00ba424404f809b0a3a15245e2823304e530b651c8c1d109213940308a4119b6291446887f9146a311451e4c1d80ba1fe442486752121212660e807d00fe02044248a310ff228d4441887700c2290469686430cbe192c634805b0e761ce44c2822f01c2285405b888510fa1c7c04f809b0cea28a4293860d0efa19546a982330dce2874139839d0732291423c83d2983b1fe443b8061148234b444186430cea23743c5484990ee018452087f91a5a220c3258a350c8631a439d8739130a02e438386a287b70f6c51e47f980c229043998c1d0ff228f402e80810e661cd42c48a3900c22904441807f00fa234c5228c7b19b61b8c373870f20911fe6050809f00fe02043fc886b11a2212260ec73314720184520871f183a28f43c18a290a4e318c4688a44983b01845208d2d0e3e1ccc51c88130ef230b450c87871839330622681cd094530b60308a410ea221dc45684050e3e1ccc51c88130ef608cc3bc87370e6a2614051888510fa27640488ca51ea608dc50e8d49144a0c341e084a90942069480143db99522912030cc2d0e6e1cd44c280610e0a0f6c02e80810e66335c7cc8a20985b01846608a2d0d56181451a805d185a18b427a8a29215a028404d8081182228e439c85330aba19ec6068a1499830184638c6c307b530e60b68400985b0f6c3318d1680c3028404e80610e3a0184441887700fe01f4040805d0cbe30b439987350e6e16244c286a1146231c450a8cc1145a038461c864a998318343998a390d5e18bc5b7835d20cd31c603e807f0102220c030805d185a1ccc39a85890d4228c43068737130a016c14e8a390cbe225c442887700b242c45168b6f1872192c05c8337067228745108403080211b421f4c398e6628e438f850f1452149c6e08779147a20446604c2d8cbe016c51a8c710e761ce44c280a318720e7c1178c2d217228b48518fe1202603647f0901301b618144ec80911f5a13d427789bd216a3a7c50c4fad81b61c7c4ec80910e921d343e98faca02718144ec8091003e319431886b90d6e404a85cc08100fe01f402d8c710e7608bc6168739130a018444188770e3e192c05c80b7086a28c43068873067242e451050bb8d66226a85cc65f110a21f438f860d10e60cdc50e90b90efa195411986e7073a120c52250b98a4e19d45144c2d946a1c7c050809f0136017427290910e921d342ab87bf0fa6087451e8a19185a21aa85ac71f0142027c04d89cd0e962d8c51e87bf14521e242af8c7d10d530e651a87390e7626140518793110a220c43e88770e3e01fc02d822f216a1f4c3ee87df147a30e450c824b0776282410e874d12ce13946cd90b9098613bc3be8a2d0472192c50e80b7073142e6048890713b242e411a88ee9b3710946cd836ea17327640488907120623bc48b833b050607e261cc71f187142d639c873b130a028c030888310ee1c7c4ec809f0136024403f807d0102226c3a58749196a087c10b84e50b3e286413782330efa130c58b89030d721ad45168a310c9602e43514c71946a1c7c51c88ed18e101863838060a167221443e83c7072d3306050809f00ba42443a9875510d5018603088ab99b62912030c061112e235c02d805d101a1ccc407406180c222ac46b8a3c9157220c43b88ab0c8628b4660908780fe01f404086af0dee28c2455c6e300fe01f4040865f210e28a437b88ab146133066018a390e663302843c07f00fa02048438a350e6628e437b8675146228b43578c02a10f01fc03e80810fa6226c37b8675210e28c2030c4d909ca1c7c02e8061146a145485a8a3d21661e246598a18a16b139438f8cce80c3136427286e30142026c03f807d01021d4c6f686f7146218347ca8a290a1e158c516865f00c142ce050809f118621aa857c6af113542b626c8518a12b05b4353509189b214526c0c4d91b0142363738a3099770cdc19c8cbb143942263e18a388183030c0608888a10f1abc5165077883a0da2831c6630b853bbe19d8eeea08b051c0a280b70219343e1e2803b024533f61dd8cfc99f708748224cdb8142026c83b8d0f20c6336c5148cfb145a181432a851d0ac61e0c7b6cca91479336e4ec80a1013e02442938c130cb63d8c43686110c1e204440d8825105e22dc3be8a3d147206bc3f38e4519b621aa67dccfb0f06143c51e8cd510363d8a687c8af0142027403e80810cc6199c5168a291a1e28d47b6870307b61c7283bc07d00fe02043738a31013a1b8c050871d0d8628b430286630d8e290435586ef0de22764048862d09ca3354317889b113e06142d082b9163e2bcc83ac83116ef2ddc3bf50639a1e28d282acf05086941263508a30a08b1d34437836a9ff7158c7fd8564a07b14cc26f84db0f69343e8228a250e42028404e809b1a1e)) (q (ReplayFast.packedGroup 6 0x215c20f8903120e3fa443785291d25215e07b89b913b2024451288e311b628f45228d2f10ae0ac468d8919131e17bc42d4d1b904636a242bc9d90122015c58f898f15e617bc4118f7b10ad330607b89b90cb2320c1ed8a41012222746608a2511c60cdc51e8fd1166e1f6c7ed4cc18122346c1598057163e267c7438cc10de53a1e4ec8091089e3bf42514d1b93b20244250844b089e113468bc919181f267c379449f87b6290450a866500fa01fc0408c8d0d5e28c435b86b90d56181431180a1013a02446968a251a2e303c03b80791746343452288d70dee28f438e8f5d0cfa015c4828b1f120e25f44b888fd093e10742508371067211aa24fc5350cca0c34020849f113a1f4c743449f893e199406c8126981f0f6c5208a150cca34b4512807d00fe020464686af14621adc35c86ab0c0a188c050809d0122303c46b86f7147a1c7433e85351eba2c7c47e8ec901ea073432b81250366346c0204f5d883e3d72764c07d00fe020451886f707b629044ec809113162bcc2f7830510b2224c40882e5119e32f625084831979303e50a86651a5a28943028a451a5e303c50a83db148234b45128c8d0d6e1ae40488b1f083e2274755c2b71d3f03641b74e8790de18144ec87790ef614a40f98e7189f623bc05486309a5b0f6c5208c8d0d6e1ae43028a150cca188c4ec809111c6236c51e8a4519b62e8c33e85351a5a208c6978af31a662c7c4c487db1afe2274158885a9a5f03d437886569a5b0f6c52088b30de234b43ed889d05622152696c9d90122015c58f898f15e635fc7bd88589a2f0f6c5208963142934362e68eaa9677187c59d4ce793b20244228845315e532ee2208483166e2872607c9d901223acc5798bcd88a22efa3fcc5850ff125660f98872924f1efc1ed8958914b0314686834f13091276206889c87c716fc2e6885287b7027469680a111a623741ed86e30e3a291451e807f00fa02043738a3107c628d467388a5145a223433b86170d42161424e48a5813a34b405088d311ba0f6c371871d0cbe01f403f8081148a1b9c51883e3146a28f437786f111c228944ec80910c0a32ec4528405076e303c087867b179a28a4228844f09ea3f7457989130c62249c06980fd206d303e4708a25010201fc03e88dd11a60f6c52286e714620f8c65d88a5013a34b405086e30e3a197c51a83b7080a188c4ec8091142a19f47e680d9085a14d4607836e9a0f3b6c50e4c0f981e26f265dc8e1144a027469680a111a623741ed86e30e3a291403e807f01021b9c51883e3146a1efc65d867b142a0f0c683874b10de329a683c8e1144a027469680a111a623741ed86e30e3a291403e807f01021b9c51883e3146a1efc65d867b142a0f0c29a86050cbe276404880d90c621d1460d833d137a0d6c607cc0f188532ee69f8a28995b16143504c0f8c0a197c4ec8091145219ec50a80f101b2303c318836f003e13bc4de821d11d6060c47e8c358082049a60ac33706f523b618684a8914b01fc03e8081114a28c452288dd0dce0f6a452cd2d148a336c456870711ba238443c887b114a28f4512881b0d461a842c28cef144205b44c282991829127604e8d2d01421c7402e86750c2e415469743e3813a34b405083db0dc61c744708a25148a0184445849d145a19dc21a814911da1fbc77b8405186a204445887b704f60fcc1f18a20986b2914030807f010233bc51083f31867211c3db48ed8c2e1a8402c808100ba34c42c4864b10c70064073449d87b61b8c4708a25148a28f424e8a39102a23b450e88630f7e22a4613ca39116a33bc2208cad1442341c1fd827b180b1ca43cf48639472222c04e8d2d01421c7403088ad080a0edc4318a150cf6370451448ed902a2fa224ec88b013a34b405086e30e3a197c5128a4500c21fbc77b8405093a28741d68be910c623b224eca25148a0dc46968ef7080a1fbc3c9888b0e7e027405086e30e3a197c44b806113b202441db8863142a19ec51486f10dde23b45e6845115e634cc489896912662dcc24e84a9061a149c3bc877f0e5a090224ec49d03a2215402880530fc92f364ec80910942128c84183051d9123b637786f113b2024445888230946420c76448638ce203642168e8706dd21262938bc88ff30a644c2442d877a301406c8bcc80c31fe451a8849145a1c7c4ec80910cc618145b8806114522d8c60084f50a4e304c15b8c7f0c621de43be865909e6061c171906080c3020426f87f9146a212451686630c0a01748568061148234b444180a1013601fc03e855f0aba10b407686570dc6218c51e8ce70e7623b439c89851462307605f86a291db2124516866300c229042758c2690c7018446e8a4089bf137c299442d8ff228d40308a41110a21f4216839f186a0e641cb8233040e39c43c48a3d1ac2291446a8c32885b3074431806114821fe469688770f7e22b42028a35109228b4302888510fa1c7c4ec809111da1d3469389c706de13dc2778a211fba287406d80d311de10b41ce8907144a1104631c2b3094123b63fc8a35109228b433186050e8e18c406c867b1429218e3fc8a35109228b4331888510fa1c7c4ec80910e922d84476873b0e7226140518c63073a287443189bd066e18ac0c4836898c71fe451a88ed0e761ce44c280a30882212451686630ff228d44ec809110c626f431581892106) (ReplayFast.packedGroup 6 0x1bdc3db89f51caa0a6a048c059076e0f6c52084f31442380c2798a21067e016422183b707b629042068091113a0acc5c883e1166e168c0be88f71272128c0d081d08d0301641db83db148213cc5108681148a1fe6224840d013e28b40488cdb0cee128c44e8a15039e2e445cf84a10b460acc769468189e6288402c849f013e28b4050809d112622fc50e871d076e110c19f8677188d13ce04f8a2d09e61fe45228667114a19dc50a8681174e224c50c4681813e28b44528677142a01643fc8a45076e235c51e866707b62904279807f00fa02043018617146226144628cbb0906370c4378a1d1472320c60187c30d021e724c2c3db1482027c51686170c3618644c28c89110e0ff420184050532422444e4ba7813e28b44528677142a1fe452288d7147a199c66a84f300c222241a48a199b2e2872452c7f9148a235c51e8cd5093e027c51680610142027438e88a5118622fc37b8a391b8628624ecc41d066e0da23fcc8af07b6016424c88e510962904279849f013e28b44ec809100fe01f40408cdb0cce19dc3838a15078622cc45a89c3174e1bbc373844108a2339c6998a3112a2256c30b86a1190a309c3fc889f0b461aec0288feb030e060c5fb83108ff302442028421083e0fec58f87cf0ff228e2613c09f145a127c3838c850c2e1a841ed8a41116a113c50e8441113a101461387f907f522961ed8a4100b2336c68344f387b629042798a3900b22294683ca4511ae28f467cc7c315f9229667c84f3914a2044333809f145a235c5228cdb0e0e370c24f807f00fa02046d88a310d4232142c284f3130932160b6843489e7149c1ed8a410cce016404f80610122020402e829916b21edc2c387bf124e1f9c33f889b0842107c51a84f31da52e9e19a83491a0d229604f8a2d1022370c02c8499147a2e9c5228cd5114a32126e1c08100ba185c30d86190b0e2d644c24cd587b6290402c809f145a223c57f8a34997b061c7694c858cce016424f809f145a01844ec80a1013a02444448893117e287438e881d0a4e0eb433b8a1501ee35646a98fcf10da21c4308877d19c606cc57b48a587b6290424f809f145a018443d8887066a0d241a78351143a0e9c4c2841d114a31c679e8368974f0f6c45788e49433286444440598cce016250cc49f013e28b41ed80610102017443d8dc306a2190c4c288a58a122e9a02cca2511c628f446d8a4516fa027c516807d00fe020451288db148a28643738a310c2e1bc43778cdb0cee285438388e3147a0f6c520849f13b2024422088b100b22884350843502da31c407b83b11a363f3c5798951114a28e460187c31e2e22740c486ba914b05b44ec8585114a26140f3829911d60fec2028fcc98e3288451288db148a0f6c52088e3147a018403f808118e23dec42a87bf0f8628e42c28985053230ca638c9d901222f8a02cc09f145a0f6c5208a45147a127c03089d9012201fc03e805b00b202041ea845b1ebe34cc20b8ef5031222743df87c3147210d40b78017053630ca50cca2511b629144718f6c893f027c6388a2c813f18146428fad1432291424f8cd507b6290465e8a250cf628a45d18fa50c46024404f86b9202628f48198f9920e6240c4868ce1021e027404d805901da03f409e80a301d532167d68a19148a3214824c8b7206f06bc32b4f99974627640488f98a067276404883c9143a3e666ab8d1b20e62c8204fca19148a32f451290330dde1bc47cc8a19148a127c7d68fa5197a28941ed8a4113b2027c048889b113e0ae42029081120634cc68d8f7d143a28842368d82a0670f6c5208fad143229147d289d90122404c51e8ba11136227c45988b70cae0ae48408823035e2c82809ccbd11c628927d6ca19148a197c66d4fa587b6290435b889b07b6290465e8a250fb23e664718a3c997b0f6c520849f19aa197c33d8a290c0a3b2470b8cbc9d93108435c889e997b335432f86051432291465e8ec913b202445d18bcd1a653b2624f8cbd07b6290408780911266240c0e883b71c8f107c44e82b30951385e35b84f10c59335650c88aa997b28645228453116e321650c86f11489303e1828e4695c71f6c18588549433198c1ed8a41093e235c51e809d19aa1aac05090870e3a19ec51486af0c0a236c51288af13b2149c609865903622b8c3bc8a190e5a1cac3188541014a16fc0048c0e9433149c302865901da1adc35c89d90122139c50c8a1d01f21dbc58b8f5d12052b8e4ec80911a1a207c68b4a1980fa01fc04086af1462421c35b86b90d562764048889315c6286418683c1190a233c408885511323e92642c44119792e6e1cb8e1707252b8e449809d01360f2c09e8ae309062e6a571c62300b601745718c850d453356743860519a93a1e3318c7e99ab127c2728e87013a026c3318cd518ca196406580ed027d3a1e46b8a3d11b6289424f83db1482276404e809b0122197c33d8a290a4e13c427386550cb218bc07681b1014a032c09e8e8716e21df47228af714320f2c50e4e8793b20244396889f1eba2c5c84089029b531d943b6826b0f2134b6344889b0ace1efc3da4cc1a09e13ea646c44117dd215e10184028ccb1874444449f942a127c1e18d2d1449127e1ed8a41191a1adc35786b90d56181450a86650c462764050809d0122127c50e80f7190619644dc86e30e3a19f429a8cc11132))))) (q (q (q (ReplayFast.packedGroup 6 0x44d63e18ca2a26719c43368a4ea2631074251512f8796012409f5129a24a44a2896c46d07f944ae3e08c80a253071c2f082fb224f004400a89caa24b17840e382fb0025035e0e780d6a247250448351218b0a431a88fc7c3190144763e18854a2371aac74a511980d614443214cf5878a33d288bc6772192191a88ac4890729444e0248ebf9d7e050a851c6f92145444641c831f10d536f64478dbca21f0f340f18140a21b08140ff8272905720b44154f73a10a3dca885c3c9178544264338861059d441e072806a9dfb3bf435151058c2e10d477ec6a102ca15f40354773889e1dcc45a4ef3883a18842518afd18120acc77e81831de536762178d9ca207440452683ad149144061e183b114ed43fe52b83c3154543f6112876aa1f720847dd4f1988863c6287cc295002543de22483dea1eb09143c850f387321252878c42b085201aa31cc87911061db4288863921df22b4876c43121d710bc03550e98a4e1b9c5564c638572318a157c2b5055d439e0b8806b037e10bc872c28d07f5438e41b88390021229645287390e76268a452c7b50f760bd441b8ece8c2b0384452405980b218527dac0591f69002e02c800a9c0301647004b8f80b22e3a6fbc0591bed2e5602c8b949be301646f84d9f80b2367a6b1c0591ac5353e02c8d4e80270164009401180b2004200ac0590029353602c8d4c8ff701643fd4cdf80b2337a5f5c05917d52f9e02c8be68fff01643ff443380b210ca368c0590da12d3e02c8b4e96bb01645ae404580b20112023c059008d01ae02c806a965301645944b0780b22c1a595c05916554386304860b15ed437e02c887b07f60ff4148816500d543761b3836b0e9a06142d08906a1b7087c5b082b906cd43665658b9f15c11b3e02c86cf0d9601aa670c66719c10ed61da8fcca1af2b7c2278aa4a1ab313c437837ea1a721f443f8dbc9e330eb478c491d923a24d2068c989131626346998b1f0476034447750d188863c62867c059160e1eda767c059002a3b3a866c48507f60bd44674da1838e3682865c6470c9619d428a50c980b21b5436c806aa18f1eec3da82f50535431602c8013002200544ce50bf8f6a42fc3dc50c388860eb467150bf8e760bcc14d4dbd80b2143c76187650ed636f42db82cb00d542e63b287690aca1cdc021822a8b17023414b858aa16b21e436486a2a163006c2c0829ca14701642be806b0d92057c351414b963e23ac068814b0169422600c8106a10f06f47e2507d832607925c2c879170941be2208baea0db21ec0b28400a0c30a443db4e9f8f123a7a82ac41f06161282451c4210122228a6ecc9031a660cdc6ec4f19881a0cfc5c8849d1ebe2ec41f083df0b4605f43e18903213e07c478c504f8466409a795c6e31e5540ce0e180c8a05f21ec43c907ca0270b241fd50118de222dc0d7865ca007149c5e34feb90f23f7e35486a1032205ba7eaca950fa62a427e2c0bf02dd3eb63e98c0915413e966048aa49f3301640088e009edb091c1ca4f4980b221ec43b829717d53be61488ef5832e10fa76dc47d090e2a9c2038a969d630bec4224eaf80b2004c00a801113a53a8602182789d3f010c13b4e9385f22fde02c8bf69be710746f94e558fa632d26e1c2531b8539164578ef88ae71ce42b94e3f87563b6a691c3a51a4531ae3e68c6a908701640c6806a9083210404688429c0721bc7494df3884a3d226f7c2531d6110b6338842c9b8722bc7574d87805e400a6c0c02d1c8915ce2b9902e9a0f19e47e24ce78e4640424b1c3b512c5336e1d98e3e99ab17846f749c58132271265dc02f1fa932de39d900699130f1c83746eb86921baa0fbc2ad03ed32161788ea08eab1d546c049c983fa2722641c5610ba2159262fc0590026004400a89dc988f02fc62f4c2781c203225dec05917792fde0098df2977706bc6484ba7883a0ed474f4b75803614ca522c72b0a521de2520c459176128f61d08cb6947308e426e4a35880a271a516c34f111128a6066836a944b34c43504a2193f21eda50ec8930692120c1ca4a19802e039a50ac30d20d927d658f89c4930b0ce45b74927a00a241a45fc34917ad22ae5dd855c914b19e432347f985321eda340c245072913ce00b80ea893f128c25482d706210f6e6c3862c80b71c9c02d40a18f82214a04fc831116a0b84813409d882a3f7a04dc4e50e91020615982b9095101fe158831080fb114c45b40618fae240a02ec7211949016e0f4874a80b3027c5168059145219d445583db1482027424f80a1013e28b402c8a290cea1c743718061013601fc03e808111ae236c37b8a3d144a28c41db860d09e6147402d86550cba19ac0768a15027e032c20e8aff15fa0dbc51a87bf041e223c3b6405b91ae28f404e849f0142027c5168059145219d438e86f711860f6c030808100ba1394287850100b513ce46b8a3d013a127c050809f145a016451486750e3a1bdc46183db00c2026c040805d0aba372c272850f00b7161c51a8a0d188a28e202cc3db148201642798a21081a1a04522892700b62272340c059076e0f6c52084f30ff22882048c1830945016e0488a1d00b20edc1ed8a410d0213cc510840d093e027c51680610142027446b8a3d19aa1f0c3e98a39146a016c38e88a50eda083c69348a580c218dc2848b751111016e04f8a2d00c201fc02d80811186) (q (ReplayFast.packedGroup 6 0x8048da82050aae154c04580171cee05bc0c586f50e3947a65488fd91529469e0c6816e840b022c100808d040a125c1a591b50c2e005c8f487370eba1d848f585d90bc21ed48d351eb8c2e36d430b808b011a125c39b834b002e469e73b816f00ca0a7c8d351e9811608048da801b002e1454033816f1ced479e6188ab6840b46d430b8201011a022c00b86ff160a1a8473b85750b9e05240b78065031a063c0c5829f160608142ab871ca3bb32cc538518f86722f4a102c6170036139428a87370eba1d84323865f23ba11043c891e3066a08141a5848d095e12b4137803916da463c5e98a8b1b822a4a5b6cb6d1565478e4608888a3bb1cdc3c291cf0696236424651cf91120834449824ea36b0804046808b003646d439b875d239e15d42c185cf0bb2144c2ab87870f06477424991e189621c728eec4410e3a234c46088db039612341a588890c0647748f08e0923c647968988a88a3c7478c89a8aa2a3c7103425151e1952e261456c51dd952a2b74552840d23b9477e3318630a23f204c88f51dd94de2a948edc3c10945064e0a18145032603aa8ecc605157d475e56e8ad914e22a148eac8130e5232928e7c2010dea473a8e9c433115947463028a8ca3930d2c00d851321ea47228e7c08b0036005c8e6d1c50d49472e5be8adca3930834034829ea38f2b846308ad8a38b05bc033818b0a26470e2ab85530e3946d6100808b0876005c00d851900ce05bc8da51c18dfe1a928dac6f50d490e3e371826d916e377a100c08d069e08041368e770c2e0fe48da87370eba1d843c2820d11120e3c12751bf959e2abc8dec5271df546ee3a68ddd043a29b28dac26d1cee0fb458191b50bb232dc272820111ae46e68378ddea36b08041368e7707da235c0b283f90c2e006c35085750b0614543c4806b160611042728ddf23720c9c8da82cea373377c22091b79c1246dc5b58ad8a36f22d46158ddd146e280c7798aa29bbf377c57051b5841e46ba8d8cc2b116946be8b488b50e9a30ae4128ace84db1bd41008c2b0f06217413651a995c22aa470491309857080400d84e50876145c65b8789235e30ac37191690882461e45b91aa9857006c100843b235e139428b87892352220c65b916908821a948c383f9102230ac10788b5236130ae8b4834f185608328d2d1a515c146be37f883b230d46a665b9169069e110435386a107f20fb437186ff235221dc8d7820d2367083c45b91b18e9a2b528d7d169088208cc8d591af18c22b3a8d7c8b9235b20946598a6ca35729cc6598ad4a35311044569169234622dc8d251a7911208341c78894a34b29cc56a8de91cfd468e5698d1914e146863bf85271561466e56f8c6115ad465e2938ab2a30b093c10651698e421ca4567420184020d3c04591970e6e1d848c28e770a1e14441fc83ed02ca083403590f522d20b3c1918790a30b1bd4100919b0aae15242a99185233f32dc42085e2a337080400d851304da169c65b8840a32f080400d91971cee466c2ba869d0b9e14542ab91858e3a12c48c2519d95ba2b645698f8914e1466e8cb8e7707da2c0c30b820109ca32dc35091890dc6110445b8ddea32f1bd48cb5199848a08328cbc2010876006c65b8841230d4656391874ca3272aec55e8c45157d080600d86ff040241c42ba90ed230541c635086a510f20fb44564201869e080439b876120e239dc287851107f20fb40b28791041a01ac13182cea0e341c4100519195ba463e55a8dc115b146365528a9b1b822a8a838c7610e6e1bfc2398483069e023422088c504da155c2a987870a1a1c7412781cb041a0a3403581df20e228e65538a85147229c28c5c337166941c67049131153a293453b867101b241c2136c01b0a26169c2d6852f0bc5080637f820107da1a9473b843a84031bfc23984830116006c00b88c5230e15d42e7843b0402145473b86750c8215641fc81650e3a043403581e502860f3c136826b059d461e35086170a32145c2d685490bc5080646084730dfe0d3c00d844109ca15d42c185cf0876145473b86170cea3e3c1fc88890e3a210c10081cb059e0bfc8c3918995ba2b646228ad2a30f371c7f68d29154146162ba801b21de1a8c1f688e5230722b4581875d0a3143be43c90ef11c94606218806aa2ff1be40dd871c8aa315442d68512a2fb0e7c1d383991e6145ee0f18f04a2f3166c7695177971a1a827ebc165032e100272fcfd710e6117c72f51738d5645cc00a801122eb305c4ce517383221aac0338fb522e6449c2398c0918bd45ce032888103360644200829d00ce3ed422086ab002a21f444d88b50f7e20443da86c90b0d45c657b837aa2df278416f8e4ea05340a44d5516d80d615f46a7516b838606f4201516985ee12528b3c1bd017e04328b2c06700d210f28b1c7831eb132b630e8caca2c3115422b8af2a2bf0d3c8aec4131531456e11b915990521dea893c013224d455e30b8e771a621a9a8aac67714b9454e41b88391f3145461128b5aa29f06cc1f1807b12e211a2711c97108d505360a68e22a29b04041e9514b89161bf4467514983820d242018da1057e0a728a3c34b010545161e48392a287011c137514192be127a89fc247073944f6244848b002944ee1238392825f192c0978642a2731c1c89c5137879644da89cc7050c8504162458105073944de24581030725) (ReplayFast.packedGroup 6 0x104c19c839905be0f244d750719d7e1d4c3ae820120e1478669885cf24c6155c8f052678cce198c5555253a4a62b0a932ca93102a2a52931c5a709ae144a930c81b1529497e58d8adca4bb2a5c5708dc314e1496645a924d9532492e56d913515bd491675f8201248a185c8ab88c1241e11e475f87530eba080444480c506a5491691c87530eba492c4609244a497187430f91b50dee4732922c6f720e1483e91c82010882483c249808d241234c492286e3249a1a9c8d387071e16492a926d239241e124c0468d310402482417682f31d7e1d8492685090a220214353816324b1496e07192598872495e167806aa4ab465c32e52538cc22ada928cc9b156d493e44e88b72449493692286e3241e1104925c8b72469492656c8ae118f62b72923c5271941491691c920f09260234698820124121a82921cad916d62b82920ca930f862a52912cadb0f862b7a907cebf0ea61d74100920f0c2e231c912889320e148fe55e8aab1b822afa907c6f7241d48f68e88dbf149548ee1f08d41081a2a6c6e08aa4a473022c69891eaa46f48d49198c9f13d6287c7798a96993f0ce464f523595862a6456d8e39867238e2919cb6b154548c65618a991552297419c8962a41f080490792250c3a187c90480830919489635186a1037e34c4046848ca41f3afc3a9875d0402122c4499071110e187430f8035006200cc8da83990d4a469c0b780670316144c2ab8787027e0f4a838c8890d461a8406291b49d7f41c430b8ebf0402455c0b691b50d420fb458191af08821394907838ea44308e4618520f890a485c00a920ea36b34c426b80869d7f41c48d786171d7e455c8d38f0b0aae3d3c38386a09d7f41c475f9221236a185c91292311a62173c8f052318c2e1a82917c3a706d148b61d38a86a457455c8d38646a4531b8c37a88b7224d48962ab9224a44f469c8ab52259e9e1a82911cca31529488683891af1d7e124c91091b58dc646d2910d071144b185c0468a24a4371014901520d817e041a905c82515b13afe37b8ebea40b13948f991891b8e328a8f9ca931522311454a4ebfa0e2455c0df8617040213943508d310b4e135c2e7808d0a2a021c15185570ab202fc0b1806b23e63afc24684af09560b3c1079169240a2d1a75fc1bf234e11e438e81e51d7e0f2c3c651f390ce1e2446c822d08720b3a838d20d0876482c8f9820109ca488483891eb0dea486a910c8dd2415487e11682cea43b2b5456d87232355482e8f9920d0402482a908c0110039482e908844109ca0e3c905521b802a0044909c9b31356311400e520b8876139459d86a10c3a482c4e95211887647ac27292172421483621d91eb040213948f99213243a125c249921b1422485435086e311be483290ec43b23d6485c50888c70d49484e21d91eb0882139490984970926486c5089215071e1a8290dc43b0d4e21fc443861d0c3e00cc01a9219895a0e62909c43b242e13945089212a42f1bfc35092158c3a187c0435213a382484600a8011241f3abc905c9b31bba26aa508c0150022284428c51f388760804904920b0d42231c371844109ca23748f9520b88760804904920b0d41483622091f2a34f02e48d3520b89ca1104463838ea413187430f8084968f2b4c56c8b4715b9480e6e3889ca4032ac43368abc940b2a5c5538a0514e147de28b851b003228427f5c5530b5a146a790c54909aa145a100c2011e4246bc0098feb2402480c8fb52018e6e1d849005207883a2a828fbcfeb1e42455c1f68b030c2e080469886a10dc646bc0098485236b1104272826c9fd7080479091af00260bcc17d86171fd61cdc3b087b71a62455c35091b50292063c5818bbd00260bcc39b820d06960cd422086f70dc647dc3c292072397472c5705207916e2f4c54c51af838e06fc21a4feba4063faa8cac30d15413fae790808905ee0bcc90385572412083c00b82011a623fac8d7844109ca1b8c8ca52098c2e005c8ab91a70c8e21dc43d820c9fd7185c3528feb234e191a903c0891e42006c00b851500ce05bc8ab51fd9b8e47f456952059b8e1d3c44e8413152146be8d792038e7647e28d7c2011e42185c69888c70d413c86100801b1e4246bc39b876123da4804009816b038e1a94698857d0532144c3db8783108d48061a782f723ff0a4c10651ed890a121c00951af9e42080400d84e50a3210ec28b806923da46ba8fecad90f822b728f6c1c7002612141498bbd0dc632dc1a7844123da47f4106820f04621e248f791690e9a30ac45c51fd90ee220c45683ed0d4d47ce45b91ef95aa2b6c6228adea3db110465b838ea32b22dc56a919515b546be65b834f08821a94350816b07f2220c0098bbd090a08348bfc20f235d3c8600d801722fe220c3a985190876019c79086a0a2ff08048f685530aae47bc3b0878723e634c48fc917f002547ee54682df149547e617d82f30f6d47ce22091b523e61b8c0e38013177a0bcc106833506961bdc8fbc8b723eb29cc1dd8a73166a2a1a8f9c6a502be004c5de82f3041a221c35051ef8402006c2728519087647ac03391b500260bec3da91ef041e11048d7d169235d47c63318ac2a35f1d348d78ad4a3df005c0b786f70d4947b600d85170a261cdc3b080670b4e46d68da91eb838e06fc35251b5802e004c5de816f05e61a9c443820c840b122c24480128403))) (q (q (ReplayFast.packedGroup 6 0x3afe35584e51e26475c44f91290cc63afa8d9c66b0cc629428c3cc19059d3c4e355848911263c4c30f8693230e274c00e8c031365461e10288c50bc53c4e789905f111144a663f8ebf88262a325d7c5e100290e3e1c78201175e1a4475f81c70d8616cc5fd90ad0036335400a4baf84021b0c5d74db3851e004c39d8db29e032a5c5428f0114e142fe5488b9115410e3e10086c3071d417e1a5834d010d3fb68b484b09e273a24698801105ed3a2604581bf1a621aa21c7c2010d8e0e3a463cc7f15750e3e1008bfb0876110427288c7071e08045d7cbfb0c3a10ec5a3c01905ef0bdc3544a259d0e2b02465c6630c59231e00c82f70c3a231c35444b1a3fa226c5a342f7832206fc0b742018882080451282f71d121d743a9876123f212c428491af11963c4c84a8bae9e27232c8fc8b3b220a10d4043829107da1edc167885f108d232e30b8f13119a232c3db83f511113c4e30b9105086a0a441fb87b711922f5a258ca251d121d4c8fc82f70402110478984b1038e42547f68503175d3fb625881c705ee2894744875323f23c4c100844124c644a2258cf13144a3a2417b8201088232b459d84b11396498c3c1868c9e273a243a9875d05ee28947f688cd11963c4c3db869907ea2f5a7f6c2f708e6120c5128e89040211046568b3b096227744ed92630f0e268c1d6805f16693a2685f905f235e0bdc7f68e89212a28941008441230e14045d75187a35e11047a791299e26178400a8f4ca17f231c7f64e899fda1b8c82f861705ee2894100844109ca0bec237848505e647e47448f130e3e21dc442816d0afa3d3c20085570c8e038c035842f11ca1e248c34feda0be46bc30b82f7144a08042728cad1676441421a86a1010a26ac043829107da3d3c5818eaf1fda44a43db871f217d44a664689ca9fdb080451282f7167632b40428087235e10d41f68b031d5e155c882829109ca1c8489488771fda1d343e9820f22120072894ccad0e4213943db8835199e007282fc2f7144a110421d84b11e2623345f791289e271ed43dc888307f21a9a744c2fb15da0212258c6a10d4a220c1fc87ba85ef0bdc2588509040246bc512875323f23a2466a84411e263d360088bae9e2712c48d78a2505ee1d4c10085090dee3a268fc8441086a36d40a4816f133a063c581918f13a512c651282f70ea647e410084b119aa071c00880150dc6110437b92768963289417b875323f21d741008441195a28442ab85530f0e14343c18e771b6a268c00e84b11dee474c2028e3113b936d630f8db5002139de0df80830c3e1a8a258c44113a626744d1871d039612c44ee840d23b52846931905f0a2512ae35086a324c605bc2ab8553092f062c38e42f7944a080450891af05ee125c44688ad247212ac4638492892f0bdc1008a25142246bc7448e7710ee21d443d84971e2633540084497892e124c30b86a10b062ef47cc92189cef0bdc1008a25142246bc30b92391e2600640088e770bc2469c8d98f4c9e271b8c1008a25142246bc744861708823c4c28092769e273d3c353816f00ce019484890c69d130bdc1008a25142246bc30b8441160a431400a80111d5e495c43b805f08263a244668f12a4af08045128a11235e0bdc30b8b05002a00444d5872109ca48e44668f4d217f0054008874d0e921f4c00e8789043a268a7a6cf4d217e145291cc6170d421a8c7a791a72367155c32342f78402289450891af0c2e139417d91f91d7e2bb47a6871f10ee21f4442857d010a155c2ac86150c8e469c21a86e3118e185c32380b701960bdc22091b3115a474c202839b07320e7c907c8b719d733ac54c51b385da0bdc220920f0736238c256878d236609ba907c0b705da0bcc17b84750732496c13583d2942310ec8f58ebf142248543508cd50bc242b485fc069217d284621d8a11002a1a9c28c888320bf01a48634ebf85f6381485f4baf975e272a512c2011d7e1d84512920f2472110482f92570dc642549349277916e272a92bcb3b248a18744e58b6b1365491659d91b50d41483e04682f305da482469890710d4e02141f681650a0e495a84ac0110bb241c630f9094a0bf1bdc241848524722cec8da92170d423cc400a860320be26ca512cebf0eba483c51284ab1159289675f9071248a2894287844124ea472c92c8b6b10362b5a93acadb24532adc6e08ade944b3afc838924508821e149148a250dc64782512d239144a125a914d245241e48e4220847524520804907847505463afc83885110c2e1d843509157236a058c035832709560b3a939cad9237a2ad2938c8251611491e55b8a73248e2972937cab114da491c52b526d95b22a1468a8a70a4d734d47228a9323a22dba838d245247241c424b808d1a6208049048ebf08821a84371926b22b9492e54c924b15c149ae371878523c322dc8f052218e524882806d00d14c1478654c8a87067e47d2838d245241e48e475f844108ea41c443f91e124d61e1c3c1926ca4d7498c35381490dc622dc54c918f15c147868f086a0a0e3491422090710dc649ac8aed15d2491493e33189e0a2bb493c45b915ca4db1bd48938e45218949ae75f875d241e41c410086e30ea61e0c93586030c3a187c7ca89b0a4d7498c23a923911120d34353816f00ce144c934c6f5002941c6907820120e2221c30e861f133a27844e980350066) (ReplayFast.packedGroup 6 0x176136805d1106185c21d8dd29d132a647448ae080bb238c02e52b18e7643e43db405da50a0172957c73b051e1eea02ec26d00ba49fc3c4806700d2169c28b92950d4e4aec6f08017218e21dc109c7070c8d0176136820104260174786843b10ba454e786857d229a1be421a514d82be05a4959806a9e4b06f40b4839d0406020a02ec87b10ea3c94408883921c620dc749915300263b3c4d5839d00ba3cc2792c87b10ea21dc3da87b70b0615f421d90f90c82046421c8c8523c64ae4042828b00d6058c21a870d033932161ce8395229a00ca109c78f0ab2155c64282131e1a10ec32383cf0df21a8c0c680b9210e06dc0a280e6842732141368213102220e4871883700263b3c798805d1355084e136878f11ae32148f185570402084c28586472576160c95f873b0f664ac495c824d00d60c6c17e421389ca146421d80670d421a9c3da8de10dc61c7c0518ddb04253216136878f0aae0804642850b0c8e3c9442e86f925693c96136878f0aae235c7928201190a191c95d85830a1648e437192c1257e10e443e873b0f664abc116910900d54b0641c9127218a2f7462f52bf8f6e43e495e828b25723aba95ec06b0536038c04252bb8d424a9c3534c858a3210ec03380690d421a9c0e08de11a16421c00b90e3218e1ee443e8c8507394ae60088ecf218a26ac95bc4131ccd4ad63519239108602e4959ce7d01054ac603385190c8e038c7048d3513ba268c4ce89db08862cd2792c34b069a3c944e989a3135626742068e66a55f019c28c864701ca038c1e992aaa55b304c55a4dd587ca0f9c2098aa708862a12136c4e511ae375443c86170c3e2fec28c85171fd610ec2ab826d11be351c456426d80ce09b494c52ab872e0e5401982491f314a663528ff302dd375646e92988427290c5078ad5153229cc5438ac3067e08e41d788730e9a18246ea902706f6084c47585cb22c14aa68ab8f0b254f07048d3517f8d4210ec446917ea533235c94c92a189ca09b66ef86e311c64a8413652a58cce293a951c0111c022fdc1ce52a191664a7e4129290a53b2a5c22c8a84a533238c94c529b952e2b645428825160137f653f8a811bfa375a94cd2850d421a8c94a8d310b4e173c2ab87890116023438e818b087201ac0b78017045a0a8c88452979522112455052959e9e14542d986a0a5272a5c2248aa6a5232a4c2248aa2a51f1b345fd528d802205ba942c6c317f549a635583f6a3c72a5c5388a85154e0ebc2218f00a2ff1a8491c808b1a613fb619c8e8988260f925d7c44315410fde85f889f182235021fac81b104a2b5a1c7c6f50bc5080610086c707ea3fb43b0875d071e18745d78e8909b2135c10085b322fe1b2403591e3250a225444483f707d21aa493482f305da0b3a942c5030d56110423692752396302491951e38c3a4a1435483f723c54a2e3e18aa4a2ff3fb43b0838f07ea135c10085b30d9201ac382861d0d520fe41f69108842b11fc1a482149fdb0e3c1fa8baf04021aac272917f25161b347f64baf89b2135c30e87bb23f22bb41fc86a9038e2eba945c20122fe1aac27292899d0e464a943d1fd0e92231a942c4850dfe0052940c3a714fd45fe10086c322fd46e614887baa2ff45fc3638200a2ff08042d9838f07ea135c26a8feb2502187422084e523721aa436483f907da01ac58a917f22114a0e2f18014a3730e3c1fa84d709aa3fac94084d909ca071c8dc91f915da20dc00a5281890a121c00a86ff1076178a1fac2010d860fd2613cc270061333e56a8adf199e2b8293fc7850f121452744c1c71d1149f6536918b150147d6543833723e9493e1a7822c9f4b1eec3db8583102222d48934dad98063e925a3c6ff107a36b21fac201071e16cc2728bfb17fa1d4c3c183f50d9201ac5a38f13a3f20a4466ac7b70f76160c4234b478d561104743925691932a043e18a8287eb08045fd8bfd0f061e1c2a985490ec21d4c3ae838f0b6612142398331168e1b24035829107ea1edc3dd88c90d262f5a5a3c483090a11cc19885b30d56139437b86c900d60fd48f1861f0d2623142f191ed249e3c4a465ce8713c10fd61fa83e9059d0e3e100838f0ea62d1c8fc8cd51195359e11c8d6699ab006c17b8cd5038e0052465c2010d860804465838f0d5613945fe87870f0636ce743925a919b00c413748cb968e0e3c3a9820111961a4446687b491972d1c1c787530eba08042d986ab09ca0bdc36486c30d8e01ac5fe87871b66180c30f86930f760a3c46589e09b6701ac2208db324fa11f47048f01243348643318c171519486690c8c7f17222a7293ed1f911b612326d9d1f90916224c93e8db311120d3492742f78c3a0bda93ec89311120d2c1a68c7f13c13afe1d78b3485ef00642c282f6968f0e3c5a385090a06080427286c70d563afa93dc6c900d549063e19196968f08043618b46a2bb305c920889a968f2d1c100838f17fa1e0c37b86c70dc611048ae52798c0a2b0292dca8d1c8a2b0a92bcabd16d62b0a75fd25b182e495a5a3cebf0c3a135c5a38200a4b72a3454586612431495e5608ab50cc231fa75fc2010d863afa894cd0b0d513afe1c787530eba08045fe85490aa61e1c3c18ebf0d8e44a290cca8d23a218b28edc20d010944a635584412396496444d8c1724c2489275fc6c71d7d3c4e301862d157a2afc53391d514f5)) (q (ReplayFast.packedGroup 6 0x181431880cb190d3cae74d834b069a39144ce4ae58b062b92643c6050402155c2a990c125321e1c3b08753240a005c08c8c8702c61a8c79580c8990f0804643908709660e4a643c6a301921b8c6435205a3b643e415f9204a3b71edc74991db108d4a6630f89d1173a3dc6443887f25563dc479250c18df243026eac8d31ba948f65458dc11529440e5b78ad6a17b1a8c35386ff1a61423e1ef81ab02b13c96443887f073a2fdc95480349cdf233c8f986a49cdb351c2894e4b8e563b026ffc8590566214a6eac05d0ec21d4c39f820109ca19fc6ff8089033e1c0485e923d0f26423c301887f110e185c30f88cf010620440f388db1baa155c2a987870a1a1c741989103039607540dc81d9041a01ac119824f054a0b3c1cb8405073e46cc7258add14e223b45534e4b9c96298454a88ed1511392e75a889d113e168c7258f831cde1dec3bf886f0a560f941f0828105ba39b2140c3e507c20b741404e6f82fa3b4c4818631125639ba725ca3b157e1f8480f8e4a9bab01743a9820109ca144c3c8926300ce16b412987bb0d4a4a6413d81491e4a197c69a8ae72602375454b53019a6a46543188eb5260237545458a891612034c981c41d15c6239c3cb53019a6a2a548bf841307b9440e3d8828f0d4a057c035508f840237fc38090bd247a423c35185a7229a22f488151c38a4e1dfa881cdff0e021a8c0af908f0b4e01ac152820100ba42f491e914d102206dc0a4808b0ea61d74272867f11120cd48a391c30c46143c30088db0e3a197c33b9301152e2a9c5428a5b2206314a980cec52602365e5458a751b2e292a980d10308260f8444e889f22fe4bd63ec92e392163b4a8e1d1c324c548f63808089011634c4350887f17f542f6380808b040242f443f908f0d46169c6988835229937fe02e87530eba080491e86170a22143c37b843511ae37fc58292f511264bfc46d92e2a5ff00440b192d300d54bd630b8b05086a188c33f8889119e4bd468580c5107e05dc00990c51d5e317c00e8975082622747ae87d91da6227a6ffc6f711ae0524964889311b646446ff923b882610745444dffa5f2227491d87c315260cfc6ff523b952a0cfc8bf923aa5f329e45418dc115014b8e97192f7802643147578c5f1e6200744ba8f18965b0d341e38b2ca5eb185c5828435119e0314749883f0f22004c7cc800f06a54bc613184bea5df45fc2098d7d1bfd4bb66098a78a47b01743b0875304021bdc976887f110e187c46788db247a471435292630bb61e1c7498c5f1d9e004c7cc90c5073a0ea47b052ed8dee01743a9875d0d421a8c93191a70aae15642a987870e3a236c0c581e5210e342c0a1888911260f3a954c88710fe09241ce528f972e2b6291ec8871bea4822907c06502c64816042829aa32b28ac55f8a7b153a4344546517f954a110c541501f8c62061c3164ff39a6a21ca5fdc845119d1c368ca8a6a80bb2fec02e8617251e146443c88ad11c2351a02ecbfb251e01747868f4f0aae154c37c8ff30d45185607c8d8680bb2fec947805d040245fc97b870d111a2c0c91c88e1080a1c1c37186f51f1e032c95d81970afa3d3c0358559058a0b2415f878d247a4ac4867919310fa22146348d35240a1854881901f241e33ac6f59260a47b2044749826f073e407e4598cea8e1b45fc97b8bfb251e017410085190a2e10ec03380690aae156435086a725761e34685816f210e1b8c37a8017218e21f447092a30e1a04fc91e849115862a1c80f8a5ca47b48f453a520593ba276c1d68368a32702dc019517f97f64a3c02e820109ca45fc37a8d310d4e4a1428c919300ce01a43c691691a16481443a92a31a6a306a942c7072551481645688e1086d2fee90292851106185c30f8bfb0a32145c7f5843b00ce01a42ab87b50f76431c96192998df24a62961c16f21f217843525285a50a4b0c37c92950d46155c2a98ff2a587017490292f7250a080427292f90dc61bd43c5878d2052155c961887710fa221439d808525de142c32392bb01c61ebc3d9806b062e0bf412392eca5df1b8c272843b0d4e4b3497652c3a0524a1427292fd08764bbc43a887b25e20bc49768bff199e22dc9618bdd25ea2a5a977d0290c8e4bbc95ed2fd0afa4ac43db828b25794bf63da82f50f754be602e920525ee4a1410084e5252a1a8435185570aa623942c1857d08761c7491c818b097612dc25e887710ea21ec0359087251a0e5c14587b7059e204410792f8a5f70e9c1de8a48a5f3333c76a8a91160229fa97bd2850dee2c1494a86a10d46155c2a9857d08761c740db818b24724a34035887725a54bd67ea8afca5db4bb466792f390362a0c66c8a94a053004481452f18f6e4bbe40892ed9166333e56a8721199d40a675780132052449a975c28b010a4ba6121820ca5cf48bc54152e580224b7a971c83f25c34ac404252df9d5e004c4d5801d0fa62c3296ecac11726296a96dc22304194b66044884722994b5e0448846a5ab305c54a52d3907e0a2c3db52d182d2020a7d7cfaf0e422b4a8a3c34d228d4b3e7e688e6a5474a8c966c247072a0e741e5920ca59747f444e9188a593233c8f986a0a58f4ad46ef52c594fe3f6454152c3a52e2a9c960cfd915494afe37192b9a3de4ad61fa88b2a3e7176c6984de79bbe379c8f95205a40a017646e805ca5672a24136c44f14e9) (ReplayFast.packedGroup 6 0x49ae77d8c61104a1ca45b582330f4a06cc170827b03e2083404380a31b0d49960c184a8a46f1a9491b816ea38b017412787831baa04f408688e3246a498c8e286e3249b22cc94f88b6a47b2fdc7cc83929be33d14318424f821a375402e824f1be147866be8a829be347846f851c58d4a471491bc61f0d4148be3e1922795fa2a228f0c7870a1e49ac8e4cadf15b629cc8ea8a86849f375409e810d00ba1d74100824f245e185c8e492270c8e19dc9069156a3930174100875d0ec23754086813d049e4784917851111ca185c93a84e50cfe322400791570466098c87a8035234e0a8c0b1864700d60a9416784050cbe188c33b8ec52322227c44e85a323924b8c1de8a590f86295a917d2630a2616b4033927507ea14bc42088b30dc61a942f1908722ee187c79251e1849e1e42717ce45152912f67228a92897702fc019424f9baa04f4086805d0ec2143c3c3850d1082239492e924d07ea22cc37185530a92155c100824f0d4a1c742f191c5031612ec25b84bd002202fc035839305e20b3a127c5530aae34c404685d90e3a07840f184bb096e12f403582cf0546005c1018107072504f60868dd500ba1d843a9808b1a6204f43c187851c5e093a74ece9d153147266308a9296db2b6c39491e6849f022c69880890a2601a42d6829f2392093c5b6820d110e3c328e4c8e3228e0224034829f00ce099c37c86a5029205a40db80830e3a083407592350cfa08cc889839f246e45966309290827b04340458d311baa0174100813d1c5f185c7864df1a4ea0fd497c8b01173b48f45494267838a38ba09ec08b1a6202243b0875309ca2e746f887870a2601a42d6829f11ca1be40ed90c10d4a05240b481bd01063c3432f8603110e083433e826504c6099c09e84bf0196101493a92f90c62357c5464e2f837a1a926f8c08b1a6213946f885130b5a23940cf90c11e1a197c3018ec52496496c92e901f1d6a38bc72292649c5f39145498a8b14c22a543e18e2e9be3155c2a990c111c92e760458d3101121d843a98df10f0e2e726f8c8e50f22155c2a990c0973b47245b6c08302d209b637c86a4821b01743a9826d1baa04343b0875d16da238c5ce4d979bde22d25cec617139e2e743db92b11b2e37c421a87070c8e4af462f90c508923d326f8d20f1be20a2c9464d978c2e273c95887b7224e272c95e828b0c8e1c1c6f8816308692e76408883918be4314677912696db0174136851106a6043221ed1c3156d0d4e37c843510ba4532136c05d021a1e0c3a992631ba5045613688b4821b375408a810d00ba1d843a9875d040213945ce87911422144430b89cf11ca45945b68435112a22248f08617112a222437189cf06a64ac4009881105de450c03581e1087a12fc065839f066a22cc1b4915f15c12db630b89cf0c4619fc8d38647112a197c33b8889018a342c1a9817725622044762922f116a4a745b684131b2d48be570915f16d948160728646a3c302ec00886470e1210f28e6c0e5222d459630b9298939f160c4e751438516395e18c82ce9c670cfc1d78e32973b2e7402e850f0f0e154c2ab8dd5022a1d4c3ae84e52182395c57291430dc622544448335239a004492d82d122ca4bcc45951cd866a1b8c92d83532562004c40882d1116645963028663183647843188c910caa3b2c0d79204a28701742878dd50ea61d7435191c5112a03144444e57973a154c2ab90c100ba143c08a8dd50ec21d4c443861f1cae450c2c186f52399395e30f89cb133a007472b8f60a28743e48ed41159baa01743b08753040204545088b9d0c2e14443c88ae52532450c795834b21ea43e41064f2b806600d400745e78b06179a71bc247072602fc019834b1bea4ac260fc3b715512e766ea88e4965b25d401384ab876e3bca21ed2fd0d3a0674035828b062e0b3a08ac10d1baa01743c388e524ba1e1c795850f24b6154c2ac85570ea6080427290c109561b8c37a86051d0e198c318901f0d6e032c7658eb50caa195c076843d073e04540a183931c9e092408c443d887a1b8c45988110f6a4ac434c869d0192307a255c5530aae4304286850f0ec2080438e81e1097a01ac167828b051e36d40438f71095510f654c841314862a6453985291d81043621c8b2d1baa01743a9875d09ca2e743c88a110a22185c3119299112a222464384350dc6043405d86470cbe101433f8ec5087a20443db82bf00d605dc8b28b6d913a227c2d18ed30fb60adc4e38a82821b321c21a861715ca19fc1a992b110221b8c086865f087b22cc7b28ab6821b043469a8623080a191c065819701ce10f45fa82a5007238dc5b69165952e2b8466c8a849c6f48bc5744b6d96da227444f8f831166168c54c922d25c52846931851314221ed43dd92fd00ce005c961808b108d2e7621c8dd5165a017427285570aa6143c3c390c11a6a496c44a86630c0a306c3188b9d110e2b9464386a30dc647846488ecb0caa06bc8b2835300220b4471b920594861cb46c3516583ce004c95882d1102222cc5218d86990f063c6854b9d8ea61d7444487610ea6187c4e88b9d24092cb621c8dd500ba1d843a98201190e1e448b285130c2e2b9494c9143240a0d2c5965143878e00441238c89063a04048a1529995ca1be496c86a2990f375421c805d0a1e1e1c92d87871e56155c2a990c10402139494c8ae50cc6)))) (q (q (q (ReplayFast.packedGroup 6 0x8320f0c61f1881064e28b88dd10f2017428b88ad0c2e064c21d861f110607843da87bb22ae230c4d741e183261e3402e86171e4210ec7f5861f04021394909869b108209b41c781e1002627b41348e6f84c20bf234dc4e510fe221c30f819300ba21e428b921322d21e3445684050c2e10ec44182012442100c34d88cf102239bc106820f04d628743a689c714fd39be1198dfda2d21dea28bc617032610ec4418dfd1ba6080402e81931bfa185c28c80690a2e1e2411880671e4210ec7f59169233e39ba83cc21d14e139be30b85170f12187c27289ab1966268a6fec6170326145c2ac85571e4210ec7f5861f11060174100878d1bfa3c2c8ab884104da0e3c81481e10526090c13482fc9bfb185c21d861f110613946fe8cb725fa2d1c9614dfd90fe185c28c806900ce1394737903522d2180c83c81e1011a1bfc38e88db03ca10fc1978b3d04de0f2c8c48873066e37f283cc88713da0fec46d843ea06b187c301805f16de26ca5a6cb4d15be33e45544b4d902a22c47798aa48aa3435c54141938c2e064c2ab92630cbe187c443887f0c06220c10084e50aa200d44d8803312ea149c1ce8f61066e2dbc2a08c1319c226cc2df87b5102241e22a8c05d0ec2064c2ab86170aa2498c5a6852f04da144c03480670402467c81a50e597b22a6c61d8a78a06b185c931805d196e14bc289806900ce40d25a6c52f04da187c44188dd11a62d324d7c3f30d49064e3b0861f0c2e221c43f86031106017410084e50326144c931806701d6439413690ef0062278401a89b1006602144e980870cc2149c1ce917d1ec20cdc5b78b93136633844d787b5027e078c40881cb13ba1dfc20e8379094543be02e861724c6144c2d6806900ce14bc10090ef233f467c8efc8e3087d467e136888711062cf48ff885d071d43be30b926300ba32dc13685130b5a01a4033852f206b221c301820109ca1e4412981e10dea0e3c8cf881111b610fc1fd827b232243bc55e8ad714062ac481a8aa31612034c1db9302a1df1ca43bc92410f3d439630b81930a2616b429792630ec2187c441805d11ba234c1368b4d8f22455c420838f096f31040f0c88711064c1a0c9c6170c3e180c27281e10326278406591de83271e1c2ac861f110e21fc301820109ca07844f080350066198c1ce863101b226bc09f81e3079e064a0f0c7830a1a1e1c2a988870ec21d4c02e8201262a078437a86f90d362d3400941e18aa6221c02e82010e3a43bc25b81e121c94c56443887f0dee1c7446781cb11b6204498a8cb70d4a0594035828d07f6083420282331c122e5c98bcad7154623b45365315910e47cc34f93138532100a8d8ca7f1542113c8d8531190224c3e45989caa61b2a843e48aa2a6171b8c4d889af13b64c2607b8d5aa1cb43940355273a4e62b82620c9b118820072983c013048647fa737c16b0e0239ba982cc2b11654c06009824923fd4bce04280872587020c9725285813e2c82136c16b04d948861f982931cde4704910526b95c22b7c5398aa915b6489450a51ffa3fe004a928c811245722cc89352218e02004a8e2c83522d9455e65b808722531ed497e8846a06b2af490086309f03099c0834f0b810a021c04190289cdb49445614cc38c2e4aec8ab8d3117fb022c8d34491a5fa273c661410d953229cc55483a9150d017608686c7021a0174248878317f936ce6438a9689231244086805d1b662ff63618bfc9b671aac272850f0f0e36ca719ce87151937567438a9c990f48ec44f4a1196464642248c10d00ba1d843a982010d862ff43c387830b661b2403584e509221aac3618a250d921bdc46d8a111647227c44d8d410f862a545c88aa494231aac9698331059e0a3c08c8e091422478c74391949423224c4678c850f62221c8a391288923236c21c4433952646f4545410d9baa10cc02e810d0eba22b459184050ec21d4c27288dd11c239b430b9157250a1a842b38d310116469c6438f811e160fd432f8ec5116a22cc9359290886701746ea810d0eba22b459187610ea608042728e330f0a28442888617115a10cc94c89cf04a610147c084911c6f27ac50f8a8b152a4314333881b0a4e0b447b186ef0de22c246b4877f00f61cac3968b452069124630b88ad08664a6471b84909a0b09ec6824491912a222464386a30dc6124271bc6170866273c12984051de21b8c35189d1031e4a3471b80a300d60a2c1cf82a5219e204467789ef15362c244738d269f032a6456f8ab7183e2aa4333852706720da40658f0b0a86150433b8a5d023a044c25488511ad138ce3ae88ad164623743c84dab9b021df2591c405112e139433f85570aa6143c3c3850d0f0610cc92d8dab1c5e206c7178e091c8a29848e88a890cc63a1c5c9901f061a270c7f784a9210a074459186be9b57382492d8a4315322b7c5398f4515523c8c33186311a4e0c34223844501a608442548d87039636ac32a424f95b629cc55b9221150d04f65498a6d1c662a02086cdd500ba093c09e810d238a13943ae87830f0a185c7c088e3245549be41287291df63184459802f05c217240d9890912de118c5848def14c948ae3c2878309ca49bc30b875d0cee48aa95ec395025a0e727c0ca9915c229cc55b841306720eec33383691f02491a937d26f254b19ac952526fa4de3bec5b592a98a4e4a7e54584491535) (ReplayFast.packedGroup 6 0xa248844bed9bbe22964598825106b2a8c5f28a808a2f187478689cf25fa00521bcd2531cd9081e3ae87531111064e103819300ba08041bc8c331a22145c41a88a517da41c43538085010e0fcc3dc88c3108d22962728fc90b4e43b46888b4b10be4bca41acc330a2e080402e820706f23444272883510ee2fb4456907125e520d628b820706f2064c4e788352252230c3da4835840e30cc28b820100ba0de468884e50b4e1a748c183fd06a24bca28bc20100ba081c1bc8d110dc6064c452851724fe169c83886a707e61ee44088835261d145e452820100ba081c1bc8d111866064c28b4d11996e1a747d24517880a145c43e888517da41c401a8033134626ac1ce821d1967271c4ed4bed910a1a74688451789ca3f2421d8f211f921a743718bed08060a5c3d8851722a64252452c3790dc6081c0c9805d04022444452927f00ce01a42d390711e1a00d40198085010e32cc43e8885073a276c6d086f7139536865f288e313b932ce8e2925122d924461a78910914b30cc1bc820700ba08042728df50e3e22141fd83fd1b421ecc0b688a5196626aa6facc3306f2081c02e820109ca37d4790c85f0a2d37d637184e51e421a741fe83510a2d30ce1bc82070326017410087530ec2273c6fa8785217a3f242d386f716973f2434e8fa5139e1b8c1f7840305220a5c03581971fd62d2c84a43ef86a20fbc0428c32a17b467c37b8fd38dc644a434e90d707f937d63b087530eba0de4103819300ba08046fa8fd30f0642f48cfc34f05322cf410650bd8dee1b8c79085a70d3a498c1fe83ff06a20d24148806b239a4c2a7e9c2071bea064c3a989cf0eba0de4371805d04021bdc894869d07fa3e9444092129beb1d4c3ae8379040e064c02e82011bea1e0c37b8fc90b4e1a749318fa50dc63f4c5f6c35107de272c5f687b69fa73f2434e8403052201ac0cb82129f931a9c1f987ba9beb1d4c3ae8379040e064c02e82010f22143487689cf0dee44a434e8df51f4b0d3c9894df58dc6484c4408403052201ac21588e496970714064485f8e020d440b689c121290de6103819300ba08042728b3b0d421a8c77e919f0b4e160c0b5829106f2217c93f8b4b07f60d3c04292e496970a440b58b3b16960b246fa91db0e763c2a6fac16b1fa64b9242fc379040e01740c98efd05221a8c0b586a10b060804272878d1bea0fec5e8924f10be0b3a6facb3b16960b2428b873b1ac637d40094517935634644d14379840e467c02e81931dfa0a4459d82010eba1d4c3b087b71022145c3c287871f4a0fec167834f06920bfc19189d31362276c57389dd083a199c293877f1a3a0de42504fa584a61a842c186a302d63bf414887b71d2620441528b3b080a2d2c5eb92db23b6009c4d8889313b6199c29389c71a3a1de407c88e68a2f017410381931dfa0a443a987b70ec21a842c18517059e217c177884711b60cc228bc20700ba064c35085830d4605ac77e82910ea61edc74987610eba467c1528b3b169610a45eb826d13ba274c28b8783117a476a28bc08512ea009c3a987b710221cfc3c98791109620d44e58fa508a2302457e88b30366168c3f089a11d6634ca103c51711ba081a4d7d21d22d222cc8d69304840f064c02e82071cc23c34910834f040226bc1fd82930dea004a4d7c517135e49fc034805d0326081c73086a702ca477a4d7d1cf217a081c8b491a50dc613948db42078a2e473c02e9221069e42f48b481930402139494a86a10d463f242ab85530f1210ec0b58165051a0fec202842f059210a48d2871d03ca26bc8db91a3046609b443b887d040d46de8b49305237647728d1d169234a46dc458877a840f22243238207257926be8d891a31bba26ba28bd0bd239e017491081930402139495f8516a48b09141ca826b0419473e46b805d0326488485e82010dee145a8cdc8932545145e1a784e50a2e3f2285ed0bd11ba1d743a98761244242f43c2919b0f0601740c9834f111208048e78e611e1a0d3c44a86f52601473e1a78fc9051a09b41fd823308522db48e78c611562149c3338c1310da1df28e7ce0916da318451b8a0315b22ac455185271de622c43bf519b80ba064c37b834f0d423f24698828d011a473a85ec05d0eba064c3a99221069e22243b08201217a466c456842f1f921bd437c93011129466e3ae8753069e22243b092450f0e2d347e48e611e1a466c37a91fea33743d444a4fc98d421a8c2d3816500d52d361a7828d04da0fec11990f508522d348cd8ca91f912d365738b4d07ea22d45cb926b9502113c5514b4d9486283c56d8ae1169a2e5a922c34f0f22143492286e31cc21a9c0b2806b051a0fec21492b524d549161a786a302ca01ac920c28d07f610a447250bd80ba064c9108201217a1bdc35050bda17a05943ae8753069e222444981e70ec21cfc27285a71a6201ac04685bb054a0a3413691cf07f608cc1298787080a10a493192f915ce30f419b89c706d200ac1bd8221019606bc49e86470cbe3b14699844b05ca2e5c55152218326017492286e31cc241c44d986f718da272a90dc033006a0e7c1d3839313b5484e86b8888a33f064c02e86a11dfa169c2179182a1df1b8c8938f3117ca317a86bc3511fd7007465489ca9e4341c498887b4935f2b3c5368a81043a271a34dd21b07f5145e14683fb080a10bc965426d851a)) (q (ReplayFast.packedGroup 6 0x16ce34a824f16da08cc2d946959c1214642a485b3046631846fa88b10bf116ce1ca839d07a604d4098822c8a93382428c88a5116217e48728ab115022a8c3b98b088a3721f443a887f11021db43518165041e27e425883fb0882382492b85191486283c56d925314e62adc5708f45155246a43948b711b36259c6098afd0a4e3dcc0d387d1164114669198b6b146e280c7798ad889630b2421f43f191c60fc221dc9db13460ebc8c543f18f0649cc02e87850f061b14364806b09621aac1f885190a3a14bc2988349003602346f0824b0876378428c8371073a03b428d90631585146e44d87cf113e2dac41288b30de2418c5338a2b1ade456c6f943f189621aac44f8de1080a14641a4843b07e114666f0824f104a43921f8c3f11fea0fec0b6869702d60af428c873509c514661fd828d05120bac4d980871362268c64287290a4e313c798443b888210ea28bc2c907fd144e39a8737006512c6355887d10ea22043b689f905920fec22092430882378421dcb6b18122aa20c9c61d002a05ac354405d83261b1c3ae81930d56139402e84b111b6144a02ec1930b661d7402e85190c3a219c364843b0d52006428d85590aae42b435584e50962421c0b7808b0a2e374c8944517a2d2145c3c6928711ca2fd48d944b1832616cc3ae805d0d9201ac21d90ad0d5613948dc91690962238c3ae81930d562eba175c2eb049501760c986c700b908066f58e9c80bb08043ae81930d56017446d84e50a250176100805d09ae187443386a90032064c0c8816f0112022c2d9806b0eba140c00d87610ea61aac27285490f2244a41518a251c662e446ea8323230d152610081930eba1aac272851791c6144e90c8a2487e3221c34a8ff48403080436381928637241402b8957134e261c7f887e50ada1e92100c2010eba064c35584e511b626ba100c1930d8e1d7443381930b661aac10084e5063601ac0b2819b13aa0ff4443834f06a21aa48da85850b060a5c041851286370c6c3a98867032608041f885490aa6140c1f788410a2e178c34986971bbd145e10081930ea60c6c1f8850307de01943ae876110ce16cc35584e519ae289443282070a2605ac28b80828a27004c46543f18eba064c2d9831b0ea6219c355820109ca498c28991b90c3a21046ef816b07e2219451243f189aa01941f880150e22178a432c89f1136378420e928a86371d843ae8867032616cc3c192630a26187426a86a9032205ac035831b085e219442e8de722110c6e3ae87530f06498c0c985b310ce144c30e86a9032201ac8dc87610d561394512831b102221a45ec8e87155521a67438abc8bf32e5c8d0431b832616cc433861d0d520644035816b09aa1aac18d85f9002a0a248c345f98bf20e3a18dc86906364a0a7e4c2c505f939be420852f0bc6449c00983f513622f644d943efa3720a4434b85830a2e3fd41f783fe9bcf0a249414de198122a8a6efc6a90a2e3fd41a891b4864f0c9c87882ce9b4343c41ff4c9b94ce2af47c48aba97ff2a2c64d8a8c85d70bc41754baf89ca26be5128c091ba9219e38281928ebb1b0c0c94517869e0a342014507a3b2495227fc6f50df200521f8c7610a0e081e87883f100d5064e0c984d70c3a081c350438b878e4bc45ff4385a52e3774949422d90ca1c72103c19309b2135c30e8019045a081c3538f0d0a2e27444568b030eba1bdc2728f0d0d4e47dc1c284e5257d0e1637188d1135d0de62d1889c840f1bdc1034321962e0d1c60d42a1975e2a42103c19309ae1874353822d09b2145c78686e30402139410382a1064246248fe8ddf113a22dc6a08dd7252d0c8600c8de10316274437184e506420de48f743218dc61bd400a831d097e0f1c6f342a18402064c11684d709b2145c95082078036006426b861d0d4e378403282a103163c344e88503040e0c821bcce2f18f612f2190c8410f221bd400a83210dc6493493a4321863a12fc13282fc840f142400d801909ae18743538de100ca0a840c58f0d13a21bd400a82070dc6493491a42078f0a0c8425f885d05fa09341c58385040d08b60c984d70c3a1a9c0b2822d10ce3c3410083790dfe0054468878b0f1a13fc035842f062e230c6d04e57843a299a1bcc19309ae18743538165045a219c26c85170dc613941bc92b897db2c0c28290ea86f3064c26b84d90a2e2fb427f85050dc637d4636837897db064c26b861d0d4e0594116886709b2145c37184e500d610bc581851b135f1e244d748678eba141c87588ac845b1bdc11642eb85d60b3a41ac8b7106a31ec2a843f18512395a116c22d0326135c26c85170dc61394963819309ae136428b822d1082187435381651e1a080428185070f221bd40358015062e368414482fd07e2091c44a8206845b064c26b84d90a2e1874786822d0d4d0e465508be514fd08b60b28201045a0fc41f9839109ca377c433885d04022fb487884ff0a0a39ba5f6cddf0dc646dc5f686f5002a3c8612382fc8723219c42e86e30c3a006c00c84e50a0614243c282070dea005407582fd046609341c58391222646cc9238c611be9344655789e5157508b6688886710ba0804272822d0f121bd400a8da100d614146ef8e6f8dc639b66368df595622af49008c9a9b430a2473782ce9867085c3a6422d9a22006c3c7822d09fe30ca688c7610a0e30ce37a806b002a) (ReplayFast.packedGroup 6 0x1ccc127805d15f6332c30e861f22ae160c34f8a3505323e943db91f9108d28d630e861f22ae1a7c2c1888710fe083c0428033003a211c40d87b7116a27e42208c6907fa28d47b04ccb80ba093c0058afb0e662f2c6f29157199615f42c18299044e1edc77e806b108e47e44ea4de586a205b457c8b3b0d523c4c8fc857d0b0601ac79a8010999701745e58087010a211c6fa4afb8e661db443c887b18822bec56e881b116a110457c89d31797161427187b50bbe44a257dc87b188221e45e58afa988332dc14c820d0b061edc17c8846979721ec43c816d15f22cec354844123f21aac2c188b5002230242388f6a95f72bec2c19019010d2bee89485850106379c8ed400b849e002c57083d5040f2b6c56f88130e5248945218c031afa41cc6f2879f0312165448289571fe22c6a005c24f040e1e1c005875d110a0fd42d78d0115f116be39b87351881002e12783f50eba34041038787049e0174005887b0eda08a444385af10cb2db435145af86a20d3c443816500d62f2c62044b18c3a099635186a102ca15e4035400b840e1e1c12782650016083c112875f0b5e100c1fd816d02ca1014258806b10ca1874665919090cb3cac65945af853a48244448af90b5e1a8c35485a91f6916be14e920910c9002e13282070f0e093c1fa884100ba1db443c800b02ca05ac0358e0115f608341198243002615d435085af0bc614743bf4afb82ca01ac0b58293002615d457d4e0182ca01ac57c886507f610147008ad915ba274c2bc84e30a3a32e2700cc41199715e4665486582ca01ac14e8bcb01091e8656c8cb915b909961038787049e01741148b4d1fea1db40b6816b10ea21e444787a1080a10a47008265006a46441fa8865048e48f42bf8ccb99961a82700c3f52322219463483950796041a432c8b50aa235f493547a190f221d47fa816b02da0fec13d8289057646443d08c691c0200cc2bf86a10d5648346c188648f4305ac0b683f5116621e477f880907ea22d40d98f571f061e84501920113662a0426080151a361dbc2dd857f12261a8483488ee8f431f0c60187a11fc71aac2b386a09eaf28ec5598ad7003a2a0c3948c611df6130484e852515ed3bfe1fa88b50aa249ac39487c30f3d081e12783f5096a081c44285130eba2be60b68b3b1fea2db2289c7370e6a221443e871f0a2600d44d1839d194a3bfa103c24f040e1d7637192b4840f093c25a805d040e05ac005876d13f2145c1a78402801721ec7fa800a896b0fd46804207840e017412787910eba08ac1a789f907f6100c0c784b100d608ac0fd89f90f22210457c8013096a0bf257cc05d1ead1d764fc83f510820b0c1648227049b34041fd888706a20d2412682fd07e20054767875d1e610fc657c8086840f093c02e876d10f61e441fa805d1a02081c005816500d60fc40f38f57002647fc98088b305a208cc70388b503661bbc3bf8c610ef600bc51b8a6d150221bc80289129eaf17cc2ba8b6d0b710fc61fa8d01001621e47ab83f0801721ec00583fc9eaf05b40b2808500d62f2e2bc8afb96da1a821f8c87b07e20a745e542078f220174034806515f6081c4724afb90f60fd46808ff502da49041f8c87b10ea092c1f880151f323b3c4d9839d0e52329479843f195f6021a127c05d0f0a093c399877319ae0fc489386f90e661dcc66b912702d63d5c7d285170eda21e443d902f0d460ff47fa819b22d93d5e220848123e9145e4fc851704550fc61f8824f0f0a01743998cd71eae27e414c876d049621d443d86f90ee6335c7ab8299052200547cc8b8d10223d343da916d08821a741fe839d085643ba7abcd790f6d3cd60e181990191374e3028ce087e3093c3998cd70ee61e0c3c2805d1ba60fc443c887b1c6605ac3518b6d05223fd4736cc8d0f6d38ce00980150022199c4d843f18e660fc43b64dd38e660fc43b6887510f221ec4478dd3033e05ac35186a90d5616147198a3f14e22ad45608a250a4e31943029063165e139c0658c7501da3604064877f13a6428c4088e7c9c671aac0b5887b113e1014200829116d9374e5fb8013002a3e6400889a31362149c6e988111beb1edc6f3c2911bbf2db477e4dd3916a1dfc2208239073a276a1f8c9f9162a1edc3dd8811116a11046e983f102d63756443840287e327e41f88dd393f2004c008822b134626c429382c90efe0fec11c8d6f86923f8a66bc83920ad2f3e8fc8bce96db1b1493d48cba3f2232a4d7d0130455232e41c8f488ee7160c79a43f182d6145c851424f8ee61e0c55b878514e62b6c52183f10dc601744d7888f049e2db446585271ab608cc0768f631e7e304c41386111b02068c07a81af14ba46a45d7c46d228926be37191f11e8a304a3b9c3f10dc61e0c3c28e6d111e01743718e6d0ee6232e30b865f10d31b0c3214773916622dc4008825146e2ac45368f3f0a4e356c3b98c1290cf108c7ab4773835e21b43088daa862734cc4ad831287e30fc4447861700ba1b0c5c486430c9619dc782475d9a2a26ca0fcc211067608d40fc46958afe021a28cce090a310fc647183f08a9349bc5b5451b866e329a1f8c3f10f061e1402e851b0a9116ce631889c8a931a5422085b30692152412746959c12146492b8a43141e2b6c9298a7316da2adc5708f45155246a4764872916e208dc57e8e171826069c6998c631205))) (q (q (ReplayFast.packedGroup 6 0x1b8c3c38a352322463460b8ca316ce1aac3df820f0eda220c2d78c1d216534065ce83f52536104c58091e115012d0e1d38a788a930e9c53d413da4ba04f41b88e45097a38bc3e183f5143e29843948853116649640d98d7d1806456c2cd8df2835b039c2a481ad15c22a643c18ab70f0a29cc5078a430fce1ccc51a833908260eec5a1876d111e2b0c33683691cf6034c7a288731c2e392a5a1ca7307762d0a5c1c1630d45299648c898f170512de68283de835b039c2a487e70e661dcc3c18785109628d468084b706e21ccc33f81ad13c6285c5388a650826305c19c8eb3082220443db827b19b20f944588ee702fa356c49681a88823149c45a8b090efe116c22e872d207106b63998d97102220bc41887b704f627e43b6888f1bde22dc19c83bb081e33641ef83e7141628fc55a8ac1082206b429386671ee62c82700c0ed20c537d6101811899b3104c19c83de896f1ccc33f84b710221edc13d89f90eda223c25b8e07105e37d44f18a1714e2297c533841308b23c9c66c4df59c0e34d46f783df08263c02680c73313d6287c54b8a8b14c20eec29386671d6637d41b88e01102220c43db87b513f216143b6887510f6223c54691d120c6404432a8919121222c44c789291de62a24680837101fa292c0518d4325622672700c3bb1d66199c2938b091a3a22d4459877f10de1cac0d882371b0201ec052897106d210742314df59d66149c1dd8a1f13d634d453a8b351b92313c22f8de7922636863969004896f12dc45a4d0180762e0e2a185450b3217c245dc6f111752d360d98d80969729b48de8a64946b1d6402e454981ce1e143c1867f0a92290c54c8ae115b629cc19c841307760da45b78c171946396c313875d92161d462d18ed28a931d4451f8a9715b249b441283710a911d4609e83710cfe10cc60b8ca30b461d4450b8a6d104a152667785488ea3104c6f78e5b07762dac45a88b7175a242c51b8a03213504f6806813d104a2dac25bcb011bde297a25ad0f116a5039e00580e71bee1fcc3f88b8302ca23948788b6d049a1b8c25a87ad0b0616146d0840120761104237834f1e9912d683886a7110e187420083fd05322d2a126cefd0d4a221c3d68400840f22dc459881b0aa1039e005875901ce37d43a88b830f0e09341a4846d096a20342db85ab0f7e0f54103907108da0d2435286a102d621fc30e8f71242a12dc1198b3d080a22748e344b7873a0e541e48f80896b10a416083fa849b21043df91c9096a0fd4126880d0b1e16ac2db84b70eba1a8225bd1d7110e0fd47038a35113a10140c483fb04f6108c6028a37140629b454089070ede329419b9004849b01a421482c705820fec1268da081cf37d45c1800b0ea21e44073846d1a0249d440685ab0b6e16c43ae83491c021a8443f861d248a0782103c75d1bcd039e5c180e70dc649241ea875d040d039e5c187911082002c3ad80e7101a16ac2db85b120e21a94350816b0c3a14bc2f184b681cf37d4214800b0582093c03287570eb22d3430b86c30c96190c33b80e6969b2e0c3c88df500161efc4048b4d147e2b8456c8a8515ba0fd419b885311662df45b785bf0366438458d4b4d80160b046fa8b830eb61d443df83d5040e1e444048429049e0a94129849907ea4be445a8441169a0fd445a846108be227444d8f5703121adc7c18b1d10a9380683883490d4a1a840b5887f0c3a0fe49668e6e9a030b041668d009beb2e0c4724de7840e2b82680c34907f612d493a4c3987ea22d2126c16b069e09325c1c86100152d4e1a4912c946b226c9364a218d9e10d245ccafd15511a560b2843e87df425459d431b8d2a485a132c5271569002e02e800b11160994399876d0636332c1f786d11dee10c4035857d20e2455a1f7c73305923c4c1f78ef686371ccc3c2885d1441099661c82650a260c6c39b82650e6a272c0b6888510fa30e4005888b0d8e22b459d88e1085e1bd437c91c9146a2d4a18dc26518720c6c289c78724e90c6e132800b00ba222c3b68adb18722b7c40987290f2229cc58d87790a5614a41dd820f1486222c44b83d50e7e19fc3638f6f115a2b0c4708405086210bc554836f00d60c3406d858f10aa1f1c18d42658a26099461c800b0d8e1e1c1fa8de70b5d144e1328c39001601743c887370e6a221443e83f511161b1c45688e1086210bc03585fb0b72144c371869d15f622e42208b528a27220c59d86a307da144a1f4c48108fe004a132c00b00ba222c3b6820f18720fd468082250452098413586d1115a2384202843100d609946fa844107da0fa45c18b3b1cee1a8c042803310fe43ca6faccb31bcf2e3459d4cb3810e020c042923d1965099630e82650af21c2c7e14d0180160174445876d18720fd4420879113f2379c11381fb0da222b44708431066601ac2fd85b90aea34042f34de791161db411582c91bcb1b1c4564c3991ba002a5a9c4032046321257dce0918da49ac93e4a3588fe449a2f3c34f08060bf40b58012849f0d4461c400b80ba093c005873316a628d466589cb0c3e37942f38afb23f2071c8934ccb8c3a2f2a5a9c733069e32dc14c8c410afa160c3db822700d6211c0b291f91f492d2e2209276946b002c399824f146a179c89486910b0a2bec8fc81c7212a004c5a9801c95f7179c89485850d3a1a64348857d1f4a2d2c7e94a358016) (ReplayFast.packedGroup 6 0x14640998a3f15a62b649498aa714e231b49058c611df641e41ea845118d639fc2e4843d99761d343e58945129e130c7f8856d16a104ce00585191c1204cc51b8a03159e2a8c5368de1013e114c7f08741083a08741b78187163e3acc57941338266002c3c788251df622cc28e86e307090fde6088fe316a90e1630b8b890bfe19d4361822d10c206dc0c5805d03ca157409b86448267002c7048a51104a04cc67784131542399c531413380163824528867f087a1464099833506922dbc1fb83850c4a2a32099c00b1c12294433f843d0a3211048b4878f0bfe144c2668c611df608cc28e8395073a0f4c099901c8a270dc443f851294a345a45678aa314da2af46f091bb083a087447cc62b06dd144e4128c611df622cc17086e30366193c43981f30a261aac350856716aa28cc19e8d868a27226c44f8c110f9e28cc6f944cd90c2017221ec51922d246c457d8deb24d649b48dd809f18e622c43e48c611df6304462884c30b3e0ad40f48b550f3e172447c827e835b0eec682413da26629443398aaa81cf2a2c3368a8c81a32a546778aa48017039c47081ad01ce222c51a8aa901a21ccc3f7800b0eda33a454c40d1835a03443c3813d24e903460d68aa9027a2b7c539830d07821e4429a8adb0e52204c5078a4301ce3fbc42a8cb9163616742de87bf0f8e002c21e8a99080a386419c8ea71ede13341b484470bde034456141ad946a039c28987ef11161ccc3b6820f027a332c0d68b3504a61e1c112822904d6431c368857d1dee474c0358405031e431c2c18c1d10223dac3db829b011230a471b4c1d916622d437184410d46187c6594b35946a039c28987ef11161ccc3b6813d035a1e44470820f0fde1ccc21e840505923dbc70489f9045638bc92d87b70f76079c4088583108e0b447c18e4515120dbc3cb89c301a6361c3bc496f951a1b4e6778a9c8a27039c4708513035a04f461c92910e521e1c94f83f51611144e09e81ad01ce1e4429a88e107ea12f471788b31f0630e472281b322ca0b844f58a6115121ca43bc830d1fde172442a859d1a663e1a21ec88b1bc906b6073800b171e10c43698165027a1fbc1fa88b318721b8c2208d850d4504f646e80e7827a25bc3c3851315c2039c54c81ad15be283c5218a3524960ce43998f5f1946305c3df87d90d5630746658e9b087a204440f881d0f6e09ec7448cd9035605f4590443d956e149c333843d1ec6347411986e301da2cd260ec3c7079636a44479230966b0e4c1cc844110fe3a548c7496f827a039c0d6879114e62b8454c8adf141e290c19c83bb08260da47b7925b01b6034c44e8c170fb2189c79b8ec08a2706b409e8adf15c2039c54c8a3512de094c2898733150e0cfc507922d08260da44e38d051ebe305c4478ac301a6189c473887292df039c09e8a99150e0cfc0d68ae115be283c521879114e60ebc59a845708aa3d7c4b7881d1a66105c7b78ac317971ae435b890292df08e41d78a99067e0dfc59a845508ae290c3b786150efd141e0788d8687170404019413d81ce06b409e838b0f0e497472287870a0e38bc3998a35143e206c45986e320e622d422081b312de21d443c887b111e1d5c5e5925b0cc630741ca839d01da35a4669857d0b06335435586b925323e6416886b71fb533566438c8b0792292a669d12909221aa404586c91f89307608c8df5049233524b7ce2f103629841dd88b5143e27ac28383711d663dbc92d896f0f7e227444d88550d6e0c0c6f9496fa0e61ccc3b6820f13f2366c3db87bb0b06211c1688af312122c7c4b787d915fa118a283ce2f1a6a381c7228a6114ea206c11c88b31a6e0dfa1c5c13d0e6606b40738a350f220e2c6698ce5111e1d5c665887b10f221d43c88c1d088231a40768d011162206c2834d0184a60dc46808c1d088222cc3718c170d561a844e786a30afa4b649514ce581ce06b409e87910716334c1b882530e6628d460e84411a02339443f88870c3a187c63480331b2f08943b687bf194534065058a3f156a340456e4c1d86723072672ca3501ce06b409e87910716334c399844119ca3bc41e383390826328c60b8d050f7e1aac1de8ccb0eda083c112826106da32cc1c980cb020203b432592a5191e2942672c4410e661b8c5e584131946305c68287bf0d560e7c3b686a10d46083c11282290afa33946594d0599462d9c3df8b3e99a7094c5458a951036287c4f58371116a22cc0d9852716121bbc3bf872d05c240e25e5ccad19a62f2a1c5c1ad0f22094c09e873301ce34d41c58c1d08b2279c50d8a8314f23406654881b0dde1042672c16300d5307645a8e6313a3104c65187bf096d0e2e07381ad15162a5453a881b116a0786333852719ca347209ec0e7035a04f43c38d01173a0e2c0f0887510f221ec1cf83f5116a11048c892b518d20e5460b86e3048e43d435586a10d4606f405f8bf70afe486a0f0c0e7035a210409e87871a022e741c5839f0f0e0fd451a88b5088211248c892b5231a0ce42098c1719461b8c35587bf13a2220c30e876d044a07824e8c787146a1a84351814907ca09ec4e8876d0b5e02fc85949d1841e08941308269001e0bf40de80bf247a15fc659438b8f0e0fd445986e3116a33bc2208c1d10ea21e443d8c692322463460b86ab0d46421c05f81bd13a2062c1c54c1d87ea22d42208cef1166)) (q (ReplayFast.packedGroup 6 0x4742736c7390b0a27f269fca8b17222a6a193c6e3001604ac3c483270f7e1fb45f3813302ca34fc4ee8ad29a7f1efc44d889d0d56101412649dd956a34fc56043278016277409586e300ba0c9a60cc57d196d0c9e5698ed10c520c9c5b6806b16763bf40b28e6d13550c9e76882911e6a0c9c3558b3b0d462b944d5816b1dfd0c9e604889f15421014193824f044626aa4eec12b1832185c31186e31da21e2433f86c317122b9459d8efd02d60a9477f89b112ea274c47189dd1e6f1c8457e83b718121f74769809111622c2279ac88711061edc3dd88110d3e22d4793c44108052be61a88af920660042768c7390b0a1dcc66b81929cdb220c7364c1980ba18a4371812b0f121c8460c8b6d00d632b459d8efd02ca220c3018e371cda26c44ba89d313c219b47f08519013e2e8c6694e6d853239b47d24c198e4218a4371825310960a441928b151da2306459d8e510e76088c1a78e7d041a20448274eff8e76335c0094c1985222c543558c189da343c47688808983330641528253141628fc55a8ac1154e19b45b184f51da20edc10b862d080a21c472983db1cf20b7c47d89031dc700f42ce8546983330646048a9c98333064768c2cf049e083c1118b63136118a62fe86289ca3009c4ba89d313ba27841db8e509ac71cec1a78d6299cb0d4457c4c279de61a762288ce482b720bc295877882671b3c882412b90c204cc0ad805d0c2e002c3c785ff0cea1b0c1c2886915ca191437c887710f635e430b903d25621ed42ae85850d3a01140958c269d4f0dcc4394e9b812a025c25343858c2e19d43618b89045a2b94656886110ba238c0c581b700ba0e140f292b10c8a038401b415b91ba056a744c0111d9d39de2de877897b739bc6ce918082b7056c00581330f1e2f6c55d8ad314d6212c2ff821b1da227fc519879309320f045ee88b3152220bc4188ec9116e0e44220845306922bcc6998969126639bc202889d113e1adc3f0821901020dbc06c81d097b7056c5ed8a7114ce1c847448a1713c622cc41788311ced3a265338a1713c622cc417883100c6399c45b4d85900238ac45b4bdb801604cc3c7815b1b0a2f6c69b8deb0e4238dc4008e779a0222da737c3fd07f605944b34bdb97ba37ac3908e370bfe086c5ed8ac1151a146477188b3100222dc5f288110882114c53d8af306922c7c0bb8be700d639f47fa829102da2c544f04bdb8e4238dc3c9884b1cde3b8c5ed4e6f909637ac3908e370f26200445b8bdb1ccf1464672415b91ba056a731c5991619395e2d18e8684371fac02e862882b7056c10d8a7114ce395c04f8519142e278c0318b509caf238c5314e51813e146476480631bca241458f8bad12be2bcc18881a7094d280639c8a008437002c3c7815b043604ca6f5c2371062409a512cac109ee289466ac5a30e912d466f28cd492cf0a4403546298fd615f436285b881231084048889e8a331f743148b0c84371c8471b87931096361428c8ac120f20eec5a88e7f12ce1d3441785a109de1bc410d45198e4238dc6f585189c6f00bc016877c9bd73b8c6f28bad0e42307404f8cd29bcb1c8460e809f1162409c3bc802d0b92334a6c2c3bb1ef1146604f87210a6a27dc72b8a2b07761d043a6851911623bcc69bc8e31539056e00581330f1e29ac46e815a966b1b4477e48f98afa16e2463cabb13fe28cc3318cd30d6e231c1c3c5a11135056e5698abb070e32cc396872b10de21b41dd89ff146614d433f8b35116237bc0d98eb311f208dc16b8f3b0efe096410c865302b623ec481803f0d6e322a0adc92b162e056c7df4b35877627fc5198ef31da123e6396872b10de37bc0d9807b122625c480288ef20d6118a1c3cabb077627fc51987930cfe2cd445a8bad10621bc433186051836244c48c833b067a261c69b88ef00aa108c10c838711f2227a69bc6630de2334c02986b71d592cd6458877b0ef208dc2948b3490d3185c33a886899571394655805c9a0332443318c1b0c0a06bc057865506ea01ec6c38971068a118a672cec9204133565d68cd38de2198c5798b1f18771ae461d4cb38d72198c61dd081113d307627b87dd0e912bee6778a908b8b17142624959904a409c77d8b6b1876172422881b300f6252c120864f12b110f66398ddd1822314477d809f16d60ad42cf81891fb504ce0059169109604cc44b843d146e280c5678a6d1cfe08741dd87bf00ba2bec55e8bdb11be2a8a5edc21d07761d342778e7f0b42259c5a8882f0436114c5ed421b877634cc4d087e300a2436c19e821a97b7318c3f189a1134e34cc48289bb20fd2d4610e83bb0e9a13bc4b38b359ea61de43bd88b3116a17240d98cbb1b023a947284afb8d9a22348558b0301962f6a21ec13311be10f2266c8b31df617246308c6b18962dac0d982e11fb601ec5798e7b01b625c400f84631d4a327221ec8250266002c3c788b30dc610f430b86cd111a1a8c430805d0c8642ac33c8f04887b31845b5882511663bec70491690cfe133417081b30b9200b4635843d142e298c5338d3300f6113c62589031296036c00f8240887b31ac17085c91ef237bc73f821d087913368b484cc8267238c0994a5192fa13e228cc8b30ef222d465d84c312f213e2289c46d07f513364128a3314d62aec60d86050cc622cc19e8ba30de2318477d85291b0104ce00591690cfe) (ReplayFast.packedGroup 6 0x272c14c834f122210040df816517ce1dca72cce59155138467088ae09cb31aac6048ae09ca30d3c2004e119bd2226a702c87b20da05946dac2f307f9361614483fa9a23181453d4c7d841e0dba625c27b0f49301e5f388391c092d4672c887293bb093c4e94681928a253c1a9cff1187d04ae47e8f348163237405840c5880e0edc25040b18016212c0958789018a02c49398353237d18a6308887286a745a412983531002199c2938d5b01da00ac28c832708b2027c77d8bc5116e3cfc5a28233088206bc5408393001e01ec579839f1546257c58f8de1083a060c24f435398da2ac2193c7df0e960ad444e411b86961a02058c0c5001604ac3c4884b01622abc4ff8a330cce149c6ad8f63116e20046098f3f106206bc532886d10e2184448489130efa23bc4948b4503d23b34089811b06d502c605880c5116e18a4193812b0cce0d4c471929286a7188c3c98253109619fc3908e3708b2238c28c8801116622dc172809d1fc2301c544421b835e356a058c629064e0314005812b0f12185c36189dd04360d4c51f8a0b0d86212c45988b710022044418844107b6197c33b88e314b62a9c2938d5b077a114c32a8a650162244c79f8113003e23ba1a9c7890c2e1b0c4ee821b116622dc408844107b6197c33b88e3116622dc17288110e42200428c84591fc20d4a22cc0990126149c2a243539c6e1104361861715ca086c3118253109619fc22c83491cde101444e889f0f7e3b4c0bb806b18fa0a447fa83530f6e21f49514459a5f611645268a770a4e35624eec05d1e9e40045f34629818a04ac3c48ab50c522a2c51389f30f26200404e462982560c9c0628789156a1c8410d851919563f8431449a5a1e239ba314c6c3156a289c4f9862304a6212c33f8801116622dc408883108820f6c33b8a4f077a3b6422cc41d16a10f6e30b86430c8a21dc43d90df17d643c477c4327818a002c095878904a6212c1938d110f261c841ed8a0b156a2b044ee8a97134a2d8a1edc79307b6200422c89f714562a3404ec3390826146460b809d116e3b9c7158945030e05f41b6821705011166390866d09ea2d8c28c8c011d8a38dc22c43db93e6289c5458aab0a3202746598d84864f1e2468887930f12094c4258721064e282c51f8ab51582277433684f516c6087c10b83db0b461f8c4d089a71ca63bfa193c7210f12094c425867f0436146404f8801116e0c9c71b86291456202454e8fe1180f10741db8b519812114c76989d180f6060c8a046298a321c8433684f516c630047628459856e32cc10b89031ca621cc1fbc35f0c610c9e5558441144e27cc28c8fe11966399c4818a9b1a6643c42308e6f069229e210dc5fd04350316005812b0f12094c33f80c522d20c9c51989ff18562abc5678ad318c23bec5b582e10b9232ec29081b3122625144a78b73187e07c412084591fe21f44155889c864f0314005916902561e24129867f064e282c51f8ad9156a482c6308efb16d60b842e48cbb0a4206cc4898945129e2dcc61f81f1048211647f887cd05521d2a193c327018a0fdc09544118b561a821fbc7890cfe0fdc5588fe1146e188c20843f78c2e1b8c41283f688233cdc4718aa2864f0314005812b0f1246fc062800b22d204ac3c48411141628fc56c8ab5158227746308efb16d62d8c27a8c4b0cda1f341934411882218a43e48c01144e10f2314cc1d146e280c558809f16c6300415b8b5088232af4515843c864f0b840f48fdb19763a9480f40c590c20c9c371800b018a3b4431484110c2e1b3c6038a2088230c9c005862915222b4c0958789155e27fc519825315760ce4377860510e61c7c4e888b108b21042603c6a10afa01ac0af81630ee626aa314c0c500ba0c9c3c986e302561e24129884b170618a45058ab515822a5c3908b6313ba269615b89a497073b4430b86cf14421a842be806b1086057c0b190ab0ee621dc4d8920f0e42301c3db4629864e031409587891da20174371862916da01ac5c181770dc636d4728877302be1a8c3018e109b6b2a344f58a1f133a3f8428c809f0ee6240c6f2819f175a34ca3b9c73b0ee636d40094effa03e2412768c01b0e7244825c1c61f170539464f08027136225d427a87210a32027c377874d161a0adc6694db590724ac2062c3270dc6002c0628ad3152228cc15287931096357c55d8c17194632cc35b8e90818b0c9c371800b1abe031263ec7390b0a138c63e8d4e9abf185c03280690d862e24656835302de438c6da91a70516432c43b87b6818b0c9c09580c5054a1e4c3c482531096282c55a8ac1152e1c845b189dd134b0f6c2d18339042e1f8c4398e53134103164d2832702560c9403282a50dc619fc7688e510c3e1a8c5728149210e05a4062928d21c60a2c3db871f10fa3bfc6448d3510e647447a684051abe0f8453d8a1b1bc93d361529143041e1d343a585a10c4a28ac2a492e29dff10e4167826104d60bf41cc839a9ca31b8c65683251096238c12984391dc63942768ccad064a0194643889f080a3b8c8ba861f0d462b9484381690022438c644828b0f6e34d438f8ed09dc7088c14782ce934b0a94193879302561e24129884b0d563bfc1edca0b156a2b04390866d09ea2d8c31682170c1618244778e5307b6269447d86350fc603647714f35807a151a77fc6ab11c6321a768c873182e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2743638043062e17ec2fb871b0e1613845858147027e0f2c8b349f585920b14137428b97062e14005800f0f1619ec5c1828b12b21e34021809d00ba2184876881b180e10dc0ef8197028e04fc1e580ed1aba2a244fa8a74984722dc5d68ba8983322344344c0790361c8416282c91f0635845e4823304de0f2c6ae8a8914ea056c294844f168a344a5c1c28b12b20274005800f0f161c8465588a9096f2a94202886121da2a5425b844906723bc41f088830dc63a524fac44f1a250a2e4ac809d0016003c3c5878d13ea2e0c1458b858f7e22ae005800f0f1619ec3c68043115523e60728f8e9157206c42985e5062f1c8440d8cab11550a2e14581df00ce19ec021805d115a21dc43c887b19962b9494c831711f20f2c40d81159aba045454448f9828a051c7cc80df23260a548ed431780ce381486f8f9915d61252145cb0700ba22b443b887919962b94248857d00d64a6418b82cf04f60a4414590c511f2317a5c1c00b001e1e3404e895913ea1e2c33d8043041e27b4130826b170601941178c2303be051c0c6873b00ca22b43db87bb10ea21e485a85db108e428c8928f0720892e0e1078b07160622b458a887710ea21e443d8491139e433c2be8811108e01ac5e791f9054a088c1ca808515ce34d40518f831aba27ac5468a750e422d8486e874d09de1dbc47749f5912e19fc51d8a07154a1c841db8cab13ea2e0c0338177170a1efc3a58b0d043e301c54a8449080e0ce46778ef1175a0f845d486e302922e2455f4c0783be05dc51d867f02ca067406580e5157e198c27b89cb18c92e16456887710f221ec66589cf096e4a6454a8c41179e48425c1caa5160e22b443b8879092212dc2be8a9500d60a4418b82ce93eb083c4f6826918522d8454a87bf049e22b458a801d20da3b8c60c806a92b31b1c04e43178fee26dc18b90cf0f76176c42348f9880e0ce487b48c7954a2a5425bc449080e0ce425b48618bf623e235ec3f51476281c5528ad712b222ca289c95918d910f69358c3881d727f4099409d801e027456f800b15aa2b843e98721148619fc66780eb13990e162f7885281d7087c44e889b084a0d6c2cf904d1da502de1af874c813b003c005809d15a2206c459809d0016003c3c6878b10c22b4c568881b13fe28cc29a86e3016e295407586170d8619d43518f050c8a01743df889b070a2272075d0730dde28cc55d88c71966322c7bd86b710b22c7c4c58d7e816f2b4c40d88b508820f3433d804303c6051c0a280b70dc603ac30b86c3087a03940358323097e1a8c87881bd234d03ae83986ef0dc603ac46386c91ef61c742f28858870b062442a8853116a0ac47bd859b13e90276007809d0d7a003c04e8add10c2002c3c5878d0dc60e1421e86750d86185c3908cab1ac221a4322823310f62e140c688431e0a0c8c1e681e3008609bc0a289ed0592459c2899086870b003c180809d15ba206c51f8a0b0e42002c3c68253179235842e486050de214a41c283da9397015c27fc9990d7d0f6e45a887305c207cc81c4385a13a2bda04ec861001e002c3c5878d13960e1433a86c30c2e3f645038a3b0e4232ac4598c6d256a22dc400886910222b94220809d152a0f6c7a485fb087a430427f9028887b19d436186170a1617ec43486450e3a45ec5c243858dc619d436186171fb228ec390843d15ae32ac5728cad10d219145c486a110ee21ec0c680b91e0a15f478583cd03c6010c0358145044606f41c249cb90c2003c4e58499013e22dc40083011fb2281c51d87211a01272e00783011fb228ec28c809f13961c8445a83271bc9272e7ec8a0714761c84417832719a5232e14c820c91731cec1064861801e23923b9ca4b149a3e2c52c4691949629345c88a5a870b32b4975902886032afc7ec8ac0801f237400740b1878e11b41c9400f81620c043c48ab715c20e14371800b15aa2794561800f15321a4437a86f9224e1e2455b85270cce1b8c609865b10e203b4644922d08261dcc1b48a5d019619dc88746918162003c54c8ae100162b541c286e306021e2455b89e50cce290c33f8aa9081a227c44e87dd0fbe3b4c609818710e2307c1b4400f860202c41c286f50df2449c18f8789156e199c371800b15aa1c84348846f156e149c5218f6323ce3cfc32d8811046603b417e800f052e2a1c56d882716891a4618080b1070a1bd437c91270f122adc3338ae10dc6002c56a872115521a446558c130c0621c47a28c1f083a2bf463887bf1bd2217643b88ca8603238c005878f01620e1456a872119562b545398aa907822b8434883010c2e19d432280cb19310c0656a8721158647c456a8c1d14e60f045078a432356302431583008d231bd437c91270d561a443648b6d180e38423b9c33908261c845078a43077a21cc62e90db1f9a30dc5b38903042e315a1c2c8e311ba02c40058ad5070a1dcc21c426d869e09b23b9c77310c22b842028c5115b632b459d89cb05321cec42e87b68ee73334570438581622b84554800b15aa1dcc54c849d0f7e37a445c805d070a357c5c148b9801602c456a8ae115522a6424e87df0fba10346288a4315863b2445c89029cb3000c1a281eb07be0f942238158917325fc5618721141e19fc7a2866318362dc41a383450ae22c5c277852909a51dce0588e590ee6002c0588ae11bd222e23b9cb3b195a) (q (ReplayFast.packedGroup 6 0x28944498b39967230b65198ad115222a8478c8a7e96731c8459c4a258016236c1c7828b0d7a233c5128a3315a22a4455090bf1e321aac53f8cad22962cce2448aee944b1c8451286ab195a2ccc577848916732ce484b855896732a5457f8a88966728943558721037e122c35186031fe52bbe8628c5f0f5e1272512c89b113e3f543e9840d15490f6e1ed830e8f5f0044009901b135515668ec8aef150515362be8b32871f0a2c35e878b00161534403805d17120e3c4348089037e21d45fd454d8c2e0a2c35e878b0f1a002c46d86c3171219d4350857d0f5e153456985590e4232ac1c747af8c2e1b0c3508cad17121e9c3d887af00ba0e3c43490a302d221ec111c0830872088c10682631dc5153633a8b890d8615342acc1bf036e233c38e88750aa621a22a6c6750d8615341c7887500ba154c2ac88cf0f7e203c38e8441177a0b1c16581cb04de0e7c65191e4929b1aa4957816913a5153e19184be8a9b48e421a428b8d7a1e34129867f0b760a2c8b491fd0a9e15344088b3915ba2b4c56c85b723122c6c5ab8053144a339c1b884c503e209044a6898696731af43c6828b001615342ed88bd118a236c8b4808d011649a46189217246e220c301888700ca21cc14f92451a69153600586bd0f1617dc46d828b23fa45a459c9269185a125e2fb808b0bc6470491b854d092d2ce656e8ad315b2204c6738cb90ace2ce2618d1fd22d249a43508c2d8ace230644e8d410f3a204c54a849d15491a460218c928b6f2a5c5608c6f1509153e35e828b100e0174045878b071f185c3618b890cea469c322428b8016236c0058583107a1af4045828b0b6e283443e88cf185a1e2c2fb8b470a9a153c296838e8b6f019c2db9236871f0234045848d20be2304220851d0b061c7c441873b160a1aa401b86ab0d921c5484391a7014604fc348877d1c6e31041198c31073e0e62145c6bd185a160c005883d011a022c3c587b50f7221f4441873b0e720a6c4678b050d52021c03284410d561c4484391a70146236c1c7870f0e2a153c09f86911882305c7ea90bf13d6287c5c1828a9883322c5604c31982e3f5485f8a1f05172a3454488a3051530b600586170d862c1260cc48719ca020a603c413218910d621a91a721552f3e39991f917271edc4e4876c81d7160c0754b85957a2a4c6378a808ca30ebc11c833f0ca12cd66188ab49403198c56049cf88b2289a4dac6530ef926060098015135525866088ddd18a21f24639859f080a062415a83fb120609ec4bf879f21321e8a4acc77d06ee21ca48ac89320c924065848aae918f2a8424e8a9090c3064435485831d5e004c8b94773890a358c04246d39946489a35ec8d70015144e30e8a00885b34fc55a409d8192032c5984053903e409c16a8854801f034c4de400b813a2384005805315aa1c840078adf141e290c3c585350f1a094c554842d15b61f04409874b188a409c42982170b32215465c83050b7a17bc4c489151a663b7c120442d80a6002c56a8721001e283c521809d0f1610b43df8b0702ee32ac60c8ac305160cf484544ff9532101c675442d95be2aa402e8c1f18322b0c56a8a0f1486225c33f842d15320ce42038c291cf6436c67580d3051626f43ea805713321afc74344e183460742266d1d910e5093695d90aa80a7002c007878d0f1602740298ad1103627fc5198253049a45a456788b31df62c6c5b585c90366193c4638b6e849b09344708aa0849b1b1c568881b19de2a442168b070fee2cac0b28b8d049910b6363805d10c243b44568b3510ee21e466589cf0a650f6e4c0895e85171c846164157920225f2029c00f00161e2c04e878d0a6a055c14583f50f7e094c216872107b60144025805316c22c3442a88531c6e2f246b0821705aa16f42f784c31312263c48a8b171a662584120833d061e10f61d6844d19c510b639088e10d790a2e007800b0f16027414581570f7e2c1c0bb8535085a0f6e40d8b61161a3e0c4298bc9043e16641ed442d8e42225c33f8a3b140e29646558b61161a306410f8abf0ce213dc4de805709fe2cba1edc5bd1cd1055e145809d0016003c3c682530f1601740ab916912b230641ed840511c213341fa8f831c6e2f246b086d3077a429c7e68513085a13bc65489b518710f6e45688e110f213341fa84e114ae2af46b0867102b618146978a03146e0fd421e837107b513361fa86bd157e126451d8a0714b22b5c1de84cc8a272a742898abc8da729342898a5682af002c007878b0f1a094c04e828b00ba25644708156896f193c459415790c21c8460c91b31c6e055c20290ed0ee612dc40d8d611f061b4c54491d123f6270c0ad88c7866e0f6a369c3390da5055e3908e37183222b443b88791996273c94c8533166a1dcc463881b17923e0c1de88b302ae193c70c41578b922a2454690c51386322c5c9865301b20b44699859f1886055a59ac8ad10f221dc6659299139e21ec86f8bcf1e26004c1f78b3500621c1c385855c8da70b7c3694b83877a292a455c2f104060942270cce718f6159c62a431782da021a145c09d11c2002c007878b0cf613843c68253051645a435e83f50086027445587c115460c5c67785fb21da2a4a270c4e10f7e002c007878d04a60a2c8b488ab0d791c6e122826e89c302743638b03001e002c3c682530f160a2c8b486bd0cf6) (ReplayFast.packedGroup 6 0x89410642238c3a004c81a40e780661e1c220809d0d7a039a07fc44101fd06b60058033146a110446d8787013a1af4045808d091a06b41118887242a0894122876d041a0b0414f42238882039a0d6c0330f0e03fe04e86bd1106039e5ce80bd8826227c88d918e813b00cc35e800b0e66319c073879101fe02f443a887910f61d5c3af809d102220fc0d68add147e2a5c5608a711d5e067c43088db07760ce41528aa7061a3fbc2038e7910aa12a42ce82df1649075649a81d0835b20fc40881ad10c20a9446d833108720b3c3d88df50d4212b435486ab05ee06f41ce8d3504c506b600a90c50022004c6038ecf12ea2784013801d0776328c02f836918361f6406980db1c9502f60058223117a00cc111800b0e661af4073879101fe20fc0d68eaf03aa28d43b689c9162a204463380bd172506b60058223117a002c111883f102200cc39986bd01ce1e4407f8c67146a06b414580bd03ab37dc3d386c90a5d02f630e861f0106221c41f87330eda083c4e4822703f61eec5b6857d0d3e01ac0ea88db118a382421c819d019602f495e8d3506d50a2e399888910c20cd415287f31cd60af40ff8b150106451c0b486a30d56236c131d2d51f06226c3ec889f1c0e46542098663124d088e00580330e661af4073879101fe098c111828b11260e3a145c8cf05160e3e46d91e284c71ccc51a8089119a1d6c6fb87f30d92057c4308cad0d4a21fc443861f0f5a452c8c280828447002c01987330d7a039c3c880ff146a088c43f82630f7e236c36942638e661db43da87b7119a15f42c282bd095e2192111c00b00661af40738a35119e236c2208bcf0f7e328c54a8a611512107471840ff907a160c4fe8b6d092d039e35e803318ce1ccc51a800b04a61e1c073887910f61d5c09e809d102220fc07f8a0b147e2a5c55a8ac11d5e19b443082a50a62144c2938b09129a3dcc3bf872d0e561ec411992db0106028c58b88e71a3e240a07fc00b01ce027441f80330e661d5c09e887b10f221d43c386bd18ce28d41c788610a62144c25687b101fe1a8c0b488db044503fe073809d001621e401987570d7a319c3c3887510f61ccc09e883f071e218451a85310a2612b43d888110ebe1aac23e88db0e2a10e434b82cf0392098c07692db010603fc8d98d1d085912b635492af25a111f623e8c86871f00547498f99218a301c008801322fa0ce41b4897513c2009c00e8c1b01a6036c651872d0e561f6c3ec8b0e813b002c01987330eae04f443d887910ea1af463388cf0f6a1edc46d91f90afa161413d809d152e3abc1458339229a21840e18edb15ce39f41b48af10105027600588cf0882236c35e838f2296453443081c315ce1a8c73e91950d560274041438f99b2431209ec83d1b5d039e01987870d7a319c3998a35001619fc5998b6d195a039c09e8add156a2b0450085270c0a418c95681b1095a0e3c408883f0efe3abc1198861110e187c4e98225041a1ea43b6486196da428c35044ad96da32b443f86a10d4615f4851806b02c6236c430438f952e28fc50588af095a233c1458aa708822f3c54287bf075a2ec411f83e31a2d04f600580330e6628d4599878716da32b435e8c6701ce2ffc43f88870c3e04f441f838f010608943b68df70f4e14be0af86a4871f1ccc74990c51f3245f4682413d97fe187c443887f001600cc3998a3516661e1c5b68cad0d7a319c07384ad119e11045e7838f0f7e1d6c3f88601027a14bc8a591eb01061eb41068233194634d4573837b14e914be1c781770a5d04f632f813d18df077c38e4bff801600cc3998a3516661e1c5b68cad0d7a319c07386a10d4615f4851860100d605dc0b1818b11b61c7432f886117fe20fc3d38e93118a3e6497b8da907252ffe3c3852f119d2186399888111264bdc042822521f24ba2297c9cf08822f3c3df8ca313d62a545458a8d23a243145ff8a891c2e374c16881b107c60edc82a8b2081cf32b43998a35011602342dd883d15ca160c43088cd0c061ef43529237119e1efc29788db04f605240bb84410bc617940738a97154e0ce420383dc81cf328c4f58a95143e039c5458a8d17fe2a2442d8dd31c2e06c41db9055060a2c82633ca351ede2ce43c840bf817e319c2d4c6a90b521a8a62eca97158238e456c4c55910630c651286a0924f27ac5308a8d14ea3d4c60d9081124d2e4e0cf8a71152e28fc4448335228e381c5428f010472329422a877f06fe1cb430a41ada18a00440d68ece9673185c4478b330d9e288485586a10afa210a599c2291cd5218643f808b011a2c1446688611bed23363998b92895f4ac497f8084895b233c23e847b095e12b45e78bbd002600443ad88cc96471ca46f14a258d5645724fec58313f90e3e6fb8bce806700cc569838f158218143908e19152d267e19f90c28517452c2448eae8067002c46d838f05161af43c6803323fa45a44608b230ace1aac35086a5167221fc443861d133e3ac442280892335267e8a58b33119d00ce00588db071e0a2c35e878d144a231445e883f115e19fc59c803314662b445488abb154242fc7af86051d921adc33186ab00ae32b44cf8aef033e451c63480ed04cf3244082c9b90de500ce41f88110e42409c6558779046614742898aef228e0e54634810504d600cc39d820d0f620a3c5b68266944b002c46d838f0d7a))) (q (q (ReplayFast.packedGroup 6 0x36ea752c28d08012be66da8af89d4720546734ea1902a2af24d2c50d21d91a564d280690d8a3bf22f3c34f0bce0fec20182c50d2937d66fa8a5a9d2b301456b424f9b6a093c1a780849cd30054009801118be007467c89b29b531cd439b808687e334e41f84d7f9afe36a21f8c3f10a06021a733c27b05f9392e14b8bea86570cac15d82c507f508be165822e89632db42584dd59c5e37543514e3990fe3ed43514e2f96760a4c14484b1010938465488a99152a3f6454b4e058e660a446fb87ba8b5737943b285ab00d537d652c8fd914a937be4dd84a29bcb1dac16587649bc733545434193832605ac6728fa50105064e044808b0325367e8fe8d9f15a12c865018a37164137764ff8a3316410e961d28ca6945b1cdc5164db59b6a100264dcc9b157d36be1a4847f1ed9252645685b921d90e861d089489b530b3421f4d9f954229ac50a8ace9b2f2cec25889b28e031dcc00991ed0e0135fe03380651019357e3b6805d0ecd34965fb80151f323cc46b78d249abb3fd414e4d3f88960c1425341578082055c27d4d1f8896361a687c337089e0e846334d0b860a2152684ceaf1833121c380475f8ebe1c0429887738ee60d440b689c08e0305ac7d287008ebf12148f68487002a1d7a380c0890e0230640c9c58503251dce41f82970ee61ce42c287bc9a0322dc45984411022358a675c44f07423bca332c7390cc9338e007836699ab4b14542461581f61852180c3011585334e9608aa0999f1ccc78d4ccb879644ea655c011002a32aa661c73323f126c60088015002626c2655c01313c1326661e87750cb12c463558b6d0c5e2cbc1528b1093930c8c11489c88767240c4838b171282034c1b4836d07660882649c447193d32263eb821f16c1105e7af8416990f19b46844c5382d2314a0b9c01702e531067cc8c4097a719cc68741c7838e2f4a593c33d164d1a5e425869698cf0df407d80f922e12ea62e68ba882973a940a54c5781323f9262ac01525c920d6457883495f305b457c4c53827a4bfa330c6611ee505ce873817298832fdc8be4c31915e37ba189c09706252ffe04492cc97a702248a44b95847243523d7c0150f5d0fc690a83f08c7f18fc6614b93869e47fa5c2c72922b505068978140964f182c7df4b25911e2e5247cc67711f11dce41f877290bf217c59d41f98e5a07e258ac165241d2c3e449914a95e321d48694a3d87763bba2e2c73b1b3d08061ea8200885b1cdc21645938b26171251ac08d216113162c984c4944b135c5934059859a01624e4c3cd1d41261604a8097095125363f7894c9303207c84f877a92ab2074579494d91163a8a493c829047e2e5a466c0a705011ec639987ef0eca1ec43b348c5880e28f245ec61118ad21962f788588f63498c97e89c90f750eae19f83ab18a50c061808aba85ef0bdc54a475f802226aa3adce2f15bd1d5e56e881b15c11b46568881b15a91af604592d68d4b310452d469f9586322c52e469787ea204c56d4693802648422d7c4f5156d14c60088980806b07ec01a452f98562b52256c663157d125e39588ee88fb1b4434987f7255d003e06d800e885b222c40282270ed90ea68ec898515ad0e3e6148aa285ef2a9454183a914dd0bce4458b8f115a1db414fc2c9086d0a2e59b8a5684c7306c54e41ad9126122446740ff98be30a486240338066234c00540e78942128c16981a112a902f62cf8cd4813b317c2218f3080671af4005809d017a1e4429a803315ba282c51f8a9714e22b64409872911b62a9c1e0830d1fde215465c915b0b3a1f1c2de85ef1312262c6998b1f088e0602019c0330d7a02f43c88f6f013a002c0d6887510f221ec07f80e7102202fc46d915d19461aac35086a30bb605247588e9304c60e74843920d031619ec38e85e504461f0c8ec898484472b5c5368fef154506b60d680330d7a02f404e8a35001603fc46d8e090446220c6824223817e457465186ab0f7e1a8435185db02923ac474982631126088a131cca3082634d446492ef07c1088e11188890eda0d2c68580650455088e44287350e6e32120d6c00b0d7a00cc04e80bd146a03fc0d6888311b6382468241ad81fe28d4073887d1126381c68240e781ce233a07fca9514c22a4c46d88130f86320454440bd813a00cc35e87872322002c46d80bc81cf110407f40bd80161af404e80330f0e02f443c87570ebe039c5ce8439035a4be407f8443231906b605f887b10f221d40d685db1d62211495182f505de1a8c1678b6c835b21e461840e790f221d446788db0882039c07fc33922ba446c5e940e7952a48bc54940bd80661e1c04e8a350d7a002c05e887d11264be45ce81ad232102f601986bd013a1e1c8c886bd013a00cc3c38a35001602f45ce861d1106365c81a40bd8d7a027407380bf017a1af404e80330f0e002c51a8b9d11b6328c3df876d041e30a48c640bf8116022442240bd8d7a02740198787173a1c7c51a80ff017a2e1489a8558817b00cc35e809d0f0e039c2d78b9d110a02f42208c5518d2176c05f40e780661e1c04e86bd232200cc3c3809d146a1af400580e710fa224c5ce92f9035b0e9c68240ff8d8610d2073c0330f0e027451a86bd0016233c07f80e7035a187430f8b9d1b2e020a0d6c1bf013a1af451286a281cf00cc3c3800b035a03fc04e8bbd01ce221c11182f32412) (ReplayFast.packedGroup 6 0x233c3df847b09122c34510413b80ba1bdc5c480eb1ede234c30b86c3160a32b419886750276139496f8c1910c2020c8d781b7037a1cec147871d0bca155446d83cf10ea21ec32088cf13d2204415083d305ed0a8696d8233048a409c15043cf8dee234c30b805d0d862c1460c80eb0cea2e240db88db08721c742f28f6f037a2184350857d195a432c25780cb1e0a34d40a283cf118e20443d38ee305fe216423492e68277017437b8b8901d63dbc46986170d862c1465683310cea21a4322887510f6032c78283ed1832076446d81bf037a1c7446785e5006620442998561008604ec17bcb9b23c60bdc7d58c2c87db3e6475780131882017c01880370ac241dc3c68bf518bd0cc6044883f07da021439d8330944330b45694a0d98a64b4c51048c78e7639f43df8b0d152232f4569416f80d62cdc0b74691978e2b4a257c8931e290fe604585831fbd0fb6044877302dd0cc60338065141a203c2c292e0859f1e1c87e42a3994629d20c5c489227d017607586170d861bdc33a8b891ede234c3508807095e142c698805d011602342fb85d70e3a158c46d818b03ca01ac021813706623e3c43a92c9059e0a8c0b742cfa2d247f440383f907da0b3c6cf820f0e9512be30b86f70d861a842b380eb1ede234c5c4867510d2191443a84af234e236c0df88c7119d12be07586c30dee19d430b86a10c8a2e244348f051a1221ec43a8f6f11a605ac46d91fd0d2212bc6b890cc9a1317dc2eb871d026e15725a4d14707392ce656c82c50f3d2bbe05f81bf119d292e1e68db893bb12146c247af9c5e412a3afc2290f0e37943b487370e6a016416089dc8d232b7456c881323fa1a442f288528d2345a48fe8ce70d221e82257ce691d5d11a656e8413152910ee107836a858b2b643918ad2854329fc1508ed881d7235c075428b9d9e04ca075c0eb111e0a2c37b86c3195a2e2430b82c5006610ec43081690fe63e04041443b8dee0b14019828b01d61ccc44786170d861a8458288d31712469c6cb8677087620fc3d38eaf218a393c3b383bd1f8d10ee30b86f70d861a841628b89234e365c33b865f01d6223c469828b160a15f465686230cfe10ec4e784690022004c8628e4f003a3d7c60b8ca3077a1d72234c733095e1efc6fb88db02c6328c0428a8b152a292c5c18a8916922bdc53a443b8e662a5c52d8eaf095e37dc46d8163154e274c1d58b4915090b1637b828b01d61ccc3618cad0c2e2c145c481330ee6217c0b5870114220a443f989b112ea0dc43db88111c66149c7b18d690efe29140f08b45087616fc6bb8b3881d71bdc30b828b0d862c14350857d0c022e2407581b70e3a197c46989cf0cee32b40b4808303ce306443082a5037e067c94a81490f26188c457867f1a4a21d446788111e060b142098339182e328c7f6918f0502168c16e894525c625ac1d383b708d10b165459003152103ae46986170d860a2c58280eb058a20fc75790c50f5e328a162c6f711a6185c36186a1171203ac1458cad252a10d443a88770afa052458288cf11b611047b984af15de3aba075c78b05161bdc3618cad0c2e2c1446981330ee603ac42f87010ebe28441488bf713623c1c3d78975003a017c39083a71caa1d2c744820f04e6315480182c5058e13a4408881d17a2110463340eb8dee0a2c099877301d62cdc6844d538e663792075c83d0b062d640754d258c2e3d2a65ecca3182e1efc35587b5195a1a8c2be914c966f1b3444687f7085e22b2508cd2511263cc2460cb0d15a50a2e46d88d70dee234c14586170d861a842b386230cfe2cdc32f867711822e748c88a3715ae2a8c87f8f5d19464bd450848c1973a46443948a1111821f3c3e889cf231a0edc9714b378c2e1bdc36186a11712365c31f91a70c8602fc0df8875119d0a2e46b828a95ef149c07b8d531f9e347443688710c2220743be8b370dff113457b428b8c2e1bdc3618b890d4205ac7b08ae71f6a4be465e8a3715622b5c5518667083a0cdc1b480cb1dbe365c33b828b14ae078407b83b5103a3f3c37f4d978d86185c75c8f4f0c8932f67da8cbd156633e454d4cbd8c2e1bdc3618b890d4205ac7b08fb511a605940b686230cfe365c1528cbc9ec3224c1a489150906176c8f98e93072a466c1ce83d3025a19dc3224cbd95ce4be48c68afd1812107467c83370f9e261465e92e69b2f12c421f806b0aea3d846cb8dc100393ed646988d723213c0e55a90031e053e0639b82270ecd3de65c7806b115a0b243b34f738f7e3cda5a4c89316913dc61db90769edb20447b24325864a09e4165886a9ec30d3c009829323da0fea7abc23316353d3610789c699cf2b4c73f8a7096ab2b745388c81154d0a8e00b84390545231e40891fd19ce480c6a08b55118d339e56e8ad919ce2b4a502ca0515a53cde3698a97193e2a9a79ac34f09710c662148319097d3c6e87883fa85470a8c90f4f13988e0e725a4c34b16911bfe57b8c3c81d7185c37f883d0b0603ac3548739062d3c1e008801500613c062208d7a9dff02748624efd99462a223aacf4f0f723d3c3aa87bc9df3022404183511ab93bbe553844f15093b6e8ec86549abb35742014c2195862b7c56d8ad518422ada76cca7f1a462952768ca871a462972750cea1157d3b3e14887ed0f6d3b36559881515613ac645888349d073a0c56a4dbb80ce)) (q (ReplayFast.packedGroup 6 0x28dc56b8a931546350478c8a811126480c76483cf082e3d7c4838b1f1256266c4a0898b082216ec1f785ef071e29b41118f011c610e3e39f8aa3152619fc129838f1cb20882208c845161e0fc600a8011002626ca102c27d0636081446d88d7154a1f0c77e43d7860634ca102c27d063600d424388d700ba2afc3318a95081a47645038a3b11b622bc33f889d0f9e1f44764890313360f5c10285bb0b561ca45b785290641081644986f704090f5e54a8a83095e45fc19f879907bd0d4e1f18d4b10a50c6e46d827d06a60c6c55183b700ba2af446b8ad711b62a8c51b8a030b76225c37b88af0cfe3b247ae83cf12062c7c1bb899b13162a04241891519ca20442ed83d70f7e47f46d48c090d561a8443c83ef156217bc111878707e10fbe4f285a91ba50f5e3318ec907ae267c4f281b11ba50f3e3ec90a086ef3b243318605120e10f4701886f0a520dda18dc27d0636236c46b889700ba198c5fd431b84fa0d4c2dd88db11ae017433f841106362a9451187c30e52204c3bc8529180635f45918c050d721adc2b682ab1c750c6e46b84870e52281c51d805d04fa236c1a985bb0822181404580350dee22bc33f8c1b066a3b241e783ef063612240f38c0915061adc241891512c2204425887d1120e240c4bd899b0b56149c2948e708b573b6c32c85a983621bca258c89d1d2a101413d86ea8913235c394805d04fa236c2dd89f10821121e67c827c88232afc54e87c3102637041eb43cf8d5636b21d4cc571a410d4e46d88d700ba09f401a86f70cfe21141a9848702d60ea4467435387aa32ac00880150026284462f801d004e26cc39488130ef23d741a943a99c7221fc2d4427d806a235c46d88d315ba2b644098729141628fc02e8ac1154e19fc30287790a5614a43bd83a9152e185413e43a995ba2b64409872900ba1dec1198aa7141a2b0450087790a5218148c88a0b147e1bdc33f83d506a62a144498483122a0d2450e8ce5108a02fc1ce85d5020e0f2c33d813114e22d5438e8f530f8a2c421a9c7290ef614a4295860510e6380c4a9898306a50b262038e7b0765069e5158a8d1e3229ea01ac8d311b6235c01a805d18ba0ea40d38abd140628dc5498aa31a8218146048339076e386444e85a30d720da47ae872b0e5a2c620d3c7c3194648ba01ac6f7006a06b417c82f51022122444988d311b6235c1a486eb143a0e742018405073e03b40a4816517fe10fc152805d059201741e782d10cc6181432c802f191e2c9c2948411146e4c5c53681a71ea6361a208c69b16de227c6598a3b067640921e7cabd153a2afc88f8a6685932b0451f8ad9154e2b745008a710e521de4593852b0a524a3c6478b4d1c6100d602e88d311b6235c01a8bfb0b6e0b2453b8a7511921272164c6050cc60b2451b8ad715263c6455142c98e522dbc2578dc1067e1f0c409875f151100d646988db11ae00d45428a8114ee33e4541403580ba235c46d88d317f6198c01a881115ce170c30282d10592231c51b8ad715460cdc76f90771cf229143b78ae301a623bc42f8d8712261f641f18f628593234c33f88d711b6017401a881117f6198c16888af147e282c56c8aa70e521de4295928f1dbe345c1ee4035879e121437b88cf110221fc4698ce511ae16ac17883fb006a0b2402c82cd08222032164c87510fa357a01ac6f7006a0b2425845ab890a1bdc467888111a6339446d808d0b560b242588b6d010a38bc2f342c98592277221ec6050cc6306c395872d10be01dc21e469b8dee300c6be86ab080a1eba1e7c3cf00ba235c46d88d317f6181433186f7090a33948fe91690d362b445508acf1b82204c3afcb7107ad1a6e8b484850dee233c440874b041e16ac178869a8b57121437b88cf110221f4044808d1726021425889dd05123f221e7c05d11ae236c4698bfb090a1bdc467887f10ea21f456c8add23ae464458d8233079e1e1c2d586ab16da3a1c272875e879f2b6456e88130e5247f41e74bfb95822af454e8cf9157d0e3e1c78a9293fb338c31643f98b0621f443f89fd0f7a0fe400b829a979705640f583e4882f3d7c5e58416918b083c4624513995a33c42894b9b84720972153c33f06fa03e4479885f12620564153419386e2224c2418e41032628425aec3a71505217e483890311de217c07c8fd0966f05641f243d798ae214a102c20517f509f64398347068a3d1c1a3834511d600244a38987187e09f41eb8e310481288615e829c941b0c2c3e38854933f3e0c42a8853210a303a463c72913e108162458205227a4842434c20f1abd170e017802b0b85218607e89b886430d14190485f9a662c5c07c89b88dff00bc01590628b6f2b6439485b68b5702346ea86a102ca34c42d5464196ba08a403543778cb20ddc3be43a9952a01741d44615948a267a1eec5290a560fb45a28656854f102425082a707b915662048b1e8aab00ac69545338c0a21cc3968f290c2a3242257c559152911ee70c8a8888732af455d8c5115810fb63088871075a1bfc63343cf90aa1e7c17f8e66801b003454a433195663004568431f93ca2aca02ec8d700b90bde0b18ee085430a743754169808609ca09dc893091209241a5839c81d70c7c790405d80ba185c37b86c30d4215f40758f6f11a62e2458286750276058c42f80b902d23e3c322928d10ee21d4272883f141a) (ReplayFast.packedGroup 6 0x191a4d1c0cb01ca0da483b8405080e274c4ce888d09721b5c46988ad092a2c1c6cc83fa92c3317c3358e4f00260054008866313c238cc422865f006e00c44b083cb1d1220344d5821d0f1a15842728ed4901b00540098011101a3b0c6638eae930713942878cfb135525863358e4f00260054008866313c238cc42f8845003a197c0188f9917ee05141c981cb03be11042519131094e10144e982ff061a223440686d71346190c456826f0a162c1c165880a90bf217c463c3b718bd217e00980150022217c4d188658cbe0054009801100623e643358bf51c9d217e1cf865f0026005400880311f320f145f98e4e908b211432f8013002a004401b803110be38cc2ff855c90bf139400a8013002238cc3c187891356346474448459c66197c0098015002200dc0188ffc901b143c01b8083010e02140188f6f0cea28c42b0878311a600743b9cc59224d1d7e3af801d10361dca3d7c6750dae3b0a3b9c8b30dce3dbc4c9475f8f0619d4578422b802a35bc008801313b61ccc5188f9917ee2e7c459844110220e7438088751036064c3f387b5144a333c3b6878504551d760328291219d1c0643e87f320c11bde3078f428d030044009801512ea009c22984510e5222cc3778a0d0ef629143408af28a9b00cc893888110fe21f42208beb05221bdc035857d0a9a45da37bc033224e11040338165171a38e234dc6e325591a4e07c8b450efe1df440f8e5c8c2b19dc1bb45e793da26dc13745c38daa2f822dbc0450ac916be43883bd06d10dde4478eba864328bc0198a428573181c833889b0c5a0ae40c285a11206015c4be89a90b5e16dc1ae832106ee21ca2dbc005015233022d7c6070c5a139c190c62d0b422cbc1908b168ab3102c2ac45ab9e8a00cc25745a988820fec100ce9d04024aca2b6cde915c114965628acb0f922b1a289cab509ea2b4a258ca7d089e2a7a257c6051ad5123655386af1539122e11c8525103a1dfa244cff51dea0ff21fcd0ed07f20ff2243c551154a0e845414443869e3a92030c7d500c110f63348af68823331454343f986a23cd21f7c5210a4a2bd21c7c87511590dde818872f0fc10c867ee833b19ba1f8218dcdf1158507760ee8da6862f00cc0054301a0c60c02164c08d01120c7413b8bbd097d099e1de833d145106b6639821718d61c8c6088c51017a0d6c2128873120e184c769414b937a18c209ec723193904160d281a306f901763318a9c806b2b0c2d78ad4806700d446b88db11a604140a58033152a2b7409e8aa4806700d4082814b0b76017446d88af0cfe00cc0d68a8914462a74331841713360fbc54d85f7168e147483185a91e5106b601a8105006606b409ec49d17221efc355813d11062c120d6c035020a052c46b803315fa1efc7ea8733027900ce0a588d3035a2a5c19c8032835b234c46d814f876e2a9a019c05d11a6236c046814b01161bdc41e83f91c8212345538033152e2b042208a0b080e3e441b383691e4603148208a5b041e034c53882ff11ce0f2c13c8271008608cc59a414b8b0620f437b8b59242a377c3548e6d062d041602e88d311b6235c01a814b029e041454a8add157e2a941db8339081a281c51d889d18361c84395872d17221adc1b382b70591064e00a8692820b00d40a586f7034e234c0a7805d11b6064c5538a8914462a744f78c5f161e204420b8a45020a21bc190410580ba2a744f78a230f2622bc33f8413196604120c9c6f7006a052c469814f00ba19fc0c981ad06720edc13386ff081a1e4c457867f1d922614082cf5f0c0a198c082841684cf0edc02e8a2b0cfe2e4424e8f5f0eb906b633f805d0dee234c0a78193034e28045608eaf161e099c43781ac84cf01744698ac1141628fc13382a7888a0c1406241ad902229141db81a90359099e58788110916067c30288930dee22bc33f8b710ef61de468b82330a3a324428980ed169106b64088a0b147e1c84396840706ce0b2418582b710a906a6842841110a5064e0d3889306e22a344f58a1f152e474486286630326067c587881115c60edc84181a910de0f3c5b88b09163e303c4c588648353198c5228ae32106198c862819f143e27ac45783cf10e6240c396899b162e099c0529076834f20fc0d64193943e22bc22088cf102220fc862819f15c60f3c7648903163e248c4cd898b08d601e418283ef10c9053e37b87730325052e02e88d311b6235c01a838f02962a5456e8abf1476281c5418aa522fe0cfc1d6831a8297235c46d88d3071e017433f8793115e0a9c0a58a7714ea279c50d8a7b1a22198c2068f5f082e3b2469a81059336245c49588730e561cb458b828103523af40a781048297069c5448a23153a27bc3028663067e21cc7af8417079e1cac3968b1701f2418c0a589b906ed069e0d38443067e10f2221c3ad090e10342218f5f1a76313404883df07c207c405680e6890f069c21ec9eb143e09f2153ca8514022a9c5608a3f14162a5c3028443075a0cfc8418eeb06fa08fc11e80fb01f2361c7948d171a1a0f8c52282a70823168472b438f80ba1dcc3808c191d5e32ac00a801118be3cc44ba802704fa00721c1d0850bdd09f67ae827c86ef1dd48b08382863702445c88ee90d6e10f213ec3ad079e0dda111c7cf0fa2241a102c8c714ed00d646d88d700ba09f401a86f7115e19fc18d8205157a)))) (q (q (q (ReplayFast.packedGroup 6 0x14c43af89b11b62149c01d89930a86002c721440f90de0cec19e88ef1b02244c418877a82f3005400880130c46267419c80150022004c4ce809d1d12017c8938975180e0eec0bc428b802a004400989db01fe188c04e8e8900be449c4ba8f9917ee0eec145886f081a2674603817998623b748c7840f182e328c1b481790ea110362368d6f07390a2e4398e19066a2674236839c83eb0054008801313b603fc7cc8bf70e5621cc19a81f5073a11b470c899c83eb1cac00280150022004c02f9127013a3a24239803712ea00c4013887d10ea2dc42948a451df6196480886551022206c41883f11a561b8c37381931326002c14586c304e610d44d884e503e90cfe438886d194a22c475f40ff90da0274744805f224e0054009801112ea3acc308860f01fe1bc43278daa81ff017c0088013002a18344c9800b0c1e1844893809d1d123acc436803712ea00c465488b7032603fc4d882738cea3ff207fc5271ab61df40d78d8080bf234c75788db18be107404e8e8900be2844239803314620054009801112ea009c44f889d0d661ad446b801d16d20dec3ed8e31103e3f9c481405f806628c400a801300220cfc4ed860d08aa1acc13980150022004c4ce8c5f081a027474483c1006628c44ba802701fe017c346840f04222dbc43989170e5605341404273806628c422a86b50d6600540088013133a02747448975004e3e645fb8273101a301c1e4805f081e2d9c1b48e4f10e6241c10880cd092d115600a8011002645d219fc0150022004c4ce8473006628c404e8e8912ea009c1d782391762115422b833f16d2379c328437b84720ebc3bd886f06fe0dec0d7872b0efe3d4c0f080f701f2361c58b8e8d1e7509ce1cf83af101a276a04ec09d118e09cc62f8681224e0054009801100be41040198a3104a6009c30684dd1422267407f8407193e21cc1b480a711cd137604e827318be137411f8681224e00540098011118e00cc518847312ea009c76f8b691a661a3470748c784e6231a25cc2170c2621ca197c2c7065d0276340912700260054008827318be02744ce8a1108961134340912714220054009801100be09cc62f83b7006628c4306847312ea009c439872b0e5a2da457988eb093b03e464c409d8d02449c00a80130022017c1398c5f093a274c2208f9917ee0274203889307260e741e584b922dd12763409127006628c4306844104e6317c1298015002600440138f9917ee25844ce8eff081a12741c9839f079603fc02f8e4f056e4b3c439496184e6317c34091271422112c226827318be1a048938a11075a11cc0198a31002600540088975004e2da4699868d92ea302402f841d15fa1ad43598367056e240a340c27318be094c2398015002600444ba80271f322fdc3408eaf12c20fc44d184410892114c228844f133a276c6b78393073a0e7c1e58e4f1812107457e8eb31f9a168c6998af312b6253c4db884b0ade2644028868c932326442d189031d561aea2b7c60d0dce1a3c32a84cb0add26de45780150026004400e88471952206c2a6908c93471a04757827318be004c00a8011165925865b586811d5e09cc62f8253002a004c0088975004e3e645fb844108a6114422789db07260e7c1e58e4f083a2bf467c8eb30f9e1f44699890312b61a360e7849e8d0322bc1398c5f1f3200540098bf7002225844ed88dd003a1a342208449133a35bc1ce8847103622cc37389930d0215341f8468d8026004400a88dd0d192586139896111ba064a4c1cb9f146125866818c5e90cb2c1c45646958bfe1e242b1451b96d21834609852719c21ba434943738d261cac4ac427384e6236c893427391c600540098011003a09cc1b983f1103621ec43c80150026004465488b50dc61b9c22089931e563cc4580869486e7005400980110e5231ec6308efb16d6193c22088731e560dcc7984273802a004c00890a5115e004c00a8011112e09cc4718f0a84e7146c1398eb310c909ce3c38013002a00441f88c6d0dce264c7b789e104e60bfc194801d102a4472432c51b10ca28c43738ca911c6064a432c7870a6a22bc00a8013002225d47b789e104e60bfc1948323003a211c40d83cf10b2368c42a85ef00d61f6c4c58177163d1a5634a899c8a3726c4239851b1b6228c228dc9b10a4e22bc2398015002600440188bf70016146c0c9832904ee0f1c1e68f311c9e356407b8d231162347228dceb30a4e25d4013881b1952347452288b50de21a4c2208f2b13b509ce00a8013002200c45fb827704e60e7c1e383cd041e3cc428d8e4e908b0dfc1c083430682347a406c47907251dce19b8e3e88e720340098011002a211400e865f00623e64331866b13c2393c30b8a310e2611cc3b9471381ca077c09f44738cbe004c0088015108a203443c866313c219ac7278031006e38cc30b888710fe3e640b888650aba234c75784730e2604fa239c015002600440658c4100be0da483b8405180e317c23983fc90cb139428788d318a9217e2fd8dcc901b217c0098011002a211400e865f006e00c47cc8e330cc619ac4f08e4f101a21940f18e89028a27a41e480cb01ca3cc44c183370aba0dac2fd820f043a01ac298888f1cd647541f8480d92c23cc462f866b1c9e004c00a80110cc62784719885f108a007432f8337101a26ac4d189b315fe3aba4d9c88d0dae) (ReplayFast.packedGroup 6 0x100c10182f104950ba61a484bf05d20aec1fd42e986920cb417483fa92eb11e42368a731c8a29824b6c72d10e607cc3be496195662ac494f8db68c033514249871d011618024acd1b90eba176c51246fb8df61bf4005424f849e36d4104835186a2020a463c1c5001522ee4ad849e907328942ed87b6906f20dc41c800a901b428c786475f871a0dac00f836f067a106c80a41bb91163bb20dcc1bb03720e72367c81d1cee214a276c8eb09da2c7a34ac8830f6e176c3dd468d878e2f0a340c47f19fd12565598ab51fb22aba10ac21507f906fe20083fb037e1252328c0e301050e9619b83a48c9b32b459d80828c8b3f648cb8bc48c3b18745c3455f853239422a6c83108b622d2299c61b0c32020c43c88830a63143c16745078cd6296226ed0c92231125e288806a88e729643388abe88e30714822445588e20fea043c4710015021630f861d0107020c0438085001510d62208ed0884f0804768440d8b4a1ed20afc15f0d4d0fc64bb8ac287032bf4570434383c619ec52542a995861abc56642739dce22ec579424d8c8a21e4326422b8b3634820fac6751d85064e33d80430d2905e633b89b282df085c001801f06ce061470f40ff955200cc54f409d8d9e093202fc8b305ca22da01bc7871eb100c66d28a86804f213c25440258b6a190a00ec6430c8e16d4421401585523c8c06283051f42255c4a988f512821c941104013955e1f04558401196f62aea005c09d1d120054009801112ea009c7cc8bf700be449c07f8c5f02f2276c00584410892114c228899d1ade0e740188da5132600dc3778919131e00944e988dd003a211c7f78c810a9a16741f88bd90bdd009602f912701fe317c005845108a60054009801112ea009c22480370dde2bcc4a78945013a3a240188da5148a3d4c0b783f10e5230fc13f82ad004905be00a8011002605e44ed8bf7001611047cc80ff18be017c8938449133a35bc1ce8027013a3a240188f53148a11442298975006e1bbc57988eb0c2225a43718da513263c943c989b71bbe212c1528c0915fa103c2d18e0d0fc100de018805f245500c600a8011002605e400580ff18be017c8938449133a1144229847312ea009c4178825103622c457983f10326253c0188a31045613ac30689ab0e4221cc05788dd0ade1464757403197ee0054008801302f2276c00584411f3203fc62f805f224e11244ce8d6f073a21f441283f11022206c0c98ecf17d602741c9803122da019c58a8bdb1cde122471c83d3032a1c1c09f400b802a0044009805f224e00dc0188b7d116a064c0fa8b9f1326002c0b787710a4e306c4d8827313c105be02f8011002600548938b7d116e22d45d681f5173e264c005883112ea009c3788af3032600dc018816f136217fc1398ffb13c219ec60d90631c9e1cb439580f111d505be02f9127013a3a2407f8c5f078211cc45a8831175a00540098011004e25d445b8b7d0de2242449c8b6b07e22e7c4c98d330dc600c47cc82591c9e0d0c4f08b890d86185c33b86a10e2615f4779816f13a50d0e1e090830cc207444818307094d07d6009801500220d0c4f0809d1d1211cc02f9127116a07d43bb887110de05e44188b7d03262eb445b8b6b006e25d40188027173e1bc4831899315e62424057800b129e24a46c080fd04b226c42ff855f09ca237474384d31d5e1adc2b84343813a3a24239805f224e22d40fa877710e20054008801302f220c445b8b7d03262eb401b89750062009c5cf86f10cb2264c48480af001624a407e82731362096601d8a6483eb21bc04e8e8900be449c3be80150022004c5d688b712ea009c29486f1081d05e604e8e8901fe317c1e0805f224e08e4227838120a221bc4da8be481ff004400a8013214a017c89380150026004407f89e103ea004c00a8011013a3a2402f912712ea05e445a88b716d6204440d883107e2064c12c83af04723afc1c0833f10de0d0c1a089590362361a12cc8b70dc63e6400a801317ee00444ed846d081a3c9443e8ecf1bbe260a0bcc013002a004407f89e108e60274744805f224e25d47cc8bf702f222cc418825913b62ebc72783bb01b228f46488605084e141c794425980be449c2398179116620c40098015002203fc4f0897519220dd4299417980260054008809d1d12017c8938975004e22c40bc837b03660f5424c8015002600444ba802708c625c4377807a82f311cc04e8e8900be449c7a9817912f6004c00a801101fe27840138f9917ee37ac11b845f0ef6276c436872b175e23bc72783bb01a62cbc79d86310d6e00ec27d41798026005400880ff13c20274744805f224e12644ba80271f322fdc1dd8cb303ea0f540bc8435116606cc22a823708be0b5c3bd89db04b221b45d782191c9e241c22bc6b7181911564b6891308c608e4145443580be449c0098015002203fc4f0817912ea009c417883111622eec48941f59966027474483bb002a004c0088975004e26746038c311dba308c45a417980be449c00a8013002225d401388b5116e2eb441886f1122503fe0bc8337013a3a2402f912702f20ebc07f8015002600444ba802710e63afc22f81f48517200441785c90efd07d66e48da11d66244a0bcc0ff08e60274744805f224e0054009801112ea009c7cc8bf713b607d4145887d10ea3acc0bc8baf1c9e34bc20788730e42)) (q (ReplayFast.packedGroup 6 0x1645658df703523164570889314b619ac3068a3f141605dc3df8b69002a195c67086590dc61ba455a851d11b62a9c1518ac1133e204440f891515e607fc54b42a38db207d428785330cea29c40228d731a4100563f781a914b603c402c8acb0fce2b743068a0b0f260a8c22090d908f2120c5538a97080e386419c8c2907be1cb400a42a38fde06a452d80f101ea03b4335805915962da430687e715ba28fc50587bf18b22b84158885310aa29141858af311d61cb458487790ca60a8a185c3050613236c55342a39232263c15142b196d2183451f8a0b103e35ec48c86e30df61a6c46d87070e16263c609865502762a9c28e82a31a4229c43c3818b0ab60d344ed42a38bde16442cd868883531fbc02c8acb0fce37dc0d487ef0fce2b7402c8acb18b2236c570424f81ca1b64287824c8353077c30681770f7e06a407286d90cee09342878ab50cce149c12780ed19c1093e07286770db2093427287130072150a0d4caa7021e183456e8a3f14161cfc5608a0116d2316457081a9150a093c64889e5255a1954076867b0a520bdc5388b551a42207c84285ef0546262c0d781a305610bde0218aea85632c7c1858d28854732443068af31a5625e476586310c5e1ab427d424f950a224c5b4860d147e282c37186e9133e204440f8d7b122a2bcc2208a9703fe19644b68d2b000a0554052832d0d5a18ba0ffc5290ee221cc1a2834711d506a65008b691582183451f8a0b075a058c4cf881f122623fc0d481ff20c61ddc42241ff96d21834329837283530eb45008ac1021e28fc64889e5255a1954076803f0cf614741ee8c9514e2010c7e58f85027d058e37480fb1921057e1a88bd6821722cc778926082133bbc57040e3819603b40a140c182ba3e9204ec0c1021101663f98b6d03521fbc3f38df700b2042c15880330f7e0274041816301c62e2475c86e30e120bdc202889d19522b8204ec7f316da06a430b8ae50612002c3f387ef1bee01647b7888f11f20ac418b80330f7e02740ff82a2813b37dc3f98b6d0352185c572815f0612002c44787331112093c04e42a3808e0d2c1518bf1070a0f42151c2a324b90e1618e910c85470d2c44e915f103639141518f8313d60dec530430996da20320afc7ad02be43e2158c7bf052b488c56e41a980661fbc3f380590cfe37dc0bb87bf052a00b420a82b10f7e1f9c3f78df702ee00cc02c8295005a105433f86050cc606a454c8ae106420f3c7af8417163e266c4c5838507c61bcc0d886591ba60c221c2cf2913ca14ac184c777070906a63318605174600b440d8b7d19523e0c0d4885310aa06cc1708d33122626244818b730bde0c240f0852712da090214ac0330fde1f9c02c8df702ee1efc14a8a07082b28ec56e8adf157e2a5444e889b082a1adc481854d13da38ac6aa8d3285f7058c04142958fde00cc02c867f1bee05dc3df829505632a345608ac31456206c429889b1ebe45e214ac0330fde01646fb81770f7e0a5450f8a971532206c459889d079e21543bf88b505623dec7ed42958f7e1f9c3f7803319462b845058a3f0eae214c45983e30efe22d47be845d1a66198c84285271f0d027614a801700660c5c3f787e70fe62db402c8df70f7e1ccc43a887f112a0924106876324ba11a440887a705f60bbc04e86a10d4e496c3ad86e3031e198c3698d8319521c1c0228ff71ec511a6019846911f2496c3ad86630da611d41e482fd07260bfc07690630a4e216c42a8c8f0bca206c37189dd156d11a6044810708d211d4369446985fa0e4c17f839f113a11a442a881b1a0a2a62127c22525d1042e30b888f0b0a142404e40c99f3a2b0202cc0590dc637dc0b280330fe61ccc5b686f90dea002c14b861d0d3216143d38351049e2fac3408fd7080a2ef42b98a870c9a020c06480ed0216324430f8ac28c9b3d345c9457380b21be437a8df702ca1fcc5b6800b0c3a1b8c2b9461f8cee3ae230ec61d24121a9a30ecfa5224a2d622b9c5850f5a0d445d2840280b337dc0b280590abe00cc3f787e70fe243c447240599bee059430e83510fe619342b9808300b2066430f8af88ae7193490a85830d5206440b6806b0ae6020a4f6c6050cc62e8a4f4c6b7083a309c6998081126626440e84351869e0d424f3c8ad0ed227862028c7c93bb078c33d871c8c4b21b444d86250e91276e281808293a70ebc1bd8b95189e03ec436886f1b4234346c78912937b0e9c19b89b98846365444e49b79006144436f85b8936b186436f8d4d0fee4abc14786950b0d26c6612820c935703b4275429f832e0a7a4d1c4011b6a0a724ceccd3154d264e6fa8a5c930720f441f800a92eb1cdc8a84665980a2af2322c60d14f917d654f8449151d15660648082841306444ea83fd04120a72248c33915310cb62ac8f5511d504ce53687c914d504061de8a471c12381c1cf81e311c2238c46d8a7114de25d45398e4514c20ba4202842b21e210a4080887d10fe206c0998da514d104ce5398a6f1fb229ac5b68d7d14da15f46fb8490820338241cf8e07077a238453888e314de236c5398e4514c225d4523834903c60ba4202842921e210ac6a1910b072a04041968171026635f4536413396da0d241ca82330cca17d437a8ae502661c743268cad110621e433d81fb21ea2d6c3228a6a8ccb0d241ca800b25563a4c7a48664865b) (ReplayFast.packedGroup 6 0x1ccc31f43218826282444f86ab19461efc4eb8a2b145e185c4478321077a284c18b86770c2a23e429d8f8e8643275c5158a09145e3dbc513832100e201bc036804f009601345a0871f0e6649c45904a098c1a328c19c88730e3e1efc5048b41076e2cec5114b4193ae28ac4478d0509ca143c51386671d892cee51d809701322cd646d8a4310362162504ca09165b0edc593c8e3144528264eb8a2b22c6289c44780931a0a139429386670a85275e60b86050672104c3578ca30f7e28bc43989d701a60db4107874314660c5c3b4866318ed275e19c8873194601bc036804b13ae24bc4a9815903ee3fb24ebc33910e6275c6fd48a18e863ec21dcc88f0a1e19d4324824d11061aac450876c80e70ee4209833906d2032c7968fcd141230dc75b8ec1126a27dc4ff8073005600bc1dc81250a8627cc28781d30cea2c3e5878c08898f131c7474b198796311a58ac3bb14e52c460768410961f1aac1264b058e4e382a050c81701412be6438833b202a18b257bc885066a2d0257acb7f18e12bc60708648936b1f3c4da43ab94b22a941d58a8295df2b1c3578abc95d717ec286856490731ccc4a687ef13f21d9441c87ba95cb0d444444a6b8c32191c32180e5160e2fb2525c93703a1291e3db87bb0bb6161a518c3fb090211fc0054703811a02243814a2981ea03c457a4a119592205456341b581ea06d2505c7530c9127d656e881315b127ae072824c93b713bc3a64243811a090c5c949d188463d6c3cb403993b62744564803315be2acc3338a3b140e19dc4f580ed17ea00e4459805f116e3b940d7919714c927ae6ad8ab293b7274456480331566199c1e48a6f0092078c33b8145028e1d6c07680cb08da0ba41dd8657080a21c41b449d19f2e2aca4bacb9f15bd255643d88870c8522ee23a800b0a9e091c4fa482b80fa34cc4158fba90d33c14244480d8672188c60b8ca31afa41cc3df87d30fb22a8c5508733111e20340c386b506da21a454f480d95422a8c39983391446240c4838917123e250440688cd1176183c3e48872901b2a8419c836906da0eec107880d0441233606e8003119922ee19c89ef077a3f341b38b17041e20360f78d5f1c522a7a3e4c51f09923f3c08985428f4f199c7b2474f8a4e2a6a0d4c1a9108d1cf618583510806005c05c80c70c8d1a0635a89068ca7207c4aa4525818e1cf223bca5301b22ae21e1cf050c910ae630686e901ea195a0bdc6af057104ce6e38897015e235c2b640af92ea4c34057874f22d2371c44b817b062e1e240ad8525026601f4047880c82f702bc3a78dc70bfe25d498691690f7e225c1e1813308ee194c0ad880d08a626ec45a84a7102205ea329c3c3112e11dc057874f1b8e17fc4ba930d22d21efc2108ec9113e1e9c35586b5030619d4292861709520bfc435881111661de4371851d0d4247cc2ad43c38786094c4ba930d22d2056c71b8bcd1176371c425841d1812261425584530f9234cc0288652878725d41db930c815f1a0444b856d078614d44ba930d22d222ec33385271d6a21cc759845912da0b8c8df8efb0c3e33846c58af3015e253c475857109d2134a340c8d71b8d0b8e3be82e30ef114be2298dee8787225c4ba930d22d2371c42586670a4e183430786110a4a00cc22c8e3716121df42b682e30a5e1b6430f87df1b0219344898a65084223fc44f803d07861a0210dc21b116d050e0708142936b1f446368b6b1fb63bea406d1691c6e22ec3e4880d170a2b3a4bcc6b51b2125d64718dc691771f743e78ace908b20446d24341868233723e4c7c9159e1f7c59047c98fa21f246ee480d8f921f7c51b864c8f5b1bc4824447788ee0eec09947a7957a1f2455d474f95621f245574477877629c223ac47508ee002a3a2c745037a005a3a2c4bb037a0062389c87d1c4d1c264818061043e1d3a340c09f0d0104ae02a85a30b3613b4732812a8a8f13d4336886d0e9a300410e821f042e394c47d89030b46167431a854701b200f2376c9bb03a51b664178b7880fb1bb403e46d38e4221cc6ba89cc8d9f1d1482146a9966218b459790168d3714cc6de41c38386041a34cc86f0eea0dfa2c8c2170b223f7234acd0d06a51a4e2e682d91a651a261148cde870f1adc1c38e868d0327443264653830622ea326c519250918ce3eb8419043e38f230fc4531aa91876411845111690ae615c905c8c370cf4069836a8b2321b44388b5089db3aa43a58749042e13b22b9c4fb0c6514ee26e8f8101c114de33b86470616038228dc5370a7618b223ec0fb0d2511e673d8ba888d3199c28d43ed8c1e0fb2103c8af040d10560b08c84877f21bc6d043b18e421b3a1c2c8971b3d0dde0e08aee86e7006c4ba434d82ce3be2184c30913690cb61a48680861718641bb430988fa02120b8c619061105861a5817081070584041416782ce020a06fc0df01050386070808282db05b404140bb8176020a063c0c701050c2630d8082817302e40414171869a020a061c0c30105028e0518082803300640b84175803205d200bc01702e1041e00b810685630efc81642a394d21abc53341ff891a2a7a0d4cdf70d2900563f781a914b619ac02c8acb0c1a1f9c56e8df70f7e31645708b69002a2a141d88dbf01ee33843748659156a0c2428e8a5b01ee28fc5058177054621145608777133d00563f787e715ba))) (q (q (ReplayFast.packedGroup 6 0x1d2059c0ab1946104c44f85a3056e0c8448183390e6221cc7298ed280eb02ac65182b70826227c2d18321120a255c483894111ee24c419c822118a20a04059815900ea06ac25c43e591c6328c209889f0b460f94055814d06420ce45038dc303ee13f43118cb31416133227ec14d1592281c1ea8ca30826227c2d180ab056e1efc1908339157e3b4c33b817d1fda07ac20b8ad1062e111e29d8eb8882f0adc6288743050221cc4ab86110c1e23d21f2c0ab029a0c84209833911c6281c52c8dc31946227c0fb83bd05be363415b875086db242c000c339064202ac209889f1946168c50588730c060adc482895706d2189c76981f70d0a00044fb8b4705010ab60558ca3056e104c44f85a3029a0c8419c92b718620eec48587951d2107de0558ca3056e104c44f85a30642111c34041558d6e3d02055c33908260db4693814d0642328c44f85a3030e07dc39f80ab02aa23dc748893112420ef4439879907be0f940d580a709fa05620aac33908260db444f818719460ab41f280a71dd206ac0aa86af02b224b420b8073064230a44718aa913de3acc773445b874e116a0aac33908260db465182ad07ca052405581f70f7e105c0658d27073e0eec61483a7077a21cc080871f02aa116e4718a7682ab34dc3c2888f02aa1d9c3b282250a1205842ac838b11c62932055c33908260db444f81871946349c19086270156116c1568ee907ca06ac3428159125e247c341445b8156189c0c385a311ee248434141f78672104c1b6889f030e349c0fb86270156116c341c3bd01b9116e209889f1946168c03983210672246c490892b11ee3f841568ee915aa0f9422e868502b107de2098d27077a0ce44398ca302661e4c209836d113e061c2d1814d00e60c8422d89ff15aa3a441568ee907ca029c396872b11e623d4498892112ae07dc27ed06701b9116e209889f030e328c2d1832106723f847ee88f7120a24c44908957119a0a04357880c882f0ce4209836d1a4e05341908a071946227c1de85a3030e105c0998ad116821e4c47b8905120624844ab88cd0c4e034c5a24417829a104c69383bd14b20e9c5418c29154a0ce41b68073113e1aac50383d50eb62b7c065839f082e2afc0f1862701a621cc22d8ab3232e1cb43958f9520c623ac3788e2088b719ec6d34417911e3dfc0aac88310fe221c0b882250f3646620a6c32108260ce4651889f1afa41cc2d184170c46116c35a814d1a4e0db447b89051242255c27e414d88b6104c039884b1afa41cc44f8ca30b460c8435a890512ae05340aa8685128623dc490820f082e188c3e9833910e622841298dc3141e2c5456a8ec106d2133c26380cb119a0ee46588ab688b7105c3118413113e328c2d190730642116c1dd92e288b7116c65187d30826227c8398d7d11d9105e34180731096328c3e99073082635f444f845b082e2b0c6e188ed91da05f47f6814d03d631244a948ed99461f4c209889f0b4641cc6be8321067223dc4828a0b1262250c4ab88730442053405988ec882f116c65187d30826227c2d190731afa0c8419c8cb3082e241449589171286053440683690776088400188ed83d6423a406ccb30826227c65183390c4e034c43981590356203222dc41300e6227c65185a320e635f419083391a4e0db41de818711ee241448389311242255c466862701a621cc40681f7141e37ea0fbc45b08ba07dc59b480d99b2463c4eb81f68d07104c039884b113e328c2d190731afa0c8419c90670d6a2b0c4fb88f7120a241c49089571b86111c693836d09fb0ef446644478826227c35a8ca30b460c8419c8b4916a101ce1908413112e0ce401988d711b6328c44f85a3101a2d9c1b4890b056e23dc48289311242255c03981ff023e35f40a680a7088e056483386831f35111e03a844709733e8466c411f9592419c55f40738066235c46d880d0826227c48583211946168c5b382b700ae26a448386231da601cc5038aa50e6212e43f040738826235c46d889f0066203448583210672328c2d18b67056e188c769890512ae250c47b892106d2032c1078d7d0fa623340a6868500e621cc339811f114223b45aa414d88260ce41f08fed05ba3e82039c8d711b6328c019880d16ce0adc209889f12160ce42d1832111ee2484482895706d2188c6be88cd0fa63b4c4a1805712fa1a1443988a103de1cac0a684fd005201ca5aacaa107722a6a341c4130066235c46d880d1f9a227c4858ca30b460c8419c8b67056e24144ab89430c1a19ac43988a103de0a0475a86831e123b02406c413113e328c3df8897076e382455281ff1afa1f4c5518aa10e6600dc54d866710192d4650588728e630c842098ca3113e1ad43988222968f328c3c98133111e188c3e8841318a2227c35585a306420ce45b38369121631c476980cb0446139472486471282197c33b8731000200a44ef807304411cc62d1832108260ce43988b4910e51cc639887d1168d2d363718f6c968f39243cc8b4696931a1430981eb1fd92d1e0a683e48973104c19c83b718523a2c25c4b45a06221ca5a0cfe10fb62b42505c2b7224622823cdc27b04061e6c1ef4a099106282a4ebc07502b10c8604b809508260c8451183b709510c86027804b00de01c4026806d0642377465187d311f3238c51d463f9022400a29dc88f01960db41078d5f0ed2) (ReplayFast.packedGroup 6 0xefe01483be8f2b012c0148fe88eb7012c65d47518096361a398c0291ca51cbe0148ea888f3012c01484788dff00a40258ee68d0b012c76946838052012c756400980520022340c02911d5177601488ee8a7700a458b44fd8052012c579446b8052012c4894459809600a469944478052012c48c43e58052012c484407b8052012c03d43e1809623da1d1c04b1209015e025805686eb012c483435380962c7a12dc04b1205070e0258d80816700a447340998052012c5af402f8732070c1ca402d809600a4333852713a500ae56486af157d00a637f89f70056199c4f9865f005200b40178bc50efa27fc38f850f013236f2015c25b005600bc1a989f30166418c4fb4353805a00ac017877d10da3382059c02d005e3dbc1ba4029805a00bc1ba83530cc627dc33389f30f061e1c01480b286eb2f144ff4353862e096e4fd860d1d6902ce18b89fb0c1a00ac059878719c227ca059ca07111e0c5c4fd860d0f22143c75a865f0cd6277c12780b30eda220c08cc7370e6a2bc2059c02f1bee32e45014029841e00a204cc879110627fc3b5809902e2198c4fb4099841e27fc112802993c600b401483bb04b5025e3318a7a8127012c64880f913da22dc02f83751ed101c614c829102ce05742bd806a80df02240458a31037d01b61ce839707960462027cfad1135013635b8e148097024c119804d009e01b40378071009602645908c61012e111c51d4099812e28ec235809304660d4c50d8099144602cc50f8a4111b2290a059c46b012608cc1a98a1b08b2026451180971476237c51f804d009e01b4037807100960f846ee846b012608cc813881106a6358c1288f490112023404c8a231156025c51d8a1b07461014878842b1652227c3f588830d561ee40598337144a28bc638906714550e8e026804f00da01bc038804b07c237740498233204e20441a98d6304a23d2439088ab012e28ec1ff83fb17a22214443833506a21efc3f58be70fda1ef443984d710862754312864b14550266026804f00da01bc038804b07c2377423580930466409c40883531156025c51d8a1b1a7a261427e8a1f080a11045e887e907c9025e026804f00da01bc038804b07c2377404b809910b61f4c1d143e181260d4c1f08a3b0a76177451b87331f06204445587b68bbb0f8451d8f57012514ee3df83e11476025c04c885a88b3110460a43e187c22c9a194c88d1701024e0498459144d024e0498328888f235c5214329944611ac1f28353143613f42278446864314cc7614093812e02640498b351475024e1908a170652284c335809286530ca429d44598cce116229dc3cd1d3d13f62358e9a899b0ff4092c08300d5025643f88750cee445c07284dc81270d4c50d846b012602540928a1286a70d4c2668a3a86a70d4c51183e188d60f8446e8a3e899b0d4c511846b07c20e8e51f83a3088d12e61ca8b1907390ece160801c86a70ecc1a9846b0642285c04980950972284c2668127019603645158533111e143c33a8648899b0ecc4e744b987660d4c1908a17139e0b260f183c70cf61e1c1a180431b4e27240818aeb00d6065c0cc82c9001617dc2ee89dc87670d4c1908a170cbe19ac3318667142628ac513824f0a66223c3c389c909b90d4e46d8a43009a013c036806f00e2012c6ee83b3147e0d4c47c43b391be0eca235c3b714462cb459d444791a6290a20bcded10bd104e0b0850112a90c861dd832111ba28fc1f08b2686430c841d9ca3b0747206c7c14321874628fc1908a3b11a2290a1d1c3211476290c1dd83e111b2288a190ca43012e02641d18a3f1caa0c8400083b3146608cc11c8a1f146e1ccc50d84830692224c42c885b073a20443df87b70f6a245414b85d9118d0e8e52183a311aa288a1d1c897078201b4037804d009e025c04a80991d2e087442c8d21074626142538813080e1f94235897313510e8e04b809307462e6a1f2ca3f07c310744c243d78a02190a1d9c09701321f0c42d436d8266226a1a9c09701323e8a092c0f702490c8604b809307760972187c8b5116606cc377830f15e63694517430f9b4a27ea108cf7b061d05f6570920b0d21055642a835307ad04fe0008a988167160c0598cd70015048e09181a3024d02ce39c873b02da22143d9857d21e21002055c0ab0d6a1acc48240ab913e226c21087dd120901d633a887f10ea2ed2024c06b21922eca000c413067201cc055820f00ea00045398b15256e0da456a80cb0166055461b8e7b14ba2b0c0f186770772012409f8fb91621055603980750002104c19c8b1506d202ac53982111cb64adc507814d0642328c44f85a311ee3a444cb87310d76034c0aa40b380e601d4000841306722c541b480ab14e6084472d92b7141e05341908aa91946227c2d1818711ee3a444cb873101661aec39783b2800301cc03a825302fa0db460f800086db01cc0a68075055b238c56f4281961a07de272824c82fb01cc0a6807515be104c44f890b11c6307a03ac1f704a605f4659807483ef104c1f2889f1c120ab41b6417d88260f9444f8ca30f7e02ac19c83d504a601d40be890b0d6a0f847f683bd076e2a7c0f58a4d153a27bc18b8677082e111c94b407587ca328c209889f0b4602ac15b8321067223dc505893110e60a0422e844913de07dc03a800317950a06209889f015633648c781eb0d0a)) (q (ReplayFast.packedGroup 6 0xd4c4a384af138e0d9c3cb833b130209043bd44c995721ae435b87db06ea25043e9822b1232088419d90770c4e21ca257c84f0ca6069625081a509510f16571877b06ea07a462442a995721ae435b8873123222720f6cab90ce2036431883bd0c5e1ae435b81ed194e2e9c1e2886f153e130c3bc881b11b60aa20f6cab90ce2036431786b90d6e41cc1ba89410c6207b400384ef09861324110822b153e236c67b8acc83db0364338862f0d721adc1de907306ea25ec4a08353126a096c25783691f9a07b429d44af8ce203641de862f0d721adc318841d06b621cc36781ef095e13ea1e2c3bd01b2329c133836f067614ec211825a87532ae406c83bd0cda048c317863109ce1ae470b83a9078a21bc0f7896306d2108c1a98375126a2504257c22117f23dd45e943c595721ae41de887303da0d6c19e853b11e62272091cab901b20ea456283bd10da21c4304860b0b5e36341b5842302462b241e284f1095e23dc3c28a68895f083c27284f10ed20dd402b87bf0fce17744c38ac703d61e7c3d185c70989048e55c80d9077a21c41b585af08463634305860910da19b41e783c506a60dd42ee81e90efa1dec29c81230ca50f1655c80d90cda12bc31843a98cda13d431884d10d72151a115c3c1061a18841e0830d084208ac1d48f2f1fde32041a98899126a12a40d281d10b7a262c3cc85bf05c20f142f745bd87820c3421083a91902226425481a504563cbc1a9893503a2043c12d8fef095e46cc32a86570b7a045c22c82e119291086210926487530f04115830d0b8201dc0d781a5036612a444c8d5b075108ae3ec822a8b830b942e085cb08b23d7412d45cb957217342e58f9c8b830f043578a3f0b82043c69087db04b611642e685cb095e46cc32a4a3f95721acc35a8a3f0b82348444c87db004e07561a981d48b8321342e0889d08b2107c12d4a3f861a3cbc6408353113224d451dc1d109510f161e28e74845301ec4af40458f06143c33a85ff0b6e15941148044946f2e3c07286488b6f1e0c28786750bfe432419085b69467223c7994689a1da3bdc344894c945f08a4763407d80fa3e7c22c4a2b814a0df2514c2971e4d05160ec810302890d2e1a584fa944f13dc3568c7e944701f402f84fc9173091445c4a1b9436074250fc447131d286e1f28938942f17bc02b898e9427020c2ac4a0f8906358a26bc73509ae1d92505c94509f9281e0c78744940714ec49e49e181a6036c48d49b1910e220c801852710222f143db8233136125664ac8b32914f223445341dd81ca077231dc6490196223c31d4649911e192231dc8830c761db44f08b0293ff21bc19d833d0e9a002452846df8dbe353436690ed02e6110a08cc50f22c6220c08c49fd82662bf24fdc8771106191a0eec3cd03b927de4088bc693e70e8c4af4119911e04624f7c41d06de1e5c065874d09ca2c3a2f9c10305ed050e02183cb0be601ac6418501058609141c58142858709d416182768be7142c2f98564935f0f2c6d349038c3e3b243028663174630242558afd08a2240a451c82109f917464fc89ae8303228c42781808ac3233c43e8bea89bf11ac5b982408697015c4be402f869600ba074c50f0ac215942e884df01d236f24f4c3a3134e1f924f1c7c115411dae399876d1ce61daa4efd0ed1605275e2418f131781229e4539205160d275628483508c9309343248d4d085a05c24e9c0f10385273e22c8f8693971e0c76342ab8556165640d83e311650aae63d89cb16fa06cc27e881b1646301444e889b03120aac2ca83529397206c42a82d518c1272640d89c59ef6215223ac08d078e11d45ea49b58432108c4e3499f961a2b524c8c59f12e5261615a897383121a124abc3a7150104b609a812d0c910d368138ad482bf28b40af834c91730a6445c4953a5f60d9a3e7c7d10f9e096a496c0631d92096a1d7c86f075e0dec1df8d8f08d524ae2ee846a923f304c556491b8a76096a0aad0031589024e22c825a804b21fc43a90c9004a01aa014c0290125012e014804b02a902ae02580aa9233012c505491380963a42485c04b00522be22a3c0290096151a095c029009604aa484c04b22f105ee014804b02f5241e014804b1451241602589b48e13012c384482b8052012c41546a9809600a435446538052012c3294903809600a44f444ed809600a42764693809600a434948f98052012c5f1464d809600a43264061809601820b7c04b02dd09ce025802904e523de02580291d090fbe014804b07dd1d7e02580290ebd0dee014804b06f511a6025802908d1103e0258029081d12ae0258029095515be02580290add11f6025802908f923d6014804b2029052e0258029029523ce0258990835b012c01481ac84b300a4025825887db012c1f643dd80960f72477c0290096345a476c04b005227f2475c029133d088e025822284fb012c014827c887b012c21e45558096155245ec0291179239e0148e1c91bf012c58e48d98096393246ac04b1a1d2346025802919d52336014804b181d003e0258029001d231e02589ca862700a418948ab8052012c613469d8052012c34e48a1809600a4532480d8052012c8a747ed809600a477947eb805240c23f4c0290096397a3dec04b21a11ee602580291bb11ece02590e08d1f00a4025868e8c2700a4309479b809637ca3ccc0291389) (ReplayFast.packedGroup 6 0x2ee4718ac905521f0c56387d3158a1ccc1698ced0fb21f6c529812301761014878889f06962ae416f887103d90d2e311888f0a221a143b6820f0045048e5628733024a1aac3878ccd02462444864888f02e20a448dc83ff0bb628941e1412394a62ae423b86710c5e1824091863519660d2a05dc8e315920aa43e18ac70fa62b141698ced0fb21f6c52980bb157211dc33881ed0b9e32cc30485af00ae22644be84fb0c6902ee399891102e202ec24b8509148e0d4414884cc892f223c3b6864b041e032c782836b066a0ff205dc171111e019c288864b10c63c1405d83fc84d31efc33781a191c62b240928811113641cc44e84250341076e5c2872902b634545b58c6d036623e2092c637024a19ba007cac7158a1c8c3e08c4506d21d2c272800f1572223457a41258c4a1a6c46d8acd029a2a3c6b181db20e604920edc2a902ee109444f889d1966061c3df87d315720dbc5628171111e1734107873317ae1db43808496824b1a6c2c58625029a2a3c6b1876b0f7e1f4c56287330f6a1edc14b87950296227c202807107fa21ec1a884d70b022bb4005876d03b6145c1358269097d01c614b829100e2002c2bb8a350249052e3ec825b121a0d4c15486ab11321a1431187b91a36017c37186050cc607b40a58a5306ce186c4ee833b0a7603f47e78aac8f7313f4410830e8f2b0a5c148819f1aae002c53e8577146a049425a476b913a226c40d81a1916622d40d089c50ed5068635b81a08d371a6c388476b86a61e64429471191b62b3234dcac70b631f0c155458b91c22b2c46d814d151e1c5c388858a881b16c420645cf824607b22c5cacd0552179424c8fd910362b1442987bf0f862b1c39987b50f6e173c2d285870522162c878830b00d6002c55c815d03f22d4c53e466f91c22b2a312c6250c6f238c564462591b61892043c46f010d18962208b7d159917ce37d906f159917a645b8acc83a70dec5344105820a074a2cdc3e112711136390815b0c99075e0eb85f285530e9c1dd83b7153e238c56482a9155a149c46d8acd1742206c65488b516121dfc378872d05c2137a154c3b7153e0e9c53e83bb14d20ef452982a911c62b2433b82c903d62b141efc7d30e960d8444e42a995720edc54f83bb14d20e9c53e83bd14a6238c5648663000230ec83983cf05522a3c1a9846d07be227446d87d3159a2b14654881b061e0b248748b7687bf101444c8d8311b60bfc8158acc85a7000454742a9913e0d8c598426f889a13f20d0c81b1136214c2cd897282d31e1c399869a819f0c345348305041e068430880a5019e03346708a53155a19e40b481eb8e3e1c8456287870d3505a61868a6900860bfc3bd8779046614ac0b4826f0f0e0f2c5628a7d09a21e5446680611cc6214a0d0ca4501661dec3bc81e90ea21a0476f90b6814f0dc455c80d3103602cc3bd815b014d056606580d501b6294c55c817102f1039e50383fa8143189405040a783d2137a050c407076e128c19c836902fe0aa479184a1208230a41ef8c9f03d6068405382d301ce0564497893112820f841f282210bd20282154c2a9159118961ea84990bea2b3400084cf91a62b2a1d4c95b06210aa60008fb282972ae435c820f055211dc52981ed0c623f3456484e502960ea4562889d155a1efc3c187688553043c55c86b90d6e227431b82b70c6216f41af80d3124a0aa460d88f7099e189479446378d721adc311862b06d20cec19e889d056e16f412d89250a76130c70d86258cb206c407e44c79966181463f838718ca0dd41ae8873098e0a0e39685dc83f30cdc33189b9159a0cdc82c8d571966188c141823d03f213f42de8b2f0d0507e654f8acd03f20cdc82c8cb3105e2ee44718ac9079e237c42c4283959a0cdc82c8d5719660a2c31b41f9866e41646ab8cb30002188c4da82391a2a0a2c27e89450b7a0a0c59781f90d0514e635b8e870b4226fa026c6630cde1f4c312804d0c460eb434a876b2012107c29c476b875a1ee419b837c8cdf1ae4840866e8d9f2b140198ad486fb03ec1be86bd83663242322cba30c6f11641c3825a8c4f0d3c46546218f761edc35e85db1d2514c644787370a61171e446886484b305c432186470a161944035403b8cea00ea07ac07b1c4500ee0198a7d00762a0432f8a790cee292432280f51096171c15c872910523434293877d10e607cc12c84de8b8f29e401d8bd9150103d697c803b8cee00ec4698a84807719d453c85271492197c01d88db220229dc019864514be29f467080ed01ea25b45b485cb14fe1ccc447841d1812000457e86ab14ea1efc2e686210eda083c11285c706dd188639986370c7a14442848a4705220a64509806a8b9b223c4ea8af68b971c845e282e309bd00ee46b85cb14fe223c0198a7d0cbe2a0c33a86771492191415c8a790076094c2938b6919c232842a280f109ca1dac1078cf51bf2070c4288a448b97234c2e58a83006629f432f8a850fa619dc33a8a4914f2191401d8c5b0a4e2da4670805312da241a2e5c6750b9619dc52445cb94f2212c0198a7d0cbe0ae42e586e50e42149c17182588b9700cc32292ec8b8f05c479e45c18616191c32180e101ca144439b8f78823319e408c4005800a0d2a2dec5bd0d660d4a2decab90d6e0d4a29cc4c9113913462268105094513261158ab90d721adc44c87db0992))))) (q (q (q (ReplayFast.packedGroup 6 0x43b4251836909a2163c088817f03a906de0d080bb153e113c1d68ab9111e028419b8a8f095636dc5658f67158e1ccc3f78ef7080a43b41b38511167d06865648fb30176234454f40258b6602441bc8684801f2ae405d8a9f001e009456488dd1596235c56684b10955060605d8c09153d009605d8a9f14fa009456681b7034202ec54f83ad1022204c563881f103a01340f2844103a603ec07b84591266234c565818103a244c20f2c675119e358c43a88810ac20a4486481b883a702ec1d08a9e836f19d40db81eb03a506de05d8a9f0ef21dec295812987da3272012c4b116f9003e55c80bb153e0dc416b8ac9044e2b143908025025206dc36b88d3158a2b1c3e08acd0b2a204c581912b080a0edc00788b3204e272419d86f109bd06de1878aca82532b1456480bb153e0dc4026812915961f4c7ec8053159a0ec40008a8f122a20444c18c81204e067c02d84de825319d45648ac5004a04a48648413111a234c0dc8acd16061cec0db8a8f21da10c414c8cb70a162ca431085db049a08341f48847143208c41778cca836f02ec7c58a9e825302ec54f806502522b2c7b3888d10ca10bc0d04129809a3f64566889300022a3c1a4891509060a44408883d05de1a1c8134025958a2b2401281290fee0b341608acb1fb20c82094c025158a2b2433a804d2192104c0948acb101e3f642e18acd00022a3c48a848313061ea40db8402825343243df80bb153e19d444687f5160e04a40dcc17107ae0962094c2811086065c2af81a0804b1efc5648675009a02ec54f8ac7100e123c40986d7111a104c134880b004a170c2858643049a32040b88a69048a06e40f283cb02520e62134c0bb059a0b044698acd04d217d45be426999da0fea113c2d715922ae411387bf04d220143f982cd05822b2c56382ab06432b3400086eb151d09a655c82d71592089c3df80bb153e19d4864832103ea29a40b880a1151e28546408ac71022206c5078acc844f143c447867501762a7c11390c9064207d41268a691106032c1e0876d041e18ec5cc8aca844f143c447867501762a7c1a58a6907820db4113876d10fa221439b87351412464c134900a844f19d405d8a9f041e089c0b887af14662b2c0658b9886db0d2c534850f111e02ec54f8f591aa6220c56387af223e2b2a1a5c787145d0b5e55c82d7158a223c3c1850f199e2b1c2ff86750ab6147477d832b91ae2b3216bcab911ba2b2c15480bb109619d454f87210656227444f87df0fba1a1404881830842235c16b8acd02b6114c03d895f0a2e127a195c0bb11ba2b2c20e8a9e861f1cfc563836d18e6314405e8984815f2b1405d8a9f00c62b1456380af06da31444c88dd684d303841e941258c0a198c7648644809b133402680bb153e0f6c566870304d2049437183c317ba187c6368801151e017c5638349061e094c19584c5158a1e0c3f3834a898b1b8c26280bb153e0f6c56688010c3e017c1878459099a0aa428c892d157219d428bc21d13dd0c3e223899900f6257c53484cd009a131415480bb153e0f6c566884b0dc610744818ab90cea135c5628169061d135e44f851900c61aec1888420899b131415480bb153e0f6c56686e3155a199c5f2861f00be3cfc20e891f0a4e200443686110efa070c85384de898b2b2c46e804c87b7235c026c04d07b62b3437d80bb153e2b24134812511a62b2c0008a8f0692131423e84c795fe2b12262cacb01762a7c24bccf9158d11f614b873317d5013656486e314fa0134556866704fb3cfc2938f630cb6207423e404d81762a7c53e83ad07b62b3437e86fb159209a409286e3092e2b2c3de8a8f15fe2b1413e88830c06221c6df8a530e161c1c38284c515723e7428e804d14d247547258ac6898b21e40b8824f05261cf213ec0bb153e2b2424b8acb15fe2b1413e86750e0a3b0a13eca7d092e09f455c404d8cf602ec54f804d00862b143c3856284fb2b2c56480bb04fa2a7a24bc3db090b234c56643db8dc632a456443c3896222da1a5c70b10d50c3e6368ac685df0d2451882d3940e100a134c6e3088217a42f984850176068454f41f98176028454f41a181422a3a092c8c31af22b3205dc8db159a04946bc80ba824732247c487c1188a1e7442a83b100a60f6c26240bb8e22238c4708acb159206843e98ac505a633b413480bb0fb61f6409181f921e2238c5648125102212645be88b3113e06cc212835304b625741778a7d08be1e6422c8859051608e410842ef91c606cc0f1812510220dc41e482e90f360b2417090e90efd07e6091826911c22b2c0d080bb03c6238c56482a90f862b1c3e98ac505a633b43ed88af0932019c16f8ab9113e101417781f914fa0f245a982e916161d1488742ef913e197c59784c685bf01a403386772192223c16f871c824709a44708acb034202ec0f188e315921f4c56287c3158e1ccc16987d90fb61aac09186230cee223c342871d061605dc0a5806905bf169426e8cb702e1052e4b38a46824709a44708acb034202ec0f1812511c62b2440882d319da1f6c4578ab90d7222d445981b305be048c87884bf05de052c2ea884685bf238c56481251022238456588b503421f6c3ec86b906a609a405d83c914fa117c187412395721ae40928811116a22cc0d9812511c62b243ed87d3158a1f0c5638733115e052c2ea85a52251) (q (ReplayFast.packedGroup 6 0x1fe2113c751067a18a20f8c5a111b1001e12081f1000e30fa0f6c0d901f902a60548a2a83ab21b48234181856e39e412d89e90e42085c0c041b7993221ca0c0c73110e505ce48c83c482b30cf42ee415585c223e20a5c0ef0fd104ae22f8bbe824b029434041118dc21b7a067c18f002d02ee33683b700a2106c73c80db06de21c419d833d0c6218bc27a84e7030614ec254893d061a0882050c81b10de0cec19e861d07de1de2031c3b70c6619b427a85471eee18c467980d30256231a026c46b068e1772007c04d1596018c00786630c0a02ec54f80cf076e420c0888125158a222c05086db1006234c4568acd080a403c25184a1119a1bc40d18656824b044405d8a9f076e003c03180cf0cc6420c02686050c66231c7ee86a88223003c067858f01422b143ea80a789ee2c32050c0bb153e033c0508a8f009a2b2c87680a714fa0d2403188d3159a36dc5638ef70fde1ccc36e8cdf02960a4470285811461029e05d8a9f076e003c03180cf0cc6420c0268acb07423b7c69180a7210a0444270893311a62b348078459060a208c42c411181762a7c06780a1151e013456580a70b1e43b400783b700c60cdc82083a101f23b7c3319083094e34fc1868a6902222b348078db709fa2b1c092888b1dee1fbc399895919bd049656287d509d9044602684ce814f003c05d8a9f019e0edc03183372082348c76f8663210601345658353126a074425388cd201e1212026c063001e198c30280bb153e033c31182a9210641540268a7d074214e40f691310b361382026c04d019e018c15480bb153e003c82a8acd0c3e1874092404d814e033c03182a901762a7c007866320aa420c3028623009a000454789151306067c29c81ed03aa44c2053c0bb153e125c0674063819e02ec54f80a71596131c39f800f01762a7c06780630282029c56586630c0a188c0888079060a0b94170885910aa42142648e87148a1dfc28d84fb175617ba0a0c1af0d79044608880a71596033c42580bb11ca0004457800f153e018c33186050c46132435b869509fa116447780f5126636fc35c88cd0b7a107c51d4111814e060456540a7801e02ec54f80cf0882198c425862311a62b34258845108a617d41a480a71116044435586dd19be1b6c38a870f16622cbc1528ff51b3a05cc065815908ee1d14508814105ee27b45348f530d05029e05d8a9f11a62b342298451089e225c00780cf00c6198c3028ac5014e18cc3ea81f906a6231c49284fd19162cbc43041118176234c56685f5153e114c228844f112e003c06780630cc618140aa8405115210bc876858f036e2b140538633022106de39f858f01762a7c067884b009a206c52281b704a60c347a98fef095217940e5871d044e14d45ec879110722b1a113c00f01762a7c556867b14a63ffc1da88e6836f003c067862314d202bc556850d0bf61e1c4f384770cf642e20aac0bb11a62b3454f845308a2055445640a78176234c5668a9f08a61144258800f019e018c3318605158a18cc34a80a709fa420424d8353210a216a0aac7bf001e02ec54f80cf0cc6181440d869510a611644759085131205dc2f78b8f02a9044674581f9022206dc5988b2f121623b20fcd01f01b61d1c3af40a7801e02ec54f80cf0c66198c30286230d2a38f422c846b042e08740538024819f2b2419580cf055202ec0078903153d07ae39881e590e60cf447a80b70c61033e0678aca836f18ac1c688c6822318b43a6821f118d033e46e8ac8804b198c598838d0c62167c277825b0bba0cf473c400f80c60094566800f11ae2b22007c00f155a199c05d8a9f02222b2c20e8ab900c606dc53e833709a227644e3802504fa416c47785eb103a216457180ce836f02ec54f8063001e2ab40508a8f004a2b3402688930692245424188110cce149c68e89650efd044603180250909018e05d83b7153d0096012881b116622d4012881b0222003c5568f5301762a7c228884b04a61e4455c8063158a223c7f78c810f321efc5848a450e3e21b443786810ece3384052843a8223009405d8a9f16fa114c05d8a9f0c3a003c5568111015f206c5d0852716121dfc39684de804b2b2405d8a9f015e2374565800f155a0094333861f0fda1144759852702cf116482988a0804b02ec54f8ac900c602bc46e8acb083a003c55686731812227401285a308a2114c0b388f30d0a1aec22c8081056e26545dc836f12f604746c94167883a01440e780231b1a127c19d895d127e0882057cac9001e2ab405d8a9f11ba2b2c6048afd0fda168c2288453015e1a1435d821901020c1c4cc8df912760742057c41d0842061c83b836f147a21bc19e825507de1df2031c1b701762a7c154800f155a018c39085190db2027c7ec80af080a227c012868508a6061c27e845912a2256c64b84d6815f06dc7ec8ac90552003c556809f0e421b6428c80bb153e018c0fc8a8f0e7e02bc0888a7d06922ae420e889f113a1aac01286850f7e11042298177084224441fe83fb09fa116417f829100e225444ad806b09ae17f412985b90f1e14144358167106d06de565800f155a23744248ac883430c34732821d0a7e3482088c0bb153e113c0d083ad036e2b146db8ac715722bfc5658f6706e2003c050863307422a3c08885c71b8a074e033888d0cee03941268a6b0a2904461d08337080a) (ReplayFast.packedGroup 6 0xc5c5cf800e823f224c88a4059848e2a947b5811f153a418c3bc8ca901da1c84373839315420164007411f82d2255436b899c820f32e45514033954632e45738e0915461ca412382d106e20e7c0838aa90066003c50e860d08f5041e295872918da2dac378864f1c3223e2073c6a1001d016602c8cc2818f14a452282e3106502fe3c480430cf63fea04dcce1151500ae04d802b09060d24449803311ae47f405f80e7020e09ec0638ad9058a0f0c408879e818f00ac01983490906026c05f80e7020e09ec17288d723fa224c1e180c7143a0f2c44983491ae2275a063c811026102fe01580bf112200cc04d8483011a0bbc17a89150e0e1c1444982f111b6033c12684e511ae47f406388c0819f0d2495e8868818f00ac05f88910066026c241808d05de0bd448a88db0e0e1c1417888d723fa0d244499169113a101490389d70e924af40fb409b91260d24241839d046600ac01980c7013600ac449834909060e74119824b0d1a235c1e1881107b6480c8139206813700ac8b488930692120c1cb839d017e00cc044813b03160be4178891507f6100c259818f07a6224400c80e111ae1c1438391fd1b3e026c12640bf8056120c1a488930066033c04480bf073a04ec17883fb080614940c78018817f033c05f802b112600cc046848305de0bd448a88db0e0e1c1437180ed0692047c5ff83fd091210143238c910871047e4498349019e02fc444802b22d200cc046848305de235c8fe88db05e22874149800f082a0f4c67384d9070a04b43a5860d10e60d6c0c840bf805600cc046848305de0bd448a88d705e22874149800f02e2373c1e580be819f0d240198483019e039c1728a1d03360ff42598893020e082c444811f04f607f41e981031726057c1e1419b869200cc24180cf01ce0b9444981070416222408f827b03fa06f45c9830f02bf00ac408883b23fa04c68b4879f14da39fc567411f8262047c5e041318906224c08d83cb1b9e245440883490066041c13d802b080a235c8fe889d1671047e2418893069200cc17284b881cf357409880e6819f00ac2418349112600cc1ce80cf048a357446b83770a4a0a8400c40cf91260d24241839d046600ac019824b018f080c0678403038224544088dfc817f47f48ce90af193500ae2418349112600ac1ce80bf167a1bac178824b00560d242418893073a02fc59e86eb05e2366414e806900ca0aec063811f06f209ec119819b18d21a343b483c31022071428785f8823f0d242418893073a092c634864111061cd40af800b107624542e9886a818f235c44780bf0dd60d24241889300560e7459e82f1053a0de46cc827b03360bac3468209078502fe1a48483112600ac1ce80bf04060bc41f98d5c817f02fc46b83490906224c0158397096635fa05fc02b11ae0d242418893017e31a4201818f080a0e5c1ce819b00660ddc3c880cf0032092c06382f9122a12cc38281f5032102fe46b83490906100c0c78405112600ac1ce8233033602fc0c5868d087e0f0c408811f069617e20e3cbd915ad047e019889f023e35f457740bf91ae0d242418403031e1014449802b072e0e740cd8033017e0ddc06780191d26174405c891509661c1438381c713f606420e3c19b00661d9c4478190817f120c1a4803301160234067824a8057120c1a4803300560b4c1fd402b91ae224c1a48033090602fc09882f505e200ac1fe8d49080a287448a86e3051203b40cd88af0e0a1c1c0e383cb0912373c59285ab2366195a0e3c03307a60e2c1858191913e071c08f402b817e00cc3a28191097605241a4848302620bd448a86e30336224c00788af11ae1c1c46d830b17fe16ac345802b038f0a8c11581fe8263357414e80650e8902fe24183490066041c14980be820f45ac06740bf8df6236c48a828d069200cc24182e5143a02fc0818131026a071c00540bf91ae1bec48a80bf020d082640881c5806607145778de0838b00cc0078dad0d5e00ac3e186648337120c1a48033038a082448a819b019e0a4c37d419b8692120c449819b073a08cc56c88d724bd0c3e37d89148337120c1a48033064203b410489150dc6071424183490066023417782f1051228740cd89a309761d140c8830f2111066e0198483011a0bbc17882890692224c6a4843f041200cc241808d05de0bc450e828901da2454371819703360cac1c5830f826a0c2c187432b81da373c3718707164a0c3e6488ac08413120c1a4820907b60c3c4788d5c861f00cc3a28065031e35443754209838a120c1a488930066033c10182090739033e1fd80cf080508261a4803309060b9450e81c5051a0bd40058107079204d409881c786560c3c1048017178107160e381c5122a235c05f41c789060d24449839d07b624540e381c110ad0f6e449834909060e741198ad910222e5a1ebc5d10ed101b6081806c80e31edc03887b4878b06bc04c43c38df6233a075c29708fe03aa1d8cf6b116903a633c80e88027004c55943ad8066003a1bcc1fd14410db6505827e827b183409e4083910a020a195c5e10baa1c72190cd5d0e8a0a86032818f05410c3e0cd843e85cb080c1698b3c84631cec118862685af340495a42ab8bc6002a041c7390f56020c20042a98ad615a448d42819a9a06e213ec3b71f4d09a640c8d0a84b3087473f8cfd06ce061403042558e76))) (q (q (ReplayFast.packedGroup 6 0x2fd40f184710cf6010c0f1814713ba066447082511bc614c427941b791b62b9a0a6c67b0086078c0a3814d0646238466a878715d6158c13a856500d6089426a80de829b09dc3c388e119a904060b2800e81730eec080403b807614cc3d7403b8a6607d43c385330cea36f401d85330cea28cc29888850e6a02e4864834b05820b343df8401052a05345708c5905d1053635590c918160d2a01dc3ad0c1a0de4074836d0a6606dc01d802b029a0ddc5b7414d95ae053454941b7866e2dbc52b80f70cd606da01dc03b11923344761437981d20db41de92fb14ae296401587c319462e0a074c787008603a21bbc339152a1f0c44d86ab03e90db61d68ad90c1a2dbc19b833906b72a140158a9686671a5c56f42fd8a5214ea124c50d0bf616e42b382f9189604c61a4840302d605b4005813104920ccc17e435982da0c62177c05f10550bae17582ef00d50ca61fe8887063108ee26d8f1c800f1ca4630876f02b608ec00343258e6e34e216ec2dd06d90c5644787350a121d92061c1710c72006c0fd822507a6030a16dc0e7254e003a16ace611a622ff418c42478cf22eca115c61306e9086e55289e31545077e0088abe818700bc0618398834f1ca484f915882331ca44138b78808b01140c887fb0231011602285b70ffa272a0a1c6af0c0e34b208fc7650eda1e1c4fc410781f60eba071c3bd1706000452d403390aa167442c400995ce38241de8a4d001200cc1dd83a7073e038c54d87890086064c33d85ff1ff6177c2968ded064a235c5548107023e050c8648c6e823f01747948a9c820f16ec52681930bae177c2ff87890dce047c02e8a9d0c0a041a0a2c1df05de1c7208fc67b02860ba463741078de2293433d80331df6196455180ed00b20bdc38f81df1a9d038e1dd83bd0012382452680330cce212c46b8aa901c621b40ad82e302ce03fe378821a81c7199c6098ce118ea06c483a816680b31df417184df00061552019c51d03261d3a004c0091536149c1cf8ae7074e38241dd83bd00122a6c02c82d1154a041c0198f9519c21b8c0d881a7015e2aa202ccaa51b82199c55180331f2a338408f800b00b21bbc5b480fe80b306c4526805911f600f42a280e316121dfc396823309be44dc17088b51551047e07681b10b76016447d803d0a8a150c27280e316122f1c3bf872d154208cc26f839305aa0b8442a88b50f7e2aa4449883d143a0e6443d8bce81c706c437188111036207c4268aa9101a155448a88d3015a3cda02cc0ed121a116407e881f067a02b43bf823305b60b841c983e7116a2a242418aa8806721b43068779075a206c5544009877a29347048ae7073e0024019867b00860514005822b09ca091c02c850f00ba2a7483180e30c61016602c8aa10df627dc08f424790da21c43068263075a143c02cc059155108ae2fb855d0aca177c29685d71bda1e1c5508721023e180c438860d04c6057e17480e6823f2a8439080591552245423d405995422f24552400995ce0ef4526867b073e38240218145154a147418a811f0012057c1ac83290aba3f2c2fb800b048e01642f38aa9133a223436b86430456093444192db220d0d66306864f195203fa194c0090a1e2a8427287210e9a0d5c43940099c120ef4526851d0a5219ec0218aa500ba2a7430280090e421dc43968aa10f0e3f2c2b184e50bca18b431888531bfe168c4f04009954a098c5738e09077a293428e805d153a1814294867b073e010c0a28535067a0ce419d835706b20024544862f0c6225f4272859f09f615744e68c790bf617dc0a78aa321da002c14b81bc823f2b9c70483bd149a2a9433d839f0086051428e83150a52006c0398aa10e42047c02e8a9d0c0a32241318fdd067a0d5c35485dd0e9a31e405e837509ca2a8c3588739010a0b3c271411f803614046e581710bee002c123811f15520ca44ce43158cf60cd40b0807315421c8413184130dae1aac65f8aa68423084418a42a38cd21f220b7c33b02dd0a8623682a284ab176415041b5839a06d2038c25500e10d3e0328e04802f19fc00b40198cfe00620bac67f02e90cae33f8586864319fc2c6400f8d4e003a18cc6a3001d05b60b6800e85f70bec00743178afe003a187c6cb001d05960b2800e82d705ac00743098d9a003a17cc579001d0bd637c800e85e31bd400742ef8d92003a176c6c7001d0bae362800e85d31b0c00742e58b06003a169c575001d0b3e2c2800e858b15f40074085810a003a15dc617001d0a8e1e482e8854319ec684429d911a17020a1c679028506d637481b4852722345354281878e22ea127c3b70c65092e4458f78809319d40244243876e116a115c17115e101be22a806e8413206c3d341ff91161ec20fbc88f09b907764468280838b0d3c45c41c18cf207720dec3491461066e0448242832319e4127418b8cea170a0afc67510bd04ee30c861482631cdc167412f88de0c62088c34f022104b6184817080e7140c7e5405995ce3824123839f143a234c0398a8880672b9c70483bd149a2a94019867b00860e7c09783491512016455488d300e701cc0a7405982c2091c02c812d0a020e4c7008a9c825f2b9c70483bd149a2a9401982470cf6010c1cf811f183e04b41c9839501da21f443a887f20c62a740b4899d0bce1b5c4d9812f01ca140402492db071504b622082ed04ee) (ReplayFast.packedGroup 6 0x1b5c44688970b8e05245cf80ad040105260398aa914ba2adc56f843d150d02b60bb8623015a2e7c2208551122205c43238719033a05243068da50dce1eb434581991e22254436040ad82ee01cc0658f050abe19442608b9f088215441fe833506d20dac15a860d1b4a1b9c27588730f5a06641c887270d020d4c0568f108757011c1e49274827b0f2456a8adb027a2a1a023c6d70576011c1d58ef70e661fbc20184271bb60454371881106321edc0c782bf086d0eae15d86d7111a0eac20184271bb61b8c18c832381ce3c1419143ab808e0aec36b888d0b8e04042138ddb0dc60c640c680e682030aec08081651e9e0c2689c8318808f10e402342798576065c0c783eb0c95011e18482bb008e0f4436b888d16060dcc5c7880508763c140b2801d0c96080438385090eb21d8c0738589011a0cbc13c8427075636dc25e443b85760c641f5913886130c2421cc403083f080421383ab1b6e107a201c6d7111a0dcc87643098dae223458187bf06120804213840312c11056782831886130dcc40582a50f7e0f541848aa115522a6c5528a7715463a04391874b042e355c5d08403078f0b745ab4309861229e45278773156d0c2620f837310160b04152848f0f7e0aec0398415080611042d48309066a3c1463883c70c8d100e201841f94ae2a0456d80f724d6344a20ac4030aa2126c20d885510b63ac440b85ed150e0d4c13744039db23b446eb8723116a2eb46db84e90e9620b42438a59042e241a1ffcadf08922a521f7d18d24ea11245ce41cd839a2e7c55441cd8942073425141cf973e29720e6c1cd039d0fb687d8ab70a461b946c442d5911a0aec16a8646809b4a941ed8ab71552297454c81b500990fae0078e6106310a36146844300de005a1f3c3db23dd0b5644682bb05b60b54321404d8c1a2b7c56d8ad523de1f047128b050d2a13a4134804c87b70f6c551802115490f6e3738b9f17ba4a440108a94862f0fd46d241ab862e06aa1d5c3ab15290f263738834878f1c1c7a780e68553011c3c5827884f70914017411b8e46046a088c27b02222aa213dcad50c4623840d68ae08237386454c411195aa1c8c30188730f260e040888a731f12046a088c491066e2a1c19e8ad50e460444107874b0f82046e46e8ade822305c41228ad518d61c8c15d879303ce221c43f8883041a09ec08883eb02360e741e580ed14ba19ac62182a911ba0ccc3d243818ada0e02088c72305761e4c0b881e702222c0c3df879f0f460aa40bb87ff06650e6633a86d715b604b456a838519922c0a1c2c1710c0610141c280cb049a142c8768397892238321c2c36906de325c2488337041e29cc0e28a86825b2b6c4708c1f0fde04b455b86750a1e18ea096cadb025a3bdc20287ef10f2238460f8aa902e2221c43f86030cce149c2a085430caa19642f286e301da0e1425184a908820c345398225064a31a431c8200870b072c08b91550e390de6065811d02f229721bbc1b3206d073e0e788cc86e70aec1b68f05001e0c642d3913886db0aec323864b0e0e169c07340a981520372137c44b04dd0d8e52c8c4514ad0d86405834b911a01ac6a68647032e22b2184c00f169e0ffa0c6c309057622344328ef7031a0c8e7a7864a863b0b9407342ff82ca05a42e2816c82d30b3c39c87b4807705a401d42cd8c0e3ce42b942c3852e20fc3db423f8ede08fc39585dc847f1dbc3bd8779047e0fba14acd1b11661e6445a42778e66078c0d7808704ea10a42a7427583c60bac12882c521e202d40354251a5fa32dc005808505ea039a0d7c2e5069e32dc12141999046228a039c3a700e5051e3da82c500d5037e4f68d5709f902d60b2855f033a021406f82cf001d025e43c8373010901ce0cc8ae7012e2df457388e1150a110497d8ae70932381c1cf81e3028e01cc0008a75016a153c25f88db063a48b463d88b300be255c410891111f2067c0d7800b09d6090e1758085036f0b940d5c2f101cd02d6542884b016a4bec7038ae7080a43c444e87bf11921ccc0d5854920ce0eb41628caf245906ae878888f0cee05342888171044a1db2039c07315d10536214842b03ed051e5738097150a41cc00081b31c0e094c5738499028e3dec10884631246256a0a3c8b1150a00040d98ae700e62d0c24c88590bd623e4170807323862d0a05ac07316864bec573839f250205341218b5d036e48b40f18251088212fc47082ff150a1f4c7f080b51162215205aca850fa6216c2f6814700be0d8c1b08355084a1e6c3a5825b035606bc43680b50fd5094657388e1036e48b445b81b7245a1bc41218b5d036e48b40398b4325022a147f08e0704a62b9c24c88b510462eb422c895b09fa1f4c108885b0bda0d4c212889c845308a4108419984862a0a0a6c4052502090c5ae814711c22b9a0a3cd6d150901ce97d8ae700e6025e46d8a8680e722bc04b82431c0e2b9c1cf88e10cf6010c0f1814717ea05346f1878700e609d41129192829b381c021867b073e2b9c0f1814d0bf62fd407681470a3a152c161806b01ca418c2a440979c0e2b9c1cf814d0bee19ec0f18199012e2dd412840979c0e010c573867b073e078c12188e10332051c06582511bc614c47e58549012e344463b4199808609da0a6d2fb0486381c0218ae70cf6078c1cf81b7245a05340cc8277811241120ccc0430cf6)) (q (ReplayFast.packedGroup 6 0x22342018ef7160610ec0b28b8e8033006400e86030576017c056839715a9017e0b882bb11061b5c0e6829900be074c1e88b29156e18fc56a401d803219dc36b888d02f2190c07284e51e9e007416d83e7160e171c6a38437057e0d2a00ec6d7111a006433b86431e9e05e400e8065114e0a4c1e44065862e49d200ec6d7111a006433b8643008e3d3c1f5800f0dc60bc400d90ed115214141b692b524e9006e4468b03076606f200cd2a5003a006415d80ad1552307c56f8ab715aa29742488a9904fa0fb415c8c37080e30a41da8e290fd61d0c397825b09fa17b4182885a8033007400c86d7111a01a400d84051a8e019432590cb0982019c4088da51552307c56f8ab715aa29742488a9906ce09f41da8217186e177429d80611f520dd2033c8a915d9019600e801b1a8e065c43185150115006e00c801d00d24a9436b888d0b8e2c0c033817700ca1efc0a480cb0c96191c8658719003606740ba8089033e0a6c3aa88111b4a2aa456f8ab707da214c42a85ed1199052600c801d00d202b4080caa9183e13fa056c6e70215022e00e86d7111a02b45548c1f0922022c54c40ad803a006403492a5173e4aa46c5408b880e31c2034c6d7111a01a40458d47086e2c1c15f834b0c9644e420a408b832e063c3258f4f001d01a636b888d009a3d3c0c68308809b0b6c10980e6803b0064023837107aa013400e888302e20a6402f840521da10c4594858f10223694034405f853224442208b9f156e26c456a401d803201341ea8793254a011c1b886d7111a0074581840521da10c42c78069173e02b40658f0510c63edc50c832d014602343218f4f0b5a022c83e800b0e3a16ec37188b300be3dac0808a22811711043c9808b033e44a4389839f06d221c46c586e71b4a2e8c8cb805f033204064a7856e811b1b5c38c87170e0e0232056c04706e20f5400c804d111a1b5c00e8b03080a43b42c780690862192c5f680ac80d34a945548c1f15be2b5452e83ed05721c844c080f500d102b67a78cb706924a9405689ab0ab102b61f988450ea90236581843121da2234782863d1f6e0cb44a485770016020e24081c8803b223400c8047009a0d2436b87bf0fee2c1c59587f501063c140ae864b219613947a784d5133e023400e87a9052e1c5c38382aa811b1d5464683fa81071efc1a4832d0abe0ff4197822f0106110444481cf12ea0e241de82a9173e2aa455b80ad15a9013636b888d080604042e340198dae223400c8149009a08540e68fbc8033006402682bb0dae223438383230875006602386d7111a0d240e6801916061c5c201821509ca192c0468009876e002210ad2a523de1b9c6d284eb1b16183402f8e831d9a343428f8fdd120e0d8a046cb0321da163c2188405111a3c1431e886314322524190808d0b7635742208068839b0aec0b8806f03431b9c16b406f82222b6a00cc48f008e1b5c44688a9003101a64ba81cd039d00661a4801900d216d43258f051432085200cc34900d60b0420081bd00de3c1486580190355011e46988dd056a011c33b80730dae22340d08adf150e0cdc1378ad506161e4c1d582d5870a0e642e384e513d509be33b82d483430ad4023867700e61b5c1d081a104de34d4100841f07571b5c0bc80cb01ca3c7c2e3426f848e09bc15d4247911a091c45389de874319dc03982d58f5e143c0c88b8f0c75068602386770dae06840dfc3db05a906861d582b5008e19dc36b888d02f2091c32180e521da0d8428088ad05820d4407081bf051a023469881a0856b237415a434b9e9e42443dd42b5808e19dc03986d7111a0ad43c983a11dee10141fc8d3506962b7c1b480cb0c8e1924272812c86971b5c0238677056a0e841fc82010696107e5cf82ba86971b5c77b8d470fde1ccc09d867702f20d2c070828f0f6e204408a43f98fde3bdc039839121da144431d43a1856a011c08780730c460fe45548a87066e107c1008a990742101c617836902fe138448e80a8883f19dc36b888d03a6171c583840506d2032c323824d13f605c47a7900687f30ad402386770dae22341e882011bb61b8c5cf83eb85763d4407343d18cee1b5c44681d30526171c58390ed06da1b9c680817101c205e21b6c2c506da0f2665b80e0856b011c33b86d7056a49d41d5839107920b521d5c3c905750e464468643053a14443ac89de856b011c33b86d7111a0ad4185cadb23de04447de42b5808e19dc36b888d07920aec3218f4f0343039c3718834808f2374023413da1da0d441b08ff91605011e09e8793008e19d403986d7111a068456f842703ba191c103c24d09ca0e620d0c1a1027a011c33a86d7040e22340ee864704df05c43738d0083bb3c141378197085e28640ee426f8b8e157c03281dc834304f402386750dae223415d864313661404782800f06320b9437182f5001606846ed84268343100c1a88db4827b011c33a86d7029204f43d7850f061605c41268a191e0a019c20f83c9086a0fe20a4c6d7111a0aec32189b31e0a0faa023c8dd008d02b60d08a72808f0eac02380730dae4a940568ef7080a05245548a5d156e2b7c5438ed11f9a03dc19b83ed06fe3f3c13790a70d0102b69528047015a05245548ad514ba2b7c54384271da2093c15c83ed01ee112c87684591886163c12d420784022e7a0a4c6e7040d02b695283ab008e) (ReplayFast.packedGroup 6 0xd94251810103a100a644b8062803b004c0178a9b0052019c00e8201151211745528f7d06e200640ff8a9b0f22094c057401d802600bc54d8029025a369400c8a9d025a181c1ea8067154a2a6c33688230f5a0072033c7330fde00640a388b48053006454e8aa5112e2a841d88029151211740338f7d09ea19b43028ba118fe3694139901f08b2254435f80611f51019e22e8aa500322a7445881990cda181479f8c8f1d322c14092402995420ec4014900306e20f545528019153a2084411814111f100a61d8900314ee118400c8a9d11621814014402f8026052409b844f08a21124229802f0032028c0ff8a8b00ce094c3c840a38032499c228844908a604b46d2801d825a1ccc3f784410f26204441081991ac61d744a78cdf1dee43b42c7801d014615ba0a4c137005e0524009415382ca01aa0a4c44f08a2114c40d81490032499c0a98aaf0c0a1c845b88a4502c311ac0448c1a82a7499c3c9889702a62e8403d89a7120202bc293886f190219840aeccdb0fc9054e27a860502a50566196800a82a72e8480f845900c223aa0a4c0191556400c55d414790221edc3da926303760af466f81fd116e1b8c5cf80ef8e661fbc0b480ef010a0bec18c4137826e22d209eca1710b104e62f788cd10b504de40d802e81df2c1c0a3402f802600640178a9501de1fbc3998cef10221ed49318ce9037503be1db8019002600bc1ff80ee805f006400981370882114c2a884510692367409c802f1b4a04b2017c34915662afc56884f5157e19b444b91d918ea3a1c6d2901f07ca265c35f858f21da00bc0354139957e22c418f41378032004c09b8975025904de1db80ee825b1ccc3f7888b035e0bb40888251058a43b2077c793112e2acc55f8ad109ea19b48418e870e422b445598b63066202f415788d88027004c0778adb252230e2077c0ef24e9044617688ac82031ba40d18c9081df006400980a1102a25844b7918d102a03ba050caa507fe30e456f401180222aec391874b043e085c0724013a4ea0064009831705da4634004923f07ea270c088888b256a30e430e8ba10dc6110422780e7115a43b42c7812d156202ec0508101015d04b65d089c30c3a11ac27e8a0d06a639e4090ca45011104460e38ab28203336c59040e7971e22a40b2832881ab13f40698680819b2a9430f8a83090e0cdc095834101f21bdc495401387aa006444b92670012308408080e7019a181c009886f0e46289c37389ed1546288c13e8e7906a5004e06a887300262d8c1af8e9881cf0024073872315462ac456b8abd0176018a080cc2115422b3c5578ad115763a0c077cf170c3e27b430e80bb141a024a073d26701aa086c00981df16c613d415b92890c0a168c0fc88c681ab1d2c10f821701aa03945588c011579039663d8db7102a0f8c0d983c681ab0cc455f40cd957a008455f40c3810a0d62046c20f1299022e06680ef0241022619d815880df4104188406982a6324a032c4451f25013620d8060809314742e540479fba089a017c16507f9007639c857b0f69006e17f816b106d006646988dd008e1b5c00c86750826006c441887f02e20074287824d085a00bc0c88a3705e601ac31c85fb03f626dc95e825507d100be00c86750dae0074287824d0076006c0b8887f008e104c1e98f05143200bc0cb82031dee100415d860307b612445b78ada803b006c15d8603003200740568aa9183e2b7c56a84911532389461490a90731007600d80190cea1b5c00e8065183e2b7c56a806f02220b5200ec01b02e20aec43f86d7008e006433a801d03422b7c037811103ba081a00ec39f04f6382200dc0470032006c36b888d0cea190c28089b30196104c080801d01ca0384024804d0b8e2c1c39d828f053e1884106404d80321b5c33a89b3008e006c06581bf0201007605689b31e0a1b5c18c86e30215006e36b888d0cea190c280850b13661ebc20990ed1606007412380e501c204f41b0801b051a0b2c16385f705e2039c38e823b027204dc2b1871b0f19007644686430a02142c0ee8f050279006600e82bb00d202b4034804d0cee007400c8aa9183e2b7c2488a99080e0da4065864909ca48a40964069809a19dc00e81710032011c36b80691c12019493a87ef1dee32dc31d85a721d901a60b8888710fe220c1e58245044a0e5431c826d207e28dc3ac827080cb0aec02fc6e705ae05c2026c01d02e2079c15d8019008e4a9402680ad1552307c56f8ab714ba124454c83ed036a101c7e6836900be38a2026c2bb110e21fc06187ef00c9007600c80470dae223400e804d0cee04ec0bc829d0c86058407080e50eb21d843a9851121ea07dc1068287057e0e3c95e849303b21802026c01d254a01340568aa9183e2b7c55b8a5d09222a6430682b9080e30a41f688731f9a0da40f7805f85461a0415384fc809b013400c805f111a1b5c00e8ef7080a4a945548c1f15be2adc52e849118e2149c1b484e501aa150c2a08379022617ac2f684a30952196c0d988cc809b011c00c805f0e66223436b801d009a0b941b98ef70fde0dc408586e30632063c125806b0f220afc12987b71022211c45a82d1253e06cc03380af1549019e05783fe80bf007493a83ef1871007600c86d7003a19dc1c8401d911a011c00c86d7003a01943f78ef7085e43b4218851103ee0234325401d8dae)))) (q (q (q (ReplayFast.packedGroup 6 0x2868428a16811b198c0198859014e17bc841898902820b8422c402183e60dc4182830d0176251c19e8680802300840568021001a00443f787931116004c00c88970222101405080cd103603945448e451a4e1e1c04640cd80322a747c58a8c81432a9455f8a9507fe027606d88b6804300340088013025a211408040118032027400880a11d022a8c5528a890c0a27b40108db70dfe253c3948b6f148a0f6461f40a1813a0f6c04e80190022028430289ed0c3e187427e8945129e0fd461c8cef25221ca45b78a450ef6283461f81f304fd027604e8c5900260034014884105da222c95a8c390dc611040738111085e43b42fd850d0b720be416980c30262082c08f409d862e2b5c00680291116004c176884107ea4ad461c87290dc611040738111085e43b42fd850d04920b4c2dc402980e600340098029019a02745548a8701de1e1c08640ef953223144a6409d819a0e6c100800d0052004c08a8ddb10221b8c5cf87330fde1edc3da888b05da044416282e5057e01ac077811f032a063c95881fd063207244a6887f013a154c2ab8144819b003401487930e7e004c29a8019112e04b40668aa915862b7c5438663066e39e41be905b16d211644c489a10202204447580fd0fca17bc6ff41018e661fbc445875d0f6e337c08f89a51ded034619b866313e23ce4396849d0bb90336014800d025a31642a88974805300640148a9d040a2a8a014c01900522b6c5618adf0b562a1c33186970e5232e43bd8b71124e1dbc1ee80cd02c642743a840cd950e3b7c477402980320fd401480cd138620d43028a450dde2df430e926b08d602245b7402987ea00a2066cad723b23acc06640a38366055203fc4a700fe128a017c40b095205fc0c18b30801b003460f800d00322b5456f8aa90026028c1a68ac30cc6322439085ab16e214d401780b7860a427c20d80a68147207c3908ac30cc616ac686824f005f2b0c33185ab18363f7401780b7063500960a08101094d0036012800d0032028c0688a9d154a2a8402e8a890c0a2c147be87ad0e422f1c3a8834704c503460689297116903463c980d10032046c4b740a38da23dac012800d00323b5c3c9861f02161b9c377881b0c0a2a5458288310e4213f4439894f068e1d440518680814f00cc09e406189fa11641a98061014d046e4e18da50c3a2e8427e894f08d61c843028fdd10e6089c04480a389de134c3a485970ae100961ea8019004a2a74550805d1ed61c84813815b00b7181445a87ad13e20552012c00d0f26225c01280a300b6002407240fd8b42168c63f40e58cc629144e1860513da187427e846b011221cc73c872d11d61a0430d8b2f0b46060205dc1f30481016e051802500322aec4e1890f01761de2026c45904b2137c02d804d214d02ee459861d008f193c02340a39036009600c8abf15a24764004802513861c843bc8bcd008d009656886631a1a3f7430f88310e42089c22c83e508d627c443990631252009419e81ec80cf0bc400540119d4225ba006c011002600640068adb15aa16ac08d400d814614d400680bb1546086c03340bb81762af454992910012101c45b86e701b711e467740bb801a14d405d400d95ae476400640bb8f82019a051caa11d062bea033c8151166311442985bf0b3217bc4c48ea307b625fc2c940538676137a01ac59101c900460098019002200d456d8adf0f822b5201ac8970032004c008800903be086c29a803500a6198c5678e830f8e1f144e189ed0c3a377427e8459210239e406d893f13120dbc19d85ef1fde0882029c6050cc61f043eb87d503f227b430e861f164100d6302866315ae2b443e687cb1fba1aa40fc825b118e1b9c177401187aa14d48b4801115522b6c5618adf15aa16ac34b8c1f0cc647bc813874b0d2a07a410f8053006900461fa916900ce21540088aa1159e09a44e18db70ef21dec00482270936429a008c3f51b4a45a400881231545019e1fa916915ae2afc5688eb318362d84459833b043e1bc460282dd16d5018e7ee8c6b01c900d6712802f89de198c19e808911ea11ac0a09082802300d400886630c0a215442989c3060a4214017401180222af201acea10012093c30288231042164430f819908d6116401280db01a613b2017c695139d00a65f48a7a803b21cc1fb8b62802700a400c801d15862b7c55b866d1552004c2d589e51ba6149c0d88661005e00d418d8cf3203e15042a180a502261aac2f58ef7119a101403188fb126600f40e883c10951018e4868459089603f201ac02f0882006400e8ac3156e2b7c00980291ba603b439987ef1116139427381bb0eca1e441358261072608045438469025900be00e801915862b7c55b80130052149c3308dd313ca06c42d587330fde19b4554802f09ca498c18d8cf3203e15042a187b5014a044c35585eb10223bdc4668b09148a101439684a50bba292a017c01d00322b0c56f8ab7002600a429386611ba627940d887330fde222c3368aa903761d9410787911666307c66f80bb18523bdc54c8405025a12841f688cc8053007456f802f003200d456a8ac3156e19b455485ab0636407c0a08029144e307c1278fff0e12034c1f683e10fd6233449c8b6303a20d94254402f803200d456a8ac3156e19b455485ab0636407c0148a27183e093c7ff870901a60f843f5893916c6) (ReplayFast.packedGroup 6 0xbc56e8dc30eae2f1c5be8d61194a22cc26181b3081e013447c402f801a1e4c53890791daa1684390815b013e188c42588e3154e187c22389a90fc610641838081071a00bc08e825e823f00343908ae1013e482c0be88b3116a3d4c0d98226823700344398e19066e0d6a06ec29510b1022e3ec90ba80df1b9c849404980022a52021c00d154e2a5c9498339080e33bc5ee80c50a5e0b64349895b00dd00f60068a04806b0084342402f80a208641838cdb06de12a419e81d1123a0372010c18703120dba00ec60700a900660068019003a2aec5608abf15fe1f4c54e890f1cfe047c533401d801a006400e802115a6481c004800d15a600bc83386ce805f2b440068aa115a6227c35b87ed20e62e8434e4021803200740108009007a00341d6860715ba2a9c644802e804300340048021006a2bfc4ce8aa8806b3f845528adf0a321c840ad88aa80430034004875715ba2b840108cef006a046a017ca01005d00f60048048803b236c00684990032010c00e8ad3155e2b4456a866d0da232a4659800120e60f3c45a837507460f841a981b311fe25c449c86ed01be118c3ad87991bba08fc2a2848b007a0e9c04540df916a018617091c2803b0074021c00d0032126429a804300c22b4c5688ad5000232cc83983cf0da22df41a988b3036625ac03c80df08c501e603c8f7b014d010e006801900e602e41de89930cf6078c0eb8343008626bc07680cb0c0a198c18086310a3a13942ae85f70bf6002c140806b032e11d2030c49900920086006875715ba2b8481388b50d2222cc3908c89013e06cc2e48061004239ec47c411f9012039a086cefb18c22dac17087508033006455d890f021a047c933800d10962b040928aaa825b21cc7ee833d00ae096c4c7853b0be213a42908540824b027c0ad8fe10a4e008c3078611178a21c407f864d08b222840e18b1311f60ef401e410d8032243c07e8abb021a047e46b8ac2821b0034560810d0a323f8408f88711626096c091c66b02de22f208fc15b10e60cdc19e800d14f62b047ee8001151a06b455e809f1fc2146408b811f1812226c44f8a9d0f7e101400d8b52823f1a144b9818711c6325c54e861f0ea2172a08bcfdd013e3f8428c80010dce25e45cf825b0c9a1a3c29d84cb202104360068ac10a6a14647f0810d10e22c4c080c60f0c220402086c00d00462b02080c05704b625f429d84f91865008e04f815b1fc221cc7ee87ad066e0cf43a8864d0cb2172c2aa821d0776008a00cc8d700322b54080810c822b05945f3801a82231adc2788c86821b00345698aaf0cda18142938eb30f5a385c4b680f1021a238c550800913a222aa086c2e3021503c633686051c2e374c2938cb3077a3ddc07884e70a76241c12d89d105c5040600c8ad5001a14d456986050cc632cc080872b0e5a03f41c389d100ae27844be84fb0c610406006860515a6198c3d680011d6604040858bcd1062016c3bd410b8c0a21cc19e833b13e2089c2aa906282030034331860515a621cc19e833b13e21eb40008a9119663acc06c8c0d1eee0e1c82e86ab11ce13042618e1b148a0b8c3be86e31856377411984df01860a9412982308033006400ed267003a1c8408086051fb900760069279156a144c390801c803303f4024801881fb238c00440498b221c8433181008033003400c88e3029d0066006872124f2280457080fd0b2221cc0ad87ad066e0064129804903250066006872114e241e400c40fd8a6a00348d980fd15c229741de810a81fb46cc07e8cb31fc2181475987ad0c99042e2c8872102033f846598c1d03d6096a07ec00d2366296c93c83bd01b21c844398b3106760cf496e815b1a5e13bc20780890d0224dc23588fd179a01047c6812681df18141c389ed0f5a0d4c45584fd025629da073c001151903960068aa113fa2b4a06dd1d9220503360768233175d02ee15c88f8806b1f046358034815b0c7418c816b0015028623584fd0bba0d4c3568b2e80c71f04031400d91c2003204ec33b067221bc5b4822708d603d43be8b731c6202ea046c0fd13d210646ca402f802e00bc7ee81e480ab3ce41418872805f21bc513827d1fba1c944f081d506d50036469800c8053101c04e402598da2dac5e681b318360cec1138efa80431ecc753401993b6103a00bc6070d6241ea006c8dd0019004e0b582f50631004600b8fa4801b002400680130a6a00640088aa915862b7c3318021153200a40468b69014229cc1868055005e00946408fef0066029c63185ef088a287a050c787129a083c4744055903e198c5b4830d005e009422c89331312028402a8409027212a415b81d104be0ac408b877720c5028612d80a101fa3482046c7ef1532198c4458897022210142488e7906ce083c4a681bb0f0e13945398c7f1cb6231c07e90851a4100a600880211532006456186630b562b7c554802906e2004c29a8adb06661ca458d8b6f16e229145068345068e02343408305061a42da010c01900222b0c33185ab15be2aa4014800d0e7e004c29a8897015a00843c9810116d2204452280cd14e60c346408fef006617bc4c5898d12d202240ae40cd8e661fbc44587871aca1a22010cac30b5602b43318adf0a6a2b6c1998b6f148a2c6c5b48a0d00420232056c66315be14d40968adb06661ca45228b1b16e22834046802116dd)) (q (ReplayFast.packedGroup 6 0x1aac7d28085015902465268fff191613943558ccf10f202b2047c5ff017d00a6014813f009900a602188e30122019c0288021011e00a2048c00124762a245468387025a3acc44e86b911560adc1598e47174e06945e68a1a8087238c00380450c46010c0268aa9156e107444f800115fa2a642d180c915b6199c0d381190fa21a145898b65012221c41bb80f48087238c0038045008603240628047016e2f6403e40c58192011406283d50c461cfc4258b4b026608dc11a81090e5220940ed8efb1386089a099cc610213006c55140c985d20aec009888f01921ccc3f38837112a05a457240c585d20aec009888f018a04243fd816504f20c6437182f1114a002c1a48db482131e14174888f027a0c540b6843a818b0324099404391c6001c02286230e7e212c02181090f260502021c067008e008404780430252153430f80c50cce3acc614825711410506000801b151104f63c283248273223c29b4137a1e201ac14481bc8213000421940bd821202f2073c0e700a104d63d68cb3025627c44e88644826722543c287e702660c541a841338f0a223c3f38bd7064a05c2051cb6b18da028c63040238e72008a064c2bb05d2004c08a81b702b1003600680c881c700340714131801a3842015c00d005504b60068db2825300341324125801a1d5a091c00d13e9047e00691ca82130034084411d801a123208bc00d24f1040600687a081d7003494740e5801a1a42070c00d1b75033e00686a4818f003450040bd801a28e205bc00d241502ae006929c813f003496e408f801a4a4a040c00d24b901fe00688e480fb003456c4071801a2a12033c00d154d014e0068a5a80a30034560404f801a2b72026c00d15c1011e0068ab4806b0034569402f801a29c2010c00d152d001e006800715a600bc568907300420eb4045897906ea0f841a98939006a2a849038afd095e1834522808910e60d9c02a8919076a0c340d28a3a806b236c010c00d000e2b4c0178ad100022a4483980190c462b5436885b111662b3c37180471542013c30e8afd0d561f6403e82bb006a1a140568319059e1084010816d0e1a083c39d819a808f00345688ad50da22b4c45986e30b622b3c5be844100022a4462c82bb007b0ba401a80ad059e0b1414b804c805f235c00388e3005e039201ac2bb02bd00be0068793000e238c5508ad315aa212c00c86230035008e07089fa8037302457e85a3000212ac759861f179a13f422c894f12a225a449987e100a2020415b86bb03a2099c335856e801f21cc5b880c70111001e00c8623000e0eb4007801b004625e40298fe1154a02ac57e894b0fba0dd4023841d043a3b544f783670cea02242748ab28047001c007801b004600341298aa715ba093c39083ad0c1a3864439811b1fba2a5c19a8337150a224c241802f0df60f0c6bd898320061dec348819f0a5602dc01a402f8906224c5ff89c08047003456e8aa70e420064538907919ce00f48168faf23fa08cc11c84e5150a224c2418349143a033c1ce83d3026a040c12689830e0a233a00dc8db000d003e46b80078032188c00d8253000e003c0298adf005e008c66940538e423f843e98cbf0da6273444e80bd042e062411589728047188c00f82bb05d2008a026c3511e35008e00680011c2206b47ec8ad70e4201342128b651626227c44e8de310e200843df8023041e197c2838667038a078c24a82f707160b3c39c81ab04a101367ec85190e423f84226825b06ea04040918873202214a4044400f801a001c00d80190c46238c3908327001e2aa4000838115fa302454c87dd0d56013415d81150d0a004c18c8b65106e0bc454380eb0015013657e87dd0e420c9c129897901560dd44a580478e4218347ee8873066e02242948bc505c60902007c84b04a6188c00f82bb05d200bc00081ad15122a8c00981150632003c37182f1059e22dc0058351145100be04f85190e420c9c01789bb08a602444f9807e805f1c840ad809f00cd007e390815b011d001e006872115c2006c129809f02b6001c0178aa7003e2b743ab8b7d1ac222cc0d9844f00a6013200fc00d154e1e4c425801f0e42056c04f861f0069007e390833b042e007c13e836716c21d340c281f0806b1c841138bc50252172a017c00d0e422b8404f88e315ba1d5c5e48b7d116606cc0234007801a2b849058ad902fa22cc45a81b30eb6253c0ad846b16e636940038226803700bc00c86231fc2006c5398721043a1d044e680351552107460489ef06ce008432f867510e21a1455b8b69025900d6539821d139a0ab200dc02f1fc2047c00c862300363f6404f851914de08740388cd3181201f401a4071803200bc08f801b1fb229bc006821d0a321c840ad8fd9000238447f08623011e0aec1748125001a087476a84e50e4239fc3df86230c86093443b80cb19fa2e2c1b7811d1bc61014408807116a5006e00c88e30a321c840ad809f10963f843118117043a006c092c65f1b36040639081250202008a08bcfe114c6187c033cc090c9a11641d484208037000410e8cb51daa27bc3df84e51512023c15d82e90026006c321831910ba019a047c7210c1a21cc19e811680fb01f4047825a817702ec5cf411f805e0064311813322d239fc0d68a6c823b1c845848a4513fd00be006872115c241e4538801919ce3b5404f815b023e) (ReplayFast.packedGroup 6 0x11b41a483d50932021c55f91d9191634bc3558039002602144888d63053210ac0d44013802606dc005403987aa0b4423e88f917dd008e0068005017201241ea800714de004424c81e300462afc8ec817b075a2b7c0ed813515ae2a0c39982a1085610a46fb81af04e9008e00680b9000e29bc00f8b690c1a008c54183371d7e21cc1bb83ae804719dc0f182a111b6053402f8ade803f223c33b81e3075a0aec174814d02720a8444a8a2c800b003424c800500e60e9c1de8a59003e0b245598001152a236c56f8eb31f82028c05a8ad6803f003400283bd14b201cc008801915a2188c33b81ad00022b5c54a88db069211b456f801f00720aec0eb803d0dc6008a002c2530022003424c80070e7e000454a808f14b200fc40480d902f632cc1d68adf000a47646458eb3070e3ffc355806b00de149c062406f89f6055c4be812712761bb2035c4c10a52386c32c86e301da030c12280b0800b00340bd83ad15be32cc52c80070e7e2a0c19b812b1aae01ac0028111016e024a002c3a51aae04ac19b8cb301b201bc400882f0b920014436860b0c121e0411e8a030441001665980d9181a18c443986b7000a02ca05bc82f02b61dbc436872b08ae01ea037c3e508d624e447f8105186900fe006806f007d00ee33a803a80df00340478a590022000400384991d66021c0378091817620c46d24087801a2a5424c82bb05d207d40098ab3232e03fc77d8ad7036e021c005803d05a21b8c98488f9116d023e006803f001a00440008a95000e023c404817b01222a0c19b80db016b0f340f182770fe637dc175842b01690246047810f001a00440008a95000e094c16491d915663acc8cb80ff0cb2059c076883117be02c2047c10f001a0044000800704a619dc01d8ab300722a0c0958d571d66465c0b3403995662a5424c837108da00e437186ef1b62028c15d803d15ad00460068507001a004401fc8db15bd0046087800d002202e402483d514de001c24c81db15ae023c5418239136a04ac6ab828b08d60c4c47f825d0cce00fa047c1e30cbe11b415084ad085643c43338df70daa0b7c559813b1a0e105a008c8db001a024403983bd14b2023c00c86671566070432f81d706862b443908adf016e183470991e908da21cc1ab83550032188c0068519240627fc2608011071502de0068adf01220ef452c81e300e6023c00c866715660e7c056846d016e1b8c0c590f10a9e009205bc09100e611b432f800d077a296404780190cce2acc174841303ae008e17482bb256a0b5c45981b700462044725800a815b003404bc001026102460068007012212b433380e91565024632f8a5908e619cc01d8ab2811f0b243338ab280f70e8c1ba894300f5020e44988bf005501e61d1837506a6250c03c807b8442099c2ee4079847a1dbc1bf80f30ca501ae211889d056e254a02dc34f00d5011637886ef11f238b411b8f3b20e629143bf853d081e2c4c03c40438d5e2cbc00e404186a6237c06e402d8e6611b41a48beb052200943f8830f0a220b1420685b8804b054c25a400d81fa0032007c00f0759006e5408ab1005a29b2007c07d0c1a1ca408d400d91ae0094003873f1096238c0068041001e010c60486af00362b0a007c73f109601145548ab7083a18342938667113e227435986b516d2304c374805b08d613f403d845906a626b43e789d1001d016e20e81a705c627444894045808a188c39f884b003501167e08a9a801b238c0128007008a003402683f115510036022805b00ce01443738b9f1d660034459845108a614a43b8816080b7212c02280430e7e25dc021801b9b4a209400d404380ba05ec54e4041809a3f0402340299f822a2a012c0290086001c0128ac3009a238c554841d0b5614e43318c09113a1aac35c804115b61ca411187cf16de266c04485291f3a19640d88b710de501063df873f10961e4c39981af04a2335c48982c5059e002c1528c6305ea01ac22080c10185009601483d50086001c471804100b6019c028807d0e52009202dc73f1096023c02d841d19662bf46048bcd0a5e168c4828913010627b4723810f1435016e02e8aa3070e1ca44128eb318360cec19e8cb310ce016c12d82fd176d023e54e8abd083a2bf460488670c3e168c342818706d20cec19e810c8107295c48982b7174d010600387e7005206bc3998cd70016067c47181150086212c048806700a2045c0638eb3179a0f942238459132e263c47d8041008e04a46e9896d0cc217c42a084e711aa241c038808300a501060638067000e1f9c0d7873319ae002c08a8783008202f41a480830902027c7d284e507ad010629a80c700a2094c047804100a6033c04f80d70b3e1afa048c7e7035e1ccc66b800b05ea04543c9873f109602fc0568cb3012e02dc33e80910192302457e86ab0d6e244c11681cb1c8d032654d8a4d0a4e18144f680c592da03c204bccb324ce1f9c0d7873319ae002c17a81150f0a025c048831901060bac15280ee815b1cfc3c987e7035e02fc3998cd7022a212c3c180ad016e024205fc84b00362a72048c7e7035e002c17a8090816f1e4c0878083196602dc20e8afd18122f3429785a3122627b44e8810a816f32cc02e8a6314ee26d40774083865a002c17a81d90206020a056c7830bfe1f9c0d7911100160bd40478091822a02442558c090882))) (q (q (ReplayFast.packedGroup 6 0xdec439881d020e0dfa001c8db0032000c002802f001a013c0088053077a001c092804d116622d40d9801b00e231645d0800a80370ef419b8239067e0a2c0a58c3c8033000c002800d0031001646d80030022014c3358005001a013c1de8007024a013408f88b318b22e840d9800b00e203dc095876f1ad21a64113400b809a0f54027849906e2002c051807c800b236c001801100a60ef4006804f0042094c0038499024a013445988b5160215340d9866b1742001422c804712b6262401d802507060142009c5a113d1004646d801b07aa0034001804f002202e4003802f0932049402688b3116a06cc3738ba106f6028c00980708037003400180110033236c040401191b6004400d800d0006013c092804d003201c45be88b3066e06cc22f86ef0dce11ac05a8a450ede177403e861116dd0066001804d0022006c006804f0592011c6e080ff18b2047c5d08013801601f2008c00d000600d446d81250022400c0234011800600340278019000e006c03988db024a01340088035079a070446d804d07aa018c03e8c590025006e001801b11b6013200fcf3908d1006e001802100360034027801f01562df200fc25306e20b2400280468037000c46d803506720034092804d1c1a004625b80e4800b03fc2a680ae80070014001807306e2003405c83bb077a004400d802311b62974306801f15aa0b2493a8ab70cce149c7cb8ce120e625e45b4896d0dd203b402c80b10d1a1cac119877f1022207c38080a1012a2022011c00518b2004200dc01b0002236c54c401b8022000c0398023003500966ff821110b1008e05c800101c60b24014401b915e02b2008c003077a02e4039800d075a004400d8a5d004602d416492748047006c00180050d9e007e39083de80270ba415d8013036e36bc03a81368037000c0398011077a02e40028371073e16c47ec801b1036017c45a401b88da006452a8acf05760ba401e81e300261b8c0978daf0412009403a8aae80230eb409f83ad00060014039800d1036025c65486f10dde02e41b884990002038c16488b51516018447c400b8e6611041ea849906e20d2401c88f913921efc0d7912900160b140b584b4800700441ea80070e7e001424c90730036022c4bc8c590046096c1ba801f12fe1834522808900aa2dbc439803f0082000c1df88db0061000e001837501120f8449083a312860d4c4b58a5f044201bc03d80f9005a2e2a020c00306ea02241f089210746250c1a9896b07aa1cfc24c8253044201bc03d836b10120294670802d14f203a4524402d81523f44233401f803600440028c59004625e4045907306a6194c00f88db150e29cc07d8410803f0014008800711b6007a011c499000e0f5462c8979011641cc1b8834908da236c306835304b60dd44b5891712fe008c539802d148a3d4c04485dd16de0a1401f846500821b9427e8303046e0b9a020c60d1f2e01045b4852b0cd61dfc32e80cd14b9010627e8303014d00fe30680770dd20544787402d90221a5c3298d630e661ba45f58f9702860a4455b8ac3219219d444781b8804725e4839808b000e236c1d1894306ea0d4c306873f04a6007c522808900aa000c110807b06d6297405282c919c22ada00fc00d10221a5c32987330dd23e5c0a18ab70076202200dc00500220f5424c83ad0082006c539801f150e104419b837b01f6026475f401f875a006c0208a73000a41cc00880070e7e0d24236802d158616ac65983cf0046198c12d805706ea25f400f8f53148a02242ee89e1165e0c6c1b484fb113227946e981b10095007e1d688110d2e194c6b1847d0e66067c5f5800b0522090a00dc041000a0044003873f001a16c440d8b7d11661104371801f06e2006c1bd803e80370aec174803d03ea006a00fc81b0b620f5439f8499003e00fc40d8045116500fe8398a6719660f3c522806e803f206c45981b30dc6110400f82bb05d200fc01e81f51562295c2fc92a51d6629144e98d1c80830eb400290730022001c39f849904a601040358895150e2d9403c8ac3079e27c4395806e80f30eb454383d5111e0aec1748a2d03ea04e455b8ed114ba4c240f081b3013101ae1d68005000e0044020825320e61cfc1a4846d005a2b0c1e7866300d6291461d806f87460dd44a1808918361cb44f0822106d501ae1d688110d2e358c23e80b5010a004c355869e805b11b41d6800d05760ba40fa9275156e00f401686671699010612990730932206c5be805f02562d9402087d9079e226c484885280bf206c45981b30b62094c83983d5093200fc404802312ba25ac10884630dde198c06f8c3b014d00fe40d88b303661b8c22082bb05d200f40fa8ab10bf20b840574033866e01e2011d073079e32cc1a94011800a1264008800114c2008c69a8a7504723afc1bd83c51879008e24c8371004500460038005001a0044019808b1a6a000479c8b1320e629d423483750c1a2a2c068803b01cd00ce1b880050932008e46d80228023094c0028499007e34d41d68023162600048398a991d663724008881b1a3608a4019403f875a12641b88023800241cc54c8ba110362df445986f111f23dec170877b0efe21bc2938b13014d004640d8d1b0081001624c800d0022001405c8a6f0092001c1ea802314b2359c46d8adf03b63acc56b8091001a2a0c46d8adf1d66) (ReplayFast.packedGroup 4 0x144303801b0f261ccc00a80c716d2005c0128405080e1064010848306920b0c1e189111022260c036819f013e004c4754025801a002c027802300320eb40008051018e005c5b486070036000c0048007002a1ccc3c9873f11260dc445780250042120c16183c31022260c0cf88eb011a21bc4c0809c804b00641d686070006002419c8e1900d2019479c83690e5a035200dc019001a048c08080eb0eea046a005c0010046003400c83ad001622bc2d5841d00060024045889f0d6a41cc57e8cf906a6096c1ba8011126a25fc522808910e60d9c02a8919076a00fc1868a3a801725dc55f40018046000c00c8009000e0dc41d6800d111e006c000804f0042101c19c860d06d2003c4398733002a1e5c0348065041e1db4272850f008e04a43338ce10a862da405281130aa9000600c80030012001c00d80230016006420e80030012001c1d6808b113e1ad4000889d20e600441ba860d148a02247b8836700aa032c10780a50772026a005c01900060024003801b0015008e00180190012001c1d6800d00ce2a94045800120e625e4544837500362a7408e805d20ce2cc41ae804280370d24001802b0906224c1d6888f1ba2020c0b88a0f12223e9441e80e1031e0cac02d40198006003403f4011804e12bc0c183528017003402440058472)) (q (ReplayFast.packedGroup 3 0x34005804f00e20cdc007860d003e00543998005008e00dc017400b80160064004841d0006000457380070e7e0eb4045889f0d6a41cc57e835306ea004449a81211e720d9c0b9830d11ee12a40d283b503a1002e00c800d00022a0c19b8009083a000c57380070e7e0eb444f8b130d662bf44de8e3512250026001800115ce001c39f8019075a00340338aa514ee0cdc0458b1320e60dd44bd8009153a0474021801d0cda034c16640098032000c033800d154a0004573907314ee0cdc58983ad1e72022c003873f0c1a007c0028a9b14c600cc0748a4c8003006444983ad001a000c00480070e7e008c000800b009e) (ReplayFast.packedGroup 1 0x2000c5738019075a0024002800b00a201c4303833720b6031c5b4837d01a211aa002c00300022b9c0038019075a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307197 : (runProg 6 (evenMask 217) (s2307197,get4 s2307197 0) p2307197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h26 h43 h51 h52 h58 h59 h60 h61 h64 h90 h107 h112 h125 h128 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2307197 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2794,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z828 65),Z3966,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1479 u125 125),Z2060⟩,⟨⟨(R u71 Z303 71),(R u121 Z2938 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4072,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1572,Z2278⟩,⟨⟨Z503,Z3359,Z503,Z503⟩,Z1168,Z1721,Z2424⟩,⟨⟨(R u6 Z647 6),Z3663,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1347 u59 59) u155 155),Z1890,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2814,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z868 u2 2),Z3988,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1497,(R Z2112 u107 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),Z4095,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1609 u64 64) u160 160),(R Z2323 u125 125)⟩,⟨⟨(R Z550 u140 140),Z3417,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1198,(R u51 Z1749 51),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z688 7),Z3810,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1376 26),(R u6 Z1924 6),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z2853 u115 115),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z919,Z4012,Z919,Z919⟩,Z1534,Z2163⟩,⟨⟨(R u65 Z408 65),(R u128 Z3244 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1093 70),Z4121,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1640,(R Z2355 u48 48)⟩,⟨⟨Z576,Z3491,Z576,Z576⟩,(R u57 Z1231 57),(R (R Z1820 u52 52) u164 164),Z2547⟩,⟨⟨(R u71 Z727 71),Z3910,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u60 Z1393 60),(R u7 Z1968 7),Z2754⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 Z2896 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z4034,Z981,Z981⟩,Z1553,(R u43 Z2225 43)⟩,⟨⟨Z451,(R u128 (R u112 Z3306 112) 128),Z451,Z451⟩,⟨(R u7 Z1127 7),Z4167,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1684 65),Z2374⟩,⟨⟨Z612,Z3551,Z612,Z612⟩,(R u26 Z1280 26),Z1849,Z2583⟩,⟨⟨(R u112 Z781 112),Z3944,(R u112 Z781 112),(R u112 Z781 112)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2004 71),Z2776⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2801,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u65 Z835 65),Z3972,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1483,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z311 71),(R (R u121 Z2945 121) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4077,Z1032,Z1032⟩,Z1578,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R Z524 u107 107),Z3376,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1176,Z1727,(R u112 Z2468 112)⟩,⟨⟨(R u6 Z653 6),Z3689,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1355,(R Z1901 u69 69),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u51 Z2819 51),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z3992,Z884,Z884⟩,Z1509,Z2126⟩,⟨⟨(R u1 Z376 1),(R u128 Z3199 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z4101,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1613 u64 64) u160 160),(R Z2328 u125 125)⟩,⟨⟨Z554,Z3427,Z554,Z554⟩,Z1207,(R u51 (R u43 Z1760 43) 51),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1380,(R u70 Z1940 70),Z2730⟩⟩,⟨⟨⟨Z190,(R Z2858 u115 115),Z190,Z190⟩,⟨Z935,Z4017,Z935,Z935⟩,Z1538,Z2167⟩,⟨⟨Z417,Z3255,Z417,Z417⟩,⟨(R u70 Z1100 70),Z4136,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1650 1),(R u112 Z2359 112)⟩,⟨⟨Z580,Z3501,Z580,Z580⟩,(R u121 Z1255 121),Z1828,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z735,Z3918,Z735,Z735⟩,Z1407,(R u7 Z1976 7),Z2758⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2904,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z4039,Z990,Z990⟩,Z1559,(R u43 Z2232 43)⟩,⟨⟨(R Z471 u90 90),Z3318,(R Z471 u90 90),(R Z471 u90 90)⟩,(R u71 Z1139 71),Z1696,(R u43 Z2395 43)⟩,⟨⟨Z619,Z3606,Z619,Z619⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1860,Z2590⟩,⟨⟨(R u1 Z795 1),Z3950,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1455,Z2014,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z847 26),Z3978,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u26 Z1487 26),(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨Z315,(R (R Z2998 u90 90) u124 124),Z315,Z315⟩,⟨Z1039,Z4083,Z1039,Z1039⟩,Z1583,Z2304⟩,⟨⟨Z528,Z3384,Z528,Z528⟩,Z1186,Z1736,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u70 Z668 70),Z3742,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1368,(R u6 Z1909 6),(R (R Z2698 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u51 Z2824 51),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z897 u90 90),Z3998,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1517,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u1 Z383 1),Z3231,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4108,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u128 Z1623 128),Z2336⟩,⟨⟨Z559,Z3446,Z559,Z559⟩,Z1214,(R (R Z1797 u107 107) u115 115),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z704 7),Z3866,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u60 Z1385 60),(R u70 Z1947 70),Z2742⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2869,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z950 u115 115),Z4021,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1543,(R u43 Z2185 43)⟩,⟨⟨Z428,(R u128 Z3292 128),Z428,Z428⟩,⟨Z1110,Z4149,Z1110,Z1110⟩,(R u1 Z1659 1),Z2363⟩,⟨⟨Z593,Z3519,Z593,Z593⟩,(R u121 Z1261 121),Z1836,Z2568⟩,⟨⟨(R Z761 u48 48),Z3932,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1424 u90 90) u124 124),(R u71 Z1991 71),Z2762⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2928 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z4046,Z999,Z999⟩,Z1563,(R u60 Z2239 60)⟩,⟨⟨(R u43 Z478 43),Z3322,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u71 Z1148 71),Z1704,(R u43 Z2401 43)⟩,⟨⟨(R Z628 u69 69),Z3611,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1322,(R Z1876 u5 5),(R u51 Z2606 51)⟩,⟨⟨(R u1 Z804 1),Z3954,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1460,(R Z2035 u48 48),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z856 26),Z3982,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u26 Z1492 26),(R u121 Z2098 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3178,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z4089,Z1048,Z1048⟩,Z1587,Z2313⟩,⟨⟨Z534,Z3390,Z534,Z534⟩,Z1191,Z1744,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨(R u70 Z677 70),Z3749,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1372,(R u6 Z1918 6),Z2707⟩⟩,⟨⟨⟨Z141,Z2836,Z141,Z141⟩,⟨(R u51 Z907 51),Z4006,(R u51 Z907 51),(R u51 Z907 51)⟩,(R Z1529 u90 90),Z2148⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4114,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u128 Z1631 128),Z2348⟩,⟨⟨Z565,Z3472,Z565,Z565⟩,(R u57 (R u26 Z1223 26) 57),Z1803,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1389 26),Z1952,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4028,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1547,(R (R (R u43 Z2194 43) u59 59) u171 171)⟩,⟨⟨(R u26 Z437 26),(R u128 Z3299 128),(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u7 Z1120 7),Z4160,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1676 65),(R u112 Z2368 112)⟩,⟨⟨(R Z602 u5 5),Z3525,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1272 26),Z1841,Z2579⟩,⟨⟨(R u112 Z772 112),Z3940,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1439,(R u71 Z1999 71),Z2767⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z2933 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z4065,Z1003,Z1003⟩,Z1567,Z2264⟩,⟨⟨(R u43 Z490 43),Z3328,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u71 Z1155 71),(R Z1715 u2 2),(R u112 Z2412 112)⟩,⟨⟨(R u6 Z638 6),Z3633,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1339,Z1883,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z814 u145 145),Z3958,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1468,(R u112 Z2045 112),Z2790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2796,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3969,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1480 u125 125),Z2064⟩,⟨⟨(R u71 Z308 71),(R u121 Z2942 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),Z4073,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1573,Z2280⟩,⟨⟨Z506,Z3372,Z506,Z506⟩,Z1170,Z1722,(R Z2434 u107 107)⟩,⟨⟨(R u6 Z648 6),Z3665,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1348 u59 59) u155 155),Z1892,Z2685⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2815,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3989,Z872,Z872⟩,(R u26 Z1499 26),Z2117⟩,⟨⟨Z368,(R (R (R Z3184 u58 58) u64 64) u190 190),Z368,Z368⟩,⟨(R Z1056 u69 69),Z4097,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1610 u64 64) u160 160),(R Z2325 u125 125)⟩,⟨⟨(R Z551 u140 140),Z3422,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1200,(R u43 Z1751 43),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z691 7),Z3811,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1377 26),(R u6 Z1925 6),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨Z187,(R Z2854 u115 115),Z187,Z187⟩,⟨Z925,Z4013,Z925,Z925⟩,Z1535,Z2164⟩,⟨⟨(R u65 Z409 65),(R u128 Z3245 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1095 70),Z4122,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1644 1),(R u112 Z2356 112)⟩,⟨⟨Z577,Z3495,Z577,Z577⟩,(R u57 Z1232 57),(R (R Z1823 u52 52) u164 164),Z2548⟩,⟨⟨(R u71 Z729 71),Z3912,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u60 Z1394 60),(R u7 Z1971 7),Z2755⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u128 Z2900 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z4035,Z984,Z984⟩,Z1555,(R u60 (R u43 Z2226 43) 60)⟩,⟨⟨Z454,(R u128 (R u112 Z3310 112) 128),Z454,Z454⟩,(R u7 Z1129 7),Z1687,Z2382⟩,⟨⟨Z613,Z3598,Z613,Z613⟩,(R u26 Z1281 26),Z1850,Z2586⟩,⟨⟨(R u112 Z784 112),Z3945,(R u112 Z784 112),(R u112 Z784 112)⟩,(R (R Z1452 u61 61) u157 157),Z2005,Z2777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2802,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z837 65),Z3975,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1484,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z312 71),(R u121 Z2977 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4078,Z1034,Z1034⟩,Z1579,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R Z525 u107 107),Z3378,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1178,Z1730,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u70 Z661 70),Z3690,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1357,(R Z1902 u69 69),(R (R Z2694 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z892 u90 90),Z3993,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1510,Z2135⟩,⟨⟨(R u1 Z377 1),(R u128 Z3200 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1065 6),Z4102,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u128 Z1617 128),Z2329⟩,⟨⟨Z555,Z3441,Z555,Z555⟩,Z1210,(R u51 (R u43 Z1763 43) 51),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u7 Z700 7),Z3823,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1381,(R u70 Z1941 70),Z2733⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2859,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z947 u115 115),Z4018,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1539,Z2168⟩,⟨⟨Z421,Z3256,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4138,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1653 1),Z2360⟩,⟨⟨Z586,Z3505,Z586,Z586⟩,(R u121 Z1257 121),Z1831,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z739,Z3922,Z739,Z739⟩,Z1409,(R u7 Z1977 7),Z2759⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2908,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z4041,Z992,Z992⟩,Z1560,(R u60 (R u43 Z2233 43) 60)⟩,⟨⟨(R Z472 u90 90),Z3319,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u71 Z1142 71),Z1698,Z2396⟩,⟨⟨Z622,Z3608,Z622,Z622⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1869,Z2591⟩,⟨⟨(R u1 Z798 1),Z3951,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1456,Z2017,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u51 Z2807 51),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3979,Z849,Z849⟩,(R u26 Z1488 26),(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3038 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z4085,Z1041,Z1041⟩,Z1584,Z2307⟩,⟨⟨Z529,Z3385,Z529,Z529⟩,Z1187,Z1741,(R u112 Z2476 112)⟩,⟨⟨(R u70 Z670 70),Z3743,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1369,(R u6 Z1912 6),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z4001,Z898,Z898⟩,Z1522,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u1 Z386 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),Z4109,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1626 128),Z2337⟩,⟨⟨Z561,Z3469,Z561,Z561⟩,Z1215,(R (R Z1798 u107 107) u115 115),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z706 7),Z3868,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1386 26),(R u70 Z1949 70),Z2745⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z4023,Z951,Z951⟩,Z1544,(R u43 Z2188 43)⟩,⟨⟨(R u26 Z431 26),(R u128 (R u112 Z3293 112) 128),(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u7 Z1113 7),Z4151,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1661 u161 161),Z2365⟩,⟨⟨Z596,Z3521,Z596,Z596⟩,(R Z1263 u90 90),Z1837,Z2570⟩,⟨⟨(R Z763 u48 48),Z3936,(R Z763 u48 48),(R Z763 u48 48)⟩,(R (R Z1427 u90 90) u124 124),(R u71 Z1993 71),Z2764⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1000,Z4047,Z1000,Z1000⟩,Z1564,(R u60 Z2243 60)⟩,⟨⟨Z480,Z3323,Z480,Z480⟩,(R u71 Z1150 71),Z1705,(R Z2406 u48 48)⟩,⟨⟨(R Z631 u69 69),Z3612,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1333,Z1879,(R u51 Z2607 51)⟩,⟨⟨(R u1 Z806 1),Z3955,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1462,Z2038,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u51 Z2811 51),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3985,Z858,Z858⟩,(R u26 Z1493 26),(R u121 Z2100 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z4090,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1589,Z2315⟩,⟨⟨Z535,Z3412,Z535,Z535⟩,Z1193,Z1745,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R u70 Z679 70),Z3750,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1373,(R u6 Z1920 6),Z2712⟩⟩,⟨⟨⟨Z161,Z2840,Z161,Z161⟩,⟨(R u51 Z911 51),Z4007,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1530 u90 90),Z2150⟩,⟨⟨(R u65 Z402 65),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4116,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u128 Z1632 128),(R Z2351 u48 48)⟩,⟨⟨Z567,Z3475,Z567,Z567⟩,(R u57 (R u26 Z1225 26) 57),Z1804,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u60 (R u26 Z1390 26) 60),Z1958,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4030,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1549,(R (R (R u43 Z2195 43) u59 59) u171 171)⟩,⟨⟨(R u26 Z440 26),(R u128 (R u112 Z3300 112) 128),(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u7 Z1122 7),Z4161,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),(R u112 Z2369 112)⟩,⟨⟨(R Z604 u5 5),Z3545,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u26 Z1274 26),Z1846,Z2580⟩,⟨⟨(R u112 Z775 112),Z3941,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1440,(R u71 Z2000 71),Z2768⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2934 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z4066,Z1004,Z1004⟩,Z1569,(R u112 Z2267 112)⟩,⟨⟨(R u43 Z493 43),Z3351,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u71 Z1156 71),(R Z1716 u2 2),(R u112 Z2416 112)⟩,⟨⟨(R u6 Z641 6),Z3635,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1344 u59 59) u155 155),Z1884,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z821 65),Z3961,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1476 u125 125),(R u112 Z2048 112),Z2791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z832 65),Z3970,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1481,(R u57 (R u43 Z2067 43) 57)⟩,⟨⟨(R u71 Z309 71),(R u121 Z2943 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1029 u5 5),Z4075,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1575,Z2283⟩,⟨⟨Z512,Z3373,Z512,Z512⟩,Z1172,Z1724,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u6 Z650 6),Z3668,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1350,Z1895,Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u51 Z2817 51),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z3990,Z875,Z875⟩,(R u26 Z1500 26),Z2122⟩,⟨⟨(R u1 Z370 1),(R u128 Z3197 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z4098,Z1057,Z1057⟩,(R (R Z1611 u64 64) u160 160),(R Z2326 u125 125)⟩,⟨⟨(R Z552 u140 140),Z3424,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1202,(R u51 Z1752 51),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z694 7),Z3813,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1378 26),(R u70 Z1935 70),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨Z188,(R Z2855 u115 115),Z188,Z188⟩,⟨Z926,Z4014,Z926,Z926⟩,Z1536,Z2165⟩,⟨⟨(R u65 Z411 65),(R u128 Z3246 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z4133,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1647 1),(R u112 Z2357 112)⟩,⟨⟨Z578,Z3498,Z578,Z578⟩,(R u57 Z1234 57),(R (R Z1824 u52 52) u164 164),Z2551⟩,⟨⟨(R u71 Z730 71),Z3914,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u60 Z1395 60),(R u7 Z1973 7),Z2756⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z2902 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z4036,Z986,Z986⟩,Z1557,(R u43 Z2227 43)⟩,⟨⟨Z460,(R u128 (R Z3312 u124 124) 128),Z460,Z460⟩,(R u7 Z1130 7),Z1693,(R u43 Z2393 43)⟩,⟨⟨Z616,Z3602,Z616,Z616⟩,(R u26 Z1286 26),Z1851,Z2588⟩,⟨⟨Z786,Z3946,Z786,Z786⟩,(R (R Z1453 u61 61) u157 157),Z2011,Z2778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z840,Z3976,Z840,Z840⟩,Z1485,(R u57 (R u43 Z2076 43) 57)⟩,⟨⟨(R u71 Z313 71),(R u121 Z2978 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z4079,Z1035,Z1035⟩,Z1581,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R Z526 u107 107),Z3380,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1181,Z1731,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u70 Z664 70),Z3691,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1365,(R Z1904 u69 69),(R (R Z2695 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2821,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z895 u90 90),Z3994,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1511,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨(R u1 Z379 1),(R Z3209 u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z4104,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u128 Z1620 128),Z2334⟩,⟨⟨Z556,Z3443,Z556,Z556⟩,Z1212,Z1773,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u7 Z701 7),Z3824,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u60 Z1382 60),(R u70 Z1944 70),Z2736⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2862,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z948 u115 115),Z4019,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1540,Z2169⟩,⟨⟨(R u26 Z424 26),Z3257,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1103 70),Z4139,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1655 1),Z2361⟩,⟨⟨Z590,Z3506,Z590,Z590⟩,(R u121 Z1258 121),Z1833,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z745,Z3926,Z745,Z745⟩,Z1418,(R u7 Z1978 7),Z2760⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2926 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,Z4043,Z995,Z995⟩,Z1561,(R u60 Z2237 60)⟩,⟨⟨Z474,Z3320,Z474,Z474⟩,(R u71 Z1144 71),Z1699,Z2398⟩,⟨⟨Z625,Z3609,Z625,Z625⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R Z1874 u5 5),Z2592⟩,⟨⟨(R u1 Z800 1),Z3952,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1457,Z2023,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2808,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z850 26),Z3980,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1490,(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3050 u107 107) u115 115) u124 124),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z4086,Z1043,Z1043⟩,Z1585,Z2309⟩,⟨⟨Z530,Z3386,Z530,Z530⟩,Z1189,Z1742,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u70 Z673 70),Z3745,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1370,(R u6 Z1914 6),Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2834,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z902 51),Z4002,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1523,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R Z391 u137 137),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1074 6),Z4111,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u128 Z1628 128),Z2339⟩,⟨⟨Z563,Z3470,Z563,Z563⟩,Z1216,Z1799,(R u121 Z2522 121)⟩,⟨⟨(R Z709 u143 143),Z3897,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u26 Z1387 26),(R u70 Z1950 70),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z4025,Z952,Z952⟩,Z1545,(R (R (R u43 Z2191 43) u59 59) u171 171)⟩,⟨⟨(R u26 Z433 26),(R u128 Z3294 128),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1116 7),Z4152,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1670 65),(R u112 Z2366 112)⟩,⟨⟨Z599,Z3522,Z599,Z599⟩,(R u26 Z1270 26),Z1838,Z2573⟩,⟨⟨(R u112 Z769 112),Z3938,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1428,(R u71 Z1994 71),Z2765⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z2930 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4063,Z1001,Z1001⟩,Z1565,(R u112 Z2260 112)⟩,⟨⟨(R u43 Z481 43),Z3325,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u71 Z1152 71),Z1707,(R u112 Z2410 112)⟩,⟨⟨(R Z632 u69 69),Z3613,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1334,Z1880,(R u51 Z2610 51)⟩,⟨⟨(R u1 Z808 1),Z3956,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1465,(R u112 Z2039 112),Z2787⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u51 Z2812 51),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u26 Z860 26),Z3986,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u26 Z1494 26),(R u121 Z2107 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z4091,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1595,Z2317⟩,⟨⟨Z538,Z3413,Z538,Z538⟩,Z1194,Z1746,(R u112 Z2483 112)⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,Z1374,(R u6 Z1921 6),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z2846,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u51 Z913 51),Z4008,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1532 u90 90),Z2158⟩,⟨⟨(R u65 Z403 65),(R u128 Z3242 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1089 70),Z4118,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u128 Z1633 128),(R Z2352 u48 48)⟩,⟨⟨Z574,Z3488,Z574,Z574⟩,(R u57 (R u26 Z1226 26) 57),Z1806,(R Z2537 u115 115)⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u60 (R u26 Z1391 26) 60),(R u7 Z1965 7),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z2890 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4031,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1550,(R (R (R u43 Z2196 43) u59 59) u171 171)⟩,⟨⟨(R Z443 u2 2),(R u128 (R u112 Z3304 112) 128),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1124 7),Z4163,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1681 65),(R u112 Z2371 112)⟩,⟨⟨Z609,Z3546,Z609,Z609⟩,(R u26 Z1275 26),Z1847,Z2581⟩,⟨⟨Z777,Z3942,Z777,Z777⟩,(R Z1449 u157 157),(R u71 Z2002 71),Z2770⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u121 Z2936 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z4068,Z1019,Z1019⟩,Z1570,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨Z495,Z3352,Z495,Z495⟩,Z1158,(R Z1718 u2 2),(R u112 Z2418 112)⟩,⟨⟨(R u6 Z642 6),Z3641,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1345 u59 59) u155 155),Z1886,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z824 65),Z3962,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1477 u125 125),(R u112 Z2051 112),Z2792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2800,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z834 65),Z3971,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u26 Z1482 26),(R u57 Z2070 57)⟩,⟨⟨(R u71 Z310 71),(R u121 Z2944 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z4076,Z1031,Z1031⟩,Z1576,Z2287⟩,⟨⟨(R Z522 u107 107),Z3375,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1174,Z1725,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R u6 Z651 6),Z3670,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1353,(R Z1900 u69 69),Z2689⟩⟩,⟨⟨⟨Z88,(R u51 Z2818 51),Z88,Z88⟩,⟨Z878,Z3991,Z878,Z878⟩,Z1505,Z2124⟩,⟨⟨(R u1 Z373 1),(R u128 Z3198 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z4100,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1612 u64 64) u160 160),(R Z2327 u125 125)⟩,⟨⟨(R Z553 u140 140),Z3425,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1204,(R u51 (R u43 Z1754 43) 51),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z695 7),Z3816,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u60 (R u26 Z1379 26) 60),(R u70 Z1938 70),Z2729⟩⟩,⟨⟨⟨Z189,(R Z2857 u115 115),Z189,Z189⟩,⟨Z929,Z4015,Z929,Z929⟩,Z1537,Z2166⟩,⟨⟨(R u65 Z412 65),(R u128 Z3247 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1099 70),Z4135,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1649 1),(R u112 Z2358 112)⟩,⟨⟨Z579,Z3500,Z579,Z579⟩,(R u57 Z1235 57),(R (R Z1825 u52 52) u164 164),Z2560⟩,⟨⟨(R u71 Z732 71),Z3916,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1406,(R u7 Z1974 7),Z2757⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z2903 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z4037,Z987,Z987⟩,Z1558,(R u60 (R u43 Z2231 43) 60)⟩,⟨⟨(R Z468 u90 90),Z3317,(R Z468 u90 90),(R Z468 u90 90)⟩,(R Z1132 u151 151),Z1695,(R u43 Z2394 43)⟩,⟨⟨Z618,Z3603,Z618,Z618⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1852,Z2589⟩,⟨⟨Z792,Z3949,Z792,Z792⟩,(R (R Z1454 u61 61) u157 157),Z2012,Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3977,Z845,Z845⟩,(R u26 Z1486 26),(R u57 (R u43 Z2078 43) 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2980 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z4081,Z1037,Z1037⟩,Z1582,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z527,Z3382,Z527,Z527⟩,Z1184,Z1733,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1366,Z1905,(R (R Z2697 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u51 Z2823 51),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z896 u90 90),Z3997,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1516,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u1 Z382 1),Z3211,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),Z4106,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u128 Z1622 128),Z2335⟩,⟨⟨Z557,Z3445,Z557,Z557⟩,Z1213,(R (R Z1796 u107 107) u115 115),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u60 Z1384 60),(R u70 Z1946 70),Z2738⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2863,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z949 u115 115),Z4020,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1541,(R u43 Z2181 43)⟩,⟨⟨(R u26 Z427 26),(R Z3263 u125 125),(R u26 Z427 26),(R u26 Z427 26)⟩,⟨Z1105,Z4148,Z1105,Z1105⟩,(R u1 Z1656 1),Z2362⟩,⟨⟨Z592,Z3517,Z592,Z592⟩,(R u121 Z1260 121),Z1835,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z751,Z3930,Z751,Z751⟩,(R (R Z1423 u90 90) u124 124),(R u71 Z1988 71),Z2761⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2927 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z4044,Z998,Z998⟩,Z1562,Z2238⟩,⟨⟨Z477,Z3321,Z477,Z477⟩,(R u71 Z1146 71),Z1701,(R u43 Z2399 43)⟩,⟨⟨(R Z627 u69 69),Z3610,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R Z1875 u5 5),Z2593⟩,⟨⟨(R u1 Z802 1),Z3953,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1459,(R Z2033 u48 48),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2809,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z854 26),Z3981,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1491,(R u121 Z2096 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3158,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z4088,Z1045,Z1045⟩,Z1586,Z2311⟩,⟨⟨Z532,Z3388,Z532,Z532⟩,Z1190,Z1743,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨(R u70 Z676 70),Z3746,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1371,(R u6 Z1915 6),Z2706⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z905 51),Z4005,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1528 u90 90),Z2145⟩,⟨⟨(R u65 Z396 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4112,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u128 Z1629 128),Z2346⟩,⟨⟨Z564,Z3471,Z564,Z564⟩,(R u57 (R u26 Z1220 26) 57),Z1800,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z714 71),Z3898,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u60 (R u26 Z1388 26) 60),(R u70 Z1951 70),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R (R Z2883 u64 64) u184 184),(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨Z963,Z4027,Z963,Z963⟩,Z1546,(R (R (R u43 Z2193 43) u59 59) u171 171)⟩,⟨⟨Z434,(R u128 (R u112 Z3298 112) 128),Z434,Z434⟩,⟨(R u7 Z1118 7),Z4158,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1673 65),(R u112 Z2367 112)⟩,⟨⟨(R Z601 u5 5),Z3524,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1271 26),Z1839,Z2578⟩,⟨⟨Z771,Z3939,Z771,Z771⟩,Z1433,(R u71 Z1997 71),Z2766⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z2932 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z4064,Z1002,Z1002⟩,Z1566,(R u112 Z2262 112)⟩,⟨⟨(R u43 Z484 43),Z3327,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u71 Z1153 71),Z1710,(R u112 Z2411 112)⟩,⟨⟨Z633,Z3632,Z633,Z633⟩,Z1336,Z1881,(R u51 Z2613 51)⟩,⟨⟨(R u1 Z811 1),Z3957,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1466,(R u112 Z2042 112),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u51 Z2813 51),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u26 Z863 26),Z3987,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1496,(R u121 Z2109 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z4093,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1601,Z2320⟩,⟨⟨Z540,Z3415,Z540,Z540⟩,Z1196,(R u43 Z1748 43),Z2488⟩,⟨⟨Z686,Z3757,Z686,Z686⟩,Z1375,(R u6 Z1923 6),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z2847,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u51 Z916 51),Z4011,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1533 u90 90),Z2161⟩,⟨⟨(R u65 Z405 65),(R u128 Z3243 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4119,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1634,(R Z2353 u48 48)⟩,⟨⟨Z575,Z3489,Z575,Z575⟩,(R u57 Z1229 57),Z1812,Z2541⟩,⟨⟨(R u71 Z726 71),Z3906,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1392,(R u7 Z1967 7),Z2753⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2892,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4033,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1552,Z2223⟩,⟨⟨Z448,(R u128 Z3305 128),Z448,Z448⟩,⟨(R u7 Z1126 7),Z4164,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1682 65),Z2372⟩,⟨⟨Z610,Z3550,Z610,Z610⟩,(R u26 Z1277 26),Z1848,Z2582⟩,⟨⟨(R u112 Z778 112),Z3943,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z2003 71),Z2771⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u121 Z2937 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4070,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1571,Z2276⟩,⟨⟨Z501,Z3353,Z501,Z501⟩,Z1163,Z1720,Z2422⟩,⟨⟨(R u6 Z644 6),Z3661,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1346 u59 59) u155 155),Z1889,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z826 65),Z3965,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1478 u125 125),(R u112 Z2054 112),Z2793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307197 ok2307197)
