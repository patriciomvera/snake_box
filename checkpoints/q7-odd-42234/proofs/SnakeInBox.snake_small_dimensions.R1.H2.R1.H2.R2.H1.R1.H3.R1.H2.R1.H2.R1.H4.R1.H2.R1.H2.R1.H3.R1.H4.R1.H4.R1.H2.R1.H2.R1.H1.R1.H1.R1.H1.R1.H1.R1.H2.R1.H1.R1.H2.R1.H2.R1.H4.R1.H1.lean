import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2438883 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 116558433779736) (lf 286739) (lf 286739)) (lf 128105521225897) (lf 14430036163) (lf 130307497681061)) (node (node (lf 99516339658901) (lf 136354072559706) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 14027448519) (lf 139104127590573)) (node (lf 981886983952629915) (lf 136901614280873) (lf 51682885648406) (lf 136904835801273)) (node (lf 12013854883) (lf 17114325167) (lf 139103053717661) (lf 3244303))) (node (node (node (lf 147339658756124) (lf 126455112319016) (lf 147339658756124) (lf 147339658756124)) (lf 3020251173) (lf 15638143175) (lf 56631426072614)) (node (node (lf 118207768879251) (lf 2064508) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 16174948559) (lf 13503584176538181550126)) (node (lf 14832345243) (lf 103916399648923) (lf 136903762043033) (lf 140754468831420)) (node (lf 95119098552483) (lf 12685025441) (lf 52232909938767) (lf 3277089))) (node (node (node (lf 5570207763) (lf 139650057355316) (lf 5570207763) (lf 5570207763)) (lf 15906218149) (lf 120410416439491) (lf 16175145191)) (node (lf 88520954929289) (lf 101716973740181) (lf 14295916739) (lf 62129789829168)) (node (lf 6375596055) (lf 68723570810925) (lf 121510733439131) (lf 140754603065534)) (node (lf 2751782947) (lf 5570617411) (lf 1144036915530023070) (lf 3350935))) (node (node (node (lf 29138736029715) (lf 131955623329876) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 14832771277) (lf 1941613)) (node (lf 50031738724379) (lf 34088618868758) (lf 121510330785941) (lf 9445818464107210014896)) (node (lf 1297054836638056472) (lf 16980091053) (lf 51133398294557) (lf 3187075)) (node (lf 126455515504802) (lf 13758931139) (lf 15504023779) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 15503909063) (lf 128108474179749)) (node (node (lf 810733705035423890) (lf 1867876) (lf 810733705035423890) (lf 810733705035423890)) (lf 16174686381) (lf 14966972619) (lf 1135039063399170220)) (node (lf 2214830107) (lf 16711622809) (lf 122610110881943) (lf 136904768684216)) (node (lf 8338730055520019054755) (lf 1144019321196232862) (lf 1135028616763637916) (lf 3178773))) (node (node (node (lf 13691617436) (lf 138549740404776) (lf 13691617436) (lf 13691617436)) (lf 4094042157) (lf 15638143173) (lf 131407143526599)) (node (node (lf 117657945956498) (lf 139654083887216) (lf 117657945956498) (lf 117657945956498)) (lf 12550824099) (lf 5839167571) (lf 140203907735759)) (node (lf 12684861589) (lf 105015911211163) (lf 16711884953) (lf 2089087)) (node (lf 125905692565667) (lf 855787295642878112) (lf 69825364418639) (lf 3211559))) (node (node (node (lf 5570256915) (lf 125356808634426) (lf 5570256915) (lf 5570256915)) (lf 3288719399) (lf 7315497035) (lf 15638257833)) (node (lf 88520954912905) (lf 103915996881045) (lf 14430134419) (lf 141303419363565)) (node (lf 12819112095) (lf 12685107381) (lf 120410684874907) (lf 141304359002361)) (node (lf 6912548903) (lf 15235326147) (lf 6376005665) (lf 3342661))) (node (node (node (lf 29139004497941) (lf 119861129461846) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 15906611405) (lf 68727060930637)) (node (lf 87421711769747) (lf 8120639541) (lf 121510330671253) (lf 9445818463007429755056)) (node (lf 1335331) (lf 9298010295745849426076) (lf 8389369941) (lf 3260675)) (node (lf 2066251531580122365960) (lf 125908377182403) (lf 15504007331) (lf 3309933)))) (node (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 1035945575865442498) (lf 1044961022799544484)) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (lf 434227) (lf 16040845519) (lf 62129856897103)) (node (lf 2214830101) (lf 34638710399027) (lf 972895731106496662) (lf 68726792364093)) (node (lf 55528357404707) (lf 12819308721) (lf 6376087631) (lf 3162391))) (node (node (node (lf 1433759) (lf 117659824472116) (lf 1433759) (lf 1433759)) (lf 7315365933) (lf 1044949476048404616) (lf 1044962122311188646)) (node (lf 18143619768341) (lf 33538661834789) (lf 6107619411) (lf 1144046262788341966)) (node (lf 1302559) (lf 846779546229620890) (lf 423388948615282762) (lf 8523595838)) (node (lf 125906229469349) (lf 1153025970560958624) (lf 122610245099679) (lf 3244331))) (node (node (node (lf 14161191059) (lf 136351925076026) (lf 14161191059) (lf 14161191059)) (lf 7449468971) (lf 6241755205) (lf 16712016101)) (node (lf 119309428007061) (lf 846776247694688404) (lf 51132995624981) (lf 132507192074417)) (node (lf 14966579355) (lf 103916399665325) (lf 990912328639266970) (lf 17249067257)) (node (lf 10847144907794660253730) (lf 15235375299) (lf 6174670880) (lf 3342663))) (node (node (node (lf 10182836931263069331474) (lf 131955757547606) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 62125695672361) (lf 6376005711) (lf 13429734148748914294828)) (node (lf 120407060603027) (lf 31339638497305) (lf 990909030104334484) (lf 6577340466)) (node (lf 2886000675) (lf 8523341883) (lf 68725718556749) (lf 3178765)) (node (lf 97318121824421) (lf 125908377247941) (lf 59930162520101) (lf 3309935)))) (node (node (node (node (lf 11275534473) (lf 116559507521576) (lf 11275534473) (lf 11275534473)) (lf 102266259734699) (lf 13356277897) (lf 61029808365639)) (node (node (lf 5838659603) (lf 138553901154406) (lf 5838659603) (lf 5838659603)) (lf 483379) (lf 7583965261) (lf 69826438291535)) (node (lf 6241624093) (lf 270248416591036442) (lf 136903762043093) (lf 68726725247036)) (node (lf 55528894308389) (lf 17248542881) (lf 8523604055) (lf 3195163))) (node (node (node (lf 1204243) (lf 1474612) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 1486230763086635074) (lf 136904835916005)) (node (lf 88520954929301) (lf 270246767524986900) (lf 6107586579) (lf 1144045712428351662)) (node (lf 2080595991) (lf 33539064504349) (lf 423388398255423514) (lf 141304358887647)) (node (lf 1026919682362613922) (lf 5033730115) (lf 140202699579551) (lf 3309873))) (node (node (node (lf 12013756563) (lf 119860995244116) (lf 12013756563) (lf 12013756563)) (lf 11879702699) (lf 13758980293) (lf 136905372803241)) (node (lf 7969822186296669536392) (lf 4228177943) (lf 50583239802900) (lf 141303419347153)) (node (lf 8191210140627843104918) (lf 139100906021021) (lf 6241869901) (lf 17249050865)) (node (lf 127005338427555) (lf 55531042021443) (lf 6778806307) (lf 3178833))) (node (node (node (lf 117108257235091) (lf 125358956118106) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 6375989319) (lf 132507057823917)) (node (lf 120409073901723) (lf 12416622761) (lf 52232641470487) (lf 15168323762)) (node (lf 11476967587) (lf 8523341855) (lf 121510733455517) (lf 3293453)) (node (lf 97318121808009) (lf 56630687948871) (lf 59380406452260) (lf 3219847))))) (node (node (node (node (node (lf 548883) (lf 117657945423896) (lf 548883) (lf 548883)) (lf 6789194545579406164104) (lf 15503777987) (lf 125909316706469)) (node (node (lf 117108525703317) (lf 138553095848026) (lf 117108525703317) (lf 117108525703317)) (lf 16174686383) (lf 14966989007) (lf 1135039063399366860)) (node (lf 981886983818403986) (lf 136901614280857) (lf 47834259308566) (lf 140754200363224)) (node (lf 15235080355) (lf 17114325151) (lf 1135028616763703500) (lf 3260687))) (node (node (node (lf 1417373) (lf 1376296) (lf 1417373) (lf 1417373)) (lf 4094009387) (lf 15637995657) (lf 60480052314150)) (node (node (lf 118208171548823) (lf 2080894) (lf 118208171548823) (lf 118208171548823)) (lf 12550840499) (lf 16174948557) (lf 140203907735783)) (node (lf 10805813397) (lf 103916399583387) (lf 16711885013) (lf 140754468700348)) (node (lf 99517145063587) (lf 17248526513) (lf 69825364451415) (lf 3178789))) (node (node (node (lf 1812127763) (lf 116560715481146) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 113263389532354) (lf 132506789404841)) (node (lf 119307817394327) (lf 103915996995749) (lf 14295916691) (lf 508967238280806448)) (node (lf 6375858207) (lf 68723570810909) (lf 121510733373595) (lf 140754602934462)) (node (lf 56627600613411) (lf 6644359235) (lf 1144036915261587614) (lf 3178821))) (node (node (node (lf 46730922074131) (lf 136353669906516) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 15906513101) (lf 68727060930661)) (node (lf 50031738707987) (lf 1515577) (lf 121510599237829) (lf 8892402629997261095088)) (node (lf 10805829785) (lf 16980091037) (lf 68725718605901) (lf 3195139)) (node (lf 1384489) (lf 14295802051) (lf 15369789635) (lf 3195235)))) (node (node (node (node (lf 1597587) (lf 1245208) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 127007486173379) (lf 130307497435301)) (node (node (lf 954848893111279762) (lf 131956697071716) (lf 954848893111279762) (lf 954848893111279762)) (lf 16174686377) (lf 16040714443) (lf 1135037413527748780)) (node (lf 1946378261) (lf 136901614182553) (lf 122609976533143) (lf 1153058409375531192)) (node (lf 1351717) (lf 12819341497) (lf 1135028616360984732) (lf 3195157))) (node (node (node (lf 385055) (lf 139649252048936) (lf 385055) (lf 385055)) (lf 7315267629) (lf 15637979273) (lf 131407143297191)) (node (node (lf 117658348617879) (lf 138555109113976) (lf 117658348617879) (lf 117658348617879)) (lf 12550824083) (lf 6107603027) (lf 140203907735727)) (node (lf 14832345237) (lf 855787295844221098) (lf 1117012018962530456) (lf 69826438225983)) (node (lf 125906229436579) (lf 1153025970829459632) (lf 69825364418591) (lf 3227943))) (node (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 5436448837) (lf 136905372803301)) (node (lf 101715631349909) (lf 846777897163571364) (lf 14698569923) (lf 132507192107217)) (node (lf 14966595743) (lf 12685107373) (lf 999920078253867210) (lf 141304359002353)) (node (lf 56628003266595) (lf 13624729795) (lf 6308986960) (lf 3162439))) (node (node (node (lf 46731190542357) (lf 125358687682646) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 8707854109071898132676) (lf 68727060930605)) (node (lf 102815008792731) (lf 3825541145) (lf 990910679573217476) (lf 811091)) (node (lf 2617548835) (lf 1564735) (lf 6241820701) (lf 3350935)) (node (lf 252227970163589156) (lf 14295867589) (lf 1035953273856082082) (lf 3342701)))) (node (node (node (node (lf 17716936713) (lf 139648178307096) (lf 17716936713) (lf 17716936713)) (lf 102815948431523) (lf 14027382981) (lf 1062975421309026468)) (node (node (lf 1677910035) (lf 1884262) (lf 1677910035) (lf 1677910035)) (lf 3959857203) (lf 8781650092566125297862) (lf 62129856897071)) (node (lf 4093911069) (lf 33539064487963) (lf 999917878962077846) (lf 8389492828)) (node (lf 55528894275619) (lf 17248542905) (lf 8523604059) (lf 3211543))) (node (node (node (lf 1695903) (lf 119858847760436) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 1044953874094915720) (lf 1071984270166769830)) (node (lf 252215324504653832) (lf 33538661834773) (lf 5839151171) (lf 1144046262788341934)) (node (lf 2214846487) (lf 855786745484361882) (lf 423388948615282714) (lf 69826371108926)) (node (lf 125906229502117) (lf 1153024871049330848) (lf 140202699612367) (lf 3309867))) (node (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 7315497029) (lf 136904835899561)) (node (lf 6789122479188201341064) (lf 846777897163456660) (lf 46734814781461) (lf 141303419363537)) (node (lf 12819095703) (lf 103916399665309) (lf 999919527894007962) (lf 17249067249)) (node (lf 96218610196643) (lf 8338874188302428700867) (lf 1859683) (lf 3162443))) (node (node (node (lf 10182981046451145187346) (lf 136353804124246) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1369121227842879528) (lf 7449747535) (lf 13429788193594314162220)) (node (lf 120409073885339) (lf 66524279119913) (lf 990910679573102740) (lf 1859795)) (node (lf 6644097059) (lf 69823216705583) (lf 68725718556701) (lf 3195149)) (node (lf 101716168335525) (lf 1026937276964839618) (lf 59380406698052) (lf 3342703)))) (node (node (node (node (lf 368669) (lf 117659019165736) (lf 368669) (lf 368669)) (lf 102266125508770) (lf 14564335815) (lf 56631493189671)) (node (node (lf 5838725143) (lf 139653412798566) (lf 5838725143) (lf 5838725143)) (lf 417827) (lf 1513271052884099148) (lf 69826438291503)) (node (lf 10805813403) (lf 279255615845777434) (lf 119311441764505) (lf 141304224653533)) (node (lf 55528894341157) (lf 12685090993) (lf 6376054815) (lf 3277083))) (node (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 113813212455107) (lf 15638257893)) (node (lf 84122774184073) (lf 252230719546621972) (lf 102157552558725185994768402) (lf 1974385)) (node (lf 4228112411) (lf 68723570860085) (lf 122610379350227) (lf 141304358756543)) (node (lf 1026919682631049378) (lf 5570601027) (lf 1144036915530088654) (lf 3178813))) (node (node (node (lf 14161240211) (lf 125358553464916) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 14832738507) (lf 16175145129)) (node (lf 7969822190145161576584) (lf 34088618967078) (lf 46734747664404) (lf 141303419314353)) (node (lf 1318945) (lf 12685058221) (lf 8389369947) (lf 17249018097)) (node (lf 95668787273890) (lf 55531042086981) (lf 6913024067) (lf 3342673))) (node (node (node (lf 99516339626131) (lf 126458467762266) (lf 99516339626131) (lf 99516339626131)) (lf 11879702701) (lf 7449731143) (lf 139104396091597)) (node (lf 120409073868947) (lf 12416622745) (lf 47834326425623) (lf 2039929)) (node (lf 12013838499) (lf 12819325103) (lf 139103053766861) (lf 3326221)) (node (lf 128104984289445) (lf 1468220762757849154) (lf 130307766132963) (lf 92369177608216))))) (node (node (node (node (node (lf 548899) (lf 119856968712216) (lf 548899) (lf 548899)) (lf 8560118009301034123428) (lf 14430101703) (lf 130307766132933)) (node (node (lf 117110136316053) (lf 139652607492186) (lf 117110136316053) (lf 117110136316053)) (lf 11879686313) (lf 16040730831) (lf 1135039063399366828)) (node (lf 981886983952621714) (lf 12416524441) (lf 51682885550102) (lf 140754200363192)) (node (lf 12013887651) (lf 140200551866543) (lf 995415378645057692) (lf 3293455))) (node (node (node (lf 1679517) (lf 131952670539816) (lf 1679517) (lf 1679517)) (lf 7315234859) (lf 14564335813) (lf 128108608643239)) (node (node (lf 118208171532435) (lf 136355548954736) (lf 118208171532435) (lf 118208171532435)) (lf 12148170915) (lf 131955422773452) (lf 132507192058063)) (node (lf 12684894365) (lf 105015911276715) (lf 14564368537) (lf 139104060407996)) (node (lf 125905424130211) (lf 17248526497) (lf 69825364451407) (lf 3227941))) (node (node (node (lf 3422740499) (lf 117660227125306) (lf 3422740499) (lf 3422740499)) (lf 8707709976289488486564) (lf 119860593524939) (lf 16712016103)) (node (lf 101715094462601) (lf 103915996995733) (lf 14698602707) (lf 62129789599792)) (node (lf 10805829787) (lf 11658617006051033448476) (lf 122610245066907) (lf 1153061708313116862)) (node (lf 3154452519) (lf 13356277955) (lf 6376104017) (lf 3195205))) (node (node (node (lf 46731190509587) (lf 138552693194836) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 14832738501) (lf 62129722662989)) (node (lf 10404224882845128286226) (lf 3825639465) (lf 121510599237781) (lf 9445818464107209818288)) (node (lf 10805813401) (lf 139100905971885) (lf 68725718605853) (lf 3219847)) (node (lf 26940786663461) (lf 15369543875) (lf 15369789603) (lf 3309923)))) (node (node (node (node (lf 1597603) (lf 131951596797976) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 127008023044291) (lf 1062977070778040516)) (node (node (lf 954862087519248530) (lf 136354743648356) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080961229026328744) (lf 14966972615) (lf 1957999)) (node (lf 4093878299) (lf 1116994424494424216) (lf 999917878962176198) (lf 1153058409375531192)) (node (lf 29139809902627) (lf 12819341473) (lf 1826911) (lf 3227925))) (node (node (node (lf 647199) (lf 102266661453876) (lf 647199) (lf 647199)) (lf 4094009381) (lf 1044953874766020804) (lf 1071984270166999238)) (node (node (lf 117658348609682) (lf 139654620758136) (lf 117658348609682) (lf 117658348609682)) (lf 837768498751226002) (lf 5704933443) (lf 140203773452495)) (node (lf 14832607389) (lf 855787295844221082) (lf 1794139) (lf 8523726942)) (node (lf 99517413531813) (lf 1153025970829459616) (lf 122610245099727) (lf 3162411))) (node (node (node (lf 10403094675) (lf 1523770) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 6241787981) (lf 16175145189)) (node (lf 119307817394325) (lf 846777897163571348) (lf 14698569875) (lf 132507192107185)) (node (lf 10671579287) (lf 12685107357) (lf 999920078253867162) (lf 17249067261)) (node (lf 6912532515) (lf 14161600707) (lf 6308986912) (lf 3211591))) (node (node (node (lf 46732801155093) (lf 126458199326806) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 1695823) (lf 68726792429645)) (node (lf 120407194837147) (lf 8120639529) (lf 990910679573217428) (lf 811059)) (node (lf 2885984291) (lf 4228341807) (lf 8389369933) (lf 3178761)) (node (lf 252227970163589128) (lf 15369609413) (lf 1876069) (lf 3211631)))) (node (node (node (node (lf 17717067785) (lf 98967321215016) (lf 17717067785) (lf 17717067785)) (lf 102816082649251) (lf 14564253893) (lf 1062977070777794724)) (node (node (lf 2080579607) (lf 131956831289446) (lf 2080579607) (lf 2080579607)) (lf 3557187619) (lf 1712209) (lf 69826572574799)) (node (lf 4093878293) (lf 279256166205636650) (lf 999917328870719638) (lf 8389492796)) (node (lf 29140078370853) (lf 12819243169) (lf 6376087583) (lf 3227927))) (node (node (node (lf 1695919) (lf 125356405981236) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 1044953874766020744) (lf 1071983720075411622)) (node (lf 252219172996694024) (lf 33538661720085) (lf 5839151123) (lf 1080995317645164718)) (node (lf 4228128799) (lf 1548349) (lf 423388948615217178) (lf 69826371108926)) (node (lf 810742502202319010) (lf 1597507) (lf 140202699612319) (lf 3178801))) (node (node (node (lf 12013723795) (lf 139650460008506) (lf 12013723795) (lf 12013723795)) (lf 7449468967) (lf 7315628109) (lf 15638241449)) (node (lf 7969714099905612644488) (lf 4228276263) (lf 51132995510293) (lf 141303419347177)) (node (lf 14966579351) (lf 139100906021045) (lf 1810525) (lf 141304224751857)) (node (lf 127004935774371) (lf 1613893) (lf 6913040483) (lf 3195211))) (node (node (node (lf 86321931657363) (lf 138552827412566) (lf 86321931657363) (lf 86321931657363)) (lf 1369155862660497452) (lf 6375989323) (lf 139104396091621)) (node (lf 102815008776339) (lf 66524279119897) (lf 1761367) (lf 1859763)) (node (lf 6644129827) (lf 69823216705567) (lf 121510733455565) (lf 3244301)) (node (lf 92919941079177) (lf 1630279) (lf 59380406698020) (lf 3252619)))) (node (node (node (node (lf 630813) (lf 119858042454056) (lf 630813) (lf 630813)) (lf 102266259726498) (lf 15638077639) (lf 60480052543558)) (node (node (lf 10256777031044749778962) (lf 1966192) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 417811) (lf 14027448525) (lf 13503521126143398363182)) (node (lf 10537361557) (lf 105016045559987) (lf 16711885015) (lf 139104127525053)) (node (lf 10773132750418941878306) (lf 12685090977) (lf 8523604047) (lf 3178785))) (node (node (node (lf 1812111379) (lf 136351522422836) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 120410416455883) (lf 128108608659625)) (node (lf 101715094462613) (lf 270245118056103956) (lf 14430150867) (lf 62129856946257)) (node (lf 6375596059) (lf 68723570860077) (lf 122610379350171) (lf 140203773386943)) (node (lf 1026919682631073957) (lf 6644342851) (lf 1004422578034032798) (lf 3244349))) (node (node (node (lf 7748434236364146507923) (lf 126458065109076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 15906480331) (lf 16712016041)) (node (lf 7969822190145161560200) (lf 34088618967062) (lf 50583239688212) (lf 132506789224625)) (node (lf 2214846489) (lf 12685058205) (lf 6241869853) (lf 1157564759124410608)) (node (lf 126455112851618) (lf 1459212463857246274) (lf 6913024035) (lf 3227987))) (node (node (node (lf 117108525670547) (lf 1785946) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 7449862223) (lf 139104396091565)) (node (lf 837756402579759250) (lf 16711622837) (lf 52232641372183) (lf 141303956185305)) (node (lf 15235063971) (lf 12819325087) (lf 139103053766813) (lf 3162383)) (node (lf 101716168319113) (lf 1468229558850871362) (lf 128108474425541) (lf 98966247473176))))) (node (node (node (node (node (lf 141841429446674) (lf 125354526933016) (lf 141841429446674) (lf 141841429446674)) (lf 8560118005452542083208) (lf 15503843527) (lf 130307766132901)) (node (node (lf 117110136348821) (lf 126459138850916) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833321) (lf 13893198023) (lf 1080994217999302828)) (node (lf 1286173) (lf 16711622825) (lf 122610110881991) (lf 140754200232120)) (node (lf 15235113123) (lf 140200551866527) (lf 1135028616763703452) (lf 3326223))) (node (node (node (lf 1679533) (lf 136350717116456) (lf 1679533) (lf 1679533)) (lf 3288703013) (lf 15638077637) (lf 131407277777063)) (node (node (lf 86871620378770) (lf 138554572243056) (lf 86871620378770) (lf 86871620378770)) (lf 12148170899) (lf 1728595) (lf 132507192058031)) (node (lf 14832378013) (lf 105015911276699) (lf 136903762026649) (lf 1153060608667254972)) (node (lf 99517413499043) (lf 17248428193) (lf 69825364451359) (lf 3309861))) (node (node (node (lf 5570224147) (lf 119859250413626) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 1679437) (lf 136904835915945)) (node (lf 119309428007063) (lf 99517816152213) (lf 14430134467) (lf 62129655382064)) (node (lf 10805829783) (lf 11658900734477227884572) (lf 122610245001371) (lf 140203706269886)) (node (lf 56628003282983) (lf 13624713411) (lf 6376103969) (lf 3227973))) (node (node (node (lf 46732801122323) (lf 139652204838996) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 15906480325) (lf 62129722662957)) (node (lf 10404368998033204142098) (lf 3825639449) (lf 119311307415701) (lf 9445818464106941382832)) (node (lf 88521290514584) (lf 139100905971869) (lf 6241820749) (lf 3227907)) (node (lf 26940786647049) (lf 125907840311491) (lf 15504007363) (lf 3178861)))) (node (node (node (node (lf 13020446866) (lf 136349643374616) (lf 13020446866) (lf 13020446866)) (lf 1342097980676988962) (lf 127008023109831) (lf 1062977070778040484)) (node (node (lf 954862087519273109) (lf 138553766936676) (lf 954862087519273109) (lf 954862087519273109)) (lf 1466419) (lf 16040714439) (lf 69826572574823)) (node (lf 6241361947) (lf 1531963) (lf 999917878962176150) (lf 2072701)) (node (lf 55528088969251) (lf 17248542909) (lf 6376087639) (lf 3277077))) (node (node (node (lf 148439304618014) (lf 116560312827956) (lf 148439304618014) (lf 148439304618014)) (lf 7315234853) (lf 972891882010476680) (lf 1071984270166999206)) (node (node (lf 1253401) (lf 139654889193596) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 5704933395) (lf 140203773452463)) (node (lf 8117414157133615939732) (lf 855787295844155546) (lf 51133398278171) (lf 8523726910)) (node (lf 125905692598437) (lf 1153025970829394080) (lf 140202699612375) (lf 3195179))) (node (node (node (lf 12013707411) (lf 131953878499386) (lf 12013707411) (lf 12013707411)) (lf 4228243499) (lf 7315529805) (lf 132506789388457)) (node (lf 101715094446217) (lf 828761849185206420) (lf 1744981) (lf 141303419363561)) (node (lf 12819095707) (lf 16980091067) (lf 999920078253801626) (lf 141304358969585)) (node (lf 6912598055) (lf 15235342531) (lf 6308888608) (lf 3227975))) (node (node (node (lf 46732801187861) (lf 1753174) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 5436465223) (lf 68726792429613)) (node (lf 102814874558611) (lf 8120639513) (lf 972894631594852500) (lf 679987)) (node (lf 6644080675) (lf 4228341791) (lf 8389369885) (lf 3326217)) (node (lf 252227970163572744) (lf 15369674949) (lf 59930162520133) (lf 3285391)))) (node (node (node (node (lf 11342651529) (lf 102265856147496) (lf 11342651529) (lf 11342651529)) (lf 95669055742114) (lf 15637995717) (lf 1892455)) (node (node (lf 5838675991) (lf 136354877866086) (lf 5838675991) (lf 5838675991)) (lf 3557187603) (lf 7583965263) (lf 69826572574767)) (node (lf 6241361941) (lf 279256166205636634) (lf 14564384981) (lf 8389361724)) (node (lf 55528357437477) (lf 17248542897) (lf 6376054863) (lf 3162395))) (node (node (node (lf 13825851550) (lf 126455917625396) (lf 13825851550) (lf 13825851550)) (lf 12684992683) (lf 1044953874766004360) (lf 132506789404901)) (node (lf 252219172996677640) (lf 270246767524986916) (lf 6107586627) (lf 1144046262788145326)) (node (lf 6375612447) (lf 33539064504365) (lf 414381199000682522) (lf 69826371108926)) (node (lf 1026915284316102818) (lf 4765294659) (lf 140202699579599) (lf 3211569))) (node (node (node (lf 14161207443) (lf 117661971955796) (lf 14161207443) (lf 14161207443)) (lf 7449600047) (lf 14027432139) (lf 16712081641)) (node (lf 7969822190145161576596) (lf 4228276247) (lf 50583239802948) (lf 132507057856689)) (node (lf 14966841503) (lf 139100906021037) (lf 6241869909) (lf 17249050873)) (node (lf 127005338443943) (lf 46734412128323) (lf 6778806339) (lf 3342667))) (node (node (node (lf 99516071190675) (lf 139652339056726) (lf 99516071190675) (lf 99516071190675)) (lf 1369155862660481064) (lf 7449731147) (lf 132507057823949)) (node (lf 120407194820755) (lf 66524279021593) (lf 52232641470535) (lf 1728691)) (node (lf 11208532131) (lf 8523341871) (lf 139103053766869) (lf 3260685)) (node (lf 128104447402149) (lf 56630687883331) (lf 55531914428452) (lf 3187075)))) (node (node (node (node (lf 630829) (lf 125355600674856) (lf 630829) (lf 630829)) (lf 1417261) (lf 14027382921) (lf 60480052543526)) (node (node (lf 87421443301523) (lf 2031736) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 132505178595533) (lf 13503584177088541343790)) (node (lf 12684861595) (lf 105016045559963) (lf 14564384921) (lf 140754468831452)) (node (lf 10773348923201055662114) (lf 17248526521) (lf 8523603999) (lf 3211553))) (node (node (node (lf 3422724115) (lf 138550545711156) (lf 3422724115) (lf 3422724115)) (lf 12684992677) (lf 120410282221763) (lf 136905372803303)) (node (lf 119307280507029) (lf 270246767524872212) (lf 14698586323) (lf 62129789829200)) (node (lf 4228112407) (lf 68723570860061) (lf 121510733439179) (lf 140754603065566)) (node (lf 1368103) (lf 5033746499) (lf 1144036915530088606) (lf 3277117))) (node (node (node (lf 1220629) (lf 1736788) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 14027432133) (lf 9150666052579048063144)) (node (lf 1269787) (lf 30789681332246) (lf 119311307530389) (lf 9445818464107210014928)) (node (lf 2214830105) (lf 16980091061) (lf 68725718605909) (lf 3162371)) (node (lf 126455515512999) (lf 1459221259950268482) (lf 13060754226330580041762) (lf 3277139))) (node (node (node (lf 117110136283283) (lf 131956025983066) (lf 117110136283283) (lf 117110136283283)) (lf 11879702697) (lf 14027448523) (lf 139104127590605)) (node (lf 981871590655615122) (lf 101716973658265) (lf 51682885648454) (lf 141303956185273)) (node (lf 11476983971) (lf 17114325179) (lf 139103053717709) (lf 3211535)) (node (lf 128105521160357) (lf 13893165251) (lf 128108474425509) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p2438883 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c3434acb897e15dc39189ed1593152c121811f120200a2563c5e1158b101c3184ac382a6055c4854a858ade2a1438b4ac186f216ac3984abf84ca085a0ffc5810afe00a20fec1ff03fa10da55ec5970b9e2aee23784fe957306943074ab78d560e143a04ab585021aac3734ab38e9e2ab2558c6ab155f0e043a04aad8a3a25ba555c65912a52aa625e851909d92a9e230871e954b00dc47d85b90e852a8e0a9851494df00345374aa18baa224a3bec7f70ef92a7e1e38442953b148c4404a9b8252263a54cc37f0e8d29fe3518a7e952f0a4c15b4a958e921cfa549c74f0e052a461af82d0951f1d443a14a8d8ea21c1a545c7510e7d2a263ad8974950f1bbc26c48c58a2e2312542c1130b992a0e03f82cc9503002c0298a0a94ff1d4c39f4a7d8e9a1d0a53dc05901f929e6005840d014e145253bc305075129d61b5872e94e7014c1964a718e9a1cfa537c2ad0df129b62588a6b8baa1bc2534c2a30df1299e326899294cb164c3964a63897a1432530c5e1036218f43084a5f85ba23dc16d47818f0200ba52ec6370c19296e38083b0941319d45044a598962163c4714a57877e10e252ac02f0f061fbc3d0816094a70dc43984a5186d60b72462c4bd1189293e00580fb141529362aa87129497198c2f94a498962238a523c33b0e2d291626086f89487072416f49ff8baa27fa520c6630e2528fe3308712947b0a4415b4a3980be28e251dc07f05a128e61ea84ee946f289c37c4a3583322432511ca23065928ce346872c946319842f947cf8f9e00ba517c06d057528b60e4861e94570a443784a2982221732513c009001617aa512c3cf079210c2511c36b0e61288619a8716943f0fd42174a1d8952140250dc4a911c5286634686e2942f12a426b4a1582fa1be2509c4cd01f928461808704941f12a426c4a0d82ba173a505c4430aa528263a58720940f17ac37c4a058b321cb2501c4a90ad21362500c4b30ebd27fe0e4862093fb12b425788ce8ec71fe43b148d391a600ba4fdc3f50a0527e604b82de93ef0a4416e49f580d20ae24adc06d12b51dc63b880208ec30a5c3afc7610ebd27ce03684d893e301b415c47f1805e1a743c287e10fe11f4e3fb87d293df0f1c22c83f293db12fc2a6494d8eb227ac499867b129927ae391872113d316044c749e780aa029a499c36312652796231845f0c19278e0ec863093c31a9c0ec862e93bf1cfc3a18383121126f620789bc93bb0034206862d0c621a9c0ed49db88ca0fca4eac9d10cfe1a044ea49d98bc218424ebc9d10cfa19ec4eac8d90052274e1b1872293a31c7c390836111b1273e0a38153075d23662be88d8939b1aa425086e693970d7c16649c9880e18b24a1c51b1285271e320862e92e7049c2348972938b0f9430849c3834627060e98206937f129c26d49bd8d4a18b24ddc6610c1926e62c785cc936f06fc16d49b586e226124d9c58d0b9926c60df8632935f0c0c38349a18a5226824d6c5290e1126ae0ad80da935312fc37c497788e225da49ac2f91269269e151834905951e1e17c828b07511dae017876b0f0d269619d8316934712c42c7853293430b8c383499f86aa1c924cec0fb0665266e33b802893330d7c39149978d1e1cb24cac6990e59264e1f7860c932319ec374498f8cf625ca4c6c68f1317175430e49898baa18824c3c5d50d1e187a4c2c5990e61260e2db89818d5a1cfa4bfc4090c5925f6133803692f70fd430e49798b3a173c4bbc4730e5925d617e870692e719f40144971860e1c224b7c6570e051e5e3fb879692db1cc423e872e92d70a8c19647998ff21e624b4c6631219259e27f847b0e59259614583b092c70d5419649618592184a4afc6550c1d25761f8802892b712a426d49598d0200a24abc75112ab191c4a9c3070e0925462c6872c929f1a8c3a0494d8afe1c7a4a5c5190e11252628c8706928f18e4384494585fa1c124a1c4bd0a21250628e8702927f0a4415d493d8cba24ba49dc37f119124b632e892c9273164c39849378b62145249ac28b076524ce1b0802892631d5c383492f8a3a1c22496c3010e1124ae347872e925316bc28a49278ab61c5a3d5c7f50f5524963a6871e9247102448a49218c721c0a48fc5230e0524761fc84ff08fa187248dc2fd12331d6c3824917881218c23e7c7810eff1fd43e74765805e1d943bf45a1896216841fc84fe8ecb1d943d7820e922b12f428b851092271d341af872092230a4c19d82b6921f1194014490d8baa17d2480c45b1201242e25e85190a1d2426247826b006d241e3a7873e920b17a4007490388ba08e4014490188ba1c7a47fc6f70642153247ec211065d23ee1c38385006d23e6354874b0e7d23de04d8099117d23d602f84d891e70adc478c18b0c2523be02a86f891db017c15d48eb81f61532474c37d0659239e04b82dc91cb072416d48e3812e1402470c5b511bf16cc01b48dd80ce136246dc6130c1a194c0da48cd800e066c46648d98af600a246bc2a911ab0aac00748d38efe234601087738eca1dca3afc75f000d233e00388cd80421d7c3fb877091971df43fb87d891930a8c1a4832c918f0dc439748c588121432461c3ff118311041e948bf839a073c45ec007005e1d8c3fc877e91771dfc01748b9886a10cc22f84a4916f131c264800e916b075431848b3810a13ba458c1b10c21) (q (ReplayFast.packedGroup 6 0x3056149833900de0ae2606cbf1181a305460f88ae9843052c1d74c1f94a630762cc858d0526231c3958875105222ac179886505b60724462889897bf1844306817717bd306e2f086370c1d305660a885e9833199424c86be97e706642ea8a350d362fca60ac823182a305e179889e982b208c2bb8723066a3044609c9d5111130460cc8a96981f06642fc4c0b86c624cc48084670aa2302c2784c0d97e230344328829115e294c2c6859910ea242c04882e505262f5a606cc0d10bd2b26391871f15921532606c30f159530262448a9e959715dc391871f048612fc5658c09025200a44808551181701345bb4c09897e15dc29184ec980f15ac2b388d0980b0bcc5eec29317b9134e15d86eb09a617da601cbfb175930062ac88d097ff164c5294bfd8d1e231a4fec18d032a27f25fdc557095627ca5fcc65112812fde25684af0ebd2f062908bc097eb12e43b34bf197e2228a5f9c5f71176114c4684bf194a62fbe2c9887c97db14643814a39833217dc51c82ba97d712dc3784be982c217425f3c4950b952f963be87c297c72314491897f092205542e04be18c2218345efc24103692f7619b8195056d2f6e3e587c297b3155c26c4bd786e20b725eac5e10c7218b25e9c37506e6234a071c0e3119d2f365e68bd18e62228a5e7c52717811e363c68774979b0dc44514bcb8c8a1c0a5e4c4ab14552f1e435858f10f12efe1e1846f09b2135c033844b177d2f1614c86f097870a4c3784bc186121c1a5d5cbab01c904260998043021203925dfc3df0f861f2c3af85dd07f92ef63ca8780977724041e9846708ca1c7a5dcc161176f1da43d04bb58ace0f6c26b49dd853227725d9c8590b1e215a5d8cba514a52ebe3ce8160975b12ac2ab85cb0b9a25dc3bb87a102c204242994bab8f3222ea5d4c5cd12f2159c4694ba785da0ba440a4ba5974a164c2cc8868974b21dc2c7888497470a6416d4ba18ab622025cfc483091a10d25cec8a5101e17342e5815f173705745ccc499092e234a5cbc501012e202a5cac08706ba0b325c9c0970a092e4617782ed0ff52e3e1e38550971b156c4424b8b8296059a5c4c68500520fc43094b8784ca09a40c44b8583b218d25c1c6410c592e06246848907a52dfe0aa80aa96fb294c4264b7b891a10425bcc55b10f92dde0a880fc906720cc44e4b75912220ac4ff889a96e700c42e145bf854a1be22ddc5bf006616ea5b8c15501592dbe2f3862c96db0a9437c817d05952dae16682d3054a06da419c6631111201604b88048fbb1f74419871296d313bc09584ea96cf0a9c26186f890671c5419d855b10651fd600482a70fe92d9652387130cc620d25b1c62f084218d253cc02501f927762ea81c90ff31bc431084fb89f60b7a3efc1790fbd1fde0cc89108feb01fc16782cd047e06da3eec7dd0e251fbe29187e58c8a1c223f1c5230fc3194438447df846a06d23eec55b108d065e0cb890c8fab179c4ee47c1898e29e2010c7c100411dbe3e0876e805f1f8401747778fde1dda3b4c7ef0ed1001e3f780068ef71fd43bd47678fea1d9a3d2c7f50f491e563fa87948f1b1fd43c645df8ff2177a3d7c7f90fa91eb63fc87ae8f171fe43c547918fee1eb23c2c7f70f21177e3f185de8f071f942ef44bb8fbe12ea3bdc7dd097500be3c2802e8eef1e0c01740218ef600823bac77500411da63bb8020800f1da400347678ece001a4fdc2ef13f5016e02c805a950313345404a4f899a293a4ebc75913ad2b1e31d8ac692a7194c4a94b0786162c1a4b1c2a312c527862f489e093c717a44f14b618ca224ba588c23516212d7e3ab8b1496bb0bf44d34aef85f22bba54fc459153d27ee04b82e105ba06fc37789fb0c652d6e0d181ad042d2d6600b80da96af05941d94b558922120c3734b538dc212143744ad58b3e2b525a8c4c50a192d3e17388e6969b07d42184b4b86ee1cba5a4c01701b92d1e08d83ac968b0fb430a4b4382a20cb25a0c4b110ad25ce39089730e452cfe08b87168efb1df40174b3d8472085a59dc56f16730d0c38b4b3784ae095416d4b3586f22cce2cf87309663045c15c477980421f843bc4b2f8b4612c427f4b2d8dee0cb2595c6610c252ca62ad8858964f1b8423186e6964b052c1d84b238ada1c4a590c6530e112c7e2ea885a8ec71d8c00347b781220fd4289477384e600843b987b6963b0f041fd4b1b80420f743ba87c78fea1f1a58cc33506552c5e02f82b88f8b1fe43e24b15869e1c82385c5290e1526b632e89ac9627013408e808c962305e40dd4b0f802e034a586c18102fe0caa585c6f50bca085c1954b0987ea18b2583c0170a52036a582c98705b21cd2581c55b0e252c0604b880095ff08d41954afd8d1e281245ac6f3116a22da57dc2a9042d2be60e685dd0c3d2bde22e86889197126c465802e95eb10042884af385460caa578c33503160ada577c1b1134d2bb60bb81ba94e70aac5394ae78d1e2b9a575c4010a192b9e2ea85f50d82187c0c58ae695d316bc3a34ae784de06fc1014ae5898a1be2571c55b14812b860a2811b02cd2b7e1f6802895bb056c2e74adb87aa12542174ad98cba1c2a56bc65d0e1128de258885893370fb430646858cf2266a341c683004e1a1202dc05b146d2b561398ad3805e1df43da47cb8fee1f2a568c5f50bf2175c1ee4acf85320dc418b4acd804a) (ReplayFast.packedGroup 6 0x14a43f243c387860ff24d5c5cf012226aa4fac481094922ae5bb85508ab315642a54007800e27d441382e5104e22ac62e888093eb2e9c0038371186d22ae1b88c48903b15ac0378a0e8ecb04cc16e455d8aba1d923d0c5cd0b9604cc0b08499176d1d9607085328bbf10e429c4007800e294a2acc1510aa10cde08e804d0111001e00384cf183a164c2c680070f060dc43978337174a1d6443f868f118a21ea19bc58d061e0cdc2cc851710dd0ce60e48ba2866f12fc2bb84eb09da27b42a582b5823a013407e8251878e1164019844283d30a4c2ef403b8c7625fa003c7830076001c398837506e607a440e8c03103107a6398837306ea1cb40f482f104a2219443188590eb23014430869513ea30444688b990ab2172a128cbfb173a22042b58567056907a6398872d03d22194431885905e61d64430869518223014128855d18010946398837306ea1cb434a87770f420a4c19b8c6106720ae20f4c73106e60dd45d48bad1101001e2c9859f0b3a207444188591102001c6028c1503d20dcc6088777180e1e843ac816110fe2e642e8403b8f0600ec1288a52856b01b4178873106e60dd41498c05057606640c68c170ef226544fe82b48bbf0ce4598433782c22e642e742518aaa0a4c2c68599066e206440d84c50a9a037c2ce859f06e21cbc18d83170446094460388ba866f0cdc42f82f10b3a167c29680071156319c3978759114a1a5c45d8bdd180d0cde2cc859d0b3e16342aa8293066e218c42b82f3180a13142a680df06e2231c5d18b37063607043b243378a5a16642ce859f18d222ac1b882e5118e30b419b8c070eb222ec34b88a480771e0c52982930b3e16742cc803b104e20645d38371118e23745de8ba3166e01b44f988bb057605ac61e403b8b3a167c296829300760bc46188863180a0dc446389f505ba2e8c59b8093038222ec3cc87ad01ce3192003c59d0b3e305c1b98006807716642ce859f05262fa443182f306e2231c5de82dd17462cdc00080030076011c0e488bb05761bc40cc85de97d316642ce859f0a5a31a4455837105ca231c6168339066e1d6445286970efa2e643ce8be898d30dc40f44b9d85e21cc41b9837518d222ac3ac8bdd015e2e72635c18d057531a66118c1693eb0a4c19c89f4800f01b41788293000e0aea60bc06d05e20a4c60282bb031a0f5a5d4c73106e60dd46028c15175107a61798c1703d130561798c1498cf1cac4634c65841e0c6a631c33d0e2a089418a4c1186ea0dcc45d41978cde065a5ebc29917ad1e0e3c18838971b1cc41b983750e2e1c4c2e58c23067a113c46949498a4a313a3c1c783182225245c68a46965315a45944c61984617345d7c77d02222eba62fc4bd09dd31762ad8a46988f217434788609823252441582e5182104e609c804301cd3046623894918221e0a629c3ef09dd3046433882b097e291c2aa833b10ce3044448829318a5316e127820e9293311c3c1837118b6206461b89490e611fee17387fa92930b8c2cc881b174e25244134c378e6216742cf8b3b0676291c38a856d05262a5c18a872f045e30da62ccb3b18b131262968c4898b70b9459d873118b316742cf8a470ada2f7446888bb0e5e0a4c19d825106291e363c6807298930a4c19d8a4716760c5c398856d0b3e3122110c16d0442083a62bc8d11176167461189770ada2ee42e74c5587de1852629c2b900be31461f784f0989f0fbc2754c4d896a010c2804c4b87d213aa624c29317ba0ae43b4803d0f36039a002c001000a12ea55ec1611579311e3c189678ad2291a2d4c5a912cd311623d84fe9847167461147838f0620e2605c5770e3e1c8c25f8c0b1591310e41d868f106d310639187210d022362032c77d1176301c61e84d909ae0f6c1ec877100ca1d8a61fc64112fd0f5e3be88bb180e0f5c615cc3d09b10f5e03580630ee20f5c3b14c0d8bb2175c3b14bf18b3228723c1cbf1181a1e0c41488af185630c44084c3d895a12bc3b14c3b8efa22ec3c087670ee2301c1eb4c3180da0bc4149852d05760dc40034c2b90520b942968829015e30ac60bcbdd182a06340038c3106ea0dcc3958ba88f0730345f887831145304e25488768f07208c3c18c13182d30e628f84090a211e0e29688230f0630ae1b881e8975330ac0b08ba883d30a4c15d806d00ce2f7460a872f0e62167c2ce8255185e1df445d876d0f3a1ed43b88799180e058407385d1063612640b8801304ea07a212ac24d04aa07aa61bc25111a51e0e149852d033206340ca8c151862001c395837506e62ea4615816100da30bc4bb89950b96159c4fe8779056b1bc426d83bd0f05001e398859d0b3e1cbc60a818d0526001c0ca818d03320a4c2b38c0713fa1de445d86f10d3609443c183bd062a0ad426d400791ba001c25684d7186b0ef43784007800e1d9c3cd878101ce094418d4c338efa22ec3b88c0707b61372618cc150e5a1cbc2cf859d06e630be3be878111761dc460383d70ece237625788dc87af12b41eb84d6985b0a4c15c8067177b0b7459b8bbd013930ae3ce879f0efa301c611c9770b95304e41182e51046304c529858d0b320a4c1878c2318561c8a611cc27145e21bc2bd8c23101530ae19a8a96985314745e54c138332304a613c57d13a530962948bca98471314290850f0a1a028c05080fd0aa6307e24383cb0885))) (q (q (ReplayFast.packedGroup 6 0xb2a6f4c30b0e11379e15586f89bcb18ec3174de383021be26f0c17703b52f3e3a88bce935f14a44d74ddf82f206da4bdc97b085d24a626289289bbb0bfc29280851691376e1bf87409baf0d7c6eb4dd9801a0fca3f9c29105bd05ae2ec816b0be91a863f986a09baf1d3439149c78d46271a6eac34f0e49374e34d872f04a6370a6e8c229056d373e24b86950d7d37360c585f49b9717542f94b4f85222d3a6e4cbcf12ea02226e3c00b0111371622a844f0ba1370e2ea861e9b830cd40c582ca9b7f05dc0db4dbd8cce1dc2576c20b15da08226ddc5650ac623426dcc7311b6f04fc2804db58ae61c5a6d9c5ef07bd36c634b8b4a988b11f462248eb899a23aa6d7c1ab05a136b6238847d0d7d05760ae85cc9b570f3c2084da981f60cc264fc293193d369e3368712811f03440474b3f86862cfc15f4111822231e663c849a9b4b157c3894da3866a0afa6d0c0fb0aa131ae58681da91df015c4774295852a31aa6cfc3770d2e1cd2625c4c1189526ee1ea89bb0e25367606d80dd009602b26cdc4a90b3213fa6ccc02111a21f6c45d81370936173a6cbc08509d932c621a8cb1086d365614586e09b270d5457944fb8dde13ea6c8c00b0115362e16782cb0252362a6c7c2a305960d4e1a883530051363615285e5059e0b2c30786110252119c6c5c24300511fce3b587f29b13166439684ff08f60ff263ec24b18f9361e38987170cd20cfc3b84d85803210c26c0c4bd1b01360e2f286129b0314642754bf588d204b401444b7896e2fd26bfc11b01fd35f62c98a6509ae0f6c64687311846172c09d825711952eae1ab87208a7314e4298813b021e2eaa6bdc7230e3e0d644c74d798c86075c3174d77880618c26bac3830e8535ce3a68d718d5e2aba6b7c8c5124605540534d6d8eb20a2c3744cc3897e330c4f64d6b8932159c6aa4cbb886e32ec2194d698252022219cc86d067221125dbc3b7176d359e06883a89acb04b4090832e96371bc43898b3b077615b42b48b1a9ac7168c3964d618a4a02226afc11f01f9357609183ae9ab7049c0b34d59824203fa51ec2e91479355e16682d1060206da0b8c17103a135562cc85ca919b0f6c1ec88cc9aa7140c23c85009aa3071c12a861e83cf079c059470d83260a5415d46598cb21c326a7c4b10b1e13fa6a6c5a70e61352e13487409a930eb41d486db0eb9351e24a84309a8b168c3984d438e961d0a6a0c4b10b1e140269fc7510e0934f625485029a77176c69cc5dd0ecd04de09a81370e6134de3a386cf0e852cae2e98b2a9a6b1744238849a9a67157c38b4d318956157c26c4d2f8d1a18ca696c385065534ae0eb863298bf146c62f4d298f4a067a693c4790c39349632387089a47166450d4d218eb6195c3864d1f8cc634762b487129a3701b417382911a33066415d4d1783b618d268ac7590e4105061bc82dd02821cc2689c66d181e344622887129a1f00f40724c69868231a204ac379012a0b72686c5771a1712fc2784d098b261cc4299836b01be0cb23dfc3470ed21efa683c3710532239a682c0d902c602b2681c5710e253406167838b05a133fe04d850099fb1da43df834499f716d43a14cf98ba61be267bc5d30de133d60368c9e99e70d241954cf184be0a32599c375166527c617a89f099df1d344ef4ced88121452226c44b089a285a675c119022a283a674c51f0a1d339e34a859d0e5933961828b8a99c709fc1364ce186761c5266fc377166e1cba2f7c7130de217bc26b4cdd82be174266dc1990be933660ab8151065d335e2eb85d90ebd3356185870699a707240f54cd1833225a2667c3090e1133363228ccb8eae1c124fac43313ea10da547c37f151d33262b48716998f155c662c15b0b99330e2448550998307242ed82df01321d9a65fc085059932f601280230d1532ee1e68481082122f61fb83f9117932e61b283670051243e390871f06ca0d9c4874cb790ce32d62b48a16996715a426b4cb1878a1042657c597172532b611c833099570cb411b8332995325ac19882631679329e0d8860e919b064c4664ca5868219bc38a4ca38bb20a543784ca18baa1a3c30e868f0e5a11e43978ca102861754331876b0fa217cc23c83b70b320fea650c253130d327e19d82b8993b0bec4d34c9b8ea22f0264cc14d014d24162f38904992f0b7412982de992b018414b82b8992713b4277812d12b932461f58c1c991f16944ca4a5d87e22972646c4ab0a65322e025808899130a243724c8784ea07aa0b7c16f033d2e763bc8b9c990b158c2b28bd2990722ec60686f099031cb4347889298ff0dcc63ec6970e5d256633f895898f71db40094c7980421f6a01dc5e1007531de6368c730ee231d62b686690e2531ce2b78c71867e1c5a637cbfd106d31b619e8c698cd61c52633c33d0e29305660a883898cb17740e1861e98c3153419b84f098b3172c09b85d098931dd43e383de986f126422986be98630fbc60e4c2d80be13c260ec4bd0a2e13aa60bc5d51135305600388a291db062c47641ed849607b2608c4bf0aee13b20bac175041d301e29487e0980719a435f4007800e208a600c6510c1d2fa617889f097bb12f425f8ba4976f12cc27f4007800e294c1b882e518b12eb662e887e97531de40cc8b9d8fd219c23c1c6eb0bed001e00387830eae22823f2c3090fc927f625484fe8fcb) (ReplayFast.packedGroup 6 0x32fe2c68bd094c70e4c1c886e4942b0bec65f431f94c63a34661831f01e60ca425f854b087a00a41548289142a091277dcaa10bee2222746ca630c9a298c00689ef1e463c340068a6313de3c8c1ea86410cb63c7c3798aa106d6153c77d83290d1a3c940c5872f1d193c9615480351e053c8e2d986a91df53c7e2a5858d0b663c2a746c5f7112132de1688c9d0115298e15480351d1a32dc66184bf06523c2453185e50c123c663298f0294c70aa465b84bf1e120dfc531858d1e233c3c44e4a6385523a3465b84bf1e12330c18f872501e60ca41bf800907aa152c21e84870052298c214842b0cba13b478881a71caa3c7c78c889c9cab223c44c88291caa20fa78ccc811e313c7e7898f1f1e4322bc2cc88749e3f3c6478d8ca11e3b16644354f1b8b3221b278cc82b1122226c66888409e2722a42cc88709e2300cc1228391072a2d746ce8088996f3a343288e8d06fe00341ea83f313de117c20b86451e2616b465b8b5f114132de2c68cb695432a844444cb786d61cc465b4f0383be062265bccb710ed3a361548f030bca26a41bf836b07aa3a342d68dd51e2d3a36781837f06d60f547468f111e2f22844378985196d3c4e2c384929e2317941548ae49e0b062432a81de9e070dfc7818cc306520c7c7888547087a03cc0148f131e093c562cc886e9e0b0dac5e88f0510dd3c4e462865f03420a141224f119e0612fc1bf8f0d0a953c3e64088a29e1b1634785c36b17a13c262f486f89e070f544f78f03094e3754783c8a1196732cc42f4f058b32228a781c54b0aa216b418f87251e03228442f8cb510dd3bfe16582d105fe022a746ceff087a3a3277fc54f063e1c9277ec29111c93bee2a584bf07e6117c20b84929df307244fc4ef7829a014c0564ef586da0dbc45d4ef383620be41694ef18cc617d2777c28b0c860822776c4bf19862a7c2a84eeb9d620b4258bcb1709e13ba61f0843108ae0f4a755c0291d4a3aaa719c1a31c653b9e2328ea485430a843784ee59d621be2771c6f5059d3b862f0862d0c6a18f40ed4edf835a0b4a071c08518bd038607080e29dbb27bc2184edb81420172747c5e11d1d3b6628b8e4c9daf1e5c0724ed5924a1c8c1b189589c8b145c7224ed389de2da40444ed184fe080a73cc6ad1cf13b3e206800e9d9b2e2c1d74ecb867e1dca764c485085d3b1e48286349d8b1a9435380368f4b1e943ba4ec38d461d4c3a24ec1881e00da75fc12b01153af62aa8ebb9d0a13b275cc23b05193ade0d582ce9d6b1ab435780369b1706cc6c586129d6710142894eb1854e3abe152800e9d5b096c1464afb88d21d5c57d83af0756049c184802904722b841974afb88d208f401481211aca0cb412c8afa9d5702041664ea98abe14da753c6db0daa0912752c35d06b600a25ecc4ab17b13a8e3ad8aac94c714645314ea18a46195c5494e9f8e421c7c2bf8cb8834b06943084e9d83460b2a642c7230e3e19ec65c45a798fe169c6428e9b8d2a16943964c8586ea31b46428dbb8efa361a2d3cc7f18da1cc44b685a70efa22ec6dd8d869d331bdc0d3836505a13a5e35787409d2b25643924e9386fe0caa748c34d069600a2747c63b13913a363928e8b86b20d5c0144e898e461c7c1ac89589d0f19845814e85897a21ba741c72f12da1fc2740c213065539fe1188cfc9ab30cc4195814f1ab139f625684af117d39ee32086a51cf3101c3194d45910635144574e778af215d40144e758dee130426182cf0346003a739ccb90e4239c612082d09cdf07fc3444e6d8362329c30884671b1539ae26480a69cd3090c12082d296d7020417d8b6a9ccf1914218842d0a520062732c50d0a2a147c0534e63899600a446c843f0a9539862458e5f898a154c494854b1cbb04847084e5b9cb2143c25e84c90115396602580a69caf0e1419582650e8d2d0e0ab8b429cab17540cc85f69ca71bd43188b6f1ca309a40ed4e4f81520562726c3ef189e18343088b6908d209040144659860e1d6c32c49178c92245a725c2a9001d392635787469afb29942ab84ab0d1e35f2708c14d1c21391e31b862e9c8b10142864e0d8cb63832721c1c9039a0672687c0170a5504f629b8531027a343a720c6a90e7d38fe1c18e3d870200da71dc4a917890296052800e9c732f9c3734e37982a20b271acca1107538ce0ea820699c705dc67181bc9c6308fc1954e2f8e621cb4298825708ee1fc2716c299105938ae22d84429c53163c2e54e27909e212440b8cd1109538962a9854b024203f2711c0230b15384602980fc883f1d0c708873e8833106420f846a9c4338742a9854b0242387e230858a9c3b11fc22b84a49c3727bc2a9854b024211942c54e1989521bc270bc26b0d6938562088e13886610d422f83f29c23054c4844e0f802e082a706c0170411382e13480369c132ca43894bbf8dd62efa359c1e31c11001e15780068d63047401445878d6200d435945838b0600942c34e098e523052003c729000d33d61498cf494bb19dc52e4d798d4e35e25c2c5e9170905d611281749933014c64c49c9939200da703c865115e2fc443a4c2d985a0aea702c34f0e45380e1b88ba29c030aa437c4dff8eae1c7a6fec4bd0df137ee2c9855b0b9537e600480889bef147c21b4df58c96246a6f9c06d05ce0ae26f8c2e7145d37be18382089bdb16744ca4deb85f2)) (q (ReplayFast.packedGroup 6 0x12fc73b8fab1f6a17f4304828506393ed607680d51f56196c7d94a4b912222a452588ae9f5703541f780ed01aa3eac7d9c5771f6315547bd4f8382ae3e0a7d7c8d70df13eae07680d509d20864232836b1f56182431b8325113e2e9c7d6c8391dfb224c77e88229f5703b406a8e7709d2086423283d50c820d2c79182a3064a08d40d38f6b06613dc615481b89e2f3bec2f9888896a316bc5a8432585463dc206ac0ed085208644ed85fd0c1210ac20b84270c761954326832501a9243e109800e81ab276c23283d5121e035437b84c50a8214fc29d836b0b0e3c5c24988d906ae0cc4131837d006d3ea60a9803681ab035446c835718820e5c18ec31d0df103561b5889f174e15542c5875d004604ac093812d1f520dec048828d01aa0c341d94fa990be135c37782dc921f11941518f811b1e162c1c9890e864b0dfc10c431d864a0c741224f778b5e3dda7d3c75112e93e9616582d3054e022a786c2ed11c938f63ab89d4843308647868e3d04313e8e2c58f7d9d623e0210cc0ed0432002c2658f7c9f43291c41c4d019a023a9404582fb05953e7e4328a1710e93e06095812d05a13abe0198f8084333abc1f782189f3b22847c9c839148e21327c5cea51de53abe10c86090bfa03b4232855507aa10a460084170c7619547c98eaf11b215f47c589d512660e5c1c982451f360b2c13182a504393e6e60a8f3f90863cac26b4eaf88ca3abc095858a9d5f0dac7578f5b1e7d3abe7578d009f1713147c54eaf9f223aba7ccc84310ce001c4174f939f263e5e3a689d49f2730045a884650aaa0dac1ea858b113e04ac090812d11421c5c7c982d10dee0a941538f959eae154a7c9cba70672285c41c833b10853e461538d009e633cc40c44f8f91ca205a7bbc4c51e491cee75282cc843308642c6873b1e1508667bb873b097e08647c183889f1b1c5c450421981da3ddc21384171cee15dc2aa83d504c6099c1358f871ef63224444838f04323a9a7c5cf850a262a7c0a98f809f0b144c70885528e7703b47bb85770aaa3e1421385b30e7a1cec0ab803704ba1b947bd4f878ba618d45504f7d878e3df27c2cf77097e03b473b8577084e0e047c38f849f13016c07e4f878aaa3dec3a986a919113e1601b8f838066053c54f85529f0300d41c44f7f8eae2f027bbc0ed13b627bc1b58f77197e03b44ed84cb13de002c7becf730aa53dee4508f799df61c4a7bbc00b1ee6132c2a98e3d82ae16cc71e4f758e2622827b9c121029e03f27b8c35305a13dbe25f854d1e663c0a7b6c2ef100d3dae07d800e9e9f23ac7a78f6991d63d5c2a54489806e12246d04f67801e36862668da09ecb224c347889c9ec73a9451dc2a714753d7638b8f4d8ad2217a531c5150a1a148464c40ed81da298c7ae8f0d1e8617f47a64f3f90aa0a6479f4f619c22153a7aeca6301da0e042fe8f431eb90ce619c881a9ebf3a941684f5d9eba237c7a64f5d80662a7c79d4f5b9e6e20e27a8cc1510a93d3637c854d0a9601647ab4a6381da298c25f8f511e9a3bb27acc5ad006d3d5e1e3800e9eab0ba44204f539066338441c4f5194c63bb40a78f33097e3c0a68bc6471a2d0c9e19386f89e9f132c0074a6394c627bc0768f430aa23d3607d8327001e0f2437c4a6381da298c4f78f3b071227bc01b8f4b8b663d0c2a54f498eb21b927a3cd5f0e493c3e08f8e1094c727bc0768f430aa2152c5318381006210a47a1826704d600d420b836b1e1e170a799c04d1e653c3e2c68ec70e62163478788a89d8f14440298ec694c700c421584291e8609741358035084e105c372873b14c60e642e1851100a6326479980dc9e87132c266800e865320cc38a4219831617da076c329043203b47a18f4586f600da194c21901da3d0c19480369e87055c0a789ec9e531c54424833b10690ca601880ed097e00247948eec81db086407683290bca18247a1803701f2055c54f854e9e870aa41338f3d842a0622455c387006d0ca6076821907aa27bc20b88ab06513bee41988a09157055c01b83851e190ca6154854f0a9603e419486f3006e25f41358189170a062c77d40ed801a002407686f30bfa0fcc4f780251156152a076c2191e7a182431d86550ca22a7c0764f418e621cbc789868f1e353ce6428884313e21ffa076c36b1e7203b42c68157006e25f41318189051e0a941c087311e7f20ac456884105e620ac472889a81db153c076803712fa098c0c486f70a953cf610c800d07e627bc79d8025001203f42a78e3d0aa213142e14f399e723cee0ab814f0a9d3ce6004803712fa03f413185510dee062279bc00710993cd618f8c1510aa21244258ca1109d3cce08e80fc863f30544294219843212fc18f80330012330c794c0fd023a3c0e21484ec934b0a4c4d24de39bc618d210cc31f006a00cc1ea8f290bca18247818487091210a431d865507122d4449281df11420864798c2a519663cac42f84a912ce20c2797c861095221c210cc0090312086401180fd0a9a129c6594f03863e00d40198f0307113cb660a884c9e57211425488429e4b10a420b850c9e073ca430485e5063e00d401980090b663c942a580fd0dee008c31d865504323c0a794c31f006a00cc006800907e627bc01280fd1e4a0e22793c56910b53c962d9854e9e4722245508f1f8bee20e4746c19910450c7e1b5837f063e) (ReplayFast.packedGroup 6 0x1d4c5035035855237fe6ff9030a06716b478050318a96153422c80f3005140be0768f070bfa3804816cf0701da3da46048f66a05703e41995029866a404a813c48d092218d2812c5e91c01408e15485e91e7a076401b502184260622725ce4b0df1404e44f883911123a3451e41f783ee09b265fccbf10513c1e0768dd507aa3c1a637cc6f10c108de1968333046e0d340144dff86963a0257fc0ed01aa0a8c6ff901308ca13a473b835315fe0c92809c4292025407e1518349142940761f88324a02703b46ff84bf01aa13b4043807f05460fac1a98029121e0caa6ffc0ed01aa37fc23289db06a625ac07d901281a30b4406882ca9bff03b406a8dff1b420a8c007901d098a152c2ac85ad006e0854679501d933e3fc22a2c5450665406e6e988d29e7b3cf401b4cb785460d2465b50138c120a8c1f68353064a0cac4b5890f0d6137fe151845913de0d4c304832b12d60c9407d86b104263d5a076c0ed1eee404c6008dfea0330a644264b73806a2dca80bc1a7001d40566508848a02703b47bb86450cae40361ea8fa395423c5a7cdc32911410ad625f8f89056a3bb27bec0331e653d867b0850e9c4f389c4164f778ca203b279fc8a510b93cc6792887498df15a445348a58ad2226244bc2d105960c0c04541818dee15442ac8a7a81db03b43048181112e18ec32a864d114a15dc2aa83d518de3d448058f99182a205c425868f09ae1bac5164c6f8aee11942aa83d51eee017c7be884c914b03b47cb889781da18ec076864d1e6231bc44b88ad114a1a3c463885098df3cc40c080ed085211942aa860907aa105c1f786551e7e3e6c18f8c6f0b1a3e7e60a8f511096265c4274c6f8a2602443fa8ba71fae31bc40b8a43109531be5238c6f10813e6e2328fa29e7f3e6c79f8f7700be3df626e886710ba2ff44304f779d623d7a798c18101da0fbc232860907aa162c7bb85551e7e3e7c5238f7d1e6106060c080ed201a18dc327889f11464046449884d1f82208a806c181201a03b2807c2e9107137ae7528deaa01b18ec80288a2a017213c003883aa013014c0074937898a24da803c8530ad2210a802cf651f85400e0aa814d0a9d304e6098866a0033f9439642019a9208041d74fff84f609127e0c29905da3f027fec59910893c3e262854d1e1e144a7fdc54d0aa216cc54f4ff9862a04ec073418181da3e5c0c04ff790da238c4044ff5972e21ba115c6c504561afa62dc31918b60c5a7f9c8451e4a291a0c0c0ed07de06025a3c11f168d06060c084c51fe30f547804b878dee2e1c7a14d5d82523572798c831196a20ba792c56910ad06060768f250c1217f406a83d51fe218942d98a9f0aa201640078181030a3cc27f8c0ed1fdf17f437c4fed87560ebc1828ae09e633cc44504feb953e3f6c2d987449f7f29ec37c4f258b5e3c9279ccf39105908662fb85f30cce06763d2819c81db086460080ed124a1c94253835f1fda192455087f50de103b610c8c0101da00cc54f8558982321dc4338a1b102503b610c8c011f7e3fac2148c1107e627bc0764feb9fd6086460086491fdb1c941af8f2c9fd7086460089249fd30be41674fe7918e21227f2cc170d1e3f8e529884e982f294c4254a4b9122305c5254afd914e21d444c8afd115d3f5e4278a4710753ca63318ce084330f5410c8f07897e129c7834cb39df622842f98f288c4b1d1c7ed854a88573bec1ea8fb911423c9c2f986eb196508662158efb0c4a08647e2c5551ee908667eb8fc51f9608627e1cfc30e5d3f860d682ca9fbf09fc1d54fd79f623f142148fd69f8b3bec1ea864915423dec45085f31e4d189621484170c4a228c7ec850d0b1a3f127eccfd911453f761528f089fb7122c54f4fd99e2a3f12312c42b085203543128fb11fad3d4e4268f5311413f5e10c8eed09da16d479946258cbe105c4ed83f313de0094013854b0aa23e242ac88e114f61abc5c286f90e82086c0db862504da21341d188a105a23d4a7eac3af07560bec6ad4fd386760c627e8c5111f9f012c0074fc186e223927c4c54b1f9a1542716cf3305a11fd61488e2c88573e243fa84bf098a13344ed83f313de10a421586410cb600947e5854f01fa38440a288a31e5a3f0417d80da8feb1fd46008fbf085230441f989ef0aa200945bb8641144e016437c4c119dda30447e6c1511e651fd63fa8f891f9716347e4cb7d11453f1e17688229f8b3f0c5e84d0586e2214a3facf890c82196c21584291c36086427488a31e4a3cb47e082fb01ba1fd46824fc1913e2a847e04fc386e221327e0cb91109a0a641b88a5317ae1bc427c83389f7f152c10c89ee9f13035469b88e10d561d4c3a04cbf833220fa600c57713b5281e14186e4864f2b841d742198a9609447b740ed8aa200947c440d581da119410c80d5140e132c1e383c91f0630041f48327197e008c5af858a997f132c1b5802901e632fc2a94fb585fa0b32600c21901aa03b432b855516be3dea193c4cb1f6a0c9a503c0d5140e17f43048c00940f03b423280d50cae08642aa83d507e612fc27485771cee19743228fbf05460c940d38a069f7f3bec3898e549ee30a8c7b84fbd84c609741224fbb96a23ee642f8a1710dd3ede360889c9f6b0e1446f40d581aa0f241e384cb04320dac1bf8cbf064f0c9c2a94fab85d220d218ec493006d035610c80ed01aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec4758cab065a154c73b812d08b6162a819c58d206d3dde326902f01aa3ddc07c86130fbe09f41548332a05f3d9453a4f779eee0354326902f036a0aa400487df06560ccc08f9035066a40ca81ac4bf1cee13c46b084eaa0673d74450502f8fbe3d942c3823b047e06a47cd4fbb83ba09b401b4f9b94ea0cac37b82ab03ba09b47cac0371187230c0074f7781aa184a13ec7df04fa06d2755c2fb1d553c8e37b83329e3335942c54e319c6206d2716c37b1e31388e1a08716878b0a8c25f800901f623ac03f83c50aea06cc19247b5995639da13ac77d0f6a09d26ffc441001d124e2208036884f009c71143e78bc6179400743c58aa6116c1a9832192d60cc41318216863b16a4469427d847e0cba08dc0f9006d03b6265803701f2154a06ac11b04fa15dc06a80ed078a15f42658321078e154c708800b01fa24dc71640d5823609f42bb88d90642155406a83d51bfe105c214850d1f7109f608d827d0aaa3dec32081f684fb18ec0fbcf2313a20f9c08d8429082e15541ea8fbb07ce09f44f7811b08ca0fcc26583211e4615f421484170aaa0f540fb8f851f7107de1f3827d13de046c23283f309960c84791855311b2109c20b80d506ae03e418e865f0b0e124c01b827903ed0c761f3827d13de046c23283f309960c84791855301f223641ab8427082e035432d87210d9e0c747cd4f2387ce09f408d846507e6132c1908e1a84fb09f41f28f769bff1bdc2a08caa84fb09f41f3811b07aa10a420b8b510aaa3ee237fcf65114514fe1a982a3112d09f632686090642046c23280d50dfe23642be8dff082e109c2c3853f07ca293c13e46ff8642046c23280d51e4600a4079812d065a1bdc15482ab1f2914fe249853f0a861bfa13ec03701f209f40074f2382360f9c2328e229e0f072440c490f864a0a8c11a8f06863b084418e46ff8aa609f465582ab1ead0f9e1f1811b1cee119406a80ed1d22235c196832b01f6243a190c321023614f42c6846501aa3c8c2d785ad0b620f9c01b86ff1f913fee0e488228dff1bfc47e88d88dff162c09681271aca096437f49d18eae274237fc3af0dfe0ea2190cf230b5e035408d853d0642236481388fd1f953fc613282610c69339649983af19ca0eaa791c11b07ce38b62aa88ff87aa3ee247ec35711f90c861f3811b0a7a163423280d507aa162c093812d06423c042d790270eba228c5be832f04b20eba190c11b08ca0f9c2c5812d0a7a03541ea88ff0b5e0c84320865b1f9625ac791432187ca0c8247fc3e71fe114ee748832e87cf0f8c190c11b01aa03b4232853b06420fcc46b8fee864314f473b827d11aa32aa13ec2a904260cca08dc8ff0016132c1e383c904fa046c2a5427d8e4a15442ac86f90642357a08dce2d11fe09f4265800b01aa0f9c8178ffb0b6a2ddc6af8023023619743a883af19e21d02817c3e71f95409e2d685b1006d345e24886b687cf23fc1e384cb0aa203cc2ac827d01aa345c2d98751006e3ffc32e83e7001a06e41f08dfe9a2f23fc1e384cb0aa203cc2ac8e2d0b1a09f468b90270c8e3c42813c3e71df60f241ea86f90546303c4444d178b1a00dc24883c9078a003468b8f109fff0a8c1a482fd1e8d303e41c8c0f10453d1e195825907550f9e30483e71bff3a446ff80289e330a0c1d74e2d8cae09f26e4cd5d1b9109f647f83c7099609f42a5442b9abe38b213ec8ff078e132c005827d085615442ac8f46885723fc7ff90270b5e3c6421549f993f22002813cfff0b66109c47f84cb078e156450380369fff09f47e54e8183ba09b213ec27d069e1c9413ec8ff1d0216bc78c827d08570f8c2154f9b9f363a9a78cc3d507d23c02740c8ff078e132c2a8855904fa3a02783c35306553a061e484cb1d020f540798f0707c640cc01b80d51e323fb61f080289e333c641088dff1f373dc41954f19850a1d747f64f0787aa18241f483e700523c1c784c34b1bfd3c1e81980369bff08447ff427d91fe0f1c26585590aa237fc13e4e8186421be26ffc0f31bfe0f847484dff81aa37fc151832b07c20f540148211006e16b41f18f009bff196c6ff41f7842207dc1224dff9d0200341ea81b907c20f8c6ff4e8187aa18241f483e71bff40cc014803704223a9a644c1db204d09f647f83c7099615442ac80f301aa09f415183e100520d4c19582110466395401b427d91fe0f1c26585510ab237fc079842707c2196c0148e91001a06e46448037042209f41224c898922322272ac48309221b926ffc0f307aa18241f483e7005240cc01b821104fa0d2c1224aff90e2218450d880c91ff37fc78380ed15fe0f5474083351f36152c2a68f69206223fc54f83231e120d5c11f8657006a3c6432e83291ca93c662fe8f189f3737fc0768b5f1f3540a63a78ab69f3703b47838e8118121544190833520523fbc7cd502d90be21bc7b3ca1b10153a0678380ed01aa3d9c7b4903105523a027b3cc091ece0aa41958187830e1be2814c6571bfd3cf60e9826c9bff37fc0769035069e1d643934dffa06a196c8178aff01da3c1c6ff8c090aa203cc2ac902d055203541ea902906562c343ef8213030e3cf481c80289bff03b481682a91e0e03546ff503581da3c1c06a902f205a40d4604855101e615646ea82a907aa228419483350656084c10a8029006e40e61f59032a06f3d943964a078d56) (ReplayFast.packedGroup 6 0x1cb4397859f06d608647f3834912d62b84100421999ce0abc347849b10b63c9c68e87171b622be446386691cfe045461588ba831f01940c78219049a30646508663106e3c6c436872d0e62339c3898b3b194a1a5c2b6877111a61f2c09f85010a0a12cc1fe424d86ae019432f82f9031e086460c8ca10cc61f6c126873119ce1c4c38a836b0ada0cd45e98d4910962b844b54c1991322fce79089968fb7328433188a50e2612fc2aa8c208433229c44a8f1310e217543db8a85208e321c6e98d98831f0d5c032865f031e08643ed8bf319423b423edc7db113220fc2ea868f0b3a167c1488dc3039e1e043bf898d143f13dc37847db994220dc2ce859f148215b42b78ca51b62234a10cc83b112a229c81b859d0b3e1edc6528d10831f131417c8219031e1f6c50f8bf3932e226250fc5170cc629042aa84ed09d61c5404383eb07c60cd40148eb11fc11f6e0c789971149126e0718ee707c63ac20c7c8a7112a17540c7880d0f6e2a148238dd3132a1f6a0c7c8950baa0abc3db81f7031e038c4304219943e126c10c824d9132198c2ce859f148217142b6856f0d8e1afc38a824d0452234a10cc2f9055e131427a81e30baa1a3c65088110b3a167c0fb8c19131a261c463821910a6219428b8efd1cee13aa10cc5d515f2073c1eb878100361dfc10c83d907f5126e4538895101a17542ce859f0f6e411c6e9877d0fb21dc424d856f19b9287e2c684c50a3e005c8298ee7114a175428f858d098a2fcc0fb898d1c42287a5f9c8951ba62fca773c0e318423b9c50a4bf3912a175445380af0f6e07dc0719051208e2fca768cc811129074e0e98ed093ef0ba44fb505585de2032452c895110e226442e88a51481414e5758eb0a0a321846508864a09f21c465088749d4f1d6439383b302ca263a610c5251b2d2fde177881285431dc45fb82a10ebd019603288a29537084c0d38ea69427055c610426384c60cb22a7c54b1426153a4f5c2110655047e2bb89eb0e3e263c54d811f1dda342a826c67d06c21c9a269c4d30de1412e004808aa0930be40d682029bcf289c6f350478cde17d4116871497a7319c5e94edb80f23b6a81cc1cf1b853c0e25f84ea9dfb0d440d682a30595319e3378c669bbf009c0d682a31bd5019632d80649b6b32943b84da7854a068c77f4d119676406a032c065113d283615590388fb7008446887db1419321e34c83f90c39283645d849b141931c673b84bf1f2a021c7814c0599721c925e9cc7317a509562b98c7083d70954397824b04a607aa5f9c59d0b3e15a43be8c570e2e1f640898b4b8936174258ec68d145928c622a85f28f6f19b46888dca8ce71a6c5a541c3868636d2032c3570d7619cc444882300ca070c4a688a111261cb434d8995032e2a146cc87618ada369a0fbc3d5146207da0e1c8891542275c0e142e1846a377a0e1c85f11420abc3f4818f9a3a15a45428b8d1cfe1c5a032c89306ae222455089d71142208c03282ed0b1a16644378823031e208c28b81c90c421edc170418f8e5628b2032c2ed10be374c0cb86bb0ec225b42cf8065005e063c0e187b9190d01962cf80648ec3065c3b047e987b619b42f9476190be1cac77e44f788f213dc58e467386ae2a8435d8bf30e1e222441c882319b60664179866101aa17dc823845310be0f643ac8673043e301446c884d069e1c9a339c2f30ce61f9c3f4877900de0a543b082baa08f15dc685872500be368a822cd0b0a4a0cda5f9c8a106ae2fca77ec72d0c3a31943978479028601925f9c82310720bcc4448aa119b619bc44990131dfa0d0c51683790d322fca821c401001d362e0138d8a86af0d5c451501180fe342a596c1b311b21c922fdc8c7109d0d5e808835720090d6617787fc86af17ec1ab895906b215f40799011205e2cb481b5041904628b44494b2d8b1a0dac596854ca023227c2fd867506ae193c80845fb8bf6228a81fc77d18ed15c62b985710ee1181e29288b28bf717ec3039004a07b176c30e48b3897e22ca810c5150842143a7cdc2730d893e5625f8087207d340619d8293062933063c081ed8bba33020e3c1c703d923c647882ba8c0f228c2fd864f2022227a302c60503ed17ee7cd864d06ae181c30285fb0caa0a8c6808689004a11742348da1135232da680c3490546009c01182391f7636a4680837d06f612fc0ef90211f2940be7b2872e9f370d5c30285fb0c9a19547cd4fbb869608e41954f9b8b0e1984451902f1eca3e6c344844708ba11a47dd90330a953eee45084c5113e3d945d38f750e2a21bc08c88390682224c411877515f228b41488cc09f37009c1a5823d04720cac29d82a901f23e6a7a5ce7713d9122624488ea9bff37fc7a54f778b66390253ac6a90dc90d5e4518fbb20823d947bb8dd511b20d5c53a86f5065a03ec1f34fbb9eee03543098fbb035e40f27ddcf7701aa184c8208fbb035240f646c8dd49f77184c81e87df0b0e06d411f8da9001e1f7c0da823f1b52132c4618fbb1e8b0df47a2504193ae3dda08dc2a9066609b408d4da9855636a281ec99f036623627ddc1b504761f7c13e80f91f753dde451864d1eee40f481982a30de63d941f3872f06d640e281ecf7701aa40f4309503f9cee13c281ec1ab1e8629a27bbc6551eed40ee265854d0a9603cc21f80289eef19348178f770de61bd41f390332073)) (q (ReplayFast.packedGroup 6 0x176c1ef404b8a0a044402585ff0d6a00c458e8605098a40843b783e711422f4c2628b1b001e2d462008e648edf014c54085530dbb116c2a64505809604442ff86b500622c743028a4b0aea141422185e30ede22822ffc04b163a00cc24585051142122c01986050bfe1b747a18bd316371c4c330861303563e4a36ec5530a9604847df45ff8de61bd42ff85530a963ccc2aa8717066a0b447c945058c0a12fc52585530af203f445085750aaa1dbc2ff8f631f250c46213854c8097012c45041ed8bba1d7a025cb1d0a0a1954426804b16362f4c7ae8c731e021c4c36e833d08a63f1c1888893104621bc0cb81ed0ee9012e032811108da2c7432a884d0a0a012c7ae833d17a61b741b7836d1b76227236ecfc70dba224a02ac6f50bfe0b2a025c033098a1cfc5749021080a0e3c1c9836b16a2399428f805500962e441668fac963701942628b1a8a0b14140328e3f0e8d1dbe2aa876f1ced2c6e58d8ae88a0b019439f8065163a18140198a4b1cee155432a80350a0a1d1a3b7c7130cc2184c0d98f928a0b0dac1cb838f0e2619847e3850503663e843fa876e8a0b184c28282449aa309ac6154d49895229aa69bc14902a6036a58ec8a102222c74688cefb19bb2f4c3894c8785f2068c1694c7185f21cea62ccf2f17892c764508111163a31c435a803118b1282e8108b511c2210045054c7180ca31c41c1874698e3044462ccefb149a2b52615c383006d2cfe14283a896370e0458d8036963b2c745508b3f032d2eae42988651c7621d259fc1111df6131481084050a1a147c64c8fc50a992c76088868301aa00cc7d88a4a95370094234854e941b1aac1c087448223193408849f9870e003c4eec4cd14191fe622d85528fd3210c7838ba28dbb065c41186ed11c91b5e19c82ed10351b4642e8f0713f11a7e4f68d0b029e3cca282c5e504390f6646c867d17550bde1a4901f1d990a861a88a9a8223044444f429f8d561d02088c111111107de550819790be21bc71d884c8223275c032829f06fe07dc3a985050ea62a8435d889310be21bc4508bd30fd212a426c865b123a208c0cb82f70b1a173408885ca853f275c0fb80650ea61414550885f10de22845e98f01109a1fa4254871307b231cc2f7866f053e0a821ebc2ed03920a643fc42f7963a1d120fbc0650ea6047c450850510de224c44484cf15421aec39481f70cb60bdc1bf869f0692407c4648ae1075e1b5c36886dd05121d141eb87db0a8e11aa34fc8931046065c41c8f1f05e6066466d8b3f1aa219b446880210fda1f241ee83bb076e247434f861c85ef208c3a9811f114222244268c2b1072181c40582f713b930ae17987f68a0b16bc2824c1985222c5a3dac53d0f692f4e7a688a08a0b131428290211eee34dc3558fa89787124c2214b1b8b5e054c8104ae7860a0ec256acf6f149712fc2a68f3309e123de0118f948fb731c4014476f9f1e212a282c5af0e7d13de1c185b50e890f5e1bf87450a7a23221abc0a1001d019603288a284931a4c6e182490d81063e34986bd18b222ea05bc577097e1c8c38f83551972119c22e8f891a1501961ab888900ca227a034c4a917850196449835700ca197c28287db031e19840f18839113a13dc26783d7003a202c6e5898d05ea057c03483b7016e0f7400a876f0f9113de1eb8a4b0ad6217a1ebc68f121a372c35f8c37131a066c24b8021076e1f243e883dd11ee0fea0c7c7db0a0a019406a818f112620e444e83d71a160cdc4f6858d19010f5e4c3880b10be0bd427b806d0e1a3d94640902f19ce17142cf825304560f5a0c7c0650fb614140c785550aee224c525ca4b107113de4c684f71015292e44e898d1016217c27bc2f500da27cc3868c3d19021f3427b49ab91b21c6c14283aa91ef2434466809917e11f6e449835700ca197c182801714961f6c3308ae68fb7292c34785d506ae019432f818f17a61f6c2928987131a2c6c4378bf1190e0fdc47b47db80ca0d5c32f818f14962f4c06a8305002e2b54781885f0fb621bc24a859913562fc256aca4b06ae019432f818f002e2b525e9c0170a3e2b54392834f131a32041fa858d1e1d2b5634781e30aaa15ec46c821f130e1f6c24a84a50d8a172c236824915a92c6e50288569633231c4224a4b80ca22724bdc52509d525ae2bd871e8fb7175434781f712f514160c7835700ca197c1af82f9154225ac2828725159a292c3ed89a71e2a2df2525c2f91496269c16582d3054e0604152808b1eae3072525c661154237324b5caa106be0be400b896b0e4a2b343ed8c9d05960b4c1538181054a02140078e1d13de11741e58687085e0a1482480cd03c2099c1d4496b85f20d7c46c81ad050a412416582a503c2099c13083ab0e3609123edc6611b99141617c835f0aee23642be81ad1f4909361b58d92831f063c1ab8065112222a4457889b0baa197c12688410cc6292c4b4819b05610ed625f80fb05563b6a158c71505622c6a126c8a9112222bc331889b0baa0be468f8ef10316269c525885518e631b452087150ada0cd43ba82cb0f8e3ac41da83dc843339a473b420186d62c620c7c06506ae063c44588870d1e080478e872c84030d5c0c780650cbe080441a888f1116221c34781e318d22cec3968ce70b3e36c40178b990f723e6a100c4c506ae063c44780651116221c347875d0cbe) (ReplayFast.packedGroup 6 0x2c1a549c6570a522a4a7a3c46309493d0614281af13bd3cc6031889e9323128c4c84f0380de15ac26c4ee780de136275bc667033624326c3cc6d1b0d2c463948f4092d72c440dd496192d6258238ec71d16bd2dae1ae8b6a9d5312ac75446ff8d761bfa57bc5e315ed338e2628f6096232c446714b1d8aee2c72739c37b1e8d0c8615183209bc713147c24afb8bd2378a38ec71d15f532a60138e7296d7008c5b54a81854632a2359c2af0d65072e2ee81ca92d72a044b54e6f86f63ffa461cf431185243e013890e856b13a415a4e53801a394a714c5571c51397e2d78e5e9c8b1bdc829449b897a126a707c28520911bfe30b86fe9bcb0a4c7e94d7f897a39126a3c5e11bc930062348e6e852b0bcc14a4bf58eb24132506c75314192b562f28ad497e715dc7814b878de62e1a580c2a51d6d29762f08a5c828b05146bf4ac984862fd254dc8d10ee222ec0e5875e93bf0c1470741cb8d26072c30f49d5807a316a4d5c30b06063cb2480c3f51a8d153e69187fc87171174343406380c61d5c031838b1c7a018c0258ac90e0a1c7c3918243099613145808acd0d0e240423384630a9e00cc2088309060e36121c5c0631ede0e2c031804b1e5a23644e8823d048215ec499830713563f14102438b80c6012c3a48b010e0a1d0c54a8e17119e27544e883070612277c1c5848509162a6c00c872308623b9c7b98c010996154a580c9d700c503f6580885680c7018c262804b01fa0bf41838bf31f7e3cc4381850d0eb60fd47d68f51182a1a3c40b81c90c453cc628e806297e7012c3a8894095ef183457b83d2963336340d886d18416081c13f81e081fb03f45b0806380961b4417e8d3f17e62bf402586d105fa34fc5f9806310da21c443b868f1631018e0318bf31e69280625a8a009b1b06ac6c64063809603f436882fd1a7e2fcc44d88551826219c4548063180e204a031c2990ad21bc45078c770bb61774031875e97e7012c48d86d092b7219c4178ecd169e2002368c8a117e61b444ad88451e6a21524adc95b1e62291c418495b8da226d44ad4f358b323f94502495b90ce259c4204953936a219a368cbf301fa012c3a887430e7e1c144a989df07020c2400c87f50d6a20e4242843107aa21bc18482e30da2256c4054bf3909a03f45f98e269e4f0c243824e27982a1d6c4a94d5180ee0b326a4c30b180d03f607e8d510ea2352444c888f0baa37345d54d499aa2352417182fd060e389c77e85691c4e2d965b28fd69dfb216c41787f71031352607e87511a91354607e8bf38e9e241c3a18f771aa103f607e8bf305fa0c1c79a4bf397e603f44524bf381fa3c9c77e8bf29f373e943964f27809624ba77ec0fd1e3e3bf479346fda0a2216a07ec04b0eb63e6c822830706123efc4a08f9901fa15a437e5045809624627cdc04b12350476026811d01153cee2908de89e572f5c41548f5851e1bbc47a82cc946b11a451a4d4980961c1251ac4610dd11bf67cc8c151e5620b44f987fe81fb21d43fa8d49111d012e0258a3501fa12fc56585770dfa13b415a84ea81fb03f47cd8f97146903f6025865d01f93b9e02d900a8e0301b440540fd9dce3e6c51a804b0e921d0c54a89d113be309c1c18e170916121479d88d90e3a08f481087010612006421789db099603f2810c707076640562948166a017002c2668a710aa53cee3a487430e3e2b3479d4c418af6236465c82410e4125ae620896b19713f161d98eaf029225f27cdc04b0cba3e6c7964fbf982a212a79dcf3b0a9d3e6e0258a351edf27443ab82fd184e0d7c4cc88d9135e3b261208e691d920b2a797c85f17e221ba51aca3511253b26027808a946b012c3288ee71e5e012c32e8a351e6a148c3a889df179e1d0c39f86831c2e006406a8ec898b303542754a3580963e6c51a84c51edd28d67978ee711422224025865d18b2198c68f882f146a206262cc5d518b2213a7cdc04b0cba3e6a7d6d00b11513ea613381e09f4b229c34788ae9f43222c34788909f373cbc7738f349e5f012c3288f2e9f1f17942df4f2f80961974797804b0a463e9c02582fd1f1d3e567f388909f1f3cbc02584bf1dce148c34180d509de01fc27585750c0e006447b8aa11d4a2db400780fd094a10bc1fa86ff0c393cbe02586511e5d3dbe28e90210a1a1d4420f4f1f9e3e2152797cf2f11412fce4538bf3115d3cbe7738d109e4f22444548d1f10cd3c7e80a884e9dfb3bf4787cf1d14a53bf63948ca11e26294a773c65700953b6e0bb800e9da326d440d4a8995123052766c3711085398625f85771591373639f8dcd0e8525ae33f896a9cbb233c27b4e3b85ca20f2025c04b113d37362828e169b77152c72e85529b330e043a34ad58d0206a43094a8191b21c6c0fbc1b30c25012e02580651f2e07da538c48b0885258668588f712b225843924a0b804a110a473c86f0883239c40541f7888212fc26281f68883044450588cf088215342a5848b14e22b540fb44418222282c467804b00ca15dc2bd857d03ee14142204a71a042384402980251cca10042214a0b809629c40324441a042282c28f8a81014d03f6019800b088203f42a94b1da08a3c0a518c45114612c6e41a85d5106d233e01980310d6917fe33488ce8a0b123c730404b963a141402588a10bda2f4c78087170e26114c118884d067e1dd43e38893032e))) (q (q (ReplayFast.packedGroup 6 0x3c265840f084e39bc2018f9e881f152c2a680f91f3e0f2c00741bd80c61c744ee81bd098a2304019840f0a1a145429080a69183018c0de84c5204a018c38e81bd13ba337446084c51c363fc4531854c9183131438e89dd0c7238047678fe4837b018c38e89dd19ba06f45c38d9b118237bc3228ac49bdf00344ed8b0d03aa3a4423084071ccd230666e80631e86003c70d840b1181366e01a84270c722b1471e860f0c1a05dc23282171e3133764828062970f018c3228a039fca0fd46cd88a288331d5c4aa41bd91d640547e981bd1ffe003c20c85499df614fe66e88a088333ffc47580630c722b1476d8b0d0c220fb474841bda02a23ac0318e4b0dee132c007853f0d0619147f281d90c561adc12f8b8704ca3c8c195854906923a441a584191bde06f229fc0631c96132c47590150c7214fc7f28f7707ea366c4338877108222bc409806d1405366e6cd885e9c9723ac031854b0a9a03e401b8f711c95366e6cd886e9ee33d8480a903b07960d2c7f28fdf065618e47b886831e1140563ab8e049fe3109c0078ecf07a6116c2c58d651fe2085a531c6f905523b3c5314fff806a00cc26584930a953fce14888349fcb18c431682690d6d3f7e32381d70c613f4e03188eb1209394e2018e5283b318bc0ec817f205600da7e2c85b10d6224478e89fc9f3f18c4705862c8a7f18e42f0853f0356003a7cdc48b090e18b27c2c25906552b6656c88109edf003c4cec2ab13393c8e7b08f230a993d86475821504223d827acc849109621544278ca110a538d61838fde9be7153c306845d0051305e60b886c96bb0a446f94ad99012203465088068a9f1844120860c80c7153c08d85af151e018a383c37f0e85046e2a78ea315b21c1c2a7851d02361d5c7b7829f1e592b662a78ea30236018c2c68b6105fa0c1c7cf4587906e210441f8e351069046e2a7811b0b6216b456c8ea30b0e1c1e37e8efb1a3a22822c3c51d098a2d847008f770ca22d7438182ab01f600dc0c1c39f04c5046e2a7851d098a26b4286850f0612254c051840508021dbc01b8587001e0dec10a82a90656131438386f90746060c08d408f855603ec01b805d04c604a404746219ff6188271ec4690d112b662a784c50eae38f438e8bc11bce0df41bd851d1eb22b6279dc969112137c641f8291107e37c44084eb983c20822737c033006203e400780ed042e116c29d471d8eae1c72700c5e51c01098e131833096bb003c0538af4935b1314286850f135a10145ae4e2b8d0a183267dc65d1e752d7664c8afd8aa638ac2a64ad9898a143c4d68c99014e154c2a680331c550f2621983c91c2526b6262850d0a1e0f2c64c85528a9f21bc2a78ad9135928ae5ad82e08a9f26b437d806919f63e144d689d70a9e217441b888711323cfc2548f9a8a9f217c4d68f8515fa175425489531456153c4204afd9122166450d8953100d2aae3ad8aaa935b1bec0348afd16ba0d2417e89ad0ea20dfc69f8e6f075607ec75c49ad95fa0bf437d806905460d24166805f1f0a3dbc4d68fbf8dfa3cfc50749ad9f0a2bf47b786fd05fa1bec03482a306920b3402f8a0313593eb64488fa1140926b657e8f6f1f0a1bf417e86fb00d20a8c1a48b5d115e3c847d28fad135a0b841958f3586d61cd257ec6fb00d22bf43a8837f0e8639743a085b30d6a097c42f875106fe1d0c2c68f3506123d9a7d6ca1b10213cd63a8837f151a0eac1d8834d2029309e1bf87510e3b1c747024afd9f0a309c77d86fd1a3a2bf2613c85f0df601a43ab8e050aaa12a479a8841184e0c244f98812984f1d5c70289d111b208f41a78c2707560df48104f358eae381438e836b1e693e6e14885ee9f0b217c71e86fb00d23e1417e82a306920b34450805f14053e167c28e3d10be2284325883909520a4467bccf713753e1642f8f850ea21bec034837f0e8616347bb8f669f0b228c7b28a049eef0c246034f7391d63d8681d800e9e6b16647b287348dfb1bf442e499b8cee266a798c0251e6114fe307861108ce14fc798c0230d1137a61a9802901e60c826c7c2a306a6363c16681b3010200a2385c6510e1535ee655821683df0fdc81e40138eda1dc4009819503dd34860bb81e099f740a43a78f7711f633ec01b415f8ad6057c2e64c418a5219746f443d98eaa0f646bd4c17a09e21aa37ec6fd10cd01a6034889e937715a44dd8cb4832f375c1af8c41059501a64498069032e20e46908c1710de3cd44514d2180d2065c41c85d51a4237d44244d2180d2065c41c8c170baa37d443589b51121305e2ea86eb1f4e018c17e8d3f10de1634328852911c6201a592cc1711351096212860c95b3195c48d4a218de2288447a406980d2227a14fc30715b101a614f8068960f3e6c457495b8eb60c1c1458b550b86055c592429f909a0a7c71e8aa0853f22845e98a4680d30a7c42e886d00d2212a14fcf310b1a0a7c690895b10ee265c438495b909a01a469082af1f322c1c157895a9a43213442f8d21061214a45464d218ea216d42d982af12ce309c5c5803713a238f43a883810e82097c1d883af060e24cc1b08ac9037a11745c3855100b6357a4b3c96711410a7e2c6829f108a210c50d87ff12a70c242948d20853f275c14f895300d23fcc43a495392a6215a14fc5b30b6a00dc1c0874f053d2c1e29480170cba2e7c2e181550296) (ReplayFast.packedGroup 6 0x13c61081e70b6a13ac68588f71f12059c70e825b08960e7c1c084bf04f209fc0078f3d054a061a13cc4bf07a210fc37c8029058a0b1c16082791f7a0ea212dc4bf120a1be45b182a5058a0b1c12d8261001e06f4122843f0fb511460f38c0a88970f2c5bd408988a2112c2e5405988060f4a027c1e7097e022402783d51dda01646058cf91965013e00585b3097e342c7c4804f0886111c60586f90ba6133c3fa8cb30de20eec1ee87c711423e4c194856f0eea0cf41a0882c8113079c2da84bf01120f541f182b51dda003c2768b771abe10545668afb0e4a0ac65508cb2811316cc15881e7097e13ac68585251f120224537439f8cbe3612158c02507d625aa0f3c5b50b6600dc2da85b3070a0ac415181e706a623ec19582111bd1079e2d784bf18420a8c7b88efb1e460e142da802507d6059c8088d0b00be0e7c55088c90692151c195846b04b212541d482e305f222744378889101622844118ef10d8e025c0f3439f920a1be2158c39f097e298c6f385b30b6a3a4447d800f07c62a847b88efb070a12fc685896b00be048c0798e490a760a3c12c83a905c6224c44488a11b9620e458b82bb045a0ac2531c39f07d6009c01284bf1bce40d24b5c4bf09d63584685439f870a16d42d981810e82298c1cf84431d2236821cfc02712d6408c00782ab01f62674131826104b20cd41cf8f6f2025298e25f83e30806179c31a83d304c2298a7b8cf2312493dbe32482049e471a0c5668dd7070a16d42d98f23163a110c7458da19b4223ec0074b1d897e0fac22e8b1d0aa13c8e00583e3206a2c7447e4f19829e1d1a630c4bf18c13b0614381ad041528ee51d800e9ccf15dc4504a19892a2862730c5551f39393e1bf8e4b8ea61d0a6cdca4b119e366a191c32312061c92724c0f30252098c47048fb855200dc10a88fb065538d617f8e6c98171d346054dff81ee2bf26f7c5e11f362a7c3068f311be5372614283a903e609126d4c3811c91366e34f87469b2f1d347304a6f94de110a6aec7531ae1047e3a5811e99bb11743924cd580fe27e2661c34b04f60ea246ac4bf0bc23804306854f0df2300481d88d498233e6c2f48dfe94ef058c53b4a8f9b76110c57e80251c210ab602782ac94b701fc48249f985460c941a88235066122ce25f800b055603ec4fc80ab11d6139402e42198a4e12fc6cb8085060608642938303116603543844a438532280e04b8a02925b148c4964a0b8a4e3352044c4bf09e23e2404483d11415289e6b4832e8a8b148c14f41818ea206042a2891f8b6626022a2c751030235c42848036830315140c08751144e237e328891e8a8b14243a884bf0a8a16cc5478a5a8a8b06042a28ea10a122f3c3a880370702237c3a18741003216bc12f8dab0a4622e46e48a428a8b1d446138c0a830314243a884bf0df2151400482a9030200dc2d98a5b8e7e122c71241818ea214242a284bf0df20aa4565817b054a00247508bcf07021d0446f868d04be296c52187031182183c3088f311fd6138c0c04a5b9aba02222a2c4bf0df21d442a2805914b616cc661873f0aea402a52dc4bf0ea214242a286f900b20aac565804f16ce3a845e7803707021d0446f868d04be290c38188c117c2138c7764a43897e290c302868301a9290e27884ef1ab6296a501c2eb1485237e1838751070238d413f8743076204945c54545897e151400748c1954241022a2cbcf07c6148c7d38ed28a131d442da8d748a0f3e6c1e58f9e891319843068efa83b3023c0ec85b5151d076604780630ea20dfc5478e9711bd06f6357800f08062dba0c1c3851c91023e03181bd03b2179c2f4808f01f2055c6bd408f80c6060c31f81d90bd21bcc0de875b1556246c3828703120a12242d68509011d12262e18b7303b639ea0c1c0630c8a018c0ec85e90bce1bd40de84890b5a151400785071d8203ec38181830e11122603181d90bd2179c37a81bd0b862dcc007848d092203ec2448633149e076c183895519960e3c21388c08a8b15144be839d0c6515162a280370c66003c4adc2611339151668b82651edd07660318a030a8a00c40de85b101f2055c31f895b19ba2e1c2c68d7b0552076434689530e5a30426bdc031001e0aac5274cdd8c7e00340ed8d7693c3278401b4a0380c619140de85450b62018c0198a028a8b018c322854494c7151c21f853a8a8b06f40318b87006e0f644848a630dee1512531c063204a018c0de8b8707b200dc484899d14c52e1e24684910c59298e2e18ecf1f3d293e6bd83329393097c12d862e92130984132862e9183085c6d447f98a422412315c83510d62d3c403452181f61484475440f8c561b8a0dec063081e00d40de86f30bce17a400780fb11d6154c22d87f9084e162c10b812d1b511fe620781bd0de6018c2f485e7001e03ec2a988eb08b600d47458da9167a2d7a380c701107106f620781bd06d6018c3228063006a00cc4e4868d0e5e228a205c40b07a5103e20786f319ba3f4c07d85218ff2293a207c1bd00c60df41ec864500c50f667cf897d121218ba1cec26b0d6d06f603181bd0c7e0f644ee839d098a24144de9025081d0e760de83d913ba018c31f8905073a1a94562862d081612040078b0d0eb61b9c1cd8704873b0f644ee80630c7e1d6c20782a913c200dc07c832d0e0a0c241ce8e4e881f0f644ee80630c7e)) (q (ReplayFast.packedGroup 6 0x28744fe85cd01620fe40998bae8323227406a858d048e0bdc7cb8a1d13fa12a45508893111224745da81910ad628a450740d58b5e21bc17b80d51ae635742da85b30b5e163402789fd07ea06f47cf85d30bc234445d541bd9ae618ec2a440d585ee35cc3578d5d070216344fe83f5170a03540de895b0c6503562c689fd07ea2874254863b0d0603541e2889d114220e42b48889103a32944f987a0878b2e1415188c901f60f121e7c133016229521e2cf43120a003c31a83d304c2151c19942f7809e217a15ac4a90a02026404d88e313fa22ec3c0878b0efe01c41fe8bb709b506461fb809b01322a6c45e8667032217d2155c6491a55060646c853d11f9032e1d780cb0755047e6ad83ae809f0ad40c0804f058a047c25f82ab07de0fac506875305ee152c73b8289139a00dc7c1874285ef1d4c7ed8a9f0942273436f82890d150aae15a8181009e0b1415582f70ea60f143548d75006d0f16027875309ee292c73b8289139a00da1accdff006d0c36186855285ef0ad4727804e858b190408842c18d0a299a15ac5b50b6600dc155c04f04f31aac3a98aae84b70a9c63841a5959239c207bc88f1316226205bc6550349016e1748358809f096c1f7804f016e09e407b83eb00b6403207bc3ef07d6016c6d4868301aa0ad41f184bf055615e427180f71c3a150c7ed8a9f05ee0c343a38e791eae10d47c882b183ea076a07bc4bf0aa60ac407b89050b7e003a158c4bf0aa6389401b8a7b001239e463881da8557152c3128fdb153e1cfc6088ea50726094615382cc80b70ad425f85770a9a152c128805a84b709e405b804f05560ac425f825b009612fc7c78d9b1cee06cc2a786150bc62b2451d425b84b617847c7805916ce003a158c2b1058215541558f7a858302dc0278d9a85630aac7d882ab1df602dc13c8607009e12fc2a690110d3e342c57089050e8e1be434682c1058a0ea41378fb684f30aac13c82b10aaa0fbc7bd42b1816e0aac13c83ef07aa0ac425f804f0a9609e454f848705563f6c1f7868301aa0f5405b862d0ba632ca13cc04f035202dc13c439f835e08121c3c63b0bc2153a186c48707962bf217bc00d088629c42438afa8427233c78c41e7860a2d620d4c4bf12f6318205bc04f016e084c1e282f7061a0a8c73b835103ce0d4c0d48036861b013c10980b707de0bdc1e282a3097e152c2a68d0b01f20c34013835106a606a45e1430d8d6211747b982a98356360a109c0b7009e084c1f183eb055239dc27489f9064a03ec80b42a987d60f8c25f83870a95084e05b830d1cee15d410982a901f63352109c2a306a2084c74942a9816e0a8c1868e7706a20d4c0f385750302013c1548607006e230c00783cf153212141cf81ad1bd50d4e1c289ea861b013c05b82a3097e152c2a680f9061a009c1a8835309260e1e5388a9886a73d84696430d897e153407c854b1a161ac421e8f73069223ea155c04f1b2d0aa615184bf0df22a6435687f8816f060444f804f016e0bdc1f782ab1cee12fc15484ef061a06a407d80790aa63874243842d085e195400c430d816e0fbc25f82a909de017c0278521061a198441c82e905220f9c478430d809e02dc1f782ab149a399a154c04f016e0bdc1f782ab0aee39dc15481a906190aa628b8525001222ca0d4c03507de0f9c461854f0352084c1548f04861b149402780b707de0aac0c082f71cee15e425f85211532233c35a8e1707ce059c2a78655061a330a17bc3ef0c762352155c4bf0a9a23ac079896a83cf0e1c07c8caa816f02dc2bb8efb0aaa1c4c73380b7897e013c2a680f30a9623ac4b583d51ed22a7c7ed848715f6365c7d1404f8302227c02783ef016e155473b85750aee079c0d982ab1ec60f9a155c1b30c2619847ba41e783ce02dc13cc5771cc1079e05b853d0aea39dc02783ef06fe14ec3da823504721bd430940b7809e0fbc2d784bf189e342c29280b711ee40447cb81e71f12096c13c83e71be509e632a8b9110de2134449880b10460a6477c41e7809e12fc05b83ef20220a8c1f386f88247178437c40b7809e0fbc25f8c4f0a4a079c05b883911422134405829306760bd458b40b7809e12fc1f78d0b189e149419b855111c216bc0f3825b089606041c280b70556098c19a883905d2306205bc3ef016e096410a82111a1612fc627852512d635a4007812307522bdc32a830c84b718ec6f741e79f2e013a05bc99d03cd013e0c0804f113d016e6028acd0d0e29ec12d404f8b6a16cc01b804f0e7202dc2da85b3097e1abc13c82f707c60fac604805b1f62154202dc05b001e0a9437c817d08560d4c47d42f7809e1ce405b8fb104f216bc0c0804f0e721abc2da88f70c0e059c12f873d097e342c17b8f891c3a112c1cf82f9076109e602782650e721cf413c80b71ea614f42ba853a84f3013c1328739016e1cf413c899d1ea509e60278739016e16d42d9827907c60fac0078f531d2223ea13cc04f0e7202dc7a9804f04ca1cf40f3c4bf09d6342c2928337144d02de2bb80b70e3e1c8c58e82430d0d013e7d985b50b6600dc25f804f03ce0a9c808807f19f20f541f58eed01e200a478b825b980a32e473841e783ce114477d85af097e013c2da825b07c60ad4776800f09da357c152841505a233e457d818b034617d4426888710d60f5c40f425b88a21a0c0c085af097e) (ReplayFast.packedGroup 6 0x2e947e442c381220c1400b8607054e0a9436880ad0586054c0b183ac8c0f0a2c18289cb1c6a17fc69e86fd142a0e846ee45ff982e21da2dfc04f0b7a1d122dac411001602b22d9c8a10b5f2ca47bc4571915e25a44544547813e14860b18b0e8857178431d860c876b285c6a785cb07aa240215ac2fd1729097e255888483370d7c3ab872081f740fc42340c5913e227407d80c50a42163442f90370b1a013c2f0863b03362dcc4378d1709522c2427f419b809e151a0c0c06f02260ae209ac1350ec903ee45080c50a42163464085e101f615dc25f835f12c21c941f883e918123bb430589591ec6003c2ac80f3054a10aa07dc83905d20a442f0863b07de18444768d0c818b227c45080c520661482062c3b5113a22240278617056a16b42d8858d018a3f2401b837b0546258c07d8ae4818b14840278617056a16b42d884c50b1a217c7e48037069e0dec0c0872510720ba4123837b0cc23d1c6e7819b101630e4062809114e60f543f98905181e06fc48b419b852228bc03680950336057c61940c588120ba428f8c39085a10bc04880c10c9203143f98823075206fc66d825f1f0d0ad62c688a316fa0d3c42f888910de3cbc6cf84a911c6026404d8ff50ae220e417d82a31686272c2e1805f08da13642b582b48ae312a46b5881d0ae2199c46888d30f3e2af22b8cdcf1176234c606819b0be90ed644e858d0c2e14842b885ad0b62185c2b88b7d076a00da07dc0fb12090ed61bd834f076a248c5398d6e876b12fc1da851b120a2fcc1f18fae8ae315dc5be8dd5111221bc3308dcf158221bc6cf88bb0ae22fcc1ea85f30dd6303404c85008ae3367c3c0877f10de14947fa880b09660ff45c945478b5a10247f24521809e228a284c1991111141611e8243075d0e3e31e8ca6856319a468141bd8d5e1cfa0c1c16315cd01a677e8842809f01a4284804e81ab3e0444b404f837a01a40278063030603544c08036837b1d44034c069113d065e07c8afc80d3151c06a8069056206f4282873f0ea62ba41c78393009e065c01984c50ae224a428685af0096147c64c8e5913ce15342aa84271c7a217c1668f930a4116be03480d5098a15c44948091037a151c158850515d20dac0c18ee11f1e27dc41c457180d21014158454781aa01a415881bd0a0a1cfc3a9804f032e15222a1c5e10c6e18b20dec197056200cc03484c501aa06f41bf89dd1cc906f615880d5091e2a620cbc543056201a406a88f9032e06f22a1c2b10e9a247a290c8111be220fc0c5806d0c2a0f5426e42f7814633a2158c06901aa060c01b857115d21d0c2a18069098a03540278183006e15c42a38ec31c422ba429085af0bc20bdc72f89371fb60534547854d001a18ec2138e3d0c6210c4158861485ef16bc2f0852101aa01a40c184c5006e15c42a382f7081a3b9441c8967109916be06a80690306131401b85710a8e3b0c2048937029a3ec42a64597909e21244299007148115c62628153029e0c34494454781aa29f2290c1970a41150e3a986b48a4301a406a8183098a1484455804f006e03e457e854d001a109c737453d98da15c46c344f78d2640e21fbc8531092347c42743cf82fe076a0cbc0d509ed01a6437819701aa0f3c025806905ee12a445083f7109a0a6470c85d31375124e69089de87ef2a8480c86f08493217c44e88a109522134124829919ed0f3e43780d506fe0f3c725889c879f013c034819701aa217c450837f13ba060c12483cf06920a8c464832b01e632dc0d581b3042d0f3e2b484a9141e224c41c81c318d21c4c03382910cd21bc469d8774849315a435d84a91df63ee450788930e320fdc4448115078a09244b483db045a234a0cbc0d514fe227443782f7032e0f3c2f0863b137511463ba87710ece114404c8c96870b039c18c4197914201a603489d7113901a6437804f0306124c06a8f9715421d3435d8e5d09ee01a401b846d0096224c42f884d09520a641e2874306d63c3441184f7109a0a647cb874d009e33bc39f83850d1a07bc30f88bf14be00e417182e91c4a20e437b819689ef1d3438343f9846a085a1fbc3f907ed138e1488e188927060c06a874d090f1d0c4c08c2a88a31df43af80991aa50fde2cb89fc87cf17a40ea8ac486d3002c5a8418381aa28340c141ed8bc2391a0c1c89d03060da406a8da9109a0fdc4378d99006a1a34262889307ce00e43b7892907ea228430e8c770bb607b21f3c0d5006a060c1fb886f006236642628e2507ce2bf453c8a7087cf03542628b50870b27bc70e81911a1e10b20dec74d1b99060e1fb838503061aac574886e830722740de80d5070a013c1fb845110de2ba4018868d098a27740c1885f09260f9c534883915f222840278bd301aa237424385db03861c4c63485fe890f131424344939542121e30e83f51cc9114606a818311250fde06a8a0d07ed112e14c85ee87ef013c1b482f7048e2f4c450889d0e261c5c08886690cd633ac2cd859711a50f4644e83cf9a3e22221e2c59b19fd0da606a838114f906f606a838514f9064670e8edc81ab035447041118ad22a1450789fd143a172c2e6846f079d035602780d500c61d446b840d58b5e21bc06a804f0b1a06444eb86ab0ea60a0c08886e7092a2f4c2e5412587560ec47488ea5048604941b4419181aa013c123858d05ee06444498bd3141e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196c324865d01da10bc1ea841d0b6e16d62d785cd1652219220ec6fd09b612ac442888310f621e4650887e813f014c0f38163002e0c1406c80770186074c8218017060a014c0f3816303a6027c20e41d38346074c01b441d802e0c1402980d904a301dc007409f8186131c288404b80a6079c0b18017060a036403b808508220d7c1ca800f0096094404f8029035a0a144ef86490cba1a2c07685b50b81094620083ff018716f402785c28097005c182805301b201dc0428411072a003c025840301860196027811b1cc601940d686d08187014c00b830501b201dc0428411072a003c0f3816307fe00dc20080c301970e041bd86248187005c182805301b201dc0428411072a003c20081e702c60ffc01b827f06be032c3a68ba5028a258c7e4404b802e0c1402980d900ee02142088395001e0d7c289809f005206b47078c9d050a277c32481e104d2099c02587470c49027e1f08433085e196c24e8f4708c21c92029c053013e126c05080a3082210741ca800f0802131c73280530186094432e80ed013e126c208841d01420e5400784010b6a028c00b85c10d1700d424181e1085e383c7f645b586be1d346eb85b38e42123e2348584883b094432e80c3013e195424d80ed0cb616ca208c3050102096e0b28b48815b0cd43ed409f80a60c1404f8ddd010a39d40b184ef184202b4232825a813f030c128865d01da196c32a805301220c1400b809f1b3a02b40ad80b9054e272c161c5b5112e22cc161848f10e90b0e69e8d4107ea220c5948cb515b61742076c04f00c9027e12886551dee196c0618053060a005c0198031013e054c0b181551692017c04082c3082e107420883cb0d16217c34f80ed12c6160a34fc5550096132c26c468b82a602fc77b900308d61a0c6eb89630c490b0e0a980bf00be02441618fcf07c210bc230846308ae400c345835f0e490b0e0a980bf0caa196c0488395058610bc70e846120061a2e2d785b590ae350442c45af89961c6426c42c3872a003404889ef13b6400c1618da6899712ac2548868891f2ca4520439583460a941af8efe85870cd43b742518186014c1828017058600cc051816316323774128800d1c29094602983050586058c5a480811bba028c0618017163200cc65881531f9e09443688433035a0b241e580290f0e118423190030e4a16bc40e42c38186014c0488305002e0b0c5a4868b0e7a05942658037080a2e7c2478481015a10dc00482a713961b440f0818b035a0824014828b074e0e541f587450ec9132e029868b01860c1400b827f13be08240d185b50142410a161c0c300a60c1400b808500ee020405c82c31f9e0944219840101590b0e00681a31b1a270401b80ad080a384a128cfcf07c23a9401482850d3d030e0298305002e192471988d5018600dc203868b086a10cc04280771f9e12141f283c912fe02b2061c649060a005c7198053013e054c0b1800f1692100c04084350866117c05fcea5167e00a2029c305002e149428f82c30c9238cc029803311860cd41af84cb1d49014e00b83050586192446a8251017e030c28f85250a5200dc20380531d4a238416981f10c621bd463848e19d4a192446a8037080e1e2c056800b054e272c1f983b3086212843ae40538586192400b80530ff123560eb827f0411132e048809f001e24142018ee909961dba461c0bf0586192418280171c66030c1698693006e027c0a9800f120a0ea420181f10c611fe62038057893a10c2029c0bf05861e2c3248305002e38cc28f852507c2119400782a700ae014c4e582cd13de0cd404885510edd1e2e3fc8f8a84a3147c29280bf01220c1402782510f160b4a3fcc3ed14c109462928251066a0d7c3fc48b390fe3504438489790f2350443547f9809e1f6e35a88a084a30b0c32480bf060a005c71980c30a3e1a4c3ed81f104a20ea23edce79006e027c00789051aed0b0e1618305017e149428f80c3002e1f6c3fc481d90ca21d444183b58aae163c1da47f9809e1cf440e874d0ff216ca40ec3ad04a30e0c12880ac8ff31d4c49a47db8586013c28f852501221e2e19a835f0edf1ad443a8d4111051ad659487168587005c18280bf0e7a147c29280910ede0b0c169833506be1ad239ec65516311ad637e8cc91c0d0b0e1828091017e149428f876f0f16062c0d8873d0eca3a944e582a7015a054c53b81fb05861ad23c5c6f51dc6272c0c581b10ec91dbe0618305002e0a2c32d8e0d13be05dc0d8869f1d4a1cf42518a250bd51cf60d181b10316147c29280bf01221cf4007878b07c21dbc3b2478b83461cf4007851f017e0c1400b835f13961bdc056815314ee07ec1618ee88edf005c32d84a3058610c239ec1b10316147c29280bf01220c1400b82a713961d9432d84a305861cf23b2c5ff0dfa12a42808e0717e23c4c79d889a8e7b068c21883d507c2003c15389cb1e011c66594855711051ad628f8ef7034606b405f80c30a4a0c1400b8ea500521a7c097828b0aaa1ad447f84308d6b147c252803304b602b234fceb90d2700d4018827f041225f41d4468b860a005c5a484350866059422f86079d4a3b7c01442c3860a005c16180a1080a1004051800f138600da161c305002e0b0c10489df02ee16d60f08035006216d2161c3f501220b0c1d18c870c0e1bdc15382a316e2003c1e58dbb0c4b) (ReplayFast.packedGroup 6 0x14c00780570a42012c06683c9019600a400b80650c9210c424a8a6101a20c1446a85290bce015c5b786310d1a03ec16481f107520ecc1c1875c81f70344032864913be09bc77d86c3113903461e480cb0052019418280170c9238cc46a811b028a01dc007840307c210c2065c0650c92170a032c3c90096147c292852900a60c1400b80fb00ca10a421080cb0c0e00a403b80cd1c1e0e547d480be81970d7c18280cb1396321c153800f0492116c66e40cb81da0d7c18280cd01a209fc06583a881a301dc1ca800f019a03b41af830503c2034410485bb035a269c165820302061bd437b8159072e2eea0d6c0ed04122e940fd83a906fa3f22068c077072a003c066802706be0c1401b80ff0876092406881fb035a0ea2124c6f50dee0f4a0d6c35f060a07ec1d9874d06420e22032c0fb0792012c2928305002e0194142827f0052051403b8395001e046c1f08a2508620f340d686f884131d341c183ac835b0b1c368414586be014c182801713962c3c64382a702c60e82032c0fb0792012c28f852500a60c1400b820913be068c0a289cb161e074c15382a302c60b0c0078b7300ca18920a2c9df03460c1400b820901f60d7c02580cd0d26078208dc35f08c2118c39240fb809614a428f83c90a4a014c18280170236017c39e8b0f02b6058c0a282a7071a03ec1458e0d04920b3207dc11b00be0c14029804b0a52149428f83c9002e1cf4587815b02c605141c681ad031603ec44c888f10ca20742ea804f0bee3c8426a85cc81f7005c182811b00be1cf40258053161e056c292851f01f6013c37e85ff0ad21c4c4528fad0b9a198c78940fb802e0c1408d805f0e7a012c29480530a4a147c1e48b0f02b6058c0a2838d054e2ca407d85cd020216345d2837f0692395c3a183a703a50e36153865b01da0fdc59480fb0b9a04042c68ba506fe0d2419582d31cae28aa0a2c053060a046c02f8b0f02b6005c39e804b0a4a14a428f838d0cb603b40a280fb07ef219443a88830aae26e207dcb290b9a17445d28471178e0fdc434887b10fe166c27b893b01f50fde2c78a4110e10e3602983050236017c58781630792181c00b81ad03460e34104827f0743003c02bc3e100ae00da1c6c053060a046c02f8b0f02c60f243038017001e0f841c6897d00af0ffc02b438d801e012c2948053060a046c02f8b0f02c606b40f8824905860f2430380170a4a147c1d581d30eba09a45b980d909461b8c1e683cb0cc211a42a58e0910390b0e025851f03a600d4134826701861d1a124c11b00be06b40f8818b00a60c1458781630792181c00b873d0096149428f8349071a0e940e9803504d2030c59387450dfa17fc45283f7136a15c444841ad80a60c1458782d30742277a08dc305002e1cf40298017060a046c0ad80d300ee012c292851f035a0fd412482c30dfa17fc2548fbf09b231bc2b485c7111e22bc7d28b051c0d0b0e1e483050516196c70680d913be003476d42498096147c292804f0b5e217a0d6c11b0096149428f81ad009e16bc42b8d4f10b106b628f8525060a09240df81ad051638320d6c6fd0bfe12a426c85c713f9046e025851f0a4a0c1400b811b07ea108420d873d035a0a2c70681bf04921d4c55a81d284930924436898910d50926124885b13122172124c4a909b23f144c48f3e835b06b402786fd0bfe12a426c89fd0ad23c8208dc3c90586046c01a804b0a3e14942948305002e1cf412443c980a60c140408165161d0b0e18280170e7a005c018804b0a3e149429482498492074c124826f051606b402786fd0bfe12a47df84db07aa13642188c6f0ad212547d286c483a70c1400b84930411046e025851f0a4a14a41828017023601dc01b873d0c0e09fc0e9824981da06b20e9c0c3041225f470581d309461b8c233843083a706b402789dd049217fa08dc04b0a52046c0e980ed006e014c00b830501a609fc34982c913bd074e025851f0a4a06b206cc305002e3b0406c80288237005c18281d30096147c29280cd0e7a181c08d81ad8b6a16bc5d9411b8a3e030c2928529002e03b406c8191001e3d0c1f0854b08c210c206cc017094610c404fc3e1001d012e0298305002e036420881e700be021403b815b02c6012c04f83c903a610f40d6845f083a013c08d80ed0585117e1e4805303ce058c00b83050c92235401b441d883a0b0e65884331172117c7608028835b014c00b830501b201dc04f81e702c60f240e9843d0096056c042805f0822003c20183cd0796127420e805303ce005c18280d900ee1044042804b013e0f240b181d3087a003c20183cd079612740ad805f19621b4458c81ad0052128c161449d809e046c076854b1c3e32c221ed0430a250f2604f80531d661a2c04f804b002e0c1402980d900ee021402f84110b7a013c08d80ed09fa0f241428029093a10f421b83d508ca0fb42a589bf0df90f263458053002e0c1406c8085009e046c0768077082208244ef8177001e06c40d68f4307fe0f2477480288d17104400b8649080e10d424e80290b8706b414289de8b7b012c02981e702b6005c18280d900ee021402f841d09fa2c6416144fd860a005c14584a10412277c21a817707fe003a20ec6550cb60b0e16185b50b5e215c42c84fd1a9d027e025805303ce056c00b830501b2021402f858d013e2e7c24684830caa)) (q (ReplayFast.packedGroup 6 0x22e6326899a91670e345b5898e87471b8c1d186de8da311a456486d0876f0edc31647338b9a2e6c2e545b38b661c8a1b3c3670e65229622f88b90a1a144c0198e6a912f055c06148818ca62842428c2fd199920762f281b481fb03f4281407b80f6003a402c7490ff31d0c3a088cf0fd71244061425d875a0ecc12e828c8c4f00340048edb0c4e183a3edc8b702451f0615183308f1b1cfc3a08ab702ae00da27fc4ff0a06163c402478b89da1194277476f8a4e333a3b2c30912611cf62ab888481b33adc33380d88e672b34390471993061d0c74b870d8b7200da36cc5930e651b461968fbb024200a203ec07d001d08de27584ed07d60cdc11b469b8b3e40fa345cb071131199634d83730e5d191e2ed8bea8c53130c260800f0de602de1f780b68c4b051c09745c78a220f3428645bd8c1e18340d9895c8a57322401b45078bc218ec20544c9848206da205cb871f3d0f9e2fd88a8854f22442c9887884930924165421b86fa0caa028c05300a1022e37a85e70bd209444e5405186be0be4028808b00a20d7c17c821b1de626642348607024e24d4566421b80a2049475f899881170a9c4e582cb00f6090401484691331014632487590e9a0d7c09282f900a2022c5b6821b0dea0a9c7588ecf1fca00cc5c387c084370d7c17c866105961be4091818b0ba617d4444408b85f21bcc37b84c91cda272c566808a82cf055c551405180a21d641af812505f2059c10d85e11cd9086e53081f987ca3ac20b3cacd1d921a1a028c46708ba01440b386f50dee102c758416780a20f9c2318467004a04942de852b0e9a0d7c17c89cb05960474540816703f210da028c1250b7a118c22e8467004e0094295874d0e360d7c17c8437085a100c75889cb0596047404581a303ea07e4028862515021be42a8821b0c522e942e3826d06d61cc42834625806e2d6c19885590c4916f632386c2824b0be4092818308ce1174234868b0b7a0d7c16581a30cc91b0e3ab89448b7b04940c1846708d21a2c53082f90b7a07540d186830d3f190c14582048d1701fc26184f08ccb003c2f384c100b116f600781250bce2912283c81313f621da0c1c2f9172a3a940c14125854a0a9c00783e3054e0a9437a800f0dee16f4332864914c21a0c14582a7054a1bd400786f705f23a9420180590c5a141c36481248ccb192415382a50dea003c37b82f9129a0f8c530868b0d0e0904332468b8dee1bd42de46658d0e0a1410281d7080601643168f9b0d6e013c222416780663abc0b383a88bff1bdc37a804f0e9a11145c0873e824b0ecc0a481248b8f22b4440885110e6168c52945c38e26351443a45bd88ba01622dac63f1e4d1686431855f1101166e2038b828ae30aac01b454984660a322a3c29910891516043802889f3294c27c8bd68a4339dc61044fd8326000438682b7022a1e32270c72d04ae1cc226dc647000d135617d835f0759132e1828964893b07fc2708e9889270bf4498448f88ce13aa06ac75701a911d627584ed08ce1ac206ac3550e4611d406a804f0aee023a23ac3550e421c8c23484430546002423a8029150201346544475804604ac6ab40d586aa1c84391846908860a8c6ac823903fe00a406a812b02f2355a238c51908121914462845f973e22e2221c2a306aa1c8439189590d0204847c081ab064110f63a482fd03360d7c6eb843d0e9226ba21ec43d075a1d0c0938b8a887b0e0c1c08d5b076608f4146443b86ca1c82214c2bb056e045411887be8843022426b436f932a1a6423c862286db0bb40e48ba306da0dbc14c85a119820f5a0e3c1c905da187c37682df05b604fc2ed862318ca025c04c88bd0ebe31ec0e3441d8c7a1784318441b8962168c29c8a5709fd088e18d8acf0446083a208cc2314aa1732207c52302350ffe4338569115d0f3628581551f3d0f2e6eb819b159a123a035c06b09b10f262f08bd5076f394431843a1803210da1cacc39187e028c762438d86be19d468a438980be021426c886681a313041f484f11592184a01fc4ab1a661c4c26b8231022a114c3b8876900421e3c3e487eb007e01c415980d10de100fe001803f1b650d66001803d1d52323423a8438859312f455484ef07e21622163c0230b110b0e52c880684df22bc2c98882847f304c02782038406132c42b42098abe217a101c4cb146d07ee31f891a83cb14644b841bb8eae15120d6c84f10922634425419d8aaa36020c1cfe1005105163328dbc82371d6c4b740fb876e0fea06cc90d0d8205ac11381e50339034e59488830aae2192068ccd70ce1032e3238704811b0f2c7cd844280ef055406140759e822b7a032c40307ca10c202bc017060a2354029828b1dde277c01b816300ae008c1208235047e372469b81530706149428f80d3011a0144005815706d6228c1ac8ba50e61015e00b805305160c1477789df03aa015c0b180290376019476d840307ca10c403a81830766054c09480d280eb1b642154065860a01d42a34057804a009c25181bb07da1a14207843080a70c1400b80530792019432488d51c66032c014805705163bbc4ef809f006e058c069807701b2100c76d409f89461fe435284670dc5015e032805700ee1e2c02580d10a4a152202bc3c9019600a40328305002e1924719809f00ae100c00740578792032c0148065060a005c3248e3311aa) (ReplayFast.packedGroup 6 0x227c31f86610e9e1b7c0de8509109906f63a781bd09061e32284c8330746227c31f8509123620e21d1c83311561a8c451868d074604c44e6899510fa231c396872f109a16741b5837713b6266c59d883891570e8c4ee88330cc222ac451804f0ea626bc43e86df0b1a156c5f348ab87461ca44ca887d115615542b4885f097e254c426898d10de16c44624953806203e42a6902713d621ba455c99510fa1ca41d189dd12a61c5c4e8833506fa03e419688d713d622ac4374953874600cc4ee870f1066254c1778057101526562c9855b150a308c4e143a3935600dc23688330cc227744ca88a3074621f44e689be935720cc762866113ba265445183a310fa0a0c37184951bf526563a9899513552746426829906e2185c66f89d08747198441989dd009e0e8c426898d10de1c3c45183711d8a102431981bf13be254c5d149df9d8a0a2c15586e31383128401b498d936a228a1d1c6611066277476283a306f600dc25089c113190e8e02786611066277476289eb10de22ac4ef88d7065a3a4425183a293d7228c4e68599140a2b0454284e1133611ec4448b930cde315a4efcec511563dac2f489bd13c12776320883293b703e446449c3939a2cd44e149d18e6220cc35d859f1d0527363368888938713844cd49c1872e1b8a4dfc55b0b262a1427085cd026e266a370c75314e91ae63708b530d71142638789bf12a6208c19d82930a120ada4dfcaab106526be1c18ec293573b1401b82830dc11a7e0d1869e814322d4288850d01460284205499d9d8a1b8a4cdc8890cde234a4a9c82312a60bb444f45ab8b5636e24a9c99b12a63bea4cdc82305d6202a4ccc289005126563a986a30dbe120c53f498d8c82128436f45df97de1cc20a6c5df029a25922efd009029a002a20dc4b10836313400185de8d33265434c8d26931718f40764193832617da4c1c2e905220502452c34316621c5a266c51d081222942668018930318e429183ef086610dc203891892fb148c5e5497b82ee06d248cc3ef1e8e12944c98615004e20723b2c5e3001d192e29487648c37192c48c402d805a214a269c6ed0c360b7a1acc19309a6328a016c4ab0aae136438b811509ae1c4c22982310ee21f4c3cb8531077212ac299853106b2039401684388ae715cc03547b78f6e406a4b8cae3109d25be2cf81370b9905762cf815c807f00fc698496b852e019c15d44d38dd61bbc26949698bce17a47e74267976e0f7a0efc2671a96077a4b3c7490e81201603f86f881b3007c06c45218d562012261c6ab0879084e0a8821286d3131c1b440f581ea35ea082c8b71fa103fe25f852080ff130407f400f80fe003a077c0ef001d03a6074800e81eb03d4007407980f2003a07fc4c3001d0136026800e807300e4007400b801603fa081c00b02090026004810292cb002407f40a78012029a4b1c4050a3e144a1aec2f906b92586441858f10e91a2e137868a92bb0c1c59048ef80962032054c8ef0151256e1b583ac92ab0bc467a469b932e167463f869a81e303c40074945895216a249ec2fb1b1d23561a78e050e4211a41d683ab024e08f4014421989ea163c10c8f128fc3375c23487208e6b0ddc59b873488df27f450b85cd0b962edc0b0846f0f3a1f2c1fe411189c20442385c0851bae0bec74f8e6903fd13f608981190b990866027887e8097012c43f87e500c60c243f1888b043220ec44a84bf0a5213f414885d505ca28e227ecc411049012e18487e5112a012c14884fd0e162f044458a6d10e113f649e8757114e012c05787e5112a0a442ea8c41104a0b940cc82b706820d0c37884d31a2613f446a404b861214a454688a91076012c3f288950fc224c4453859314a63c7c151834916d614b44a282e11aa20d243e0821b01fd07760bb81dc928b32747f1493d9eee222a49bc02b005a1a72496c751184924161bf83ac8b5f218443f88a70ab600fc2d740a1814224121aec35d075124a60ab83d8923f1f8c03146b1897e39dc27584ed1dda0fac358491d8a4619620d0c65d060e023c065891f123a3bec2918a4d097e13ac27683eb1dda0f8c358804d066e003c14280170342082a48fc92d011d247606588a0920f148c26649018dea2a0c48248ff9d8a18ca266c3071a490c2e25f830b0aa63d5c769408f860e013c047430b899a002c0198dfe811f023c49e8fd88197032c47f857b11b20c2c031804f011e27443ab8933047a255406682fd1e5903361d983ab0292356a065c8ff0af623641858063009e023c48089d10eae24c4499823d01960ecc0668e691e592406027830b011e26aa47fc30b00c6013c047875712aa266479648ab881a2dba185c30b0eae2b2a185c5772029032e18580ca837b1d0c4c081bd115523f61988263042d099e13381de91f700dc051851291f32b6440948f78b6e390239ec73d10cd23c60ea89168d57195c35548ed9d9a219a475caa10de12386255885e91ab12dc3ba4755806600c435c405d80ba003a355c8d5131e1d544e988d50eaa1aac36688e10e820e4438246ab8eaa23544708ab311d623b401b80c30d56241a476c98f024e2b241c183ae91d72d5447c4185824235941968185042d238646a87550e0619f40ff88d90a3a080c5d288e084bf097c43348e192a63fd246ac7550e3e1c8449987550e0a0e6c51a48c38ea2376a38ccc2b0e31))) (q (q (ReplayFast.packedGroup 6 0x34a0f4cb871251077e01a80310b7d062619d829303ca25744518a8d05c60ae402f891103161d443818921009e1c3c6708717045e155422a80d303d21da427984ed0f3617f437b807f03be06241068315063204ec01e892701cd18ae15785090ff507960f28881123a001a0f2c33b19c21c5c22a81e51e52329447789270ade1de43b487b30f362b3c1b882e71a02244464a822109b700ac07341e583ca22041788729110e3e841878fe683cb220415788e906e2136c003876f03ca18aa474c33b19c2198431c85e10c1e062c54b88e905ce23ba474c8810676178467086610c72183c0c58a9705260af438b856f08aa133c6348c770ed21e443c782e712a9220619d8f5c80e70b9c039487f8e1e034c52345f18c8636520b7c5f102dd0eee1dd8c3487fb0f7c5ed83fc90f70c1c2918ad68f6b39dc3da8cab1932242a3fbc3e31b8e13ba3a4c409076d1cde176882a8e1b3d0c7a78c090aa10ace1598a86884f109c7ff459181f223a224bc4970b22172a384c6f71b5e22da382c1c105bd1b0e0488cec8797147c2178437081203b2053c8c51246055405340e380fe145c0718c1d09de2da400c800f005210041e5468b96020d5a33cc5590186152a29fc6f5051e23ca27ec717115d09be03c84ee82bb0bf41e488a302ba191403184fd0dfa034c137868b0a7e222c43f889509561754510453f9482265c443426f854e19e42c9826f194221ea27ec35f0eae0d9e1b385b282bb0bf449783c90d8605746888f2082bb228c0ae872d11450f2627e82fd16c20f24451815d174a1cb21e4c65109fa0bf46c684c300c617844a383c9082a122429f44fd8e1a13f235ecd6310dd13f627e88a28cf3164c43f44fd82ba2fbc39644c3898613f445187570e3a2fe41b5815d174a1cda261c4c31e5913f638684c38ca21b0a238ce531d610f2e230842e859f0214167414f829e2592178cf770fc60bf4183801912310b9632883ef1296033c62f419b85e20b944ab83cb05ca05740cd868d1146230c3a88237109a25f461284fc87971a340cd82e5079622841788a9512ce055c0618035170e39e42f4895703b50f2e17283cb0612066c26643cb8336057469f88a285e3057445142e5913a057434686ff05e2228454a896713860f2c44e815d0dfe1a3417888a112ce0dac0cd87490e0a1b0c18382e48797057444e86ff05e2066c45087491e4d0bc60ae889d0dfe013c5bc819b0d1a230c7c9823785fa34fa0aec89d0336130c384830902b906e6258886e82bb0f2c45086bd1072202c34a86970372217c5e9806d02ba0b9c38b823706860d0433488d2846f369464f867910f906e635e883910160f2c45086971eca066c34688811046006417889810d063bec44487f70e2a21341a1834108e221bc2cc87330aaa2de44be87ef0726148c25f902503721ac478481db0c5e1bd411b498193023d92440c9071ec91af60cd82fd0e12130e1e588a10a3a148c437885f17a6355435e8d1c8797032c43e819b19961b0c184883910160f2c5fd885e8797066c3ab872919960c24065887d17da2e9443784b1172d066e0cd86451ec90c0656685b2833726ac451819b139a20e20cdc7490196130c18088810796375c0cd8a0b0199273645189ab139a21bc346896706d62d3c325880a939b26ac34688a312ce2a544e1c381026526fe6b9813285cb20e441182e50522239a066c1ff159208f406646ff8dfe226a4d5c89d0c8a22847b288a30ca222244d4c04f15c621f24cdcfa511310f9e7ac8f9507ce231c457889b148231b433185d509ee28c43608715145a3b2a4cacb75118e06b24c6cb3d065d0b3e06881b3192613bc16683e91d61034616780d105a52556039800113a924661f786510a4610dc21984811231254e21c8530915726a40ec44e991ae048a068c6f501a23ac21b2c1ff06ca13a23b2c5e50ec913a62c081ff12b206cc27482d10dea3ac4419c3e90c2513a60ff81b30b022564274861315aa1d923c6c55b1c45141e61c851f0146141c286470d982a19e60ec884c869b184430a85e50bc61a1433c834d01de23f2370cdc71bf2041231fc239065d173e00588d68a6701b4404450985ca0bac3fe44fd90be202c41c8955104506762f9871307aa067201fc55f007d0e460998d7f05ee00da189c405086904de14c88ea8263222409888a30a1237b44e688330d7619bc18981370f6e15bc08987168627374c6f683130b3e1edc3be856f0fb22d2a189ca8518f2173a098c13115422734027887d062621bc022c58f0ab60112189c661106604c43a9853306261c1c426804f10fa156c5508a47107213f435486e11afe1d1442f83910956288227ec8330ea613f2299c83306261d4c25084fd9c7e1d0a189c04f10fa156c18984950b1a172a189c58d009e21f42ad883302622a844e68661140e04cc43780458e2e08c402241338b6e1c32022c4b10a0213f42e686f10a6604cc022877106263b5a2dac56516711426098889287470bbc40541bd8d1a3f0a098c131106606f435188a30d1a0e8c44f863f118e1cb442681d90eb62fb478a4131906606f435188a31d8a04c434683a3113e18fc4e6887d12361d6c41c872d0e5e358c2d2837710de266c5f681c310bd06f61d1889f10661d6c0de850910660e8c2da889e8a13228c40583a3113e30a44be886f1a46217a0dec8330746) (ReplayFast.packedGroup 6 0xeb41d5815b02c60a0c01b86a913661d12126c753009e0bec1a482a312760dfc1268b4702c6002c4b2833f84a20b32146c04f01a616bc146833f005a0d24151837f0656096466283a884b309642a4433f809e034c10182af12c20cfc42b886909b234cc7048115056239fa19fc04f01a60abc1ad87170e260ac43d8428d81a6080c187829905ae0a344b0871318da0cfc334837506da0d6e2c78858851b0c3c16b829901a6080c146871318da0cfc334835b06eb215c1b6c0210f920e221adc7a10a010b5e06983750e2e2584146c0d30406220c414887506da2192126c349120903fe04282fb0a4a1acc4e587a51d4a0fac2798555066a3e3204dc24d0136149407f835b0f49026e2fe805305f602bc451809b17a60a3416b8299077a0cd41a4871710a50ef647a82d799be0504611877d0f0222ec3e1879505ae206c43a8d1d071212bc61e809d0e090e2626b85ef0776114c1ef42d799be0504611877d0f8638646aa84a9142e16641de844d05ae0f7a146c85710ca2b042cc8314813709341af88a305f621bc42f8f2f136a12a404d8599109a0a8c64e89cb01021e3c16b8888849b2e94126828d11462e9405783890eb20fda1c6c759071a2dac2d943f785f6294c398836b11aa13544238cc710850e261018ba501a61cc42708379062a220c43a8865191a16a45ec83f70216295218ac4e1150a1042016c847005a210a146c2fb0a4a021480f86b30f4a272c19a8ea507d613bc27986f30aaa22e427e8a5310a604c438a424d80a60a341ad824d0a4a1e92126c2fb015e106c126823b134d0a365d28053015e0c5420d824d06920a8c146837b1f0909365d282fb015e080c431835f08360a8c64e89cb00be02041c4824d0aaa11ba126c72512b21cc4170824c88df1364684885887131cf41c4441b84062e9420d882b110a1cf4433887710aa0db62ae83c506da11ba20dca530e621cb4270884f108e211442183790d2a1dac6b587d70835218e37d875d1146294c398836b07560cd41a48374862b407c7e4410d862a0c6c08681388ff70dec579825907511ec66758e7e8f4b1acc50a47918e9a16cc390816511661b422fec2ed0bf91e3e4ac8b2c8e07157c520413b9d621bdc292813a8da30ecc11e825c8d673ac437b813b810a04ea33cc5690cef04c438945fd80a6208a2e3ca0d006d028632484090a3e0282266c6450fca13322d0c34905461c1c73981328acb0be4117864f03623a9433b8b448a5f145c629450598aa06bc0ff44db87021412137c26f1c991346379826f8bca178c13744858c761784204897f0c6210b44ec8177090a22dc2e342d7943a02644a2873109c20b5c64143858aae215a1bac84310a634cc42343738cb6365219dc8b70633102428343178a2e0fbc3148b6885eb1bcc45b81770c1d0af66b68aa712661c82139c36509e20fc41f48cb91dd5093e3148c4e841b0a2c106422f8caa06c416586f5044b2714758420d860a38320c4c6d10e4105d617883c882df164c81b416d87c613aa09dc3e309dd045e63e8272821f3ac40c140e79a6a1732039c2f9134d01267488330808339dc33c402b841a228c08780410676338438b822f08aa15bc1b88d0102da2ea4670833b0e2e1154020822f0eea0a4c2fe87030de20104670822f06761c5c22a87790f661da43cd829318b60124073802b02761fea020c29306760af40878ce10e2e115408b80410bda2e7419d8a9705d206241498c63041a0dc4456404185260cec15e8717022e2a5c0b784d1008201cc19d871719c2115410682930f121e3c3cb8769194a0894631889106320dd429780e682df0a4c19d82bd0e2e045c6708455152e0624378816f05ea01844468cd71b6905be149833b057a2a5c0c482af02de3eac446416f86761c5c08b8ce108aa0a4c6528ca30ed21de43cd878f0f66255462d855f0709043e0c4833b0526338438b8c6908aa05d4267810f0a5a15940b78a97057a1da43bc878f0f66255417a8ba082df043c19d820d18d21c5c67084550aca1de43d9824f0a5e1e9c14982af0de20c5c0b7410f841a0abc087831783c63052087c31706e63384331833b0e2e31a408743178312227a0bac1890f4a0834431853d0f221e5c0e188ad0b420cec38b8ce105261acc26d82bd09a2019c1c286f102ea0c5a3d2c5a1041a33843318c6906761c5c1b987a510ce1acc087c4db021e3794127816d1a521ec226dcce10cc60cec38b845518d20a4c3b487790bfa1e6c3d387b30de2067c127804909b51e961b98ce10cc60cec38b845518d20a4c0e1853d0ef21e5c3c887a7049e0e1415c82f3033e000426dc16d1ff10e160e1833b0e2e338414984d100ce1bc4073813b09b50dce19d820d0e2e338422a8c6905260abc54b82bd05ea045c3b487790f361e3c3d9895509a2019c37884db1eaa05d61b9837502ea0e1226dcd01134a136c0ba45a186760624106871719c2115463482930a5a34cc2b285a110ce1da43bc87750f1e1ecc3598703152e0af417a89548e070cec38b856519c2115414987030f491fee1108d00849f0cec14983171bca093c11047a58bfa1bc2381c52f096e05b46f2420d8676249c0f2c04f10f906260f2818919c208342df8ea1175a198c62e88788bfb08bc3d2816e8b7f083443f41898312083602781e583ca228a0c4ca4718ba062437d870f153a)) (q (ReplayFast.packedGroup 6 0x395206ec2890c9a19042fe802d0936022c0b1851f00a60bec057839901ba06b42c680e7046a2a840818af31099040e14c8a5304be1bc2073c1c505a50376367864d0c8213d41fa840503ba00dc15082111d010316038802d0a3e0bec37d80c508021014211824d01b603740518081006e00a413d81a707520ecc7de83810daa1d72062c08b00e200b424d851f00a614342c182fb0df6163406281330b720e041d683a901ce1ce413d8ead005202040978ec70cbe24f47c78103049903160628f0b01cf0eb436d83a8818b1bec451875d12b61cc2045c02d0a3e1bec262808b02fa3a940628223058a039c2864223805a147c038808b02fa3a94062828d098a17f417d8223049a0a9c01b82d7051e391428880e701220a0c52883a885af0bec045817d1d4a00b428f8071018a0a34111824d054e00dc3fd849b05ae1634073828307520dac0278bd085af0a3475284c505f60b347558f3306210a9e28f849b0b5a39142138eaa844700b428f8071009e022c0be8ea5018a126c27a85fd05f602bc0068169054a36341f9842d04460972146c0a30b62144a12ec84d0226228a111c4c50b221fec813803709423882062c04f005a147c27a85fd00a60bec05786fb07ea102420080ed1d6209346c681dd0b2203120bec08b00e21bec027802d0a3e13d42fe805305f602bc013817d0eba039c12e834904460fd4204840103ba09340768d8c849b09441ab80d68447009426285131bc6384436e417d804e00b4262851f05f61bec16284a302fa0d2415185910ff60314813842d08ca40c20bec053005a131437d82c502fa147c1ca84090faa14442f4835682fb128c37d82c5009e00b428f84f50bfa014c17d80af02fa035c111842d07ea100434581dc84470094708802d098a1164232855082fb128c37d82c5098a013c28f84f5015e05f40ee83f5085a11642328f8882fb009c012868511720fb40be861483bb2dd40de8299118e294c1b88113028211f4000c001177906f6425884913fe205a089c299118e294c1b88bd719be050423e8bbd005e010c3d98222811701c437d804f005a014c17d816502c6022c162811303ba0fd42048401080a3ac401b8283049a03241288d8d16ea0a3425183cb08ce06f4371428d9d4a00a40d382ca849b00b42008eb105f61cec0b1802d080a00dc14184011d621bec162811302ca131428f82fb094609342c6850f01820f2c22c846519c50936166804f066a0e943748b270cc21a343968715115d07761628113098a147c0ee84a3086a0856060851083bb0594262851f09360bec752858b0052077416981a70a2203047088357171e10ca0eec4c50a3e071605c8510835b147c722851301720b32089c163098a03140d69027022506b6151834905f60dec1318af3042208546f482cd1ed6128c0648a251dd1031615183490802101401b837b04c62bcc10a8f6a8117058c016804f00e2147c17d86fb0eba039c7228113080a022c06280368227131407fc51f0a19022e17d802d00e2058c027808b01ce147c0ad84c5093602bc2048401080a00dc12380ff16020d5c28740ff9146400437e8f5907ce167c14c8371133634746e28c7318c6315a073c02d204e163402780710df61d7424d82fb01ce03fc1a482a31ce503fe02788a3098a40042838a530b2d039e03886fb0eba228c01682fb0812100475880c52001022e02786fb0eba228c262849b0a3e0bec06480b9187203b4045858d204e117c1fa84011d6209446c68a53035a03161a48e728117131461c80ed0a3e144c7108401079609446c68e1a80e301c44eb870f005a147c17d86fb0116272c0628e448117275c01684c506be147c17d86fb0102022c72282cb0f1e039c392854b04820e2a073c35f05f6147c72282cb098a23640d38aeb04a1022e4eb870f018901c61af802d0936014c1c68053005a126c038809b01ce0d7c016851f00a60bec37d89cb0596032405c80ff006a10144b18de1173e120c248842f0c12197c045863481ff039c17d89cb01720d7c165816302ca014c016849b00e2147c2e080370a2616cc1fa840908020e641d381dd04a206ac0bc8d9304da1a344ca40e782260bec029802d093601c41af851f01ce1bd437b82a31d6239142008511014617045c08eaf08ce0f941d4823d0d0d039e02982fb0cc200b424d807106be1bec4e582cb010209044ac8eab02fa0e2c6df846708c6039c0e2840901fd07160c586fb154207141fa85f516ea0a9c81b411380a600b424d807106be0bec37d87250136272c16580810b0a009c230846508b6039c089824d02fb05f412885e3036d093601680530df607141fa840104a206ac5ba8bef206d071628f842d0cbe06ac45b83d304a1044e1af851f00a60bec0458485081236fc07fc63519e20e741d440e78a3e00d42028de1085a10bc05d89630922039c0db865f02fa18d2073c1ab00aa22dc5c082508137147c1518fcb1c8902661af825d0da210ea038c35f05f61e42016c05305f6026c02780ff005a0d7c3c8402d8bfa026c07f804f00a60bec05782af01a60a3412682d706da0dac1c08383006e01c442388450b1e00b2038c46d0d76080c14c8ba305ba06fc73d8339078a02640e2877d0fb201c400ec01d0226039a038c77d0f12295403885cd09b20d6a0e2c1c5039e20821b6c0af009e0b5c19a875301a6) (ReplayFast.packedGroup 6 0x16fc426408f899e023c15242c584be294a152cc4104fa197445184cf10fa164c5558307125e1cc41b582c1054a2bfc161cae310690b0645182a78b262df2152c8c906920a8c08e8fb484fb2aac6a4865d1146046c183851d04be40dc26785e1045e2bfc13e82a0845f08bc53083ed1d490a864dd883084fb09f4036828d9376200a13ec56904fa283c401427d8ad21c5c542834109c21cca13dc977119509be4da884c80c301846064175897a0fbc137411b823625740ba426184c20f3a13cc5e3098e29a2136c2a51b5d097e437825d8b32163c12dc1e51145094646284090b62102a028c35f00a21c92126c3ef09a2299a124c5e50581090e1798d1884771bcc276414b860a096a06dc407094210d203bcb9f00ee030c0a580da846b0c04390408185fa1d4449d87070b42020446142338cae08da111c695117508662a7860d086e279434442178fbe38c210ac2a319e5084e027853b0656084c2e741fd85d623920fbcc3f118a248c32086a5079907762468e5a810b0fbc2198437090236ac65d8e4c80f3021403c85e311b502162938303010905560aa843882d306ec355891902d200620dec6550b0206f20e2c65518620c5c0dec9590a0906de24e807e835b009c16341a7801e13b2042c085059e2c0403f41a38eae2fb20cbc21910e1061e161887882fb0fa446b417789e613bc0ff8ad500fd05a6172891882af179c02c41558f5e22ea068c08505fe06c4068415187de11a423081fd18a9053659b86a0826f021c3b281f70051040e0d8865518a9040649287210afe24ca07fc15513cd03d67b5870c81cf18a462840dd832a0d0451e40c9834601ca063c6f508062e0a05ec0c901f212fc02780dd13da0c342aa8577017a056c0a38515018d034e807889e818f19dc79085cc817b0df44ed80f901ba27b42ba853b1e9608cc01984bf0aa62a7c1a580d3001a00c452786f502b20ea405e830b0a2e02a205ec0c7017a13ba06ec37d13b6034c00680f9097e052c07385590e1a10fc27884eb01ba3a4429d80230466359c6e340e7819215542bb86771141034e25f88d70066065c0ab80f90666061c07a40c9897e0df406b83e90bc60034069837d01f200c452782a3019203747a540c98a9e262c06440dd801a00c425f8e77042e156466c843f1d21034e07c8031097e38040698e771e9615640ab8eed09e2035c21f8029042e04a466c40d79c0203d2069c0f9097e034c1f488d71f0632aa069c4bf1c0203e41be8cab0dea0a8c2a78653019309f430982430c7d03165d38e3b104d02ee58f885c817315fc0ff89330d021c82056c703110d026e1758821103e3284412408b85fa3052040c1510fd501c6027835f0e9a0d9a02ac5e70bd20292016cd911f9d009617c822e801300b424d8071011602b401682fb004a0024200809a80130bec01282d300120154016851f0a2202ec040809b9d620b2a040c3e1085e115c124402580120154013802d0a3e17f402982fb004a06dc19d83ed010210042f183d308ae10bc04d82cd0a220a3c04882df1ff6224a04dc0bb0a210206758833e804b002417d8b6c80130154012808b00e200b424d85fd00a60bec37984a70dee22dc26382cb059a06ac0bc80810012058c0d6896507ea10241988137037900260bb8179004e009404d80b90706028c10d800902b102e637d80b90182197c0648e3f018a0ea2064c51f080a258c05d8e1281831d4c47b85c68173102475a8634813705e40b480250136259419884f5015e097204dc51f09ea02bc051821b0a260fd420481dc810322dc0bc81690dee13d405780810136086c12e409b82d22594198825c8103034c09982791ef5015601682fb00aa1bdc45b82cb034e3aaa02ac08b005a147c02a80c1010202e404d81630b8208545cf409b810200b428f851101720204016808b00aa0304038849b0b06147c02982fb014617045cf8483017610b4169809b0052039c0978d8d07ca402204dc2fb05a6022c0168023047608d40a683a901360cc475740b9810203fc0164081805a022c02a80c100e2147c2fe805305f61bec1fa84090802101404080c902ca00a428780b906ae069c16940c98df613d417d80af049a36340ee850f014600dc1bd83ad07520a0c3ae408185f61704285816302ae035c1d683a9010226643ae40c18a3e126c17d80dd0b6e04cc2dc838102060594014827b07561d4c25280c10802142c7588353020205f40648251086e36341f9417d9d620b4c0d3805c8183147c28880c108bd040e09983810b6e147c24d805305f60eb41d4875304f61294014808101ae0b4c285842d01ce36341f2824c81cf37640db40dd8a3e126c02982fb0a1a0bdc1b4850f080a0d5c01b8d8d141a0e041f984a5086e03041d4827b018b33c43a34055811600b428f85fd00a60bec37d80c502ca058c01480dd00aa143408184050b8d01560b2802900a60bec37d813304f60e041d587530e72039c2048401082e197c758805481cf09ec17d81650a3e039c28882350122053413688c9037e406416f40dd82c6022c038802d0a3e014c17d86fb01ba228c3ae81030b1a1704398840506d6039c11d83aa8207147c72281ad0812105c32f805580aa362a06ec163011600b427a85fd00a60bec05786410c9a0a2406e83ab0206170401b81ad06f60fd40ee41038a3e10140d680e70482)))) (q (q (q (ReplayFast.packedGroup 6 0x29a46e3404d897a380402688d70a3212f408d8fcf09da05a4011812d11f905a625e811b1f9e05a428c84ef11ae3fbc28c81a3059105a608d8357097a3f3c28c84ed09de235c07a8605123e1ed41c98bec8237013446b8519097a0174007807d0fc619440b481ad009e046a0d6cc4f035a16240a882cb046d013625e82c3009a14ba161c4bd1c0103d607a8041059d03d607a840f059d0ad661187f081eb0b0c15a82dd059e2284291864505ee12fc35887e5204a009c0118677003227d43fb855501e90bde4508b790ced0bae25f852718b21dba161c2c3059d0ad606a88a1059e0a8c15a834905fa2404455887d1606198409886390b790b960988b0285bb241c16742d790de296440542cf90be012c4508c2710be012c45086ab03b20b3c3ab834f098608d2167c85f0096106445042cd960621f2165c469091d053e0a7832a850f17ac40242738eca09ca122c28704890ab60cc8cdb04860adc08a814484e713c413983f10c163012074c8bd052e03a2089cdc5164500064b682990002044a124c7650c064072117c5e3106508662cf89370e59084e145864316a905c60b8810c83e71d346b9848683e31d641a7837f1a861d043f58a130d9a2c520f4c61f0c46176c1fd41a9929a0d3c3a6837f1c0a1c840ff857f0b0208e410940b98e9a02e40d3c74d1da9063e348818e830f1264601401d84621eec3ec801d068903063a980c1156204ca060c7531aea03020bdcc670f6d05de3a5894e82db12b43b341598caa061a075c07f02da069a074c4b50de102565eb8095012622fa054c29119bd023614582f90755020e17c822e80cb175434c87b680b3045467e4049988a36b455d86be8083012402084e90105010631d83ef00ca01044ec840300b207d420e408380ca0fbc53080b70c7617844c983870082300407382ad0105010631d85e11326019434280eb009239341f7867514ba02dc2928ed9070e27643308d7902f605dc2038403011a02a403e80e90082039c2aa812703521a8c2dd815906d6170a0d4c5e103da07c40f983a906d607a44d785c282f7019431d83ef13b217844c98543083a1b2c5a641779d8a3a3a075c1291592039a067c58d174a39dc0d440658c76033c238808280b301241f7863b0bc2264c032805908fe3d1a067c63b0bc20fbc4ec8be102f6020e2f086f900930fbc1c3863b0bc2264c0418049019e300427940cf8c7617841f789d90c520b2c1c3897b0c6214941fa84bf094e13fc74240498c520fbc1c3863b13b20b2c4bd8ac70fbe01fc37b85e11326297434289c713c2305442680eb0091020e31483ef070e18ec4ec82cb12f6351c2f0899309be033c1f786850d96020c1d040cf89be18a41f7863b0bc2264c06781770cfe00644fa40cf89be017c314863b07de276416587df097e1bdc0c585e11326198410c8019019e301c12482cd0e2a0cd419587dc859b031449f883e8493137c31483ef070e18ec4ec82cb12f6351c563807f0bc2264c1ec826b059a10dc00c808304920e0c35b42cd93ca1b2c25242cb87de01fc0d589d8844b0be411240b78bca02da0d3c07f034d0b1e4b7831482930a2c1d589351b2a0524762417d82fa14fa08dc52302350b0e3ab897c854b2a142e587130e2e2e342278e7e849b1494126428388a62e72112c1b1044a39b211bc1b518a907ee1488c9682ef2564041817681db0c145ab40079eca03b400381fb1a29001e0fd8f650d1a0d7c499834f107211844268f490516001a076cf650d561d6434682a50e4e24cc141828b1b2a1b94076849510fa08dc2c98adc854b3d944c78165046d0a0e7b28759050508de7b286ab0eb21a3411b882305160c142658ea706d624cc59380ed0bbd08de7b2875903c608dc141c67b0e4e0d7c1a78f5a846f078c5fa8759126600a439386610cea22245508cdb16d620e2119ccdb104507ee7b28675131e27a4444857d1126217c6be887c830f06bc62a415d8a1218ac40a40ad8cd22272025c0ad0096023c28e8fa6829f053c19840ad811e012c7d385290096023c11b804f10fa05740fd80ad050619441198d1f030d0a0e426804f10fa12ac44a8bc5046e1754328888a84672b8c43541fb809608cc04740ad811e0204025c04b015a023c3a88bf8809707ec1418889011e013c43e84ab0ad2290402589f310190a0e14180ac85431d3c146cab711ee2a92141cab3011d07ee056808f009e21f441a8ae3156620ea056c08f009e21f412f828303f60b0c57180ac83f707ec0258a93011d0a0e7bb81fa815b12ac2b481c309ae31a415880ad0a6107ee12f880b03f6286c41841fb9016023c0278bfb10f905760ae808f0262133c0278e0882bb023c31c823703f6023c31c815d009e21f42f082a117f60a320fdc08f0ea207ec35686af0e3107ee3a88a8b1ae204ca0aec92d011d042e4fe8bbf1c5102b61dc8c48807b00f408580e4811f19e404781fb015a195c45184cf00c621f408d891b0eb6389c30d884d0b2615a439687310d1a0dac71c828905060e6c5858e87084a1b7a056c8a3099e018c43e85930e1e0f240ae8587054a012c4cb80ac854b1c3c255856913e623e213ecea3099907ee33c8645011e228c26783c90bc2046c0fd8ea304be1cb4346862d0c5e10545ef408f84fa0f4445184cf011e076443e85930cba15a4145875b146638e2047c08f099e) (ReplayFast.packedGroup 6 0x40dc05d81a11072054406ac2e901a9054637f88a881ab18a428b80b70346195410885e31f9e143c0828405038a0fbc2688c1d00be0c5c0f28e3f02660bf45c5827f08d2054430a83a90316368a05dc6290a2e02dc0d186550422178c7e7850f020a10141f784d10eca30740e2831701aa02ec45181e51c7e04cc17e8b8b04fe11a40a8861507520a441738af08343195410885d30346145c05b85e3020a0fd430e889282f305e42f0863718360684351860d0356076c2a189c908261b8a140c8d7006e2784484833283af18f42f086a703ae0a0431986e308261832161c95f0dea0b0c19643399d121c841438e8a842f3d1410b43118bca2ae2154c2c50621038e08e8262804f12f428b83ef183a0aa45b4836501c6009c17e4333859a0cca091c25d02450a962c982a48657412c13642c3859a0b0c2f186f8862b16346764311850e00a2131c7c104c602f2186c96d1175086e01880bd04350c2e3ac8b1480f309744cf82a31fba1be416282870bce00a4166823500f225a4676830984fa09bc01b43078e421c7c143893280d715ac035430382d23f3416e430198122a7c7be82ce85ff21d44fe886484cb0fec0e5c7cd0fa21d8c0e5876a843b099410e42778caa18520c4c28f0fea0d3c0c4411783ae23fa045c6eb0115042e2c7810a81b3045c13b401b803603620a4c643029104462cc81108197145c06541518caa0542096c023025904063a6810083e303040f841fd8e9a07f217ec52d0b110bde29685c085e314b42c2400b8a5a002a175c52d08890b762a8887c859f153443e42cd9ed621f2078c0f110f90b2e2ba887c859315e443e42c58afa21f2079c0f310f903e607c887c8587150443e42a18aee21f214fc43f10f90a1e2bd887c84fb16c443e426f8b5a21f212fcf4310f90976262887c84a312fc43e400d8bce003420683b681171bb4045410b8aae042a054c2e90151052617c8148849f0f1c2ff413b832e2bfa065c13b019505460a8824e849b09445f140cd8e36033211cc30f2001061626087f6825b04b40c240e58dae0392042c041010908de2f48626813f190404f40758caa01d202bc64900ad02fe17c80be846b009c4fc40db8c82036a108c4bd1db1080e25e839083fb0d7c3f041ed8e9a1c2a0ecc6a50b3506ee32a8f40835b0be430341a3897a14ba0d0c6a303d906762bf8c90833717a447841798bc20e3a07fcba701fd05a62a5887c82bb154c43e40d3849a0fbc292862916d21a12025c04b01a5031602580c4829f012c809411b80963ce207fc04b104d03d6025875c81cb012c43940d5809620f205dc04b101d026e07285348117175c2ec845080ef005c03b404f809e1ad2040c04b113d01e61a882110f8101a6292808480c70d7c1b28722809b26fc0f9404b8136020403c808b0cba191432b80bb009a10f4450804b00c5013603c80810e5202ec11f809b0116191432e8751009a213406a80690c9603d458d8bc481eb1ca411f825f00c6013c43e80f51ece200a07aca1b070a27ca06ac9a102b902ee0408c9b0102147454680790102026c04586570c8a1d4428e89750cba01344268299009e21f4171889300d208d419a885f095620e45ae80f480d3013403488a081171d447938941011501a60258068813702043a880791eee2fe4045c25f2059020603c804d109a228c040808b079237d460a408b809a21341838b610589020603c80810116026c45080790096215c451804d04dd026e026884d0832214460a406380c6080c026884d01762f12045c08100c6228c0268bb110990206026884d0a3a020432c8a88810309f428e804d109a020406a849318290206450804b0df901e603c808b10de020420784cd0a46124c178849b1142032c04d8895110e198c0ce8ae30ba62b9443e409b9146013442683711256228c026884d06e20a6420784cd0102148c24982f1093623e443d81fd1049020643d80808117148c3a8829f1046103c3a888df12fa224c550819b145901e612e804d109a01e45e78bcc80f313d4026884d10f6148c03c8757126225f4171808b06d60dc407f408b809a213414c844080f3148c2078019009a213427a88a1011601e404d804f10fa3e9c2ad8b6481372284026884d114623e404b809b17ad022e026884d12fa1fbc3a8808a81ff148445140f594d6201a065ceb11c8a100407f891481033cb4026c04d1142012c42f840f0101013602686ab0196309c38e819b11462e9479a40d5860e24c2040c0f5009a097c0408f10817b05e41fc4081809a03d43a8837f0ff101e6291865101090136026875b155a013628e804d01ea01e406580d51efe0d3c3ab90150e3a2d7c11a81ff15862b3425e823902361fdc0a7828680f301e402680f51142012c05e88610dfa217440c885b0102334441740bd809a3bec34188a1011e21f405e8a4d05d502f605e811b135a1ac42d69027069608447a2832a823712f446b89e715e9023e17288a080f32aac03c81bb1142013409881a1059901e642f81d910fa12ac02588a101aa20e42ab89f319f6202a026c04d00f201340ec887d0336023c02588a1184e1c74451836b0db1023e026885e80f31aac15088a1011e217a026c4bd0a32013400683e918962da408d807902d225645af407989de009c165807882d303d42c48309123d046e28c804d097a0fa42778b690bc6)) (q (ReplayFast.packedGroup 6 0x4c005804b0fea2df42c9802300363d6a011c0230542146c180401b83c6339c6d881410efa22ec3c087bb0f321eac094882d0036210a009c0131139007e1c388608027222400580af003e0024025830f104620e46738012803f002c004800b00960c3c00f802d10be339c6d88b350efa22ec3dd801b107100b61a782a104a20ccc392836b159a0cbc29284eb08ea0f8c46b8fba803f20e40b78a6512720284074401b85220d6461e8f030de20e5460640139b621c3c14889830332090c3be8a3d022a1eec1a38229003e004a008c5930035002e008800b17222df42cc8593109a00b4437800f84ba003a00dc557166a038a008c89d00220a8c1a7800b0036217c405802d00a20184691886e80c30a8c1a7807904ba2b347ee814309922a42028c4ab0aae342200dc00b00220a8c411833306d6232410a82e11522021c00d858d0b262f74150832302d1006e5c8880b005a006c4378ff5172612cc25a84fb00ae07043b1402d9eca230200dc4bd0689004644e800b0022217c44488391046346c405401180160d3c5c88333003620e4444801105421c943308823101621bc66d85990dd6238a00dc88906660044150833680230de41bb859310723a6c02b82910efa202c411824300c20ab2005c00b002202cc5be858d0b26006c0cb85fb005a3d9200dc0b300162df42cc85930b1a004442f801b005a21ba00dcb7d0b3a167c7b288c7003500b612e8051033633b41628287005a06b2094cbfd1c062f5c14c837102e1006e42487ff10961a3c27b8dc3003639f403581448167004417c800b01910046005812916fa16342cc859310be2274059801110dd04a6005830f10be057c2cc889d10de002c187885f02be1634094801101673d9444482d51125004612e804b0c9210246768091193205740c8801110161c04059415f913a0556025870f101620e4148873513e228bc0af822d05ce1cca094c5570b2625bc0aa80e3807a1cb43cc822281930d7c15189a701c6272a039c8c704721cac588400f94a616341be400b8016003c15083010a2e008e5be82fb1ff9003e153800b869e008c17c8ddf00e6032415182e9139607fc1b182630436003c5ca805100163d944a881688047012c01182a11baa0cdc41c812910e220340cb80970fe62e4c81b872d037e0fd43248d2e82531984444880b10de0a440a080970fe616645c988e30e5a088c0b583c1096a1d8a011c30f0046299449c80e91071008e1a78517097a06740948023030a235c0b78923118a32642c68a22866f12f428b84f5066e3aea17dc3710665026617d8098872b1c3c033896b057208b41a3439189562d021c7c96904750e362ee838b8ec607ea1c4c291021638621b6c595026a17320fdc793117602740fd43558c8e34e437843218aae125c26b858f1a9e2edc1c283fc846b32647e7823506410486642835505460db44c78f810242098a1c3c55702ab164c255896f1c5e0e1426b853109c2323c1dc8154870b159c210403d8956136401e8c8c86fb1b0c5eb42d5930e175439782d503790dd66178c3d1e050db61aa872086733a2419c82c512b10da625585611dcd0d9e330898f0bea17cc08388cc86cb337c3f8414591761df4468814507b6372a12bc0f31d29050e825811d150103a643782570e5612c459781430b521e043bf80031b1218644448ca301d1000e00183bf0a710d8e1c58dd4866f13ac1f183eb066e3a2c46b8129195a1c92180c251060213b21adc7ff14b2211216ec2dd18120b3a180c25106060c04275435794b221da1a9cc990c4a279a1a8c50f083e14321a2ca5b0df10cfe14f800e8287050c6db41dd80660772094c687005207fc27681290e490cce1998730865f0b74481832e866716342cc902f118a21ba179c5e10c761d22102c65b04090ba637b8e9d00fd058e015884c8147058c05142e78ad6159c3df42c78ace30dc26e42bf808614da111c6970445015e6d88b3504461cb201ac057006600d2139ca551b8906e60dc837284cb251456088ba84571cb450c85ca841b0ddc1bc8c5681db0a2c4c7875901d9079e00b865b15da090410540a38146147c0f34203802e19546fb40ed86c603b20edc5e11379074e2cf859d0e561b141158c7d15a603620e3c5930ab60b1a0bac58d16f902162928175010906f6347861d0de2265c25684a9095e11e42cf82648373083432d828b04d2074c3528056806b196c1458035094226740e941a58e9a080c0ce827f070233920d0c0f305b905462588d6309c216ac6c48c450f9d03fe03e80810082228c437889310463d940e340bb855e0bcc07f407d817606840de80e700fa0fbc32a8611031622c402f893f107102ee02080bb00d219541f7807d1162054203ec1a1037a18a402080bb00d209cc0a881a1037a02dc07385e300fa256439283350caa0fbc30a818b0c5209cc02f82bf1071068602080bb00d218a40d281a10372039c19b88a31eca40dc2c686bd059d06e602080bb034a06841f781b902b2228c06790368373155433088a30e263c8481b41a58caa18a41f7810311621bd43b284f1034a38f20d0c1e5008202ec0ed81b90341076e02088928343068402080bb107201a4148886f1016025c37884d30a05068602080bb00d2054602d808080d31954020801700d102ee32a821103461d9405b85e30a2e18a47e7850f0b1a) (ReplayFast.packedGroup 6 0x19d432787590579001e00f8007009a21bc00f804909621d64003803d03e21fd447581f302ee084c44b403d807a228a024c25b007b007c003804900a20c3c4a6885f10de168c2ab896f09c200f43cc826480a30124003805117fe2112028c0490b462df2024c023003d001e00f875901820134003867503720124028404d8eb20d7c4b98934800f007c4a6801f0182228c00f804d01da01243ac800714ca0c1a026c01f0182228c00f80c10092014433e828b0cb61d644c88933009a0aa439140518516196c3ac899112660dcc35c87270eaa09ac08f404d90be012400f84ab15421bc47f987f50616013414b8366809b35f441b4049803e190c1458759033610244c888b7126600b476286e705562702016c9cf142633b2011c759060e19f44c782a913a5007e040800b803e002c00981fd1bae1d340f2802305e2049c04c82d70026002c6eb81fd03ca008c178812b06be244c038870900921be40fc802c80931bd43008f80805b002c00981fd03ca1be4758840107a6093c24582ea8047007c00580131bae15543a6806303fe087c011802d03522a840248825112a21c41eb884e80930794426886f0962163c6a0855d012e1e82016c9131bae07fc120823d036e0d7c3a68d7303e63f74509852b0dea296c16840238026002c4898dd703fe090411e81b703da07f41af874d009a008c39f8cef06a2145446784e513ce3d7a011c1330b720e047ea401f8016004c0fe8dd703ca0be400f82f10016004c6eb891306be04ac7798acc803f244c6eb81ed0199004e44e800b1072004c00f80bb005a02e40d385550bda0794028885f06d223745fd8061004500b644e800b0e9a20e400f80bb0026069c2aa80b90bda0794028885f17b212ac037806d00ce00b42c68022805b079424b84f50e860dac0164023892e12ac26b83850045007e44e800b0026069c02880b90e52007c11f804b0aaa17b441c81e5009201862c7886e80a31d343fa837f031101262e58499092e217c5fd836909ae2374011c5cd06da29540b08c970f3a1e7c3c287c504ce027200fc89d00161d3427a80130096007c0d38555017220e40f280230e861cfc383836b1c2e1fd423688e1005b1bc442f8bfb09ae23741dd836d05b605cc1c5402380161d3400981a702660e040c4827f048e16342aa80b910720794470804b092e17340ad83b1075e0c1419a834f02360db42ae885f13e6295200fc89d0016079400980b9009a1ca411f86170bda217c190886e8027222400f800b1072004c01681010cc22a841194013801620e400f81e50e52185c02681f30b1a004c330886f02022924258885f1e0622742ab8d4109620c8433387a08027227443784b10522222405d8c0f0112208c437814f0486336c1e28115011609c4009401f803e008c016c00b154220e40f28bc910bd008e00f800b03ca1ca402681f3047e1634324885f10de3fd400b83b4803f002c00f81a90fea2a840f286f1094e12c44378101159a1d3428b819d06a21a1c09981a51716136a00fc00b009a07cc00f83050c92149403b401f801601340f9858d10de07942588ff48017002c451401380920534360400b8026002444e802d182a2134011802d003e004c00580510aaa0aa410f804b1072208c42f88dd00c216642cf859d10de097418c8f652082224c2ed81c9039607a2030c2910b96173439a813503022e62028c34f004600b460a804b003e004c005870f1baa2564083816501e620e4411885f025e0a4402f82b905760a540ca82e7068e237426c816d0f7900b6011801f0026002c0dd82a9005a2df42c6859910de097428f82cf02d22c4c70e814b00ea080a016c01f0026002c0dd82a9002e1954182804b069e0ce46ea895902ca03cc349812f00be20e449f818b0416081c1cb8b0d1319008e00f8013001609441508948803f008c016801e804700b40118c150022217a011c02d0026002c0b780170caa028442f83b510dd004e44e800b00260184011805101662df42cc886f00f24012059c35f088603241518393065a0474079890f12b20aa46ea407984ba3f74179405186be0a9c16b844301920a8c1c9832d023a09b43ed816e804701840098c1500463c540308013182a008c2ce859f0b1a0144005825d01663d9442680790aaa217c41c85ed101601b44f984dd058e12b41ef8db117c902ce028825d00c2004c60a8b910016048c14780b316fa20e47cc87ff102e339c2cf8a2f1b6222ec0ca818d06e902ce70082f280a30144030c00b01fe002c01682a1186100b60b780410015004e005801306be0092009c01300c23c54016406180fa002a009c839002600b42c68061009605bc12e8f65001602cc0c581af055201e43fa885f145e231c3ff40b3802600b42c68061009605bc7b281e3001602cc3fa885f205e074c24c85c50caa038c30786150ba60f540de853309b9038e33089590d82041c1258773044e3742059c25d069e0ce432a80790e360aa418882851e1207841618393073d01e61a78257059d018600980510096002c31e8061035e0aa441c800b00c2062c091828f04ba178415b82bb066a017c39289590cfe0d4c676858d04fa102c5be8c1f0341018612e85e10c1e2764340895905520b7464c80f302ea33b2028c593005b294c011c15510bd004e0e2800b913a222400580090025006e00088c68027))) (q (q (ReplayFast.packedGroup 6 0x1a404c4039802601b432a801700d200e401583b5108901b601589711091004e025801280cb31cc59980648027002c35d80ed0bda004c0f2883900da21bc2ad858f09622c0c542878d0a6211245ce406d8016004c41c8753051a058a01cc06d105d00c6059872e8027002c01c86170d76035c00980e710ce02dc420401381da00e400980d301ae18dc2f080311146017e02f885e806326f40068f45050200c413e807881cf156c2c9872d09c225bc15a40d38026058c71b40138072035c45180ed051618dc2f0801301a6217c2b48d1d022219840eb822b0b1a21bc03cc9bd04ba3d1401b80f902ba0b3c096845b00f1035e07680410071034e0b18838816f2fec01f40398072228a036c0990056210a02fc11110dd00e601c885f01da17b400586bb107234742b487170462308c4b781c3112615a45ce84531b8a19cc26e806d14a900e6451800b107203b402f8c150072213405b81c71046224c1488a0310dd02de32683ef04a238045f086f50bc60d3416687df036a0d2c19840399072017c0768039016e3d4201cc05f182a002c01c86611676224c38a87131bda0d042b68b350ce6234a01cc0ed109a17b435d88931bda2cd4339877d0fce034c01c8b030f1a37ec227867081a7235c0be822f0682062c13a8cd3104500e64498ded0ce62cd43c0829101da13d42678dfd0ba6178c2f286f100721dec1e08620816f12f41f7864d0a2e068c05b821116d2380437086f5080a085c1a6405f80be20e2067c1cd041d017e02f800a816f12f428d84d116d238aa02fc8a301da058c069864f07de02dc145801300be1bd42f1834d059a06bc30080cf0e621cb41b5868d065a1b8c2518e9080bf18a41f7864f1326184437c868503160a3c16482bb00be039a069c0b70c52034c3278517042230c418b81a30bc61a14645810502b2143c0ee80291e8a0b2c06b82f680c3156c4d1404d809a0182076c0050101001e00382fe81d3001c4cd40e3800e23e206cc00707fd033600385968193001c24440c3800e3cc205dc0071e4102e600390068167001c68240b1800e0c7a054c00701e90276003883e8137001c4084099800e219204bc007114d023e00388988117001c4574089800e21d203cc0070b1501de003888e80eb001c3414071800e20a2028c00710a501266a089b90212268a011c77504a6007e3bf81e8800b22240038005011e0792002c0031126001c00288a30006374c2ea86990b0e007c7d2872d01ee167c3b587d10522287a00fc8a3194a2cec00f40058016001401188a30baa411c14888a5003d008e002800b0046011e2b78676804721042ea9047166a0192002c00b0006226c02484cf000620dc011805109ea1aec0548ca50ec22cec46887ed043232943b08b3b0ed200ac46887ed0ee21e5c03a80050f5201c40e887930dde1bac46982df008e027425d83bb184625e42f980b10e220ae203ac59314ca12e42ad84e10d3a11dc49b809a80e31bac0cc8cdb147a07ac10c88d30e22308a028c003106e0a4447540239e3621b45428761194a13840288a85194a1d84375802280df13ec4c4406786e23532001c00b0006018e17281e480af1a8c3a985f08007228c00188390016018c44480070d763bec0f18a410ada15bc634877911a21ee406c86c70b8a015a031c0071072000c0058c690d7601242678efb0cee2cec2b687750f8e2224411819915a100f633485630e25000e45180031072012401e806311160184003888f0c2e21ac78e8a0502621c545608a8506821c4c4c280a90fe215b4106847b195d018e01e80031072002c44e804900c23294098871506861d843b88b350152315c3be859d0e5a11ec657886e80c3190c0fb88c50812248c02a8117061100f601e888880a316ac18e403d800620e4005804902621c4c2aa82511d1a17e42fa83d50dda30b2001c007007a000c44586431122223c1458012809b145c02640038006228a026c007097a0934462892300aa25a411d84ef1d8a0bdc23284a105fa32f43714003800620e465285b50ab6164c3b084e111a2260c61188ba806b13d40fb8517124619dc4b48ebc8027299449c872b1606156c330822a8007001c01e88390152260c02686170b26294c0018875000e164c4538643009200d4126827b0ba6004a001c9390b2612c46a785a900060542026c03d000e229c33085930516190c532868d0dc6125401ac007009200d44088a590b9621d42aa81f71246145c1c7403d807a01340038b03111d01360038131111d00f6451803d1606002a01ec839007a19bc33685b5015223444c188bb0ab6308a01ec0070c2e32fc1488983182a10a42c9845308aa1e0c7174035807a00d2024c00700162f4c33b403d85160c140f34023896612d401087710f921d7c1ee8192803f175434c89830f6d002e45080078102001c4a6800a802702242f940078102001c009800b0046007c01e80c106be2824394823f1226263c5b58b9106b60a64475817706d6239a01ec0130016007c1608022803f1d640904013810220e4009803d0cea001c00f81a7141224cc1b084650c9a183440e8614803f004c00f803d8026253400980230026012c0248391007a07c43fa88eb03e605dc351836b0706030c24686f1136e3e1a024c013018200f645180130d760e1c42f401f8eb219d458a80071e6e228a003c01f000e) (ReplayFast.packedGroup 6 0x8e426801f1eca224c34d85fa80430024001401f909a1aec0108003000221342b2866518e6007a00dc371003500865928b330041007e5998ded11761e643d68fc1003d00862ce829906ca231a00fcf2b02720a641b88e030636318c067401180020014008800780060fbc61881a3002e04dc2aa8a3e80030004003808f00a2022c03b80890baa0a6427c86f0800f000400388911e1e2122003c0050002001c44d887710aa175414c86f1208e01bc0e68a010f46390c098890c8027001400840078002004c0038f1b164900360028d3300b234c2000c4f5001a023c028808b00ee02cc2ea82990ce624e4397896d1666380c5eb802f0eee000404a87b30f360eec08682210bed00360068012802f0b2c648400d9542003444440139096215442485d5208e1a6459a80470f6d00462ad82a4801b224c451904700c9001e6338064800b0abc001c081000a007c04e804b00060a442f6800703ca003404484b10de2042c008400d800e0794002804b0006007c04e800d01362fec008c041013100360038005009600c40014007800a012c001801f0026025c04e88a3001a022405d8ac119ce36c43c0877f0112185c0208099000e0f0c271400d803e0014008809b1146012c00185e1013a0a44020863b0076102400b8099001a1a341db863100e202c45f488d70e5e05fc1004011800a012c00f80131146000c04b80410632028404c825d182a004200fc005003e20e4011804b00060794009804100562c0c01b8021027500de31d85e1007610243578631026606fc33082f50d861fca011c01f1072079400980050096000c02080310056008401140318c760cec01d84090a3e278c356813311f500862da855b0f1a2c0c38b84970cd200843b887d70f2e02140248856804702dc430401f8096008c45180050006007c4188111008220ba011c04b004630544518005003e20b400185e1008218ec01d8409105e1a3431885690e5e09a438b836b066a31aa011c04b000a004c4518003003e20ec0508ce71b62004c59a87fd1076010400b882f0dde0a6c14e8d1d00d619ac61d401f9146007c6d8898318d22cec03640178bc2245c01d819b037e1a3445b82df0e5a024418a401581d200c40454005801620e44498017000a00540f2855b003e016c01e87130e2e19ac1a1849700421dd446887d7031e0a4457c864706da12dc01c8766802b007c02d88a300fa1a3c4cb892b0522167c2ce8377114a22ec634818711a1001600a883903ca078c00b805b000a17b42ad8023006e00ac59d8c691606125c334877900421da43ba88d10f4e1f5c3cd804910da063c1488af90c8e12dc0cf8439027a0aea01bc89309ea008c00a81e50ab620e400b805b007a1c4c38b866b0686125c46887710f9a063c03c4023802a079441c801700b60014009880d016e296401b8870802b078c00b805b0026228c0118c43106e1ff441d8a050e5a24ac1bc83770b3a1df43c0876d0efe074c00a81e90b920b6405a402391462cec00f8c6919ce36c459a8068803f004c44e40178016224c00b80af003e20e401181e50ab61c4c38b803d0cd60d0c01f802111a21f440c780a3092e206c0e481e8807f005c06280af003e20e40f2855b00461c5c1a187130cd600f427a849700421dd446887d7031e0a4457c864706da12dc1c58039887222ec29b8043192d008e057801f03ca156c06280050bda004c44a8825052203740e48f0d0e26229416f8091027e008c0cb85cb089e2e72011c1e50ab602bc27a803f10c23a1428d89430a1e0fd42c681330c4617342e5824708e6295200fc8a30026008c621883710762054502872d125607242cf859d06ee007c3c04023818a00e403e868f140a008a03ec821052236c445280dd166a01b6673806998ea234a011c68f12561cb42cf859d167631a40c3802318ad00e60628013112a209414881c91e1a0374452837906ee0dbc52a88bb0226234200bc0af0026012c00285ed002e079441c8039011e025c148864700fa217c255855711ba1bc424b836d07120e3201cc039061e005c41c81e500960014009855b00da16d4581878d0e2e125c33480210ed21f5c3cd808500d1028e2c787a11a8102162558bd90566135c09e83bb087101e60f4829106da073c3be406d802e07940258005015e004c01f806980fa217a01cc01710720794057803909ea1fd441c81e50096004c2ad8b03005616d43c68fd710960db424b86690c8e008446887d7117607ec21c8c9709720afa01bc0d510c1005e025800503c6004c451803701d20274047809712560a441bc83770e5a195400b859d010a22ec0e98af910be171446e81bd0bb61d8a01bc0af00da0c3c00988a3009600140f18037188620dc41d8a050e5a24ac418818703a612542e282030e261c5c03e83d51cfe045426e882e806f02bc4518b3b006e217c68e856900f219a44b78c691b62315a01bc8a3006e012c0348004806f012c59d8005015e004c32a80170a3e01f4051885f0ad21c5c4b7834100f20ac462b8bb9048e174401b8495062501e602585690e2e0d04611896f1a3a2cec00285ed002622543398273173901b600988a300f201b4059808f1256025a03cc013106e20ec5fe882c80db1fd400988a3009600ac425884f0d1e24ac452818718d2083201cc039011e0144044829309621bc42ea80770216)) (q (ReplayFast.packedGroup 6 0xc002902f06d60004010800d004600fc00a825901520c9a002c0070ad21c4c38b88a3112615a4611896f00021aec18786730efa0012003c0030002217c00b80070012004c1ab400984a2011c00e8039001213c2003c85f005a001c00140178042202a001c00b00c600bc1728019004e000c451832902622224389811900420004187886f0ada16640188ff50dd6411a001c2510002008402180471246005c2f38e910005006601781311606009c00f802100320004006800f00663d141bd86411cf6036c25084071bc210c4273801080670004013801f002a00fc170826101f2190473d88ff2046100c166401f80020034010800f0c8600cc145803500763d1400f832c804f2224550813100020c3c3898715208e28c408c8030803f2b8400f400985960b2401380090051011e00782510df1000e11a8002803b09240014005800a0072022c2790005010e7ee8002807f0854001403d84da000a01cc765000500de49d8002806b049400140338306000a018c00519f900ae4878002804f0c940014025800a39fa011caef0005007e3c380028037021c00140159192000a008c2d10005003e1518002801b0d2400140098366000a000c0011f8e000c00481e500020b8c006802b006e00d4255855f001e06c426b83d514422cac389400f800200ac00481e505ca00da006c003001a03441d18000801b0024000800f001a0042007c001001e004601590551eda000401b89a90011003e004800105c61d4c550802b006e3db4098800305161c542fa800f066a062c37b808d040a2db47d4400f80061c546e085f4801300c4001800f0106000c004801111462df44518001002a3ff2008c003001e00040048037005e000c3248409116a145c008824d14b61e2c0c1400f801e000401582e3006e006c00181b10caa00941128ea50de63b8c1f6801f0cc211742348b030605006e17780e2801f003c000884d004e1cdc1768ed0802b0bbc011400f80060054007800105c6002401b801b000200dc33c80348037000c01c800f0c860494098801b1d4a060c08789010292100c06383e30da618c4218821d03ea09142a282d28037000c03f84a307d62c0c165801a804f000c0008033004d00ee352849f0dc500ce0018001005600dc00a800f17ee0b8c01c88b70516190c204804d026200cc37a8eb112fe26f47cf868d02ce2544676814706ba02fc1f0815716060a7a019c003000200d42048037001e0b8c01c88b70516190c01d8033007a054c052814700aa0d7448b80bf1b223ba40fa8fe88067000c145803303b239ec72c8ee318e207d404f403b916e33b42048131007600f46d2827c807b3b142b8403b8262369413740398006075434f401580020054010803785de026a01ac2ef100100c67e38000802b000c00a8001004f00245c8401580062134000856500122fdc1778b3318e620244038ded02f50046065800280030004005400f800618dc2f08224801b000c09280568003000c0088001001a003c020863b010600240f28015004e08243894027800607941c885e10cc20324437860f07aa06ac02783b70e220fd426b80fc802b000c041863b0bc20794204803b05e618c474382368023018c007c003001e19840068001002201d4061808300121c5419a8713004e0bcc00a40278656000a00ac8a301723c946838022801f00340008011001e0054255855f0cee135c1ea842a802b219c00a8842801f000c00880210002003c2f0863b010610ac307847107da0f940d981ab0052097c03d80f100ba0bcc5bf80ab00662a7c0ae400f801a003c013402f9e9a19da008c001008204c4010802f0022228a017c0030a2e029c52680ea804f03340138022805b004c45140158b4e2182006c003000200340f28b030cc205e4098400d80060004320800d001200b400a8023004e17844378d071376219a013c0271a0e224443380d9047e112a016c003001a00043208409001e178401d808303b622e43188f9f076e3a9411b86610d921b34581825d0059003e00086770262036405c8b03001d003600180010c820104004800d002a008c0138d071145009e43b886b0a8e319c599876118e60dc466f88d10619008e40989b51005005642a87ff1ffa211439688e317261a341fa89b109f5003602080348003002c00a8023000207940138b03000617b40f2855b124e0cd41188025001a31cc0178c77092e19a43e587d311a21dd43e38037031e00c40f784b10b1e254a01bc85d053212ac26b83bb07bd00c624b818f03d23c1c25584d701f640f41ef402f90c212ac0174027802a000c00081e50ab600840118b03124e19841188103004e0d6c63980310cd2125c46880370962163c6a789a3008a14c47fb83bf0bba038201bcef501c900c60cb887114922032006c84f10860ac4006402b80a6000a011c00b1126000c0008021002a1594060884d1016208c521886e802b018c000401190de2134683880a8003004400a801100a20004001808f0aca01c47e0808a80230044451401f800606c413b4011803e0044039884c803f21345ff801e803711ac19f84f0802313d442680110046019c01590010b4a0a644638cdf17ae006c623877d0f02024c255853d06aa1fc2015c0030046004442680010bda1aec2b2802b04aa157c6998da509560cf4017c28309ad00ae42e88ed0fd1) (ReplayFast.packedGroup 3 0x2040058001000a000c00381e500420c3c581855b10be202c0568717095615cc012400380060004002803701be0794030886e8007000c000800506fe00fc01b800d001e0c3c0228dfd097a179400e803901de13c4008802b0052155405e84470e261c5c72b82310b1a2a140184007800200141bf803f006e00340018021001e03043a98007023a00f4008802b157e077c05e4007800a1d4c000837f007e00dc001802115c2003400783af1c5a0a2458580bd0022006c5c440058016228c00988a3000a000c0038001001e048c02f4007800a010400140059146))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438883 : (runProg 6 (evenMask 217) (s2438883,get4 s2438883 0) p2438883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  intro h27 h44 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h112 h117 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3929 u53 53) u117 117)
  have u66 := (R (R Z3930 u53 53) u117 117)
  have u3 := (R (R Z3969 u53 53) u117 117)
  have u67 := (R (R Z3970 u53 53) u117 117)
  have u8 := (R (R Z4005 u53 53) u117 117)
  have u72 := (R (R Z4006 u53 53) u117 117)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438883 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4021,(R u1 Z15 1),(R u1 Z15 1)⟩,Z995,(R u100 Z1774 100),Z2574⟩,⟨⟨Z459,Z4137,Z459,Z459⟩,Z1196,(R u71 Z1991 71),Z2797⟩,⟨(R Z630 u69 69),Z1416,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3098⟩,⟨(R u65 Z832 65),(R u96 Z1569 96),Z2374,Z3385⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4042,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1063 6),(R u100 Z1833 100),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z504,(R (R Z4160 u53 53) u117 117),Z504,Z504⟩,(R u57 Z1235 57),(R u100 Z2043 100),(R Z2832 u53 53)⟩,⟨(R u70 Z668 70),Z1460,Z2259,(R (R Z3206 u122 122) u125 125)⟩,⟨Z872,(R u96 Z1627 96),Z2393,Z3472⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4062,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1102 70),Z1889,(R u100 Z2679 100)⟩,⟨Z558,Z1298,(R u121 Z2098 121),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u7 Z704 7),Z1499,Z2309,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u27 Z900 27),(R u1 Z1655 1),(R Z2432 u112 112),Z3613⟩⟩,⟨⟨⟨Z424,Z4119,Z424,Z424⟩,(R u71 Z1148 71),(R u70 Z1946 70),Z2753⟩,⟨Z590,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2150,Z2907⟩,⟨(R (R Z760 u8 8) u32 32),(R u96 Z1522 96),Z2336,Z3318⟩,⟨(R (R Z950 u67 67) u91 91),(R u100 Z1720 100),(R u121 Z2516 121),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,(R u100 Z1780 100),Z2583⟩,⟨⟨(R Z468 u66 66),(R (R Z4148 u53 53) u117 117),(R Z468 u66 66),(R Z468 u66 66)⟩,(R u96 Z1204 96),(R u71 Z1999 71),(R Z2803 u117 117)⟩,⟨(R u6 Z635 6),(R u96 Z1420 96),Z2203,(R (R Z3102 u122 122) u123 123)⟩,⟨Z840,(R Z1586 u91 91),(R Z2379 u112 112),Z3412⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4046,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1071 6),(R u100 Z1839 100),Z2632⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4164,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u121 Z1260 121),(R u57 Z2067 57),Z2840⟩,⟨(R u70 Z676 70),Z1468,(R u100 Z2269 100),Z3211⟩,⟨Z878,(R u96 Z1634 96),Z2399,Z3500⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4083,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1116 7),(R u6 Z1915 6),(R u100 Z2683 100)⟩,⟨Z564,Z1312,(R u121 Z2106 121),Z2887⟩,⟨(R u71 Z720 71),(R u96 Z1508 96),Z2320,Z3291⟩,⟨(R u27 Z907 27),(R u65 Z1676 65),(R u48 Z2444 48),Z3641⟩⟩,⟨⟨⟨Z433,Z4123,Z433,Z433⟩,(R u71 Z1155 71),(R u70 Z1951 70),Z2767⟩,⟨Z607,(R u27 Z1379 27),Z2161,Z2911⟩,⟨Z792,Z1532,(R u48 Z2341 48),Z3323⟩,⟨(R Z972 u148 148),Z1727,(R u121 Z2529 121),Z3816⟩⟩⟩,⟨⟨⟨⟨Z141,Z4030,Z141,Z141⟩,Z1032,(R Z1798 u67 67),(R Z2591 u122 122)⟩,⟨⟨Z474,Z4152,Z474,Z474⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2004 71),Z2812⟩,⟨(R u6 Z644 6),Z1429,(R Z2220 u123 123),Z3178⟩,⟨Z852,(R u96 Z1618 96),(R u48 Z2384 48),Z3422⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4053,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1077 6),(R u100 Z1848 100),(R Z2644 u123 123)⟩,⟨Z528,Z1274,(R u57 Z2076 57),(R Z2853 u117 117)⟩,⟨Z686,(R Z1479 u125 125),(R (R Z2297 u61 61) u173 173),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z886,(R u96 Z1638 96),Z2421,Z3521⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4087,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1126 7),(R u6 Z1923 6),(R u100 Z2687 100)⟩,⟨Z569,(R Z1320 u122 122),Z2124,Z2892⟩,⟨(R u71 Z727 71),Z1512,(R Z2327 u125 125),(R u96 Z3297 96)⟩,⟨(R Z921 u3 3),(R u65 Z1685 65),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4128,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1176,(R u7 Z1967 7),(R Z2776 u53 53)⟩,⟨Z613,Z1389,(R Z2168 u122 122),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u1 Z804 1),(R u27 Z1547 27),Z2346,Z3372⟩,⟨Z978,Z1736,Z2548,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4037,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R (R Z1054 u69 69) u117 117),(R u100 Z1829 100),Z2606⟩,⟨⟨(R u27 Z490 27),Z4156,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 (R u27 Z1229 27) 57),(R u48 Z2025 48),Z2823⟩,⟨(R u6 Z653 6),(R (R Z1453 u61 61) u157 157),Z2252,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z860,(R u96 Z1623 96),(R u48 Z2388 48),Z3443⟩⟩,⟨⟨⟨Z368,(R (R Z4058 u53 53) u117 117),Z368,Z368⟩,(R u70 Z1093 70),(R (R Z1875 u5 5) u53 53),Z2675⟩,⟨Z554,(R (R Z1292 u58 58) u154 154),(R u57 Z2083 57),(R Z2858 u117 117)⟩,⟨(R u7 Z697 7),Z1487,(R (R Z2302 u61 61) u173 173),Z3245⟩,⟨(R Z895 u66 66),(R u1 Z1647 1),Z2427,Z3550⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4114,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1139 71),(R u70 Z1938 70),Z2691⟩,⟨Z577,(R u27 Z1339 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2899⟩,⟨Z735,Z1517,(R u48 Z2331 48),(R u96 Z3305 96)⟩,⟨Z937,Z1701,(R u57 Z2497 57),Z3689⟩⟩,⟨⟨⟨Z451,Z4133,Z451,Z451⟩,Z1190,(R u7 Z1976 7),Z2792⟩,⟨Z622,(R u96 Z1412 96),Z2183,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u65 Z824 65),(R u27 Z1553 27),Z2362,Z3378⟩,⟨Z989,Z1763,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R u1 Z16 1),(R u1 Z16 1)⟩,Z998,(R u100 Z1775 100),Z2577⟩,⟨⟨Z460,Z4138,Z460,Z460⟩,(R u96 Z1198 96),(R u71 Z1993 71),(R Z2800 u117 117)⟩,⟨(R Z631 u69 69),Z1417,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u65 Z834 65),(R u96 Z1570 96),(R Z2376 u112 112),Z3386⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4043 u53 53) u117 117),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1065 6),(R u100 Z1835 100),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z507,(R (R Z4161 u53 53) u117 117),Z507,Z507⟩,(R u121 Z1249 121),(R u100 Z2049 100),Z2837⟩,⟨(R u70 Z670 70),Z1462,(R u100 Z2263 100),(R (R Z3207 u122 122) u125 125)⟩,⟨Z873,(R u96 Z1628 96),Z2394,Z3488⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4079,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1103 70),(R (R Z1901 u69 69) u117 117),Z2680⟩,⟨Z560,Z1300,(R u121 Z2100 121),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u7 Z706 7),Z1500,Z2311,(R (R Z3260 u123 123) u125 125)⟩,⟨Z902,(R u1 Z1656 1),(R Z2433 u112 112),Z3632⟩⟩,⟨⟨⟨Z425,Z4120,Z425,Z425⟩,(R u71 Z1150 71),(R u70 Z1947 70),Z2764⟩,⟨Z599,Z1375,Z2154,Z2908⟩,⟨(R u96 Z771 96),(R u96 Z1523 96),Z2337,Z3319⟩,⟨Z951,(R u100 Z1721 100),(R u121 Z2522 121),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4027 u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,Z1784,Z2586⟩,⟨⟨(R Z469 u66 66),Z4149,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u96 Z1207 96),(R u71 Z2000 71),(R Z2804 u117 117)⟩,⟨(R u6 Z638 6),Z1421,Z2214,(R Z3103 u123 123)⟩,⟨Z845,(R u96 Z1614 96),(R Z2381 u112 112),Z3413⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4047,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1073 6),(R u100 Z1841 100),Z2639⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4165,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u121 Z1261 121),(R u57 Z2070 57),Z2841⟩,⟨(R u70 Z677 70),(R Z1476 u125 125),(R Z2272 u112 112),Z3231⟩,⟨Z880,(R u96 Z1635 96),Z2401,Z3501⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4084,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1118 7),(R u6 Z1918 6),Z2684⟩,⟨Z565,(R Z1317 u122 122),(R u121 Z2107 121),Z2888⟩,⟨(R u71 Z721 71),(R u96 Z1509 96),(R Z2323 u125 125),Z3292⟩,⟨Z911,(R u65 Z1679 65),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3642⟩⟩,⟨⟨⟨Z434,Z4125,Z434,Z434⟩,(R u71 Z1156 71),Z1952,Z2768⟩,⟨Z609,(R u27 Z1383 27),(R Z2164 u122 122),(R u57 Z2926 57)⟩,⟨(R u1 Z795 1),Z1534,(R u48 Z2342 48),Z3328⟩,⟨(R (R Z973 u52 52) u148 148),(R u100 Z1730 100),(R Z2537 u117 117),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4031,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1035,(R u100 Z1826 100),(R Z2592 u122 122)⟩,⟨⟨(R u27 Z477 27),(R (R Z4153 u53 53) u117 117),(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1223 57),Z2005,Z2813⟩,⟨(R u6 Z647 6),Z1434,(R Z2221 u123 123),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z854,(R u96 Z1620 96),(R u48 Z2385 48),Z3424⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4054,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),(R u100 Z1849 100),(R Z2645 u123 123)⟩,⟨(R (R Z551 u44 44) u140 140),Z1275,(R u57 Z2078 57),(R Z2854 u117 117)⟩,⟨(R u7 Z691 7),(R Z1480 u125 125),(R (R Z2299 u61 61) u173 173),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨Z889,(R u96 Z1639 96),Z2422,Z3524⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4088,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),(R u6 Z1924 6),Z2688⟩,⟨Z574,(R Z1321 u122 122),Z2126,Z2893⟩,⟨(R u71 Z729 71),Z1513,(R Z2328 u125 125),(R u96 Z3299 96)⟩,⟨Z925,Z1687,Z2488,Z3661⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4129,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1184 u8 8) u32 32),(R u7 Z1968 7),(R Z2777 u53 53)⟩,⟨Z616,Z1390,(R Z2169 u122 122),(R u121 Z2942 121)⟩,⟨(R u1 Z808 1),Z1549,Z2348,Z3373⟩,⟨Z979,(R Z1744 u66 66),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4038,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1055 u69 69) u117 117),(R u100 Z1830 100),Z2610⟩,⟨⟨(R u27 Z493 27),Z4157,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2034 u8 8) u36 36),Z2824⟩,⟨(R u70 Z661 70),(R (R Z1454 u61 61) u157 157),Z2253,Z3198⟩,⟨Z863,(R u96 Z1624 96),(R u48 Z2389 48),Z3446⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4059,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),Z1879,(R u100 Z2676 100)⟩,⟨Z555,(R (R Z1293 u58 58) u154 154),Z2086,Z2859⟩,⟨(R u7 Z700 7),Z1488,Z2303,Z3247⟩,⟨(R Z896 u66 66),(R u1 Z1649 1),(R Z2429 u112 112),Z3598⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4116,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1142 71),(R u70 Z1940 70),(R u100 Z2692 100)⟩,⟨Z578,(R (R (R u27 Z1344 27) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2903⟩,⟨Z739,(R u96 Z1518 96),(R u48 Z2332 48),(R u96 Z3308 96)⟩,⟨(R (R Z945 u67 67) u91 91),Z1710,(R u57 Z2502 57),Z3696⟩⟩,⟨⟨⟨Z453,Z4134,Z453,Z453⟩,(R u96 Z1191 96),(R u7 Z1977 7),Z2793⟩,⟨Z625,(R u96 Z1413 96),Z2185,Z3052⟩,⟨(R u65 Z826 65),(R u96 Z1562 96),Z2363,Z3380⟩,⟨Z990,(R (R Z1768 u3 3) u36 36),Z2568,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4023,(R u1 Z17 1),(R u1 Z17 1)⟩,Z999,(R u100 Z1777 100),Z2579⟩,⟨⟨Z463,Z4139,Z463,Z463⟩,(R u96 Z1200 96),(R u71 Z1994 71),(R Z2801 u117 117)⟩,⟨(R Z632 u69 69),(R u96 Z1418 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u65 Z835 65),Z1575,(R Z2377 u112 112),Z3388⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4044,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1067 6),(R u100 Z1836 100),Z2624⟩,⟨⟨Z513,Z4162,Z513,Z513⟩,(R u121 Z1251 121),(R (R Z2061 u72 72) u112 112),Z2838⟩,⟨(R u70 Z673 70),Z1465,(R u100 Z2264 100),(R (R Z3209 u122 122) u125 125)⟩,⟨Z875,(R u96 Z1629 96),Z2396,Z3491⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4080,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1105,(R (R Z1902 u69 69) u117 117),(R u100 Z2681 100)⟩,⟨Z561,Z1301,(R u121 Z2102 121),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u71 Z714 71),(R Z1502 u32 32),Z2315,(R Z3261 u125 125)⟩,⟨(R u27 Z903 27),(R u65 Z1670 65),(R u48 Z2437 48),Z3633⟩⟩,⟨⟨⟨Z428,Z4121,Z428,Z428⟩,(R u71 Z1152 71),(R u70 Z1949 70),Z2765⟩,⟨(R Z601 u5 5),(R u27 Z1377 27),Z2156,Z2909⟩,⟨(R u96 Z777 96),Z1525,Z2339,Z3320⟩,⟨Z952,(R u100 Z1722 100),(R u121 Z2523 121),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4028,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,Z1786,(R Z2588 u122 122)⟩,⟨⟨(R Z472 u66 66),Z4150,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1212 u72 72),(R u71 Z2002 71),Z2806⟩,⟨(R u6 Z641 6),(R Z1425 u91 91),(R Z2217 u123 123),(R Z3104 u122 122)⟩,⟨Z847,(R u96 Z1616 96),Z2382,Z3415⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4049,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1074 6),(R u100 Z1846 100),(R Z2641 u123 123)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4166,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R Z1263 u91 91),(R u57 Z2072 57),Z2849⟩,⟨(R u70 Z679 70),(R Z1477 u125 125),Z2276,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z882,(R u96 Z1636 96),Z2419,Z3517⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4085 u53 53) u117 117),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1120 7),(R u6 Z1920 6),(R u100 Z2685 100)⟩,⟨Z566,(R Z1318 u122 122),(R u121 Z2109 121),Z2889⟩,⟨(R u71 Z723 71),(R u96 Z1510 96),(R Z2325 u125 125),(R u96 Z3294 96)⟩,⟨(R u27 Z913 27),(R u65 Z1681 65),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨Z437,Z4126,Z437,Z437⟩,Z1158,Z1958,Z2770⟩,⟨Z610,(R u27 Z1384 27),(R Z2166 u122 122),(R u57 Z2927 57)⟩,⟨(R u1 Z798 1),(R u27 Z1545 27),(R u48 Z2343 48),Z3351⟩,⟨(R (R Z976 u52 52) u148 148),(R u100 Z1731 100),Z2541,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4032,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1041,(R u100 Z1827 100),(R Z2593 u122 122)⟩,⟨⟨(R u27 Z480 27),Z4154,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1225 57),Z2011,Z2814⟩,⟨(R u6 Z650 6),(R (R Z1450 u61 61) u157 157),(R Z2222 u123 123),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z856,(R u96 Z1621 96),(R u48 Z2386 48),Z3425⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4056,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),(R u100 Z1850 100),(R Z2646 u123 123)⟩,⟨(R (R Z552 u44 44) u140 140),Z1286,(R u57 Z2080 57),(R Z2855 u117 117)⟩,⟨(R u7 Z694 7),Z1481,(R (R Z2300 u61 61) u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z892 u66 66),Z1640,Z2424,Z3545⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4089,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1129 7),(R u6 Z1925 6),(R u100 Z2689 100)⟩,⟨Z575,(R u27 Z1333 27),Z2135,Z2896⟩,⟨(R u71 Z730 71),Z1514,Z2329,Z3301⟩,⟨Z928,Z1693,(R u57 Z2490 57),Z3663⟩⟩,⟨⟨⟨Z448,Z4130,Z448,Z448⟩,(R (R Z1187 u8 8) u32 32),(R u7 Z1973 7),Z2790⟩,⟨Z618,Z1391,Z2170,(R u121 Z2943 121)⟩,⟨(R u1 Z811 1),Z1550,Z2360,Z3375⟩,⟨Z980,Z1746,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4039,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1056 u69 69) u117 117),(R u100 Z1831 100),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z496 u3 3),(R (R Z4158 u53 53) u117 117),(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 (R u27 Z1232 27) 57),(R u100 Z2038 100),(R Z2829 u53 53)⟩,⟨(R u70 Z664 70),Z1455,(R u100 Z2257 100),Z3204⟩,⟨(R Z866 u2 2),(R u96 Z1625 96),(R u48 Z2390 48),Z3469⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4060,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1099 70),Z1880,Z2677⟩,⟨Z556,(R (R Z1294 u58 58) u154 154),(R u121 Z2093 121),Z2862⟩,⟨(R u7 Z701 7),Z1490,Z2306,Z3257⟩,⟨(R Z897 u66 66),(R u1 Z1650 1),(R Z2430 u112 112),Z3601⟩⟩,⟨⟨⟨Z417,Z4117,Z417,Z417⟩,(R u71 Z1144 71),(R u70 Z1941 70),(R u100 Z2693 100)⟩,⟨Z579,(R (R (R u27 Z1345 27) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2904⟩,⟨(R u48 Z746 48),(R u96 Z1519 96),(R u48 Z2333 48),(R Z3311 u112 112)⟩,⟨(R (R Z948 u67 67) u91 91),(R (R Z1715 u2 2) u36 36),(R u57 Z2503 57),Z3701⟩⟩,⟨⟨⟨Z454,(R (R Z4135 u53 53) u117 117),Z454,Z454⟩,Z1193,(R u7 Z1978 7),Z2794⟩,⟨(R Z627 u69 69),(R u96 Z1414 96),Z2188,Z3095⟩,⟨(R u65 Z828 65),(R u96 Z1563 96),Z2365,Z3382⟩,⟨Z991,(R (R Z1769 u3 3) u36 36),Z2570,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4025,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1001,(R u100 Z1778 100),Z2580⟩,⟨⟨Z466,Z4147,Z466,Z466⟩,Z1202,(R u71 Z1997 71),(R Z2802 u117 117)⟩,⟨Z633,(R u96 Z1419 96),Z2201,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u65 Z837 65),Z1576,(R Z2378 u112 112),Z3390⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4045,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1069 6),(R u100 Z1837 100),Z2627⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4163,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u121 Z1252 121),Z2064,Z2839⟩,⟨(R u70 Z674 70),Z1466,Z2265,(R Z3210 u122 122)⟩,⟨Z876,(R u96 Z1633 96),Z2398,Z3495⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4081,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1110,Z1905,Z2682⟩,⟨Z563,Z1303,(R u121 Z2104 121),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u71 Z717 71),(R Z1505 u32 32),Z2317,(R (R Z3263 u123 123) u125 125)⟩,⟨Z905,(R u65 Z1673 65),(R u48 Z2439 48),Z3635⟩⟩,⟨⟨⟨Z431,Z4122,Z431,Z431⟩,(R u71 Z1153 71),(R u70 Z1950 70),Z2766⟩,⟨(R Z602 u5 5),(R u27 Z1378 27),Z2158,Z2910⟩,⟨(R (R Z787 u72 72) u112 112),Z1526,(R u48 Z2340 48),Z3321⟩,⟨Z963,Z1725,(R u121 Z2528 121),Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4029,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1027 u5 5) u53 53),Z1789,(R Z2589 u122 122)⟩,⟨⟨(R Z473 u66 66),Z4151,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1216,(R u71 Z2003 71),Z2811⟩,⟨(R u6 Z642 6),Z1428,(R Z2219 u123 123),Z3158⟩,⟨Z849,(R u96 Z1617 96),(R u48 Z2383 48),Z3417⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4052,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1076 6),(R u100 Z1847 100),(R Z2642 u123 123)⟩,⟨⟨Z527,Z4167,Z527,Z527⟩,Z1269,(R u57 Z2074 57),Z2850⟩,⟨Z682,(R Z1478 u125 125),Z2283,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z884,(R u96 Z1637 96),Z2420,Z3519⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4086,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1124 7),(R u6 Z1921 6),Z2686⟩,⟨Z567,(R Z1319 u122 122),Z2117,Z2890⟩,⟨(R u71 Z726 71),(R u96 Z1511 96),(R Z2326 u125 125),Z3295⟩,⟨(R u27 Z916 27),(R u65 Z1682 65),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨Z440,(R (R Z4127 u53 53) u117 117),Z440,Z440⟩,Z1163,(R u7 Z1965 7),Z2771⟩,⟨Z612,(R u27 Z1385 27),(R Z2167 u122 122),(R u57 Z2928 57)⟩,⟨(R u1 Z802 1),(R u27 Z1546 27),(R u48 Z2345 48),Z3359⟩,⟨(R (R Z977 u52 52) u148 148),(R u100 Z1733 100),Z2547,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4034,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1053 u69 69) u117 117),(R u100 Z1828 100),Z2594⟩,⟨⟨(R u27 Z484 27),Z4155,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 Z1226 57),(R u48 Z2019 48),Z2815⟩,⟨(R u6 Z651 6),(R (R Z1451 u61 61) u157 157),(R u100 Z2251 100),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z858,(R u96 Z1622 96),(R u48 Z2387 48),Z3441⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4057,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1091 70),(R u100 Z1851 100),Z2674⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1291 u58 58) u154 154),(R u57 Z2081 57),(R Z2856 u117 117)⟩,⟨(R u7 Z695 7),Z1486,(R (R Z2301 u61 61) u173 173),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R Z894 u66 66),(R u1 Z1644 1),Z2425,Z3546⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4113,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1130 7),(R u70 Z1935 70),(R u100 Z2690 100)⟩,⟨Z576,(R u27 Z1334 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2898⟩,⟨(R u71 Z732 71),Z1516,(R u48 Z2330 48),(R u96 Z3303 96)⟩,⟨Z931,Z1698,(R u57 Z2496 57),Z3670⟩⟩,⟨⟨⟨Z450,Z4131,Z450,Z450⟩,(R (R Z1189 u8 8) u32 32),(R u7 Z1974 7),Z2791⟩,⟨Z619,Z1395,Z2181,(R u121 Z2944 121)⟩,⟨(R u65 Z821 65),(R u27 Z1552 27),Z2361,Z3376⟩,⟨Z981,Z1760,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4041,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1057,(R u100 Z1832 100),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z501,(R (R Z4159 u53 53) u117 117),Z501,Z501⟩,(R u57 Z1234 57),Z2040,(R Z2830 u53 53)⟩,⟨(R u70 Z667 70),Z1457,(R u100 Z2258 100),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z868 u2 2),(R u96 Z1626 96),(R u48 Z2392 48),Z3470⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4061,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1100 70),Z1883,Z2678⟩,⟨Z557,(R (R Z1295 u58 58) u154 154),(R u121 Z2096 121),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u7 Z703 7),Z1491,Z2307,(R (R Z3258 u123 123) u125 125)⟩,⟨Z898,(R u1 Z1653 1),(R Z2431 u112 112),Z3602⟩⟩,⟨⟨⟨Z421,(R (R Z4118 u53 53) u117 117),Z421,Z421⟩,(R u71 Z1146 71),(R u70 Z1944 70),Z2695⟩,⟨Z580,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2147,Z2906⟩,⟨(R u48 Z752 48),(R u96 Z1520 96),Z2335,Z3317⟩,⟨(R (R Z949 u67 67) u91 91),(R (R Z1716 u2 2) u36 36),(R Z2511 u53 53),Z3703⟩⟩,⟨⟨⟨Z457,Z4136,Z457,Z457⟩,(R u96 Z1194 96),(R u71 Z1988 71),Z2796⟩,⟨(R Z628 u69 69),Z1415,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3096⟩,⟨(R u65 Z830 65),(R u96 Z1564 96),Z2372,Z3384⟩,⟨Z992,(R u100 Z1773 100),Z2571,Z4018⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438883 ok2438883)
