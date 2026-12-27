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
private def s2471332 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (lf 12550774955) (lf 1044953874766020744) (lf 136904835916005)) (node (node (lf 1812127763) (lf 17046839422) (lf 1812127763) (lf 1812127763)) (lf 483379) (lf 5704933443) (lf 69826438291503)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (lf 33539064487963) (lf 51133398278171) (lf 8389492828)) (node (lf 10805829785) (lf 17248542897) (lf 69825364418591) (lf 3195157))) (node (node (node (lf 11342651529) (lf 14362001413) (lf 11342651529) (lf 11342651529)) (lf 11611234469) (lf 6241755205) (lf 136905372803241)) (node (node (lf 83417800140907063963435012) (lf 117659019165736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 252230719546621972) (lf 51132995510293) (lf 17114718415)) (node (lf 1946378261) (lf 33539064504365) (lf 990912328639266970) (lf 8523726942)) (node (lf 10773348923201055662084) (lf 4765294659) (lf 6376005665) (lf 3227941))) (node (node (node (lf 1679533) (lf 14630469639) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 5436465223) (lf 62129722662957)) (node (node (lf 5838659603) (lf 138550545711156) (lf 5838659603) (lf 5838659603)) (lf 4228276247) (lf 990909030104334484) (lf 132507192107217)) (node (lf 12684861589) (lf 103916399665309) (lf 8389369885) (lf 17249067257)) (node (lf 6912598055) (lf 15369609413) (lf 59930162274341) (lf 3211583))) (node (node (node (lf 1695903) (lf 14228267092) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 14966972615) (lf 16980484269)) (node (node (lf 252219172996694024) (lf 136353669906516) (lf 252219172996694024) (lf 252219172996694024)) (lf 66524279119913) (lf 999917878962176150) (lf 811059)) (node (lf 10805829783) (lf 69823216705583) (lf 1826911) (lf 3178761)) (node (lf 128105521160359) (lf 14564253893) (lf 61029808365639) (lf 3244363)))) (node (node (node (node (lf 1161964988953313284) (lf 3342703) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 1532075) (lf 120410416455883) (lf 16175145191)) (node (node (lf 5570256915) (lf 116558433779736) (lf 5570256915) (lf 5570256915)) (lf 1482931) (lf 5839151123) (lf 16175194343)) (node (node (lf 50031738707987) (lf 139653278580836) (lf 50031738707987) (lf 50031738707987)) (lf 279256166205636634) (lf 414381199000682522) (lf 141304224653533)) (node (lf 1400997) (lf 17248526521) (lf 122610245099679) (lf 3227927))) (node (node (node (lf 630801) (lf 16107044869) (lf 630801) (lf 630801)) (lf 12685025453) (lf 13758980293) (lf 16040960203)) (node (node (lf 117110136316053) (lf 131952670539816) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447589) (lf 414377900465750036) (lf 9372026984762097385646)) (node (lf 4093911069) (lf 68723570860061) (lf 6241869901) (lf 141304358887647)) (node (lf 12148121765) (lf 5033746499) (lf 6308986912) (lf 3309863))) (node (node (node (lf 647185) (lf 16643981319) (lf 647185) (lf 647185)) (lf 11879702699) (lf 6375989323) (lf 68726792429613)) (node (node (lf 10604445847) (lf 119859250413626) (lf 10604445847) (lf 10604445847)) (lf 34088618967062) (lf 52232641470487) (lf 141303419363505)) (node (lf 1302559) (lf 12685058221) (lf 121510733455565) (lf 17249050865)) (node (lf 127005338443943) (lf 1630279) (lf 59380406452260) (lf 3350935))) (node (node (node (lf 139273) (lf 14630920282) (lf 139273) (lf 139273)) (lf 132503030849709) (lf 1712209) (lf 139104396091597)) (node (node (lf 101715094462613) (lf 125358687682646) (lf 101715094462613) (lf 101715094462613)) (lf 12416622745) (lf 14564384981) (lf 1720498)) (node (lf 12819095707) (lf 11732696719070832476190) (lf 6376087583) (lf 3195149)) (node (lf 128105521160329) (lf 15637995657) (lf 60480052543558) (lf 3342673)))) (node (node (node (node (lf 565253) (lf 57349) (lf 565253) (lf 565253)) (lf 7315234859) (lf 119860593524939) (lf 15638257833)) (node (node (lf 46730922074131) (lf 126454038577176) (lf 46730922074131) (lf 46730922074131)) (lf 33538661834773) (lf 14430150867) (lf 140203907735783)) (node (node (lf 120407194837147) (lf 139653412798566) (lf 120407194837147) (lf 120407194837147)) (lf 105015911276715) (lf 121510733439179) (lf 140754468831452)) (node (lf 1466539) (lf 17248493745) (lf 140202699579551) (lf 3244315))) (node (node (node (lf 630813) (lf 139271) (lf 630813) (lf 630813)) (lf 15906349229) (lf 14832771277) (lf 15973843146)) (node (node (lf 116560313417877) (lf 102266661453876) (lf 116560313417877) (lf 116560313417877)) (lf 846777897163571364) (lf 117112149942421) (lf 62129856716849)) (node (lf 6241624093) (lf 11658900734477227950124) (lf 68725718605909) (lf 140754603065534)) (node (lf 125905692598437) (lf 1613893) (lf 6913040483) (lf 3260715))) (node (node (node (lf 385055) (lf 10201735192) (lf 385055) (lf 385055)) (lf 12819226795) (lf 7449862223) (lf 16175177957)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 51682885648406) (lf 141303419314353)) (node (lf 6375612447) (lf 16980091037) (lf 139103053766813) (lf 3187075)) (node (lf 26940786663461) (lf 56630687948871) (lf 130307497435301) (lf 3293509))) (node (node (node (lf 1187977) (lf 15436226662) (lf 1187977) (lf 1187977)) (lf 132503030833321) (lf 12396716465226540220432) (lf 9298240007367613317292)) (node (node (lf 88520954912905) (lf 138552827412566) (lf 88520954912905) (lf 88520954912905)) (lf 136901614280857) (lf 14564384921) (lf 140754200363224)) (node (lf 14966841503) (lf 17114325167) (lf 8523604047) (lf 3326221)) (node (lf 8560118005452542083208) (lf 14564237449) (lf 131407277777063) (lf 3162463)))) (node (node (node (node (lf 581639) (lf 11274616837) (lf 581639) (lf 581639)) (lf 4094009381) (lf 7315497035) (lf 16712016101)) (node (node (lf 29139004497941) (lf 139648178307096) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 1744981) (lf 140203907735727)) (node (node (lf 119857371906203) (lf 138555109113976) (lf 119857371906203) (lf 119857371906203)) (lf 855787295844155546) (lf 120410684874907) (lf 139104060407996)) (node (lf 55528357437477) (lf 1153025970829459616) (lf 1144036915530023070) (lf 3244321))) (node (node (node (lf 1417361) (lf 12080021511) (lf 1417361) (lf 1417361)) (lf 4228259887) (lf 15906611405) (lf 15973564586)) (node (node (lf 2080579607) (lf 125356405981236) (lf 2080579607) (lf 2080579607)) (lf 846777897163456660) (lf 990910679573217476) (lf 508967238280806448)) (node (lf 14832345243) (lf 12685107373) (lf 6241820749) (lf 141304359002361)) (node (lf 1368103) (lf 55531042086981) (lf 1876069) (lf 3309873))) (node (node (node (lf 1302673) (lf 12080783412) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 16040730831) (lf 16980484325)) (node (node (lf 18143619751945) (lf 119860995244116) (lf 18143619751945) (lf 18143619751945)) (lf 3825541145) (lf 119311441748119) (lf 9445818464107209818288)) (node (lf 4228112407) (lf 1564735) (lf 995415378645057692) (lf 3260675)) (node (lf 252224121671548936) (lf 15503843527) (lf 127558718357668) (lf 3227975))) (node (node (node (lf 1543675923) (lf 16644186232) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 1080978823360118928) (lf 62129856897071)) (node (node (lf 7969822190145161576596) (lf 131956025983066) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614182553) (lf 136903762026649) (lf 1153058409375531192)) (node (lf 2214846489) (lf 1144019321196232862) (lf 52232909938719) (lf 3260687)) (node (lf 163830319906859) (lf 1044953874766020804) (lf 127558852591782) (lf 3228003))))) (node (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (lf 12550791339) (lf 1044953874766004360) (lf 15638257893)) (node (node (lf 3422740499) (lf 92369177608216) (lf 3422740499) (lf 3422740499)) (lf 417811) (lf 5704933395) (lf 13503521126143398363182)) (node (node (lf 32437539397651) (lf 131956697071716) (lf 32437539397651) (lf 32437539397651)) (lf 33539064422427) (lf 423388948615282762) (lf 8389492796)) (node (lf 10805813401) (lf 17248542881) (lf 105785658223678075989245982) (lf 3227925))) (node (node (node (lf 92369178460297) (lf 14630469637) (lf 92369178460297) (lf 92369178460297)) (lf 12684992683) (lf 7315497029) (lf 16175145129)) (node (node (lf 83418980732527781374738436) (lf 119858042454056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 270245118056103956) (lf 50583239802948) (lf 17114718383)) (node (lf 4093878299) (lf 33539064504349) (lf 999919527894007962) (lf 8523726910)) (node (lf 11611218085) (lf 5033730115) (lf 6241787937) (lf 3309861))) (node (node (node (lf 112161730035856) (lf 15301640199) (lf 112161730035856) (lf 112161730035856)) (lf 4228243495) (lf 6376005711) (lf 68727060930637)) (node (node (lf 5838725143) (lf 139650057355316) (lf 5838725143) (lf 5838725143)) (lf 3422871575) (lf 990910679573102740) (lf 132507192107185)) (node (lf 14832345237) (lf 139100906021045) (lf 68725718556749) (lf 17249067249)) (node (lf 10847144907794660253702) (lf 15369674949) (lf 59380406698052) (lf 3244351))) (node (node (node (lf 1695919) (lf 14362001425) (lf 1695919) (lf 1695919)) (lf 11215841098488869093392) (lf 16040714439) (lf 139104396091621)) (node (node (lf 252219172996677640) (lf 138552693194836) (lf 252219172996677640) (lf 252219172996677640)) (lf 66524279119897) (lf 972895731106496662) (lf 679987)) (node (lf 12819112095) (lf 69823216705567) (lf 6376087639) (lf 3211529)) (node (lf 128104984289445) (lf 15637995717) (lf 61029808365607) (lf 3260747)))) (node (node (node (node (lf 73733) (lf 3252619) (lf 73733) (lf 73733)) (lf 1417261) (lf 13893214411) (lf 132506789404841)) (node (node (lf 3025491222364862709779) (lf 117657945423896) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1532083) (lf 6107586627) (lf 17114734831)) (node (node (lf 10404224882845128286226) (lf 131956831289446) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 279256166205571098) (lf 423388398255423514) (lf 141304224653501)) (node (lf 1466533) (lf 12685025441) (lf 140202699612367) (lf 3277079))) (node (node (node (lf 237573) (lf 16643981317) (lf 237573) (lf 237573)) (lf 15906250925) (lf 14832738507) (lf 16040960171)) (node (node (lf 117110136348821) (lf 136350717116456) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447573) (lf 50583239688212) (lf 1974385)) (node (lf 6241394717) (lf 68723570810925) (lf 8389369947) (lf 141304358756543)) (node (lf 15369347237) (lf 5570617411) (lf 51683221176352) (lf 3162411))) (node (node (node (lf 253959) (lf 16912449543) (lf 253959) (lf 253959)) (lf 12819243183) (lf 7449731147) (lf 13429734148748914294828)) (node (node (lf 14362542231) (lf 125356808634426) (lf 14362542231) (lf 14362542231)) (lf 30789681332246) (lf 47834326425623) (lf 141303419347177)) (node (lf 2214846491) (lf 12685058205) (lf 139103053766869) (lf 17249018097)) (node (lf 15503581351) (lf 47834057990211) (lf 130307766132933) (lf 3178821))) (node (node (node (lf 270353) (lf 15301640209) (lf 270353) (lf 270353)) (lf 11879702697) (lf 5436465229) (lf 139104396091565)) (node (node (lf 119307280507029) (lf 126458199326806) (lf 119307280507029) (lf 119307280507029)) (lf 16711622837) (lf 136903762043093) (lf 2039929)) (node (lf 14966579355) (lf 12819325103) (lf 6376054863) (lf 3244301)) (node (lf 6789194545579406164104) (lf 14564335813) (lf 60480052543526) (lf 3277139)))) (node (node (node (node (lf 73735) (lf 139269) (lf 73735) (lf 73735)) (lf 3288703013) (lf 1679437) (lf 136905372803301)) (node (node (lf 29139004465171) (lf 131951596797976) (lf 29139004465171) (lf 29139004465171)) (lf 29140480991253) (lf 14698586323) (lf 132507192058063)) (node (node (lf 120409073885339) (lf 136355548954736) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 121510733439131) (lf 140754468831420)) (node (lf 97867944738980) (lf 17248428193) (lf 1144036915530088654) (lf 3277083))) (node (node (node (lf 630829) (lf 1187847) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 15906513101) (lf 15973843114)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 121510599237781) (lf 62129722499121)) (node (lf 10805813403) (lf 11658900734477227950108) (lf 51133398294557) (lf 140754602934462)) (node (lf 125906229469349) (lf 46734412128323) (lf 6778806339) (lf 3309867))) (node (node (node (lf 647199) (lf 11274616849) (lf 647199) (lf 647199)) (lf 16040452267) (lf 14027448523) (lf 16980517101)) (node (node (lf 18143619768341) (lf 138550948364346) (lf 18143619768341) (lf 18143619768341)) (lf 3825639465) (lf 47834259308566) (lf 9445818464107210014928)) (node (lf 2080595991) (lf 139100905971885) (lf 139103053717709) (lf 3195139)) (node (lf 2066251531580122365960) (lf 12027664488512300269574) (lf 129757943210180) (lf 3342661))) (node (node (node (lf 1319057) (lf 16107044881) (lf 1319057) (lf 1319057)) (lf 16174686381) (lf 14027448525) (lf 1957999)) (node (node (lf 101715631349909) (lf 139652339056726) (lf 101715631349909) (lf 101715631349909)) (lf 12416524441) (lf 136903762043033) (lf 140754200363192)) (node (lf 8191210140627843104918) (lf 17114325151) (lf 8523603999) (lf 3162383)) (node (lf 8560118009301034123400) (lf 15637979273) (lf 130857454854342) (lf 3318163)))) (node (node (node (node (lf 1122313) (lf 12080021509) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 5436448837) (lf 136904835899561)) (node (node (lf 46731190542357) (lf 98967321215016) (lf 46731190542357) (lf 46731190542357)) (lf 2213861519564692815892) (lf 51132995625029) (lf 17114718439)) (node (node (lf 119859250954395) (lf 139654620758136) (lf 119859250954395) (lf 119859250954395)) (lf 846779546229620890) (lf 999920078253867210) (lf 1153060608667254972)) (node (lf 55528894308389) (lf 1153025970829394080) (lf 1144036915261587614) (lf 3277089))) (node (node (node (lf 1679505) (lf 12482723847) (lf 1679505) (lf 1679505)) (lf 7449485359) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 4228325415) (lf 8117540287063797563540) (lf 62129789599792)) (node (lf 10805813397) (lf 12685107357) (lf 8389369941) (lf 141304359002353)) (node (lf 3154452519) (lf 11953868503918561476612) (lf 59930162520133) (lf 3178813))) (node (node (node (lf 1433745) (lf 12482723857) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 13893198023) (lf 15906676941)) (node (node (lf 31338296188949) (lf 125358553464916) (lf 31338296188949) (lf 31338296188949)) (lf 8120639529) (lf 122609976631495) (lf 9445818464106941382832)) (node (lf 6375596055) (lf 4228341807) (lf 1135028616763703452) (lf 3285391)) (node (lf 252227970163589128) (lf 15503909063) (lf 129757741613220) (lf 3342663))) (node (node (node (lf 1812111379) (lf 16912449553) (lf 1812111379) (lf 1812111379)) (lf 434227) (lf 1728595) (lf 69826572574799)) (node (node (lf 7969822186296669536392) (lf 136354072559706) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116994424494424216) (lf 16711884953) (lf 1153058409375531192)) (node (lf 2214830105) (lf 12819341497) (lf 69825364451407) (lf 3293455)) (node (lf 11745468587) (lf 972891882010476680) (lf 1071984270166769830) (lf 3309923))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (lf 1433771) (lf 1663051) (lf 128108608659625)) (node (node (lf 5570224147) (lf 98966247473176) (lf 5570224147) (lf 5570224147)) (lf 3959840787) (lf 6107619411) (lf 13503584177088541343790)) (node (node (lf 50031738724379) (lf 136354743648356) (lf 50031738724379) (lf 50031738724379)) (lf 34638576115739) (lf 423388948615282714) (lf 8389361724)) (node (lf 725166411895472272) (lf 12685090993) (lf 122610245099727) (lf 3277077))) (node (node (node (lf 237585) (lf 15301640197) (lf 237585) (lf 237585)) (lf 15906218155) (lf 7315628109) (lf 16712016041)) (node (node (lf 99516339658901) (lf 125355600674856) (lf 99516339658901) (lf 99516339658901)) (lf 270246767524872212) (lf 50583239802900) (lf 140203773452495)) (node (lf 6241361947) (lf 68723570860085) (lf 1810525) (lf 8523595838)) (node (lf 12148088997) (lf 5570601027) (lf 6308986960) (lf 3211559))) (node (node (node (lf 253969) (lf 15435874311) (lf 253969) (lf 253969)) (lf 7449468967) (lf 7449747535) (lf 68727060930605)) (node (node (lf 84023517438318590189256710) (lf 116560715481146) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228177943) (lf 1761367) (lf 141303419363561)) (node (lf 14832607389) (lf 139100906021037) (lf 68725718556701) (lf 141304224751857)) (node (lf 11745435815) (lf 125908377247941) (lf 59380406698020) (lf 3277119))) (node (node (node (lf 113261375897744) (lf 14362484822) (lf 113261375897744) (lf 113261375897744)) (lf 11216124826914795126800) (lf 16040845519) (lf 132507057823949)) (node (node (lf 88520954929301) (lf 139652204838996) (lf 88520954929301) (lf 88520954929301)) (lf 66524279021593) (lf 999917878962077846) (lf 6577340466)) (node (lf 14966595743) (lf 8523341871) (lf 6376087631) (lf 3227913)) (node (lf 128105521225897) (lf 15638077639) (lf 56631493189671) (lf 3342667)))) (node (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (lf 3020251173) (lf 14698520779) (lf 16712016103)) (node (node (lf 1220629) (lf 119856968712216) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 6107586579) (lf 16175194319)) (node (node (lf 10404368998033204142098) (lf 136354877866086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270248416591036442) (lf 122610379350227) (lf 141304224522429)) (node (lf 1400999) (lf 17248526513) (lf 140202699612319) (lf 3162395))) (node (node (node (lf 368645) (lf 16912449541) (lf 368645) (lf 368645)) (lf 12684992677) (lf 15906480331) (lf 15906463915)) (node (node (lf 98966516727957) (lf 138549740404776) (lf 98966516727957) (lf 98966516727957)) (lf 101716973625493) (lf 119311307530389) (lf 62129856946257)) (node (lf 4093878293) (lf 68723570810909) (lf 6241869853) (lf 140203773386943)) (node (lf 15369412773) (lf 6644359235) (lf 6308888608) (lf 3195179))) (node (node (node (lf 385031) (lf 17046683655) (lf 385031) (lf 385031)) (lf 16040468655) (lf 6375989319) (lf 13429788193594314162220)) (node (node (lf 117658348617879) (lf 126456320278586) (lf 117658348617879) (lf 117658348617879)) (lf 34088618868758) (lf 52232641372183) (lf 141303419347153)) (node (lf 2214846487) (lf 16980091061) (lf 121510733455517) (lf 1157564759124410608)) (node (lf 126455515512999) (lf 56630151012419) (lf 130307766132901) (lf 3195205))) (node (node (node (lf 401425) (lf 15302008932) (lf 401425) (lf 401425)) (lf 16174686383) (lf 7583965263) (lf 139104127590605)) (node (node (lf 88520954929289) (lf 131955757547606) (lf 88520954929289) (lf 88520954929289)) (lf 101716973658265) (lf 119311441764505) (lf 141303956185305)) (node (lf 12819095703) (lf 12819325087) (lf 8523604055) (lf 3260685)) (node (lf 8560118009301034123428) (lf 15638077637) (lf 56631426072614) (lf 3342675)))) (node (node (node (node (lf 188423) (lf 1187845) (lf 188423) (lf 188423)) (lf 4094042157) (lf 5167996997) (lf 16175145189)) (node (node (lf 46731190509587) (lf 136349643374616) (lf 46731190509587) (lf 46731190509587)) (lf 33538930286629) (lf 14698602707) (lf 132507192058031)) (node (node (lf 120409073901723) (lf 138554572243056) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844221098) (lf 121510733373595) (lf 140754468700348)) (node (lf 1351717) (lf 855787295642878112) (lf 1004422578034032798) (lf 3178785))) (node (node (node (lf 9887797121271134814212) (lf 10200743943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 14832738501) (lf 130857723052202)) (node (node (lf 1677910035) (lf 117659824472116) (lf 1677910035) (lf 1677910035)) (lf 828761849185206420) (lf 119311307415701) (lf 62129789829200)) (node (lf 10537361557) (lf 11658900734477227884572) (lf 68725718605901) (lf 1153061708313116862)) (node (lf 125906229502117) (lf 55530505150531) (lf 6913024067) (lf 3178801))) (node (node (node (lf 647215) (lf 11275477032) (lf 647215) (lf 647215)) (lf 12819226791) (lf 14027448519) (lf 16175177933)) (node (node (lf 18143619768329) (lf 139650460008506) (lf 18143619768329) (lf 18143619768329)) (lf 3825639449) (lf 51682885550102) (lf 9445818464107210014896)) (node (lf 4228112411) (lf 139100905971869) (lf 139103053717661) (lf 3219847)) (node (lf 252227970163589156) (lf 12027736546106338197510) (lf 129757943210148) (lf 3162439))) (node (node (node (lf 1450129) (lf 16107315312) (lf 1450129) (lf 1450129)) (lf 16174686377) (lf 16174948559) (lf 69826572574823)) (node (node (lf 6789122479188201341064) (lf 125358956118106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622825) (lf 16711885013) (lf 140754200232120)) (node (lf 1318945) (lf 140200551866543) (lf 52232909938767) (lf 3211535)) (node (lf 8560118009301034107016) (lf 15638143185) (lf 130857454854310) (lf 3342687)))) (node (node (node (node (lf 9739988966106397196292) (lf 12482723845) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315365933) (lf 6241787981) (lf 15638241449)) (node (node (lf 46732801155093) (lf 102265856147496) (lf 46732801155093) (lf 46732801155093)) (lf 270246767524986916) (lf 51132995624981) (lf 16040911055)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 855786745484361882) (lf 999920078253867162) (lf 2089087)) (node (lf 55528894341157) (lf 1153025970560958624) (lf 6376104017) (lf 3178789))) (node (node (node (lf 1417373) (lf 14227767303) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 1695823) (lf 68727060930661)) (node (node (lf 5838675991) (lf 131953475846196) (lf 5838675991) (lf 5838675991)) (lf 4228325399) (lf 990910679573217428) (lf 62129655382064)) (node (lf 12684894365) (lf 16980091067) (lf 6241820701) (lf 17249067261)) (node (lf 56628003282983) (lf 11953940561512599404548) (lf 59930162520101) (lf 3277117))) (node (node (node (lf 1695889) (lf 12483436602) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 14966972619) (lf 15906676909)) (node (node (lf 252219172996694036) (lf 126458065109076) (lf 252219172996694036) (lf 252219172996694036)) (lf 8120639513) (lf 122609976533143) (lf 9445818463007429755056)) (node (lf 6375858207) (lf 4228341791) (lf 1135028616763637916) (lf 3326211)) (node (lf 252227970163572744) (lf 127008023109831) (lf 1062977070777794724) (lf 3162443))) (node (node (node (lf 3422724115) (lf 16912621692) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 5839167571) (lf 69826572574767)) (node (node (lf 7969822190145161576584) (lf 138553095848026) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 1117012018962530456) (lf 2072701)) (node (lf 10625473221738958618640) (lf 17248542909) (lf 69825364451359) (lf 3326223)) (node (lf 12550774955) (lf 1044949476048404616) (lf 130857387475110) (lf 3309933))))) (node (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (lf 12550791339) (lf 1486230763086635074) (lf 136905372803303)) (node (node (lf 3422773267) (lf 102264782405656) (lf 3422773267) (lf 3422773267)) (lf 12550840499) (lf 5839151171) (lf 13503584176538181550126)) (node (node (lf 50031738740763) (lf 138553766936676) (lf 50031738740763) (lf 50031738740763)) (lf 279256166205636650) (lf 423388948615217178) (lf 68726725247036)) (node (lf 1368229) (lf 12685090977) (lf 140202699612375) (lf 3211543))) (node (node (node (lf 368657) (lf 15435874309) (lf 368657) (lf 368657)) (lf 11879686309) (lf 14027432139) (lf 9150666052579048063144)) (node (node (lf 117108525703317) (lf 126455112319016) (lf 117108525703317) (lf 117108525703317)) (lf 101716973740197) (lf 46734747664404) (lf 140203773452463)) (node (lf 2214830101) (lf 68723570860077) (lf 6241869909) (lf 69826371108926)) (node (lf 15369314469) (lf 6644342851) (lf 51683221176352) (lf 3227943))) (node (node (node (lf 385041) (lf 16107044871) (lf 385041) (lf 385041)) (lf 7449600047) (lf 5302214727) (lf 68726792429645)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 34088618967078) (lf 52232641470535) (lf 132507192074417)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 105181121517887267174711324) (lf 17249050873)) (node (lf 15503532199) (lf 125358554316997) (lf 55531914428452) (lf 3309887))) (node (node (node (lf 1187857) (lf 14630469649) (lf 1187857) (lf 1187857)) (lf 11216124826914660876304) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 84122774184073) (lf 119861129461846) (lf 84122774184073) (lf 84122774184073)) (lf 12416622761) (lf 999917328870719638) (lf 1728691)) (node (lf 10671579287) (lf 8523341855) (lf 8523604059) (lf 3178765)) (node (lf 128104984289417) (lf 15638143175) (lf 61029808136231) (lf 3178833)))) (node (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (lf 4094009387) (lf 14698537163) (lf 136904835915945)) (node (node (lf 29138736029715) (lf 125354526933016) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834789) (lf 102157552558725185994768402) (lf 16175194287)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 279255615845777434) (lf 122610379350219) (lf 139104127525053)) (node (lf 1466535) (lf 17248526497) (lf 140202699579599) (lf 3195163))) (node (node (node (lf 368669) (lf 17046683653) (lf 368669) (lf 368669)) (lf 15906218149) (lf 14027432133) (lf 16040681643)) (node (node (lf 116558702772373) (lf 139649252048936) (lf 116558702772373) (lf 116558702772373)) (lf 103915996881045) (lf 121510330785941) (lf 62129856946225)) (node (lf 6241361941) (lf 11658617006051033448476) (lf 51133398294605) (lf 140754603065566)) (node (lf 99517413531813) (lf 6644392003) (lf 6174670880) (lf 3244331))) (node (node (node (lf 647175) (lf 10200743953) (lf 647175) (lf 647175)) (lf 11745452199) (lf 7449731143) (lf 13429788191944442740780)) (node (node (lf 14362591383) (lf 131953878499386) (lf 14362591383) (lf 14362591383)) (lf 34088216215574) (lf 51682885648454) (lf 141303419347121)) (node (lf 4228128799) (lf 16980091053) (lf 139103053766861) (lf 3162371)) (node (lf 1384489) (lf 56630687883331) (lf 128108474179749) (lf 3227973))) (node (node (node (lf 663569) (lf 15435874321) (lf 663569) (lf 663569)) (lf 11879686313) (lf 7583965261) (lf 139104127590573)) (node (node (lf 119309428007063) (lf 136353804124246) (lf 119309428007063) (lf 119309428007063)) (lf 136901614280873) (lf 16711885015) (lf 136904835801273)) (node (lf 14966579351) (lf 17114325179) (lf 6376054815) (lf 3293453)) (node (lf 8560081976655523119240) (lf 15638143173) (lf 60480052314150) (lf 3178845)))) (node (node (node (node (lf 319495) (lf 10200743941) (lf 319495) (lf 319495)) (lf 7315267629) (lf 6241755211) (lf 132506789388457)) (node (node (lf 46732801122323) (lf 138548666662936) (lf 46732801122323) (lf 46732801122323)) (lf 33538930286613) (lf 119861130461395) (lf 140203907735759)) (node (node (lf 102265185861787) (lf 139654083887216) (lf 102265185861787) (lf 102265185861787)) (lf 855787295844221082) (lf 122610245001371) (lf 1153060608667254972)) (node (lf 29140078370853) (lf 1153025970829459632) (lf 1144036915530088606) (lf 3211553))) (node (node (node (lf 1286289) (lf 11274616839) (lf 1286289) (lf 1286289)) (lf 3288719399) (lf 15906480325) (lf 15839346858)) (node (node (lf 47830433718291) (lf 119858847760436) (lf 47830433718291) (lf 47830433718291)) (lf 846776247694688404) (lf 121510330671253) (lf 62129789829168)) (node (lf 12684861595) (lf 12685107381) (lf 68725718605853) (lf 140203706269886)) (node (lf 1026919682631073957) (lf 55531042021443) (lf 1594330349893869634) (lf 3211569))) (node (node (node (lf 9961593105864873607174) (lf 12080021521) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 14966989007) (lf 16175177901)) (node (node (lf 31338296188951) (lf 117661971955796) (lf 31338296188951) (lf 31338296188951)) (lf 8120639541) (lf 119311441748167) (lf 8892402629997261095088)) (node (lf 6375596059) (lf 9298010295745849426076) (lf 1135028616763703500) (lf 3227907)) (node (lf 216195324652584968) (lf 14430101703) (lf 1062977070777794724) (lf 3211591))) (node (node (node (lf 1712273) (lf 16643981329) (lf 1712273) (lf 1712273)) (lf 8855234388183685070992) (lf 16174948557) (lf 62129856897103)) (node (node (lf 7969714099905612644488) (lf 126458467762266) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622809) (lf 14564368537) (lf 136904768684216)) (node (lf 2214846493) (lf 140200551866527) (lf 69825364451415) (lf 3244303)) (node (lf 1400875) (lf 15638143113) (lf 1071984270166769830) (lf 3195235)))) (node (node (node (node (lf 9740061023700435124228) (lf 14227767301) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686315) (lf 7315529805) (lf 16712081641)) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (lf 270246767524986900) (lf 46734814781461) (lf 16040911023)) (node (lf 2214830107) (lf 1548349) (lf 999920078253801626) (lf 69826438225983)) (node (lf 10773132750418941878276) (lf 1153024871049330848) (lf 6376103969) (lf 3195173))) (node (node (node (lf 1679517) (lf 14362001415) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 5436465227) (lf 62129722662989)) (node (node (lf 47830836371475) (lf 136351522422836) (lf 47830836371475) (lf 47830836371475)) (lf 4228276263) (lf 972894631594852500) (lf 141303419363565)) (node (lf 14832378013) (lf 103916399665325) (lf 8389369933) (lf 141304358969585)) (node (lf 6912548903) (lf 14295867589) (lf 55531981545509) (lf 3309885))) (node (node (node (lf 1433759) (lf 14227767313) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 16040714443) (lf 16980484301)) (node (node (lf 252215324504653832) (lf 131955623329876) (lf 252215324504653832) (lf 252215324504653832)) (lf 31339638497305) (lf 999917878962176198) (lf 811091)) (node (lf 10805829787) (lf 8523341883) (lf 1135028616360984732) (lf 3350935)) (node (lf 97318121824421) (lf 126458200178887) (lf 1892455) (lf 3195211))) (node (node (node (lf 5570207763) (lf 17046683665) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 6107603027) (lf 69826438291535)) (node (node (lf 7969822190145161560200) (lf 139652607492186) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638710399003) (lf 1794139) (lf 68726792364093)) (node (lf 10805829789) (lf 17248542905) (lf 69825364418639) (lf 3178773)) (node (lf 1417387) (lf 1044953874094915720) (lf 132506789404901) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p2471332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb74006800b01c62964392835906be207414389fb84120c524dfc98f10560b7440d80b3102a003400580e302ea27ec41789f9103e1244274899707ae13841ed872b0b0e1644413882300ca276c4df8819063e0b9c135839493f3004400689f880570b743ad882513b6206417381b30056296c40e830914bb0c7c14d4a5b850e0cdc158402b85ba276c40c82790dc20a0401549db837e276a4fdc81b0e3a002c006898f10560b7407181750dfa02cc007874d14b21c941ac82c506be207419b89fb05ce09d41ca4a59802200342b0859f0ace12ac411881f14af125427484e08ebf015c3af877c931f02f44c74a55864a0c22529c4850ac61412528c4ab103d286e413875b1049263e4108a1b131d293e16886f4943713bc16886f70c4a0b6440c498f904213bc4c74a198dc6129a4c7ca1b131e20824e9c9d31045263e378898f1431286e41084ef104202cc008800d0e8e20b450d874b10521d0441789830922138c2b083db148a209a526c5610b59292e1a18718949319940214a47869a1c52522c6750e41290e33f8720800302f40004a418786174a51fc6690db928f63348a1e947719d451cc5b10bd128de2d885ec946b281440f4a338b6219d42f54a318ada1c92517c58f145b1a943974a2b87b617ca2d3c5a7087e101a514c25500c9289e30386f0944b0f242f4400180022082511c5710b5a288622287209433003c005862513f5272e17586f4931f13bc4c740019396000450c82d105b20b7440c89af1055287e3358042943b0bd437b49cb800200440068a1905b20b5416e8819103620ac3a3882d1396286e4fc881e939713ac4e54a19801a002c0714a178c3e1bc250ac3bf0971263e37881b9131e28523c6c80d0f1928564138625037e2062509c72508a21c8a508c31f0e29283e2c78064941b0a1c18b4a0b80ae04343ba878f901e1e3a000c0bd0001282631e8988940f133c227872083a7074c40c42af855e176a502c011001a280e23e84a694031614207852293ff205439e87150e26154c2aa89fd8cde010a4fdc1d9103127e629d84aa93ef1d044f9c60f13af0bd437949af8c4a1bca000c9d70002208206bc5610e41000606b800113b6206405982c1001e00344f989ae93eb154c38849f386b204044f9882f06be27d24f9c35902ea04044f98823138a0bfc4fac933103927ce40a858702e627c64a48736938b0b9c0ba89bf07320d344e249ef89d61bd24ccc011001a26624f6c2eb0de527ae24884e293d313bc37849e7801e00344f2c27b0541278e31289cc93c30dbc49949cb8c4a272a4ebc00101ae275a4efc5670e4927762b084e093af275c40c89db801e002c0ec49d98b12139a4ebc2c704f21b8413d8281103600ae40e82e7066e00ac41281b30561275613a839e800302f400049d38b0e1cca4d7c2a110350b0e1a78042800326bc06b815301660b0c1628000939f18944e749d18e8e1bd24e7c2f5139b13bc37b49cb85de1bda4e4c2e7036607b24cac6750e45000641088190372003c0068001103a2654413875b104a0a8440d89c185ce204e19b83028003208440c81b9001e00340008995104e0c1c150831f10360b9c3ad830310491d6e2d8802a860706cc14dc289056108f6311861d105218f44124001904200b44098811047a0c0c000899a8057004400785c6800308f4016802b00020a6c4e0875a938f161c27349c18aca1c9441789bf8e7a271214dc29b103608f4016802b000226fc4e0875b8eb604324e0c9c1138b20b44e1c52b0e092706007834d0e2618ec32c8989104926fe0dc8995104d26f62d885c68f4f202c3d349af817a26ba4ddc73d0e2126e613e89b7801e003415049b587b6265a4d9c3c3080526c630086f0935f02cc0dc81bf104e265441049ad8cb21c4a4cac011001e00341ed8997103e129c36f85c7132926ae27a86f093530f4426784510bd1269e17589a58e961bca4d1c3db0bf126863bb899f90161f624cdc05713361dd24cec4850aea0f44267499b8eaa1eb40fc499988fe129a4cbc49109d2138a4cac8250c0617e214dc00f001a0a6a3d8c34d073d1d6e3c9875b0f6207e24c9c73d13230d34389498f87b618342fc498d84fa0c9414e498b886a010a4c4c5b10b89261e0a2855d085610e431b49858c86191401a44b5878a12d415b834b0692010a4b8c42b12e1260e24884eb09c1260606982c892ff17642ea84370cce010a4bbc46312ed25f6353846300c925ee104863892f31a2431c497784b201924bac73f0e5d07f6089811503fa080c021840900c925ce216852092e310b4388496f86ee0dd4032496d81860304496496b811a12924b4c1950bb5259e1bb85910e6d259604682a092c70c5c0b8851c92c3255439b495f86da0c5a4aec0bd0591256e0df82c692b302f426849578c561ca438949558b1a162c03249538ea600224a8c097094924f6004819d1279253e2a78042929b0d1c49b494b8c6618e4118842d0085252635186a100c9251e3ba8945806a250e3aa876892831d3c004493f801224f601a874f101a1d9a49dc773101a1f9a49cc75f0fd124de330865f008524d6207858b0a3524ce1438337062d24c61af8722925f0f6c26f492d838224ae00480570ea6203c3ba49298eea015a493c40107fe10bc23c4925838e17e2491c1a50569248605484be923f04d408b80590085) (q (ReplayFast.packedGroup 6 0x1cc1ac839c966712444974b318d161cda597c5250e012cb62f6896d09a52cae05982c8963b18f42e14b0980e601c417884f916112b9e2428958928f11ec374450d95ce143443c8b1d10fa14944a3836f10ba2ca43828859063e0bac395494795ce143443c874100ea01cc1cd831f163a21f429287048a1b251c4328b1d10fa14344288ae70ac2149403a807312b20b7405e86e3090a1c1438082c910d20c7c31d83590a1e2caa395c07500e60e54395839e8a1b2cb4286807300e202a417484f701fd2cb65738525163a21f442c8b2910ba0dbc4a3807500e6017402c85950a1e1c04382863b063e2cae1cd87290c612b5e56b80f696530c943824b2781661342592c61f0db52ace559885c964706fc1654b218c761a2c36c4b1f8c12185443885b110d92c764a3850d00ba01642a5859495f701dc03a8afa955716c45554b1b8c7a1c0258cca4510e12c5e02c80e901912c563548630928f251c573c05d00b22b9c2cc4b138c7618c2588c359063e0e52587c07300e20b4416b82dd10b221442768b09815203fa580c07500e62b541ce4afb8dba260631d8700928f00dc01d85870aba14342b0852500ea01cc5848879128e2bec42882dd0e7a0e7c1ce831f069a0d6442c827b0b52260414f4afb8a1a13a403b807300e203f407f84dd15af12dc1fd4947928e2bec43a85250a1a158403b807109d2100c20083b107860f241ed886d10e216c42f485c3150f1ab42d249478a1a13a4292856115f621d428680370076161c2ae8b0909222b5c42885a50b521cf4236846f02f605e458783c907c60f6c25f808d128e187458082fa928f21c4419881500ea01cc033886d0c4e16c417385ed10b2070413d8a8700ae06744a34b0f80b203244cb4ad795f6143401b803b0b0e157458482d1092201d4039805d161e265c05984110dd209e40c882c90c6e0d643848ad6961f0b4403a807300e213741ed80f710e20234054885904f60a7c18f8b0f0c3a21540df873d07360d641634b0f85e6189a584c73909d61bc4584862510a92c2639c84eb0de22b94584861910d92c2643887390dea2c24581c8590b620b4439c81bf04f62c0a586c27b05392c2e080850496131ce44e54b078c761c4a582c3590e612bde0468af696070b1c2f583590ce61cc2580c50d15ff124457ec2890dd12bee01b803b0b0e157457cc73b15912bde1d884be95e7066c4c4450d807600dc2868af30b0e156257ac65300ee01d43a486dc95e700ec01b855915cf143c5734af18ce61c82573c8810ac22b9a577c07700e22b842004aed8c76170a575c3d31343268402b4ae985161ba2573c7210e4a19cc1af897b10b92b9603b807107b61834277840095c702741504ae18c321894436885515bf16c456ec1bf0bd52b6e13d86e4959f01d403982d10f611d4601d80370abd1436567850d15b62b3c27e80d110c221942b085250512216423e8833102a019c26884cf09462af403c80c30742027c004874f0ea21e540be85a895b72184292828915262162286c50d0dd12b6607e885095af1c3c1cd4ad586b21c92569c31f0e092b461e483fa959f2b3c43285610a4a218403980711596214407b808d15792b3e430856101662194566c47d09a1143601d80370a1a1562565c47d12b12b2603b80750d162b1e32986d8958b19cc36b4ac388fa128a560c6730bd12afe18f8718957b11f42524abb82f216b255cc73b0e252ade2b68720956b11f429d84a495670a041644ab186b20d7c1cd833d10b92abe1d884c0955b18ec38c4aab837e17b2554c481090624fa4a9c833102a019c048809b127d1d4e40787528eab1d541db8952949b19cc3588a4d0e6d2a9e4a38056954b02f42694aa3817a0b2a550c27b05912a7e04c829e940702745014a9d9066205403380b5017224b254dc1b90bd52a6630885f2952f1d9c01a4a9586de0e6a549c4ef09f621944288a9188fa2a3a4a0c75112812a3e04e84a4951b027414f4a01892a2802545c0570d061dec3f988068fbb20343ee4a8988520f1a4fac4930a3919a63a48a89058619a44fa4a898e2a1c4c2aa8a3c950f0a8415182d1063e0e7a161c35105852a16219842f0ba52a0e0e585f89503072c2fa4a7f886a0f1a53dca770cda19bc53d4a7d94ee19ac3348a7b929e010c53cc3510e2929de3888713069e253a53ac16102da0e6a4a7c551129d29ce34b84750db529c61a682b294df0f642f949eb89da27aa536c6090be9287e09f8439143d29ae12b81f294d307140f84a6788f6129a532c63b0ba5298e0dc85fc94c3158c2d44a5f83720b1a52cc35f146129462b085a8949f08b40214a21837217ea4ffc2f10de9276e27d8a4e93a70b4437949c589f61bda4dfc68b12e9000605e80008f8b1de440287c4931f06cc30b85d483a7152c38c40018002263c41582e313cd00ae2218a20800302cc4c7882b103626fc00081d3105e00ac416834d0e2a14944e28011001a296452849c5869a0044006875b104a27fc528402b8016003416e882101c605d44fc881f14b2276c015881906b20b9c1cc831f138a274a52cc821136a209a0e9c81b137e074a4eac2e713a9074e005800d131e20ac16e88210166038c0ba81d314b21c920e9c00f00160d64162835f103a0cdc1cd839904ba0b9c0e947f1901a1fc24dfc98f1056206c41080b3137e20b439e834d105e) (ReplayFast.packedGroup 6 0x12f24b7c06512de16443994aef901a1dca567c4f511f51d9e376887d10da14943b388750c7a1c0443e4ac786de1cda3b3c8710ece220428688018d222cd23ccc60916ad1d9e376887d10da03bc03388150a4a15b438287010b4a16a455b8a310252087431e86470056091c01a86830ece1bbe40688008ddb21b43768513159203bc2a5886108fa131403b80710a4a128c37783b110a213f41fd83c915491bbe43880ef1592152c430847d0a4a128c1db84a50f3215b437788808f3303444198067099e13442d285a90882053409383d50fb2202c3cc817c8ddf2b24286869b0e5e1c24318851116e11bb60778ac90a96218423e886d1066019c40a85250b621bbc25183b70dd91bbe1e48ac90a96144c07784c50a4a1bbc27e85df10c211f403b807300e22b3c440856d094613441d880b307fa129404680f505e62b1c3134acf90f2177c03b807500e601c439e870f094a2be4251808d07620ff431382f3073e0e7407a834d06b202cc5508858937f09f414e470f8e7a2b3a377c86d10c216c423e883300ce205425183b1076e2df4376c9a91659144e37788750a2621c438789bf01de2b24376854b10c211f458088810ada19d426783c915dd2c0639c8b028e1f26fc0778513098a01dc038805d0e1d26fe0778ac90dda152c4308525137e1ce43d88859152213ec4284afb8c8217124dfc51310e21bbc43a88810cea2adc07747518e721cba377c6ed0e8a187c5b046ed8ea221d4077850d0a4a2d8c57d86ef0dda26fc440856d16012bee43e874b15f52dde39f86f096c71d4443a80ef0a261314549c61f16c91d4628988710a1a1d4433a8b6315251d46289887110fa1d445bb8b5310da16c431e8b7f16fa2e0e1d885c296ff144c51c887096fb01dc0388ad096ef13d43a84b638e822202549c6730cea1cbc440470f8c322d8a289c50d16fa2ddc5648b7d15261b9c28885130e1e21745c180ee8e1f082431b870f06352a4e5648b7d0a962dfc30685250dd2218401d83c70512216403b80711526100a5becac901de00dc01d855f09261ba4145885d16fa2e0e52c888096ff183456480ef0a4a2dfc43e854b0cb221845c0c5d308fa2d325bfc03700761bf45a9855e96fb14345b5c69b16d52d4e27a8b5296ef1ce45b44b09869a0ada077c86501de21e4277850d1592219407788791612125427080590e8e1bd417b80c896132c24077887910ca00dc01d84eb0abd2c2643e8525161221645bb828b165221725bdc7410e652de63a086f496ef2b244328b75892a1ba2513c74b144d2c26564875101de21e42868865092a138402c8b0901912dae3a0872e967f1d2c4e54b1f8dc61292077c86501de2c7a599c4e916651b6603b807500e61c04382863b063e1b643398b190e452cae1ac8b2a963f2dac4408ac9092a2cfc58f4b73825216a258fcb6b110221f456484950a4a1c04391863b0ce62dc2563c8810e922ac456340ef90ca2acc43a8b6b11022b2424a850d163e137c27380ef0e922b1e4408ac70e452c7e5648ab310ea12545b98b750ce62bd443883c9163e17a25bac87107922dc43848663158e28e44364b7196e21ba25b9cac9092a1ba4329868916e306443194b6b956621d4345850d156621d459ac7430e5d2ace59a84e915652c661ac839a81df0d6403a807306be217419e839501de2c6259acac9092a2dac374850d15921d44559849509ce02cc02c80c901de09e4145885d0512216416b82c906be2cd439e888096d70f6c5b54b6f80b200dc08b4b6b95921d444308ab3092a14342928871079213c44288b6f0dbe2a3c5b54b6f8bd219cc33a8b6711012db604e84aa96d31a6c3974b498ce618ca559cab310fa2b242928b49092a2da416b8b6b95fa21625b4c0b30e0a0c7c57e8859165209ec42e82c916b70a2c1ac89fa96932b2424a850d09c12ace56484950a1a2acc2704ad786b21c8a559cab3110201d4039805b00b22b5c16882db05ae215442c834d072a0de40d28a5a95af02cc564849516922b5c1644b499592125459fc35f15d2217258cc05901912ace2868ac9092a13840598ab295af09e43744ab38e7a1ccc5678ab2959300dc01d8559167e21a403b807300e22b2443284850ac62cf442884cf09a20f240598ad69593143459f8ac9166621c2564c50d167e14944348b4910da2d6c56488751632220424884df079216c42f4867316cf1cf43974b198ace2c642ef8b3310ca12142b3883300ce1c8433e867b0b521c940a780570eee202c3ec84cf0a060ea41ea4b6580ee01c402e8b6387be1002564cac90e922d6a564cb5b10d22d8c564888096c7159c5638720960721c437886f510da189442a82eb16052d8603b80750ca61b72563c07700ea2b1a558c07500e62ac25afc48516bb16c43724b5b806e00ec2ae4b598a4a2c6a5abc07700ea18ec5aac6890dad2d2601b803b169215725a9c619136701dc03889b296a319d45a34b4f850e1ba25a4c65916912d361d884a29697180c5204b49806e00ec2ac83c30bb6017401d8189082218da5a3c5670e412d1624884de968706cc30285d88f6301d403982eb0f612d063bb8056959f0b5c5678858967f21a401b803b0ab213dc59f4ac78ce62b1a59fc851167a13a44324ab386b20dbc5594b3d890a158c4ac4b3b8752101a59cc0570ef220143cd817c966f0d7c3924b3580ea))) (q (ReplayFast.packedGroup 6 0x175c26282fd039e217c41e8c1511ca1cf4471863d0b8a065452d88b304f60b5c16582c9037207040f58021019a05243e28ba4982b188c46f861111ba175c607c675156d30362628bdd0ce61cdc0b780ce980b035c2734be990c20b2c05984e717d2035c47245d791ae175c600c8dd17db0f6c308892497d31ca45074bd98bf22f360dc82ca960f10041ff842f078d25be5e18394924f00845f945d791ae073c42f881f107a21844938b070b72187440989cd1166238413d82d70bae25bc4728a6b072e0e6412e827504de237c33a86b70d7618ec2348bcd11122f4438988e297a30b5c33a827b0e460d9c1b28c0c979b1874278802103062f342014a6b90c20c7c19e833b06720a745f488e292df1cc43998bd90b1e00844b7826b14d5175e30e89cd10c22f4412e827504de0e3446f85d711ca19d435b863b180a1d322ebc27511be0e34135861d10c22fb431d89fb141e1ca427384e107c2069c2eb4bd18c3a204c459827b139a238416b8bd110c2300460788df17de0c7c19d8339053a2924021819518270f042eb4c0f939a21846078c118d561d32600c61d139a238440988b305ae09ec430873d11c62fbc18f833b06720a745f4c043032a0f04381863b0bad1f1633b867900ae1f141b44bd189e2008407d80fd011a0e4c150819503e92c1e46b886111b62fa45e88bd911ca2c1c46f82750c460e5c5fac31f067a0cec19c88e3008611dc381863b0db92c1e33a8bf511c60cf41cb825d160e1ada5f0cbcf062d2f66398873308ca16444b7826b072e30041ce4bd197d2235c5e88be117b2239460888df04ea237c3a488e310c22fbc18f833b071e0ce4382804317621494295867311b2035c24a840d0a3524ee238893b00ad304646d85b110c219d451981b918220974137838d0d6e18ec31e8c0511c5304646d886103da06542e2863d11c6303e19e8bee9817080418c4bd991b616c443087430e7a237c471863d0b8a06545f681ed03722f642f54bed84ba09ac35b8673141f259c507873697c32f845f64c058e32253c5fccb4711b127ee37389fa97df0a2c5fc4bed8c462fbc5f64bff851627ea5f0c62311be236c39e88e30c7a2f84145873d11c621845e18bf9862e2f3c1ca4be183ce2f825f2c28706292f8631e8be0924f235c0e7885f103e20f40598be50b72187440988b304f6249c47289cd11c22ffc16b82c905960d9c1b281b9180a22245fc88e318160974606827511bd303633a86b70d76191401580570eea203c3cfc7690f3e26140d080990541302e1cb81ed18130c7c603c1950539301630e80211807069c0f84bff8c3a204c459827b0166300c44482d5059606e45ff4c03902622cc30e84f100421bdc47082d704f60b2c0dc81f303e20e4c0ca896501fd249e30e8861124e1cc439985910b1e25bc1358257072e0e740f9833b01da0612493c813116609ec30e80b30e821d0c47082d7059606e44938bff93e22ff60648bf782ce2fc6145831693e30c7c1c68bfa924f218406384f1004227c42c784dd124d2f9643088db0b622f444708be511ca2fdc5f8888905ba2fe44718bff11be09d45fe839702c2300619d818497ff19d45fa4bf9867a2fe41cc4bf58c7a1adc381825d063e0e5a5f8cbf711b62f9447288d7018e00845ff88e317e22fd25ffc02109e2218419e8397073209ac137818300ca010c1eb847307f629fc21b871697e318f45f84bf791b62f444708be511ca16c45f4888905ba2fdc46f8bf917fb188c13a8bb1072a19cc18f83370bd61c8c45981b9057e2fee14e819503d92fe60b080c897ef23942d886ab0cea28cc39182bf17ee2fbc4714bf7867a2184064816702de05843728721072a11ec2b3826f11b2253c28e4be980422fa45fac8df04ea188c5f9c1f5030e07ca5f8c67517b92fbe37e874c97d3236c5f28be917db238c5f5c28b067a27ea5f4c8e50cea008431e8bdc97cb235c4308be517cf1cc4399859112912f962d888d70e861cf446f88e30c7a17140ca8be30ce61adc2f5825d046e06e45cf81ec97c72f5c39b4be197b22f762d885c50d6e17ac0ca8bdc97bf161c39b4bdd84ba2f6e0dc81ea97af1cf4471874317ae237a5ecc6730e6e2f5e2c388d917ab14ac58d4bd385ae22ca5e8c9e311ad2f3e0af813303092f361e08042976b2ed42f44bcb8b861ad45e4c3b108d20fea5e3c6b7032a09740f54bc58c361bca5e1c31f0e052f0631e8702977f189437c4bbd8c4a1bda5ddc7310e6611940b78064977318742e94bb7890a23625dac6df09a52ece2348400976321841ce83950e920c7c19d833911c61c0c021863b175f11dc36b4bad8782174a5d5c31d062a04dc4a54ba985a20b5c4598ba7866e0e52524c66714912e9631e86b50d6e262423682131747098c02b8aef0f692e7e39e88e30e86237c339885f107a2e7c44f86110c3a237446d85b10c7a17142e185e90d6a1adc1d084410426098c1e987b5174320343ea4b9f837e2e7634d88dc973717142e485b307752e66140835f06112e5e249854b0e2a27d45cac51b046204dc4b8804297270f642fc4b738a822dcc3824b9186ce16043924b8f8aaa154c0214b8d8ad616b45c5c441099d2e2615a82b1028202ba5c3c47f0dc92e160d385d496ff1a641ba873096e31cfc5964b638d322d861b88730965b13bc50b4b038c42275a580c49109d6) (q (ReplayFast.packedGroup 6 0xeec3b587cf90161f3a3b4c8d703d2033417a83890ed223944b08c1103fb2d1c46c849510c22e7c10080d7129e146c0fe851c973f0a2c18a49618ce619d4409ca2b11b91da616882e7116609ec0e7885f103e1cf4471863d17c619cc38186b70d6a0cb4195846f006a1da440787b704c6175e11c8237058d07a606682d105ea0b9c459827b05e6222417e86110c4607a446e88df0b62175c05e82cb0592204c4728a3b0cea1c8426386e4902713142d8885f107a1c7439e8c0311c613f45da863d07922f2a2ebc62311be184446e80cd07120bcc46b85d711ca28ec33a83c9168e236424a80d717fa139a2ebc8d70c2223742d888610bae283c33985eb03822e7a2ebc8d70c2223742d8823517ae1cdc3398b9f0bd503364b0881311662eec44482d504f6187406685d7178a23845d48a4d02ea29ac1cc4ba9977622242eb8961019a204c45982d5017a09ec30e82cb05922ea413a88df04ba2f345e284c509fa30325d4c961102622cc5dd888905aa175c30e80cd072e0e7418f8175175229345e288e097830c7c18a4bbb819a00844b08813116609ec30e85d710c22f1447082d7178209d4135826f11be2eec60f81830302010c03283c108e60ff41ec846311ba1cc45d24c1f8732079c60ec31f1837023414f4bc1872e30240fa47cd901e1f324e2c33d0e25258646d80cd0bae258444480bd138a097413a826b11be2f0446e861117f62f324e2c5d712c2222405e80cd072e0e7418f833702ea22cc13d82d5135e238414e82cb149a06545ed496191b603342eb89c504ba09d413588df17762f0446e861112c20e640f38337067602c25fdc69b0e612f062d88ba510be207c41e88610e621ccc339856112aa1aec2f585e911b211b41e7848512da13425ddc0cd0bae21840598bbb11ca2adc5e086750c2223724f8c6250df313ec37c49c58042236c06685d705fa217c41e8397063e0cdc459827b130a238416b829d032a07d40f586110c4606e446e88df059628cc16385b101861f142f549858c4a27122fbc6730e3e17da3e3c135016117de26a83c90bed079e01080f483bf0cf43a640cd819a175c0f3827507260e3446f89f111b618740ef87c711ca261444480bd1781261640988b311c20b5c5fd47c78bae03340f389f111b60e340ef88e1098a204c45982d704f609d446f839304ba0bf442f881f107a1c7439e88e317f6222427e80bd05960b241218c0d149a05ec0bc83690f821f1c40787f30ed21dec4c280570d6e111435e4c0d83721c7430e82fd10be20f46068c1991ba1a6c2fa4c0d98061aec5da846907921002601c7c50bce057426a4bfb916609ec30e802101ea0234150819503e22fde0c7818d0629077e13a88df07261d045ee88e51112077c30e8c0f17ee23725e6c8e517832adc33a8bfb11b927c62eb81e7179a09d446f826b04ba27c44728bc1037228cc0e388dc97f715b455b84d50ce60f242f94bc193e223942b68bc111ba2bc42fa4bf7956e19cc2fa41df817a06e40ef8a5b116609ec5f7c2d505952f7601084fb01f92f360f3827511be09ac12e85d70c2223745e0c9f117492ec651982c50e4d27c6430873d11c618f435b86730e6e255446c89398a561c020f3c5d703ce187440988b304f627c418f838f127209ec30e86f709f6222405e82d5179a09ec5fd4ba984f6301c0fa49f183ce204c459827b0c3a175c42f881f10c20e540ba89f111c20b5c52681f503e606540d881b9053a0a84165812d017a030444480a303061e0c021880b08261dac01a832b11c61cf433688e50e3215b429285a893e309ec30e86f709f6222405e82d5059606e40f9801b01c11df62fd88dc83cf175c46d8bb103ce0c7c19b833d071e22cc471827b0efa24e64708ba9053a27c40ca81b903ea0b2c01087d5817a22223bec8db0e962f0446f41e791b62ec42eb885f107a0e540ba8bdd11c229340fa81f3032a079c47287d511be1d244718ab70ada288c5c88a31048e16b42d480570a7e1df449c84708fab06e40ba81cf10be207c41e8a3311ba07244b08889017a0b7407082cb003e1b8437187610b8e1344269880d0afe0e843ea83d492c321840c0806507b21a742f941e790c21d0c39e88df11c6079c31e88dd03921c04295869b12c223625eec8db176221844e28bee9763188c46f8bb1063e0cf45e088e29763175c31288e10c46237c30888dd072a05d452681e7174b303c47241e7872a05d439e81e711c5293600d8021111202f416e80e083cf18f44c481950b62170c42f881f10c207ac5ee81b90ce629342f687370d7a0f3c2b0846f0b520eec2a0852b0f9e236440589550ed6093c01a8315033a0a1c45940cd819a204c459827b0c3a02cc2eb84c5019600844e288e105ae0b2c0dc8c02819b03341c685d7098a2fdc06740cd91b6079c2eb84c5174a033447285d7098a079c6068bb111bd30362eb84c518220cf46068394819b236c3a5874711be238c31e89c5019a05844b74bb1956e19cc5d88c0d82c2033a5d2c8db03ce02cc2eb84c50e861cf446f88e30c7a303446e8c190b8a06545d281f498331b7c2688561182f1a6c39b4c0d8bae131446d874311be1cf4471863d181a2e9601080ca83cf175c26286110c46237446f8ba503ce303c472873d11c6033c31e816f17ba30563398736974b1894470861111ba16c431188df0166) (ReplayFast.packedGroup 6 0x202e0c485da900b066c4c647fb8a1e15343f580428ff313d43fbc60d0ded1fce27a87ed8c321bda3f5c631044a18e23e4c19913110076034801c803f01a400f401d8026007200fc013003d00d63e4803480131f2400440578fe6015a3b6c8050ed91d76402875c8eb320143ac47e3900a1f8a3bdc80b0ef51d5e40587568f43202c3d0478990161e223c1c80b0f051d9640587648b6f203c2db47df901e1f7a3d6c80f0f591e0640787808f5720343d545b78fee16da3bdc7f90b6d1de63fd85b6891f1fac24747718fda123a02bc77b00ad1db63bc8056806b1dc401a476b8ed600d23aec76d006900263ae80088eb31d6400447578eae00223e2c6750f8925b600a896c925b005c4964a1f80e6287a53ec74914f92a4e27a8a9293e30be44f84c318c062e4a4ebc61b13ad2f7617c8bdc985f0b5c4f340c5802a0312132c06d04c9099e036826682fb01ac0be40a3801a028a131c06d04c5067e007819e8343003c0d041c3802e070a1e9c01907a50f5600c83d4877b00441de43bb80220eea00ec00b003911c60378470803f002c00f40a1801a0282616c619139927163a389c498570bac52d47b18e8e1ec223cc07708f109de03a8276830b01cc0c24bcf80e62f3a614c563090a256427d8888984f196c2ea4c1f8e92307a612c02101f9308e207863687bb0f742fe4c218ca61c4a60fc33d143e0e7a60cc40f0c61304623284570db53036207869d0c610336066836f11ca21841b5836d00ca0d643918a310e4a19cc46b856711b2103c50083130c71301620784669807125426f4c0185aa25725fec3650e452fd601080fe97df18ac2ea4be9836217525f3c133073117de0dc85f697c7201c3414be182d60c5a5ecc48511ad287e3898a1f0e292f5e32a865700852f4649b8712979b080418a4bcb825e1c125e2c3dd08cd2bbe5778056977711a42d64bb584360a725d9c541150f0cb43824a6b848e09141634a4d86ce283e2b9872493f70264196829e92c304bc14f494992b2250e37182ca8edf00d43f9876e924b121426748138dbe170a3e8c63b0bb51f0e29588d88f3f1b5421986da8ed305941ce46d784f602f45f741fd81660b2a0f4c53f0e01043e30d86f6819b0334179888905ce22cc13d810f039e0b440f488e503fa02f416482cb037215b439086d711ba18442fb41fd91ae300406682f3021e07f446f82750c461da23bec3ab0bd11da63b4886117e91da643087688ee716c446d41fd91ae1df40e780cd05a20bd447082f305ce22cc087827b0ee622240f488e511ae09ec0fe8b470f86125446c4773863e0cf447187030c7a236c30e8a6a83fb070444481e911ca2d1c46c885f103e20f443081fd11b629ec4718bd104ba1da6145877283fb235c42f881f0b6228ec3b481fd11c51da631e87030b860cac1d087688efb073c06682d105e6222417388b3021e07a4472827b0ce61b5c46e877787b62a6236bc67310be207c33a88df04ea188c36a863b0ca2194c46d88e30b622eec37241e984f607a405e82cb0dae0b223a9c75300111dce5f0839a8ed31adc35a826308361ee41dd874f8fe61f4236bc0bd10be207c41e88610e621ccc2b0895909aa121c244848511b2255435388dd07a20024496874f029e20340708761003d07a64308be711ad043e06682e7116609ec179888905a207a446d861d021e02f416582c90dae239455b81b90ce61df236bc0cd05a20bd447082e7116609ec1798889021e02f416482cb098a07a446d82fd0e861cf446f88e309fa1b5c13d80bd059606e446d861d183209ec05e82c90596090c46d861d039e217c40f883d176a0f241e783d10ed22564244892d029e29345d985ac8ed31c7442f881f0ade0da43bb87c1101e1e7a36bc74311be1c740dc861d10be20f43398c030bea2372087c0cd05e6222417388b307220e2416881e911b6187446b810f04f6073c42f881f107a1da446e86d711ca2d1c390872311b215cc2b88365092a015c3e18773058a20343b0801f01be023c49685b50bd20eac37247c3859617bc05983c918091dd605983c909c91b5e3a1873d11be1b5c47147698c3a0f6c49246d784f6217c40f883d10c21b5c0dc81c10ed21ddc322894902921e7c40787750f6e015c131846d0d751e7e322879e8eef217c40f88128ed32184507820704b51b5e38e82fd103e20f416585eb058e17bc0ac80b50b6a0f24004875713f6202c5f487c3046a0da2087c76911ca258446f867310c2194431982010dae081c23b8475008601940878bf08ed319cc3a1873d0e6e237c47185610b0e23642958a870e0107a606682d105ce22cc13d82f31112073c0f48769017a0b2c16482430eee250c55b88e49287217c40f87430e7a237c471863d10271adc35a870308de0cb419587d984c600d44a187b68eef06e405e86730eee23943bec71f09aa0f242f3877c8eef217c40f87430e7a1cdc46f88e30ac218f44ac86df17751da60f480cd05a20b9c459839104f6217c41e88d70ed2237c3a1874911ca238c40987230e422d1c1b283670ac215c446c8057092a1ddc40587d9178a23741ed84e701662f625e2c5b10bd21b941d583d2902719cc409867310be207c41e88610b6219fc34086e5177618ec32386490dae11dc23a8633040e08040328043029204745534bbb8e061c042e1832d065614fc1d28ba9806a)))) (q (q (ReplayFast.packedGroup 6 0xbfc65387130a4a18ec2828d038dbe1712680c8fd19ff159c59b4cab966e159c46c88fb195623d427786f10c02184c47b8cfd91f233ee33a893099f30d8466a872299ef065c5544cab8ace09f4655819b05be2b8a67ac52708fe2a3a679c61913d133462408483128132ae44684f389e632aa63dc27d115a227c45185670e4219cc63d8cd1114931ee2b3847f18f533962468756998333046724cf18b8e24a4211894499df0a8404684bd15ee149436f850499db193401a87fe99832cdc2b38cc099d713ac3784ce990de21145534ce783362bda672cca912392bde2e38af70541338e24586e499c305f42d74cdf837a24aa66ecaef0f95336e0ba839a99af2ccc4da8a2b08ca05bc2cc4ccd8642065c14e4c9b97421f2a3bdc6190de110fe639843f0ef633342dc8c7319ae20bc42688f311ca23fc64d88c299af31cc66b4cd9916e33545a34cd78e4233563398cd099a7149c5478c7e99a3196431887110e2625c40a28558999f149c2524ccd966e2472665c6130ba932f617b86fa90d30d7c164477b887e16e4639886911fa2304478891d090a09f43bd86e490d332f44348ca8998f1f6c1ea4869998631cc43485b90ef71c941b083630e421b7c2678c9900320eb42f0844f0ef62d02659c86d13a510fe2c982fd196610fa434ccc710d133261b18361154d331e13e84850dc921a643489d2998b21e44e94cb398e632cc4788cc390ca274a660c86913a623f265fc0a30eb21e1265ec85913a532ee084893e997321544e94cb3996632e43928ca8997328c448e4cb589f232aa659ccb306be2472659c35f195322044e94ca38c1a1bc264cc06f00d616b24e9cca70aaa154c4ccc93705861c4a21fc43f06b2274c4cc88c5103a20ec46588b11192231c293847f0ac632a2644cc990a0926664cc8c83192632246438ca311ce11f465b4ca388fe158c47788a11042218c41f8cb4992723a42b188f49913321c64488a11926239a644c27d08fa158c65988fc985321a40324999985226646444c9b84fa328a4ccc99911b2235c459848504fa1b945ce872e9333266447788a11042218c41f88e7116a0b840cd847f191d266623e8c9b116e133c4cc84d0993711f464d8cb79046210443388a311f632d60cd82e1191d30a66148c8991b622e447488f50a4e09f423e86e50a06133c29384a3082a129404b83af108620946444cad875a1294251809708363282614ccad11b2235c242895911120bdc61486f4973b16c45ce4cad995a22844738c93116932b623e8cad116e23f413e8cb38ea21b942d8869b11ed32b623e8c9b11821d446568cb185021b92656c5b10d3622ea4e9c9d3195926664cc8527094a140c25180790752105400c8c88995f09f43724cad98e61c9446a49d398e6274c39288e493a731cc4e9872511e532ae17b86f493a7274c39288fe93a7274c392890893a7326c39288c2887f10fc3998c7313a6231440e883b119622c446488c70a4e11fc654c4a3157a14141db809f012e326263ecc7d02153266268815302161d5c3c8411f829a020408f810a93a731cc4e988b31172206c41c88b7116a149c23f84a30a0a140c1dc83b70212133c644c4471911325e2d88c9693a709f463989d311b6235c47188d9090a207c43086e50b6216cc65385250a0a140c0848c98994f1c4438a8ca586a224da4e9c27d18e6274c412884311d223d4651c527090a1b942518abd0a060e9c04b841519430ef44a087ca99231e245a049d384fa324423f8ca110a6206441b85270dca128c2d885bf114e323c30689d2994331cc64d8c92993f05f464ec75d0f35326e293847f04fa1b944cc8abd0a0616c42d980971933325c26747e382fa101c3f1879a992f00642238c9587aa00243ed4c93833611fc41f8863104209f43728c8f0b620b44475860d0de5324645188e705a611f40cd88671082208c647c27d0dca0a844df85b3013e025c1908941152e323629c8c8b8772128a644c4070eae1f8221fc733087d321e45b85631169320e46c856311ad10fe6418c73190e231441d885b11622324463852708fe2d1c55e85050a06134439285a5013e025c21f4c87990632166398b36990731cc48d8909105e213443f88af11aa23cc47288ff1186066c242852705c209f425183b9076e129414e850500f60484190893e99031e540be4c7f88fe149c2d285a900561db43cd817d023e141221fc153021610fc1238c7d8f1e24a263dc8371032214c392836306c231e629386e5094a141428185b30b4a01ec21f892a98ef16a45118539154d31d616d82d7113531ce63985670ada239a639c8f30ac623fa638c281058d31be29588fa98db115c230840098d708245d54c699056212443b8913112a16a42d2817b02f2319e237846d154d3196055834b0565318e05e84d498c30b7416d888298bf14ac47f4c5d82ca061262dca49008631661e285da98af072c2fe4c5591a22cdc48d4c5384122f5c3194c5197ae18c2627c46107bd31360b58116989724244578aab1221312623286a90b2f017c2cd45938b2e01842c94c478d8a1b2c3184c4585120aca621c52b11e9310605e888c987f064420886388ff712fc0a184b88a1b14342a487fa987b09dc115821f0c6530ee05480f898732ca4380863d117130de2fa83e70bf930d637285ed1867132c165480f8c621fac338480d8c66) (q (ReplayFast.packedGroup 6 0x2bbc0938c809b33124425f4d6590ce208c6b24d958a562ca26b3c8dd0cea237a418c4070fca00d4418800893df27bc45782d31acd054e0a980810219359e6b389ef1b2a00126cbc3c3097d365647288af1aef124c6bb4d9182ba15ac4944d779652149419288e51a16242413e8d769b1f08fc0fc49ef9ace00141af8d8f113e36444f787249b270b5444149ef85a215b44508c7513de22aa6c8c7250ae215cc5d988371032214c69fc32516521c0c29f827d137e0c1c391821b1a7d363e1698d8d1af21c946c5cb290a4a09f4192856d136e362c4318c1b1601362e5d9827d1b1600541644d7989fe2ca42928d791ada30bc4154d8d85a62ecc392883d10be207c6c5c5710ae62ca429f8ccd128a24a4391827d064a09041834d8990be207c27f88e105c235b613e832516522ecc18487250a7e15cc6b64d87841a07e26c2c079091213426c0c9451b0224a26c1c08d097936062b883b3005635fe29f8c9f0b5935f63cd817c9af70034005800101bd35e613e832510be342c249886b1aef0a7c6bac08d078613026b2cb290a7e2ecc1b0836304fa0c946668d6d0ede35941864d6b86c20d8c6b54d73878612e26b8cccd127d35be244808109a135ae6668945125215c46b54d6d84fa333414f875d00f61e4c0864d6b8f2e24a4015817d0b5935a60a785a89acf281c0024d658f6607e2503c53b165115fe2bf8a069a77113c2674d1f8afe290a1d9c5711a3d0c1657783b31251001600283051a75358e45e86751175358638a87130cde253a6afc24518e1357657789291a12352425284a307720edc54b80950ea5356e3048a2a9ab335242514d57946222d4391867305020b1c0df81b91aa222ea69dcd3b1181354e57789291a12354c6aacd490949354e04d809107672a5c1d987529aa30f6c2fe47559a9e1d542e34d4f8b661d4a69dc859133134962b68acc9a27185436a4305800a0c1468988ad123a349469d88969a9b34246a5ca8f1a93120424187529a8b24544ca890e9a77027416f887b109609f427f82a106be34d2692c8ad05a613fc69288ac93bb02cc4ee4d25905a21ec42580d11a4a34be6668ab11a6a34bc1b183610e3e31da689c3051a26001268dc09f012e24fa689cd131a351dee27d877a9a7311f44794d1b91022662689cd131a72346c1708d3a9a7b13c41ed84e29a7721e44cc4d399a2634f46a28d391a7634961af8d4698ef34940be8c769a8f09f46668ab1136e1c8c39285730ae235046964d4584fa26dc6a18c8f0026005c0ec4d4380d201b40ee4d41847609140ea4d3f84822a9a69ec27d09fe003c0cd8197156234e469d8d2f1a6a1c7c1b1836118ee34940be809d1a5a00ac52185a50a7233dc3b787798dca129c1d387789a7720cc53d88429a6b1c942b885730e462ac4007827d1a6a065c0cd800f04fa14e46848cf70ede24a4372868104821de41d383070532129a69cc06714f621aa69ac9511a6a12042518d37874e1b9269ac7590eae1e4c5a0810d04820c3a699c4a5095633441dc8a969a632bbc4948a971a120ee42554d2f95621c8439185730ae20d84696caef168224a454b8d09076625443ab4c8f84fa066c3f18c8e92a3120c4a843b389020ecc2514d2b84fa0a7c04b884910ee32461648a6b19220312694c4a31a4f0ec42ed4d258f2a1e5c5778d091a3f00ac2d24d1b85fa2cdc2b0856d1a36347c2898865092a2dbc28e4d23863e26fa690c4ef1945347e49b8d1d8aa229e268dc7130e220d3c289894e9a331adc35a825f18cd345e0ff86329a2721544cc4ab184fa0c8c04f829e860b00141828ab11a26247268ac1650735344e59b8d118ada158413e89310e3e23c4456891905c2238c16381bf1666243a687c1870bb132ce3288cb29a1b19742ed4cb38bfe1752558ccb3156133c631f846f0d6932e60cd85b115e61a046784cb3997232cc1708cc4996732e42a58715063e1c4468586591965342e0cd89be99b318ec660c3b10b912e5e0cd85c8860b001418288e3115a247459b85610ada23c44c180b3172d31e648a8cfb121d2e5e169827d10d10c1617e830511022e5c4724305860a2ac2505c24114152e5638a8711172a1472558c8611333329c2a7855113310c1613e82fd0a961c545cb830510ca2ac45184b978a961c54388823109262e5c63c8141008625c4626cc4d0a4131e6249854b09ea12f2182c31f09d62c0437a808d05a20a7a002ccc1000a230c459881b1072215c46088b7060a336445c43058a4e11fc2b385050e4a041c1b0830518f133e667f88b6995716d44954c7b8a5e322a21fc6890be50016660843f000a20bc426887f115e247447288ff08fe149c63d891b05c2128c655890919f226fc18f89ac99f30ec466ac195196f19642ed4cab8336323a63dc8e50a4e11fc54784f311310016660843f18f632ac00285670ae615c446c88231082219c47e8cb711ea33e44948b4115de1e5466a8d051a122a3c25184a5013e251420d8ce09a1314f429c89449a0b0b84666c27d1999335646c8841104612042418756800b31ec6828721000a32dc47a8cd511f932de17086eb04fa066c65b87e38542127e36f849f0b8d0016392836106c6326423f852719ea31fc28184a3094a16a4002804f082a027c3f14d0598f6236447187250e42335468288da9a0f14a44a24d0590c20b840cd89bf063e) (ReplayFast.packedGroup 6 0x2f8a4cdc5b70ace158402680051a0a0d7c391899b18e61d2447c8675166623da4cdc2e30ac209f417e854b17c627d4080830f0612266c035806901c60a646a1499b848215b42b8857309d220fc4cd4c69837e31c25f1c4930a9612f44fa808d026a045c14f8059190116de2b88573009a09f400285b7109621ec456874d05c21aac1af893114d60b1c02b81bf17c516de63485250ada15c42b9856704fa31dc639884110ce228c446849109da0b8425e835f1262023464882c9058e0a845358007010a06fc0cd89290b6e1b9263bc5250ada158413e82fd092627d428d810119a60b8463b884f10c613b425c84bd173210a4046891f063e0a8438c819b0cde21aa669c56113ea0404249856d10aa228444184ed097a2e640538c81863e24dc38c4c7784fa0b8463b8d050ac214944fa81010ae215cc13e835f0e460c3c120899a98ff09f469a4c698ada15c42b9856704fa00146a38c69108236cc4514c698ada158413e849318d222b444b88f105c213b46cf4c698926351c2b0854b13ea146c080856d0ae215cc13e8c6910aa206441b8c751142220c27684bd097224c45358b99014e10a43b6831f06460c84021879b0e3219ac67c88a898d309f41708c6918ef005400b82ca98d30b844dc8d050ada15c42b9856104fa0d7c3918309061e0c8c120876d0f3633e43a488ed18e22ccc0df890a941714943bc49ef8c0628aa027c27d053e0c24183809702ae282a026c00513de0134392836306c2013c42988371146227c23f8cd2809f1c941b083630e4231dc16f804f11c6207c42f883d11c223643a48d0511be19ec54f8d9b128a319c29485a4809f33d463488fb0a7a14e40274c778e4a1c8463b88e3103e217c41e88e111b20b843a488df0cf6366c6828c7f0a5a341a63fc83d10be207c392836106c61c8433d876d0f3609f46958c8106460a7a63bc72518ee149c29e85391046210443388fb05c235aa63bc72506c20d8c63b88fb109221dc63f4c77993231da026c5670ae615c4411884110ce228c47e88d911f601346828dad1a5e0d846cd876d1a121e6c3a4817d11f2319c2d749ef800a33844f78b368ef3196438c404f813a0b7c392836106c609f468289b9054232640cd8daf0ede013c5218cf70ef134d619189609a5705f463385ac93df149413e85610ada27bc44f88a1092a147408088371032214c2b8857306be1c8c1878309041e0904684892893df16742b685710ae61584292827d1a560b7c4f788e3103e217c41e88e111ae341424a851d02022a7c3a488df1a6a1c8c187867d133534d638f8d9b0d6a10944a249ef85be167c04e89ef00d2038a4f7c2df0ae215cc27f804d123220ac42489ef0e461d24489867d125233346844d2b8ada15c42b985610a4a09f4695885f107a238446b82e11a0a125428e810106be24c4535899b061d34ae2b684ff04fa34ac43b884f10c60b841af8495059231c405981bf1a7a21ba695c56d0ae215cc6d88919105621241af82d3126234ac1908d090e9224a433e891299c3001459b827d0ae615c42b68ce110a6206441b88ab113e31d41af893112a232445358d3499c315c42b984ff04fa338416f8d4b10be20f44708d0506be24c454f82c914d602d4494878f0f5a04346d54d4b89fe351c026891906be352c498404d8ae215cc6d78361009933862b685710ae609f4670885f107a23846d9c2e106be24c464882c918e229ac0038079010a06fc49482a10dca066c2db4ce19a8e15b42b8857309fe36c448c882b10920d7c16989311a560c8c1908749122619f45778c670f2a33826d8c27d06be34bc00a8017059d34be17089b91a5d31a616f872506c20d8c6d889190e9233340688c689b63351c1d98dae953f09f41918a9e9a971d24489867d09fe351c026882b109215cc2b88d359a9624a2026c09d05be15c42b9827d1b5e013469a82a09b5f027416f8d051372354c00a801301bd31de392836106c60b846828dad137231dc2d485a5109605f43a48797108e11bc4a24d4780de01ac2d74d2f85c234bc6a34dad85c22ac267ccc6719c127be38f8930800b27bc461800519f136ae0fc830e9b530c9c3818211060d366e1b18361125121a632487c886170a04434400593de00144618d9b11660c2c59b4da58e4a0d841b187050e0216941d98327083e2a9a185c4ff10ae20e440d85610ae615c42b688b51b5214fc2a0835f0e463694494878f128a0c9c3818211060e0c2c142810c9b5315b445a85710ae6158442b883910361c143808327065218ec1af87230ce6369449489450c8e190c45c88bd0c6606246d3c6150ba936963408b331175368e27b8d729b3f0d7c16480b309c1366e44d8d9b05b2368c1af88851b3e22fa6d1cc751b35368642c80649b3f13cc51888b49b3714ec42b883910361c1438083b3064e0ca46cd8a310e461c9445a86730ae6367c6d08d530d0219f445d88bd0bfe28aa6d0c67310ae20e440d88b91872191c45e894512521a046ad88ba9b3f14ec38083b30e0a0c9c1948d9b0e4a15cc39188571072206c6af83b315de36043ca841f19c1366e29d88571072206c1b18361125225146acc4231ab127be00289ef1b36367662f8b289b3727bc0028d9d05a6366a3e1c53b0f85366e4f780051b3636766ca88a29b3727bc002835f1b2a35b641188671ad9320664c83b30b52))) (q (ReplayFast.packedGroup 6 0x37f61ea84d29bf718f435a4df9884a36de3b78db69bef14d429b8cc89beb11f444f4df39be224a23aac0b50ea937c66a786e49bdf0ec404684a69bdb004c00b8843033607626f5c06f00da1aea6f4c3611bcf19f439149fd8cda27f26f2cd43033621aa6f1c019002a134a6f0c7610039377e0ee81d9046e09926eec0350fd114be285850302120414297893e9bb70ee431f8b969aaf02742534005800a342c3a58d569aef17a436f84ce9aaf342c24d88c3117a355c2b085670ada22dc45a84951aed374669a8dcb152e373629f86430e01372e2a08dad86521c126bbc4ef09be0f6c6b8ccfb1175355e24d8b37118534d61938d2b8c8a1c0a693c3270e05346e40486829a2303540ed4d0b893622fc683cc750936230c44d8b3712621c7c6ab4cf98cb2180c677cd350c65323e28e85b70981259632c8b4a89370134457849b05a622bc4b28805121125964b28a0711c9282e23f850292cb22bc4b2891b131a065430c83c30bb1259659482e1140e23946bb8c5e89370134002891d0e8e126a3f8c7650ed5126e02688af10fe2134417891b05c22594472849b191e24223cdc5a502a216ba24dc04d123a00143a4804d123a259424d88af123623946d68d0504fa00143cd85250e1222bc48b82e10b7221fc4178a0b0fe21b9425183a70762176c0c486330ce624bc65fc76b0f9e0ef2497c46f08461ad23f8c09d10fe2134417847b0dbe11f423f84810fe211bc68d47f191e622642b085af02a205f43ca87f10b06113422885e9122213c44974a0b854212ac0ca8d268f372474457865905c2220413e8a0a89370134002874909351c2e23f84a2893722bc48d88e5093636b468282e1110209f448b8cbf0f361494293877911fe1c2c1618495081a18dc318851b0a42094c0b5858500c91e6e43f882f193a16a42d2846f0eba1e6c0be814f059132fe48b88af1236239424d8dad1a0a0b84440887f105e09f44798acd193a149432c8a0b8ef20c7c161829d032a0f042ed449b9b5a0b8443f884d105e09f404e8dc505420c7c6958749122e126c5058a8e92cb013448e80050e92013448e88af12360b8413e89650ac237046e8804d1236001465f870d1b9932fe02688af05c20f0c6e0827d0982023414f8aaf863e1de24b2c04d123622bc170891d09322134417827d1a0e22644b289090336342c1508323011a33e447f8d11155e149427b8cef15ee04242d98cbe9a231264426882f08f6124437288f30b66361465f4965809a22bc17089171b9623fc6b88881171e21fc417827d12ca12146708d1109a135c602688af1b960b846828d709bb30f0c6eb4d71809a23fc44c88af1ae223cc24884ed1ae535c648b887f109a20bc13e848519c21b9426884cf075a32742948779063e0a7c6c28d709b970b84440827d1b96152c249831f05860a7c1e28dd5811a1302683c04d115e246c17089171a0a2474426882f04fa2a7c6ea890903360a840468cf911fe341c4798491155e14942d485a502f203646dd825f03b92abe170827d03360a840468aae9a0f023c13e8485099e1b9426885b30b62341a67cc49319f13756026891b115e0b8448e827d000a0f0c6ea831f0e1625a414e4dd5809a22bc48b891b05c2341448e8dd5105e21fc54f888104fa1de42928b8f0b4a11b423780350fca37644b2c8f3092225926ecc485099e1b9428183ad080d375e24884e90971375648e8dcb11fd374e03c80c49b9b37042b0804d123622bc170827d1b9a3746484819b0542023467c8c7309d22ccc57b8dcf8b62244267cc54b155f2abc67c4dcd809a246c6e088af05c2220413e8dcb18e61de45c78965878613a468684bf032a25926e5c54b0ef1372611c81da99df066c150808d1b8e23fc282847b19dd371e249854b097936be27484bc9b1b023407d4d8b89f61fb24c1c6430d6901366d78d8b009a281c44f404d9b160134002835f13061d2c4544983906e214c13e87251462284c39185610ae6228433e867513062d0405987a703860b3a6c5cdaf1b160d7c5038d8c9b8b0b7c5464dc390be14ec6a34dc18922124c6394dbf890e133a6c5c04d1b5e2cdc1af82d31b1536f66ca88f89b7701bc6334db98ede066c6dbc7fd0c9536d636f85c69b5f013400287471b5d36ce17b87f69b6311f42674daf966e15b4478874b122a0d7c39186730cea243c3068a2a8fef13ec3fb4dab875a0f526cdc4ef125d362616f8a9f199a25126b6c45508f134fe27a8d729903320428d404d809a34fc45582d31ad935e632885d29adb35b450388e09adb22ac6bc8d9511f535963a98d9a9a7f31d40268d65106e2064429835f0e4a284c2b98bb31a7d35960268a071aca0d7c6ca8d8911b135960268b370ace35e46b28d6c9af312641af8d789b3f11b42034d6b8bb6352e0c486369a6b06242ea4cf78a7a027c55e449b99ee126c23785a49a5f05341644d2b8956129c29c8cf699c314b46704d118a4a2e3c1058c9d8b5216940a6817d08de3272683c0d3171a325267cc2e11a162e5c18f8aac99c3041428244178a0a105c2854cd3880e142a026c04d166d32060b5852098ef16b420e85a897c710842d2499b8a0e101431845b7826a02b2026c04d000a15842b685b7123223bc1af87230e92244c33a8b33121916de02684991a2216dc171856d0ace1584026827d05fa266c45188a109d2) (q (ReplayFast.packedGroup 6 0x100c1e483c716fa133c26a86e301662f6c631885097b701cc038805b00b2017407b80fd011a02a46d082a103360bcc42a4b7d80e601c402c82d105ba21444d9c0cf01f9247e05b887100ee01c430189b3080221841e4847d0ada133a05bc07700e215b405b891f10c211f426783c9080218545228874816f21b405b85250dda35a443e491f8bbe13145b28615078621d45be86751aed02de2b6886d016e21447b7891f00e601c423d8f2709a22df405984b11d19247e2d88e010b8e3da40ca85df098a01d4038819b10aa2d94311887514660bcc5ed40b790da1c74262805900ba166c7b78f6b1eda380406885b11066019c02d8059102a01742e185c70c76086c05b8c29123e21f455b8e1916e6191c68f86811ee300d44a287e912523b7c23885ac923f00e401d871913ea247c1a185b6816f20cc0338815090a3bb47788b47099e091c05d80b71c653dbe01d886108fa133c1e38b7c9edb12f47b5c83300ce016c02c881500ba11ec2498f2709a230a405d80b71dda2d1c1238e329ad315b44198067102a2dcc3808ab71a3e28c432486470d0235a45534f6990b23d9e05484bc9ecb171c37082a0974f01d40398ba69ec709d436a4f398c0a3ce27b0c34317c930ce3718c329ebf082431b4f59856a0ac40a08f589ebb0a1c1588341867e0d040214f5b85120ad415885d50bb2050421b8f598462010a7abc2470ada349423e8159099e113c5454f558ebe20227a9c56d0e42133c22783d49bcf08e46f34f518e021c143218329152d3d3e01183fc9e9b124427584b89e9710e40a2804299cb122c6724f49850e38e27a3c133023124ee2b38b4709460ee46ff8725076616940aa8247127531f6285850302aa049463e4f45839217d27a1c74b1e860e640bf80429e871d2c13983969e83164479fc3730e653cf639e8f3b8d4e2d8279cc60b0ce13cde008800f0b913cd676c875694c70d7c49882c70ce6298a799c0ab023138fe2498e3f13e93cc613d8b5c9e5f11bc29c8f089c6b100c71a83fe9e5b05040564f2b91d631a44634f29863e0d6403a8071067a0dec42e827b137e0b1c0ca819b037207ac42a4dbf874236fa793c05b00b2017423d8493099e158c6144f258c7618ca791c14502720c62790c6e50e022ecc1d2853f0a762ea278fc5770e413c7627b80ac9e3733c454b4f1980f2250278bc429082112ce0a18559096e12cc1fd4f158ce624c2789c13b07353c4609f81849e1f0b5c5864e0d88863832786c69b0bf93c2e14383789e1315b42d2493d87720edc49e4cdf8b623c047828f0319bd3c1e269844d09a13c163e4893e99bf337c49481d5042e2512781c1bd1a8217aa780c199127d1bee05e80dc8c43188437d4eff8d3e39ba77ec4850ac6133a5ddcbbb07f53bee2be87249df3095c3984ef787320e54368874c9de312147784a1194220a7a77ac3590e6d3bce23483fc9de315dc2684eef8dc62a3a776c5770e493bae242856309a13ba63a086f29dcf11f42694ee58a363b8e23286309dc31a842c587369dbf053c0a887249dbb1cdc36287329db709fc3724ed985063b5e24186e49dab16bc22184709da70d0c15b4ed18a621c12767c47f0a621292766cec5168136662768d989d9713741fd4ec98f420682763c44d0bd13b163d381c29d8716cc3ab4ec18c1e1bda75fc56d15953af63a5861f0df53aee04e8eb29d7318f475bc53b0e013ad604e82d504f63ace0cd82a09d630d9c164815b0e493abe3238b971d5b10843804eab80f6042a695c32b1a553aa61b38ea781720b222fbc5f705953a962a58ea389261302750c5670e4a14141ac8101062d3a7e00f80e29d3b0cd43ae87bc9d370d7c140895c9d33150c3804e97856a0dec15b4d698ade35a274ac0c309a13a4e3ae87bd065d3a462c687329d1f163428d4e8d89ee03da745c36f1d130cf418a4e87866e0c52126c24d04ed283e1b18a0e9d0b0b8c5464e8387b6139a20ec41b083a2b0a740c131025a2af273fc4f109c139f633d8e7b8ae21c8273cc1c904d6096a73bc3250e0539d631683189ce724a4738c36514d61c8a737c2070c6539b673187009cd716fc2534e6989420a82733c6530e2139963448d5a9cc71b942dd84a29cc30a8472fc5c1095539762388e5b82f616ba72cc19b0b89395e0b8816b06313956345872e9ca716cc4a04e51837e0752727c19b1411393617b86f69c971834724c7470de535b61ff8d6d08052dee1b78b7a9c8f0ee41db893e9c8b14ec3824e438a4e39060ba85a89c7f11742904e3d8cba196c0214e3b837e16d416580c10ead38e605482b29c6f0c7c15b4e3588aa0f7a719c3cf07a224aa718c35306aa010a4c5c7130e220d4c1aa898a949f1c4c38885d5028a293a717c53b158538b629d84a29c5715ac6314e2983661752713c5c51c4b1b8414e4e23882a0eea710c1b30cba196c15882b50282010a70fc32b0c921c0a70cc5b10cea38642f44e1b8032386a70cc6750e42113400c87231c3205742d8863d1bd61d7c3ed85c3089a0e842b683d29c3b1edc1314e1b928a383a70cc2431465385e37282c9058e16d405a80b912593856192829e9c270ba452d4e1182ce0322707c44d1c1b05744944e0b8592090c1654e09811e09fc14f4e07877e375a702c57b1485380e34485f49c030ec425c4dff88fe141220bc4171991360e0cd8d830541) (ReplayFast.packedGroup 6 0x1d5637a887900ba016c02c82a71b421b64428875510fa387c5d98067102a2c44323894514c92d5e340872304863e7a532c2e31066019c5324b1197660b8c4198067102a1c0429f894514cb09ec7548e728eab073c02e805b00b20a9c6d086f510f21b6442882e30b7201d403986ed067a09ec754875514ca0e6c3a4887516ae023404e808f10c22b845878b650d6e2c440ce821505392d9602e805b00b20a9c6d0827b0dea21e436c885105c63aa44198067102a19cc5358f91125213046a78b8296af017402d8059054e368413d86f510f21b6442882e31d5220cc033881505420a7c0ce8ae1161e2c4435b86bd14d6319c5a081290eca3a7a588c83300ce175c5d14b0f88da19ec35a4a658b721bb41bf87148eab017402d80591b420cf413d807500e601c401b839506b225741638865037207ac0ca818905422b8c145831b011a218408c84e91b8d1b6602e805b00b20a9c6d086d914ca09ec43080d10dea21e44198067102a0b5c526875505e621540cd82a1013e025c24f86e51a9e1e1c3cb80c502fa382c51189288eab1bd443c805d00b601641538da105ae09ec03a807300e21d540ca819b10aa07ac0dc82c705960d640598395183a03d2532c8610ada2b3451882c108fa15b4419806714621c8437285b114ca3d5a3aac27b00ea01cc0388f0f05420c7c0468395165603d236cc4f700ba016c02c82a71b421bd443c80b710ca03bc2488b0f04f61b641798d8310a91b6603a807300e203f407f80b31f262c4416442a7854e21f43aa886100b2016c02e86d90a5630a458bc49315f91b66153887d0e021c1431e86470c920c7c43a86d907662c5c168837f16ae217449982871f2e0c525abca4d1066019c40a8dcb12620a0454b8a6b15dd2c5e3aa8861054e21f438e807500e6016c02c803700ba0e541ac8a310e4a03bc2b085671b822c5c61481170a391d56153887d0a7600ec01b84990abe1d5419b8287162e0c547cb8932962f016c02c805d06b21c8c51887250ce621942b085671852125428e83131e4a1c023aac2a710fa2174507853b0e3a01d4039805b00b224c459b83790ae21d541688ad307291d561af82810a7620cc03388150e02372c6d48a6b0c8e2a9a153c5b90dda0d3438c8289069a2c5c1538b65006e3de2153c63b162e2184039834d00ea2d5c1ca82d107361d2443a8b6510a220cc0338815032a0a9c2e281890dc20c54526885d12620d7c6f4867b05921d544944b5796ca2c5c1a685b90dda1c7401b8b57148e0dfc05782b296cb0d342dc86ed0e3a01d403982e9072a0d645ab82b1032a2ab403b80710b9226241d888711462219427883db07f52d5e02d80591e152c5e58b834d15c212642dc86ed0e3a3db443a8b65180221c45ab818715fa30dc6e08af0980316c433a8989147617ac35b8cf1074208dc10981d10e9f098c1dd874f0f712d9658b834d15c217240ca8b5785122bf425682b6964b0a2415b4b178dea21e405b8aff10c92c062d885c295c316e43768aac952709ec60046f5964a218428984f516ae21c454988751c3219d443e874715c233ac5808f4d0dea2c5c1f1899695c321c427a8ae116c92a4e3a58b2d15252d5e592886109ea01dc0388ae50ff2183443282f7080215b442883c918c52c9659288711d7621f45ab8eb69027204c2514ebb964a21c43a389f310aa017402d80590f62368438e807500e63aec1cf833d000a217275dc19b05a20bdc428827b15c52c9602d805900ba2c9443e87b11b423e9c16882f505ee3aea7d3c71d164a21f43d8874700ea01cc1cf833d10ba1bcc3128004964b2c9402d805900ba386443a874b1f4e0b4417582f505ee368475dc85510a209ec75d4fa780ea01cc56b839c964b01dc03a86730cea21d43a58b249f4b016c02c805d0ac2159c6148fa39f2e14727d0c425083e16ba7cfc5b10bd53e762498c2896af18f443a860716ad3e6e3208a969f3301d40388bf29f2f016401b8209022d3e5631d89689f27023414f80a910b13e4602e803b092610444bd4f8f8a6e14d44a24f8d8e4a05642684f8b85ae36827c4c5450e093e1e0398071006e3e1605880fe964f2c9c07e4f838a061c042028b129f0339b41de4f7f8cfa2ff205dc0bb0b02134269dc4511a753df60d682b696df1474374828716dd3dee3738f79815e0ada546c44308a21ad2532c47d09a220cc03387210e4a19f433d815914c928661718a8d013a28627bbc0b902f203827bac1790b513dce1c481ea9edf1bb47b44f6d8e92291a7b5c131053d3da631d89ba9e4f3ca43984ac98a962b22700cac310c137c63a18b209bbb09f470a4d778c8e1c025e5c32d17960a926b4c83300ce205449f4d1f824e37742384c958a621c02590c07700ea2c8254ac07500e62a525edc39d06de0d5a5bec07300e201644d94ad986ca19f43934a65925220cc40a80c1058237c2495c2f301f9247e1d88a650e0102de05b8871106620542b68b7d0c1221d448f84d509a21c8424484870cf6325248fc0b710e2247c5be861110aa01cc03880b312560b441728ad8925702cc438860910ea184442a856d10da20cc039807100ce205405e885101ee030c0608bdb1b7e24aa5edc08d00b6016402e8bdb094e21840548da103363d925edc83300ce2054243892b8e4219f433d892a96fb247c2b6886d098a01dc038803b0802))))) (q (q (q (ReplayFast.packedGroup 6 0x1c40f380ff09e2033a572c099110216e437686d88eab0bb427b80a917e91c5e16b819b1c4d1a4604c88810c7a2c8443a45a380b6016402e853b0a563e7443042a78e2e21f42d188750132220402d805900ba1d0c59082a70eaa3682153c2a710e216c42d18875013222043a18b210b860ec43488af910f20b745724af98d16016402e85131e9a25d458b859495cb1c5c43e80991102168c43a874315ca21741538871164201d40398703063e0e6c4ea835918d22152572c33715292b8657783d11c552afe345874313ef0dbc39847559cee1c0c42e831f0e862a5238bc5a30e2e21d2348c5a310ea02644408af90d211c5e04c8af911011a4643e88610b4621d404c88811be23ada2d1c69110fa2c6c38b809911021d0443c82a710e216c4348887d0c7a170c1d880d100b6016402e85250a7614ac4308c2909261304046875505ba168a3aac0370b0e2dbc0564717854e21c42d8869110fa18f42e183b10132220402d805900ba1c5c43c875505ba2c6c292853b0a5621846148493098202342d1858716dd168e43280bd01ba167c2d1895909aa1ad42f38c328eab017402d80591b421a4443e82a710e218f42d885c3013222042dc8755084230e438389af90ba0c7c54a47558d2221f4153887105c62ecc70f85b10c7a170c0338815006a1f4c3aa89f70bd20e841dd47558d2221f431e82a710e22bcc1718bb3102a019c70f89450ec6007c54b88330cf219dc7bb8aee8e2f0a9c43885b10d2221f431e85c31412065402d805900ba1d546d08af30e2e21523aac69110fa18f403a807305d61d3e5e1839e8d23026444085b90dda1a4443c87390e221b6431d82a710e216c402d805900ba368457989890b8621540ca8717935e1c5c03a80710c4a07ba38bc3b1054e01dc038805d03c21bc4277870f87be0ff2348c09911021c3c04c88810b721bb436c805d00b601646d086910ce6026444085b90dda1cf479387148d231a4424c82a710e216c47cf85e919e21c5c57989890b861adc0ce83a1046e1d3a348c05b00b2017443086910ce61d546d089f70c762afa4fbc2a710e23e7c35a86b708da08dc4fb4abf8b721bb455f809d1432170415247558d2219cc04c88810b721bb41468f69054e21c42d885e907923e7c43086eb01a201dc03889890b861ad435b83b1076e11b410981d1033e0fec3ce84fd174213141e94691813222042dc86ed0d22216436cc34d0db11c5e04c88810b723dba348c2a710e2218404e86910dd6026444085b101a220cc03b807100ce016c02c881500ba1c5c57989890b8606741d88d4d07f61cf43b184fd0e5e007c2c380e3185205ec2938d328e2f026444085b90dda18ec39e8f270e2d1a4643082a710e2026444085b90dda16c402d805900ba00ec1e485ed0bd2091433b86910eaa36844fb863b0c6618c42088587092a3e8a4fbc2a710e202744198067102a2bcc4c4819d1a9a354c3b181791d3d1d5604c888105121ba426d8b668d2301741ef42a78eaa21e4348861110aa0b9415389f710f90a9e348860910ea0a9c75c886094db061c5c446918eaa0a9c04c888101a216e434d86908eab0264440869b054e18342f9886115ca219423e80bd0ea91bd605e849a8d2301dc038803b145613f41e38402893709ec16542a78132220434d86910b72016402e803b054e1ba424884930822165431c872f031a126c39e880e854f09e437a82a7059529967aa868693ef026444085b90bbe1d9c02d805900ba1cf45fd8a470e2a3ca46d046d98e7a1c52348c691013222040dc80bd0db11a4604c88810dea06e434886e31e1a1d561e483db09a6219237ac2d905ba21544fb88788d2306e434846d990ca0f6c786469185920d6404c88810d361cdc2fe856107920f6c631886489371a4453642a7816602f44da88648133017402d8059054e368437a887900ce205436c885105c61d5442a819b09361b7c3718e590b8e0a741508ae3043a108c1d2809917511e663e983ba89372994438805d00b601641538da10eaa215424d887d15c21b8472c863d0f3221d2570c81500ce1bd443c805d00b601641538da10db22144171849b10fa387c5d9875510aa3abc3b5819b10660a84372808f1d85126e2dc8a650ece1bd443c805d00b601641538da10e3a1d5424d885d10aa066c36c885105c620cc40a833d16220a84571808d011e218457087191cb2336426085b31a9e12443eb8f5310c92c4602e805b00b20a9c6d0871d0eaa126c42e833d10aa1b845708e5894cb017402d8059054e368438e87550936217442a85b915e618ec532887d0dda2a7619e871894cb299402e805b00b20a9c6d0875510aa2bcc0cd89bd084616c436c88511066019c40a8bb31c3e38643728a97006a09fc4a087e9074217a433f8cb908e205e42b985ac94cb017402d8059054e36843aa885515e6066c37a8879137a108c36c885105c61b8c1d2829d0542087404c808f1ad11d5637a88790eaa017402d8059054e368413e8b110b621b9453286d910a20b8c54f8a0f1066019c1af8b3712620b24638856714d62a7449483a50f1e1eb42e381531b0e0c3a588c6f510f21d5453286d910a2017402d8059054e36841718a0f04fa073c419806706be24c46388a6b1d9929962b88b368eab1b64428885d0eaa15c4521872110e219cc227867b10ea182c6318a2b10c9) (q (ReplayFast.packedGroup 6 0x19e02e805b00b201dc6d0827b00ea01cc05b82a1053a2144046831f05e6079c595839480730264436861d00ba016c02c80771b4201d4039807110b214ec31d803904f6019c42882f303ea07cc0ca81b9054202340fe81e680cf017402d805900ee368404c886d013a2b8c25581950762177201cc05d00b6016403b8f8a806f00dc01c806710f902de02e805b00b201dc6d08eef15c5019e42c863b0076218429d809910da17542e9818b0762251c251403b813229044364039806e2bd443a803910ba073c01d8cbd013221b42e984d7137500ee03b8d0680732a5419e8037007202644368cbd0ef2174c5a5803a80731aac01b809910da016c02e86a9197a33ba01bc05d00b601dc0e786eb013221b430a8603006e22043548d0b10ba019c43e833d007203bc3bc406790b2015631d86ec8073026443680b707de32f44064037806e0264436805d00b6016403b8da105c2180c43881cf0dd620cc03a807300e2019c40a82fb037e09ec16582c701660d640ac803910fa1cf454a839b10ba0c7c666835b053e023403c80f71d1a13c44308865013e34b423e8e330ad6133a01cc09910da185443a805d00b6016403b8da105c2180c438827b037e0b2c16381590e3a20cc033881510b2191401c86430f8a2b742f785b5176600d43b589450fb638ec3e083d300aa0da201cc05d00b6016403b8da104fa026443683251652281c14f85250b4635d4430403783be0264436861510ea017402d805900ee3684170860310e220cc03a807300e2019c01c8037102a06fc13d82cb058e02cc1ac8159072a0e7418f873d053e0a7443e8357011a01e40cb885905fa03d432187c510a22b744fd85b5127d077e04c886d0c2a21d403b860310e2073c37588811a1619d442e8ad700ea01cc1ca81df073901de3d8887900ee300403b82d1013221b403a807103662d9a3d8c07705a202644368619185a21943d88ac880ef026443680770f621864175887d185a2e044324077813221b4039807110f201dc30e86150c06215443a887119b22df475d8ab310c21b6443e81bf12a6214427882e901fa2844059885d1bdf0a04165495390b21914321853b1bde2b7436f85b512a612926f7c8590c8a14ec4198067102a19dc33c86ad0b4a16bc0a88d5296fb02644368cbd16fa34ce1e18ceb835a176a5bec86519d619cc03b809910da185443a860310e232f431986790cee20cc033881510c211f45be82e910a2256405e856f09a62d041e785e11e692df604c886d032206b473985db07de2df2675c077013221b466c860310e2187442a883300ce20540df8add0bde1b8471d83d105960b1c0ac80bd168221441ad82e91422217266cc09910da180c30a887110ea220433a887919b22adc4324cd980b2016c02e887110ea220433a8b471852125443a8ab310e2220433a8721197a34ca03bc879013221b403b886519b2220405b8ceb0786218427e828908fa0ba40d68dee99b302644368cd900ee219426b86d915932e0443e44d7813221b41e1803b876200dc01d8ac90abd01de14486e900ee0ec475d886100b6016402e847b092a30a429384a280ef01dc03884d69d77131407780991bb221b274fc35f18e1135e20183fd09ae2bf25c0c8590c76026443685d317020f0c4304def813221b42ec8def05692e0604c886d10b214ec31d8b809ce706b45c44e018e8e1c426f8c4910dd1371e2b3852b0b492b2629280ef159238026c1c2d7053d35a604782a09a9b06547874d3380b6017444086a91f4a18ca675c09910da33662e98cbd813221b431d865910b221f2634c31f1e1d319e2788402952b1cf419e8a94983b184c4d34c0185b621525edc09d05aa0a7a42cc8591d6e21825d3c2d515c52e0e04c886d0c360bd47cc4af98c362be25b7c57114852d9e30e81f496cb02a417682b4964306cc588c2e705612be627c8ae585f21bda512c1a70bb126be10c821503a921664d7805b00b2017438187010a5630a4374828b10b126be2d1870092df180c2fa485990ba0c9458b88588ecf063c374474f8e821bc2348c74b197912ee3a08cb4854f13ec4ff40998d22026444084bb054e21443a7874113fd1d3e153885109f612ea348c099110212ec15388510d221ce465a82f709f63e1a348c4bb013222043a084bb054e214404c888105ee26ba25dc09911021a4439e84ba8e5728941fd43cd879a17a225dc691054e214404c88810b72016c02c805d10fa1d3c31e872b1b4225bc168837f05e60e2442a819b100a09ec42e8af317ee21c43b38b1b0d362e5c150853b0b4630dc1d8808d097621824b7c74f10fa18f404c888100ea01cc572836f12dd2b9602e805b00b21cac6d0874f10fa18f473b885c8e571d3c43e863d054e214404c888100b6016402e82e916361c0c292852b0b460c7c614872b16dd28461b78ba68e9f1a4404c88810e8621d238bc4f709791bb610486328d2321e4153885100ea01cc376887d0d221c5c174874e938f12544e347178132220402e805b00b2368416b887d054e21444d782f30e2e21524d7c07500e600e401b8bdb073d1c5e3488099110220144d787028ddb21e402e805b00b22b946d08a1110aa16e437687110e2a18ec18f871694230a9c42882f300ba016c02c8ae51b420b5c2dc86ed15f2023402e805b00b2368413d8a1095f30164153885100e6) (ReplayFast.packedGroup 6 0x117431848598c761d0c399873108ca1a6442c805d11d205940d6839b0d8e1752258c491069e23c424988e71492231c373852b138624e45948b1b063e18ec45a88e9035a176c25882b6895f081402e434f8dce0d3c634834d095d31a624888b505ae124452488c70cd231a4479873d198531a64768863107e205464e44af98d20adc2578417926e1c621a7ceef092229244638417171e0d3c11781a30e261cf4002441789223bbc45a81950cd223b424988e71492231c431883f104211ec79a8f430e321c5431d873d18e623cc58789bf19c2277c19082ff082d3d0e45a81951a453cd62488eef1e4f0b5c45a4eef8922124c0d48b8f0db223cc639849114922cdc4634ecd8d4e1cc262ccecd06a60d5462c4ecd8dce0adc63484af13fa1c62524ca491ddd3a2e18d8ca582d20462524c6e714923d22634c6e701560ada524c31f09223b344748ca518d2124c4738a49068e270c4784a4994923cd2634c49109261b9c01f804118b606540c481ad1e8631a445a4ca589221b9c6528e8b11e23c9c31d8703063e3d26104836f06293d0e18a831b06ee0462793c6e70926124476688e9194a3c9c2ed83c51e6b08243198f5f0d421042794c33b0672010a793c195031206b445a836f18d20c52745cca50dce08247454f258c060192785c347068a010a62cc04313fa3162652c49111e6124c47388ed1d9a23a46528863107e208437382091e160d643918a130e4a19cc33a867d0afa25ec31988eb15de18ec70786590cb604744788b810e061c042fe85350372071c54b89af11413c2e1048315063a0c7c09b81191c1e01847af8f170bb606540d68f0f11693b367668eee9e0337043924eef892223cc24988e70dce31cc4ef872106b219cc6354ecd892208243738ecd1d1623c2766c2090922124c4738ecd17aa23b2766c6e71d9a1a5c34c885900ba1c0c1bb8bc09d9b239c3198ec38c7624e2652c49105ae22d416882dd11160cdc7a44a8b8e46284c5454037806e329275dc0371e853aae01b8f4a9c7b00dc7ac4e33806e3d72718c0371e9d388e01b8f5a931700dc4c54e21806e38c24fec03713f9383e01b8e3c97a300dc5e849d3806e274a706c0371c41293e01b8a4e972b00dc5ca4d61806e35824ccc037133129de01b8a7698b700dc62d4ca7806e329a629c03718a531ae01b8c6a98a300dc6284c1f806e307a5c7c037171d292601b8a48975700dc5d54bd7806e2f5a51ec037147919a601b866894f700dc53d42c3806e0b0a53ec03714f9253e01b894e896b00dc25a497d806e25f24bfc03712fd008e01b802292ef00dc4bb4043806e010a4a5c037129524de01b8936929b00dc4a64dd5843a3a4a6bac481090624b2685c19d1312087414e4d078c121a4c1ec85fa99df23f4776891c99d300dc2a685490085255601b895499b300dc0d98e290bb210dc7ac4cbd8dc20b2a1a0c037068132b6118822f0571327649886751bd22cdc228835f050231c47588ecc8f2f02941748c448f0311f425285a91b0a049c069817d01421e043cb4c9789be139c27880c8938f125429189c70a3604e45b34be182e22f82644c19b0b8d300601b87471331198e01b8663175a293a5c1c037078635cc2e985d90ff610e411780428c430bd43a586209703116c2084095928a1d4c04a81030115268e30889a296fb1a9c39b493b968e149c23f867512752d9e0b3811696a704b44a248618c46218259cc5090a06055c7554b2b8d2e1cba57ac37306e23682564c47d19612ace1af8281059d2abe70c88bc810f021c08541f1838e07c2225c7250e42140c123844b15152a5614088b094df158c2d24a63919e232c44e8e4f119928a6465819b11392846291851b0272045a4fdc03d0abd254e467863d119524f622985230a3604e4218855e88a7114c213847891032a24291851b027210d42af487d818e138243cc47d0dc921d62c788718d421cba436c6a30e6121961ef8b0683eb00840fa4861804207ca42ec25700b9216631e868b11d921563e1870090a30a0453148338dbe32b240ac1cf075d0136146804c8f6312447bd455b806e04d402145578aae00fc2ad45a3890a3222297c47f0a5d144e64c8c9c89af1b8479a43af8e3a00121abc00f1e0107f6007893c83bf0064719404d8e3a013207ac06b167103be4138ce8816f0ebc64b409980de383203bc0191c1d01d61d18e2280e708440fc406787fe1154201406594de017601b806480b700dc514405991c6247469288f080773754150403780ba016c02c80771b4200ec01b82d510a100de01d82d1013221b401b8d8b10f100ee02e805b00b201dc6d0809910da00dc43c8b5310c2186403382f710a209ec01d887d10b218ec2ea819515c500ee01b887900ce0bdc428803b013221b45a988610c32144c3a3807110ba01cc1bd80750e661bc42b084ef1596219203ac077000901ce01b88790e8e144c38a4071867a1c52033c09910da00dc43c861900ce392443e4067813221b461688650c322e0201dc037170621e201cc53b151d00de04c886d006e215430e803910c232f401d403980ba016c02c80771b420b5c04c886d006e215430e803910fa019c2928071032a32f42ea407180ba016c02c80771b4209ec04c886d155e0a72033c09910da187402e805b00b201dc6d0807500e2019c0ca81f50bb20bcc1d88b6d10a1))) (q (ReplayFast.packedGroup 6 0x400c2e450838d4e42060e485fca0ff06bc158507d92b2225a836ca7d076241b423d84931512182431186310d1638b43398f151196227456f88cca0db0ec483686230c122bf400288cb200626f4466507b864a0c3283cc68f0d1a017283bc35f12b541d62578632a0e707fc31b5071822241be68b8042a0d3146c83485209dbb0c4476e506d8d160c44832506b8a3a345c2ad4b6d91c214ec5b64a9584f62a52834c16b1fcd419e1af88d2a0cb1d0c398506383362302830c54b14fd417e17582b29fe30b5c45c4b1d840218da396c909122e2c7448e4467918609ec7f8431188ce0c44674872d06d60db4611505d8352407282dce1109c9416647888c11526225a81ec58b0d423012810c68b0c65300e2c38c02a03b0a1c80e431188ce1cb453f86030c2a408418885111ebd0c467f9850f0622103c31b83130a450c467f98310a0430dbc39650118b0e40b2396c72d20223fcc233903d0a2218c4301861520421aa281ec72d1fe640f40b883788a1f143c31884650d5140f639690111fe6119c1e1852507620fbc1f1861d06f205b42728afd206d1cb6233872d2079415e3a089ca8e5b143c3968630a0ab2ca4459505391a2414659488bea09b02bc15c503da07a40447f98467209a1444318904f8d423fda826cff3086a0dcc80a855f0272148c825c40f00b9412616d895a94f71d1c53d504791c611f447850458abe410e144903e96db238444a8b6d117d41064718ac311e140fe0a18145056d40860309020a07b0f0c808503b918e02f444350399e963ec281bc005206323147ed84a2a0572314472804d1165405639e8a7aa02340542338a7f205640442a58ce909261494814806100be40c2811c905121a16c4811503591a623c4819ca59123940c668b86a90c222bf400288d3205f254c3804c2383fe308c02e501189260d6430f86090c462bf400290111462231a815c46714fe33a41b983711a2e1a8402e501587c6125480a858720554056233902d02e2143c80a8378a05b12547ec502b87de137a814cff306f1409e7a582b2a04b13945b38522a047241448c8b1d122540860318378a03f2b0c46d43118d5218cc18886e8a03b0d0415b4fc99f92245a80dc3590ce61c8a80cc4930a3a3f9c7f04ffd920a246c48c8ffd1219405e16e888ea02b096431850138782010a808c8d505023fc2804d00911a535166a2891ca01f2d9c28f500d91a2246c02688be9e573cac450500b9e960ada804c04d118135ee6bd8816a00f3f6c4638959110d401600288d4937326e440e5003945222c2800c2d711853ffe7088fe701fd3ff670c89129f7f06a4119446788ce3efc7f78ff300b93fbe0b8816913e93efe2338fef1f7e173c7fc8ffd041218cc30186150d513ff614582550406064a7fcc37506ee01727dfcfbf1fdf119c1f183ef07623fbc30183c10c2a3fcc02e81711fe601740b4816d06b2139428e847b1ff23f747168ffb8e4a1c8c7e386751f953fe67f98ff786e601727fac8d1118a3a144434ff384b209443194ff1915e246c46182e1115e256c4884fef88ce0f1c5448feb007e045c28f8fed0a4212542cd4fed86e201727f5c17102d2147a7f4cfe5000a235446588cd1c32233a7f3c135022d3f9600288d29fc706940c94fe187de12f252ac27d14a91d9e3b385fc88cf103c2334fdf91be11f44764fc391be22f4501889288cf3f0c031806108ce0de27eec2c30e313f6e463847d11893f661f783e309bd119e2c583e307da1a842334fd78a76236a7eac2e91c7138b648e8e2d11c9322664488c29fa7171c4834fd18b8e2422644c8af191224227e7c91d0ada23c27e6c56d11d13f2e2b688ea9f9322bc48489111c9e230a7e3c9170ada23b27e2c1cd03253f0e2078f5e9f8315b44774fbf95123d7a7dec2b1056e0bb40574e17869e35ca655ce170dca0d946554fbb925a0b1a7dcc04318a310346284fb782ce033a7dac7531f670d6c1ae89289f6306cc17382b89f5f05e42d4815b01c13eb631e85c49f5709d430581f29da70a1c7694c1b983613027d4cac3094611fc4734f4f80863d2c7a741f1834a07c27d3c4351e950a1614286e49f4b1a6c5154fa389da366405484bd086a2e3c7108f9d835e0ae27ccc7b504c536660548d98997718142fa4105820a32ea7cbcb331f2716442c7805c8c9f00d43ff864e9f2313a45c14f8f8f1a042a7c5c9bb0e2a0d444fe4f87897e1fec0564f7b84d607aa7bcc6950bf93dde19487d886af02441ab4f6f8d3e1a7402e46958d261a5402e47a18f421daa7b6c34f09793da635087369ebb089c13b4f5b835a0ad27acc6a50d4e01727abc3d709c93d561b987309e9f02941594f4d8a6214227a5c34b0692010a7a4c47f199d3cd679a851c9e87124c4fa8f358a36044c2068042965b1d2c5964eef868a2f326fbc4f50c3e2dda661c7130e22154c7104c698e8e274a524c1a50561216647884b18e8e330a1a7c859092212c41a788f31492231c431883f08f631a4140835f1d620b1c53586e50bc62a2a634c93111e515f66f4857d18d2327633d857b0e4131a61b18d351bee2bbc7a8457d9bd234d43928a130afa2bbc4948f8f1ea1216616884910dce0b5c16e82db116a222c45080a912450d3e248834f11e2124c4738a49118e12c447687430a56270c49c8b29063e18ec45a885906e20dcc02e86970e5e) (q (ReplayFast.packedGroup 6 0x3d3e1748f4e9cdf1a3c73750b9822a42ca85bc40f0d1a18c2855c32b0e09099657787b504c927ee02089faa12315fc077501d837e227a28bd01d050e08848554311838a4242058c517086a0c4405890b59e522ffa53bc74714ed093e129824f0bf942ce7948318a1630a1c19b82eb215f0c54124839695472a8c44441e184d60e540f0825aa15b22cc0cd889ea1570d0418a508591da237c5658892973f2b744524b7f8e7e2dfa28bc0b106222e7c7af851720db0a2c8364b9f8162421479a820106222e7c058908506723cd2854c51b0a3a10a40898042a14f0a2c104805d063b045418e50a188c211942fe5063a0c622b2842d08509262a247af80b0a06f40dc46f508581620c441e08f5f0dce1464111c317063a088c19d8042a0db082418e50619c22138a80fc287066e3f52700c90711d23f5c80f4b1596ae2a9a1f6c6311b9e1aa2058c0b1210a0fb48308e0087db02c430680b10c3e0fb22cbc0630b2d0fb6842906d016218941f68fe8936706a415c43f39c32232a1f6cb17210a41b4058861f0c4a18347f480b1210a183430f83f307de0f1c53f906d007e2a2417583ed1366352c15849b385d62c5431b8495031226cc5c4500f8cea17ba611cadd11352c566e78c23162927fe80784e093670bac4ff838f13663b9407e506d862202c43a0906c94c7298c4585099837e1b5a836c7330b16163483650858c3202c283bcd7111b941067ec88f0a06f14ec48a4d718a76243a1f6c6e70a42320408b40b187da173c0588d710c06187430a90370a9614941d89041200a41ac8158005113a233433a84a3208b1b7c56e50418aa2253c2a5843506a60a2482082b105d202ba81bc3ed202a35c2808c67915dd35c61f6860307da18548088d71121a246c4898675206324c44684d71a02202c41f683ef086a14942e783b107c60f0c30e9031206e3f946b885612087001480288cd148a233a6b8c4e501662a5463a908b1ae2227459188cc9ae32ca46b888c2a06f10d48225031a06e40c4820808d0956239446e8cfb11bd4106144900aa02302c41f683c3086a173c1d8855f2022149481890411652410c84c40b187da02c438c83c1058541be15a8385056d2c467a58b10a0d7233c02688bc93b312544ec502d91a614ec4624ee582de3b927e1cfc112353b960b3851e9a7334e44724af1a12e1c82058c3ed0c2a0fb430180b083cb3bdc0f2839a8267029c25e40b1a0d602c41f685cf062218741e0874d20de04cc5788c23881e3b92578c31107da173c058906b0c3a1d341e0906f0266308c2b086e9051241d457890049f6f0a0416d907698470fb430e83f307de0c4428e902d1f6e3f9c08b8be721422bf417d41338dce3f0c031840f1dc6308c3188637210a147c13b8132a0df018402f86a9187a0e6c0bf906e9f8712bc7e14ee3881e3b8a852c56d118d41ae05883ed063e0f0c30e83c11e9640ac7228fe49f8718cc42e81929dbb0c341838155021902c61f690150161363e475895911212d1635d82170d6902c6188906b0b1a305c05886e7168a1cda5b6c30d1b1e0c225a2c05f07da173c30e83c11f8a18bc0ff851f1407044402140f7918e3f6459440b1a0d6163428e81111d1e10a41f68edd20e219cc0b3815f0dd22bf413c83c30852010c105851d02020ec45a280b107de0fcc30e80f714062db463a90a31f86426419288c51c5e231a7e1cff5061a0c24382823f03f23f643d58fc31bd6374276ec58d1db9428e4db881a97cf04dc5f3413382660e6a835c3111dc241aa789c1411e2542860c180f6a13322d471788b2a0db2e743984fd98a76235a5cec6a300b92d162c38fd887db41b41f69061173a124c3888719078e2a2418f803f07de0fcc84c806100be18c45a286a9069a0e241c78611016203fc54a80051feb3fd4458509f8b8e170c320909d8f42067a84dc4a7025e128a84ccb9d09260f1c01f8a8907da418431890850c6d423662b805c9c5b10347ee4d578182077a626c8f311ca2b2c44c4b9d87da41845ce83bf1fb92e768308a89189a146a5a2c3ed20c226ea1f6d06d07620fb42498a7f078e2a2401f83ef07e618c431b8dcf210a01840c481f709261b9c23d8e2d0c4e1aa42c6851f0202057c0b38b45016202bc17380fc968b03dc84c8a95168a238c4608d57112d2d168468b451fae14ec5ce509985ce0ad2716c673092a124c23d869b1c5a1c8449587231f8e419c31e8b1b0b3a1ad2842c117095e119428f4dcf8c62094c31b492b9262232a1f6d06d07624214308892b0ac20fb46e7872d212f40f433a9095966e233a81ecb371199373e390872d9212373c39643ed87c60fb481e892b0b1a41aa847cd83117141ae02e86a320e9313653f83c7151200fc6264a0391e2238c4608a03112d2d168468fd70b86254c37f830c925741b48428611125622041df83e307de41ac29284b719d22d1484a8289211d42568469093922a23c44878c0f123942460d18192a0d7146c20784bd203241ac844c05f0d5124ae842888107e60c44495908919d1423e0d7900aa11b422c61c8b1b1195422e4678b291179422639986e91ee709bc0c881a3031e3dcc11950878c7a39da495c51d210a0fbc44083f3097a40640b3815f15fa24ac2db5085a0da0c441d8862707c6421460b8c0d17f616343948f0d0c66093c02e508595fa3f9400289531196) (ReplayFast.packedGroup 6 0x32e43ba88a71f9613a42b98571121e209c422886f092602c453a88cd000a372c70687fb09722244021852505ca082c380864701de33246af872294eb15847e584e91972124c6288f290d8a1b1c346868f00ba29d42704cb98caa103423b83bf0a9210ea3bac2170ac21dd432b8ce92186156c2d88aed1d451dd605882170eea22b42b688a109d215cc2b88853106e20642498ead16ae24a45a0899f197222746e589450ff6082c0214cb98b6231443398f9f0e4617a486e87c9857e1b923bac0b10b62119c10b86ab21e243842d890e90eb61c8c3ba80051fca35644588869176615cc65c47758e4619cc0de85b121d21d6c2b090f70a4a33a410587751a8e1f223bace0d0ac23f3c44b84e905ca1dd23e4ca131d5a1c142b9892915de1f244a250f1a1e231462b090f31e520a2c62850f793ea3a8c8388fe6a1e7345c7a14c5199d208048798634842f119c10b8c51120229f448788dd104e211443786ab1ae22dcc75b87210e4a0ecc3238649048e3dc2628ca7d18a1347e29284a30b4a106c68f867f21eb11042f44d1f8a4a253c25285a90b4a082c68f50f38a2a0c6a79ace210e31314610b84670d563144412886b1086236c4838fd716e63adc38287211486169410e8681083e3dc2628c2170d56314440c883710a6227c4568b731d5a3adc5ab8a430c923dc2628c2171932085c3558c51107a238c40f8ead16e621a40de8a431ee139766e58cc898a3085c39086731cba00fc6284e5d842e1c941ac8e5d1e6a42d47f24f3586b2370c8334e5d8b6243a43ad8e5c9b5b15146d64e5d9d5a3cd48714dc386820a1c3fec317062a044c875421794fa1ff4355821710de211441388a711ba243c6b88eb70ae215cc38286470c92370c72882db1a833504391823904860752728c5c10956128c0968aa89b8721144378aef0f9203ba10bc7fd0d56085c40c883710a6227c45685710ae614ec7568eb716ae19244948aef1aba25143f38e5c842f1ff416d82169abb15c42b9853b15de360438287c98fce04a423885ae842f1aac6e1887b11c635743e48199042e39426e1cdc310d23ab40de85b121d21d6c2b8857312522bbc4a287e70a8211c438281290b5d35760de85b121d21d6c2b88d5ca1e319cc56e41bd837a1a047cf50ef884a170a876c06d00d206fc0ed50eb8402010a756c6471d5a2c02874c019002e17b279ac5b121be21a43ad819b1f12171c54b876b076e334476d87569ab3215c1708de48ffb119c48088a514fa1ff25a9c94f1e691ff648388db108621ac41287fd0dbe2ff47eb85710ae63adc38284a3094a24a410e842316a52ff63408bfc8ffb236c421886b104a1aac7eb85710ae63adc382821d15ba1a0402b89290ffa356432550e7881a10ea872c4230e013e261968f889aef14fc6bb4aed87622bb405850e39d6e14ec5b98da51baa1c123bac1bf0bda1dd416650e18e3e2b726aec5731ab9437e1dc86470b85437622684c707560f4a86dc53b1766254449f4cb98cfe32e271ec0b301c1119e2e584670cb238f42ed50d7869a06d44a787789c7b19640c48637081a3f740d5894e98f30b4486b8c6095d724c4467496985ba2212233caeb123a119c46a85cb12d238f4173828918f138f648d88c320023e524b4c46715d6235414089691236247448b8911109a20bc43f88af05b6256c1ae835b1c7a19dc86ccaef1ba143462a28543152d38f648881bf05b6235414082cb12b60d6c1ae882f10fe2b742f785b5079238f46ab88f29c7b02cc48b88d5109a20bc43f8dd1128202d471e889895d72bac4868969122619d423390309c7b125427884e29c1b13dc4904c79836638342ed4aeba1a2119c4b485cb0c3a31e457545cd8b9a196c71e50d7814a0ae263ccc791262425c228871f050236a4675863b1c1e1974380811d1692435c33a867d114e237416d85431d6203ba86bc8a92092242a86ac5b50bd12bae46688cf113a1aa433a8add0dc22baa490c4931241434623389690c3a4342869c4e707ce1382868d06b152a31d4575804d1ac624c2575c83b10b6233444e867515ba06fc7bf8eb10e4216d416585ef099a11345754f959cee3e544c650bd84c61aea603c63b1d6d25a623385cb0ca225a4675891d11aa185c32885cb118609f419285db123622bc46182e1180d25a632885cb19d625a25a4c493015642f24b4c4670ca225a448c88bf11a209f4192835f169137e60978df896930c1c39181f7169125a623386510c2e172c4b450cf864a09f418350cb9c762d026e4c1bd1b9125a686589691199432e865893092d32a5463a90a31076216c44e88b1037e256c165836512d2432e339880c92d31c842f585ef00ee16d43a9807912d20a82354c2db1139172e2e580b088cf1aa42e6865b1c1e119c0898287068240fc18d862d2195119e3548e0f0cba196c30a85b90c3a044c31d8467219b3ca4865862d218b0a2c18d44678a4a05142a6874d219a119c1ac90c51e46092413b50cd8e0220b4425890f115a230448a88e30cea06fc56e86b5106617ba865c5210dce4326104831aa18f3cd428f86e70c5a0c6a112c339044a0c52862c3970736060c17d50c399d227d2860c58b165542fe2068f5e8d5318541458f5f041242fc206840f0c6606ac02186a902263fcc83650bf9ebe08240c9840f0c66095c35450bd99d2130285dc0b10bb5)))) (q (q (ReplayFast.packedGroup 6 0x22ec2b88573163614fc2a08e1f1efe03ba10bc8bd1216245410b890b122a211c41488731d5a387c5d987210e4a290c664867306b231ac4674217908e20a443985710ae63ab470f8216867f1254173833f08e22b446cc8e5b948a243a6ccc4e90c7a2c6c29284bd09721c0c05583bf063e44640214ad188e229147df4abb85123e9a238c8731052211c48a890b0b6211c44498ead16e6440c5ab8a43157511c648585b1108e20a4439828d1d5a2bb48718d9911bd0cfe5688471067e3576487863d0ae215cc58d859d0a7e150435e86b50e0608ec10a80ee867f0b9c1468495098a073c2d886751c3220b4425887b112e15c42b98aed19e228ec51989311aba234c47184e9067e33a425c4d5d8b6207046a98b41005e267c84f83b707a511c64398829108e245448588930b6215c42b98ead22062d5c57787e7152e11c42a08e5a95a3125401082891f4e3efc2d884f10ac212546ae8aed147624f45684d5d92162d5c6ae4fa79b3244547d38fd49abb242c2d88915108e20a443980d11d5a2bb46cc8c8922063572870c90f1cee1c8439288cd1ef719cc1ac8c6a838b07147bd4aa185ae2a8286dc2dd11253f8610481929f7f242c480890f1ca323746b88b1a9913237c70c88e28f0323b470c88f0837b29f431181bc84e301fc05141bd837a24742338909122216c413888d5000a1e048898aed1d4602ac65c8bd71e963f8402147819ca22352138c467037a22bc48e82710ac2242448885b1123620bc43f878109323224461819b05c2396431d86470c92171c7df88f31b7e2f2c5d44fbf8b121b12644c909122216c4143833717c23efc5768dd70b361174232897a8f0309c42b08467037a244448d88e50a7616a46448287066e2f848858287066e2f841468561141a0d641b582db037e01741668585029a1e04479427194fa09c2363c27b0fc509c623381bd121224442d8891d21b62354888911715da1b1c4618e77165218ec292827121c11b1e23381bd121224442d8911715da444486d86c705ce33a41a49119851241fa88bc1bd2222436c46a8467121224442d8800522262bb4363cea3015632e47a58bd70d8d445627b8f66a22706f4002891d0a4a33a413983490e0218ec7065111837a436c46a891d08ce3946472853b1ca21c127e8c2dd113139464728dcb121224442d890df105e21fc1938a970e0221347288fd1221f0edc142ccd1050a2502886c3c91895436e8868f290caa42fa644c9090b62437c461884d105e21fc70f862319120edc86d4fbf8a9a33a45eb82011f7e0c6a87bc33722193efe28a90728d8f124c28d840d13ea02c487b86c70c5e3a8c7df855aa21b08241458bff063605a4885c11317ae1b1268ac1711a2944261288316a20f045c28f47e38fc61b92882c293094d440e32485c504321c0a3fecf290ff939766938e5ca20307047cf4aa98956128c04f8aa8a1ff124c25c433f867e06bc14382b09a4f192469341bd8c4606f2870c49319d2430c28d840d0ab63a8a6afce1f152d1b1685b86c500b9356614481a51f791b16347907484e327d4138803d008202c408b907102d2057c3ba86c5073a0bcc7968ea28eeb068c0ff8232842f2ecc58a41bd8eea194c10b8d5908ce1dd4482890d0cae2f5c0de8b3711a106f646888ab037a29d400241bd91a224642d88877109220ac47085710ae6437c43481bc9ab3085c3ba865717ae19546af8ce91ab1357e48c863b0fd33adc470477594fa085c870900d042e43843f48d5f197215840028fc311a21dd479490f9a19a2ffa3f4c21721c222fc48c8467120a24342d888ab10ee212441586ab11c243e429d90df10d21fa2635c28b18d51fa65d98a430e4200d44a286810fd224a423890fd9dbe16aa87cc561000a3f0c4688775219a43ce7af8bff081a3ca2870c2170162438487988d121f22cda55dc035128a1fa455d50fb8cfe0f442f44abb925211c455d50f99f86375c1448ce903fe06a468b81930d1e0732879ccb91b8642dc86650f19b7e0eea870c2171232119c482890d1156238487088d121e2290c43485b121be21dc424882b1cba1c92878c217121a119c48288ab123223842d8886921c2234486f8877109220ac2b88573037b06f44948dcb128943868788ad521c143c62b08fc30eea4334870d0bf1b8543361b58c5186da01723bac68d08ea0f5c602421788ce085c65c877518a218ec329865717ae241c6748a75117239dc6ac88ca98a3119c3ba8217219a00144658d5f08ce1dd48668217000a232c65c8c510ce61c8c1ac90b49e8733a47a150cd8eea119c10b80b11972433439283591b862cdc46550cd99723d2c7e68dd719d23f861398e0d83fe3efa3bac2170cd2085c65c87750cae2f5c6748a75000a38346ac88cc9c1b29d40028ce90c7616c46ac88b11cb222726acc113219929d66748493169202ac7f047758eea085c65c8a751ab200146af88cc9ab31c941ac8dc3207929d6355821719721dd40588a75115a3564002889d1abf1c941ac8e0c9ab3214c41b881916e63ab45ab8a431ee2082c5a4804294eb119c355821719721dd46af86ab1ab21c941ac8e0d1fca06f42d890e90eb629d2706ccb92169357e2d8875b21d206f439283591b86419c64c8a7590d23ab45218b731ee11dd610b8cb9092615843ba8fcb09d229d432b8ce92186156c25e4a75842e) (q (ReplayFast.packedGroup 6 0x253c1618f70817702ec48681bd122619d405f88951e4222fc0f283e5126e19842a880371342238406b8fc10e41035e249867509d212f42db80d713e9268608e863b0b6221dc42489a111a232bc2418ad98b622b624d0c113218e15844d08acb11dd268624a8a010a42433473a43e583ca02c41f284930a963a8c54e8fdd081a41a21f2c0bb121a16c479088bf03ca23844d08a9d11a20f940f04ad9931207f42e149a1817624340de89130cea07942338627164e40c20f0c8ef028311f465740bb9e422eec45d80bf112206f448581e508763bdc31d8b0f15b2237424980bb0e4215847e5851d09d234c205dc1e5177606f421d84670c4e3c8405f8ef711762244485863b161e2b6446e8493126e0474422886f0ce619f45f186df0b6602ec47584e9097a16dc0a0813b13ea38fc29085610b1218b4392805d06b2078205dcf53017626825f1c8bb161e209c42285c515da170c0ce8dd71d463f2c2db89f51c7e166c0a48dbb17c603ba56cc661126e0b8c4858827108a21bc68f88cd129a044c863856104f62b647548e8515c608646a94d318b6e12f25ddc467037a189c0f28f21087618ec0e78937023a3e9c69886750b621d6c4c48b011bd61ad449790e914760674236803507421f4c3ed83bb17760f4a698c1bd08ce189c0e781e51e4202fc21d863b126e04747d385b11dee21cc414884715da2c0469884931d46375c2db81411f8e23b44fa8e3f0a4236fc87d859b0c5a395c4678caf1ff612246b24d318c76224c2e2819d05c6211c4148873126e047437e88df1a620ee40fe82fd0ede38243df83349f4f16c445e8d6310ae206c2e286b719e2084c84e4ef78cc2253a68fc2e304fa283c6f48a9f1cfa3a1457182191a5910ee05881bd08763bdc2068d1f21cd3bde0f2843b1fb90f9621d80b1017e079424a8fdd081a439c29083e507ea4182698c8731052211c45e889311be233c171809d04fa1b943f1829f0902120c0ce83230eae07f43b58539095510ee0f2894f0a9e119c0de843b0c4d2f1e45882e3110d2eee4c481fd01823492593c33d14ba253a395ccaf11a102fe23381bd0c4e079405f890b108a21bc17980d1164e0fd427b83ef09e223747e588eb08fa134439580b3177624dc0c181e7011a129c1db8e7d1ff61c847a981591ded2eee8738fdc964f242c179802101a22f1c7e588eb0e562eec0588aed126e1b7c0c18b26977743fc46e8acd08fa02cc26780fd079205d45dd472b904e14942a5894f11ba082c3954bc785e6008424a8bc70cbe24dc2a8818301fe03f40538135140234c25e3c49505e600845e38719067a0b0c1a8840d0a4241a45b380fa978f153c4a7843b8586297205fc0bf08ce06f431381e505e6008421d83f507de28cc0dc8bc70c763e9c161854f21cd3e9e7d38718978f19d45e389889f4f253c7b8c66114b93b2e49888c68e5715b46928abd0b52049c289443b837a079421d80bf08ce06f431380210e5618ec7d34d3188f2148428e8a891d951cae395871903c91cae05f8467037a189c0f282f30042153c4a7866104de28cc39581b908a611e40f58459031218d205fc467037a189c0f28f21017e10ee16180370a9e1034058843b1a3f11cc1f640bf817e347c2788fc70e41347e05f85b105e6008468f865f126e060c07f80fd014e04d405988df15da17a469283c911da0fec50084789a3f02c438c85b10a9e253c1378f9f0bd206e41e481eb07f60624229847908b218d205fc8bd108e20a443985b10cfe1a0469884f709e2237c7e388ed1fbe347c6468d250e3218ec49b85c5160204740ce81fd128a02fc4944d318d0219fc33988bd108e20a443985b105e6008485e87190c7624dc08e818301fe023405388df0b8a06746988b010ae60ee47b850bd929e198468b509f89ee12e238bc54f0e2108b62498716845308b411481ea9f4f19d435a84690e5716c433a8aed0e553c860f28467037a36643134ef78cfa26826ccc2e7034a0d3414d4d5d85ce0d342a5894f0aa206bc8264a5d84de1dd2396c3591ec107960f28467037a242448b891d122216c43138a5d118618f4417887f0e5a28240ce8d54975708241458193037217ac8008673058e0d645d54d558e060a3c7904a5d922e242448e863d122216c41738fad032a29743814bc1995a33a2238ceb711c9085e1ac8bc083cb06f423382171206240433a81e51f9a1c820f2c467042e06f431381e51172241c48189010cea210c4358825039e34ac5d987211cfa15cc7bf833f80ae36ec3dc90bc83cb12542338217120e06f448189010cea1d3431387210e4615cc1ac833f12560cdc5068bcf03c90cfe73e828d0cea210c43588251576236c7eb8eb70e0a3dfc49886431baa04b46aa8928842f06f410b833f08e2366470c863d10de209c45d8fcb11d61c843928e7d0e022ecc70f867d0a7e2a5c0778ba102b2134426a848707a911c623381bd0c4e0b9c10b833f1b32386431e847110de21144138d5d0e4a39f4380870306b214fc18f8e5d1dee23345e78a0c9b33243c664cfcf148911c670c863d1f7e1c04249852522290cfe4398829108e24544858fc711da16c47568b73220643ec5ab8f70842f119c0de8627067e085c2388e5b1c3218f487088ba88e311c4425887b121e23042d886750ae215cc13d8f9f03822d044cf8a3b15a3437437244719c32) (ReplayFast.packedGroup 6 0x22fa2e6c1b10465024e36580bb202a1b2c2e58093017624643f486e7092623845a485cd0d4614ec82981cd19d606b431581928b9b024c3f4849311c21b9c48c86cb0b9602ec397873706fe20342e689f58a76414a3f4c6cb0b9602ec5f189350a3a146c20687e90d46017408889f48fd302ec5f1851b081a147449a86cb0fd2383c0888bbb00b92f8e04989190a4a2bf48294bbb86e21cda5acd05312312d2630e86ca93eb010c0d58d0c8a23253c288866120e50f9604f83e48d9702ec27386ca8fd341c483a46cb8126241421d8913123218f436584930fd11b2e04989050876244c48c863d0c4e02ec4fa851d0a3610345a488bf0fd23d2c1738bbb0d960dcc0af83f69693024c482843b1226246431e8e7711a127d604989050876244c5ac8918901f19bc0d585da8f3b253c384862f836a176a157c2af0e31024e04980bb09cf1cf44cc43e9884243ba11ec8b90b6222ea074c6a11831032e215851c812708f433980cb121e024c30e88ad01761a84351805d0292234c43d882d0b9618bc478828105b606fc4ad82cb0bde0d6c6ab40cb89ce024c30e823d01761a8c35085cb087618bc02e83e90bb606247ae8637081a1e742888519035606b40218c75019640b47ca8dc281971c141b9817f063e05cc1ca814701d2032a3cec18b0dd118be24a90d30dd201740b38523031618a42ed44e78126187411e80bb0d461a8433985cb09ce18bc478882d109621ec48788d300ba22b40a48281037e0b6c56e82cb18e21b7c060835b07e918be05d80930b9608f435086a300ba124c37483e90316176a273c49309d2434c6f884bf0ff60a2402e80c701590fa631d8e0f0c521c0408885250a3d08f604985cb047a139c21d862f115a0b6c48781bf11a60a0443d884b105a238c1f4895b11e20d741ad847d0596030437283f58b6a1d4c0ef8d91099d08f611e83f5169118be30e809289cf02ec2738e8f081e18e431881f70c763bd43808525205a147c1408101061d0fa624a83e907ae24f460243e9817612541f444e7812602ec2e5862f0e6d0fd6249823d1ae627d41fa84e68c5f05a411ec54d0479139e0888e0f21ce41c21f4cbe317bd096620787ea847b383c406422984b23fda0cfc47d16b902fe207880e812702ec04980958e661cbc12c904e812710ec0498ed70c4e02ec0cf86730d4608a448a882d109621ec487890711a6238c02e85b11f3e33c40a485e9017e0a040e0879d11e211f41e883cf125225b404a86410b8a084c35b40bf879216c4790852511c6234c43d884b092a271c273840d018e157c44b8281023a050c0a282dd1ca2230405f809d1cc108a621d8ed7012602ec0cf86a30ce6189c1f4822900ba0524317879d047a40dc7eb8d350b621d6c31e90e90e0608dc35a81311b7508f611e87048f3b125428e816721a518be816902e8453149433987050c5e08a411ec329064e1c0411e879d10d6240c70086430ed61f3c1de83a7074217a23cec5b10c7a0cfa317c5250e0a0c7c3518673092a434c02e81670a461034317855f028608a459487010f3a22e4728c2e7034a0ae23cec63d1f3e422c0dc82891fc5067e76b819e87d3242c7288900867f3f7c65842299196233c75c88c4833f3a3c05d410386e61cda049c49309323b5c21d8627039e02ec1f48229122a243c4698c03020627d428d840d0e6e19cc351805d02920444021820b0125040e48783e911a6245424c81cf19d2082c74786730d4601740a4809391e2241c2d885e9079e0f446788f9f10f6212c4168281038225b4496833f15de1224081879d0f96022c1dd8093033e3f4a747cc030e6d08a605d843b0c4e3b5c2498c030452242c48088cd0c7a2c6c29287031cee27d428d831f1176103417391150d962f3c1fbc26f072908a624987370ce61a8c02e8f7113ea3a3c088840d0c5218bc02180b1034609bc119831f07120d2411481b9152a3e7c2f5882510d6210c48188cb11723fc484785b51ba23c6424d422984520fdc25c4f718a4a26042928705063e29746744c0386e23fda1f4c49309d2434c60183e917c62f7c351805d02ce148c86186291ee637c25f1c37117c60172790c8d311c62b244784ed780c210ec05d86a1081e3b5c4078ef7807e10e48834ed7881e02ec35086309d0b1a641b887349c7f231480e8c709547237480e8aa29b8714ec459416993ea3a8c0b48fe69acb1a643984d5397ae42da61ac2db037e0a0461a4d3185c2201268fc487091225025f1c58702da434a1bac37518d52eee80c8b49892614747f384c094eb00f45a446cb94ea010a21dc0bb08761b2c5d1c68b03ca1cc48608fec95db0dbc6e144678b0e1cba21dc0bb0d161d0c36281e586e6163439a41bd863e0cf414f827d11a902ee05d8467121224442d881bd122e2134417887f03ca189c0e78f21118610ec31d8937023a154405f88e509262d4c2e2819d046e2bb46eb84c10b6e27d471f859b029236ec35a86bd0cee2e8a5a9c0a7045902fe2d880be846f19e47cf82370d6d2c3e31f8b0f152d2c9e54f8a96961f0a8466885c1094d1e6e33c86ad0f3624a24d0c5b10fc50f9604b81fc81af18fc55440bf95b209fc76b40bb8176119c0de81e51202240c33a80bf0cc21c842b08fcd092a2d4c49540bf88ce06f431381e5017602fc48089030cea1c842b08fcd092a38b428d40bf8a9e))) (q (q (ReplayFast.packedGroup 6 0x3adc48083b10c7633aa287c0f70282165c600819f0ac216c44368b95123a241c7e982eb0a1d2e5607b8597028235942d88b951ae6232a5cac86d172a35ce17586191c45359607b8597028216c46b28c1d1195359607b8597028221b42d88c1d11d22964484450f8ca23f7c30985d30b360f040b88f4b1d7505060cf88b1116a050428788c31ac62ada2cbc19f0ac2165c8888d13a07a24422cbc59710da2b4c8278a7710da2b4c0cf8561205e21b40cf85611a262cdc4794d1390da2b4c6898ac90c32431a689ca591ae52b4e30f89a693eb3af444b486da222067a2cbc19f0ac222c40a088bd0b2e29144614597833e143e2c5858d0e822bd44368da0828305042c5858d1aca36820f0c6e515a625aa07bc0f711a2243447090e103c216c448289f50b2e438c32c8a7d1dc60fb42878e2c93eb2414146901513ea2462608c6a30e8609b45eec6511a25078607b81e0977f0bd45df46918cb2242207bd0e101ee300434888cd2066243a348c561051a16c48888c0117ba235446587210cea233c309869097bb4444608828d000a2f742b08a07205f3f4c48e4bdd97ba235a608c28d0283187c002874b05ea09d4608859b02e21da207bc0f711ba23ac0a088cc81ef43842b080f7222240bc4798a4511d940be88880f70ac240bc889911705ee30044698d8b07e5445e5658886a2270504817d111051a40ac5eecbdd051a40ba888c58d0b161d0487fc05d1fcf0dc443640f78ac203dc46388c51596221c75ec2f709f63af207bca7d21fe03dc7f3510b9522226207bc14101ee23c2883c95911313f9e7f388d6a1ff162c2c6805d1acb0dc439f8d6497bb13ec010862518da166c0b7816517b92dde30f84fb16ed43ee4a88ad8886710cc23c50ef890e1b92873c26f036207d2870c19f11c223444868093051a43842d8890521c6405432c9097000a174c1e081b1129e3f72871ca07123143860cf81e191c207844684a3f88ee28fa857c09f0a7a12927fdcc8d1f4625146848ff3813e12927d1c641033a26226aac00f1aa90fd636f83f49ea334d47a84f4d8e3a3fea331c6150cc51e5e1a58796945f0bb47d1446788fe3d32128c69b08ce2fec517872f0b22017412886391fe610b402d8b810bf93eee16480c301823eea6d2cc991b492c3e3208b0e809f11440274f059e6e3c1268ccdeb1a3120ce00c883297373cdc5cd49ff892a27fa132c06d04c940961b590ae9fff059c7ff4815892a40923cec28d102919b63ce866ca1630dac8584c7998f231d228bc0410a2d3e8e2488fa294df149c53749c78b0e271a5a9c54d16a52aee2488aba86eb1a8c1ba507b84fa41ea742c7431d093d6e2a590fe9e8f0a247ad4eab82be3d1a118c2311d55434e0618acc83eb0bcc0fa50b7925e0ef21e6cd0b15b218fc6968a970cee0f344a050978cb21752830c677125140c639085e110f13f7e32890b69de701ec5b6419f9802067a765c3c91de53afe75f88848fab3f7c47688931f8e2562114c7d511ad067e11484950126067c17582f51d96347481886f109be1d2c1e48f19200a001433a889d037e17ba818c4ef04513b2e049874113d1067e0cf8c2d0453024c11482eb1dd24184849809304520bac7749061206223ac47688f30cea3b2a818d09720c240c2863c2eb1dd2239485ed0bd11ad388e0d68e22a17b296446250978126067c11482eb1dd2418448888d51a72239448b90971b16226284bc28110fe2134417853b0dca2af46e885b5211302444a0507385123362830c093134e08a2819d077165140be47288b30fd22a4c44442298452234c4788095206508a61148095205e413e463903111a940be8179041165222d2817c09514b240ba818c56d212e2ada817c8e5140e230a7f3ca5911c908a60cf809304521a4632885d30d223f9c0028887118a40668168fdb1fdb2a3c4584fe78e96188413a83eb0db91a4627d86909fc70bdc37942f985f2362a0cfc095033d2f8e61c908a92eb236c4598805113d08a639f89750e664304114419f833e2f8c70ac2eb05ea3fa25f1cbe3033e3efa644c27d05aa38525f1c19f19122f8c6644fd39dea1c82644c09313992f8e0cf83f3172b2f8c6b949a59912236a0cfc0930e963f4c4d282f505ee34744f4902b033e14ec5ca49a5812626927e9c093134d3f0609a80ae9f4f0c2c457496b84f21b8c4b582b29ac310e421886dc972b40ac0028fdb11622a3c443419f91e22a540cf89068cdb35843368e2081272e5460080929a3b00144664a7794ee1d1c1758d1d148e253c15380af19592e56049809517293dce27a90569833013445d4b95983224444668093172a22ec312804c972b2c5c049861918322e547df4c198126186460c809501253066049862518313dc616988049e3341ac48b4ef5922a19d448e4ed7920619d44844e8f80c24222739c4390ce1306660c8b951fd138067078cea9beb24ac4844c19962e024c30c8c189b870a247394c199832364624a8afc87e70fcc46a4c1998322e54049809519932454664891c9ae735cc4844c199832024c6c88095121136465ca8c19012635cc04ac741012935ce48b8eb911c930665ca8be307e70fcc4674be397c630167e68b3697c71c7470c8fc7166d2e5630f8092969337d44504b3f94b22282406cb3f00091fa61af88c48e2f124c2a58b948cdb19b438b46cb85a6) (ReplayFast.packedGroup 6 0xc9484741698126124c27b84bf07f2100c07384e107bd045e0fd84930a361474206897314ea010c08b8aed02d2305c14481a903fe2c447e2411780be0dd408b497383f6427a286c8cb111e23a4188cae11ba107ee0fd89550d4614320fdd1170b0e124c61b8973222a29d47519069081a114c62780431a1a16342c588711c6201740fd8289062125ce4b98954944b187451249738d46445c2498ea3011a12e427b88711ece16342c585870ac225cc3748279223e3cb42579075031e062c31d85d90c3a449c08e823518f2428c64c837104b6097489288bd1072221445888c1116a374468f8958a24b306c150912504321af4895912d002e1b5c41f512da25a39dc4638dbb0df6053c4ae512d91a623c46dd835d12b944ae44b8e77110d44a648788bb1cee23324b9c6a31ece16342c5897292d30b5c4b44973892612e427b8ea30b6e25cc88f5127917e234448c8c89112925ce01e897320e930de34d849309721ba40c78c36a22f162c88b4c2585e6309284fc493213e323a892c915117a0c94467512382f236ea890c4210836169288ed11d121d38c63138e30a23f124c25c8f1d1d45447648588bb119a421c48050718a361474206811117ae41c2686c1b51a19442e1b98bde95c302f416e8e0b15c1323e2498c8ea1df39dc594863b0a4a18c428e840d20e12eee3518bba9ee316d48774f678e7a274a76ec1f71db92b162348ac49e7706ac2ea4cd981520ae2176c2ed19b12df648388c11cb222b212cc69b182e33a412c8ff706e22df238bc73d0e2d2f063a18f3a9243241448c88ab11a23dc445f42f187be1e02058c4f909263d9c05482f1178213e4178892101621bda591c281017a2c8a884c4f5177d26ae30c89aa90e31d048848fe700ba162c4384b2385b22c8a884c7410b1a3cfa7a2c69f1e8943fe34f8638a17f31c446750b98e820dbc5fd47f785e21fda83bc46108ca17ca549c8b911d22a4c447504391e6230c54988989c5b239488588f28caf080432b863292ef25dc0cf840f0d3a25ea4bbce2d033e0db402d860d033d016e42e805b12ee17d24f9c74713e538b60cf9077033e38b482150b18e8e01c2853c27b117141de34e8c6aa08731ac7f4c69f00b93f7e46d88e912123f346d8485d8bf221742f94ebf84920c525bdcb7b112d3a4646588cd11aa233c70c88d29cdf08047078636934b26944754bdb84f62f6a5bdc8911126386444741e38bb208bc2e9419f83c62c0c2c38b7b033d38561b787329607078c581819f0ac212546008b2d1cde38544f18afd1fd139be61682eb05ea410a6abc9170c7a2422557c8bb1186230455788b897d300fc01e867096ff2094421886b154d2c0e0f1849515d12b4e460827b11822e9c44b4ab5a2120c6a551c481197e12aa53bc7d307791e0620083ff085e11e2309c551129e27f45f441e38dd603dc0f1874106de1ccc748858b21fd078e0f186eb01ee1e0430990f71169184e0f1878111d6184c47485b111ae09ec4c288a103360b4c3f1478183c6184c47488f311d630043c0461383c61bac07b8a770c263f7c3288e6f0baa01740c4911106da42e253bd0bf11e5078e53b8ad303c529ee1ac8a3094ef078c37580f716fe29ec0f18a7d14ee237445d8901121e41dc23e8d5694ef078c37580f714ee0334459889f05a609ec75e8aa294ef078c53d8a770b6211f475e8adb1d7e230a53bc9090ada2b2c75e888e930b1d2c58141e38dd603dc4c28c2b066e0bac53b874106de3ba4858839703c63d7253bc98505d61bac07b8287066e0acc0468a7b14ee2ad47e4c14120ee2af255aca7b130a29dc0a082eb0dd603dc14383370566023455a8fc8a127242476b8ab69f93261453b86eb01ee0a1c19b8c2b123a3f3c77a8189062a0d643934c0f9596225a4c2c6eb01ee2e9453d8c010282424c29d8c0f11863f2417a89852215303e29d847d181e22ec4808d5784f639b2607cc0f1206355c45e4a7b94f61bac07b81ad185529ee53d86eb01ee33267ef86511cde01741b690f294f71bac07b8a7b174b0dbc8534a7b94f623745d288de94f729ec4888fcb1596362c4484a7b8dd603dc6648f2917fe29ec1ac911d118622bc13d82d312b5447637580f7217f3d341ac90f320da044c7074a7b94f6186c5d14cc98cb642fa53dca7b1991362e17b8d8aa2370a0c3ab511786ea01747fc8e2c8283050446e49738ce239cc4b9511388ee1b72888c6651759438e14381ad1fc1438601e81b512fd431e1788e33850e0d0471982b3036a029402146f98c321be2860c5db01621752853c3751dc2429a827cdbf07a940ce1e790d4a02b1d8454b801d032e0772748c58d06ee1cca5bfcb7f0e7e43047fc8e9100b93f4e29e8f7b82f616a2771c3a10b8d3aee1bb8e2d822a41b2572c4fb0c4a2b926d0c40f0d4225ea4fdc9fb1ce535c63928f7b0e4135963398c6a9aaf11f47984b9587ca0a724d2c78111d1165e0618d568283269447240f781ee0504287c91b11a23f0c59b414181ee23bc4688141202a24342878597122624644708b950ac230460498ba38a76247c7174b95909221dc41585b508fa1344564c0c112823742436c61d1c45165e3a1868b1fbe0794608805c8a1f238456488d08283139c48288e102821d0c5d1414192323ae448940f781ee165c36f86e11802050428788dd11d635c44878e6d1c5e)) (q (ReplayFast.packedGroup 6 0x794049837f0e8603a446b904111e2231c4768a07163622d471188e881d3052c5d284e703c61a843978ee107020dfc0f2809306b2103c081858d110603a431c863b031206340f68e2318ea44a42ec83b11c5e38fa441c103174a139c0f1814b03ca1a84770872f06fe0e043a1858d081e3efc441853b16261c02441c103118a236c46f82810b622c6c372852508f624d22c6c14b01261a847708359081e243c4698281209222b431c8189031a07b20f2c14b174a139c0f1840f0d42018460688010c723bdc0c6896f017d078e0f2810309ce2e94286814b0e2e024c2c681e31042218c41f904111e2231c02e8373166223b43808dd10c76174c1d88cd10945078e0818ba509ce07940f1814b0a1a1c5c2c6871718210bb669a90d11ea1078e0a5850d0e2e040c2c68c031662052c049888307a2234c140882d10f616e439b86732066078c7dd82d705da230421dc6e715f9078e48a903307a2234c425882d10f60d6c0f1843a91072e8c487458d903e217c41e88d711c6231402e88dd02920dcc59888df1ba2132c33b901089970a048198d1f0b1a25040e0835b01820b3a1bac81f10be20f447188c500ba236c46f8dcb029233c469a863d141239dc68c909c83cb14347fb8103174a139c438814b16623efc0f2904111e2231c19f88e883cb21c408184e7029614345d28b311f7e07942c38a0507a20fac1ba805d0a7638bc3828dcb0292351c380832708462514494833f12061e6c1408fb3038240cc56482ce867f16c458d833e86eb040c5d284e706e9131e33c910087d7234c4658eb9119d07962868103103e217c41e88d711c6231402e88dd11b60a040a485b10dca372c44185ed0bd6132c2638673059e07941ad874307d5220e2448487038224b468f81df0ad638ac3ca85e902fa11142d6487d85022d72438c50d02961c5e7fb8c168deb061c0fa46db85ae22f236ac76b152e1d5c2c680c11c15162e086830c87a30f442c5469984f621e22cbc2610d6d1636577894101823c1a2c5c56b1b61161e00c80151dce20fa286c14b17750bb616d82d705ba22b446082ed112d0fc61408e6c86eb13147df89070b623c82178c56f1d29078e2b7875f12521f4c85b8ac30b3a2d14684414b8b1616340a5805c818711f42518dbf22422af45668db11b0a328406083d1079e030c49685970cf23e7a0a5c1030296067c0f1874117f5078e081819f0b1a162c306805a82970dd42c3810303c6139c1b886a3046a15841f888c7208223c40a582f111d9052e140883f10422dcc3808d350b4a16a431d8dbb0c660d740a581f7061d0fc61f881e309ce158411a843b04b314ec23e8b73157a36c45668de30b4a16a42208258887721ec487882d1b62165c56643f186ea161c08181e309ce08d42b0881f10be20f446b88dd11c623141f883eb87d6237a1f8c10309ce238c0f183710d461584178c74304da10ec36a86db0c7611a417843eb96e634d46e883eb07a22bbc0618d1f09a1078e5e0810309ce161c35183f111da41044788b1b03c623a21f8c50d0d4615841f88db08a1b2f0408184e706ea158446f88e3118a2dcc69a81030b0e235c41e885f103e1a8c11a856107d60fc61e48c5687d7135463180c30a2636ec6bf43cd8cb242ec84b43118b620f32178c7030b5a0c7c66d4259829a034c07a422d890612046a487570fae0f4c23685a5168a14e43b541e3839625ba081c1030d1621c40f781e30a9a33a45eb874304b1078e249893503c608b4081868b20e20172134c63b1ced08b6438810303de08b44aa425984e61b52116c1030e8632e4345849304da0dc411686db0a9a3c4c75183eb097908b65eb804304d21b52079c39b01e60e5a0fdc0211d1907be304843a83c7040c0d1c6990e862d820b4c8571bca214a081cb1702d2040c2498da11421040e4388103078605a40f183bf0762124c0fd82591d760bc401e902303de02b40d184e909be442c25e83c90ce6149458841ef8926040c12c81fb1d7605a40f1887109ee21f411641a3877e0bc4105809302920f0c1d88493223a1c5c339850d0372005c5938c3703de14940d183f1097907be00b8a9518c2298c85181bf1142214c44183111151068e0d181ee8a1b2a547cf86f51206209443588430a1907be13781ee85e3280c861422d81260f0c1df83b1092613dc5a982f100860084490911d0e2e19cc4b9808d045a149457685b11846171c0cd900320c630e44544973952a2a044b988b8950331d454a85b11846171c14f9003064a418a38bcd170c762c0445c88cb21de241a12cc169177601720fdc1690e2d078e2498259182e1a6c49a8fef00b60f8c846416982060ec41e181691ece445c2c6858b12aa1a8c83a863b223a2c0445c88cb1cee241a0b4c58d0b161a6c846895507c62a02081cb170205045e4838a39121d040e0fd811704b233a45d2809303c6045c24981fb02d23e1c2748ba5142221c412c8bbb0a9633a4105852500ba05240818673162200645ac911d186f2a54593908b0e0a30e46f5881d1162231c44388cb15c20cb478d4b27952a2454416887b120e234c478889711822b8467882e3164d2c4688e85e90b622bb648188cb1872241a081c1fb17762e942498a110206017237ac8f1112e230417186f482d307ec08b82590a92124c5d28a1108f205a2508c061081e28424b9c8cb120e) (ReplayFast.packedGroup 6 0x2a040a089a508fa3f2425290370a76167c483891d1dea2ec402c433f81d613c427b80e915020cfa1bcc62307bd0cfe19f8a1111c50cfe3e18a1111b62374066833f118906be07584f109ee0bcc1bc83c907ce21b42cd81af01d205044d2847d094a36c429d8fce8813033c17980a50306079a1bcc2f310da008407584f109ee13ec1bc83df06f2097413a81af01d205044d2847d1f92129c1d884a507fa40dc29d84691dea1aea1efc2f3124d0de605d81af8b2a284464140eb819e0bcc0108c2503021d541bc80cf1eae06bc1bc80eb00420bcc06780fb015202341ef842f01d22c0c05d859b099a09bc02184730812100c1d884350782146c5338140899b06bc067802105e603ec05480e9160602ec50141af87be008430883d9080211cc02181af04de07d2217c0eb019e30940ba802105e603ec054808d099a166c711842e8b370bcc01082751405133630e8623085f21942ca8a1111ae23642668efc86f303ac0678c2502ea008417980fb015202342b0837918da118422b861d0c46184431280bb07f60ec4217858f0b2b28442d487c311c510be0a084a708fe23fc47e88f711ea386447c4379819e30940c0802105e61d520e2c59501d2166a075c02105e6033c07d80a907be29a2067c0eb019e2aec1ef8a69038909ae38984390ab107160e280cf018e2d4c2178625017603ac1ef811905e60084491837904d609540d281ea86f30de419b82872191248e1b8805d10ea0a241be8a4887bf0bcc052828583062fd20e2c0cf018e03ac1798021050a0a240d281c500ba0f5c1fd84731e960ac2142c2f3050a03941ef475580ba06940e243df8512248a142c0cf157610bc30e83b10c4a2d4c06380bb0c4603ac179802117ea02340d281c500ba0f7c0a0874d07320cdc25380f70dbe11fc24088fd1082219c41188f9050a37421efc58f1ed1033e1ef87550302033a1efc3df019d219653f8ac715da219456988f090cb3b9c77583c911fa1f0c7178bc90b5d02ee07480ba87bf10bc5a980eb05e60084030818117ea02941ef808d02da2c9c30e8623016629a443283fb08a610c47728a1114ff235c77588d894232d6450884a490cb29a40598a8914fe3b944328d5896b311fc23e88e695a71f0c58d4a69834a0a241a68fbc90cb0c7c569442f96a603ac1798021085e018406381811c461d54432442f81d629a42178b5900ba0f5c0674b5984d606940fa4a6981d60bcc01080a9034a388c534805d019e0f5c5834b5385e600840f84b279e960fdc02140eb85e6008407581f18c2207c20e4c1c904d607ca588c3d908e60ff2576c8f91dd623b2563c8f51dd623a2075c0eb158e39424d1c5270ac6268a563cac701d213c427b80b3063e0d34569cac911e23bac47e4ac98f861c12563c2f301d621b427884f701662a040d282b9063e0d340a08e4500b12a0617986f584ea188c37a886094231f0c29388fc885f0bcc0108bf508020ffc0c1842f1e963e740214a038dea07ca4d2c9a511e52766171827f1ad1271e30185d293472b0c77e85a507623b2a49fc07d025a24fa4bac2eb18c925ce23f88fe92ab0d343a38712926b0bd4760819e925f189417790728f53392c0cf43cb83861e943d4875300ae121c2b583cb099d24860c88c3f0c6610b431c4883831e1b9c5c985f50d3e18a4640805c90e3210443390d9119117760c886388b1b34e417888f28a1b053c69744e78372268a231c1b50ba90fae0868b6c870318147144375910e2f6c4584311836225fa0f2c6431d31052e0d690c0820711f416b8d0b19ee32341e882f1154d03a6081814b01d22dac0cf41ab92ea2312074c1ab174a234408188e109ce246429d80e9092a2bf482841ab829606ac07481e5092a2842116c8e311be2c6c46d41e58356018407484950296325c0d5814b08c62b1a0d5c14b01d2143424a805d09ce3aec43881e507020dcc5ef8673166216e404981030292131418881ab138e276420686290166059c28e8afd0a4a157c54a811d1a8e0dd400c822d0b1a0fac2ee8b2913f222147a882dd19a20b2c2f286e48bbb225c56988c1032a02742ee8717876212aa116c0191a8e2a5440e88cf11a62f1c4438ff51162382c1958a8f1a5a113411643758e2e0dd20d5c0e90296143424a805d09ce040c75d887103ca0dcc5988bdf0ce60e0418885b901260f2457e83750356149438bc58d07d617a42f786df0b6a005c25184a5002224bc650809112a222121f5c90f165222ea0d5c4950a3a32040b38111081a18a4270804307c206ac2ee4375a05a221c46688b1151e1b7c2f44311892a052c081881f10be238c46288dd11be222416e8dd1062227640b3851d15fa149482a4311907a207c1e48afd0bd222cc2da83251c1225020f2c0e902061254273814b1102143402e8ebb10e20dcc598838117be19cc49e81491f7e0dd40f280190792271c4ec8e31081a02cc0b3851d0a4a157c08e81450286394454a83eb0b1a30e46f5882d120e230416b8e0b12a20c422c6d08b122907967df85e9022e17bc0f286df0b6216d400b8903104a21ac7eb888f05da42242524381892a031c73f41e5919628e446640f7919e232c469902d163503a60818ba501d203dc34d81e5081e18e40c683d90bf907965d2814b020603a407b850d0e2d078e5ca84a281d3078c0a58ba50d423b84397810309ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x284202dc17100b5406627a86209d8313d46cdc2f51d8128ae6cd8a2a9e2340644434163873e0e5c0b18f1084ab09540e6508380ba031c272507591ca23fc67a8898a0e726140024b7b96f62262595c58f165541c644b8a8f11c541662578faa973b1a845ce505589b61644394908c93e327c44725051919223144438cf511610e1630f8384a05f159c46c4f57914611fc44f4d6191e6121447f47e98fd223924b9cce50ed50dd61ba88c4870b194c1c2474591aa09f446146f392e623921c2c7450e221c4c16187450de60e146b04d9b89de18341ed8d9b08ca3d5a4fbc74113ed0d0e14383431da60c6c09a8c969fef3fdc39950238c2a444280dc7971479089621c82310449262e32c8cb7079a262a7e2c5a922461692725c0230f0109ae13587149c031d1c1a68ca71f8a2f42643c8b5190e15b407488c28f0325543c084e500c203225cac2eb1c95262e5ca8718828b196452389ad131605147005013892e2ba2808cfc105653fd623281c493af1d1c4eb4ccb8ca2332a7f5c399073e092c13b4fc582860bac6224e8b8e2225c421a8c3695b313d45c14a19813a0b8c3208ad9094e28643718e8a95b3027417185c113b20a940988e4693ab19dc87a86b48d8716c40e146bf8ea60ed44a2468d8ca22f5c329863b0ce61a3c34686890d7e1b0c314868b00ba058c7e28feb120e243c4ea88c1121e241c0b1839f15e622b456c82f512312b661ac8907121e230457988ad05e6225c5509059016a212c43d811d16022b641d888e3092213a43fd49d58b62275456e88ac9fdf0a1c18d4feb8d161a2432986290d1e1a3402e8fc502c61b0c35f863b06b2406c488839f05a23fac46a82811fde27544ad88ae9fdf235473b88c29fd71a3c3468c509f8b19cc31d82311fd63f127e4c5950e013f1618f87031f7b24745a388fc9f6318cc22f863687bb1a741ee4fab892a3e763198639085a1042726c45b0c71310626784d30ac63102716c4f91c99285e17b89d093e3149c47f47a98f52285c47247a985ea12643d4849913c63e6c46188ff0a4e1d1c4f88e2c9f3718941778e488b373e8c320859a9caf19d478f495792ae395a112c317044a04e40214ba784f62e9a7cbc57321b13e1e817890e9f03082486246818d020d843914ce38b6a338a512c3c314493da602e81cb095e1a7c12d4f5789c62ec426f4f51960e17e40e380229e83180c796d07710b92e263738b889b431a6c6d08f0c95d72bac48b4ea3885a2e047514f219212159c47a4f1b9e6e2092789c36d062919c601f803d069602947d886709e0f1c941af90069def0d643928c4c9dcb1d1c4f64ee18512071c0d281930c563b2e30885f49d77182c13a81ec90e30b9c6328f4b10e13aae2bb8b369d4718a42f94e998e02247274acbc70e01250e30586890be60f2470181b9123603ac6ad889911e60b7405e894309a52ebe3448655175d3a2e0988b0e9aa7238429888fa981b0f6c8418f96940328042078585092a146c09c869d181a1fac6a989371ce525e63a18b6908ba42840c689789cff03a4473421f843e09da6f2c281118d132659b84c9061527764ee830a9bc333a488a4dc98ea635241d084a69b43063431c4d7f802a005c24d4d698e42091c3924d598c1e013269cc2e9069a0e62697c61b1dd1342630e8a40949f196438885d3086a293a66dc2eb13a132e625c84bd086e156a64bc28706863a2c7b04c9389d60f6c3068b3312ab31b43c042a78e720bac4aa834d0db2324c39c82a69927324c1cc8733027e3172649c37306e23c441cf822b04ed320e3a08c799fce21d47a0805c98bf0d4c3894c5785420a74096821d1d39313e89084a2987f290c33f844d0bdd30e637186df15ba1c7c8244c378cb235aa611c2db037e31c41ad835d050226748658c34984306fc16d85eb0dc20b2c16381590b6a17bc05e80c103be25046f08dc8967712142bb8c7d1676133a107c30f1732083c0fc4c11876603d42d44bdf89ea21925e4c74918412f1e472853b12392ede14088d2976313740b7885c975b41dc42e816f09c52e9604d84a48d2b34f46ad80c70d292e5621a82b7207e12dc2ac4b93811a02a425288e4899b219c074887e80fb11fc7688701094608740968423152e1d7401a87850fa61ffc03e80a105221334372407d800e01f47c04449800e01ec2338dff0892101a5b5cb3d111d2d8648e856711f92d665c0863096a7140c2828da508312c9e62f891c95db34e40748a6994d22d6446b4ac798e240ec1664a819882239a53fc471123929a65ac8bb694cf181c4d344198e021c1420c81231ba929262758a1c942f1d1c8844a039e162fc2493c8cf119628ec46649238ace23da438d07f008521b631f8f9a90cb1d2c50b47c38a5a3dea3aac6b50bd211b436bc3a107a5166e4c486b70426074484e45958f8623f429388e2899b394c325442f918e22c436b8886881305bc0e2433fa1ce404a0f8c04313fa2eb20d7cc730e4903ae01082f3038e3eaa067c2f3004207c4067840901d613dc53440cf819e0bcc0d7808d03ce05d4436800d01d613dc27d84f1067e188c05d8eab085e110e47188f111fa149c530442f8f8616a42d78c730886324c21788e711ee23e42b784c713c221c2217c56307172c6c476433f835e02340d280cf05e6079c15c838b03e906be179886d035e03ac27b84f1067e) (q (ReplayFast.packedGroup 6 0x3be40e647398e721cc2027cab1009d166e019859a8eab40c46d8474f8dc238ea397c5b113a91ac6006893e8ce314ec38345578926378212fc69b0c6108e64518531113d07ee1eb813d89e21392061ce0f1f61006e00d80c31c1e124427483c30ff5030e32886590e1e006c2628915121e09a447e887b1096383c08e865b0c7616e4471847f0b2a128c4ba813d06b2030c33c8677182a15842d49121029e1f1449482810f9a338c1de40c388fe128c43d884b105a16e435a86b708da08e40fd85a9029e03d46dd80c304c222b20fdc6b704721ad4236856901322d043e6899f216e16d43aa413d8cb2194448a88e304d216542ab88fd08fe212c4168e0f023a196c31d81fb02ea04f40c185a9112e41c42b085690186230445686710d6e098468c41fb8cb209a447e847f123212940468651122a212c4168e0f023a196c31d81fb151e030c46088ad1e96051c08086b10d6e098412f8d190ad23f12358c65b1e96196413488fd0ce215846ff46718ce6246460a872f06fe25ac82441fb912e13c40fd88c1154209ec0599049184a22b20fdc6711e960ba44b590491159030e54784a51182023481c401b8cb209a468a88f10036225c57388fc803719644788651122a1c3c48c890f04d223f47078d150306030c478890f10f620b477e899d1dd60f3c059896d0035030e43d884b105a238c2ca80c2803721ec425882d014e13dc1e181fb1d1a03e426188ad00360b442928c2103b61ac42d245798af2434a387c63b0ca2196413484b50e1e1d3c5814d1591fa158c4784b038b2a0bd4697870118e63e1a4bacb611f0d1d3e25a82f518591c3e51284b4821f0bd408746f1916e013446445dd8162224a25ac65904d21774328863b096a3514350874f0c7619444ba86590bba12d430c8f4d09de30b4378837f0e1d2b661c48bfe8e9f23fc64a88e4896b25d41ac8ad90bba09a4328874f09de12d256cc65b21691d3e35083590bba25d43a747ed8a622a4225ac4b520091d3e30c86590c761fb4378870f87122ffc86c46a18c3213d41e18ad91b1612440118e348bbb177430c874e8bbb2c0c38e82690cba1964328863b0c3213ec277802315da1d047f38ee904ee02542ee831f06f61cc435084331a2a0ec43874d158b2a128c38188e28bbb3f9c68a805d1fea117424b85dd0dd1370e45b8ddd11912c0e3a089aa92eb25d43a0861913d925d658182870cb6431c707897505d6370a581cb0305d61fca644c4fb11312c0e32c82690ca218ec2ca87012221143e83e88f0896b31cc578424b873e092c1cc426981d209a425a850f162e2c0a287c4b504d218041758e22896b3224074826921863644287863b1e721c0407482691c1e19642928bc7092629d405582890ba212d425e4f3984d2430c707863b1e723adc81a88c4a06f033c4434f3984d219643288e0f1e720b7416d90ef04d20d7c6f48b37142640dc8808f97002a005c5595101909e41ae0678852a06f205c06788189e7318ec32c86510e0209a4707828106be2cdc498830b142629ac00a8f39206b0f0c53a4f39a06e3adc40f885f1f2d322607482690cb2430c48e88d3166e36447e74883923a3bd4391426981d21964861910104d2220c48c8fe5222e2302134c269092619746748d3e910703a486186511c1e047431d8883200a0014835881d10b620ec458870306561c045268e7d1efe14fc55348838cba09a467484932202196c32c8f3911061ba2134c6592186447413490351232234445f88e11912225281ac63b0cb203a4861903521b3442c7f250358cb203a48808d9b218618ec277903521b223545e3911f9652230a86cc7010a7641042b690d8991302746444269a23a440486182691e8b36cc074900c84d3447432c911f04d22b9448c40659e8a019288fcae5117d447632c863b223a230475b88b2a23b03a432c9101218609a47f2911791a6247483382d70e4631c433981b9197509a6861863b04d23adc46251018cb21944861863b2201442e75b902aa203440488580e9222324748338d44a21703a488588d5119a19d435a87210b3a1c02885c0e91cee230c45d88391036215c884ca450ae237a47cb5101922a233c73b88bca1eb02cc61250ef85b622a416e86711125436647290d18fd21c92865d0c512ed432618f8f80a18b124c57450c39c1e044c32d90bb9e523e0264bc47d0afd019602e869d00c908860a18b8f0a96088464b4071867a01c4389843907320e5c09f822b008513ce262856309e63f1a847c34d1dc21c4a673c6d908721c4a661c36514d61c9a220cdb1158616a42d28dbf02fa11043ca8ba107a932b62d48525082d092e1258f5c84b335a412c4b5f81521b641748cc3195a2e3a4b9c129026216a237cc0b3093513ce07488f8816313cc47c8db3033e0bdc3f98903016222f4485849309f61be413d85b105a6339a37ccae5115113ce17b8db3121642ec13d89730df213cc4818b5f11d925ce8478747122a42ec6d9890b04f621cc42388290b622b9445482d303360a74195832d0dca3abc4b950bb85ee13ec5bc8917117a36cc48587ed13a224542b38b3707e60a1c3cb84ff2176062419b8fef1e26046285dce1321290d1685d8345129a2e3c38850bb8e2a15545e8509d85ee1fe2847cd8b1205423602880530d0542261b783989423237c47c89150a5621cc423882900fa) (ReplayFast.packedGroup 6 0x5446be50b5923a42d449c88fea16b242413490b52156174a85ace9907862f1a855c603017541f613490c0a0eb0f5464d83baa0e3187452740d781ae204a790c61112213a760cd82e11d3a2bec10a8e53202920c62d2846d1062140a700cb270e0a24725b0d11f11a907861758d730fee41c4306819f1c0205042ca8b6112ea3c8448188f9121611fc2d881e09e432c6c522890096c33c847c3856716c2386447b50719ae63b9417589cd0dee13ec838819f16f629a46398959134941c614482eb0dee13ec4e690710ce629b42fa5071a0e21fdc639897712620fca838c7210fed404e72b890e9f0f159c47c47ed8bba237c47c87ed11d935ce6b98f871ae6392c6d9861914c6001480983f29c97186425a8e4aa0a309a40a54e4b9c96175281cd0970cb2392e2e983c10312117a3fbce4b0c321fdc3a38a4e8fef392c30c903920a217540ca85d307821fcc457891d20e2230c0c487f711320b7c4c683f312ee117a3fbc7f30c32174c1e087f708bd41c6725861920a241860d685d4a0a3392c81c87f30c7619641348855123940e67259039183a230a81cc38510ca3af459684f5007300e444c4e4ba0c240e482888c320c213d443289171c9624444578e4f1211418648490511186392c0cf86f31e622442725c60d20c234841ed84ef0e9636cc72550618c1a24248308ebd142e38b474ac9171d2a2472830d05111862264830838517be00e648e88e515da00e2830d051118622648308c69180241d2830c917115e414446182df1212247440283f320c22b663fc8b7106fe2b62830c97720c1414648490510c1a2e5417589a7123a1fe448b8e958c7a3a52828c90920a213bc66d8b2d122e3644830891ca0a3242448885b120a213d45ef8cdb122e247458b906197aa23fa828c2eb11ca2bb40cf89f10dca32c44b5833707e540e6634891ca06f2ca41f94f458412252c7c0445f8c6618dc22f84109b372d642f947f789f61bac0cf89770fee366c7a247f39b160ffe3f982f500460ffa39cc75100b61ce281ac4610ea140c61758ee89fdb3cf47c94163971e08c411581629fcf02f47784fdd9dea243a7bbce911bea2bac6f58931105e24744888b1b1a6a18f42d884c707d21adc3818add1eed3bce6258931124d316630085d298771a24319496392c62ad428e852108ba01724b1c11512c515561748c3a88ab1ad435e821304761f62219cef301450ffe1e1861909ea100c1ff8455086512de203850286ab0d541a9cb8f06a612da1aacc59055e27f405583550982174459242af9fba15541574fdd98b213042aac3c51e6912de5c781b5164a2e3c0da855513fa12dc2ed4f8f8a5642aa235c5650a5211ac2d24f8d9a7a13c40638f4109bd3e1e002897707e53dd629b876a8cf319e48304f6b85a60b644424f398a6201f2122c3d7080105362f682450bd1020e2b1852b0e0a087424284d112e616a46a386e50a0a05340418a9706023e3a543c537150d3c462c4858500b93b1e00283f29d77069475d4d018b023e32669c7011a02234a59dc485167635bc0038cd29cd32a5c436819d0b9134fe67286e49487290c33f8ec6976b0cac5da87029947181405d4a2b813e0b5c13d8f6b0955289e16b827b1d61258619689610e0927b60c68e028b7f16c43728a09051e1c0a275c3f311a20b5c16e86a9206e22c2217c5bf1cd10fce1f9860d085e328c4f6442f945623142758887144e231c2178a911161328e2758a272076231c51588c50e82349446a4a2789d6289c1f98a6389de0f6c3c08d9b0045289e5138a2b09de3f6c21784fb110e23141f98607134e3fb2515cc6907e63b045ef83f3145613ac011860109ea0f0c1ff840307b210ca515ca2b17be233a515c8cb11a618f4217870089d736cc1f9442f945623141f98a63119e299c65184eb085d328e53188cf144f289c1f9442f87e6181c27c842f1c052dc627a8ca294c7298c4698b538e8e14946534a6394c628ac462852b1192124c44e86ab1456231429283f309ea1fe469f84b905d6232c4a983b1172e22c2531ca2b118a3b041f9442f837210ba515c4990a4e2d4c81649cb8c1a125451546a192b61b8456e43f394c61a840cf83f305d641421f9c6a113960fcc30c819f119223347748c2d11aa395c46349cb919e3af459686a1118a221c0cf88c916e22b2c463443388662902350c9cb0d420fca531cd8b07e5272e17a87f307e70fcc53184f513963d9c46943f394c62f7c1f94b53980223221f9c8cd07e6234c6348a63833e232453188d51e22231444385270ace11fc40e885b10762bc41c288d316e62a3c5a94f1194c63ce44664a63833e23244658f7511a6272c27d84ef11a623145ea88cf0c3e269c78849cb8e82272c5df886514c53dd66418095118e15847ba8887142f13ec50b4f759596231279cc2f71d7a13ec1f989d111a5014e02988d28bcb1b842f282ca879b06b41e64ef98a963f72746c45104762bba029c81d08fe149c2528705025a128c380842310b6087454b87dd0f1a140c1d1847f0a0a140c224810b00a6101a5b8c5670ac623545b888c698b306b462c4e3b928a1dac49484d71c1515162a28ba49bc3150c8728ac2962b3ab458a4ddd97aa233a6a2c5731dbe16a260ac5731ee901f603e8ece960709fc04b82a093ab1b7c37187e28d7f353c35f85c292db36fc1de493f84aa))) (q (ReplayFast.packedGroup 6 0x21fc417884d0956129424186f30aa2253c144817705660b44174889901ba05ec7234177815e06a40bb415b91ca18ec1a687190a4a18fc320891b105e21340ad85a50b521acc356817901a23f4c16e8fc503a222bc1738d5d12d61bcc70580d3094907460dd81db03aa036472f417991ca21fc417889905d2033c4b588af05b62b742868911193e049c252847b1a7a2bb20adc63b069a1c6429285b90ac2056c44c82e9019e05e45768b93188905e627884e507920f6c625415b8ac218ec1a687190a4a190448d80d105ba05e447f85111aba22bc0e8858d02b6057474182cd037e24420e8c56111ca18fc320891b0b7221fc417884d03a223cc74189111896131c226875f0fea160a0e8c2dd157a2b0c2b580bd01360edc71d417991ca21fc417884d08fe128c252815181360244723412b829e245c056863b069a1c6448d85b903a6154c47f812b09d22aec44c81510ac215a45998289122221c445782e502f24434272417990fe2134059816f95ba06fc16582cd05021f120a8cabb113218ec1a681d311fe245c38c85250c82246c43f882f109a16a43e1817910da3f143c6815101660b7470582830502042c371850482a326d42638910825723fc29288f318e6358477585a9016605d488384f70aa902b648b85b9029e17142e181950762054408e812b08d211b40b780ad11860d340bb889902f616a410981eb18e6152c0e841eb89d207aa109c14f069a05dc44c817b0b52158408e85b911ca026c252847b15da084c82682d105ce0374718823b81663a0a109c3c907b60a2415882e7189507ae14482b105ce008c1fd840307b6189a0bbc2e9053502b61d88195123621fc417884d033622bc0568499076e33dc1f284a512a21d4c47986f30ec6007c0bb8899004208320bbc17b042502b6457828d023a0ec4472823b09fe05dc24884e91bae12fc5c7855304de02b40f58021079212ca0bbc4ff006221fc42688f318e63bf46df85a920ea0eec0bb823719b908ee47f854b1eb6427c27b85611ef622620b7c11d07621494296853d11fe23947528f5b03a23c72095c11d005e245c2e183b10b8a21fc42686bd0d6a08ec0b78525025614b429e85ad11fe23942b08f5b03a2230c647819b09da098c47987b50ade3a320e8c34d082d05be35a86bd047600bc2e2819510fe20bc42685af0b4a05ec0bb8a8d1132015c49487b904c63964461834d05d20ae40548b931a9223920a8c917123617142e1887f105e21340b7803308420ed420d8cf1224216bc35e8a8d02a208ec07a8b4100ae1ee413182e503a21d5c14181f5816a0b2a0b7c91b122e170c2e28195029e21fc417884d02de066c0ce88af08aa2a5c3b58765003e07d447281fd19a23b6a109c2e301c5083627883fb08060f6c05d41f5905e21fc3b587cf076212641dd83a104260234106889903d613dc1378f5b171e23fc25c8efd069d07ae179802103ea07ac30881b9146e2442106c2e30419084e75288ff1dfa23cc1a784e9097d0836417884d01be038c05981790b4236ec6df823711e626d4488416f8b8a06542e185b9029e230c1a6820d04260e941d082891faa0ac444c82e7189605bc55288f282df2ccc4da816f0191084e24c887f105e2ea41a68195041606645c788af05ce0ae40558416841b053c461834d122e17140ca85c310fe20bc42688e5076e135c10682190426066435e88af08da0b9c52d82b111aa09e476c8fb5060d135e2e188e5076e21fc417884d152e1dac26b8cd10dc9135e417884d09ad0d5e0ca887f109a023415c82e705d222bc1ab8898829f245c48e80db0c7a29fc48e891701b618f449c88ff162e036c48e89170c7a230c383849910fe20bc418819b115e053c50088f28e0f0cb42a08706940320bc43f863d093220c40ce81cf1cee235449c88ff109a28042e18aa90e0e0a6414a8b27083633c489086bd0ade3a3411d8f98964f06540e7849910fe20bc426876b08aa1d943e7801f077636fc2b0856f0b423d0c6dd80e304de08dc44c8f2103e92aa629f876b08aa1f3c2ce90f09403067431e887f105e213436f86e10b662c6c381853f052a0bc436a48318b8a172438087030b66150429f832b1751053e48e89170c7a230c73b88d5127223fc13d814f0b7220c44888a01166618445d84831923628242d881951755053e31e88c310fe26d44888a091f4616c46aa8b0081b7245c48490b501b618ec52090ab164e2d2c48883c30bb624740a7849109d2375c3fd855d085606b47af8b60829f2c9c47f891d105e23cc6398d6116e614143228643010616d46b7883081b7242448e90b5122e1914321863b10fe20bc42688e5178e036c0a78aa90c0642ac48888ff0de638047678569094604b43b589450f9e19e485b4aa991ca18ec2e98aa38762128c23d8afc829f247431d8bc711ca1914321887f105e21344618aa31f121dac6be87cf0b5e1ab485b8aa881b7245c48d90b511ca2f1c48e86450c8618ec43f882f109a16942d486ad02ea053c4618dcf11323f4c7e2876b0f9e42dc25184ab0dc6034c06d8e0aa16f24241d890b7138e0e9c1d085e91221373e85a8bc7121218ec3a680cf05d2373c1d885d30bb642ac125831f1c01373e47284ab011a3d1a0a7c8e50b5221fc4178aa31f12144c64f814f15412a8e04e84a51f122a8a3fec36b1b9e10343fe4d7d8eba) (q (ReplayFast.packedGroup 6 0x9f427f8ed10a6e354c472881f107a1d743b7876b0f0a1ecc3ce8511137e0a8c17184328a230c9438285371cee10941b4827d19ca14422aacd87219d08fe192827d061241ec11f8d868a2313e437244bf8b6223a222ac325138603a4192870507aa31bc16b80e91766208c37e83250e0a165422a8c43093239dc212863b06d209f44c6829f04361dbc3b58a970f661e0c3c684331c123e541e28edd08bd115607484550e8603a422a8e770d1618ec3988359219e07dc31944b38c6a07dc582830688ab0c9473b863d09650f561ea84551cee12fc26b8df71b7a18f46ca88f489f3086c3d0831087ab12fc1ea8d9c89af0e0425fc3d5064a03a43fb84bf126a23940748bdb191112fe074845507aa242425f9087122d12fe80c87f688ab12fc07483d508aa2ca43fb861b0dfa2f1c27c889905aa26340ca82690ba912fe5948d9508aa1bac37e8acf0b2912e65fd809500b741dc02d44b3938623e222ac32504fa0f5408787f716f20b4414f808d131a06544db8741136203a41b486fd1cee1c1410d8525084a165463f875d097a1e4c373893f032607dc183830d02aa01ec4e1810c885f0a347b58d9287ab10bc1ea9019009910be1b483251cee1c14212842f210e387c2ee8829138615043b7875d0f661e4c5cc835f05aa433c4c68e091b0e111e028810c885f10bc1ea87f30e3a240476b82fd125510be1ea828d085e0d7c6ac804d1c5a2924549442f864a39dc31d86010baa06544df842f05aa1772217c3d5064a39dc31d86010baa06544df827d054600343828541084a12641b48d2b1ba21d743d5878508370b5421943d5940e0e040cf871d1cee18ec1ea908711be1a2430389ed0c650f5673b863b033e0a3417e88db0c0217540d3902a876b0b5405143818dfa16545944369940e217c1b48877076a0e044c68195130a214c0cd8ccb10d50ed64398a0710be0da443b83251cee18ec31e886b07aa26340ca90c107690f5616982d510a62be44274381870221fc026862109f20b5442743818976261442782df10a50da6192827d06d20e021e6c63d0d790e061928381076b270c4334381940e217c19284ff092613343828525097a3264274856d10c50da60468d82862316f40d042e5874a34da03ec8e5123a14c443f882f109a053c355807c85270e9c2818db1082a02dc22383bd19360f520f5c951094642bc72341bd85ea13d45de414b81d2052c0f581bd076a24720f5c0e901760a4c3fb41bd837a052c0f582e5033e33a413481b121810b96074829b8dfa053a0f5c0e90dfa1fdc0a741bd81d2052c48881eb0a4a213435581bd12360a6c46190e119d223944c0898f2182174c4578195076206fc0ea8e45094626bc36f86e31e0617ac2f690490596113c0ac8264837b03a43fb81bd033d0a6e074829b05ca239214dc0e9140e332446a41bd99d21534188414b8536052c0de866c829703a4292891d1302052a14dc0e90702230c53e85ff05362264292836911ca02741e643ff930a1fda1e6c91d123e12aa1b4c3810bfe33a42a6897f03620da21c0c0e905360e042a583ff029d0e0607488c30a4a0ed4074891d029e25dc81b429b81d20a6c3fb8381029e0ed64a781bd101d0e0614d836981d2332480242e599d2199c79d429b81d236cc302861301d6053a149c61b017507ae13480e920a2230c1308525218206c44a78ce9123a0a4c0f5891a852703a44bb8b6084c31fdc45782e1123508ce770838084270b6c45741eb81d20a3480041d19c420adc04684aa837b172c4a7866f1e7505de1488b1e82b704544af41518c1602ea095c46d0aca169206ec6e71ef9026e0a788e50136129436f86f301ba0f34484409b8bbe053c472809b12121a4455189c681372394048809b12360b7448b887f105e213406e86df0dc2394c6a784a31cc6391c3b087a50f82200c09585d704c21b0c00f82cb058e3ebc06983691f6611b42d7412b8d6e1af4535846d0d0d035e472891b029e149429c853d01ae0d3438c863b015a16c42d989111dc2105c457879705b604ac1ab84a10b9104ae4f88d91113223cc626859f0df5035e472853d0a72246c48b887f105e2134461812b02a2035c3709001085d035e48d891711ca230c43f882f109a02b406b8a19113105467348cd1094d04ae46188e50a7a14e448b887f105e213404e8097094222647348e5301af02b40a786fd1236035c48b40dd91ca02b448d8917029e1bf406e88c3200209ec730809d1132035e06b88e5118618fc43f882f109a400413d812b09e2056c62b85c1033628ac0a888ae82b7230c43f882f109a0014558815185e600846c68b0e8257230c472869911e5035e06e80ad123602cc06b8917015a053c65480dd118618fc320863b123621fc417884d200209ec09588ff1dd623cc1a784e915ee06540cd88af02a22e3c386826f0466080446a86e51a7e122c3d7876b020a0c8c5b641518e323db404681bc8257152c24981d31df20c7c1df8c1a81af230c48b864110fe20bc42688e50256171c06b853d10da334425382930dc904ae47285c11186400436340dd829e245c05686410c760d3438c8525025623940ad80dd02ee1bcc251815112d61b920a8c87f105e21341748151113105ee1448a7082ef0d3438c8177129d05e60ca8b2482ef02340d48b2481bb245c31d834d0e32149405988e50c82) (ReplayFast.packedGroup 6 0x75e0138029008a011c024802505462dfc42b822f0372066c036806903ad08be1088e028297073c0248047008a00a401280270312052c5bf81b7030e08bc14d8c3b10e50a6e0b4887b042201b4037863d05350a8e3288c3a8297062442b821102960a8c6bc88728547215c0c4814b032a0844036806f054621dc62c8d0f0c760a6e2fa86730d71052e0ca85d102d221ec61d82a310ee073c18e80e902960a6c2498d7285372ba414d431d8c6618dc34e8f168537013442d4169842205a443590970cb2293c0ca85d307621d1c43b829b10ae0a8e1708d4285370d3486b877910ce14941a9870b10bd05a6108816910ee39246348c011dca0bdc42f886710ae33d4427416985b605a2139c42b0c6d05a613988730b72073c036806f0d7a05a431d834d0e3214946a3427384221d24131c6890ca618c43698427047f0b0c5e4421184220b6c30688768423009c0148045008e0124012860316fe073c0b48d43032a0844304887305120adc036806f069a0f3443d42118c06073c0b48289011a350c0348603039e05a40138029008a011c024802516fe01ac071884f0152217c10885c1128e129a108c06d00de18240bcc6bd10e505466f3826282970a8c0a582e702f21bf401c81a502fe054413a81ed031a18dc2068f4b062239443ba827282ff00e40a7414b8dfa00e40a780518422235411f814b02f21a2468b814b02f2014458b82730d120c94318414b80a205e410888d50096230c0a5829b092605fc206831c82ff010c055817e8537052c0bc80510422235445789110096230c139829b063a0c96206817f82fe1b1218ecc810d890a6e01c891b105e213443f84950d8a23cc0bf803f1f7219cc610417f80863d2c088817f028d09ce472817900a2084437e808d04e611ec5e384a484e70234834840d0ab61474362805f0535052e10888d50096230c0bc804104e6052a14dc8e51e2223cc5e38abc82973d2c706405182f2014414d8ce902961a2468b414b853633a4105854902962424028852502f2084446a8911063a22bc01c891b105e213443f8281037e412438087051f3e28dc1ad835d0c8e0ca42278aa6863b09cc11f8f4b0ee90c4614488708537052c484852504222354417884d10fe2394380870516c2191c324831f06522a5c14d85bb221d0c3676a85a88537128c255848106ae127a028c14b1212149402841798422235411f829b17ae0d2c0bc863b08e105e6134890917ae18ec53a80ab076205e42e4429b80720a6a151c21111aa08fe02588c284230a2c108863b047e081c1b58bc3062908fe10880390dfa082411f897b054641e40a742a386da0c7211fc629081e31446354211851643cc7af87fd06da412a097c2e714b504963128a1c8073049401c8a1d0fed049631287f6807313d401c40898926146c144840d10e100e601c890907fe1fdc3d48e9480a32c6c48b40398fee1ea448e8039125e230a01cc6fd09ea13bc27d803880970f5422a80031236012c192827d04c20a7c09288af1a0a34c4007807306d239dc6fc8704809701440e78125001e0da4192827d138639dc382842509f2012a028c45500060f5448d8325051a1c148008c7e800701cc0018125001e0da41928e770e0a086c21285411b7239dc1928705084a049410d800f06d21dac1ea884904fa13e4288804b80961b92001c3250e0a000c16b8c7e800739dc1928705084a049410d800f06d209f43ae876f0f261ecc02681cf09f21b94001812f0097049473b821b064a1c142128369001e1dbc3d9875d0f2609f45b68089021a01440aa85548007000c02589c307d504be0928e7704360c943828425001e0da42888f74824b09f419282a3001a01cc1b48e770e0a109409781250b7236dc19289bf05ae0f5413e8da908aa0d7c48d412584fa0c941518705025e00344df8125093a01fc1da83250e0a39dc212845506d209f43bf87850f1a1d7470f82111b52242418683630a020432092c27d064a0a8c382812f1cee109400689bf07aa0da4372812505c6023c42489051ca6357a092c27d064a0a8c4df83d5051a04947f88904824b0c94382812f1cee1094006836904fa387c3ae876f0f261e143d9843316da14c4223407387aa0da4192827d1cee1c14695842500e6126409284ff0a6e08fc4df82a3001a1d743b787850f6610cc1718c6e847f049419284551a561c1473b842506d214dc007876f0f6608fc28087a304fa0a3437283610621049622a828d024a0d860e78004824b106c1b08e770c7a0c943828d2b0249106e17e828d07aa115473b863b0c7a0c94382807309321094695836904fa20ac47d8905201a328c2ea8195137e0a8c097875d0ede1e143d9841a80e70da41ea85831056115447082ed0f561e347c4891b0ade0c9473b827d0f3a162c1518097088e01cc18445838ade115473b863d1a560c9438283610b0623943ce81258b16049411f8ec90f5d162e0078e770c7a0c9438284251a560da43b787a30341160e1b0800f1cee18f41928705084a34ac1b4827d1f120bb43b7878d0f561e8c11f8447053e0b840d044479f1239dc04b810d02aa111a1b0c32508aa1c1473b84251a560da413e828d137e0a8c171800d025e1d743b787930f0a1ecc2198097088e4004039c36106c601cc2c54447a19e295422380728adf0c941ea84550e0a39dc2128d2b06d2)))) (q (q (ReplayFast.packedGroup 6 0x407c0e9884d107e20ec7558840802b07b416e88488027004c6bf88388027004c00a82c1106a0b3404680de859b005c00a82cb059a09e41408359161220ec0c48e8885830d340ec8017002a3f5413c82ca83b320f400c884503b220dc5f6858684c70b5c41c41d983da212416d8013002e0764131884d002a2acc24d82cb107209e40ca883b066e004c00a82b71c260b02131c019108a20f41b08839059e03a4420847f04c6210c30181ad169a1762131c83d03da2124131883705b60d8441c82cf01d2210423f8017002600540ec81950946129416585c1011a0a0441d8ed30e02212a1b0c263106e07b442482e11afd0c9639e908e84c7098c41f8019108a18447d242cf81d2149c420426384c620f2151c2dd05ae0b6c41a8839019e20da131c4c50b0d07b60f68179107d07b600c88451a4207b43558019108a075e3068db314c500660bc883f0032098c87485b119e6210a00cc84903ae21341318017002a00642f685ef0dc219cc3988359059d08be19b82871c2a40947c941d783ae08bc42341d7802e006415182d705b620e441b835703ad0a8e19282a3106d0c9600c8017146e210c00a849b06ae20e2151c263002e004c00c81db045e28dc2f7825d108e210c3398bdc84c7009413182a3002e00544088019045e43a42f7884d0dbe1b8433980e90e7a2104425852b12721c1431d86430c62101428481231baa0bfc1674263802e00640eb8847054620e400b801306ae20dc1b08263032a388c16881d884c70a8c41c832504c50d8630a884684c70a8c41c828905620b44131435785ce0c0c30b81b3064b3d2c3328c1284c7005c00a8262863b13a46cb42c1811a037c41a42a38546212416b8d7e85470a8c00b80190e96403c42342a38e822132131ccbd21d107b63a5884682f307b40bc422f802e006480741ed81d221342b68015003213520ebca37108505e642084851bc5052e30183db1a1e17e2044c025159a030464b87251ad20b046f9406f8a4e235a034c8c511a63b4446440498ca60e143a48991117e1c4c3a483850cc6241403483850e92274c47086ab14fa012423f833d0e5501b63118f6280d31d241c285b1121a1824131404991f20e1447d4047871a071c0f940458be640d439c40298a86322a013c02500161fc400f402582f2052c4298025139e21da012c06d10e6075c0138029008a011c024802501122dfc03481b903da03bc7cf867300de216c74f8c7110fe0d64832406f804e00a40228047009200940448b7f03ae01a40dc81ed01de3e7c339818d00da21cc0a5885300de0d641638c5304f60cec42b8fef026a3942071c33d179101be0138029008a011c024802501122dfc03481b903da03bc6b28f9e80db01b403786bd0c7637ac339821100d10226034808910e6038c6f586730423063431941ed8296214c0e3806882f30844431416987b63e32071c63b011221cc036806f0d790226328814b10a6185c034806b830e1752034c06910e601ac3398dea80d7052c429806b1d9621ba035c06d00d601bc044885b00d221cc35d86730cea21fc266836f0e621cdc39e856110f614ac2d5406983ae052c429806900d601bc0bc884f02d221ec3a4866910be038c2d7809d0a4a291c42b41698296214c0bc884f03ae01a40358e3d0296214c0bc884f00d601bc2d685af02d21584295853b10c6219c52b885e82f309d415140898296214c035806f02f221ec11788730c4607b4025874310ae21fc2d685670b5e158443385250a76022442f41ed8296214c13a8049008e01140148025004e012c42b82e7139207b45bf8195131218ec7b186730d1624c443f422f8296214c036806f0096215c35e863b0c7a21ac30e8e2882f308bc0bc831f05860d4418e422f8e921cf4439822f10fd0c760a5885312e20c74439862304ea28f4889431d850201b403786bd1bd618ec3398675096621fa0bcc14b10a601b4037831d10fe1cf4389863b02f21cf43118275143e29cc601839a863b0d7c4ca88730cd2217c1af822f10e60a040eb893118e2178c372847f1a8e219c29d8a7d10f50a8e179886085370894389416983ae01a40358168842332642b1856d0999075e0eb82d710ad075e0eb82dd109d075e835814b829621dc16d81d68297084443d814b10fe1334035806f053619cc3a885610546217c29385aa8547084443d814b1ece21fa14dc21110f60e146f5887284d31fcc6b9414b808a011c0138049004a00a40a580ef042221ec1c28873045f19d46f5421182960844117886310e6011402380270092009401480ef04d2219c266819f1c321fcc435426980d601bc29585630b5508be1088873008a011c0138049004a00a40a580ef00da01bc35d8675190621fa108c21110ae0114023802700920094014814b01de3af4596884f05a6218c05e81bf09350846035806f0c3e2cb4818886310fe15b42d641d7808a011c0138049004a00a40a590ed01dd052e108814b03ae21dc0368069045e17d40dc82db03b508be036806f0ce61a2435d887283af0bac81886f710fe32642b684ef10c505a605e80e0829705a443d806d0092011c0228029004a01bc01381d710e6052c1e68b7e829708bc0eb887302960844036806f04d21754339863b0d7109a60a582110baa09a47518638845f0844117818d0be908be0a5821117dd075e0eb821113d9) (q (ReplayFast.packedGroup 6 0x2bc40a08e911eee15cc140835f1fba3adc7d089f91b9636a46c040a5802e3c442b080e9002a1bac3a68abb05d202940bc8337050e40920bcc6eb01d2053c24a8af11f1a2cdc07b40a5802a1bac3a6814f002e0ba41ed828900e22bc2028c0e90dd61d340a78495157613c417480f101ca34f405d80510ac23c444aa83c90512388c59b892700e30cdc8124051892a34f405d893d041a388c4404015802a035c1a682e905120ac40d4894e802b0d3400b8abb06c20a2400a834d002e13c406782e90dd629c415880f101ca01441eb81fb030e31b422b846507f6173c0384051802a0ba453880e5069a0ac40c08183019e005c55d805109e2166402e84e504d60f241ed83830726061c0d681891ec2096c3398ef2802b005417480cf00a61c2406b4015802e2aec1a682e90e320a2453882b1014a00542ac40718bfa189a029c34d1fd605e462f4051869a0ba41154017819e0ba402880e9002e014c1a6822a80a70064028801701d2033c17480d1051a16540fb807104ee09241ac837106e6017413188c9118e158c02942638026009421e86ab14d20a0463882c90372341c79582f10182098c57787e705060ad6018812906190a0e012801315de1dfc07a80a10b521294183426383760704453424981a203a413b831f0e8616541cc839702ea0604136805d0d2e294439a40718e8603a417489e106de01c45f38181023107de0748595142207dc1318053066e0a1c1b78315043e39041ca421f8492087a131c02501d21654534828d1a2a098c41088d711ce12947688855025a07946ea426381d2165414683070e0a1c040f2826283ef00942ca8a6905fa0a0413b81f71a2a1c0469a83290c860a0c1838a0505690c1e2b188d88507009418341f7804a0bf413b82810b2a29a40fb87011a6a0ca43218283060f208446b82b5806a1f4c183428389a228d428942778b2a01a43828d1503ef0094009859514d223f445688f1105a0c944714071866e4222028c07100a2155c1a4823880a301c400c82e901a201440fb8283063e3d2c19b840d061209dc3828bb705690c26292902d05020d7c59b83090ac2040428f42838506235c13b856d14b235c4816428386da0a0c0468c4485071bac8208c971722281423e84a7076210841d38279050240b40ad83b5050642ac86185d2876b08d41b2805d0e46103c339897a850700940098283168224a488d8dc9076e3f7a1d3c0250026325c5c88a0508fa39c443c82e515de1d7c49487cb0fb60ef46a785b1018237f21c6c12708810db64b582b5804a004c7388eb107662bbc49487cb056a20844788eb71a920c1e2518e6d05ca108c1de42b5804a004c7388eb107662bbc3e588791e1211f45028ac30ada0e9c20e8089077909de46b88e3172215b416741f7803201c4028899901ae1494384894f02f642f40128013069a13fc174896b1d6239c413b835f12620c2c50986730eda18cc3c981f7058109de01280131fb6231c2bf84a30ada1d7c6df84cf0eaa331a0bdc1a91c25035e1a68797082d014637580cf15da014453e834d05d201f45c9817a80fb149406b877912110146375814f00a22472038c0d10dd609dc00b82b500e223fc1b0807c80e331cc06883070e9201c21b0c7490f2e09aa038c2e9166e1c941ac80711a72232472188c4860f004c5348c730b2a1c946b48367059e23f447888e31bfe15fc7a48443024203d2167c0131ad22dcc60840539192014c46242b5863e0cdc1a685950e0a3804478906719dd005e17484f701520a2400b4277819e09dc1a4823905d2034418382cf044e296a13bc0cf01a20ad418382cf066e0a1c13b836b1d7d0b3e63982e901a229a41678307050e384c53883610e4a06243964369894a3a8446c436193e22e4a183c025002629a46398307105e22bc47f89f111ca23cc46a832599c20bc46118440860f004c0128b370e4a1c846b488cf1192231c46283670cf61d7c79787e516750b3e375874d029e2cdc3928359072e0c7c19b8068856b0ba427b80a9051208e415a8a711e9e06241df89870985098e0128a0504c50b360fc82c1860e0c3c091815285470dac5f282490729098e7408dd484730a247ea422b8e7a09ac3898183203605e200cc2db003107b62988b1a83b3009429d84a31cda372c38087050846087465f4019851200620bcc39f04563faa00cc0cf00320ba40bc81d9115a29c41588797011a06a40f6894f082d07b606781ec83b3076400c8263019e229444f80d104720a8c58d88a91cca43dc5a483f111390a8e29d889e84c7033c452889f01a2229c2d8823901d222bc521853b0026009445280e9115e386445488190e0a1c0410e863b0d8a43dc0a4889d06522c5211cc0250026227c40c88a304722c6c79c41ed913e228c7ab8cce83b305e417481ad056105e600c80cf069a22b418f8e45113d006617484f70152005e7ea82b51e960efc2618439002b10ac6a5401383da21241518179002e0054421883f0026212c00c88450c7a39944234017804a076400c884502f220fc5998561002a0f6c009884b002e204449c884101d23c4442687010e061c843928b730a7e19cc84088371bda26bc1af8e9283a73a1402e401583da21240ec834f107e006442286031f21004e0f688490026005416d8836802b07b44248015106a098c0ec8019108a0d347708325145e) (ReplayFast.packedGroup 6 0x4c0128c7c84c7004c67241fd802600940fe425b804a004c66f409980260262128c02500263c12127c0130e9d01de0128076849700946e842498026009429741df804a077a115c0251c35083e0098d48841b004c6684203804a36220fdc0131a9d013e0128013009d07de0098d1883df004c0128d2c83a7004c0128d8081eb004c07a41a3802600941824193802636ea0c7c0131b490026009800882f3004c3ac417380261d4a0b0c0130ead056e0098940829f004c01289288297004c0128b40828f00940098aee8277004c012875e8237004c012876c80af004c012805681f300943ae40ed804a1dba01ac0250069039e012876a81cb00944a240cb804a2a5a064c0130b4502fe00980250f8902be012892c815b0b6445388a51c3222a204dc2eb000901f619b8f1280d305ac7fa406585022342030c911121216c4056405f851206b44c540198c7211747ce4017802e15841ed80e91f26164479e86a71e822f0412780190b2a43fc31984050c761c041168a0b11f9006600b8591002a03244da4017802a005c59983db182e3c34128837f031e29b200bc017003218440324019802e0f6c00c860313de1a7442e4019802e0f6c00c81870bfa0f747f44019802a2ccc63080611d06399424a847b002e0a245c4805f011a3f0415580af207e1bac7c0801900d2329c1c8837f1ed20f740dc807d1d3e3d24464407d918a40bc59b40698b2a1294116405f85122ccc74b900b056e41bc02f8f690ce611cc2058bc480c300540648017802e2bf2028c2e70605006603e814e802f006403080150dd62ccc1ed86e7092a136400b86731cca01442fc860300be01a41048f1280d31bac5758df500d2029403ec07d013502965a389311191026e04d889880d3165458d8fbc80bf0c7c1a68ac91f79014624a86e714da014419b834b06f60e1c0734051831a061c3738a6d092a0adc3d88f131f8200fc09d814308be05cc31d837f0e2a1654669814e803301841ed801509be2fb401180170032180c0d684010f021b042ea40198dd60054599806105120f6c26f801717da31842728e1102da24cc0b080b3092a017c7a886090be200640c4821f0c56014415b87b1073600fc0a18f350e99014618f834d00d20c2c7004019832606a47ae8019069a0aa43a6839c80330e541cd82ad0e9a006401f81470e12117a00cc043082e24dc139401787b617f40c68faa802b005c55d8019019e005402880a5063e3d2c19b834b082602fc2dc83c10296004c2ca870511fa20b447188d3121e3d2423f828119c6128c0658079194102fe18f84c501a203940348281017e0f6c140831f0b2a1c1447e88e3120e11fc73180711d323c3434d818d1295039673285950e0a01a447e88e3121e241c14080ba81971c1416588ad037e243a05fc5951f7e1c1447e88e3120e02ee23f8b5c814b2bf405f803f00a2005400b8abb098a006406782e901a21b9c15882b3035a062406580a5030205e408c83c907b60f5c18d805d17760392052c1870312010401f80a501760dcc0638f1301cf046c0b940bb8dd603b4078862701ce300c05d839481cf13c41eb81fb01ce2c1a078c7431656074a076c3db1eb217f2052c187031200fc37580ed02320c6c05283db1ef21d3412540a58dd613c426280d101ca0f2427280e7160e189c0528655205103b627884c501a2031c78984e507920f6c07240cb83121bac07680f1019605c41cc83950e9a1b3c364863281e3163c7c985910346092c394905881db136c27886eb030203c458380cb0b1e3e4c0d183710c4e415476640cb8b3211742328638817f0ba457e86e7056206a47a740bb849a1cda052c3990da20e52028c01709e21bac24a80cb1e9602ec02881ef014a137a028c01709e2005402880cb1e9602ec07c8abb05d2388c1e383f9017e03b207cc0c70b12139205fc47508b202fa076c47900ba1b1413686cd073d02ee0748017098a006406782e901a21bac1e483db01760a2471180e502b607da065c051002a1bac074801709e2131400c80cf05d2034402080ed0e9a02947f5833701960f241ed80e50176388a065c03f092a139440a8b67019503b60208017092a13c417486eb03de11dc0768337050e056c15181f71e220fe421a90a881db005c24a869508ee1bac0f780e9002e13c42628019019e0ba406880ed01f2080c1fc83c91e8e0392101c03f16ce005c24a8429086a1482076c4770dd607bc24a80e909e21314068902301ca0f241fc8429086a41a2072cc4b00e223344658aab113901c60128013050224c459b835f061639c475884511922015c04087b3041d014600a86eb002e0ba40c1818100a20394144807101e203b423b820d086e1b12076cf4b008606a4158407185120ba48138181002e0f5c02e826d05121bac0f780710306125427882e908ee080c2b084e101da0834214843513fd080e15980e9063e0e3c36e879f0c7619cc3908703123903960f7849509e2039423b840101da138a072c18305d23d2c02189b3092a13c407284e282f313c414484e501ca0aca038c18103ee01c4788817880e30cdc03841f7866e0f5c02e807186d6080c5f240518302005c074801505d21bac3a680a5051205e41eb805100e201720bcc49509e2137a028c2e9002e00540c080e900a205d455d80d107b60f5c02e82351e8e009400986eb029e))) (q (q (ReplayFast.packedGroup 6 0x67c17b90471f9e36cc287462b8c56225c47882f7123a3f9c2e9462b85ee245448e85d311e236cc809461b9b0a0ab2307cd69029d04960fd814e80b32f7c02c81250c36183c524461b824a016430d80231925049609281bd1159184e52c83f2824b0bdc478861b112e2474092849305b202f41858ae911a5049647882f70ba6186c309405989ea049445682f700b2241c48785b11fba2b7230dcae5115a016448382f7123a427448781bf196a1d2c519891480b30bdc02c84ef021d09a62488b8280b3362c47882f7112e02f408784f500b1043e432810f04d117ce074869b0bea17cc1ec8607831a3e7217bc0e9045e320c68a88f10c0e2de417b8613967a225a303c4f509f6303c47144cb89961b92049c2891ef9000e2b0809518e600e40018493012641f486586e907e60a240d380048007158404a8c73033e25dc1f9800314ce41ca001c561012a31cc4bb83f30072181c0018c868c0f13cc2b0809518e600e48288fcd0c7a2f0c30340938e3a31cc24986e905123f3430980931d820ebe1d783f281270fcc38e8c730ac23f2c0498e191f8e269c83946138e3a432c6394607833e03a453382eb05120ac40d281e08c03025c04f84728be315b42b1803901d208ba26cc2e919b112f625e8f8684430d344e9828709b217c454e8b8f04023bbc1a1837f044229c22f8c28713a624dc63280ab06fe3b4c0c48f6089b3152c20b81130516136225ec675124504ce4e9849109da04cc25e80a70be112f627689d3092204cc1c084bc8be30e0420b8e07058511d6053828488032ccc1ed85891e590e161a68ee10e310e062a98b8f0a9607fc22f42ef85c23aca142c2f305090b7e47888e911da26945ea8e7e82cf0f6423a840082bf057c0b380fc82cb31b420481c502ca03f2117c5d3045e23f47b38c83012a236447385611596285c446422f870a23e41c088f50dfa18f47e485d30e820e1447c82ef11460e0447a8cb5111a3dcc45b82df100a0fcc4fb869b1c9e23da034c2eb0e82278470a822f00d227da1c2c5f1116e0e1447e85d3157e11541f945f18ba6175630f903085a7066c13d82d3053911c62a084708ba7175447c85d317be23622eac03905de17c43788039070223d42ea88fd1c3223dc2e98ad911b117c601c838111ea175447e8e1911ee174c46c82eb0ff1178e33d814e8bab174c63488d88ba7175424c82ef0ba60e143a382eb069a014c523813f04d5174e01c85d505de1bc437587470ba517561c088f5093223f42ca85e30baa239c6398acb1d7a22322eac03911fa0e0447a8b2d11f238640eb88f685df17545a982ee8bab17542ca82ee8baf0d645fd42ef85de23642eac2f50dd62b3c5de42ef85de2b9444642ef8baa22dc1778f9b11f90bbe2ea88b705de189477485d5116e0e0447a85d711ee299c2f1cb1b11f1175e01c838111ea38644c288f88bab2a444e788e6870317543a385d711b216541c085e305ea270445b8d8b13c6223454888e68bdb032c7bf81468bc717542eb874b0e8235ca1c0c3810baa175c3a0874b125e07822eec0510366309c7a5438187e617543a385d711fa0e0445b45d78baa1d2c3f9405b96d2016c5fd45d58baa26ac3bd8cf30c3222344739031116e293c46c8595152117564d5877b19e6236444688e718e62b2a2e9c8fb21620cf45e881391f0117461438e868b9f1cf438a871313a626b45e889050b96173c1b78f230c561cc22e7c90d0b6203a447d88e108fe13e22e5c73d0b7b2da45fd8c0308ba11846d04497892e2bf22ddc2d912b5168e6ad8b33136a18243498bb08b3f0bd4697459b933e052a2c8c0350fa5162e1e18e348ab7156c203458781523d1a2c1c69d0c7104ce3848133126d13ce27988ec8afb2dac47a456f8986203c5c7455b8fbe053a1f2ca6b07c9155e055862f008515564dd87130aa60b0a29bc3c3186d14be45b8f611191065e0cb832b1e1d147e0d2812e8a2324247cf89108a030b5c14e44f980ca1b92272c8ef1f86158c07488fa89c7142c28382630a5a039a26dcc750d9622aa26cc49312c513360d68e12899709ec14088c113c2234a127c6e105b60fd41278a6b029512fe0bc879289671dcc46e449f8aa62e3c161866f0e25127625f88ea83db07b448043d58a0a140c59b83d488e7056c0654471828e032a044c8a71c322292009c013011100960128db683d7004c01281ea82df004c012816e88b3009464f4457804a004c74e444b8026009479c44478026009433c4443802600948844437804a004c35f4433804a004c58a4427804a166a20ec013004a286220dc02510d91066009802521f50ffe0098fc487f3004c0128f9687eb004c0128c2087d7004c01286b087cb00940098a6487af004c0128e468797004c01283ca87ab009420c43cd804a315a1dfc02500262b821dac013004a132a1d3c013004a1b520f1c0250026078a081c013004a040a176c02505d90e7e0128fba873b004c68f4395804a3fea1c8c0250fb10e1e0128cec87070094327437b804a40521b6c025002639721b0c02500260f921a4c013004a1e6a192c0251d250c360128d548613009400983f484cb004c1324307804a004c5454305804a004c7d941058026009408242ad8026394a155c013004a32aa154c025002615f2151c0251ba90a0e0128d7484ef004c012844a84e70094009893a84db) (ReplayFast.packedGroup 6 0x208c31d8f6711fa08dc3818e771ee20ca419388b715fa1c0423d853f074d07fe238869b06fa305c5fd8019031a07fc78685f508b625bc1f1825f188e0f9c26a84c30e1239ca1bec4710d361b141ac84710d3608bc47d8b6909b21b9c36083c908b625ec12f88c90c761b0c47e8e7706fe0df43338e39116d1b0e7b3847088b711c434d845b17023e7478b842b031a029c2fa84d507ce130a360c471045e23ec78681b9038e228c16d8c710d82232226cc69b0dd21d9c0c88e4d124111c62ef88ff08e20d6426c88fd0e4a370457483f9119113662388359045e23ec47f84d90d8e2ba436146c794620d3a26cc22f09b223ea238c8ff045e23ec23888fd0d8e136616e82db05ae223445188b7069a069426c46c791fe11c447e8beb0d87232433c822f11f6296474f88e7069e06e41ee89210dd119e678a88fe88e3177c41183f9119231ac5ff8d71149a19cc344831f0ae21c8c47c87030e0a0d94321864508e10fe6140835f046e208c59b85730ae239c41fc830689ab023411788fb11ea1a6c36088c905021b0c60b85610032063410285fd0bea3e4c1e488e70c22228c17788b70cf21352361c69b0d861b1600c8171031a428425746c386b22da436088c90502023411788fb0e7a23f411b8dc301520a2444686e912ba0d3a360c69b0d7f0dbc63546b982b2057456646b386820f1467546b18c2a0f0c6bc46a38276346a34bd0eb08bd1a56232805c8d270c2c75480b5015d1a4613d8e708d0f012c464467981522a02337c8e7111a2a044a4466d86b20dbc63888c88ccb0d5c45145d98dfa208c2ca818e8adf37a40a382ec846f08bc47d823705b6228a23cc1951982130211bc237045e23ec06782dd11190c362d88a43086508de11788fb05ae22da0b7cec5029504be70c88ff0b6208bc47d831f10460c3445b8fad032a08dc3978479111a215416e812f1192092c140814706ba3a9a097c88d045e23ec16e8287025e278415b88a31e662b740a4867302de259c54044ad825a0c9223cc195063e11e426c88d8861b16c42e285b106560c320eec5b1144a23d20d1c8f704f62ed411788fb11fe09ec7388a271f12126441184ad029e07744a881a2895b2dbc47f447989322b4a21ccd3b151a2e2c35a423191ea03a448440a1894e426c050418b85163f8206dc69b038e32ea053c603078617640c586e90786180c2ec8a41144a19942498187031225bc05380db0ade130c21c855d0d3608c206dc479144a0f0c30185d90cca061c4b785f90312065452085b90cb213d426d84f70ce60f2437380db12fa12b418f8667123222fc4c68f1311a1199e249847b0ccd12b6249847b095a199e620834e895b2c3445f40db9b821c8406d44798786180c2ec831b830e1a244b742318dce18ec29282310272001418d870111a5029e2568a250786180c2ec818712de30c452084790806008c0538e0e88f32a1436084788ccb0f0c0d685d8859f3514167464f8c76383c38180ab1c6d18d610f8318831f2dcc2d287010e0a063c20f82a28c571b7c7c1440b858600dc20586308a87108c01241dd83ba14d4298881f01c9077641188d90a860392005c00b001e0772303c6a31f25179e13d8e0a8bab015c3dc45d384f60b922cfc939121d15f62748e1689f71224057442f8bce318a12bcf6b085e226a12ac88b1d6a22820e6c1cd04aa095c63543d982f21e12034c3d900d112a6008800d095107862038b3881633f047c0406983c202c482b84fb0162078481880e9045e181c2cf80690baa18642e98eb90af917561f980e9045e11fc4858cb1206216c430c89028ba72f54474459f816217540f0406983c201a4058c0b107b3320c0f040b183c203a411780030c5602c42e98bd5104a0f62058c59f01622ddc0f0462b9b16167a1ecc47f0a763e242518d2b03ca0f64281459f8006167c3158acb116918ae2cf81e101d233d4117459f80060784074822f093218ac2cf888f0c4a2f54842873f04ea0bd45398e5518061da40e2459f8b3e18ae442860711220784074822f08fe18aa317c0e9045e11fc44888850c573cc417b888e8c0f18342f981e08b3f167c0f0450f9b6228144198a6e87b30e8c01a8a7685f301ec090810a83c312641ec819f05f2078430f8039045e159c4d3800507e61c941ac8ed103db0c7c5ff41e1807212640cf822f0ace1bf46b981e1155e143c0588a4503d9143e37e847f0a762a3c5bd43d987b210fe59681d687b30be401c849900060f640f08d71075d0f6630682f90932299c00283f312ee10fc1ec8e030d12181a17cc03909320be44bb822f09af159c6b842f985f2126426b83f285f3126401c82f9033e25dc1f989cb0607000c59b42f995ca0be43128039093208bc2b3898505ea273439283590a1e0c0c84285d397aa22e2287c0390ace2cdc1f9430392660cdc1438fc120bd0be64c282f90c4a00e408782f509de000c181850f0ba62704578450f8932067c01c850f0fd90c0e24c8303210a143c2e9430386062d0c1e08f4a8ba72e8c45a450f8a1e02745d1888a8a1f14ec2878abd1115143e29d8acb10421c145b9832b1ad20ffa17bc0e91c95016617b850f00b2174c4718ebd0e96225c69088f11f9e2b2a2e9c50f0c3e174c4d388c08ba701640cf82f70b2a238c2e9847f0a1e2a3c4fa450f80b20bdc28781d7033e25d2287c0590c56)) (q (ReplayFast.packedGroup 6 0x13144ca872102ba15c413d83650296267c0ff81bf1146077456885e883ff17ac2f785b507a5040e263810280db005c45b88c904fa094447a85b1056601b453486e480db0acc46c825111ea16c4464812511fa005c45b84c5056a23fc0028caf0d02283c5b781ff090204ec47c87db0e92194c1e98ac100d90ad639e8c7883ff29143408a0f16de07fc51d42b39192049447e8f670cd233f447f42b191fe31cc5224251824a23f41358250855f10d46b5426b8e7a19644d68e8b0585094609288fd002e2324002861d207107fe2cd90dc83471cf424f81378e7a3e2a092c017116e1a1c00b88b7104604dc47f8bb316de049447a8e1f149a10ca0a2c0f50b5d049609288d9028a1ac447c4137828a2afc47c412583fe005c45b853b024a12640a288f910461c141958137034629a20ffc53b028a23e438084231f52068e07882370bbe005c0d188b683b30cac3228670828b005c45b801911b21bf42ca81251f12208c0f28d2b0196083409bc6e5094a16d4300412f8cee0d22092c1770e090296237898280ef02d4155405f843a1eec3f382b5065d005e00b88f700be23f4411807711f20294464828115fa11ec00c86e511b216d40ec40a5969e0cdc143801711ee017c47e847b003223642ca84a5011a0adc06e8195141223d203bc07711fe017c47e8a4d002e23dc5b7812f1192029409b81250922010460388d8824b01dc47f8a4d002e23dc5b7812f024904de19b90f8825f005c47b805f11fa08bc47d88231b963edc102812e814b23fc00b88f700be23f411b828d11ce31cc55b8a590bb2232480f888d085e19ba03bc01711ee08dc4118abf0d161d0c07888c90e62239c140835918063dc421e839e802f005c47c868900ee2f043a189791eaa30a203bc5df00be23f447f83f9119201dc6398d7080ef005c73288f8802f177c02f88fd051a208c00c88d90b2a005c47f8eb707f2079438288c905460a1c374812d08f6129200bc22f11f608dc00b8077037219b460b8561002a19ba03bc22f11f6006400b8a6911ce3c341e480151881005e117801711f5017e09b88ff00ee177c02f83850a4a05144738a5911920884052414580ee2fb402f4125969e232202fc07311f201dc09b88ff069a08bc47d882311460b6c02f88f5028a035c446801911b207fc14486e908f609444648de90502283c1858e7d0dca02d40924251869a2ffc10490cd0686061e0c383dc83ff239c5408d24828b08bc47d807711460b6c09b88ff0a4a05144e9855304421c244648e9f0cf206e45ac85fc828b08bc47d813700ee228c16d85df11fe0a3446c80a505121ba423d84a5011a2c241ed8187031221441ee852f219a2322052c8d911fe239c5348c73157a2e444ac838d0b5101de09b88ff00e623e41a6822f11f6208c47b8675014a228c16d81bf1f3e23d4350877915ba17bc1b2852506a61b7c1d685e511b22914252807700f205ca052c07311f204dc47f88f70cea051447a89c1014905160a2808d05ce01cc47c813711fe23dc33a834d045e23ec41185b1014a08841438a5b11b2065451985c50c76292c00a8525111a0da460a8a4305050516173807311f204dc47f88f70cea0d341598287014904de1a6822f11f63d9c36c873d11b209ac2928145132204740a188f50c76204c1dc83b7026e23dc4c485b1032a3b6415c825105ce228a09bcf67002e125a078c74301e22d8c7c940f18e863cfc078412f8cca23d2039c34d179101061048fb0803301047b388fd03fe23dc097847b003223d42d880730dca0a04464401991fa010400c836f026e2322097c12f11ea04dc57488c8826f08dc11788fb008200641ac81ff11ee115414088b720920b2414481ad114637c45b28a80825f08dc11788fb008200641ac81ff11ee16c403988c908aa22dc1448df111ce0a0461a82c911462a040d28b6480e701041b78018808323fc00c83591e022ba40ff88f700320d6447f88c9055e23d402088fd0e4a1c8c33484bc8083208c39285730ae2372c1024019808223d40ff88f700e623f400c81370e6e1a2c47c863d160204bc3814137845e23ec02088f503fe23dc03988fd104623fc7568b6f026e22dc57e834f1b8228c46b8836d119104de5b788231c3e012c5d988c9086615cc6b840739ece23fc0ff88f70cd223e467d88c918d62ffc8368e8f068e0462020c019008204dc4648073116e0a240d6835511fa193c1e185da80e73d9c59888fd00e623e209bc22f11f62ffc836831f026e383c34b83c50d660ac42ed404183fe08bc47d82af119231ac5ff906d063e04dc08c8e0f0d2e3a3c02086b318b60ac66a688b6855f23fc0ff82b111fa006c1be8381055d0df65128004856308bc47d81ff11ee208c02588b7141e2dbc3408147049623e4328898f1f6e228a102cd270865006600c819197fe41b40b581370231006600c867303fe23dc464819111f208145ce860711ce0ac47b388fc8563052441183b5049508162328e8f0b31064633985610d161c8447f401980320644102818918d607fc47b837d08ba18c41f38f9311ce3d9c31d88c911fa1c0c73b831f116e0ac417482e7111a2c8c451437d803206441be83e79be2164a1becc6b11920064102805d050205240c48f9311ce0df43188f171ece23240ff88f711fa012c45b8afd0bb611ec5ae88f486fb232414081ff11ee) (ReplayFast.packedGroup 6 0x1a6328902080b31a1409d8808808b23c47e784ce807313dc2c5401985b23a6a001c0ad0072026c00186250c1a187c0878019054e0164034819e8033026c01c871d021e2bb405680030c1a18943a0801907e606ac04a8a17008a08f465840458e3a2bb4022819f01d2005c03781bd111501be565806f151d06ae4ed8256821f320c01c40958032025402c40038e823f8c4f48002812b01a40d54003800601162b0809480071c7457690310006016472482f5021e1d040228ca7033e14940de8a8f111506f6565862e821f1c7457690310e8200641f98cb1097208f2056c0390e8203a438e809b1b1633cc5768003068e0162001c0690006235c4ac88888073026c00c83f3007202b40878d73183a0012087c01907e60bd44eb8c2d06060162056c09b015a043c0de8059013601a446b80390032184a0dec01907e627cc5ca8004833f067c534801907e612cc658410f815a067c01c8019190a0fca056c01907e613bc0568621101902b621f84ef00320fcc05682f719b60012056c05900d2050204dc09b015a043c1698bdf03ae13d466d87f300b20a240de890b12022f54175cb75002d06f601c801907e60d7c4ca803900320fcc1af828117be075c16984f519b61fcc55d8b7b037a16ec45442d3837a0cba087c0ad0072006408787f905ea0bac1d7410f815a13d45ef84b1021e2692056c4f500320fcc3a0905716f22efc4d582d1190622d445088e9100a216204dc5f100320fcc04d84bb166e00e204dc1bd18d213d45ef802300320fcc262805901360b4c05680e9002e415c2958be2815b016400c83f300722dec05e80ad0615026e00c83f316e21fe43a0809a869303a400b43478c3240e21a2c4e30a52141a197c0191d8d0bde17a89d085a713d430c858a83230ecc3514019803225dc00b819100b201a440f80cd113e0d1417b88db065e22cc856827b05a60cb41958ce3137a35dc01a879885ef0d142ef819100b201a400c80cd096a0bdc01c83470ce61bb217bc3450bbe064402c80690032033417b434783220164034801912ee2fe21a2c01912ee064402c806911ba42e401c902f1ae10d0e49c863d11bd0cbe00c8977050e0cdc615905f03123fbc18a8135194906464e2894d126e3e0409c90b0803331a400c8ae90926064415b8059000602546b88038858f0d143868c0b171d0ade2488ae880330adc1898ae90926329401f845f18d2433400c868d0d3a1c3c5f4401995d212441b78493056e006423d810112f61014639850a856f082415b82b99f62433215bd0c51f02005c31d894d12720162022c69b00890ace1f988d0848f00e448d423783363964177829d025a106a117cb7318ee032a0f4cfa103d107be36f8e6a801300243b84125a2420eea05fc7190c6608045c7406d84fe0582031c573211a1c8200bc0bf002e00642ca4017824a01b447b8063002e22dc05f88fd046e012c4648171176623fc4118d450e021c141d9821d01ca1a440a7412580da23dc0318017116e02fc47e804b119205c409288f90d12104c29f8d770e0223d431d85ff1b35049605f88fd1b9a049447f8573017e23f400b88b71a5639f45d988230bd9049647f8a4d017e23f447f8d69002e22dc6958bb3104604940c980e50a7e16920b8c36f182d049647f8e7d0c1d018e00b88b7017e23f4031804b119205c40b5906c80c7158409288ff0b3210f403188f5017e23f400b88b710461c9439082471c3e35dc5d980e503bb29340a74063824a1664232806d11ee018c7924125817e23f400b88b7009601b447b81251f261a9c1b8858f11921cc482a8ae8824b02fc47e8017116e164c7fa804b0d7e232205fc06d11ee04940f788e71fda23fc0ee822f11f6005c45b827b05ae2cdc464833d017d07be092806d11ee13142c9873d0bae01b447b8125098a164c39e8bfb00da23dc2628593045e23ec00b88b705ae09ec16381b906e607142308f0c824b07bc00b88b7045e23ec16b827b00da23dc0ee81af11fe330c09288e717222cdc464833d0dfa208c47c82b309320adc47a82b90a4a1c6420b863b023a0cbc0c985ad0d6a19ec0a780f5086e12244ac432f806606742a382a10b8a186c3f742b985ae09ec6618b911e1216a4237846d029e051c3e682b90326106c0ce8b9a857325cc093829e856f01b405388f68567077400b88b700da23dc0d788ff024a239c5c88b3711920cf441188d914d22b2c67b801311ea1de429284408563064c22c85ac83df01b447b81af11fe077459b80e31191049603688f7035e23fc0ee8b37024a23220eec237002e22dc03688f70ac206bc47f85710ae609ec0ee88c9009a3a7c73881cf02dd077603688f70ac206bc0928c72835f1cf479e8a2d1fed049619e806d11ee08bc47d8017116e09ec16b80bf97fe0d648668a5f07b901b611788fb002e22dc411812511fa01b419e81dd11b202fc26281af06b20dbc86688ff087a09ec16b8aa1058e070456a85730506052c857878903de342c47a87790a4a254454780c4835f049447e8beb00d902fe09288fd00da038c47c806d024a23f405f8251035e23fa128c33d0e7a0dbc70a873112ae3fd205fc1dd11b2239c1e88a69024a23f4036833d05fa005c45b88230d7202fc12888ff0e7a26b447a8f9f072a090c0a742518e3a0ac20eec12511fa19a447c8f6711fe19d400b88b70562))))) (q (q (q (ReplayFast.packedGroup 6 0x39141f342d58e422b142d2429586ca0d9c0e9403785a2000c27186f5006d068e02e84af21fd00de0d182d5006e0d240e2827b07e60a547b3873d07ce16f423f8b5d03550a560d182d5006e0d2407fc2f507e62f54153403780060b541f981a307a20a540e282d1126e00dc22f83e709ba12d407f44dd84f60c0c31d847f0ace149c5ae81ab17da095c4a8881305261b9207fc45f03060084287851509e211d428280ff1ffe137425e45158566134652c8256852b0a9c0e283030c76387c3818eb71aee2ecc01a82950fa62e6a0d1c0d105aa0fcc31d800305ae1b6c05b88c31036068c4608aaf17da22d46438b1b0e4a150429f82bd06ca0d9c15884d10e06086468141a380060b5c16a83f3126e00dc22f83e7034609cc28788b084e7000c05b88c3126229646b18bed07f1068e05b88c304e622ec30881a28a1f044c7c040c7818e14162788c2489ff008430e8c6686a327f41a8838085ab000c27f81c505aa06f4010861d04d20f9c32c863b1d6e0a9a27fce0f05ae25a431d800308be0f9c32c8eb7118113f63bc83b5081a0b0a27cc113097913d62b985710e3e1aec5a28de70baa0542167c5670a560b3a231c40d076907c61a881f084d313dc1348462890319d42f486e5148a120423e8483089a041a277c20d094d0fee27b90f481ff13c423a80ff0f8e005c544845307f50bc62078630814325a406886db07ce11f433a8d3b0cfa0bc405044e58226005a050cdb1159a11f40a582d701821e0c4cf904f01410eee2428f1f1ad234047a98d3b0b350b8614682e10775138e4b481c505aa06f201cc61d014e008401c44dba19a0c5a26cc561097913561c68724892712d424944958ace063a0d4c139023206a4249c4970085102e509814e87a71254249805c86f71c4c388849705850dce29e8ba4853713dc50a425381220f5a108c8f11b62238a06dc56101b506ee31d821083472fb401089a31169041e1e981730fad01060208ff917fd036e298847f1f0502de07488bd016e23041a489390c8605e4382821d04a6131440d812b020e15a40dd81a301ca036c22c87d7029e000c2d786ad17da22ec0e081fe834702dc460834902f21c1418f81a2837702dc46081c5069205e4382831f05ba036c0d1cdcb116205261b78bfe81b70d240838569117a02dc0bc812b118224e43218705043a068c45c881b0546039418280db029d041e1a488bd016e05e40e2812b118224e43218705043a18ec0d188b910362dcc2d482a301ca032c1828107028e116416e80db98e207040dd88bb01b6226a083c3490292041c5ce899a84a7206c1a488b5190e2cf477580e9117a02dc460817912722dcc382821d0a25068e1a480b717aa230205bc1a305361cf413c80b7152a3a2419e83170e621ccc129816b0d290a6e05b873d0692274c5fd88b3047a2e1a0d1c73d069204dc0d18525116611fc25183b1135a196465b82c312e2352a084c279152a0cf414d40b786de2bd44588a95016e0dcc39e89ad173a102a05bc3490e7a206c38e88b9194e274c43a8525116a2bb464385050a0624943728109016d025636f809484cf158c1bd415182a2099a016c02f0059021e371808684b315b412c44cf8e7a155222dc73d08b500f601e8e6e899713fc2ae44c389fe156208cc4ff0231104627f8410802f148400b44bd8a3a005a25dc549002d12e62a68016896b154400b44b18a2a005a088c111002d044e0898016822b045400b449f8a32005a24ec54b002d125e2a78016892b162400b440f881e005a249c585002d1036206801688eb125400b44278926005a04ac6e101290dee293850e805b00b4213400b80160dea0f1c1e3053d0e2616b8690808f0e2402344379e6e10da224c531089111c627990848803100466b41638e12058a236c2fd15e11196006860088c7029c2c543a1874241d219fc61d067d0f5e00883d688c313142be445f89ee11d20b3c60902cd01f6143807c88b70d3467344558e7a2d7a220c61d21cd0c76248831c887f154c703442f8cba118a1b8c0e906e10fe6793825687e73fc40cf43e797a6075a1eec6a905650f468008246879f30bc18143bb98ea0cba1dac51b002d0ebe2918016875b396c48a439f85ba2242001c00309b50e3600184e48703000c2e74065800601921bec00318a90186001806086e3000c4a1436d80063ff21b4c00320a50d4e001900c868f000c662432f800622aa181c00310550bee00184fc85ef000c17d42f58006244a169c0030e990a9e001891884af000c47741d7800623820e2c003117d06f600188948357000c486419f800624120abc0030c4d021e281850902ae021a0bcc52b1181026e1e7809b206505360bc878a821f101428140e980d21a2c39d86531cce2ae4161842b0c6102b60578a3680d32afc05680f100d203a400b810f103a234c46388cd119612142b185b10dca24e45b9827b1386191c151410f81e201a40748017021e1214246848b104223c447489391b96270c323821d08e5043e05680f100d203a400b814d021e158c140849d0dc90536487887d120d043e056868b00d203a400b852b01d2005c2828101021e243c48385b10995043e282862b13860c0437240ad81e21d0c345880112f23d540e2409b829a1a1204ac5b3074d01be00184f880d301a43458b3480d31a2c328863100d203a422e8f171015) (q (ReplayFast.packedGroup 6 0x1b92152c6590dd909b632c8719063e3c2c1e284c1011a0a92056c27b19c61b942468107015902fe3908673017d001e00383a904d90f9e2068017018f031c08a907887c315dc6b843d19f6210421dac887167a231a1bcc5630ace23ca19fc4911b5d057e017834d02be1c62152c5db032a0a9216cc569029d00fe01f893702d505b61638553007e0d1c20b8f67071e0cf41238353056605b41fd830a858f0d3411c411193be109c24e811105861c942b08462822304443924297893a1c6421384170cbe044c272845d219a280a088c9df0ac2127438c8427097a0ed420b8661081e18a40888135197201742608daf07c20fbc7a681cb0bf509be20783b4835f06f467a81c483472eb426f4183881a18da0afc43b05a23b8471c832f05b206f207fc337023a3bfc866805d022a2832063c11318a500be001802f04ea0de4271406780960aca01bc181018d00be0b6802f006e091c0338349054e0f9c29881c503463b3a033c003144a00bc01b8247069205b407f4037805e05b41538003006e019c0af861d148214ec1f3415f82be00bc0b6871d0306000a033c15f005e05b438e800300ce060e0c1836c80cf057c0b6802f006e138c001806703072fb41c640678c3a290422082a705ea1c7401081c505a206ac33a8b2905661c8c1ac82d3071a159c27881af03060cfc0218067081a0fb20d7c399067606ba0afc02f05ea000c0af8bed02cb29140d5415f805e05b415382f50e3a138c0018021006e0b4413784f700720fcc1b6863d0c2207240b287010a4a14ac213811d097a057c02e426f805e095c0b682a7038a0f9c23e853b094a068e14b870482db00dc0b682c30e3200bc27180370346133c1e8849d0ace14940998257090a3bb459b835905662c2c16341a387ce0ff41f9816d005e000c27181c504f60b440d1800302da12d4021826f058600dc3ba41a388fe130c5ae8183028606ac0f38bed03450ff60b682c3005e000c27182d10882010c0c18779096a050c5fa81e709e2068e0598eeb04ad05b60d1816d0e7a0f4401783fd0ac2159c1c6840988ea118a1fec02f034605b401b873d153a0df20d7c4f100423e120d1c16d0e7a0f440178003006e071413d8553092e10c421a83e708fe068c0d58b5d1772067a0d1c02f0ace0f9c2718003004218445f683fd04ae0f246d8416d805e000c271802105a2329c2928553086a0f9c0d1861117da0724588825700ba2af40c0808d03ce05b42048399035e0cf41e8826b94b20aca0d1cca70aa60f9c24b847f007e00bc0e281ab034610a41358f3107e510a601782b319fe0f420d1c33d17a105ae08e840d002e0ed40b581a287f3080458e90cd096242ca199c40f21990cc67bf872101321c8a0d3c1a7038e062a178c0810a110b5e137833904021732111c28b04450af633e85e284e73dfc52685e30e4107ce7bf8a4d0e4219ec07a411d8d3a0bc2050c2bd0c6100be00184e3006e047407582d717da184401080a1116202dc4618c87005e0f9c22f84f708521c82017c2d7000604745f68c87016e230c01788c1103614ec0c740a18142000c08e80eb09c5028616b8272805f07cc16b80b71186138c26e86db014200bc52c813307f100be46186fd005e1ef47bf8a4d1cfa046a050c4dd00060b5c05b88c3023a0f9c5f680a1116900be198802f0665137600182d7006e0b4426e411d85ae02dc461811d0db6358c45d81f3063e33ec3918b5b1161047616b88bb00060b5c05b88c303e60b4427186ab006e034408e83f309ba23045b78a4d17fa12bc51283e6895f04ec3ff81470a763adc10e805f0c96372c229c0f51f41047600182d7016e230c0f982d10d56206c01b811d07ce13744608ead0a763adc5ab8b6f149a19240a380cb05770ca402f411d85ae02dc46181f309c6206c068866911823ab45ab8b6f149a051c229811d0ce63e7c15d872288a71c044c485410432074a08ec81b0c92032c08e832918a622c21fbc6310cae0af6206804283e70b5c40d80b7118607cc15e83f707e6114c45d85051ac5114e25782bd03e6000c16b803709c602dc461802108be13dc5f688b514b222c407584298ce618cc318820108a6010c2148402895f0fdc1f982bd03e60b5c40d8003016e230c257860b1176141633f866911821c0c3828a4d0c92150421944af857a0b5c00180b7118618446b143f7857a000c16b80b711860fdc30b86051ac50fde01b8b8500050af60f982d7016e230c01b893111620af4460833d0e320e4e5a3849c857b0b5c00180b7118624c445881f3006e073c37e87050e462adc390852502f20d3c2b0859d09ea12f445e811520f21bb20f9c2d70a0a000c05b88c303e6358c5f6851883e707cc16b84af118202dc461893111620cf401b8b470726143c02182d7000602dc461893111620cf41688ad707ed07ce16b80b711862d1c271803705ae12bc46080b7118624c44588183057a14640f980430727125c54e41f389c6000c22082d10006138c01b82d7067a1c4c1c9802117da07cc45d823d15350af62828519098a1b6c16b80b711863dfc73e8a4d0296267c15e88bb1ac61c8c15d81fe857b184400140a1990e349405082bd0e4d146628282d7116a02dc4618c8701421c8228acc971722053a282c3e700060b5c01b82d109ba391446044dd84ea02dc4618749183e0dec67f88b0895f) (ReplayFast.packedGroup 6 0x44408683c3101618cc3398c49168e109c24e84fc8223002c32c8dd9078610fc29b849d10160f42086c965001502ae00580ab051214ba080c49303e21de206bc6591a1102ae00580d7144a02ac080819503620432055c8b31ac624c4055410d805e09ec005829d05420c7c09687790a4a124c5a3856703e6359a080c00b0c3a425a06bc6590c0a2e12055c2550a9a22c2019c34d0156127420b402d8586105a005c02d002a00cc0058903005e14cc4678281005a035c099847511be2cdc2b9823b0ac9002e0168015001600cc465835f005a00bc4ca8901180a04cc01f8100801700b400a800b005a0344019802f001a1bf40868005200640ac44e88b11e1e27545818c8d215e115a086c033005e2a5400581cf001a39f47bf8eb1028e053c0a587bb0f4e04344588215118900fe2b389df166e09543f4400b805e00cc01680d11cfa00fc002889d001622c201fc11106be04cc0888229084e12748528af1007e0b0c22f8416845300bc0068a950ace09cc1af88c7090a14841d44033805a00540198903005a00bc45e827b01ae02842a6839f11be22a41fd819b1342242a06bc0d7026606a626e88de81af22f44768b47090a12fc5c8857f0bbe0e243514033805a035c0198229114a0b6c41282fd005a034485388b909ae02841cf83fb11b6240413786750d4206fc36f85b507ea0d941b38c3f215e14740a387bb094100ce016803301ae00ba019c02d0066035e19e80d71c26062403e81a91fdd00ce016822905fa034426b80a1073e0fec0194237846e226a019c00d1cfa3dfc5268033028e053c11e87bb04290fee49b8a9d023a125c1fc8042873f0cf4287421584f6083c85786e5094207ea019c89f1166002e7bf86fd04f6289c0cd82ef028e3c3c09687bb066a0854019800a8453153417e802d04aa08a4066437f88ea0f4c08a42558ace0e7a114c33d0142159c05f845f126d040623a823a805b09540168101119e001459b84630a65040612a802d020208a4465835f166e277c1da8fcc845300b4630825502020dfc6bd83fb0aa224c4185828114b2283c03882bd07fa08a21fdc3fb08c7159c1da43fd816a083c1d443fba1a22cdc1cf83b588ea2bf21cfc527149a15521bfc02d04aa04047bf81111cfa29341af814f103a221c57f90a5118e2564243848902e504066308a95000a232c40e88b1113a221c5148ea913b239f47bf81470202053a14bc47f0a4e3a8212acd71052e09542b382be84ab35c401682970ada0dfc6438fcd04aa235a1bfcd710ace13e215fc33d050e118c2a784b5092e010c1008eef1fde0dfc808426f920219d45cf42379ac62b7445d410183f608da050c49d0a9d013e4478b3d11d100b613784d9020200b448188df112613cc467835f05ba15c45f6890b0b620ff2016c10104de013c26c8567005a15444988cfb0ce602847e5402d84de040426c8567039e2fb42b98571057e0ed40168cfb073d0ed64628cfb11b90afe2b8857308ea15740168de902961e9c086ccfb03863a7a016ca1b1196221c4668675098e3e7c016828306e60fea080c4d904de1564783404f89b200bc0e7826f009e1f542a88de91262283c73e867502961e9c783871f03862b1a027c4d9005e0f3c1378a95076a11d42ad85610ae615c42ae8bed057e15946f4823d009e046c55881010f2612f4086852512a115961e78903117a242c1c484de809f00bc1e78a95057e15c42b98de9047a015c3d989310e3e013c187832103f10afe46588cf119a19d415f455d91be231467d823b11b9156e1378558876b159c1da855995e21c84339877684df136417e80cd0ab2153208ac26f097a045402e45598a4e159c6a284510aab0be4390878f05790286173834d070a12d4144907f01411546852900688db24c4236871f1e9908ee59b8561047515362a6854f867a143c20b454d867a12d424b8547926e297402144f988ea2ba226cc4f9093a0a5c6cc84d90a9a151c852454d893a366401784d9152a2bc439087250c22152e59b903b0bee231a26cc427098a13a42008f6d15e216dc26c4549887e0c4227cc297076a0a5c27c84018c22100227cc56715e10a5e19e84d7093a109c14b84f9082d151e1af8110876b2d1c4ef871f166e0ed2299c4f32129014e17480528a5f0d34590423d917608f46b185eb132a29140ae84ce897f22f4798890a89431bf404b8b03053e086419a40958af210ec1f6827b0dca16cc04a819d0c820a741508b030b920c842508161097e1e443f0857503c1148e23f8bd88a430304778451d82e6031228dc27b04ce21e2286c5690a1a16a2062c787029e03142f3451983721be2282cce302c1119623281ef0541138e25986e485b3159416c44bf92a211fc25183b7097e0be226ec52708a3159c23f8d4504ee137425185031ad238141d1855a80b3114402c44df8b622dbc372820f029d137629c8c4e85f311fc25282f91bfd133e14187c8847708ec18542bf946616c439182bf090107ce67a801383e616a2007c47d1722004a006c011001a003c7b2881a879f0f3c40d44b1940a2082231ca47096a125c7108bd088bb2b0c2928d230e3510ee23f85331fe510d67588e71060d10c673886a28853306446643fd919e20a485f82811d620a0c37243fb829e051c072841b07722c021f9c47d00250fb623f8c7a814324dc05043a983f6))) (q (ReplayFast.packedGroup 6 0x10040d58675072610fc161800b033e375c38c83b10c762c02016c1fb01ca023c0ce82a0801700fc030800b0e7a1b6422d8349005a130c09f805300b60bec01189930cb2172c0ab83c71ad90186005803f08b61b641a482e700c2130c005803f0db20d340a18e5080c3264c36c845502c500fe005803f026e022c00580b700c20b8401f873d047626b2030c00b00c200fa045c73d152a0dbc08440618e7a41c202dc2b5001500fe030800b0e7a3d9c63c8251007e2a5402d890280c3172c005405b921616c4005873d0e3a3d9c63c8aed0dc900fe0058a1b005e02dc39e83490e3a31e45768251152a138c01f88e904ce1b9201fc52707da078c293812b12a233d4857850d007e29844758395018900fe07a8459098e0c84466403d8e7a184402d402d9ece002e01e802d069a002c0da87788017002c01f803d005a0d344728f49011a024a01fc03d06aa00b201ec00b122e2424016834d007a22bc16d803f11ca022c04c891100c216c40df863b15ba1c643578525092e075414481950b82074204cc00b005a005444c85df011600fc4728909007a22bc16d8917105e06c41da88d511e62bb42c68281159602f44ae8c8d06e615ac7738e0b029608ac4cf81991b562bea045c00b007e2394484803d115e0b6c48b802d105e11fc2938f4907da128c0958015076e22641b980910116244403084c704b619042b483fe8117226459e88f311ca11fc1b9808d0a4e04ac45789090bbe022c46a82811cc6143412983e50b2d022e5f58ed3030e433201fc00b121200b41a6803f093a109c38c863b006611e4592403f801600b41a6803f0472226201fc02d167a0d3c57e403d801600b41a6803d007e0b9c1a69119092500fe1c287190c76018201ec02d05ce002c48b8909069a20bc01e88e508fe149c7a484a3011a0edc538801512d604ac14388991fa223540488b3d02e623cc731830500c2139c638403d801600b401e8899167a1524479403d858e00b6016800b0cb200fc8028229153a149401e88e508fe128c1d88cb7186e06242158fb109864334791403d801600fc457802d200a00f44178133054a23cc33980a707ea244201fc03d005a196400588c304f600bc06b88e5007e110411d8214807f11fc29384a307622ee201ec02d0cb200bc00588c3113202ac472811101ae2cf4802834f04da2e3c2a9820107a200f2016c00b122e2424461827b005e20bc37e803f01a200b4472808b115e00140cd82ef1bb60a7404acb03013e115a045c00b121200fc01688e50116034448b88c304f600bc41782f30a9a23545588021012a23cc576858d02063234488861103920264056863b0c82106c08e8459014601745c6808d0302051c0f380b31c1502b621c83e50d6d026612e8bf2812b008446a8ab105e609ec48b8909105e11d42788bed1222018468584c70c7e106c07280a3011a2fd407d809502ea02cc2928aa10b5202642d740a393ca1704277409580420bcc06880fb050a02cc5b38aa1097a0d742b082b0805b022c00580a1084e1274802845f053600b2045c0d10016245c461827b005e20bc37e808b115e00140cd82ef053a04b404a88e507da2c0c22b40958016230c13d808b115e0bbc017819b053a04b4068882f093204cc4798379090a361437280a30b660f62045c00b122e230c13d802f105e022c472847f1e92149c04b850d025602b404a88f2815b034441784c517da03141ca891081170bcc0058ca9026623cc1bc8eeb0166117c27b802101fa05d41c78cac807f002c48488c3113200fc04588af200a3ad405088e4811700fc0058899122e2424461827b005e20bc2a688d5153e022c4728bdb013a2b8c19081ef015a01842e18bed076e0ee44798aed0b1a0e9a056c09d083a3982045c00b1186245c484802f113200fc2a688d5153e073c13d882f093a02b44799043017a0d741ad82cb011604044888061077e106a080c5df0795022e244808f1c120bfc04540ad880210fc03082c3155900fe0058899118600bc59e8cf511e62394248803f15d2401201fc00b11e609ec48b8909105e100421f891100c20b0c2d8863b0e321494286812b0159002e01f8015005e043401f80d1001608a408088cf0a6613140384101801604341148a950cb200bc0d4803f02020014815889d1162207411d87790a4a124c4a8823d085219d40df83f515ba17bc2da8e7d020d08f63018f3a84770c7c161829d07823352114c6590a9e124c24b82288203110430e8100842b124c3bc41a9821a00fc0058427093a368a088c49d0ef20b0c1e2840d186d0436088810d035107ce32c860319f2271c84b869d07820624208863683e3196430e8b84821b002c32c8b470ce618cc0c483c3196d00fe086803f11261f5446f800b015622f41a687790a4a11441da40ab813a2f6c5d3831f03e100fe055834d00161de401f81b5892606d4144898a807f002c32c810d0ace1c8433986ed007d02ae08680ab000a002c32c8111042a124c24b82290aa202ac0868005001619640888c61042a124c24b8229113a221c458852503e640ac2148675037e17ac36f8a8e84530fe4207803c842b1de42a7831f06e907ce00282eb04f206c41ba902b1162221c18f8ae3013a07c63bc81950a4a1c5c65b41b18a9e12d41fd41118016043405580050ace1c843398cf904aa359a086c00b0cb2) (q (ReplayFast.packedGroup 6 0x1c0c098881b11863dfc29f8e7d149a00140a583250f9e08645cd40278016003c0138427117a226c461881b1182177c01f87010e06149418f8131000a22c429f8a4d064a08646a083070d120d643768bd7022639d4272403f917a177c31d86890dda22c454a835f0869009e00588c1004e00b60bc8700804f002c45c88c31036230432380270e0a0014151802b8ace2dca013c00b02f1003e005802703ae067c153800f1d720bd2014c14f057a00ac6fd40278016003c013802911c605041a4852b045900a6005800f004e00a441289071fae22e4481890103b23e244a8870503ca05dc07385050692002c48189070e022094072812f0fae24248498d45132a39f45bf824303fd00a6007802d005e00a2016c00f00a6009c017800b122a20b40168349007d009e005802711c6236c459800f11be207c58d853f0a5615041a488e51c3e39f4072838903b9009e00780271172002c4838fd71206281c07b8f891a5607940348909046205c434d80da80d339f46a28f7f16fd009e0178027001e00a60148052804f00bc005800f122a20b4029802d0692009a016c47f0a4e3d2421d83ed0256254425181eb06c20edc57d8e2502c20c843c887e103c1009e005800f00a62454416817f1cfa00f413d8a4d1efe053c1078c8d215e1b94016802680a7002c4608eb9117900fe0058a1b1fba24744878f9f0e46045c39085b102ba11342674027801620b448a891d04f62fb437288ad20c601347128ddb012a0bba007c02f001e075c005803f03560a9c0e2819f00d20cbc3118275004e0f7c0de4027833e0274013800b054e14ec382832b1f12014c0cf40698b6214ec434819b0fc61b8c13f8f8907ae128a01fc03f038901861c68acb04ad00fe0cf8e65001609ec153853b04ae11f4736403d80162474526882d1f9e0fcc478400f805e003c46d86ab0016238c4598bb31aee207c70f80e50f6e039c3b280cb00962314066889f215a377c00e89d9055a171c2e98472801f002c3558061001e20944838fd71f121c14380832b00d200944848de108463e846a283b311d212ac732809d12022ff407a400f80c2003c074806f0053387c01e90a3005200fa01ec6e10dc600f2037c00b105a247448785b116ae09ec26f86e51a1615cc76f8d45041a31dc29e80ca801f03a4030806f001e012c70f80291cca0262014c6df0051026600588792082231c38080978c7601ce34486ec801f01bc8518e65001624747e7800f11e100a62d9802908c901be13d80618016230475b800b118214ec07488c307661c1445c86491a8a206c3558259116a399445d8b570866051c15d405389060f5c255403d8dca387c7c4803c8093121c2448472808f16c45218a27086500fe70f8f8921be032c10686e5007b09fc1eb91050b8d00ce1e7844a801700f401f80470cd2002c1238049071a159c019849d067d012601e803f008e19a400582470442035a023c669008d00fe01f803d069a0e041238049056633fc1da838d007a00fc1a6838106fa012601e80490a9e0afc0bd8492809300f4143803f069a0e04123829703ad00fe01e8073001500f601f8061007a1cf41a3403d80c200fc01e8247009219640888567012e0d4a024c03f048e01840e2803d033e012417a805306a6095c050848515b60e3412b830300dd025e19e80be80df09cc29081fa80c300fc030806f00c200fc01e824700920262030c03f03ae07140cf8061069211fc2e58f310355018601f819f03ae00f419782470092014c17a8257071a0d4c04b839f07f6018204bc47d017500fe01f809f007e19a401f80ab007e03a40568523007e1d24017837901462424479882f1186239413d85270ca62b0c0f18abd012e36fc7408d8505fa0322051c0ad007e038c05140ad815a399401f40ad805e00fc078803d0d561bf450d80ad1212230c45788e5122209ec21d83ed15e6342c1c340ad807a00bc50d803f01e21aac37e856709ba001445988db096642b42e285c704f644841e6409f8e92198a04bc523007a028c48488f3105e230c13088e5115e23543a285630336149c22e8abd013e025c3f18e6308320a4a051c03d000a231c05188c4807b02b401e40a38aee149c6a28d6905f21e3c28a406f826e0d441c082c308560aba01ec1f10079011e005834d070100f6005819f007a06ac2d880a304ae011c123834904a2121403740d7966e0aca023c71d001600f40d580a304ae0bd41c68e570a9a0df201ec611001600f412380d713a6037c010816d08be011c2a340df8146095c0de80bd01be1274050815f06160aca06fc0a31de2095a06bc03d0016091c051838d04ae075c23e80bb0a9a09aa05dc00b0a4e2cdc159828b067a3a82051c0a3015b09d43118749147e08fa013c09d151e14e429e84a7174e06740fe8027016a037a055c74906f619ac51e849314f1028e00580a3069a0e0412382f517da06ac5a8854d048e0acc67d81aa81470ad4029408b822642ca029c08b0016014c123809985ea0d4c114856703e60592045c00b00a60cbc0cf824705ea0184005824700a60d4c15b81d7067a06c42b3847f0a4e022c047c69d21f1022e6a8818d021e18e2030c1ab0cea2b7a029c00b00a6075c12381c505ea2fb40d5867500c22d1c114805a80c3002c17a8247035609ec0cf80bb0a9a016e67d82b280a7002c12382f501ae) (ReplayFast.packedGroup 6 0x290c4698a0f0236015c3c987b320ce0c2c4ef82cc803b122c00e406980163cc44874045801624745ab85b1148620b44788045090e12245c880af186628da022c5b10dca09fc005891d105a23c40228d0103bd013625f863d0b7d009e1af8efa803b002c2d8882d029601b4006c2630dc9001e005800d000e1a6c1a489070a5602dc380804b0c762c4c46581711dfe10142b08f930a061214474400d800e0d2400e8bd5000e003c0068c0d00161a6c1a488f11dfa0f2454c400d801600740068007016e0d240078499115a1a6c0138b7d172e1b7c02689b50a323542026c00b0bbe23c42b18efd087244841d0402780161a6c83183490c76097c3198405004e06346a84027801623c424285631dfa140c285852d1ade106c1568ee302b5007600e8007016e0d240258e1f150e03a400688cf0a5624e431d86471dfe097c0658171080a1e342b08f930a0e021c476850d1ade042a00ec00b000e03a448a4007803a001c00586ab02fd001e013800f00d2001c0258072800f009c00e8069000e073c31e8b1b0a7e150478d8d2b01da03943dc81510d7a16741394007804e003c026800700e7232c6b8856116663f32003c027003a01a4695804d000e18f46bb8f370e060cb407387cf1aee003c213849917362ba45144069801e01a4005840111e23f3c5188d7120cd01a60059009000e003c029c42715d1001e00e8027000e2a1c6958bd500762094072852b0ace2d1c49c82bd0d5a43f2003c01d168e3274339867d00a6002c2ef877711e2296400340538016159c6b89008800f277c2b38485000e3bf201fc3310d7500ee32185350e0100a61af89dd0e49007600e891706e2002c00e882f1212245c48e8027001e126445790050336387c5d98eaf01ce1f3c04b8b9a803b009c0078029003a240c2d1800b1206241c41285df11d23f346028ab7007e1c0c5c88b7306561c0451883890d4614fc14a844f1c550076014801d004e00ec029806900e6177c0258701119e14945268389060e0d641bf869f040e39e2039c8290c761924323827b12c2012c06588cf149a0e2437681470ce639ea034c82909e623b455b8b731c3e35dc3928d6901962e4414a8147089e318a029c00f0b46003c21383cf0096387c01f87010e0614941968d77019629341c481d3028e15c4509872106b2113c71588c700e619545eb84e50226014a01fc60b012e231c8528a95156e28c4075854a8077002c013801d0052073c00789150076002c1c48a4d0bbe00fc469807300f612e45eb403f86be3a7c509816e8077002c7e78b3711a601cc32a8bd71e52143a014c01d004e00a400288cb0016241c48180970e02149429f85410e060cac03d8825019623a47e68d69073a34042bf8b7e8053002c01385df001e1264014891510523c64454819b1c3e35dc5d98d410196039c37787cf00c6051c2b887210ce61bb431d8b9a8053001400e8027005200fc00780690e02149421380830b9217141d886e10075020e514807b80e60dfc32a8bd706d6081c0454069801e109c31d86490c8e01cc801881d0dd209e45e5829d0712039437f807a807f002c002800f003a109c01388ad11a600fc5be8b970dc20ec41778073011a2f5c25c84c0807f002c04b88d280530014013800f093200a401f87030e0204c470f800d00d222840cd8eaf0b222e6a034c7030e0204c470f80690b92170c14786df0b6635dc68083a680d304c421080e70ada1f3c6df8124807f387c2ef863b0c8e1a2437688c72006429444e89b916e62adc6b480ed0f72201c6ef80630d06074c51180d913c900a600580050bbe23c47e787211ad200a45be86df1a0215fc3514029801619cc02a88d2803b002c00e80291206182c484890704ea00fa014c01d00520dc448b40298052009c70f8a87003a01a4414852b0ace35dc6b480e500f7289c1d9814e80d309d4305803f968e277c38f89390a5618ec16a402d91da12142bb8f1f0afe34046b486a2800f001c1dd4029803a002c48a800b001e03ac44b8b3d0b4623c200ec027003a2424014800b1272241a014c00b120e18ec48186890c62101454388250bbe14ac2b38b471f1e277c2838d69004a055423586a2803b002c0138029123a24e4005891d115e245c7578e1f105e2a1c072876301da1ee4065819b1bbe007473289d911e60ab40414029805224e40058029004e2454456906316fa172436f86e10b660bbc7138069007e00b2034c00b0842105428185771cca23c201fc00b115a082c19089af036e234c0dc818a805b002c096882d01da032c3d987bf02b60cd403d835f061e1c8c12081f88053009c00680290c92191c543838901ca289c0a7852b076500a6005800d0bbe418c13d8a27000a0f342b38423084a36d413b40278016177c00784991182206c45c88c3004e073c0168b1b0c7a1c0c0988f7f0a7e2934034802904321f345cd402d804e230c01688bd0c16073c13a803e80df113c351403f8016003c21388bd1172206c46085df007e1c043818525026214fc52680690416086469385c511621b843448baf1ce21bb40218307022613941ac80538c5a42ca016c8bd00a6002c01688c080d3039419287a505023a7c73881c280a7002c01382750c16230c45c881b118218ec3238b5508d205e42b38705166e16ac09482a2804f22e40078499004e002c4608b1b0c7a)))) (q (q (ReplayFast.packedGroup 6 0x3dfc0e9403980e603f40688123025200bc01c8008825300bc5d983cf0012034430e802109e2289401b80cd0a761c146a2832b024a07940e98459046a16bc02e846904890496017853b0e0a0cac1d98d451d6e2ecc1e780090b7201cc4858bfd08a60092091c07301fa049409180a101062654042412580e622ec45e8cfb1161048e54a807301fa00bc02583cf119a233c33a899512c20294695829481d703ac041801d00ea09f424286e50b62019c1338039010d03ae03981230c3a008401c80eb0096268c4634123809604866ee88ca80e700bc03941118962049a087cdcb141e0c32005c61509d20c741e184610286100c23b800a80e703a403940eb824622ca06ac0a10e450276053800e812f14ac2b387211ad235140c8407380e6003c03dc31b196501ce00780970222001404e824703ae0acc32880950a7601ec039812880f711fc2b387210ce6043a039c475018e01cc19d8f2907ee1034347807a813b044404b800f0b720274472807f105e038c46180eb2009027604b811101aa027404f808d0106018c35584dd04f60484824409d812e044406a800f0b721aac29d8eb713f20964382831f013a04940c788b50ac2159c23a811e824b14ec382831f043a27e42dc8bb30249027629d87051d6e08741d98d4513f2001444e8d1d11622ecc01284231f42128c25586df013a0a6478180f481ab1aac4598087103e237444f8bb316de40745fe8a27032e126c0a380cb04ca1e5429f81db0e023e8406a817c82531354090c3590241049e67a844a81d73e240758705043a0c7c092c6ab004a107c21185a50946158423d847f023d048e043804b11890486063906c823f031c08ec3af081e0a2c26d4117918a007412c88c68223003c32886171709025e358800f8012067c006800f05ea0254015cbd50691003e074800d801200340e2819f001e0e34123809505ea387c1818d7717660394139400f8012003412b8247033e0254007802b02220acc018c0970061043e0878630822304440e2402b838a02540d5802b022e00c638089390a4a00c208bc0950c8e19241818bb301962ff45b78b91028d0036004819f001a07140078117056e0aca08bc095210e0bd2088c04b01290036004800f033e003473281aa8017002c265410d80160842085c00b075904260058e90820f002c2cf410380162fa2080c00b05bd03f6005817e81f7002c7ee40f780162dea078c00b110503ae0058e9881c7002c5e340df8016269206cc00b0459035e00580f681a7002c4fd40c9801639ca05fc00b028102ee0058fbe815b002c7e740ab80160db2051c00b205902860059066813f002c7f2409b801620b204cc00b05a5025600582a6811b002c460408b8016225a043c00b11c5021600589148107002c487407f8016247203ac00b11e101b6005855e80cf002c4834063801622b200ec00b11a5003600581c5054e1264015801d1272002c15386470c9214ac17e830317661c1407c879301ce1f3c2d8800d010e0a4414780751ec900ae00581c500ce0a9a004c00b0012241c01583491172012c465852b0e0a0dbc0f6404d9dd6298408f8a528057002445c8007120200ac48189091dae002c4ca89070e420574695882516de2adc5d980a516fe01260738243008f267c0ff402b81d200aa022c24f0dc900c621380c701060ccc00b402b801600244838909117200ac7e6804b1ae2232a015c00b0012241c48486ab117220945d9802b12723e3c012841f1b8d00ae0058009120e22e402588cb001e0076248807f018e42ea004c00b000e00241a4801d121e14ac58d80e91215007600e802b000e002405b800b122a286c02283490a5a00c47d185b104f6131c3728ce3091a098c0b987e105b2011c14f81230252169c1a240478a5a00c409381210b56367c1a240458016245450d8fa30b620d2413d84c70dca1234022846f0c7e396421b8e1d0d79011613180e68057001c00e8a1b001202dc1a48a870b62440c6bb80e704c6013200ec0e90013002c003800902fe2abc50d802b121e242c6bb804b1c3e2ecc58d8bd51cfa3a44292804506fe3f2c16f8d6900920072022c235144e03ba015c00b001205fc0038b570b62290c557802b1dea1c8408b857302761f6c13d8ad08057002c0bf8a1b1c3e2ecc0234009800e003c00480450b62286c881802b00c62ecc6bb808511e603b440380e70b621aac02486e51352026c0364085943609ec0428a6b03821442042c5b122062ecc6bb80ed100e039c02585b10dca124446a86ab01160d648668aa1087a0214342877d02c1022e1318083818e01fc1114063800e286c031407f89760f9a031c5b1220609ec4b080468057002402280071436230c0318dcb0a8222c4382831f005601ce0638f8080d3031c18b8ab5219a0f4c20783ae80c7230c2d89103149a0c32022c009000e244400388bb104e1aac0258d771766387c46680e51006018c6b88571071203ba00ecd012121002600586ab000e003c24c88c1121e24742d88a4316ae011426280690dc601cc17e801d1d62046c063800916020e94247807f21920a7a03dc3d3075d002600585b114862d5c3718eb102761ffc08d87bd0f0a342c416864d00620fa420f8335053e01fc138800907563e842d28a3901a61c7c550401d96ae16c45218a4d003901ce005890f00d21b8c6858b570b62) (q (ReplayFast.packedGroup 6 0x23b413d8e71144e318c0378720807701cc07e80d1007601cc07e89e7006601cc00180070096069c4674039805e00e4002807301fa000c01f88b1000e029c30189ef07b622cc33985f90a761c8c3828359063e2fda01fc03f00e603f46bd8033007201cc00180fd0bbe3c6404b84f8807f00e403980fd01a200ee4f3803300e622a45d9827b032e293473881d30a7e07a41d980f480732fb400140339efe289c6958bb3004339f40a78dcd01c9007e07d80d500fd006e69581e51f120392004c58106c61c92001c0730006008404d808d0106022c04282e3001216e413d801b00c606fc84c849b017202d400f807f069233d4043834f15d20074666827b01360b8c0df849b017202d400f807f0692338c824803308d605cc182401f948a2dbc61c82aa80370084046800301160b8c00481cf003e0d2467a80870036342200fc0730106021404682e301fa03ec0788a4506ce0d945b784f50ada052c2d08765133e007c01f81fe80670b8c54f809b0406111c1c181f680430084001896900e600cc40d80b71176221445e88c31136291411b81bf0ae615c436f86e103ea0aaa019c021000600e41a4852b0092000c0108039069214ac019896900761c043828645065a0f3c095803501ce03943f2827b19c6143413180c502c100e6019896900e603f40918675148a26541e7827b0ae615c41b28961029e34ac05280e4806725a4039890b105222a4019889304f641240cb8359007203f41a4852b03da1c1201cc1bf059602d405c9049187e0d94155814704ca30e4688822e8043008405b8349039e000c4b480090b7214ac01c8041079e012c5d98d2b127204ac32180ed006a03e407387a30fca1e4c02688eb04f6338c13181a1080e2ce4150404180420d2405b800312d200240208891020e18ec67a8d0911b901061e784c5007200841a4852b016e000c4b4803b0e021c14322832d0256039406587d7025e049201cc021069202dc0018969001201cc4148127007100860e7800312d201cc07e80211ac622ec44288bd156e1c844ca836706ca15c40a3814b0ec2267c27a801f03fe168401fc2c501c1008603980fd039e000c0108969079e2ecc0208d2b1cfa00fc4488fcb1efe29341ff853f01dd010603983cf1216224c27988ed16de09ec05e8a4d12b23dc427d82ca804301cc07e81cf00420f3c5d980411a5639f401f8f7f149a03aa01fc675132a02941b2803e808301cc001896917660f3c004890b17fa2dbc13d8a4d029e0114072853f0e02107c6e3847500810116195870304361402020c4130a7e3ca4380863b083e0b5c2d280430ac2044c08e402180e603f40e783cf00962334467867517fa2ecc69580a5007d000e010800301360234041806305c209ec0df9049059605640238349008201d4242899d00890106001808d04f600841708083008e0d24671800900c6006c0df82cb2092056404d80d1098a04cc020831f053e01e40a68dd2826713141a48159011a09ec00485b900e6021404d80d1003a3334099852d064604ac14f80790a3904ce1ad809b032604cc294846b028904ce1ad809b070603941588a8d0609011e04682e100c601cc041827b037e0b2c05980fd01f61c842f78561015a0f2409e400381a2008402380b7069214ac001804980961c0438288cd0c760c7c02040038042034402380b700920d2429587010e0a00ec322832d00060f3c01a80e50fb604bc099812b114206fc0ff40038042000c0688047016e0d2429580490e0a0cb43808645007613141e7812b006a039c07287e504f6338c28682630a3a0316203814f0a120204705404981a2011c1a4852b000600242dc8073121620a4454827b032e06fc824870112c20b2c0598159009213cc2d2841f0049012641483490a560344262844b11be0d3c27689eb09c20f242b08f930bde16a42d28235088a03d2023c07301fa01cc0248d63117622f444d8ab70e4226540df85730ae20d94023814a8093000c06281230cea2adc0244123914e09ec7bf8961032e293473e80eb9b9a03ba024c675132a1c842b98571176634ac05283cf0092074a062c00300e6242c41488a904f606fc824819712c20d9c1b28c3f01ea053c0f480e48067012c467402181a201cc01780090b7200841a480b70066026c041808504f6338c0628a25019a149c4a8812b0a1a146c28e40c580e60214041834904f6338c04d80d101d6131406280870a4e2544095850d0a39031651280088067031417e8021016e0d2401780090a5600cc1e78a8712723e3c382812b0c8600d407c87e50f2604a409141338ac6144c775412988fe3d240bb84a316720b94203412583fe09ec28681c1028d00ce0108349018a00bc00480d10066048e51280cc818b008405b834901a203ac2628a95016e0d2401780730a560f3c49c804b150e3e3c84588cd0a1a04ac3218ce3006a03943f2814f018a101c705848d05e100e651288de804300bc00481cf01a201cc07e81230072026c07d808d010602144ca827b06ce0d94390861d004215c4134814f09ea03342ce8951090216d40b9403981a2048c17e807301fa00bc00481cf0072206c6b188bb117a2adc3908995116a029427a84690b3a13fc3808705144a0ec4151812d095622ca01fc0e5072200fa01cc0d1024601cc07e83cf176600e40668eb70a7604943218d451a56) (ReplayFast.packedGroup 6 0x15e46f847f00d5012e020800300020d2449c863b1a65011e27988ed15ce224a020c02500020d240208121143602ec49c852b1b96270c06c821d08fe3b3c25184230196039c3ee84490a0a0fac18083a308cd0106000802500920d240908a1b0a56372c49c89c3043a00d408084851dd6158c52980811b1e1694180841f0a0a039a017c81d119e23140f2803e804f033c001402581d2000200fc28118e20b2405c80ae8027001446591030649002e0018651035a369a000c001003e000400e80130006020c1ab80631f6e01fa000c00101fa000c00088d51222004c2dc86ab06ae22bc01280030002004c1ab88af004e23544888281001623cc242882f07ea1b942f08efc8017000c1ab803b0046002a013c027000203f2013c0030002235448880130b721aac1ab88af004e00964728281105e038c82487050e020d6c1ae8329064e009420f84230b4a128c02c9044804f000c1ab8911115e06fc140882f20920d6c1ae8def005e23cc060830918690006013800108da0102013c04119fe011a000c4c50082012c02b802700be2bc42bd8281126239c418580711ace051c0a58001016a0bb428286a280bf000c02b804b0082004c2dc86ab06ae017c6d685311da2325423f8327095201ae2a184a280bf23743f48e3e80af000c23a804b0026011c57885610092015c1a58003035a024c144903f1f8212f202bc0031c1e01341e08cea809b000c23a804300da10bc68684bd07c60fbc82d4049802a000a023c0410d560124001801300820d5c3408dcb008d01266898a0f0091011e5078b6f029e1e3c3d68fb7008d012e0258013007635ec003c005000d012e0178012809315c414084311261011e7d3815305020d7c1878da903f101060098041022e23348528a450d62233a020c041000a231440e88cd01463adc3828d45043a011c46781e5064a04b42528b1f0dbe1202023c005119a2dbc355804580be2ff40a340418026001440e8007005d00ee00182e90b0d00be00183c308c20c7401b85570a4a2602009c02f0026020c00e807f00ce01d42d8828109921b92009c02f0026242460288ca802700ec48888d50b620a04372847b002500ee020802f007623ac12c88dc807700ec020c039000a2d1c4ef871f207a1d6c295818e8073109c009402f805e131401c403f800a3b442568ece805f001401a802f12022424465882511b63f5c3408a4d08862dbc1408e9f06161c14257828300ed00be01a802f1222239441788d50b62372c6bb82812206032c10686e4805f00d401f88cd11ba349c29d8dcb149a35dc1d98281005d00fe01a803b8b621d6c881810f000a042446688c50146232c3558b571d6e2dbc382805f1a8a051a01cc09b0106007403f8067014216c41408bfd13be284c5078e9f0616015c08d80710d261ecc3c982e50582361c2e340378976381a01ac491002500be73880ee80272bf4001400d89760f4c20440078a561252002c28d000700bc002800d0d360d2400180950026075c00380db02e1004e04e800c801f0ce45e6400d801e16e40018005069201cc17a81c5001a004c1c6825703ae11fc04a83031c5e42bc49c86430c8a00d43e9896c8027001c01b80030026001201bc0050692000c00681d7035e001c002836f006e2e74635400d801e0034003401b967a06f2006c003000a0034009c36f038a073413d8bff1812062a006c349012a3b0c6844007800a0d2400180950a560da2002c0730006091c17a81c50606025400381d7000a0e3400d8272800b000c0098353012a001c0eb8005001a391418f808f13dd004e0018095000e075c29d8073048e0bd40e28039071a01847c4801280732fb40024007800a029c0064005800601cc12382f5035619d40198073000600141a9824705ea06ac33a8099012a001c01c81d70a760bdc3828723063e0d641cc8397179e18d201cc00700e6000c0028353048e0bd40d586750132003417b872306b2000c04a8073063a0f0c2db8dd70a4a1c1418f8319043e0e5a003c073000600141a982f50356091c33a800d0132071418180951efe1c8c1ac8367000e124400181c500e60bd41818095063a0f0c6d185250e0a0c7c196832b01e6064c35a863b0dda176c113824c80672adc12b40058006025418181c500e60bd412381ab000a001e0eb801b149a3dfc5b7814e800b28940064003800600cc046802f000e09ec2dc8005069200e403a84850dca099c01d4039800a0d24001802f000e00cc0468039011633d401dc0a7010d00e60028003005e00fc0034005800600bc003803300e6021404680fd000a01d40568b911cfa3dfc0a5899f00ea177c0538087021a36ac34c40058066000c0028073011603f40178007011a09ec053860313de0f6c5f680870ce617e4031809f1b8a0a2c391818d042d0016001802f006601cc07e8007010a029c0b48bed010e11d400282548067000c01980b7007200bc003834900e6029c0258939008200ec23840418c060f6c2fc863b00d500e601980b7069201cc001802f000e029c01f804b007600e201fc60313de0f6c2788a830d4a3e4c841403b950e14ac7c789390e0a04ac321803b13f2207a01dc03501961f943c68129009a235a01cc11111bd00ce017803900e603f40018007006622d412c80a7116500ce01c8003007601cc6bd80fd0bbe00cc039889309e6))) (q (q (ReplayFast.packedGroup 6 0x3e0409a80928023103432d8f5e801f3ca40358bf1062a044c875400d800e0004036804e800f0084003800d010e003c000803f002201a403f806700d60a5c00180d306fe00f2008c00f000e019c04185b100fe0034043809b010a042c07d80f10bd2057422684cf1465003e355800700fe0034043806709ba009a006c007001a0004024808b056e2cf403a400d800e0034007834900fe109c000806900d6026401180031be200bc03a8a7b0449003e0418349000201a4024809901e20d6404b906d179e0e6c1cc805f043d003602480070116000403580e900fe003c6f88fe700e9001e0008007001a00441a480a50d36040c6358f4506ee0462008c0e9000f001c00f802500220d0c46d4025808a0004020800d003e001c03480030c761c042928053004a239404c802e80a701a41048f8117fe127c2c190cc808b13e40004041801a007c00080cd002200960008c070005007e007800100d637c4003800d0bbe0124012801e805f0004024806b007e000c08a81030ac22f847fa8c5d0e4a30f458c4023811a000a003c045009200bc011800d0082000400382fb018e41b40b390cc808b010402a8000805f010400080cd0022004c0174041800200c40064021802a0002006c001001a00560348148801b011450d800d00ae03f2006c045001e003400a400f80a60002006c045014e003405f8a1b000200fc1bf85250e0a01243808d57043a03dc60a800500822c6c7bf80890042240461c8544801b0004035803f015200341bf863b0972010c00782010571015600980078022207c0034045800202b483c804500aa1c02022c52b008902b6104807c808b011400040118a620044380402f8002012402f8069005e031c08f906d0ac23bda054c001007e2cbc1bf403f86d6081c04b401188fe14c400082fd0e0a128c10e8011084600fa053c09f0001029634d86ec800703fc00140a38aae000a002c005031d028600283d4813f147c001409d899a000a04bc5d10005024e0498002812338cc001408f81ba000a03ec07d000502367708002810321c4001407ba1c6000a03cd115000501de55d800280e7145c00140719e96000a037cfd5000501b64e0800280d70a1c0014069866e000a031c1ad0005017e173800280b30ba4001404f80060734871404b800602a42139115097212ec82e8042808b000c06382091f020d0432a81828083001429d83b300020bf4022890a804f0004009803c800f001c4724013800611d419b828700d1000600080410006004c1a4800100be009c027804b08fe14c402c81b309460ec43e8870080bf289402cc00100b2009c86d90170002013c015801280b303a40094009801215ba023c69d081e1faa00ac0fd01be02fc2b682590215004e023800300b208cc001805f002603f40008015009e405c031804b0a7609641c540638006000400a804f00b2004c07e806300a3000c77080510621018e16e82ce80bf2fb402cc0130002009c02c80030c3a177202cc2dd01ed015e2b380070215004e009800107ba016410982db167d004e009800105a2015a02cce650025015e00181c71d75004e00080130092013e16e808a80970b744444047800201060248c608027000c0098001002a3182009c003002600041ab80151fa20b745078dcb1122205c4478b6f040900761448002802713ac000c001002600a402040138026010400e807500060d2400a8b3d01150076023804100060d240098001002a022c00e847f006a021a00ec3db003a0a04033834901361b942d9869b1aa236840dc818d080a37bc6388633016602d41ad8103085a265c0fd8043010e0b641058248808f03a4020c01300fe007400089311d3e19cc0dc8d5114b201d201cc233000500b61da8002803f00b448b4013803e000400980298c0617ca00fc0030002007c0098015069200a41ed83490d363c340dd89388053011c012c9390c7a013a009c0030026012c31d801f002a00943808d7b0a620102012c003002a00a4009c0030026012c31d801f0072197432d82891e9e1c0417580fd01463f6474d80248027000c00f8001014e00541da80128083239402088c48097012400f80571af6012a014c01f0002029c07e8013024213a4248802880af000c00080390c06418201cc0490072000400f80fd01ae004c1ed8850805f000c0d28b88802703f42998d7b00ae1c043818131005e221c85288c7119635dc4ac86df002500be6bd80251d3600ba02bc9530c7a3012028c427097605aa025c00701f9010615488de803f03a400180010c12010400a8d7b0096007c012807b005e3a6c48488e501c62bb41f8404b9cca0002020c0030002182405380151cca35ec00f8025005e02f474d89091b9637bc0dc86890bf635dc1e484d3073a1b7c88180ca805f23cc4748de51a4e283c6bb8dcb06be39c4072840a804b226452c888a803f235444390a5118e1c844ac8c630ce60f245108c32800300940008049005e00740458083010a026c1a48041010e149c7a4812b01220a0467185050a1a007c1ad814a80830d2459e803500e900be0208049004a00041a4804b127235ec00185b9069214ac4e1831f043a01440178dcb00ae092c095864317421f7407280e70f9e017c0978059206612142b184b680bf2374140847f09460b941de4059825604bc0ff901d08fe128c36b90d50779) (ReplayFast.packedGroup 4 0xd400380010692075c49c8007069214ac31d834908fe018c69440238056067a009c001033e004c008402180162f540034013800e00ac0054011801600040d582470cea2d1c000800b0356091c33a80330016000400280ab08ea00840d582470cea008c012803f07a60dfc008804d0272004c19983ae804b000449882b28047000400280ab048e06ac02c802300220242011c00100b6002a010c00b000206ac123867500660014000842701560f0c01b84e9063a028c3fd8e0e8017001400082f4800b0004003800d01d2091c01081d7000a14c423f856701410016000802103ae00140de80611cca002a002c001001a001c00586090042075c29d8349048e008c1c68004804713c423a83db034500860748007004200c4005402180020acc123835f09aa168c005c0e90015004e7948bf102263f0403980428017002c0008013048e135c0008013048e159c1be40138002091c0108001018e004c8368a7b04ad008600081ab048e0acc01081d7000e00040cf85b121be2ff45078b6f028e0004003800d033e36b469380ca8043000403282b3048e06ac010832f004606f403b84d080470d7c2dd402180020acc12384d1003a00dc040401f884e01bc03c84bb00e100360008302800f0254000c007001a000403d8209039601f402e80690186)) (q (ReplayFast.packedGroup 3 0xc056809902063dbc02e8185187a011c207839b019218e418980168027004c00cc00b000e00040eb8eb9033d004e00080130566091c1af80351dda095a009c0010566091c00e8013003e06f2009c001003a37c412b800900320cba004c011007200040cf800b000e00ac008803900110036000800c80130004004800d8042067a004c001048e027c000801117da0acc02889310016000412b81d70cf6002c003800d0011004600080110356004c01280010692009c12b801b0692027400080070566019449c8001001a002c0038f7103ae14c43228643020a294a013c00104ae121401d838d12b206f2012c0130022) (ReplayFast.packedGroup 2 0x8015000d000600082470002000c004825707c2001a001c0110002002400380050006196c1c68ad5001d0026003806900d600143748df1011e02740584007802200140148001048e0acc67f8001048e0acc000802d09a100160058001000e008c00680190026012c0088005084e004c0048069007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471332 : (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) p2471332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h48 h52 h53 h58 h59 h61 h64 h81 h91 h96 h100 h112 h117 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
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
  have u113 := (R u121 (R u117 (R u81 Z2532 81) 117) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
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
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u117 Z1039 117),(R u100 Z1850 100),Z2675⟩,⟨⟨(R u1 Z379 1),Z4014,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2072 57),Z2824⟩,⟨⟨Z580,Z4147,Z580,Z580⟩,Z1434,Z2283,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u96 Z771 96),(R u96 Z1622 96),Z2401,Z3413⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3919,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1089 70),(R u6 Z1923 6),Z2691⟩,⟨⟨Z442,Z4038,Z442,Z442⟩,(R (R Z1293 u58 58) u154 154),Z2135,(R u117 Z2846 117)⟩,⟨(R u6 Z638 6),Z1486,(R Z2327 u125 125),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z868 u17 17),(R u1 Z1644 1),(R u48 Z2444 48),Z3491⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3961,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),(R u7 Z1965 7),Z2766⟩,⟨⟨(R u27 Z490 27),Z4061,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1334 27),(R Z2168 u122 122),Z2888⟩,⟨(R u70 Z676 70),Z1513,(R u48 Z2345 48),(R u96 Z3297 96)⟩,⟨(R u27 Z916 27),(R u100 Z1731 100),Z2560,Z3608⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3994,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1176,(R u71 Z2002 71),(R u117 Z2788 117)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4120,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1390,(R Z2219 u123 123),(R u57 Z2927 57)⟩,⟨(R u71 Z717 71),Z1549,Z2382,Z3351⟩,⟨Z986,(R u100 Z1827 100),Z2606,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3825,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u117 (R u81 Z1048 81) 117),Z1880,(R u100 Z2679 100)⟩,⟨⟨(R u1 Z386 1),Z4021,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 (R u81 Z1251 81) 121),(R u57 Z2080 57),(R u117 Z2833 117)⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2301 u61 61) u173 173),Z3198⟩,⟨(R u81 (R u65 Z824 65) 81),(R u96 Z1626 96),Z2421,Z3425⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3931,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),(R u70 Z1938 70),(R u117 Z2729 117)⟩,⟨⟨Z463,Z4044,Z463,Z463⟩,Z1306,(R (R Z2142 u58 58) u170 170),Z2857⟩,⟨(R u6 Z647 6),Z1491,(R u48 Z2331 48),Z3245⟩,⟨(R u81 Z876 81),(R u1 Z1653 1),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3973,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1139 71),(R u7 Z1973 7),Z2771⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z4081,(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),Z2183,Z2894⟩,⟨Z686,(R u96 Z1518 96),Z2360,(R u96 Z3305 96)⟩,⟨Z931,Z1746,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3998,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1193,Z2011,Z2793⟩,⟨⟨Z556,Z4125,Z556,Z556⟩,(R u96 Z1413 96),(R u100 Z2251 100),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z726 71),(R Z1558 u32 32),(R u48 Z2386 48),Z3373⟩,⟨Z997,(R u100 Z1835 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3895,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1067 6),(R (R Z1900 u69 69) u97 97),(R u100 Z2683 100)⟩,⟨⟨Z425,Z4026,Z425,Z425⟩,Z1275,(R u121 Z2093 121),Z2837⟩,⟨⟨Z610,Z4157,Z610,Z610⟩,Z1465,Z2307,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u81 (R u65 Z835 65) 81),(R u96 Z1631 96),Z2427,Z3445⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3939,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1103 70),(R u70 Z1946 70),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4049,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R Z1317 u122 122),Z2152,Z2869⟩,⟨(R u6 Z653 6),(R Z1503 u32 32),Z2335,(R (R Z3259 u123 123) u125 125)⟩,⟨Z884,Z1693,(R u57 Z2490 57),Z3522⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3980,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R u117 Z2780 117)⟩,⟨⟨Z527,Z4087,Z527,Z527⟩,Z1375,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2903⟩,⟨(R u7 Z695 7),(R u96 Z1523 96),Z2365,Z3318⟩,⟨Z952,Z1763,Z2586,Z3639⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4004,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1202,(R Z2034 u36 36),Z2805⟩,⟨⟨Z564,Z4130,Z564,Z564⟩,Z1417,(R u100 Z2258 100),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u71 Z732 71),(R u96 Z1569 96),(R u48 Z2390 48),Z3380⟩,⟨Z1001,(R u100 Z1840 100),Z2627,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3905,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),(R u6 Z1915 6),(R u100 Z2687 100)⟩,⟨⟨Z433,Z4031,Z433,Z433⟩,Z1286,Z2117,Z2841⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4165,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R Z1478 u125 125),Z2320,(R (R Z3209 u122 122) u125 125)⟩,⟨Z858,(R u96 Z1636 96),(R Z2432 u112 112),Z3471⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3947,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1118 7),(R u70 Z1951 70),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u27 Z480 27),Z4056,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1321 u122 122),(R Z2164 u122 122),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u70 Z668 70),(R u96 Z1509 96),(R u48 Z2340 48),Z3291⟩,⟨Z898,Z1710,Z2541,Z3550⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3984,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1156 71),(R u71 Z1994 71),(R u117 Z2784 117)⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,(R u27 Z1383 27),Z2200,Z2909⟩,⟨(R u7 Z703 7),Z1534,(R Z2377 u112 112),Z3323⟩,⟨(R (R Z975 u52 52) u148 148),(R u100 Z1778 100),(R (R Z2591 u113 113) u122 122),Z3645⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4010,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1216,(R Z2061 u112 112),Z2813⟩,⟨⟨Z576,Z4136,Z576,Z576⟩,Z1421,Z2265,(R Z3103 u123 123)⟩,⟨(R u48 Z746 48),(R Z1586 u91 91),Z2395,Z3386⟩,⟨(R (R (R Z1027 u5 5) u17 17) u53 53),(R u100 Z1846 100),(R (R Z2644 u113 113) u123 123),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u81 Z1041 81),(R u100 Z1851 100),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z382 1),Z4015,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2074 57),(R Z2829 u53 53)⟩,⟨⟨Z586,Z4149,Z586,Z586⟩,Z1436,(R (R Z2297 u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u96 Z777 96),(R u96 Z1623 96),Z2408,Z3415⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3921,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u70 Z1091 70),(R u6 Z1924 6),(R u100 Z2692 100)⟩,⟨⟨Z443,Z4039,Z443,Z443⟩,(R (R Z1294 u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u117 Z2847 117)⟩,⟨(R u6 Z641 6),Z1487,(R Z2328 u125 125),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u81 Z872 81),(R u1 Z1647 1),(R u48 Z2450 48),Z3495⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3965,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u7 Z1127 7),(R u7 Z1967 7),Z2767⟩,⟨⟨(R u27 Z493 27),Z4062,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1336 27),(R Z2169 u122 122),Z2889⟩,⟨(R u70 Z677 70),Z1514,Z2346,(R u96 Z3299 96)⟩,⟨(R Z921 u17 17),(R u100 Z1733 100),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3609⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3995,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1184 u32 32),(R u71 Z2003 71),Z2790⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4121,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1391,(R Z2220 u123 123),(R u57 Z2928 57)⟩,⟨(R u71 Z720 71),Z1550,(R u48 Z2383 48),Z3352⟩,⟨Z990,(R u100 Z1828 100),Z2607,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3854,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1057,(R u117 Z1881 117),Z2680⟩,⟨⟨(R Z391 u137 137),Z4022,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u121 (R u81 Z1260 81) 121),(R u57 Z2081 57),(R u117 Z2834 117)⟩,⟨⟨(R Z601 u5 5),Z4154,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2302 u61 61) u173 173),Z3199⟩,⟨(R u81 (R u65 Z826 65) 81),(R u96 Z1627 96),Z2422,Z3427⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3933,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1099 70),(R u70 Z1940 70),(R u117 Z2730 117)⟩,⟨⟨Z466,Z4045,Z466,Z466⟩,Z1307,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2859⟩,⟨(R u6 Z648 6),Z1499,(R u48 Z2332 48),Z3247⟩,⟨(R u81 Z878 81),(R u1 Z1655 1),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3517⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3975,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1144 71),(R u7 Z1974 7),(R Z2776 u53 53)⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z4083,(R (R (R Z524 u67 67) u73 73) u91 91),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2185,Z2896⟩,⟨(R u7 Z688 7),(R u96 Z1519 96),Z2361,(R u96 Z3308 96)⟩,⟨(R u81 Z937 81),Z1757,Z2579,Z3632⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4001,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1194 96),(R u48 Z2013 48),Z2794⟩,⟨⟨Z557,Z4126,Z557,Z557⟩,(R u96 Z1414 96),Z2252,Z3052⟩,⟨(R u71 Z727 71),(R u96 Z1562 96),(R u48 Z2387 48),Z3375⟩,⟨Z998,(R u100 Z1836 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3899,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),Z1905,Z2684⟩,⟨⟨Z427,Z4028,Z427,Z427⟩,Z1277,(R u121 Z2096 121),Z2838⟩,⟨⟨Z616,Z4162,Z616,Z616⟩,Z1468,Z2309,(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R u81 Z840 81) u113 113),(R u96 Z1633 96),(R Z2429 u112 112),Z3446⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3940,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,(R u70 Z1947 70),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z474,Z4052,Z474,Z474⟩,(R Z1318 u122 122),Z2156,Z2875⟩,⟨(R u70 Z661 70),(R Z1504 u32 32),Z2336,(R (R Z3260 u123 123) u125 125)⟩,⟨Z886,Z1698,(R u57 Z2496 57),Z3524⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3981,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1152 71),(R u71 Z1988 71),(R u117 Z2781 117)⟩,⟨⟨Z528,Z4088,Z528,Z528⟩,(R u27 Z1377 27),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2906⟩,⟨(R u7 Z697 7),Z1525,Z2372,Z3319⟩,⟨(R Z972 u148 148),(R Z1768 u36 36),(R (R Z2588 u113 113) u122 122),Z3641⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4007,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1204 96),(R u100 Z2038 100),Z2806⟩,⟨⟨Z565,Z4131,Z565,Z565⟩,(R u96 Z1418 96),Z2259,(R (R Z3100 u122 122) u123 123)⟩,⟨Z735,(R u96 Z1570 96),(R u48 Z2392 48),Z3382⟩,⟨Z1002,(R u100 Z1841 100),(R (R Z2641 u113 113) u123 123),Z3756⟩⟩⟩,⟨⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R u6 Z1076 6),(R u6 Z1918 6),Z2688⟩,⟨⟨Z434,Z4032,Z434,Z434⟩,(R Z1290 u154 154),Z2122,(R u117 Z2843 117)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z4166,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R Z1479 u125 125),(R Z2323 u125 125),(R Z3210 u122 122)⟩,⟨Z860,(R u96 Z1637 96),(R Z2433 u112 112),Z3472⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3951,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1120 7),Z1952,Z2753⟩,⟨⟨Z481,Z4057,Z481,Z481⟩,(R u27 Z1327 27),Z2165,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u70 Z670 70),(R u96 Z1510 96),(R u48 Z2341 48),Z3292⟩,⟨(R u27 Z903 27),(R Z1715 u36 36),Z2547,Z3598⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3987,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1158,(R u71 Z1997 71),(R u117 Z2785 117)⟩,⟨⟨Z539,Z4116,Z539,Z539⟩,(R u27 Z1384 27),Z2207,Z2910⟩,⟨(R u7 Z704 7),(R u27 Z1545 27),(R Z2378 u112 112),Z3324⟩,⟨(R (R Z976 u52 52) u148 148),(R u100 Z1780 100),(R (R Z2592 u113 113) u122 122),Z3651⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4011,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 (R u27 Z1220 27) 57),Z2064,Z2814⟩,⟨⟨Z577,Z4137,Z577,Z577⟩,(R Z1425 u91 91),(R u100 Z2269 100),(R Z3104 u122 122)⟩,⟨(R u48 Z752 48),(R u96 Z1614 96),Z2396,Z3388⟩,⟨(R u117 Z1034 117),(R u100 Z1847 100),(R Z2645 u123 123),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u117 (R u81 Z1043 81) 117),Z1852,Z2677⟩,⟨⟨(R u1 Z383 1),Z4016,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1235 57),(R u57 Z2076 57),(R Z2830 u53 53)⟩,⟨⟨Z590,Z4150,Z590,Z590⟩,Z1440,(R (R Z2299 u61 61) u173 173),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z787 u112 112),(R u96 Z1624 96),Z2419,Z3417⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3925,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R u6 Z1925 6),(R u100 Z2693 100)⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,(R (R Z1295 u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2849⟩,⟨(R u6 Z642 6),Z1488,Z2329,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u81 Z873 81),(R u1 Z1649 1),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3967,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1129 7),(R u7 Z1968 7),Z2768⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,(R u27 Z1339 27),Z2170,Z2890⟩,⟨(R u70 Z679 70),Z1516,Z2348,Z3301⟩,⟨(R u81 Z925 81),Z1736,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3996,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R Z1187 u32 32),(R u71 Z2004 71),Z2791⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,Z1395,(R Z2221 u123 123),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u71 Z721 71),(R u27 Z1552 27),(R u48 Z2384 48),Z3353⟩,⟨Z995,(R u100 Z1831 100),Z2610,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3866,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1063 6),(R u117 Z1886 117),(R u100 Z2681 100)⟩,⟨⟨Z421,Z4023,Z421,Z421⟩,Z1269,(R u57 Z2083 57),(R u117 Z2835 117)⟩,⟨⟨(R Z602 u5 5),Z4155,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1453 u61 61) u157 157),Z2303,Z3200⟩,⟨(R u81 (R u65 Z830 65) 81),(R u96 Z1628 96),Z2424,Z3441⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3935,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1100 70),(R u70 Z1941 70),(R u117 Z2736 117)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4046,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1309,Z2147,Z2862⟩,⟨(R u6 Z650 6),Z1500,(R u48 Z2333 48),Z3257⟩,⟨(R u81 Z880 81),(R u1 Z1656 1),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3519⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3977,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1146 71),(R u7 Z1976 7),(R Z2777 u53 53)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4084,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2188,Z2899⟩,⟨(R u7 Z691 7),(R u96 Z1520 96),Z2362,(R Z3311 u112 112)⟩,⟨(R (R Z949 u67 67) u91 91),Z1758,Z2580,Z3633⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4002,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1198 96),(R u48 Z2019 48),Z2796⟩,⟨⟨Z558,Z4128,Z558,Z558⟩,Z1415,Z2253,Z3095⟩,⟨(R u71 Z729 71),(R u96 Z1563 96),(R u48 Z2388 48),Z3376⟩,⟨Z999,(R u100 Z1837 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1071 6),(R u6 Z1912 6),(R u100 Z2685 100)⟩,⟨⟨Z428,Z4029,Z428,Z428⟩,Z1280,(R u121 Z2102 121),Z2839⟩,⟨⟨Z622,Z4163,Z622,Z622⟩,(R Z1476 u125 125),Z2311,(R (R Z3207 u122 122) u125 125)⟩,⟨Z845,(R u96 Z1634 96),(R Z2430 u112 112),Z3469⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3943,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,(R u70 Z1949 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u27 Z477 27),Z4053,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1319 u122 122),Z2158,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u70 Z664 70),(R Z1505 u32 32),Z2337,(R Z3261 u125 125)⟩,⟨Z889,Z1699,(R u57 Z2502 57),Z3545⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3982,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),(R u71 Z1991 71),(R u117 Z2782 117)⟩,⟨⟨Z532,Z4089,Z532,Z532⟩,(R u27 Z1378 27),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2907⟩,⟨(R u7 Z700 7),Z1526,Z2374,Z3320⟩,⟨(R (R Z973 u52 52) u148 148),(R Z1769 u36 36),(R (R Z2589 u113 113) u122 122),Z3642⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4008,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1207 96),(R u100 Z2043 100),Z2811⟩,⟨⟨Z574,Z4133,Z574,Z574⟩,(R u96 Z1419 96),(R u100 Z2263 100),(R (R Z3101 u122 122) u123 123)⟩,⟨Z739,Z1575,Z2393,Z3384⟩,⟨Z1003,(R u100 Z1842 100),(R (R Z2642 u113 113) u123 123),Z3757⟩⟩⟩,⟨⟨⟨⟨(R Z163 u36 36),Z3911,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1077 6),(R u6 Z1920 6),(R u100 Z2689 100)⟩,⟨⟨Z437,Z4034,Z437,Z437⟩,(R (R Z1291 u58 58) u154 154),Z2124,(R u117 Z2844 117)⟩,⟨⟨Z633,Z4167,Z633,Z633⟩,(R Z1480 u125 125),(R Z2325 u125 125),Z3211⟩,⟨Z863,(R u96 Z1638 96),(R u48 Z2437 48),Z3488⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3957,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),Z1958,Z2764⟩,⟨⟨(R u27 Z484 27),Z4059,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1328 27),(R Z2166 u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u70 Z673 70),(R u96 Z1511 96),(R u48 Z2342 48),(R u96 Z3294 96)⟩,⟨Z905,(R Z1716 u36 36),Z2548,Z3602⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3988,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,(R u71 Z1999 71),(R u117 Z2786 117)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4117,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u27 Z1385 27),Z2214,Z2911⟩,⟨(R u7 Z706 7),(R u27 Z1546 27),(R Z2379 u112 112),Z3327⟩,⟨(R (R Z977 u52 52) u148 148),Z1789,(R Z2593 u122 122),Z3661⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4012,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1223 57),(R u57 Z2067 57),Z2815⟩,⟨⟨Z578,Z4138,Z578,Z578⟩,Z1428,(R Z2272 u112 112),Z3158⟩,⟨(R Z760 u32 32),(R u96 Z1617 96),Z2398,Z3390⟩,⟨(R u81 Z1035 81),(R u100 Z1848 100),(R (R Z2646 u113 113) u123 123),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u117 Z1045 117),(R (R Z1875 u5 5) u53 53),Z2678⟩,⟨⟨(R u1 Z385 1),Z4018,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1249 121),(R u57 Z2078 57),(R Z2832 u53 53)⟩,⟨⟨Z596,Z4151,Z596,Z596⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2300 u61 61) u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u81 (R u65 Z821 65) 81),(R u96 Z1625 96),Z2420,Z3424⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3927,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u70 Z1935 70),Z2695⟩,⟨⟨Z460,Z4042,Z460,Z460⟩,Z1297,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2850⟩,⟨(R u6 Z644 6),Z1490,(R u48 Z2330 48),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u81 Z875 81),(R u1 Z1650 1),(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3501⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3971,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1130 7),(R u7 Z1971 7),Z2770⟩,⟨⟨Z507,Z4080,Z507,Z507⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),Z2181,Z2892⟩,⟨Z682,Z1517,Z2354,(R u96 Z3303 96)⟩,⟨(R u81 Z928 81),(R (R Z1744 u66 66) u97 97),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3611⟩⟩,⟨⟨⟨Z315,Z3997,Z315,Z315⟩,(R Z1189 u32 32),Z2005,Z2792⟩,⟨⟨Z555,Z4123,Z555,Z555⟩,(R u96 Z1412 96),(R Z2222 u123 123),(R u121 Z2944 121)⟩,⟨(R u71 Z723 71),(R u27 Z1553 27),(R u48 Z2385 48),Z3372⟩,⟨Z996,(R u100 Z1833 100),Z2613,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3868,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1065 6),(R u117 Z1892 117),Z2682⟩,⟨⟨Z424,Z4025,Z424,Z424⟩,Z1274,Z2086,(R u117 Z2836 117)⟩,⟨⟨Z609,Z4156,Z609,Z609⟩,(R (R Z1454 u61 61) u157 157),Z2304,Z3204⟩,⟨(R u81 (R u65 Z832 65) 81),(R u96 Z1629 96),Z2425,Z3443⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3937,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),(R u70 Z1944 70),(R u117 Z2742 117)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4047,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1312,Z2150,Z2863⟩,⟨(R u6 Z651 6),(R Z1502 u32 32),Z2334,(R (R Z3258 u123 123) u125 125)⟩,⟨Z882,(R u1 Z1659 1),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3521⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3979,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1148 71),(R u7 Z1977 7),(R Z2778 u53 53)⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z4086,(R (R (R Z526 u67 67) u73 73) u91 91),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2900⟩,⟨(R u7 Z694 7),(R u96 Z1522 96),Z2363,Z3317⟩,⟨Z951,Z1760,Z2583,Z3635⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4003,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1200 96),(R u48 Z2025 48),Z2797⟩,⟨⟨Z563,Z4129,Z563,Z563⟩,Z1416,(R u100 Z2257 100),Z3098⟩,⟨(R u71 Z730 71),(R u96 Z1564 96),(R u48 Z2389 48),Z3378⟩,⟨Z1000,(R u100 Z1839 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3903,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1073 6),(R u6 Z1914 6),Z2686⟩,⟨⟨Z431,Z4030,Z431,Z431⟩,Z1281,(R (R Z2112 u73 73) u97 97),Z2840⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4164,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R Z1477 u125 125),Z2317,(R Z3208 u125 125)⟩,⟨Z856,(R u96 Z1635 96),(R Z2431 u112 112),Z3470⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3945,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1116 7),(R u70 Z1950 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z478,Z4054,Z478,Z478⟩,(R Z1320 u122 122),Z2161,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u70 Z667 70),(R u96 Z1508 96),Z2339,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z897 u66 66),Z1701,(R (R Z2511 u17 17) u53 53),Z3546⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3983,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1155 71),(R u71 Z1993 71),(R u117 Z2783 117)⟩,⟨⟨Z533,Z4113,Z533,Z533⟩,(R u27 Z1379 27),Z2198,Z2908⟩,⟨(R u7 Z701 7),Z1532,(R Z2376 u112 112),Z3321⟩,⟨(R (R Z974 u52 52) u148 148),(R u100 Z1777 100),(R Z2590 u113 113),Z3644⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4009,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1212,(R u100 Z2049 100),Z2812⟩,⟨⟨Z575,Z4134,Z575,Z575⟩,(R u96 Z1420 96),(R u100 Z2264 100),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u48 Z743 48),Z1576,Z2394,Z3385⟩,⟨Z1004,(R u100 Z1845 100),(R Z2643 u113 113),Z3767⟩⟩⟩,⟨⟨⟨⟨(R Z164 u36 36),Z3917,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u70 Z1086 70),(R u6 Z1921 6),(R u100 Z2690 100)⟩,⟨⟨Z440,Z4037,Z440,Z440⟩,(R (R Z1292 u58 58) u154 154),Z2126,(R u117 Z2845 117)⟩,⟨(R u6 Z635 6),Z1481,(R Z2326 u125 125),Z3231⟩,⟨(R Z866 u17 17),(R u96 Z1639 96),(R u48 Z2439 48),Z3489⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3959,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),(R u7 Z1962 7),Z2765⟩,⟨⟨Z487,Z4060,Z487,Z487⟩,(R u27 Z1333 27),(R Z2167 u122 122),Z2887⟩,⟨(R u70 Z674 70),Z1512,(R u48 Z2343 48),Z3295⟩,⟨(R u27 Z907 27),(R u100 Z1730 100),Z2551,Z3603⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3993,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1170,(R u71 Z2000 71),(R u117 Z2787 117)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4119,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1389,(R Z2217 u123 123),(R u57 Z2926 57)⟩,⟨(R u71 Z714 71),(R u27 Z1547 27),(R Z2381 u112 112),Z3328⟩,⟨Z978,(R (R Z1798 u67 67) u97 97),Z2594,Z3663⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4013,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1226 57),(R u57 Z2070 57),Z2823⟩,⟨⟨Z579,Z4139,Z579,Z579⟩,Z1431,Z2276,Z3178⟩,⟨(R u96 Z768 96),(R u96 Z1620 96),Z2399,Z3412⟩,⟨(R u117 (R u81 Z1037 81) 117),(R u100 Z1849 100),Z2674,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471332 ok2471332)
