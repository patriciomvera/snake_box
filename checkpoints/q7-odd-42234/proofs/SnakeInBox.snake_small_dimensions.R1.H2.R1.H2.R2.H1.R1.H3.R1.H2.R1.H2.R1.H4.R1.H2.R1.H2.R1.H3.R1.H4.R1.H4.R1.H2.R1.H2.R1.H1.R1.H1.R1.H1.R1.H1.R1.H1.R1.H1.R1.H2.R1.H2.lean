import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (lf 15906218149) (lf 981897982156300482) (lf 15839346858)) (node (node (lf 47830836371475) (lf 131952670539816) (lf 47830836371475) (lf 47830836371475)) (lf 35737953542185) (lf 121510330671253) (lf 141303419363565)) (node (node (lf 6375612447) (lf 139652339056726) (lf 6375612447) (lf 6375612447)) (lf 139101174472885) (lf 139103322218653) (lf 141304359002353)) (node (lf 810742502202319010) (lf 13624729795) (lf 1603340847951945796) (lf 3277083))) (node (node (node (lf 1679517) (lf 3309935) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 1695823) (lf 16980484325)) (node (node (lf 119307280507029) (lf 139650057355316) (lf 119307280507029) (lf 119307280507029)) (lf 106115288604825) (lf 999917328870719638) (lf 2039929)) (node (node (lf 1318945) (lf 136354743648356) (lf 1318945) (lf 1318945)) (lf 69823350956063) (lf 69825498701855) (lf 141303956250817)) (node (lf 126455515504802) (lf 125908377247941) (lf 1612345848116068390) (lf 3178801))) (node (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 1712209) (lf 62129856897071)) (node (node (lf 102815008792731) (lf 119859250413626) (lf 102815008792731) (lf 102815008792731)) (lf 105015911276715) (lf 136904298930329) (lf 1024059)) (node (lf 1008911880453079192) (lf 35738356260913) (lf 122610245099727) (lf 3449251)) (node (lf 128105521160329) (lf 127008023109831) (lf 62129454227497) (lf 3547567))) (node (node (node (lf 86321931657363) (lf 123155503644696) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 14295916691) (lf 16040911055)) (node (node (lf 4093878293) (lf 117661971955796) (lf 4093878293) (lf 4093878293)) (lf 35738221977629) (lf 999920078253801626) (lf 2089087)) (node (lf 29140078370853) (lf 106115557105825) (lf 1585320401457250336) (lf 3211535)) (node (lf 12550758563) (lf 1044953874766020804) (lf 132506789388457) (lf 3473749)))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 7315497029) (lf 62129722662989)) (node (node (lf 118208171548823) (lf 1474612) (lf 118208171548823) (lf 118208171548823)) (lf 66524279119913) (lf 990909030104334484) (lf 141303419347153)) (node (node (lf 6375858207) (lf 131956025983066) (lf 6375858207) (lf 6375858207)) (lf 139100905971869) (lf 8265136760400524181660) (lf 141304358969569)) (node (lf 1368103) (lf 55531042021443) (lf 130307766132933) (lf 3227941))) (node (node (node (lf 647215) (lf 3457393) (lf 647215) (lf 647215)) (lf 8781505959783715651750) (lf 7449862223) (lf 16980484269)) (node (node (lf 119309428007061) (lf 1753174) (lf 119309428007061) (lf 119309428007061)) (lf 864792845361676440) (lf 15101272279) (lf 206716307046456)) (node (node (lf 53330676293657) (lf 136354877866086) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 69825364418591) (lf 9482770506746634698944)) (node (lf 89464347826474012186542088) (lf 56630687948871) (lf 130857454854342) (lf 3473717))) (node (node (node (lf 12013723795) (lf 3342715) (lf 12013723795) (lf 12013723795)) (lf 132504104607917) (lf 1513262256791076940) (lf 69826438291503)) (node (node (lf 102815008776339) (lf 131953878499386) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844221098) (lf 1558297154224209946) (lf 1702429936700833850)) (node (lf 2885984291) (lf 11806208975238779502624) (lf 140202699612319) (lf 3383707)) (node (lf 8560118005452542083208) (lf 13356277897) (lf 132506789404901) (lf 3162439))) (node (node (node (lf 117108525670547) (lf 136349643374616) (lf 117108525670547) (lf 117108525670547)) (lf 1387139475112755220) (lf 14698569923) (lf 140203773452495)) (node (node (lf 12684861595) (lf 126458065109076) (lf 12684861595) (lf 12684861595)) (lf 95509714816837451367415836) (lf 123709890977997) (lf 69826438225983)) (node (lf 10773132750418941878306) (lf 141300197630113) (lf 141302345490641) (lf 3326223)) (node (lf 7315267629) (lf 1044953874766020744) (lf 16712081641) (lf 3408215)))) (node (node (node (node (lf 17716936713) (lf 3424615) (lf 17716936713) (lf 17716936713)) (lf 4228243495) (lf 15906480331) (lf 68726792429645)) (node (node (lf 117658348617879) (lf 117659824472116) (lf 117658348617879) (lf 117658348617879)) (lf 66524816023577) (lf 188022797295686) (lf 9445818464107210014928)) (node (node (lf 14966595743) (lf 125359358771296) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 53332690034775) (lf 141304358772929)) (node (lf 56628003266595) (lf 13758931139) (lf 129757943210148) (lf 3309863))) (node (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (lf 62125695672361) (lf 16040730831) (lf 139104396091597)) (node (node (lf 7969822186296669536392) (lf 1884262) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 136903762043033) (lf 141303956054201)) (node (node (lf 123705863954585) (lf 138554572243056) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866543) (lf 123710025195727) (lf 3187075)) (node (lf 101716168335525) (lf 14430036163) (lf 130857387475110) (lf 3277117))) (node (node (node (lf 29138736029715) (lf 3359103) (lf 29138736029715) (lf 29138736029715)) (lf 1080969475564880044) (lf 16174948559) (lf 16175194319)) (node (node (lf 837756402579759250) (lf 116561118134336) (lf 837756402579759250) (lf 837756402579759250)) (lf 855786745484361882) (lf 121510733439179) (lf 141304224653501)) (node (lf 11476983971) (lf 106115691421857) (lf 8265145767599913156766) (lf 3293449)) (node (lf 1342097980676988962) (lf 14564335813) (lf 136905372803303) (lf 3162443))) (node (node (node (lf 117110136316053) (lf 1376296) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447589) (lf 22817710148) (lf 62129856946257)) (node (node (lf 14832378013) (lf 139652204838996) (lf 14832378013) (lf 14832378013)) (lf 139101174472891) (lf 139103053766869) (lf 141304358756543)) (node (lf 125905424130211) (lf 9445602264933595480224) (lf 9445746397716005191888) (lf 3211543)) (node (lf 11879686315) (lf 113813212455107) (lf 9150666052579048063144) (lf 3391835)))) (node (node (node (node (lf 368669) (lf 3178861) (lf 368669) (lf 368669)) (lf 12819243183) (lf 14832738501) (lf 16175177957)) (node (node (lf 10330428900450345598996) (lf 126455917625396) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136902151184565) (lf 999917878962176198) (lf 9445818464106941382832)) (node (node (lf 12819095703) (lf 138553498501216) (lf 12819095703) (lf 12819095703)) (lf 35738356244527) (lf 53332690001999) (lf 141304224686305)) (node (lf 127005338443943) (lf 125908377182403) (lf 1892455) (lf 3522857))) (node (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (lf 11216124826914795126824) (lf 14966972615) (lf 9298240007367613317292)) (node (node (lf 32437673631771) (lf 2080894) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559987) (lf 14564368537) (lf 136904768684216)) (node (node (lf 123708011454617) (lf 139654889193596) (lf 123708011454617) (lf 123708011454617)) (lf 1144019871287689374) (lf 140202833862871) (lf 3260675)) (node (lf 128104984289445) (lf 15503909063) (lf 57731273498665) (lf 3350935))) (node (node (node (lf 46732801155093) (lf 92369177608216) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 1080987069898670284) (lf 132507192058031)) (node (node (lf 2214830107) (lf 131954281152576) (lf 2214830107) (lf 2214830107)) (lf 68723839311931) (lf 122610245001371) (lf 140754468831420)) (node (lf 1351717) (lf 141300197744817) (lf 1843297) (lf 3260685)) (node (lf 12550774955) (lf 14564237449) (lf 136904835915945) (lf 3342673))) (node (node (node (lf 954862087519248530) (lf 117659019165736) (lf 954862087519248530) (lf 954862087519248530)) (lf 828761849185206420) (lf 121510330785941) (lf 13577312605488510992464)) (node (node (lf 8117414157133615939732) (lf 126458199326806) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 123709890928845) (lf 140754602934462)) (node (lf 99517413531813) (lf 4765294659) (lf 9445746397715736690848) (lf 3490073)) (node (lf 11879686309) (lf 120410416439491) (lf 16040681643) (lf 3375457))))) (node (node (node (node (node (lf 548899) (lf 3539297) (lf 548899) (lf 548899)) (lf 15906349229) (lf 1679437) (lf 15973564586)) (node (node (lf 1252017190694215698) (lf 136350717116456) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 35737953542169) (lf 990910679573217476) (lf 141303419363561)) (node (node (lf 6375596059) (lf 123159932829786) (lf 6375596059) (lf 6375596059)) (lf 139101174472877) (lf 139103053717709) (lf 141304359002337)) (node (lf 1026915284316102818) (lf 14161600707) (lf 1603340847951945764) (lf 3326235))) (node (node (node (lf 1679533) (lf 3375473) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 5436465223) (lf 15906676941)) (node (node (lf 101715631349911) (lf 1523770) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184553) (lf 14564384981) (lf 25233924200)) (node (node (lf 53330676293663) (lf 138553766936676) (lf 53330676293663) (lf 53330676293663)) (lf 11732417495893935505438) (lf 52232909938767) (lf 141303956119745)) (node (lf 1384489) (lf 1026937276964839618) (lf 13208364209916567142438) (lf 3211569))) (node (node (node (lf 12013707411) (lf 3195259) (lf 12013707411) (lf 12013707411)) (lf 132504104607919) (lf 53331750412365) (lf 69826572574799)) (node (node (lf 120407194837147) (lf 123157785346106) (lf 120407194837147) (lf 120407194837147)) (lf 105015911276699) (lf 16711884953) (lf 1040475)) (node (lf 1008911880453062808) (lf 35738356162593) (lf 140202699612375) (lf 3482023)) (node (lf 6789194545579406164104) (lf 1035945575865442498) (lf 66527500738601) (lf 3178821))) (node (node (node (lf 99516071190675) (lf 125354526933016) (lf 99516071190675) (lf 99516071190675)) (lf 31339638464533) (lf 14698602707) (lf 16040911023)) (node (node (lf 10478020867438799962132) (lf 119860995244116) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 68723839311925) (lf 990912328639266970) (lf 8523735135)) (node (lf 55528357437477) (lf 141300197728433) (lf 193520556703776) (lf 3244303)) (node (lf 837765199746654370) (lf 972891882010476680) (lf 16712016101) (lf 3490133)))) (node (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 14027432139) (lf 62129722662957)) (node (node (lf 118208171532435) (lf 102266661453876) (lf 118208171532435) (lf 118208171532435)) (lf 66524279119897) (lf 990910679573102740) (lf 141303419347121)) (node (node (lf 10805829787) (lf 136354072559706) (lf 10805829787) (lf 10805829787)) (lf 7084401006900703232156) (lf 9298167940976811344028) (lf 141304358969537)) (node (lf 25841275035683) (lf 55531042086981) (lf 128108474179749) (lf 3162407))) (node (node (node (lf 148439304618014) (lf 3482023) (lf 148439304618014) (lf 148439304618014)) (lf 1450033) (lf 14027448523) (lf 139104396091621)) (node (node (lf 6789122479188201341064) (lf 1785946) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116998273120764072) (lf 136904298930391) (lf 206716307046456)) (node (node (lf 10625612834976808796184) (lf 138553901154406) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 140200686117051) (lf 105784551419033653416149022) (lf 9482770504547611443392)) (node (lf 89464347826477860678582280) (lf 1468220762757849154) (lf 130857454854310) (lf 3506485))) (node (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (lf 132504104607913) (lf 1513271052884099148) (lf 13503584176538181550126)) (node (node (lf 120407194820755) (lf 136351925076026) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844221082) (lf 122610379350227) (lf 2072701)) (node (lf 11208532131) (lf 11806208975238511067168) (lf 140202699579599) (lf 3178761)) (node (lf 8560118009301034123400) (lf 14564335815) (lf 136904835916005) (lf 3211591))) (node (node (node (lf 117110136283283) (lf 138548666662936) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608667668) (lf 14698569875) (lf 140203773452463)) (node (node (lf 14832345243) (lf 131955623329876) (lf 14832345243) (lf 14832345243)) (lf 106115557187765) (lf 139103322218715) (lf 1720444884026638398)) (node (lf 10773348923201055662114) (lf 7121298999747529801888) (lf 123710025113761) (lf 3522835)) (node (lf 4094009381) (lf 1044953874766004360) (lf 136905372803241) (lf 3424599)))) (node (node (node (node (lf 17717067785) (lf 3457383) (lf 17717067785) (lf 17717067785)) (lf 7449468967) (lf 14027432133) (lf 68726792429613)) (node (node (lf 117658348609682) (lf 119858847760436) (lf 117658348609682) (lf 117658348609682)) (lf 66524279021593) (lf 188022797295638) (lf 9445818464107210014896)) (node (node (lf 10671579287) (lf 126458870415456) (lf 10671579287) (lf 10671579287)) (lf 9298010295745849426076) (lf 53332690034767) (lf 141304224751857)) (node (lf 1324083581899038754) (lf 14295802051) (lf 127558718357668) (lf 3408169))) (node (node (node (lf 13825851550) (lf 3408249) (lf 13825851550) (lf 13825851550)) (lf 62126769446957) (lf 13893198023) (lf 139104396091565)) (node (node (lf 7969822190145161576584) (lf 1966192) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228358203) (lf 15101272277) (lf 140754200363224)) (node (node (lf 106113677893785) (lf 139654083887216) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866527) (lf 140202833862875) (lf 3195139)) (node (lf 92919941079177) (lf 15503777987) (lf 1908841) (lf 3309885))) (node (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (lf 1080969475564880040) (lf 15101206733) (lf 16175194287)) (node (node (lf 981871590655615122) (lf 123158187999296) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 121510733373595) (lf 141304224522429)) (node (lf 12013854883) (lf 141300197744829) (lf 9371954918371161194654) (lf 3178765)) (node (lf 11745468587) (lf 15638077637) (lf 16175145191) (lf 3195211))) (node (node (node (lf 117110136348821) (lf 102265856147496) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 22817710100) (lf 62129856946225)) (node (node (lf 12684861589) (lf 119861129461846) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 121510733455517) (lf 140203773386943)) (node (lf 99517413499043) (lf 9445602264933327044768) (lf 8302034753247350751392) (lf 3227927)) (node (lf 11611234469) (lf 13893214411) (lf 16040960203) (lf 3162463)))) (node (node (node (node (lf 630829) (lf 3309933) (lf 630829) (lf 630829)) (lf 16040468655) (lf 15906480325) (lf 16980517101)) (node (node (lf 10330428900450345582600) (lf 131953475846196) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101716973658265) (lf 999917878962176150) (lf 9445818463007429755056)) (node (node (lf 14966579351) (lf 139653010145376) (lf 14966579351) (lf 14966579351)) (lf 35738356244511) (lf 69825498701911) (lf 141304224686273)) (node (lf 127005338427555) (lf 14295867589) (lf 61029808136231) (lf 3162411))) (node (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (lf 106114751783085) (lf 16040714439) (lf 1957999)) (node (node (lf 32437673615379) (lf 105565599039546) (lf 32437673615379) (lf 32437673615379)) (lf 105016045559963) (lf 136903762026649) (lf 1153058409375531192)) (node (lf 864779649745649816) (lf 1144019871287591070) (lf 123710025162911) (lf 3326211)) (node (lf 101716168319113) (lf 118211393151171) (lf 66528037642343) (lf 3408193))) (node (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (lf 12550824099) (lf 14430150867) (lf 140203907735759)) (node (node (lf 4093878299) (lf 136352327729216) (lf 4093878299) (lf 4093878299)) (lf 33539064504349) (lf 120410684874907) (lf 140754468700348)) (node (lf 55528088969251) (lf 141300197744801) (lf 53332689952801) (lf 3293453)) (node (lf 102816082649251) (lf 15637979273) (lf 15638257833) (lf 3375445))) (node (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 121510599237829) (lf 13577312605488510992432)) (node (node (lf 1302559) (lf 131955757547606) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 139103322218709) (lf 1153061708313116862)) (node (lf 125905692598437) (lf 13356277955) (lf 9445746396616225063072) (lf 3522841)) (node (lf 12685025453) (lf 13893198019) (lf 15973843146) (lf 3408225))))) (node (node (node (node (node (lf 141841429446674) (lf 3375461) (lf 141841429446674) (lf 141841429446674)) (lf 8707709976289488486564) (lf 5436448837) (lf 1941613)) (node (node (lf 87421443301523) (lf 138549740404776) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023605) (lf 990910679573217428) (lf 141303419363537)) (node (node (lf 4228112407) (lf 125358956118106) (lf 4228112407) (lf 4228112407)) (lf 139101174472861) (lf 139103053717661) (lf 141304359002305)) (node (lf 1026919682362613922) (lf 945866985711370435) (lf 1603338648727093284) (lf 3490077))) (node (node (node (lf 13691617436) (lf 3408241) (lf 13691617436) (lf 13691617436)) (lf 16040452263) (lf 6376005711) (lf 15906676909)) (node (node (lf 119307817394327) (lf 1572928) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184537) (lf 136903762043093) (lf 206716307046456)) (node (node (lf 53328528777241) (lf 139653278580836) (lf 53328528777241) (lf 53328528777241)) (lf 11732696719070832476190) (lf 69825364451415) (lf 141303419248833)) (node (lf 26940786663461) (lf 1630279) (lf 131407277777095) (lf 3391797))) (node (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (lf 106114751766697) (lf 62128917192783) (lf 69826572574767)) (node (node (lf 120407060603027) (lf 125356808634426) (lf 120407060603027) (lf 120407060603027)) (lf 105015911211163) (lf 9150593986187843240088) (lf 1040443)) (node (lf 1335331) (lf 11806208975238779568176) (lf 122610245099679) (lf 3514795)) (node (lf 8560118009301034123428) (lf 14564253893) (lf 66528037642281) (lf 3195205))) (node (node (node (lf 117108257235091) (lf 126454038577176) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674337476644) (lf 14430134467) (lf 17114718415)) (node (node (lf 10805813403) (lf 123159530176596) (lf 10805813403) (lf 10805813403)) (lf 68723839311917) (lf 999919527894007962) (lf 8523735103)) (node (lf 55528894308389) (lf 141300197728417) (lf 141302345490653) (lf 3260687)) (node (lf 1417261) (lf 1044949476048404616) (lf 136904835899561) (lf 3539285)))) (node (node (node (node (lf 13020446866) (lf 3539301) (lf 13020446866) (lf 13020446866)) (lf 4228259887) (lf 13758980293) (lf 68727060930637)) (node (node (lf 86871620378770) (lf 105565196386356) (lf 86871620378770) (lf 86871620378770)) (lf 35737953443865) (lf 1761367) (lf 141303419314385)) (node (node (lf 10805829783) (lf 138553095848026) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697964) (lf 9298167940976408625308) (lf 141304358904033)) (node (lf 56627600613411) (lf 1459212463857246274) (lf 130307497435301) (lf 3211559))) (node (node (node (lf 1433759) (lf 3506545) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 14027448519) (lf 132507057823949)) (node (node (lf 7969714099905612644488) (lf 1835104) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116998273120764056) (lf 16711885015) (lf 141303956185305)) (node (node (lf 88521357631641) (lf 139653412798566) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117039) (lf 105785658223678075989245982) (lf 9482761497348356702400)) (node (lf 89464347826477860678565896) (lf 1468229558850871362) (lf 1071984270166769830) (lf 3522869))) (node (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 864788446912544936) (lf 14027448525) (lf 16175194343)) (node (node (lf 120409073901723) (lf 138550948364346) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 122610379350219) (lf 208915598770236)) (node (lf 11476967587) (lf 11806208974138999439392) (lf 140202699579551) (lf 3211529)) (node (lf 8560118009301034107016) (lf 15638077639) (lf 15638257893) (lf 3227975))) (node (node (node (lf 99516339658901) (lf 139648178307096) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995749) (lf 8043744303020015894674) (lf 9372026984762097385646)) (node (node (lf 10805813397) (lf 136353669906516) (lf 10805813397) (lf 10805813397)) (lf 106115557187757) (lf 123709890977949) (lf 141304358887647)) (node (lf 95119098552483) (lf 9445602264933595545776) (lf 123709890961617) (lf 3178773)) (node (lf 7315234853) (lf 1663051) (lf 16175145129) (lf 3473751)))) (node (node (node (node (lf 11342651529) (lf 3539303) (lf 11342651529) (lf 11342651529)) (lf 11879702699) (lf 14832771277) (lf 13429788193594314162220)) (node (node (lf 1253401) (lf 123157382692916) (lf 1253401) (lf 1253401)) (lf 106115288703145) (lf 188022327394326) (lf 8892402629997261095088)) (node (node (lf 12819095707) (lf 131956428636256) (lf 12819095707) (lf 12819095707)) (lf 9298023808193998979228) (lf 69825498701915) (lf 141304224751841)) (node (lf 96218610196643) (lf 15369543875) (lf 129757741613220) (lf 3424553))) (node (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 14966972619) (lf 139104127590605)) (node (node (lf 7969822190145161560200) (lf 2031736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228341787) (lf 123709622493337) (lf 140754200363192)) (node (node (lf 123705863938201) (lf 138555109113976) (lf 123705863938201) (lf 123705863938201)) (lf 864796144299262110) (lf 123710025195679) (lf 3219847)) (node (lf 101716168335497) (lf 14430101703) (lf 62129454243941) (lf 3277119))) (node (node (node (lf 46731190509587) (lf 3408255) (lf 46731190509587) (lf 46731190509587)) (lf 12550840499) (lf 16174948557) (lf 140203907735783)) (node (node (lf 981886983818403986) (lf 125357211287616) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026805) (lf 122610245066955) (lf 139104127525053)) (node (lf 12013887651) (lf 141300197744825) (lf 9371954918371161129118) (lf 3195149)) (node (lf 102815948431523) (lf 14027366537) (lf 132506789404841) (lf 3342667))) (node (node (node (lf 810733705035423890) (lf 105564391079976) (lf 810733705035423890) (lf 810733705035423890)) (lf 846777897163571364) (lf 186922681532436) (lf 62129856716849)) (node (node (lf 14832345237) (lf 123159664394326) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 139103053766861) (lf 140754603065566)) (node (lf 125905692565667) (lf 9445602263833815416992) (lf 9445746397716005191840) (lf 3277079)) (node (lf 12684992683) (lf 13758980291) (lf 16040960171) (lf 3318163)))) (node (node (node (node (lf 147339658756124) (lf 3342701) (lf 147339658756124) (lf 147339658756124)) (lf 11745452199) (lf 15906611405) (lf 16175177933)) (node (node (lf 88520954929301) (lf 136351522422836) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280873) (lf 972895731106496662) (lf 1728691)) (node (node (lf 14966841503) (lf 126459138850916) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 53332690001951) (lf 141304224555201)) (node (lf 95668787273890) (lf 15369609413) (lf 1612349146718330950) (lf 3244331))) (node (node (node (lf 1234000593027235859) (lf 3539321) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132503030849709) (lf 16040845519) (lf 69826572574823)) (node (node (lf 10404224882845128286226) (lf 116560715481146) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399648923) (lf 16711950553) (lf 1040509)) (node (lf 1008894837821505688) (lf 1144019321196232862) (lf 140202833862863) (lf 3350935)) (node (lf 128105521160357) (lf 127007486173379) (lf 62129454243881) (lf 3440961))) (node (node (node (lf 10182836931263069331474) (lf 1245208) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12550824083) (lf 14698586323) (lf 140203907735727)) (node (node (lf 2214830101) (lf 138551351017536) (lf 2214830101) (lf 2214830101)) (lf 68723570860085) (lf 999920078253867210) (lf 139104060407996)) (node (lf 55528357404707) (lf 106115557171377) (lf 193520556818512) (lf 3326221)) (node (lf 11745452195) (lf 15638143185) (lf 136905372803301) (lf 3391829))) (node (node (node (lf 47830433718291) (lf 125355600674856) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163456660) (lf 121510599237781) (lf 13577312605488242360368)) (node (node (lf 2214846491) (lf 136353804124246) (lf 2214846491) (lf 2214846491)) (lf 106115557138605) (lf 123709890928797) (lf 140203706269886)) (node (lf 125906229469349) (lf 13624713411) (lf 1876069) (lf 3162395)) (node (lf 15906250925) (lf 14698537163) (lf 15973843114) (lf 3440993))))) (node (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 7315529805) (lf 68727060930661)) (node (node (lf 118207768879251) (lf 139649252048936) (lf 118207768879251) (lf 118207768879251)) (lf 31339638497305) (lf 972894631594852500) (lf 141303419347177)) (node (node (lf 6375596055) (lf 126458467762266) (lf 6375596055) (lf 6375596055)) (lf 139100905971885) (lf 9298167940976811344076) (lf 141304358969585)) (node (lf 1026919682631049378) (lf 1613893) (lf 13134568226422339960868) (lf 3277089))) (node (node (node (lf 385055) (lf 3441009) (lf 385055) (lf 385055)) (lf 16040583343) (lf 6375989319) (lf 16980484301)) (node (node (lf 119307817394325) (lf 1736788) (lf 119307817394325) (lf 119307817394325)) (lf 136901614182553) (lf 119311441764505) (lf 25233924152)) (node (node (lf 53330676293661) (lf 131956831289446) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405487) (lf 52232909938719) (lf 9482770506747171700960)) (node (lf 89464347826477860678582308) (lf 56630687883331) (lf 131407143297191) (lf 3424565))) (node (node (node (lf 10403111059) (lf 3277179) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 62128917192781) (lf 69826438291535)) (node (node (lf 120409073885339) (lf 126456320278586) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 1794139) (lf 745531)) (node (lf 2617548835) (lf 11806208975238779568160) (lf 140202699612367) (lf 3547567)) (node (lf 8560081976655523119240) (lf 15637995717) (lf 13282196226605860028456) (lf 3342661))) (node (node (node (lf 99516339626131) (lf 131951596797976) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674337476628) (lf 14430134419) (lf 17114718383)) (node (node (lf 10537361557) (lf 125358553464916) (lf 10537361557) (lf 10537361557)) (lf 95509714830349899919622172) (lf 123709890978005) (lf 8523604031)) (node (lf 55528894341157) (lf 141300197695649) (lf 141302345490649) (lf 3293455)) (node (lf 3288703013) (lf 1044953874094915720) (lf 15638241449) (lf 3359063)))) (node (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 14832738507) (lf 68727060930605)) (node (node (lf 117657945956498) (lf 116560312827956) (lf 117657945956498) (lf 117657945956498)) (lf 66524816023593) (lf 52232641372183) (lf 141303419314353)) (node (node (lf 12819112095) (lf 139652607492186) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697948) (lf 1826911) (lf 141304358904001)) (node (lf 56628003282983) (lf 1459221259950268482) (lf 129757943210180) (lf 3227943))) (node (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 14966989007) (lf 132507057823917)) (node (node (lf 7969822190145161576596) (lf 1867876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1116998273120665752) (lf 14564384921) (lf 141303956185273)) (node (node (lf 106113677910169) (lf 136355548954736) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117023) (lf 123710025195735) (lf 3162371)) (node (lf 97318121824421) (lf 13893165251) (lf 127558852591782) (lf 3391803))) (node (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (lf 1080961229026328744) (lf 15101206735) (lf 17114734831)) (node (node (lf 120409073868947) (lf 139650460008506) (lf 120409073868947) (lf 120409073868947)) (lf 846779546229620890) (lf 122610379350171) (lf 141304224653533)) (node (lf 12013838499) (lf 106115691421873) (lf 9371954918371161194702) (lf 3227913)) (node (lf 1400875) (lf 15638143175) (lf 128108608659625) (lf 3342663))) (node (node (node (lf 117108525703317) (lf 98967321215016) (lf 117108525703317) (lf 117108525703317)) (lf 99517816152213) (lf 1744981) (lf 1974385)) (node (node (lf 12684894365) (lf 138552693194836) (lf 12684894365) (lf 12684894365)) (lf 106115557187741) (lf 121510733455565) (lf 141304358887615)) (node (lf 99517145063587) (lf 9445602264933595545760) (lf 141302345441489) (lf 3227925)) (node (lf 7315365933) (lf 1486230763086635074) (lf 16712016041) (lf 3490135)))) (node (node (node (node (lf 11275534473) (lf 3309929) (lf 11275534473) (lf 11275534473)) (lf 11879702695) (lf 15906513101) (lf 13429788191944442740780)) (node (node (lf 18143619768329) (lf 125356405981236) (lf 18143619768329) (lf 18143619768329)) (lf 106115288703129) (lf 122609976533143) (lf 9445818464107209818288)) (node (node (lf 14966579355) (lf 136354475212896) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 53332690034719) (lf 141304224751809)) (node (lf 127004935774371) (lf 117111747289283) (lf 1062977070777794724) (lf 3457321))) (node (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681343016) (lf 16040714443) (lf 139104127590573)) (node (node (lf 1269787) (lf 2064508) (lf 1269787) (lf 1269787)) (lf 11584834534455803985946) (lf 16711885013) (lf 140754200232120)) (node (node (lf 123708011454621) (lf 139654620758136) (lf 123708011454621) (lf 123708011454621)) (lf 1144019871287689390) (lf 123710025162959) (lf 3227907)) (node (lf 128105521160359) (lf 15503843527) (lf 66527500755045) (lf 3309887))) (node (node (node (lf 46732801122323) (lf 3441023) (lf 46732801122323) (lf 46732801122323)) (lf 12148170915) (lf 16175079633) (lf 132507192058063)) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (lf 35738222026797) (lf 122610245066907) (lf 140754468831452)) (node (lf 801734203301724323) (lf 106115691323553) (lf 9371954918370892693662) (lf 3244301)) (node (lf 11611234467) (lf 15638143173) (lf 16712016103) (lf 3211601))) (node (node (node (lf 954848893111279762) (lf 116559507521576) (lf 954848893111279762) (lf 954848893111279762)) (lf 846777897163571348) (lf 186922681532436) (lf 62129722499121)) (node (node (lf 14832607389) (lf 125358687682646) (lf 14832607389) (lf 14832607389)) (lf 139100906021045) (lf 139103053766813) (lf 140754603065534)) (node (lf 125906229436579) (lf 1597507) (lf 9445746397716005126304) (lf 3326231)) (node (lf 15906218155) (lf 14698520779) (lf 15906463915) (lf 3342687)))) (node (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 8707854109071898132676) (lf 16175177901)) (node (node (lf 84122774184073) (lf 138550545711156) (lf 84122774184073) (lf 84122774184073)) (lf 136901614280857) (lf 999917878962077846) (lf 1720498)) (node (node (lf 8191210140627843104918) (lf 131956697071716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956079) (lf 69825498701903) (lf 141303956250849)) (node (lf 126455515512999) (lf 15369674949) (lf 1612349146718330918) (lf 3309867))) (node (node (node (lf 10134659219) (lf 3162491) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 10404368998033204142098) (lf 117660227125306) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399583387) (lf 15101272217) (lf 1024091)) (node (lf 1008911880453079196) (lf 1581121) (lf 140202833862815) (lf 3416479)) (node (lf 128105521225897) (lf 127008023044291) (lf 66528037642341) (lf 3522881))) (node (node (node (lf 10182981046451145187346) (lf 102264782405656) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 837768498751226002) (lf 14295916739) (lf 17114718439)) (node (node (lf 4093911069) (lf 139650862661696) (lf 4093911069) (lf 4093911069)) (lf 35738221977645) (lf 999920078253867162) (lf 1153060608667254972)) (node (lf 55528894275619) (lf 141300197728441) (lf 193520556818464) (lf 3162383)) (node (lf 12550791339) (lf 15638077577) (lf 16175145189) (lf 3424597))) (node (node (node (lf 47830836387863) (lf 126455112319016) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 119311307415701) (lf 13577312604388730732592)) (node (node (lf 2214846487) (lf 138552827412566) (lf 2214846487) (lf 2214846487)) (lf 106115557138589) (lf 139103322218701) (lf 141304359002361)) (node (lf 125906229502117) (lf 14161584323) (lf 59930162274341) (lf 3244315)) (node (lf 12684992677) (lf 14698504387) (lf 130857723052202) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e420875e93af275c1324ae581e6285a571c6fd0dea0cac39647658056020c3b2881f0ee91f8623887e10b092b8637f86f495bf1c1c3594add8b6a160256dc4d10d3d1f7e41b87de95b3197c37a4809906e202255dc4a315752b5e02580d095ab0a841b54ad3808e0b2a4e5c7010caa1bd23f6c4910b3a204c3f6480f9396203a568c5bf0d452b3e12a869e90570e1c5664829905620a2566c6a3159729242384ac984b21a7a563c5df14592b1622d849893bf05f42e785928fc71f8c4ef826688db001c005846c9587173c2c747638ec600aa4eac9d50d452b063158a8a957f0a2c35347418252157c3a086aa957b158c3ffc8010ffd2aee22d8960858f1a741ff8971058e139255cc6070b012ade3da87f8956b16cc3514ab385a6181436c4ab1862e1bda555c04f15552abe035827a955b0aac03882ae95570e1c2434aa982ca160a553c6050b012a961dc85d7095a0fa2551c4ad0d7127a602c8268902320dc40847dd93d211ca3a4c7e70e921fe42ae473f8e7e1f72550c29102521a9c41ac55f0e831d0441a498d931a11ca54fc7e70e921fe42af4a9d8252157a54dc7b510612a6611a867a952f11ac0684a95874a0f92549c29d0d692a465298582951f26942c14a8d89d61b6a545c7010db11efe38086d68e8f1d1c3df495b92b62022544c5b70d452a1e38c86d6950b174438986b48e6721143994a83824e1d563aa802a9503016423a4a7f850a0b541324a7d8bb616a23a9c75300391cc602c84728e5f1cc43974a7b8d4601643a2c83b0e8a11ca53cc05904cd28062318a008fa321043e8430f86fa10341d1430d861e007c1864a7788ba137a53ac6db0db2141450b4a73809202324f3c30513cd29c620b84130b1d29be32c8a6d833616aa535c9ab080129a62d786590339299e20c83a294c7196434c4a5f94be18d431b8a6294cb297c319863114c726140128a61860a1b6a52fc6d70db20c0c4c2c4f71309297632d84510d31296e15081390165296625f857894af0c0413b4a3d876e16a23d2ca3d0f492956125836c94a72694351473f8e7e1fec2af4a5182de293e0ca81c8949b14442af4a4b873e122a524c9dd1065291e0ff8024948b1b64521c4f712cd290614f86b6896312c435c4a3f8c9e26ba51ec84d0f251fae41b87ea931b263424847b590a61f9a191c02b06461d9440f87b494730c241838a3894770a5450149f5852a27d251cc63100491fce42087f28ed3095417582748e7b00ac39e8768946f0d2c33a8560946b1f7442687fa94670bdc36e4a31819e0b42316c62d004928be18086da8f331d1c3cc4795906e1e52516c39f0b1d285e3188a16945718f42ce4a298c7a16d42cf4a278a96289633486f494470ee42d44a21844600ca3a0c7410ff9287e1d2859c943b28643dd4a1b85321ada50cc84d0f49201e4268806942f18cc012477990021de2507ca0f0d4928562f486b294270e6c2414a118e8220d23bec8410ef9283e41a88370f7928362f789da9417047419d4a0984aa0b2a503c6070b6a160a502c3ff09c5280e12583728f2f0bdc16547438e861e5a500c54107fa13921cbc397090527fe31b802493fb176415186b49097213442549fb895a1aca4fcc32b12c527de2a284a093eb092c1ba49ef88ba27ba4f9c9eb04c927c61ff84e493df139c26f47ad8e8e1eb24f6c65d006527a64f487dc93d71e944f4c73f10661a9a4f3c30300492796354883313c721343d282688e8b1d143f1480b8e2e1ada3f0c80b10561f824f0c2690fc6277e40087aa93bb21343ee49db853a1ae24ecc58513af26643d4485190a621424eac59d13a70bfc41849d1934a1aa24e7c835106e209a4e6c54309411e3e417878e93971d2441886a893931c1436b49c7877226fa4e2c6210db1270e25b86b288530ea424884290b39270614c87210d691f3641787cc8a47148c1d48490937f116c251849c937b1c4425485390af1268e4d187a493771c1418086d885ff214c40742fd85fe0bf401249ab881e26aa4dcc45b094a126a4dbc43b136126d60f086029367065c2ec85ae9363089c01949af8e0e1bd24d6c41109c526ae20886d6857b1a7415e84de93530ccc1988032934f1c0437a49a5900e268e4268832902720ac40949a180921a7a4cfc3330a9a1bf24cec143023d266e06784de93331d0c405498d931a1f9a4cbc41d0bf526562fa86ed0db1264e2a489918a8e00ca4c7c05708e526363a487da93171d243f3849092d700140b3896a931311ac4c3c4690019261627a802493070bec4b3498185f60be4012497f859e25f612d897b84ba00324bcc5fd0c06080c208802492ef031c4b349758dfe1be24b9c3f700491d86333866500651d563b08735803a1cd43aa472f8e5e00124b8c3ff0c0125be02b805b12db00144b5c01d0e5e21043a949698b7e160a4b3c6290c4e00924b2c3fd0a8e13724b1c25505d60b2a4b0c3b909310fe61fc838492bf00140158733108a1d824aec7610055256e3a0884e92b30df42fd495788ca119c0064955832e16ba4a9c5bb0d4925462df86a4929f01c4243494d8b761a8a4a5c39f02fa164a4a4c8990b76226a4a0c941127d251e14288a4928325040be8945914a250e1478870928309fc13a893f914a0a14444493d927a248449485b5125d24f649e891d0b76247a49ec5b70b7e249a49dc0e70049) (q (ReplayFast.packedGroup 6 0x2eee16a8bba986b10b422c4c3395d2309453b4c27984e1372618c6190b1d30be0fa85fc985b16543f886009857016c2394787888e1572095c55f0aba03fc09584470f0d30a618e8b5f85aa2d7a613c11709c53096073804100e9308e062800c9843259c36e4c1f8b9a288a60ec6210db9306e5ca85608b47062441c88130b45306603480f8982f116c2434c1581e202d2609c5b90b0927ae4f58266982300dc2494ba3974615822cbc39f0b2d303e1cf8482807700ec2494c0d87161d52605c61b0dad302644d863d1131301e36d86d90c6e2612602c75f12ba1f74238838b07121d4c02a87329807174c5114c018a36124a5ffc6210b212ff60a881e297f71b1445c4bf985aa2f9a5f8c4c317e12fde3f184728427083c10981a697eb015c3ee4bf3895a2eca5f8c5e30d652fbe27b8a6097db1ffc2af4beb89862eca5f4c4ad07d52f9e02c8b5f143a099a5f2c1d70bf92f8e16a8be182460d1a16dc2db17bf016c1334bdb8c322f6a5eec6250b292f6e2e4859097b31824223867897af05942c34b038db61b5c58184de975f2e9c27a84f7175d2c1627886db0dae080c22e8b0517ae03cc01289ab09c601045be4bd788ba13c425b848497ab19342d44bd38c4216525e8c6d90db614144b34bcf8c2a007440e4bcd8a2a22aa5e5c4a50d652f260b28aab900e28642c28aab04d12f1e0c7818d12bd06062c9858f040206025e2c23506892f0e4f386de978305841324a6b8c4229ac5dfcb010dad29ae31b86d903fe07d42ca85fd0c020e6421b8a6a9317262c4184bbd81ee14225ddc23505020d125dcc39f0bc618842c74bb78b9616a25dac5d10d692eb625d8bac9767175c3594bb1974e14142818baf92ce279c36c4005871e00143e34bad854a1ada5d4cba91182233a5d5c38907592ea636286c7121d2e9e36b86db174b0c144b34ba382561e1e39d878697430e2c2384893912614444484b9f91c6144447047c18f820fba481c903051e0a14437490390ea0a2444648f590e20a24444484185aa2102460c6c50d862302292cb9f1742240c29288f49743145428d88f2973f246c4808511121d2e760e985fe9737152c2a68032973310bc21c83e8972f07843174b95888e11143aa4b9387a20f5c34a429390e20a4c42e4b91874216525c7c221044a055a5c6c19b0b612e2e0f08b3f0bf92e2659f85fa970f00c421a8b858c0620040f14b838ba616a25c0c5c30e81024608d809096ff10e41e14b7d822e03425bdc43d0cda154e01685568a9f154c017854e96f31a0c34385fa96ef1b0435e88ce96eb117c34f4b7387260f8a5b8c5c10b8a24825b7c2570d3d2db613b827d04ae060a5b5c871051a21725b4c21d00652d9e24380f509052d9612c84610d3d2136277884c96c71afc36088c083e307c42fe4849800e09644244a2b8bf6200431c47f1829a1fc24ebc5c50d49213626684f310020092424c06b108f09e413b81ff0305211625b88438bae1ae2420c28102ca099241fc3ff070920be25b881f8bc61ae2400c5fb03ee180a3fac129051a0d323f8c1f303011fbe0b185828fa716e44eb47b98b6a28aa00ec7b9003900163dc80048eef1ee43bb47838f721e0a015c7f500551d463fa87508e77207c39d4739903e1ce239bc82f0e6d1e2641787888ee720bc3b9476f905e1dba3a7c82f0e9d1d9e42287668f8321143e9475d90821d723cdc8410f351e2e420878a8f5f21343f84785909a1eba01ec7c100791dee3e0877a81c72004071476b90021fba364c8470d911d9e42186c88ebb20fc364475990921b22071c78501c500f63b5803c80571d9c015401d8eba00723abc75700391cee3ac801c800b1cec00247398e72001239bc7370009299638d8a648d770a9c35d4b27854e2c9a3cbc2550f2d2aa62dc8aa8965707cc5954b318e2e2cc25b0c5e50d712d7e0948283068d2d7607b850d00460c525adc01501652d661fe84dc96af11341f14b55829606825a9c3c10b612d4630d86d8969f0ff42fd4b4d82660dd25a5c3fd0cc217ea5a4c3fd087d2d1e00a80b4906f17dc27147a7906e1e9a5a2c17b0b212d0e31185fb081a163a5a0c11705952cfe30e861f00492cf64b386d896770764164475f8ebe00aa59cc97d01920b2a3adc01d0fea1d6a064c0c900192cde34984170d312cd642587e88e671ccc0024b3383be0b223e2c8450f892cc617886d88d7717bc26186ba965f17bc35a4b2d8082039c03c4b2b829a061a594c01501552c9e00a84c301652c9632f86fc8fcf1f9c351495592aa255a591c1e105912c861d8849c963f09541644ad384ba2b4a58ec3b109312c6e2a186fc9633118c34f4b178216039409e4b15870e11041f14b138cf6056411581c2962317bc5514b0f8bde1ae2429c3fb07091f9e41888530fce124a586c84b104925e61ce858e8c5f0b4416480e912f118b6317862c961708dc015875f0f411f2642087c89613170454c4b07863a2292582c45d09e21b6c53b8b0389ba080c07489ab00490ce608c811d13710cde19c802d066d2c06282850300492bfe27f850100492bf628a8aa095f706f40dd83ea95f314642b0842309212bde01080230615274e4e985a095eb09e413a80f300ed2bce2f58a9295e3197419886f695df090432e869895db07ec1854aeb8bd227ea574c45b094a1212573c32d0065275e0b289d71551) (ReplayFast.packedGroup 6 0x232430388c49ba3011c0684dcf882a14326e6c42b081611626e5c30f09ca137407584190a19339e02c828319cd0c5607983149b93073c3014dc78a96371633286f49b87199c37b4dc1878636fe1f383e908260e8a6dec219039536ee00a81cc9b7300540e54b81844a00ca285c28f1701141e28380210a1533ae1448ca48e830a443a04bd7850233aa5e0c28117811fbe2e08bd68b7316e43f74b87887a2e1a696c6591a5936de32f85b097fb08745fe4d05829a34126dac3e7085a0faa51eca3d006536ce49c8c0111fd36c617886da9b5f096c34f4dad82462a0a6d5c45b0d3d36a64ee84709b4f0a1417189f29b4b09bc34f4da380e20a6c13c4da1852a09d26cfc153033936760ce81530d3d366e3858bac9b3305340c142e98f620ba250fca1f07c5365e25c84849b2b07842fe49cd88c627326c9c00700f12a6e3518a9b19c9364614d84b900e22d1a6c7c64f0e1e0cac37b4d8d83261682517c705145d362e0a3858299871024661426b943209aa6c4c38b1599361e20385629b0b1d3400847e385061f8a6c1c14b030536061478c669aff182c3a94d7d88ce1a7a6bdc0430d3d35e608284929a2f08bc68b4d778c1e08cc33d4d7586760544168499b88d6266a6b9c3ff09b919de1bf869e8ce719dc2b043498ce60d226b8c1e9068935be38186da9adb1a8c4d28584950f186c5434d6b819e0b3a6b4c2dd04cd359e0d081c29acb03743ecc7d90895294e52985809ac7033c271418b845a062c0d54d61854202ca6afc0b3016a00fc0494d5d80e212126adc197038d35661f48c7f07d5355e1e183810bf535560158d538f22064a6a8c24b0d252c7e17b8b1e9a9f07843004d4784f209d40798d469a9b095413a8d4b85e60bd40124d4984ae09e413a85910b2603cc20d8d4784060092637c5910b2631bc12b82591a8b0e540064d4383be199c2fe4d41823a00ca69fc0cd006534f614e829f002d275e11a89d7139e19ea69dc45b094a120a69cc41d01ee009269bc255191d34d617c86d89a671b6c36b82fb142d34c64b383090db534be22b84b30ae134b62ea8d2b833216aa694c3b30b5d349e019854d1a4b0cbc37c4d238e0a19ac19686f69a431c6c125869a9a3f095c12c800c9a3b01ac03980d2992b117464a8a76946b016c6248a3508e5346e2238cfc991b0fac64683e69a3303cc03a4d1784661d5268ac3790921344e07b80eb0599326e64d84729a2312e40564d0f8e2e2ec2686c40d0801342e0fd82509a1303a40684d07860e2c02682c1f303c503b607683709a0703c409e4d0181d6034a67fc27704f60a740c145298a520c843754cfd8a36157267cc7030dad33de17186cc92d70e2c1c4896a92db33dc4b6821319f133ee24a8427092525b62c187ef12d933e65e3895d034e07a439a4213831e084c2cf409980fe124c080809899ef058c4b6c15b12d933d60b282689493057c1344475949211d2655c663195533ce32f86f699e31c0437b4cef897a1aca676c5110921149e03f8527092533ae16a87d299d311041f24ce782520262672c5110925338e38b86b499c3137466fc43d0bf5337633285470df9336e37e86830df1335e1088cd699b3051c1324cd784160d1233bc6770699335617b827a97830b7c5e04cd385be0994668c1e7068900f602b803c982f129c60b4ccf844e0cea666c1df06620b425efc2e117bd332e2ec86b88fc70b8c02c87e30e61332654d8494998f13c4662c45d0911330e17387b18e761ec252ac71b14a933063e683ac997f0bc41644be38436093a18dc31b17c5316e1458c5a81bf0d2c06f8344997b1c0c37a4cbb880a11c265cccb7068e03742394cb781c211ca65ac4af093532ce41d87ff107220a433e83430ac532c629986f8995f015c1334cad82ce0b7c1324cab83be17f2654c64d1805329e09c8372994b170c0b28a8f951e1a92651c11d022e0b32650c07b024202aa64fc2a70d6d04fe11a81a6821b02d4058810d027d30d61f38c3507d53276094873f0e61326e4c7816702be326602d8c9787160e244b64c95886a138a649c1150669189631286230049324614f8c8f80e209da646c383085a0f0a645c3a70752257a644c30706120092523c6d90dae164407b8a46990f0be417d8b01004a106c36b4c85960a13c436d86d705f20bec20d80249907031c2714c818fc611d263fc37b078531f622b857a98f70b2c0fa82d098f3042c2b94c7782fa164263ac2350b8a19f2639cb09100e2092638c111027531be0be86250c4609d413c8c6d81e600924b5c15f12d531ae14b876880a301441334c698bce00541f34c678b861a92632c39b188d13e627e84f90049318e50b86d698c3140459e4c5f84921a5a62ec7190db5316e02c8abf1347268c133487d8b7e21f239bc0570e6d29e61418a78974f1174273848486071c745d38501060514ee29d8537006527fe31a89fe86072e9c59e830315fd3166275852f0ae9112622487d9803a1f625ebc38b0c122f5a4b0c4b309ce117460744a989522582146c28d02520d2a62bc60b0cf531560c6859e98a7137c628cc250911313e2e68a2c989b157408085629897111c20486789893049c2af4c4788b6128c2414c4588ba13c4242481f8986207a621c5e30b2131061cf8486987f0a0c5fc4c3d8bae288a421c4c3108530ee2fd8c398d9e137261bc4ad12c1))) (q (ReplayFast.packedGroup 6 0x3b1475b8eed1dde00ca776c11d022a29da75bcec51d6e3bb42c589a91df207842fe85cd0bbe19b277cc25b0446076c0ab4ef3866600ca773cc710d493ade76283d307b60f5c1c385b31dda162c2e685e7073a178c2ef8ee71dde00cc75b811d1dde00cc08a84df1de60cdc76d8ef79da23bd65bb86c511993bce34e8eef0066043c08c832f033e055c0eb85f9004a1bd439686dd19120b4c0798889015a3af44ee8a191de623b454088689de7240c133885d00b2229a778c8cb117a316c42f4eef844e087c2fe4ee79dce3bbc4d8c9b10bf53bbe27080c30066288410f81570d3a1372776cec5061e3ba40198eeb844e17ea773cee71dd3047408a84e09dcf001c0198a2101a2087c271869d02ad3b965bb8ee09dc7039c0684ee197f6233276fc16f02ad3b761eb84849d8b0ff4762447588ea1a8a5afc913118e235c44c8b5f10c93b5e46488d91136245461f88669d8b3b14018802f1dae0cf276dc9e70db93b661eb83c709313b5e2a383c707a6199421f4ed591ea1a92647c297191d3b4e48186aa9da324dc56688f09d9f35b44914ecd853a39a2765c93911fe146c48c4ec19d8223da764c93311f6146c48a4ec7833e055a762c3fd1a9d245e47e851b122d3b0e36e86d705e21caa760c51b12213afe13a827b053601da75ec8331d771a8c45a4eb985f6009275bc535021e15ca75ac02507ee2e22759c2550bfa187459f8df99a9637e2758c2230675011e08980470125203e2db880f0b3d35ce2348d729d5f05f414a827c9d5b104c20c857a8bab092c2ea81ca99ab095466a4eab9a3e09ea4f5c489009e27aa754c4f11d4f188436b4ea587220f94751c40b07093a860b78de29d3f106417e4a5988ae29624e4c4b313913a7668f869e9d372dbc0064e99894e3a54038848508322c046448e9782f209f23dbc08900650c963db83249d2b01c460b4de59bca0d2a749c5cf0b552f161478bc49d230c3c1f24e8f97362aea51cc70114713a3600e881d0c2d27262e68e08860b272436d830513fd33c632e8cf09bef128c6fb4b67890e2d9c03a45658ace15942414e8b8a7a32f2744c23f038538ee3348e3a9d0f0efc00649b1887a04744d84e858cc200ca741c6990d2207f41264e818f121d5a507c3ff1c2d0f061e08032851b1714507828c83f3072c0e481f904a139fe33286fc9cfb07e412744f9896a13e42424e7b8cd219ac0194e79973611942504e77876a127a701c5351c05071e0a9814f038d2c5e12b800c842b107438b821506e20db407882a5004a07dc16682c9162e042c12e84eb01a5085620e81fd004a344c10a861b049d39d6151836d06de0914078802499933324351468f8d1e1a1c102497392e6137a739c45d14ee25ce26e80c712e539c62618a409cdf0d1450e826495d71c845754ac5894a2b1259dc2f9167535be27d8d6e98e3217414888a494eb15ec6388570947329d451c8d069cdb12dc2f48ade9a0f1b6468386d69cd705c42c9428d846a0a32734c16f04e9399e21e853f1ccb199c0194e63802e0f8a730c1dd0065397e3828bb09cbb1a740b9830704f52e4672e830706122e4272ec69d04f6395c23c89ff0db9396e0f082d09cb30b3c08a80d29caf1a74039827a9cab0bbc17680249ca7260436e4e518db61b5c17d89fe972300944ff8b909c9f1c047278a7505f22c02727c7011a652ab613a8aad04f5393622d88a89ae307bc6b84cd183d63342725c0d3004a045417c81d50591392621e80329c8f0b1470a4e4584fe09e447a4e438ca2194c0194e4180ca365a680c2cf059204546804e3f84ca09a42c280e108121d5a71ec5b702ce160c0f782649c770edc2d64e398b6e160271bc61b0bfd38d627984ef004938ce34e845f08c238c613c816f001938be14886aa81731d5c05c87629c5b07fc0c34e2b840209ea714c5490065389e0be8c770b26106c6a3446788ce0232712c203040209f2711c9670bf90aee17d82f9057600944c283f709c1388621b8e1f88c613944e684dd01d6374270ec03f0119386e19882c904421bf25a0c11d1681384e2d785a9044a0672706c009000e0e8c011818698af12cc2424aa19312241648289390d7e243a482c6bd0d8624320decd311c1e315c30286210c361b544b3862901d603d42808e1304aa383416788ad04f609fc2fa81e102b2060c67f8295053606c40de8aa1120a386c54789330d86242270dc90b0d8624da547c5bf151d241649088d5120a249457e8862954322b430d86210c0a2a842d5893c95431bd42878e1b0b06248446a8aa110c5386e4cc88391c331aa445a4e139c26228a70bc6010bf608840f14c579c261b6417b88a2846708cc62b4e15843e078a709c6c71c2334c44558e0f89ea13dc6448b3c9a6334c436b4e0d85ee2cf436d80f504ed382e38b8bae9c130e7c607858f0b262d9c20e8e0784020092702c43307021002701c3f7004a13b406184de9c0305c45c74dff84b600326fec66b0df937460898dd09beb04746fa4dfb8b9a16aa6fcc0c7059d37de1da84989b7317b46dc4df5822a137a6f9c1390af137c61f083e51bdf0054262465b8cb61bd26f6c32f15cd37ae1538b469bd302140064de797f6222a6f2c1231729378e0cb81c89bc312ac24c4ddf887228826eec5110ab9376e462816510e5376608c83349baf139426e80eb01a1375600f850c9ba7) (q (ReplayFast.packedGroup 6 0x22d463ccacd114d2df6740816882ab00cc5c6800c80d301a47a08ee502aa309c1fb86dd13ce0f5c1e986d716fa1cac29a8c7909bd2df60348f4102aa309c18783d7188a013c1fb86dd05a60f6c64485b30a92137c0858113184a2224059827f157322d44d1c9a30d49055655c81551e552ae60348f411dca0f5c55c86dd0736311436b8f111db63224079872b06161bb45b4c1f51c452ae67a0830f16fa1372540c1290ce5211e157884680d33b94129838700d211742358a6707460f4c187802100460f5c1ed85fb0c022d2470b8b69150214d47ac4a81805e3414235845d0d3a16cc6b085f10cda3c2c2a486f909c21cb40858113150201e403b829501652a06351883313ba02b477b8ab911de227c540886a9def0a5413c4d6188ba16cc32f8ef696d30344730843d09c101a6772806902aa35825a4c5fb044218024acc28b10b905564ac853309ba137c1eb83d3061e15cc0858f1080d33b941c385b316d205541e383d316922df42a480691c6a3d7e26680331ebb199c5ce406987ae0f1c1e98b4902aa15245be839b090a01a47adc0251c3200ca034c0690066199c770cf4f00192df653383a3061e00840118b7c82ab3b940aa8d61870e16cc5b4cf0f15723b820aacee516d2176c6e583db04a60e1c2d98d6109e6055471a4f27916e3c2c55cc6a31066201c55c4efd9066212c45b8ecf8d9a1b046e94ab99dfa1b0455c88c49c33199c0e985fc86cf032c00641558df21cb412286fd0cce3c2c34f81551c320034024804b0342047c1b381c302b23b3a785c8cb0d8224d2767cecf1ada3c7a0aac24502aa05b40a9820506be070a6b0c4df16d23b941eb8dcb07b6094c2428f110226042c74e86f9184a35843964b699dca094c1c385f1078e3d6c7858b6916493c2e2d98f271e152da65a58cf30a921bb46db8b690bf93c2e7858ee117f620cc6e988c51e02201c2c34f5b9696299c1d1830f004618046138e611c2d3d662708573021603427abc66b033216c2772cee51e821efc7954ee5870e16cc772845d061e17ec3278ef696fb138c5be80071c2d3d5624e803f807e00327a7ce610bf91a5e0eb860083e307c434b4f4d8186032c7a74ee59e9a3b927a9c1d300653d267a480249e9f3d3c0124f5189ba3d142714f4d9e9a0f1c1e98b490c9e299c71a8f510a9213345ce80329ea3094c66d4f4f97ca00327a6c3d704a6193c37b869f16f217f41878155090a010c0064f4b9dfe12127a4c06900193d1e0b288709e8b045c7624f43928e22227a0c4f114cd2b2e121869692b3139c5334253959625641294e49843e0864102495986fa11a43008eef12b20b14272811d1c91264619889909e7f07643004f3d8d7a22da79dc92512662ae449c42539596094c22e8eeb92fa1a7a5a4c5470cca2d224d8c0cf00191bce0ec864f0bf9094e4d88acb14ce17342ef82530de5351677781d90bfa18041fe866c8de71bcc23584d115b7353c00646f39dde3ce437983fd0c020b1427246f39dde19b46a242c1823200ca15cc98505f2301a129c9b114ce177c2f3858b15961064198832b04a60b04276802503b20ae456d860085830cc419582530de63bac16084d11a9e2622775c9850576076410242c186660cc428680c71bb10ae616082b904092b2e775858b18862b2a79cc4cd0bf610f43364acb95963bac76ac39f070e16cc7844acb9dd6162c4d886f318862b2a379c4cd0de617ea565ceeb136210641c385b319022b2c27684e709d600941eb83db0bce3b5423584d11e6f18040eb800c9dab3a7476a8119021e0cbc15580b3050f22dc1438f2f8d823cc276aceef1da93c5e13a827d04b201da565c9b119023bac1cf8aca9dab1a7c70ccad71bb132062348c8095973bac777858b136210642d983d707b6179c2ef8f171c3213442fd86651bda2b2a70cceef08322b2c1978f1b0a1a03ac6ecc4e507fa00ca565c317070e0aac19a8dd9021e02cc7918e190f7a2b2c45e887711d623445dd888e95973c8c70c87bd1dae2b2c76a88cb1e5e220a78bce9d0d3a134479985fb0c02143401286ef03ea2712640c00907fe3c5a52fc71714bd21a648d88f11142237c64e886c85bb13b401242879196227416e88ed110621a444e8059050e320279acacd11dd3cce07a80f704f53abe17e8eae9e133c245fd8f31959a22f2797c8db17762272796c15700193c6e3828a5e851b0a441464df38e2237ca775c9b11e361334775811d067a04744c84f2b97f6228a78dc9b11e563c6a5b2cb6500193cae2788f299e4222da793cb651d353c96026800c9e47240c5b588da9e431b044514f1f8d82231270cca111c313c7617e82769e37299c234830f00123c5e78b84e49e3323bc56689349e2f03ac08a80d09d6f3c340064d458bfa0b0434f49b193623bbc78c8eb71e2e04747868d44936326c47768f191e2e3bbc7868eb7072600324d8cf19061e26c427082c50c013c667778eb71e2e04745c380329e2f3bbc75b8d731e2b3c540068b5988d62d640194f15822a3c4e006846b09bd3c4622e84df1d8a3b72787c9370d7a24d2786c033086a358e2358d62955f09645574f0b8d463c2646586c5126d3c1e36289389e0b2fec4674f0380620cd2780cddb11153bfe035800c9dfb1b044644efb853609da4a3c94711693be62a3898909b93b160208ee28623008401183109d6f) (ReplayFast.packedGroup 6 0x9740678f31133613946a28eef07ee0ff40128d6100653de6024800d1eef0ffc1c285fb087627b27bace3509113dce1d883849e63033c4cd8c7b0596139471a82dd01ee103c2864f2f80921652772c57707ba15d26b0c1191ac1375612a89890d3d358607a804c85bb13a416e4329865200ca5bcc3fd0ca217ea4bdc4e7090525d663d8e348997008c6ea43d398be0092024c0e50bae0122129c4690066033427240e58996094c1e9804912ea0392024c0491ac10a6656688e881cb012414c830f01ca10641d1846909960f4c27284f7001225ec068802f13da012414c830f01ca10641d183d3130a25c40fa8f7692f7012414c830f01ca0f4c79f898487a7039420c804905320e8c23484cb04a625ec1e980691b9525ee02483870b6625ec79843d381ca10640248299074611a42658dcb09da0c3c272800907ae0f4c4bd80d1005e042c2bc8b7913d925ee072841900920a6418783a308d2132c6e584ed12f50a66772839505312c1e58388b89e333cbc78c4ee58996039420c82531dca009406380f705961a7412d825d09ca3db61ff800c9dcb039412983950a8125ee79f80248a8325ec79f40498726039412980490a8238d4300897b89a625ea2a0c1d91c69132e26580e5099a3dcc77285430a82175c4f64f399caa0b32772c0e51e7215242a384cd1dc93ce67b984cb01ca3db42a985d71e713db607284cd16923ada4bdcf6d12f631ea7b9c5e909953c26091895c8997132c07284cd070e16cc4b88b8f169200cc2a48f731eea0e1c7844f7796f21b627bac54903b22614768ced10d7a3c627b9c39309953db612d81d505a1132e072804912fa132c34f4eb78a62374a670c88f02ca21da072c0e506fa32c62348c2719c23b925f1c70715e103965f1804904a6039475b8253009203947b98cb104a601240728f6d1ee7353c26c8e5a9647096c5914f6d89b225ec16542bf857e136472d897b05a207640ef802501e600347b68f0c9ee327b426c8f6f92fa0b2a75bc2bf081a136472d82bf09b225ec1688eb703b2046c006802501e6013275bc2bf09b20b440ef8eb6857f0afc2714e5b84b6396a7b6c11b00993dae2a4825d019e333478640e597c6012412984dd09be25cc1fe81d91ed60764066899b057a07fc0724f6b92fa0b22565c65d0e1e2b2a7b4c033019a0b4279ac2f90db93bc612e869e9ba714d40194d6392f61a7a658cd630019310e21c843d0b612f8e235800d0092094c6a7869d09b6396a054c27b015209d25ddccab00652c26066853509c12b5e02784749437193c75a49ed8bf62d2433649d99ac62b6a4adc4e1057f0afc30045538062154a412c45d1d3509e6459887117762292024cf2b009220942eb8278904b012437f8b050dae1b645338985062307fc621427984a601244ec829904a6012413c89ed104a0e1c2d985ef12b62334188892292b701242f7825304f20a644f688250d82231478088c71192374c44588bb140e256c67b487f923a21fc46b8841113127b63838cdb0dee15242a389ec904b22dc2f7845d070e1b042d988c510e623246e988bb0b02201c4128b090c761bdc3578b6f109200324ecc70b1de109e61298049070e16cc14c8a6707460c3c2f485ef04f227644628f010fc222f24ecc9d90d8223ba4ecc6c11246221444f81650fc10c4644288dd113e05944ec884084f3008456b80230d3e11ac13c8183029a180214cc5e3009109e6011802118f20c44385829914361bdc13c8af5014e2f8c1b94c7984f609d414f807695af1a742718c2715ad01a63848cb08093012403483870b6622d42788c7888ef277423b88a680d301a41cf8f34962f096458b4f35870e16cc798cf0b1e621b0479a4ed5801a11ac74e404980d2012476a4da185fa36827b3c6c5119127de23189f69ecb046c7b24917922e24da7b2c11309c13d8e33180329ec31b144514f2d8a6a138408585769ba301bc2424ce187fa338211dc1d30476081266fc04b0d3d2e3e1fe8cde8b17230c28d88be81cb17f45c08f2c8093162c03480e50dba0b4c36b89651ba21524376869f1e9e17ec2fe840d03ea3224012800d01e603bc02483d707b60e7c5c74dd18b16259403480e50dba0b4c26f84dd01d210346e8802519123864019810b07ae0f6c1cf8b2d171f222405688a7116a316c42e458b9ec201a42c5825319ba2e3c2fd84d50df92e3e5c780329ec301a423582530a92003437e8b25005a1a747b042878cfa07a433c40e584a603942a48b25050e1a7423586fd001a00b40348f618b16179c1ce8ec70bf2075c2708f5b81860092143c0e50a92137c06580c300d2044c0858e9d073e0e1c2d9807907ae0f6c2f380ad050d3d6601980c51def38640124ef18df23bdc37b40e580d20e7c0724b17962e0aaa072c0690b16094c77885331eb211ac37e8b8f01ca138421b803281cb034407283d707a615ca7accef10a66137c1eb83d30ae6039456b869e9de3094c7788cdd0066199c7a78988971f1a745c7898881db03cc0764f419e9e308c7ad4ef180d225941ce83db07ae177c1c385b30d3e3bc43968f410dda3d3c0068043006609640248e19004a3d64790893511de227c435805908e93d6609980ac9e8325941298e650df93bc612986f71de23bde33389929de325941298e650df53b965a480329d033bc4445406980d211746b0c3870b66)))) (q (q (ReplayFast.packedGroup 6 0x2d459484af008d08ee7078301130a1b3c0bc824504753ade6b580531f8235ac7e38eb71e5506de6b980210a160c2413a827b036e019c073800d09c217dc0ab4eb789d600842858309003e09540638b3b1bf23c3410f8eb69f8f13ac4b380490dba13ac6988c890da23f1622987cc9f8701b44b34fc18e56383e7078d309f7f20046094e9f9c4a38d274acb230019323e74a8c8f0726347a647ce951f723a7c6474e89832a3a2258ecb1d1a3d3ef6362885e9f771af447f46df8e361b7c1ba8133142d3ee625c8d5c9dc718747714edd8306053476e4e3f8ea61cd43af87d7024638fa029c05311713ede59f8d669f6b096c1674fb3843e0b2a54bc4dd152e13827d8c4f1181509ae13588329f5f2cfc3298b9c864f395419383709f5b0a540bc81c29f5726142668f3e9f532e5c0064fa785aa0a141a244ef972e1174277800d0c3e2cfc1ff8e3519053e9672a831c85e7187c1794e7383b239ca7d1c45d09053e8666c81929f3b3e740064d6796f2359a507c00b141d3e7e12b816f1d7d3e762358f769f3700346b3c0330ca63d3a11dc16d04760a546b34f998d82230a0b6c16d03ae08127cbc2a102720dd27cac3ff10013cc636088c692db09644b640538bda014a771c3f71a9d3b766fc83f70c0137e612a8df9004939ce1028d4102da0032179c2f3048e07640bc820499c307645f2897119c113be5cb84ee9b0f118c067825d1e62280416885451b03077c0194b9784b62e5a6b2c25d1e61191e32383a90b39112e225855c80a7014c45a4329864e0ca2670cd410019304e71a8e7297870ffc7b9405380a607a479e84f10c36012436e8cc501e6009417c8f2a950f222c67588728e6f38d422e8f7500e63b722c2c011035913be7b685fa83d318741fb8455073613bc20f415b94ee35cc7c68cc51e9a3b8a032c0650019014e458805305723cf4457861b00923e542d98a8702b621dc43d86a3106627743628ba110e6161443781e914ca21d20f4c6a310761ffc4198a19100e1b2c3378c49050a38f43ad881b0c2a38e42c18bf512d5056e543861b00923e54365866f0b661b140ad88bd0b0a223c67081e919d60a3c6c08833100e28641328bc118260b84341c409179d161630d8c890a1609540de89850d0607647cc8e3682b722b430d866f0d4620cc41c883b100e277450c88130ffe2e840ad87370b0a157432387f58846167239bc6cb0cde142c5e18903111a38f40b2873719d516164c284730abe15740f28d6482b71a8c41c88131f2e20cc4ee8ba110761ffc3a186cb051e161462487f50dca0c846c3859d02b6108c2ae4f9989a60b3a7cac61b07ee115427a841e97871c6c5e14f9187ee3ae622a841e9b0f142c4444b3b863a2cec75c450b99121b720adc75f0e960a3c4c2855f0a1607941a18011180a056c0d64be18d1a0f8a4b6c04104f51fd641888510d8a20f43a386eb0fea191c5f043d3967e0f4a374c6bd11dd16866a58255063b0b2c16480c71f29014e7c88f3d116221c42d9831d00a61a9218ec28f14ca2292029c053114d07a653288d082c720ec3ff8833100e04a46c38563080a38e2029c5b31072204c7cb8833100e1d0c4ee8a870c3619bc2d08019003616e40b181e9182606b41c4831d1f32147c290896d0ebe1d2c008805308e50c7641988070b7220e4409883d0e8e1d0c4ee86cb0b0a35c4374831d1129168654385a09f332994469431d862e0c74461825514662cec4c24e3f8896158a2d0c5b3115a20e44098f971066277428d851f0a4238fc2d087629f2f063c324859e8feb20f43a38833100e1fd27cac1d900493e4e4b8800c9f230ae44574aa7930a25ca543c4eb150d1f361fb841e8b431f342d0497b88ba12cc4bd40e58b660e1c55380e497c31cd41748be112b93e3e0f98d988feb35c42dc46e9851e148428f86e9063e315471f87630b72058c0f481ef0e9e06b43fa80109c7f148460245a1800606341d585a08c230e2c308858094b3049c2b148198e4a04e452c47378512185440d875b00b609a22c2c16505121a9441988070b0a33ac204883910261d0c109883d0e8e286439b864710320c846b8861510362f7c3ad481985121d7c40c8e3d0c291cde0b282890d4a20cc4038585071220e44098a1919d631545e08e3f0e6e09a27c1ccc509723092697c4e71a5d3c161d8800c85733e0c6b5862105723c127c6c06b19893e267c48f8c9f073e0c7b04f8d82fe261460e4f8b991616727c4c1ff0c4205dc64483f71c2d3e1e4c286dc9f0b1b144454f7f84fe3dfc1494bc5916621c45e288a49f0735ac31082b89f0312e44a74f7f80da09f24a7c45d129d3df625083cf09353dee36088b69ef30ffc76a4f7588ba01cc7ba4f77818a137a564c463159200327b8c58901c937fe6a08dfe9e1b25cc270869d0bee0b3a6b5cf3d11712b6e03682ae93b338d453b465b9e1a266a15fc5470cb50ae602482bf0b2a2e3c15c8d6b15b615044c28c1d05f600941fb89d88a8307fc6a28541183935ae2f086831ac31fc42fe42b985721b5a6a0c25d1ad52e3e519817f13092b6e2348f76857f177c56d8b8f057e3bbc6a042bf971e27b41ff84d5099a0fdc15f8f7095b7177c6b0846908d62b6c1fe84db1312078472d85fd1dde19b26b0c0490bbe16547bb8d6115b63de41fb83fd03c205d42fe8973004a19b47778d129ac3) (q (ReplayFast.packedGroup 6 0x9ea033c0510c9e019c38786111ace17b42bf4611865e152437d457f80a21d6403380490f463e4417e86110afe005c6c7801f141e193c2fe8e150d1915fe00f829700da04cc4fa421388d220fa033c5ed00cd04b64b688fe80cf014432785fd0cb6184400f8a0f1b3204b4033800704ae0abc57a4067801a0964033412d8c22007c028864f0bfa366432d8a0f00421e8c3ac8b170cde16cc0368ba504ae359c2a4812d1e9a03e426f82d308c6391466d8317114e22dc3528833109625b441e874710761ffc41887b51072204c3a189dd100e3c6478f86cd0afe184c1094ba580da308c4c4800d09be09642878543009a01ec35188b710621ed4249896d8d8222fa033c067108d1a360288cdb0dee2c6c5bf868d143d1846028864f00921e8c7c8802517ca2de42fe85fb1c3207d40f983ff001a11ac4b680330a92137a109cf311e3e3e6445284290c221b0465c8e3f042621ca32dc7a300a2193c12a8ba50042007c06385a11bf2333419985fb03c2196c7b64ba58f460124028864f1f2200945b6cd4b19c11e8e3ac8051162e193c3d184cb0e1e2db42fe85fb099a1bec5d28e1493eb1c3c4fa827d06de060c5d2c32f1acd2db619586fb099e258a58bc7011c1d287e26283e28f4717b43ac80510f46132c507864f143e03d407b8b6d0bfa366458b827a9487018c0064a1f8996286a3d1c5ed0eb2132c76e825500a23ccc50d478d8de2391c272475980a2193c299870d0de908de0378d9681771a8c4198839107a2a4440388291026057c0b38e3900a60e2c1c48735003a1e343d187cb0eb2082c11b867b0cfe18fc5ca80bb007a02041d58d8c8417204c41486410b3e082c33d412b8256124a4f6c6410ce231344ae43db83b231647c942b980ae25aa028c8b905720144457423b92ce13dc072c9830db5014e2c1896b0b01014645a88b10b660ae402985f11ad608ec50f89ed0c0a068c4b380d707b60144544863d106620e45d288071052204c2c18e390cf6312c514815f02ce082c3ad8d5280a338bc02982b90be2068c6b5823b143e27b4302896701ae0f6c2d98a4310ce2afc419880701ca38e4028845d198a311c61280f314ee325427185570bee328c7b340518c0a219c5488167157e20cc50c828b12ce035c36588eb1ece0e2c4b582b113061d6c02886db0f661cac19f82e69c5f014c15c85f1034635ac11d8a1f13da18144b380d707b616cc2ac8e2f15122e9631e88331072201c41488130b0638e433c87b902ce10145d24e2f8b66219c14586a51066201c4ee80e50b0638e44bd88eb131e25aa1edc5b31136302442d83db112a1a8c54888331072201c41488130cf62f6451481e71b162df21edc5b30ab239cc44784b312f60c0c1ed888d1f8e38ba739c6a3152220cc41c88071052204c71c867b0cf21ee41c581e7174b108c22449ed8092014c7398ba507ee27b43e64ba580a635ac11d8a1f009239cc76d8ba51f8a3e125d2cf8512f61b74169898117493e1639586d69ce7287c11d8d6b0572014c2f885b309e213d44c286a3106627747c289e7114e39cc362888b0e62217a739c1d912e239ca7c2c4eb0d4620f43a3883309e21cac5228fbd1f0a3f3c47288d1185222f27e7c9dd0e613f366e68459086217ea739c2451ce53f2e62c800c9d03222c145885e98b307646a04ba58d8a3a02589cc71101d291627a89810db1287e45a88b11f9a0ae402985f11ad6291462c82a1002a08ec2d98a1f07ba12e41eb84af0d4620e44148813145206245898605174a279c27a87cc974b16cc35188311072204c5148189106620ec3ff87b5174a1b72589c63d16262a425d2c2a1067e02544c281e50c5209140b681c3165625c445488a713ba2e9428d8c0108e6157c06e812a974b00346a086c51185287e0298d6b148a287c4f38ba509ea0fdc024841f13db11344f64a1f9f9a0ae402985f1002a287c3028fca943f287c36e8d6a943f3f3415c80530be235ac5228c590542005411d85b309ea261431482450d4620cc41c8807102628a450f81891b9a11640e18431165617fa7e6c05311653f06043800c98b30a8400a84eb0e3a04e425f8ee518b214d46af4f0d8972120a522ca4511693ade27a86d6948b35ac7868a4513063d826cbc45d1b2d29160298eb70e56291436b8d6a9d6f3f047868d6b1f9a18144c18eb69f9b3c345228d6b00923f144c08f609f833c34522823b1ad6014c2d988d911360a143528833100e03947e0872b1f9a1b5a7e0cfc11f9b260c7b34fc19f8a26047b34f0d948a35ac0298f0d0e561b6a786ca45047635ac15c80530be23f0461086dd0c0a3c3475bceb70572014c25f85f1002a3f2e2d98fc70d453f260378ba69f8f18f42d988331072201c41488130cf2110450f4f0d826a007c25f80150b66031c786852f0a6a1b6c2b48d5f04fe1a944198839100e204c4588a1f8b6618f40728a1e9f8316cc46c889b050a1a9441989dd18423d9c09a80c701f2013c037847311d529166b58985148a0be47b04f1791ae0a1444c4a4580a635ac275872b14893ade36288c6847722d46b58eb706020ae402985f1052a16cc11d8f170dba1814548815904ea1a74180827504fa095c18086dd0c4e259c314883700ce3db47a84837818e20dc6fc4f17852a0c04278898509ee05e478b423b852a0c0400a823b0dba259c036813301f2) (ReplayFast.packedGroup 6 0x14402f86670cca18ec0338f290b66012c34e846908ba118c23581850072228c01980fb001a05140b781b712ce3afc024850b05a60c1c68583f70f9a1384300844107be02dc0e78bfd038609fc35188310f6a20e4409882910661e144ee82b7114e22cc33e8287041a22a445888af0852301201cc5b300a23ca402f86650cce012c22e8463030a1a8c419846b08d2019c0d186cb098e07047a18033001a00e436e8ba512cd00e60a280fb0c76131c16988a50d4620f43a38149056a00e406c834683831b8464a418588d611a44c284d10c523cda025c05100be18ec0d18f290d961b842d984c7030a137c6b984dd016e0fdc2f9869f00921b74285804b05a6342407d8acb001a3d0c0a286a51066070464a8f43114a052644486a51066286441e87471072204c3c2880713460524453831900ae22c47c588a883833e0c7d1418580be3ca44c28629030a16cc35188391026012431d85b31d3a084c1d2859d1161061679484f100a21b2c37085b3098e1a8c41989dd192a3d0c4538889131e08e20b5c83313ba05a64538889017f1cc442e405f9e52014402f80bb8e0a2eba02fc0511e52061403385b303821a74234846b0dea1bf4104805f0172259c006816f036d02e628583f70bf5017e0d18f4304121a8c419831708c61b2c37084c7192a017c30289670da202ea02fc4c70dc21b2c3518833192a1e1418b86dd0bfa3bbc15982d315ee073c0fa8e1501f60adc012814501ae229401cc6a31066286441e874710621ed441c881313ba32c41a28cd10072225c44c889b111e22440b4822f174210a405c40398d4620f43a38cd1134600e405f877f0f021dbc3c4873b02d6017c47482b9053102ee06b86e1098e074446c88d511ae234446980bb11190746351883301ae20f43a3878513ba201c235846909b6225c44d888f001a2a3c5d0814519a21d5c3c481d089b70b541a389a30242013c07c80b709b6372415b42b38dba17f45a78e6103ea078a104c98509a220020e0c1c11569074644b81690b0507060288f29030a019c0d181d10412070426f8d7312ca13741fb850b12ce17dc06180c5001a00cc0ca8a1a8383383c028898509ea1b3c369817900922f94159802f08b2355c109800d04b209ec13a80630382287a159ce1915e200ca104ced917862dbc56441d1907a1d1c41987851432201c0288f29030a1b2c37085b3098e32547a181d118760ff41fb83ff0f36137c10480c318bd082644480b70412229c15982db1346015c45780530c0a3d02104c8a502930b547d3814904120ada3cdcf43130a1b3c5f2800d006a08e644488331432229453f88a717be2b344b588ae83a32c0c4c284f716d22cf202fc05f159a0e2c457405f91ce23940b1805e829332c44448cd11f4e0b541a389a3056e03740a481d10f3e1e743cd875b0f121e840b582390c1216041c588a6996329fc4444c959432277440388c5118e22f444588bb0d920a145d08e3d17be1cea0c2c45d09e2137c0c28d7309ba030c1fb8c5f92ce3d3262cc02f1e0531363888d24969f19945a74c2385ba380c26e4ba58be6030c2704b6d8876388258bc4c51cc52bc61fe880095cf05ec5ee4adb821e04640594acb88c6137c0898f7c950f0a540b7827c9437095c76f49f5852a3c724cbc3f7132d27ae122836a92eb0cbc019496d8042107454b483f866600343d1c46b1ac9019e2ef80668eb3042c019473794ee331408a8ec48de717f468285948d1f26143198d3489df264c32e833109de3dac12e84ce8d1b0ff47df4687843e38dc2668c0a83a7186c0e940b98f1202e2033c0671169133e26789748c27118c2a1857f057e336c32e80330a8604647be461185aa0a144f5413d85420dca033c051027a1a1c0338af10c9e264c37a43d386623ea2033c13d0c36181403385ed04933dec54388c4830b3c441b8413d80a2193c09e870f0c22061422e8049049225940198acb07ba120a1b8c45d09be3b14244424980a21c3c124864f0c2213cc71a83d308a23d7c3088ae70df504f60c283711f6204f21b8c0510e0204f6033813d0bda0dc209ec18508ba014409e8e3512e63dac32d89650a923e6a0c2c5ed03090926010824883a7074c309465b87fe32c20f8c46b1de1061602881850c9e1c3c308868c830b019c028818503e2184e4c287be86e322dc3608f011116369c45d41f19e52019c0c280511436031c028861303e215242a3864f06e1184e6b383331cb50dc66c085fc83e3014466d89a907fa2624272418580a206140e9c01f0c9e388c0fa8a8a830b014409e864f17ca061418681d3057e1bd437b85491c9200ca0e9c05103e2132c09e830d0c9e2f940c2868f03a6264c6b98f1519b507c6327870d08ae07c209ec6f300a1019e033813d167e187c39b413d8bda04f217ac01f1ee909260118a1a827b012403380510c9e07a44bd8f810c26007c17a870f0c220bf41248c5f027a114457383708c271cdc01242f580a2019c02481e90c9e2db432d82f50dea0afc309465b83d21174327848912ca3e340ad8f510a920ffc7cd42f580a2193c5f2804905ea337466d86138a923d7a17acf8100a21bc4640800d055e2122033c05100ce187417a865b0c251a3637b82bf15cd196e19585a085eb17b4028806705ea184e58b8f288aff150c37a42f58c3a187c59f825505ea37e46cc8d4715b6))) (q (q (ReplayFast.packedGroup 6 0x22ca639cc731551390647886a1104638fe37f823b8476291271bc7df0e613886117867a948b291436b48f1947e1a8441188f1113e1af470f88a091e328fc71088f11e7a24e2717c0331c530ccc7094e21947e1a844118e1f9b9238564d48e13199b00cc1e9c3d304ba033c666483f805a15246f5883e8eff130c2f7877e9c2700b42a480cd0f46396c0068deb87fe094a1e9c66703be0f4c1ff86029b93151c66e83fd0cca26d44c48ef909ca132c14c8dc3858a17fa6d3ce5b0019326e2da87ed07521ff441388571a36192429482338ebe08cc3a948f18d7a24b447888df124a24cc17186070b6a1b3442788090fbe3cec64d8a069b33132c14c4a3f8d42208c51f868f8e261a3c699431584ba2d0463d8315009928fe45b8a3f0471363e0a48264947f1a8441182bf97c61c1c15f8e29147d36367058d6a8dd31ba44784d39911234e43cd85331ad534e638a8e0e99e318847c48a971ee21652606c98509bd07260e681c9042e06825f3c4cd130a1b3c7ae4823904622d2593c5bd1109208e451882317f63dec37f8b26965f0a745974b279c1e2222411c36711691e1606280f886cf34e43c2853306ce34e43c285330a6214d459388bf119e00cc4118e0b1875208e10388cf117a098445d8c3b09d61c5436b86db04060c2c06b80ef0c0a1c5446784bd17ce15ec46484410c7a188446285b50cf2209c4118809102221442c08d0d0c8e14a46064b279a721e142998b271c161c5427586d70e2a12f430286c511be18844928bd7110e31f62f786b297cf12f463e4b279a721e142998b26956318845ff8d050bf91e1669c878511462ac47058b278d823c1a558c5490a8e1c2c019886b865a370a42cc7070cba1bda3c2c8a30f0a2fea088c4c3002a17bc5cc85570236044459347859a7221ac79085470a9221644528785116e1bfc5f84785916e1bfc45986bb006621c4558878490b321644534ab1862e370a42cc8a510b22172435c8a317f634e479088a715be1c1c2a4854710d600cc32e86878d0e33c2435c91911ba21ac01982d517ce19745584a8f8e2617745474adf8bd2130c56f4d81931e014a6b2c41708b1355e122817b17dd354e25f81310ae935261ce80249a731e6c45a4d259742343461587349a1b182c0b385828f0b0b543c24ca585023292685c0cb1a1933a60038d0a8dab0a3c36a4215842a2cc2535c6291e7d289e14d8ce88aff3aa4535454d8cbe15fc6798a270dea15346924d358cbe1c2437a85330a7a1bdc08e8d25944216c4019821f0c063bbc2088e048f0b0a043c24837906e00925f3c28317cd34365a78f589a17392c06a49d79f72222236ac5c113ad082e2da820a842b1b5410a4d099efe23d2674c45b1d3133860058e1299b7150c70f4b1d8d3a2c7266bc4b51f9108de2798236997b007c7d74c8f88b6323a1e9c66707a5313629f8c4c996309147d64c81990235ca4c8c11d1321325612b8ecc98df11847204c5f8a6632f261fc4f11f4530ee3708ef486fb0df46864c05840634e25fcc7350ea625740c8872e97df0a846dd4bc398960e3a000c60b0002253441e874710761ffc41887b5107220a441989dd182214744f68c05063208bc5d7c67d0ab60d2a5d2c4450ab92de602d8bf696071474573c1230abd064632081910b3d2b2e3208cd70b3d2b2631f895c8c930c7c32486ea956b18645bc4a978c423e242c84a1f874a33a23cdcf2b1e521bfc7078f2900721bfc35986b504fe2b8437c8227062e382c19a81150f3613ac26188a3143e2292547c1b70c56291a50fc8a7111222b45fc885c9437223c0be81cd039208fc0d0488f82ee352243dc17d18dd21de2618dea90b30b5402c828317ed1ab65a486ac9003316437e47a1829e16423cfc2a7103d1e7638486b28f13246435e891a8eff0a9c35c476f88c63a72356cd050c01136e76588dd193a21aa268c8c70d8224aa15ac41d082a1a6a01cc0391e520ad422e8b0509e21ab42428a770906039c4b38048856b3ca401c8f2b056a134437f8ea689a300e415a8f2b1e521bfc6038f7109b50ad601c8f291e561bfc3b782b509d62a3467c820309a20c2c074879a856b00e42f7876f1e5200e47958ae10dfe1be411383170efe0ad419a811511661e6c27b8b3d05a61e2444484c3114622945b5878510ee21ec61f88588f133ca401c8f2b056a1bfc37c8ae1044e0cd408a87890f371bfc57086d70be613823c4c0391e523cac37f86b704fe1dbc3bf82b50df20c5c27b8b3d05a6222445988a510e21e1611a88af02ca39ba3c0ced711d50ad615a8f2a8eff3ca40e98f2a8edf3cac79480390eb31bfc70744db930a07fc5ee44d1951a13ac5f789e71356105c7968a9686cf2fec46342b98f9a142a15bc2011c4a09d40218076856b073c01c42b38446068214cc41d0c7108e635e88b8839f1c2c37c81cf0de908360a5800c83a304a404d41cf8cca37b20e0c45d09e22c0a0dbc6351d6d06164c284d10c521a5a0bacd7306ce137a0a4c05b057100e601c88b481b318dc0ba859480bf307426f81ff01d2009201ccf2900ce00e42f880511e3618847b8859502b23e242d98ed3114622944198a19196100e6794805100723dc43108ae71e3616544c28a0f02fa05c460e830b01d23c4a01ccf2900a200e438184eb1dca32f433286670eb21384025c5f319f100e679480510176) (ReplayFast.packedGroup 6 0xe743118a710f990266034872900262cbc04c8b5d0f462c8c00683b3072a084a04cc7a30c2635cc019879f001901a600985cb06ce062c11d862117fe01a436987f1013218021b3c61700d3188460e858f073a2602009c01306ce14cc3cd80690e121bd43bfc66513510d9e00983670a5e1e6c231852f1bc236bc1d88d6286cf004c350877f06ce34e22dec5bd15311e966ff86908f3f096c7008b968f33097451847958402061a3c6c1d90c4a18023bfc0131ad61dee38a823a8eeb0b744b947678b2608042c746138aee03343d18da68aef00b40178dea833f1c542758a8d148a36c417d8981082e26ac2bb85711612130409d40138026171c0cf87070c2627ea0dbc32b0df1067e0cf80130b8e150c3cd8e3f1b92004c2e385430f3638fc70a419f8026171c2a1879b08c606dc6d783d3033e118c34f8cdd058628023acc02f107d1d4650389248e9b06840e54739883a163a10ac717042a36c2348cfb3059d093634d869104360932339c00d011a2c82329c3e907ce104c22c45c78b8e3caa328c8c311ca234c430889505aa29e2258c2a7096118be44488a5115a339c42e461789ee26144ff8b448b8f08e42e343db84060f6a2e3c013116e171c11d460d895a31f22e3c4630d3e0afe231825b04ba00341ff82bf12ce1b3c64142bf8cb63eac163429981323cfa009c0130d42208c15f829882c339d410a401382c2004c35088231c16387c14ccd8d002505860098a5f0d42208c0b0823905311646152881e8533004c52f88b6833f20fc01940138d42208c009819f0b2209540f082991d66194401980cd059e3b8c6a5434980c6021402642998ca6077c759419f833e004c350882306921d6470f427185ee3f2c4c28a330c4e20da0cfc3490d42208c00982550b22001c0f085c70e5209c40ab8299033e088c112862e85331a844118255053a1aec57a42718d42208c00983490b22171c39481e102b205bc0b98edd1bf2181414c8411136a2dec27080cd199e2c8c16982710d6a16cc45b86cd109e202435e85831249171e0f0800704aa0bdc58f8c95059e031c4b38c791a8a3b722c8c6a1104637540094541932e00921edc639053226b21a4c3490d42208c009818b02c10d2600986a11046062c6b542e38bca0a74713418b8c422e3c2ca80490b21004e00988a88133134c1664013916222b4350882307b602640c586a110460f6c00980990c76229c2a088b705c60d242cdc5470a9233321a4c9af11650b8e444859b0fbe11c43f1898f070e166c3f587df0c7e19041718493092a14746458169028a178c3cf818085c70b8c3b28123160604143fd880310961d1c1a48cf68b3718fc32087fd109e2c0c67b86710c1e183454185628a8308e4350882307b6026445b401387b61a8441180130132062e46e86bd11be05860a389a90a8e199457883fd0dea26d430189890f19051e1e9876681332a3c31081b70bc62ffc2c78395073a15044c08f86802722b4350882307b602640db80130e72209c0a3886f100a16f43f78a98828f1a8441183db013206dc0098739104e1ff43de88a7028e05843f188710b7a062a0b0cb271261051e3508823028e2c0c3f1887102c2062e4438adf116505863f182e30b3635dc140823516f22fdc33e834d00ae156c5ca87350ea61fb4565874d074e2054008872f0f32062a0a3c1b7116d02664448d6b00261ce445383db0132203205fc6dd05a619ca04cc0990b7a21c204cc6cb10ae209c3fe80991552026e64e885c813315f404a887111720a0454c82350a3614a43248d1b0cfa28d4222802b0ebe206c30b8bc10f4a0582009c889114e0f6c350882300261e7c3ba4013817e1ce43fe87bd114e0f6c3bf885d02520a0c02c81a30afa1a8439887db0fca1ed43bd8af90132026c009874b0ea21d7c40b85c7045e0d2c18f88b8817f229c3bf81a310ba01641418129017e1f6c3f282ff0ef61eb452c8ce7013601f4009874b0e5e167c0a389e88eeb06dc42e87e3116d1ce6452888911e21ce42de8abd10e11ce645688a711e20f6c55e8e370e7105863a58753002205840d64739902221c462a823505021fac3ef87950afa11c44c78a59105a1cbc39c81230e961dd40088083035633ec5e34abd9c8a229a554c51b117120b639787c3000a2f0c2238abd105929661d3859c947f1f7c0b448f1914e23c41ed49318b6624c438386b515be0aa2478c7df08e20e1c2ee88b2910f0afc43345dd8bba30c2406ca8f1165201615f889a8ecf33743b347ef8c0a0f4c5a78e2e8ecf384c01941b78dfe301c0db89808b3718342238679161a33da1edc889115e0f6c4524125824a157a1a1c857104e1ff41a1856087b722a41ed88b086871bac1a1867c87b722b451f88a71c8223c435088231c8e0f6c28d863d146a326c4388281046a33d21edc6cb0562131c4438281046a33d43de88270b36146428e83db0c821d9c4ae475d94b21cd21edc235050216d4639867d0c0a156c1a6834b05a60c5c36e8b2307b626122cdc281046a33d43fe81650b6a28d43ae86410c7e166c55487ef1a1a19c439a8f090ac1166e402880d0f6a1e64248859b034d1d7651a8281046a33d441385b518e62f64305875d0ea533d60b285b510121f7c3ca87a719ea34940d680591b09391e4538a3f1c82391445c851b0c7a28d464d4e458efe38dc42e4a3f947e)) (q (ReplayFast.packedGroup 6 0x24aa0abc15709e23ca441b815702b613c40da4737805e0ff46eb41b58cb238ba0adc4f1028e199c3cf86fc82af20dc0a3845d12ca35cc26e84df07ee37344018fb905ea3e34623802510de34fc39b800d164a095c0b981d700720f0c5ee8ec702ae36841f28189036a351c0ad863b115e22d458988b090df00b41e980d0900720dc40148698042007c515863907fe3b82430c5e71cd520de2cd88371e51213e4ac8888907f24fc44488a31ad222da41bc14708ba13c4663859b1ea20fdc41b82f512ce142a41bce5f0c2322d445188890c222292416c25904ed209e1508b5a900711747868802903f0e045bf481b880a157240bc5db1a5520561d9838486bf0d7c1b28d5e902322b442e81d1114920365f2803107fa2e12404cc1307a619643f78e2e900b032c272480388ba314a3f7c4f10c523cd23f2c6a31066201c71c88ae848f091c0bc81cc83831c140e047e395121f7e4d28e388f9b091c0e682010d291ef614d8e268f5b248c44f8ceb11091e8632f86f5164a051c71a84f115e21e844ba872c8f4b31c435341b1848a0dac0d882048b13162402447a18cd637f43cfc6f5065a1cb23cdc70303811e6636088bb118a21cc652888a8ef71c047d8475988221b7238fc12f15a91a3e0cc8e92868f049c1a3468d8e0e2ed230bcc7f0ca5051e0a386ff0c2e19a622e8daf0eb20f4c01986598a8e1994346425f8186032c31287a104bd1936004800b04be2dd2311cc59066a28846de45cb8bc6172a30fc4bb08ba3574038829f1d3e12ec14f894f00921ae230bc1470dfe3ca22e5c45d0ad712dc704423b896e28320a3c56b0476051c3bf89910de915ae5828f2889af084c7c6800c87f312ec64f43db990a30fa1e0c4b718f90efe2f189c2877b198c69543278e2a1aca18ac46907fe375a176c6630c0504460098069022215241998b24857b0a7c421411180d204442a38ccc83b719ac00683b30b510446034801304360af40ed86170026172c08882bd002601a410d803300d2004c3348989001a0fe45708dca857b004c034821b08d6033c6ec421b866237f20edc1db00660af400941db80d2004c00681db042b06146fe803283b719a41de85a8822301a469a801280d301a410a801300d2076c2e881f1022229bc01941118222004c0ed85d10e4201a40f883670436155c1df818507820bb4006421b83e2374c32c824314c62cdc2b5832683b701a40ed82158026044408e82151ad5076e0348013043611a4235846303b6003415e855683b7135c34e80130a62076c4c442d19f1e0b3a10dc1111c1601a4009821b05a2172c1ed83150c2f0af40194315802601a40888e0b04360b442e583db0066382c2e583db0bb2067a168c1f106ce187c2ab421b8026382c298821b0b960f6c019421b8a6206143cd85310c2d067e0ce8c42822301a400981110ba207c40cf8a6f00660334168419f802601a408885d103e21a3c2878989159e19345ea819f074a3ad4063821b0a8a0c5400683ff0bf6181479e890111be228449c8491166a33da26dc4911151086e0c2821b00650bb6110879883e310e421e85a8822301a400982ed0222096c34f84d70c4504460f88987022207c4176806909b6033408e800d0532281226dc69f00d21dec11d82bf0aad044617680690026044434e84d709b6188e0ed82d1823a396a0edc03303b60b442d2c5d70309136e4c481119b5e004c56782ed00d204442e584db07b600cc0668315001a0ffc6138d990bf601242d282128c3f0efc77544db802604442e582ed00d2374c1edccab0cc6077c30184d907fe0f6c3d241118c3e0bb403480130222155c1b381851b0e3a1a088c61f159e01a40668315001a004c1d980130222338218ac11b023a0c52088c5450a1e229c08886231232136c44f46238d7a21a21e0c55707820d9a30fc01305da01a429a81850c2f374c10dc66303be180c3cc8f6c842f086c10b85aa8443087411085aa85db01a40098031188610e421e85a90bb23674018802f0d3a262426b8d74858f1c7c2e88cee833f076430f85fc80d301a40cf8d6a8587169c34a42bd87fa19844da42bb806200bc19d41d583aa0b3a034c0691ad506161b38a21136e16aa034c069057a096c34f825b057606140f086dd12ee0b3a15ec1f1130e07c434f82c309be13dc163406980d21a3c3d180130ba20af432b85a9077a3ea215ec0130ba20af412d864d0c2d0af634780130f461eb459f800d018e26244f84069802601a410a87a305da0af431187cc87f30ef41fc46238cc22e5c5db83bd00190af6176801300d2085415e82150f5a188c3128fa5018e344c34e85f709c9085610a86138e2e27f2176c0130f3e0bb403487bd1336004c309879b130d0bb6034899b1ae625cc1768e948f7b1c5c6d842bd9b321eb2034c2bd00d2004c3de87cd96960a646cc47bd857a004c3cfc99b0cc235cc7d442bd80d20af43cf8d9900261eb63098bba8f3f0af43d180130c2635cc006879b9ec62e5a39cc3b319c1185e2d5819b02a23da215ec2bd053313d44c0898509ee259c0ec8298857b0af434e8b3b0c4e0fdc4ad86dc857b1a7c55382bd0c521b72163c2c70019168647b89251d821242163c967058d0d9e2d78b810b5101a600985cb00d200bc01880998cc228f2034c0130b9601a439486b517e2026415485a106ce0e7439c43678b42) (ReplayFast.packedGroup 6 0x20cc50c88070cce15242a388ad11620ea40858e0f19e22f9c45780b90c0a16041c382131daa2dbc73084d50c05042e249893f11120b5462d8267063630443b240cb8082143c2a183d310461a8c41887b509b5010e06588b5025a0e940858d2d07a6150c2878043128a1a9a096c6671705042e33387010d0d032e2a183d30a92151c28780cb0e5a33cc11181851dde36dc2d98605074a010c35188fd11b6232c49a849105b22cd436640cb916a199c08586a30b660ef411085ab0196180c0cd8f78821722cc41887b50a8615242a3850f021616cc2e28367077a0e942488878821720c43da85430a1e042c1118db7074a136a085c54319e622a441887b50cce0f4c2a485470a1e12441d28b8d1b6e3d5c4c48189043a388c2fe8603003e188436883ff1b061a7c0aa8d0904b2229441c87431066286408588af11122104438410b90e63c0409f40ed8082229a068c36d06e6395417e820301de0c4a048cc4916060b943aa404390621ed4248812c8083010402185330e1a34ba021c04100861dec4048f2880cf00b401882148087051c02080670086264c020870f03d2193c22e8243065a05d434c84f301da33141e884848087264c02080d108ba010c7dc81470a86010403381e90c9e2dbc0858393001a09640358485028203140484141967e009411e8b92821711745b783d30a8612247c684d71ea2076c40f40438082264c02180d19c6a133465e40438082051c03381e90c9e010c0ba82370082193c0f4814700ce010c0ba877b02da0c340a98393073e15240a082ad036a200c0068d670c0a03445778241032a0f540e540d181a2042a0bacb3f004a08f434940438086051c45a40438a9201040a98393038205043bd816d061a05d4378839f028e019c32781c5036a200c02141c5808207a459f8ef6838331bc11b8fb7001905d60f4868b047a359c012800d046e05040da4153808205d471a84cd197a264a021c2ad061a054c4198a19107e013c07c84d90c062d2410e8605008609220dac0c5183105d60b6814708ba18420b6c4ef0081055e00a8d1082a71a9c78b81531512225a0a9ca89157e218a033c5d300cd042e44e88cb1242236c4948bd7110503463cc87ac8197240c353409181220132021c1c5165608a2020c0430a6627bc25980cb00822e9a065c45d008614cc2738d731d36010c29989ef12c21e6c22e84e712ca35cc06584b301a20e1c019800d1dda042c592857307aa010c299879b08ba139c4b28e29096627bc08585750e220c342b98441028e2584785893d0226308c26e8c57184a24fc05986a5055620cc41c8807105213440a9863b0be605b4115867d116503464bd8042819700b4333886910dd010e0a3845d02ae0e7c1cd8043036a077449e80d104b201ac0ba866900720f6431c8659005e032c0e084df0692013423d808b0c2e1e7c00b465980662d64332880d1c6918e60ab839f0736010c06881b502ea19641ecc7850c7105d6003845d09e205d41ec41b58086055c1cd845d0a86151c2a480d104b201ac0198667036a31bc048804d09b203140128b9d0f0b080c1008aae836b38d426681b517390f6603584f11cbe142c6448c6f02821e144b340d182ae0e4c412804381a2051c0ab8387073e010c0ee866907b119666858e1913b1077622e87a1164a197c4b28eed03b9034602180d108ba13c466f84de8c0f170c44041dd944206141e385b08087055c1c3839f0a8e03442a4803307a607740a3804307b324f479340e98c0e22da021c5470a9200cc333845d0d3e213402180e9090907762a380d10a9200cc333850f000e055c0a384f11cbe31bc0ee88b5073e24f42788387127e3b9c3f788330c0a286436e804905a619643f283d904ce013c62247e5907a1d1c41d87ff1136225442d8a811119196649e82ad116a24fc3f786050dba0b4c71681c9106e22220eec45d0d3e010c62280e9878a0f5c2d440d183ba034422e86590e6d034606880e90b3738a479441c19eb627620a9cbe50c0a38e446286c1124503a6068814702ae0e7c0ee859b127a0e4c1c38e15001a00cc73086670fca17f2068c14702ae0e7c0ee859b127a0e6c1c9845d09e2137c0e080d1019a030c0068039004a259c36e82d303f607fc34f815301d20ab40e28f23111222d441bc6a3106628643efc2651e8e22ba074c45d09e20e7c49e8d9713ae013c4a38ab881a311740ee84f109be055c2cd839b073e0e1c0a380d101d21b74302893d0fde24bc49087df12511fbe3518833100e22bc71c88b081a300943f780d08b370e4c22e87a1164a197c4b28eed030a0f1c0aa41dd828e055c1c3839f0726200c0ee859b127a15242a389930cce00347a787e58c0a3c2c3f284d08b37151c70a41dd828e055c1c988030a92151c72f859b106e227c73284f108ba0e1c1cf893d10fe12141c981dd12ce3b8243fcd19115e22c436e8605110d07761c9839f070e11fc1ec893d055a077445a47df9d7a201c56e41dd80661a8c4198a19100e24fc0a0800d03ba3d3c301860509b203e416988f102b2293c45188af0fbe21fa478c58704ca225a44fc14702ae0e7c1c98803127a0e1c0248605115e22c4443c8b50fbf1f7c351483789e20e4c2a48547046e259c36b86ed1dc1200e2a485470cbe05544c9800d078e29b23cfc179155e0b4c77e8eba836b3014715415b8b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x19c019859b0086019c0008463006605440a98039011604646fa89cd093626141e287670002010c23180670066022c08c81511902054c4e68195065e01040e98df5130a07941d2831701f6123437084c701da3a7463887a5107620f43a387ff1066286449e878116be05d4328863f0c82228c39e87f70a5a157433a81b5172a0b6c446408b8086019c000815102a600e4231803316361be405d815503562ffc678858f163206541ca839d029e017c006825f09ee022c4ce41ab82a6010c0e9893d0082000405d806702a200cc0d58cdb13ee0ffc03d80890ede3b9c41d87790c5e229a0d5c15303a624f40008b1b0c760e940ba4195811232d20bac9d5116105562f98c3882a7010c033800100662c9408c83b9139905462318aa70c52076417c8d4112e23bcc74a4001800222d20a0c9dd1432363c23840018002054c794413f82a20672000c04302a6000433280bb10010006454804302a6010409f865f0072000478d862119e2163c49f83870d4e20cc4ee8471114d000605d804303a604fc32f893d00ce054c07686a310621ed441c8813007218ec45288ad116222cc4518033115e051c2cf80fb031216741d281550632082c0c78871000209fc0ba8c70800320f43a3860b106627745d088391026296441887b5028e050465c8bf9000211ca0aac043035622b4351883313ba22bc5d080fb116620f43a3895d0ec61d7c3c78155032a0a3c0f44195808221c40c98195028a00344c4880483d308d436a834d0c16049c39a41ab9056084a09fc15300ce010c0f48c8101da07e401c83c31562054c02180390176019c19a8c9303d603ec18b81d3008224f43518833107220c441e89dd0e861ed43a388a5115a22c445988a3115e051c5d08195025a250c438800f027e08d40c781aa83f3054c03381f90c422ac42c486f283f303b402181e90176019c0a9833519020c5c0e988a5115a22cc45188af0b7e1a8c4198831107a27743da87471742081c2d585a9074a124428c81f9127e250c0cb8ed483f303ec65c8d171f4e0d2c1a2888902520b4c76a885d04ae07e2103c0ed03a6054c0f483170176019c19a88b3115e16fc351883d0e8e228c45688a501f6082410385db1285082602180bb00ce054c19a8c9303d6010418781d31b9a320418b85db1b6e054c45180bb03a6019c02082791b3e2f144448b1705a607e2103c5bf0d4620c43da83a5092212542ed851910e205041468771010600dc3ee41f99d3a11ac104820d0dba3f0c13d41eb9dd2082427241e980861bf20a9c0430082054c70a866507fa26d44c48ef909ca132c063854083bb265c28641db8cca1bd41fe89b513123be455386cf03b217fa0a9c0670086054c33289a9006615dc0668e5b001a0a644cd41538086019c0a986fd0dea00cc1fe89b513123be427286cf1b8507165aa8bee8383244c5448910836b037c6f24175802a07e20a3c3a9028d05b633d86791976345a0a9c3330df9051e28c8490821702e44978607123d02e65b8887d1105019e02180410172004c2eb8066817322d41e98f29036a010c1e9814702da00e40a9893d021603b423181c1017205d20e0c0430cce2c6c10f84630072054c05d802d00623d3c711860501ae2dbc49f88a50d4a20cc50c8807111222bc16a8caf00a506d61e988a28217042c4544195861e37340968def07c102e633386fd0dea087c05c8eee82eb00b418a800c82db010c333810b1bfa088c2d883b91151042e1e9810b1e510556351883313ba32dc3a981ef03d62a42085c043028e042c05d88a4828f19744d3410b8216010c1e98039028e054e01680310cce18845a18f4f1c32283c7a089891819051e45982070082123408580ed07a6010c01c8823127a199c45688b10d4620cc4ee883d0e8e0cfc01681470a3a146445188af17421bf418b813f04fe0a3c6388871002a188a0a3c2070082123408580ed1046010c45686a310621ed441989dd10761ffc41c8829100e00e42488c49074a0ea44578ba11606257468b87350c1616042dc867f070e21c42208df0827f04fc4ae412d9b9a3a42085c20700861b842cc8dfd0cd6272c6918223043e03b46fd810b11aa234c46d88d90b7e1a8c41988391062277441487b5174236dc1d284910a3a1464015895d1042192c03385fd1c46176c30280d710ea19ec11887348217010c6fe821b01da272c456810b025a22d20a0c833107a27743a38ba1027d04b628c851d1a4604b209fccb91a2e1cd416b8344825b00c433582231bf60c5c103802d030a16cc40b86a3106620f44ee8747114622bc5e2895d174232dc16b87348217010c6fe82230cd600b401885b1030a0e942d984910ed620ec75d40b99c461b3c7bb4091846a1612021c9930216010428785430a8e152410383d30086004c05c885919e61c2c37f80ed0d82230c46488bb117e04b41d284910fd21fac4ee884b0ffa2e94048412d8bae0d9a085c0430082004c05c8cf30dfe22da05cc041002615242a385a48087010c05d80b88087010c05cc3d31e51024646188c9119a31242388b030aba206c5ca80910c1e1b32021c1d307a6150c0208043104602e42d9893d0c422a5c5ff8e19129205644c28c1d05a624fc4f940b981da010c05c40cb8c423cbc5ff40b9914a032c2a188a9074a01042878543040e0f4c41186a310621ed4451883d0e8e) (q (ReplayFast.packedGroup 6 0x56e3ed82ff16c6056a0f4c119014a013c2f785b300f607a401f839107c611042298415081608220f4c119014a046c2f785e70bda16cc03d800b03d207e41f184411b9a1054104cf65115a08243518833106227743da847311c233944714209921623f46728ab71bb907e60f2800b0b6601ec1878a671eca3e7c16982eb046d07a622983e314ce15ca0f2c16f04ae0c0475f417581f20284150801503ca00bc044812f143636440ba800b1b8105d605082a103ca04bc5a3806d011203e400a802f1ab2044c08c803f02ea07241f3826f02f209cc1c08025082e0b2c35641e581f2028403d82a1002a07e45a38209047a04e450681e500660ed45cc843b0126001c12c8a57039206840ac81cb04960da41ab86fb03d10796050820901f20a8400a823f17de072c0b781e5010e3c120fcc0f901420a8400a807100c601b404e81f9007e05d41f383b1012507e6005816f111e293c0198093076a36fa0bac03f07220bf40128245042903e605082a1002a176c0cc80f900660edc10483e900c610c4511809281f3176c15080151d4202840428119025e00345a383b300da0fa41f38413014b0bf44f580248143028407c81f902ea029401782ab0602097a052c015054203e42ed819903f2028405284af097212fc2618033076e09b417e82ad053209f2156c2fd0bb6066401983b70482024c004825914ae0e8c1ba83e508a21c9a136c0f90bb60054136828e8333066411f81ca8557028407c85db0542005475080a504fa084c0198085023200341b583b3053306bc2d7428f876e0a3622683e484db028407c81f902ea176c15080151d420e44006825914ae09dc12fc2eb187509061208eae83f303e42ed80a1054207e413e8bef069e0d8c6794241873a277a0fcc0f90bb60a8400a8ea1048208fc0d781f88483176c0e5819904820cbc08d8b24848339ec51e41f99c7600cc0428d29001903e625781f9048203e41958047141103e60fc82a1098612fc05084b9095e029400a823d0482097c382827d000203e41b581b916c606564958923126a23bc47f8919121a2a24288819481f3000412f87050a0e09f40bc8a870de21bbc196832f06b200cc023821501f20f741e7802507e610fa12fc36f065e20b4049424183f2000400a82a1047a029425784bf098601ec169830105d6090412f824b0e1e29746dc8a3b065e288212fc93d046d0926351824392161afc49a4241800216cc2f682379d7620cc418884b0f6a3b3c47f891919ca24320fcc0150542028411e84af097e130c03d824103f209f418082eb046d08f62f38a1a846f24f43c48f0f0d4620c43da8b771b6507e6150807b098612fc05084af048205640be823d03d20bf452b82590126046438f81b903f208da120c0a50542005412585ed1b722fbc0a5821505fa08f60b7817d02b212bc05084bf098601ec11e800d04860e4412081e8848705bc11e800d095e028415080150602295c34e809302321c7c0dc81f91d49090600a85ed08aa07e41f2423d82fa056425784b9014212fc261807b0542005412c8a5703d217b422a81f9047907a649e81e90f123c3c35188331062201c3da84931b6630047648751125908f60b7817d07ca0e1c1c8841b001a096452b823d04961a540e58225034108f649e8ed0846f12bc023816f02f205f426180a1014a12e425f82a1002a0bf40128213042a03e4125812d046e0f941d18009012600bc08c866d06de1c9c36785fa846f12bc25f8459005e024c115c25913e908563a68213806200b411f81cb14420daa104c2a1002a2d1c1f483e70266104c103c2fd1d2e00920fcc2a1002a07e404383b5076202240068a51006507e6150801503f2072c5f7814b03cb0684018802d03c907e61d2807b049608fc103836306d22a1c43b81f904b209540068381075e19b45c2420780f60a8400a8a9303f2096412b81c9012609b408c812f06dd07e612582a114ae1ef449e81eb9e1e33240f4cfbb120107961e181dd8012024a0bac2a1002a176c75081dd001a0ecc2d485af044a05d415080150d3a095475282fd04fa05e40d78025026602ac1b58119067905d615080150bb63a840ee800d07660af443d892513ea1a7c1c8846912ae0f94487890108a61154292817483bb0a8412c8a5704ee24e41758b7683b702140e9c12f165106ae2e6858e832b20cc418883b13ba1ed43ff847119da15741c38a1e82eb246c49b89330b7e1a8c418883b0f6a1ffc6728ca10abd0556218843d0af1054e0bb815188be1184006413d8e2a1b6436b80ed89fe3222062c25504ee35340398e06813f1bb4377811e811711fc0738c2512ce0ae2025c09f093d010665b826680030004299808b1b8a022c02580411e51012e70a8041800214cc02086f9006600042758c5f00963ba2045c0010e22022c0178031018a0cd466e40c587fa19940008533136a26243ba84e51f2a26c2045c0010e0638547944041800214cc62f82270df100e6097813c80030104000811100723ca2033c5d91525010e7998c788073010400080130086197c5704001916a010c01c800101162db40338463008228044b28737018a0772045c0670072010c0458665156a2b8a05dc5c90b51022e03380390002010433283fd140233746e489b5018e033c162800d167e25c2033c0390002010c0338a0119ba076c05d8c928073) (ReplayFast.packedGroup 6 0x2c10641a181a6048404284b9098600040e0824b0bda06820e0c93d038224d40f588ee838324f40e086a3106627740fc41c18d7e242a0c4c0d30242021425c84c3095e12fc0c48001038a0684125893d038107162d981c1915a0704476890b11fa14444c641c18d4620cc41889dd0f6a11cc4708ced11c506860d08174831312bc25c84bf09860a840e0818901f2092c6dc40f9927a0852069c085095e12e425f84c30542005407c83a5079e0f2c11e80d3049636e40c481c10e1e2bbc0ba41c1838223f447c81c511ed07060e088ed122e26320e0c1c111ce23a40e2c5b713a62a220e0c74503821d140f481c50fd107a62d084911512146c49640f9846e08ac07c8031010a12bc25c84bf09860a8400a823d03d108de02382a100da04cc594422b8542005411e802d010a12bc25c84bf098607a60f481750496034e069893d000208563748f0f03d71d1435141c593ba11ca0bac2a1002a07140e540f9810a12bc25c84bf09860a8400a80f900c600cc11e8207047e05d40f4c5ed00a2034a0bac033013a072c5108b81043a05d422a869508360f920bac0d3025a1e8c4b685fe81f30214261817501f2014401981a1808e005415080ab047e084c1398bee81f3021425784b9097e130c07c85e70bda034a07cc015054203e404284af097212fc26180a11436034a050c2a1002a091c050802482eb005415080f9010a12bc25c84bf0986029c11e820702ea034c2f680a081a722b449e80d30d4620cc41a89dd08e62e7a0bac4bf095e027425c84c3002a0144050812d001a26241c884dd082a0f92050c01508aa0f94043c3910019021602382a1002a02c452d81e9104e013c0388063024204bc04380a102ea03e40f581a10456021400085c700a20852115c175008e209c09780150542176c0cc8032810b021410acd5907ce194c2098247004902162f385ed0bde02120d0c047002a0a8405880630142209c097817501f207ac043812100e2013c0f48a5b001a0ecc1c18381042a08ac2f781a08457011c4138015054202c403181e9014205d409780f903d600341d98381006608fc6ac81c9039605e45c0821d004a105c2ff42158002171c02884dd1b9e35620f5cf05093d05d605080471cee085404380150542011c058806300e2013c0f48a5b03d600042e3805102ea08ac1228025089a0fac1c3839d1e1e24f423a86e884570854023801514b60a8405880710002171c028806303d2072c5f7814b001a05e44c483af1d4a009210ac1e9002a176c1db83e9089a0094104c179048a2fba0f5c031008e209c09782a1002a07ac2f786bb06be0da464a874c83d7021c02388270242005415080b100c601c40278a5b034205d450d808482eb0a8400a824b08a2072c5f783e902960ebc0064085915a24f40698175010906862d98085115a034c0bac6a3106620c441a89dd0f6a11cc47088e3091e33b2069c8ed121623f423985110e7d02860438047104e048400a8a5b0a1e02845cc85b30bb617bc02888ad106a0922050c047104e04bc00a82a10162018c52d809d01f23c1400a82a1008e209c09780f914b6028406940f982de3a2401940d3802a0a840238a430161028604e8465093902762a880010aad021e0438047002a0a84058806300e207a40f2800d0706369400a82a1008e02c4031807103d207940068827025e0ebc019823f0702070c112821d0c05021e00a82a1008e02c4031807103d20794006830114b6021c0128179196209145f785db0342024e112821d1c45021e1c883e707c617b42268d65082a1b72023c2a1014205d402380930602021c58e8a5704ea02740dc80d306d5021e05080f902ea17bc0288047191e07a4049808703ca00341d8846503d60c040448015041200cc2aa823f0e3a3e5a104c031085e06841f18cb1072200920f5c3010e0a28bc24c86d90a72107428440938126034e0238089010e03e40ba85ef00a202840f480d3054200540f58209042a08fc11181c3196205bc012800d07220fd47b9421580660cf41da82eb04aa0b3c0ec81e1004a00341c88b568413022404382a108ca00340b78e8918d60cf20f5c32d00660ed42a581eb1b8e2c7423283531cd200320f5c54b093107a6150806d02b704cc5a34093808e022404380a105420054049815b076211941f18ea301420a840f48b470266081a0f4c2a100da0274052415b9a3e00340b78e8900660ed41f1844d05fa09d2049c0470112021c07c82a1002a024c04e813302b600cc1038391001a05bc744415b8062056c0058391034232c4012415b9a3e38c2049c04702ea17bc07c808900a202841508015168e01b40528391007e05bc7448033120a152c73f404781420a840238d9100e238cc09784871f72024c20c822a808f03e40ba85ef00a216cc050807b054200540238d5f0126048409c809d04b2295c042c8ad010a23844768a9b11c502164568085121623f42888a9f19c9021604288ff0d7e23ca042c6a310761ffc41989dd19920e942388b150ac501460008050808f05d42f780470b6603e4050807b05420054017802d010a0464097811b168e013c03680a5004607a41d283c7079a0f0c1c0800b02b610741048aff1be607aa104c00b1c2e094c3cb850683c71a8c49b415b82320294011802d008e16cc7b2841f12ce258c0f186030c76056c0fcc473114d))) (q (ReplayFast.packedGroup 6 0x7261dc8dbf06fe16a42d784a9044a14ea0e3c49702360d9a0e2c7c10f95070620c827b1e661204284413b8ae215e4078813a8363146c28888b9035f000445540db824e036c1a641a18d8622e20bdc86b1b8e349a05dc6bd03420a740bd81af0176240422d86c1159e233a0d7c17b00021c1c35f854d11e505ee24686bd03420a7416385d113821b0445c88a30e0e19545f1817b0ded06966d487e883431a345428d6a82f726bc7418333085e027205dcf2b022202ec48282550e2634cc17b86d9142e3ccc07582d0822f0b3c1648115199d02ee05d817717b502ee0bd80bb06f6177205dc5d10176045c0d0417b8ba2003412c82e302f6068435983c50bb9068653480ba82f71c4c00682590d3e1c1c550411795e61a0463b408d979a22b203ac17117fd00fe25285ef13b612c41e086ff08b600fc69d8487187e2d9c2818b01000e00247aa8e0514d63caa01fc5ef096212944ed83c1007e26fc1da86ff13721c5403a8555022e0ce41cd83931e5626047b7407587361c5c37f84a5188a15146128f2b057e260418e8691067500fe25285ef13b612c401f8c4509e230cc08d8e1c807f17bc25884a513b60e4c1e0871702f6116c0468ac5079201d400f850515d200fc70e802d04a2071c34f4075873602345628e05072600940d084a508b6003403a84850d9e1a5a0d0c45b1341023637f87150e2e129422d811b1c3a02342aa848500621b4c19d8ad31e550656456888910ba229461488a28313012461f418784b607520bdc5eb0e262f2a096c6091afd03e636d862915fd034e3908a14819f0de41d540a98b0619ec6c581e7034a2df2053c6d90dae0be457f40a5980a341a050cc9100e21b4c644839b0915024e6ab8d48809b00541508199012612e425784bf0099024e56d8032809b011c0498015054206640198119025e02ac0278115023a0cbc18b8021008a013407a83b30b5204b41f2863b09c20e1c29284770141024e049832f0309024e6ab832901250136019804d0019024e00a80870542066419e812f023202ac006806101260092050c8550dd622e2049c39d0c4a06aa043c3b3072a0f92042c02513fe25e2022c079008a35ea010c01505420664023824b0baa2fbc019812f0042007c10081f303fe05ec0d8837515b6046425c80ab00f2383404285a707961f32042c3e50d0a17f2010c015008e092c15085d517de065c010812f004a061c026820d07660e541f2808500720dd408c80f30155021634481aa809b0a8403081da804300840118455030e0e7431682c307c9011e1508015008e08dc02685db03323a840498025010a092c2ea8bef010e00cc09780ab00c602841d9820c810f1154147865708361a52042c085097208dc0498025008e013400a82a10bb6066425f808704b2018c0ed803304822ca41db828f025a106c05281cb014e0bac5fe85ff002a01342ed82a10332021c03181db1d09029e150808700c620b2052c36104ed021e11b8093004a013415080150bb63a8404380a507660032052c2370126009402682a1002a176c7508199008e00340e081d3010a029c11b8093004a005402685db07ca105c25c84bf13be04b405282a10332130c0e085af015209cc0d7836b06ea0cbc39340a98126013415080150bb63a843b48e16814b08dc0498025009a0a8400a85db1d42066406980f900c600341d9839107c9024e02685db0411013611b8085095e12e425f84c30542005402680cf01260f5c1ee83cf0152081c0128063014e32c40f282b3014902a618082a10152295c5438259001a0684207875881530c0415080a7015208fc1b58227043e388a054c06303ca0034053805106020a840548195005e19b44b383f50bf502a603181e5001a029c18082a100660fc40d080a9037206241b541a18d3a0e120c4c3170066013c2d98301054206e41ba87050a9e149421f88a70c7611cc3ed89dd10a220cc37581e28127013411b808509720a8400a8093048a08fc01280f900c6079400680d307220f941c181890d3d0656382832f06dd062613781c881f30c0402382a1002a295c5948a8704b204bc0e24093809a08dc15080150396024c0ba40d38602105420b86dc819f0c0411b8085097212fc150824b0bda299450b86df1a421054284404d810a130c25784bf008e0a84069804f1652048407c825903d201341258db9031209da026c0d3009e0a840238085098612fc25c84af002a08f4594812103d224f4026893512320654351800110763b2c5f6404d81a6013c07c8259008e0684000846b009a033c5bb40f9808e0a84069804f1652048404284c3095e12fc07c81e98b66014445682430d4620ec3ff81a111fe293448641a18d7e22aa07cc0470542034c0278b29025e08dc103801501f205bc0d081cb047e071600681c18722070401941a1808e0a84069804f165204bc11b8207002a00341c881a1144207061d7828c8343021426184bf008e0a84069804f165204bc07c81af0312068411b820706da05d4393822508aa187434a41a1810a12bc25f817500620894111809d0df90626069804f01f206bc02382a1165204bc04284af097e0d441b281750062089404e86fb1ad503e602382a1165209f41b08bee81a70a8400a823d008e005415080d3024202ac03180850972130c0c483a5034203e411b82a1049617b46dc80a117de) (q (ReplayFast.packedGroup 6 0x279a1b2c605046e23142df8a5286c715644608c3b09e21b843508d9709e211740378f5112ce0fdc1b0cedb1f0907262568a0d002e2fcc55285d707720f9c10681c90ad2116c6f0415382a62e421afc60b02ce25a21aec05704d10d6645785bf11650d5e37f86f68153006c054408b89e2022a17cc5b51a1901e622e82f880c3116c6fb400d80c2003201ac03500190026004807881ab002406a408f8012023a1a9c40515990d4603784fd14950d3e3bb87d48693179413e856a868b013c239433d91560cee35f88b686733394455431d897a178c3ce409f8cce199404f803284131c2418e83330662082218ec7090df2399c37b431b96c622da10cc37504320dba16ec3bd01310b1e16e82c68633262c35343158d7a000445c43118c4222da11bc0010c4235aa0f9c139097e15ca04cc099006501ae07a8b0109e201ac0f98236861b10741b7836d01e207f401242bb891a156428882bb1d910c26517841d0db1086610c8e7c85ff01c451782971a0e389458040f9837a03e217cc06f09e6121215dc00112110ab65e882f913062efa0cfc4bb09e231140378c2080d3197c6798d3515b201a41268331033e027421a89b4850704740c24273807e09ca086c071021909ce2528bcb0d720a8c394427190ba222414188a4836322b40d888a884830dd41b6810f1a0506ee07981ff04e60c2a0b0c6ff1b622cc4195841d02c1045e15d82ac80eb1794258807508ca002c00484ad0762126424e811b0ce501d603a8271007e008c00985e50962045c58884ad0c422ffc2c781bb0d5a0e74702820c811b090430640758bca023403a800c84e30ee45db89b312ae09c2034ccf315b20474034809c856b2b941ba40238bd2008a0cac1951171008e30d8022849b1bdc08e86f480871f7c44440238e261b5c36c80f70d66008c01281fb0d3615b425b83cb05ca00045ea85c680471c4c35a80f700460ad427f8503082a0d74126804315e60c2a138c4ad0bae0ee461b843d04e10bf64ba86f8838318845e980cb038104f66988115180a04f216ac8911126146c00088a081f303e416a406d80da3052106c20d0ca6126424f802f08cd0bae25685e3154a0ee460f84310ca50b9636b8bbd0db10b8e1718307061227fc16d42e38e060b6216dcaff19f107060e086dc85b31b6436d863715fd0b4629e82d085af10f404e424f86de0dd410c824e85ab18844e286d701ee0c4401240f98c4e1b5c4d5841901f10b4629f8032859f0df421b85fc858f380c6134281850205944f142c58d5a1652161c5b50c7e1fd433c42bf84aa0b3a15ec5fd086e180215cc66116a50ab6232846304bb17f430184110801091e11a85c1034d02a62da8d0d0c1602a2076cd3101da0452046c25d1af9010e0888507048e22b4453808d0086044428380070d76217445282ab993a222214ec80713ba360214cc99519450236287808d0dea1dfc37c408d917204440464043822222ac45681110a0e1c5c598841d05e239d419580430a2a22e2021c29d0222141c003871713fa2cc420e82f11cea0c5c19582a30a1203c41ba824b05320aac42b804311710aae04a8a3e853b217408885070e2e1aea14cc9070d8624b20b0ce550e2e0582146c1e11f6909f6230845f001a09d61cf886084530ecc1c983e0833700cc0cd8e610cc608a2138c49d038e12620cfc19f006509be0f8836684b310447028258837306e41ba426d90ae284412fc8b315a222ba12cc5f30b51095e0b781508187030c271425387723d5c74742518e3a279c1b741f9897e00540fc4249896a079a11ec2a1140508ae2f38a2c84473134384886b041300cc29e8dc483ef188436b858f0832291a0a6c8b3115e16d4458411789560c9a08acc610db501a662c86f7087a1be2031cb0108f23972021c0630dd5001e0fb86ff018a010c004800703ee1bfc034845d04e1010e0fb86ff00860444062c2431171018e361863d1211010e0218a3303ee0bdc03189ff0c6a01cc0628cd50d6216342454063829a010c519825505ee045408b8063004a01cc0f08cfe80c707dc031841b082e30fc1158017047a1abc1f5411783ee0bdc3588222822b07dc0a6804314661c4c37f87170e2a095417b8b1f059e045408b8277018a3474208841b08ba137469d85530675045e12a82cf022a34f435786b1022e0cec75880311aca082422d85ab1ab108262418485083624ea0a6c0430c5228ca021c1f70dfe018c12a82f70d9e0944680804300ef07645804043808605340f9800d00ee03d412482770d5e19dc2c7407780ee009413b8cff08321abc2c741f785ee1b6c10481f700020946278806884130bdc36d820904aa001c59e8249803e03d467f41f785ee1b6436d841d0412095468081f71602009402180f5029a33fa031c25505ee0a7c69b827504ee04440368063046e07cc01282490db2107436d424985ee0a7c69b8111048f0904121c6c3115508de12a82f7046d090637f88b8847b095417b827504ee21247c78073046f396458f422b85ee0a74111c62701890856622807312cd08365cc865284130bdc4e24207860e1b620f7c9f30b0635b413480e103de330a100c81b08e103e63108c2c814f03e405341f988ae17b41f441e99566099207cc98301f1079e27d848483cb18ac3df41e3896613ec60741db87de13220eac01f03b2388a0e9c71b16a1) (ReplayFast.packedGroup 6 0x1bac10881050645012e5d8845b094e0c5472f83271a1e09ac76182f11602140c27881d703b2012c4be80651f820b241ad8355015d012e253845b07260ec414d8c171f9a0ce402583e284d709ac451429b8776214a135ce5f17f5056e037815a841300546ad40d981b2013c23c85950dba0564169826b0d49061e2818b0109e22604674818683af140c58084f103ae0b3a0fac28903e9056e150815a821b16dc4d1406d802a0a6c036810c8187030c10341f58b8605944f241f195b207c4679409d8dae1b6407b8af706160b940fa864d041100b6018802d0139071e6018abb138e174c32b81c6869f04746ef4347873e323470441b59ae206d2050c4b71ce20324050433999461552031c06302a101862a5806086371c5c15443158d9e37444b342058dba081458042bb857623ea06cc48b090e2c0406c815085bb01c414d8e331f710b2e281863107363ae213cc5df0b2d046e08d8a7281031d7c040872e838b12e424540c3818611742bb83ff184e38d40ec8f3f0406328a061c0cd018629dc27881c4818725f422e811d0236133c61380cd059631ec1fb8e5b0186009212bc6411c41090647a88b48197032c120421585c20d1a0cac4f1042a142a03cc8a31c162c1c0118889032a01e413c41bd837a0c6a11bc8b3004622da103c5db05b904c6180824f0262081a05cc6a10d5202e44408c67123d07f60b588b683bb117445541c5800235aa0b5c6bf062a22aa064cd1f0d3a12e4064413186ea07f412740c980e208da044c5db077212bc04440b180e2364412b8015053604c468f81dd0161030619982c903b20b2c060802508062c8c064837706c602dc5a08b25000203ec4b385fb0db218ec32786ff0e061c141b483711602105420c869f06ca255c3518833106220ec3d787b50ffe05ac4898927120e23e4183851119da0eb40e284c882d7229c1b28b230d3e255c35188310f6a20e4409883313ba0b240ec82cb016e11c4239804f02d6335413b8339098a2bec1574339809e1a7c4ab83651df6060c2be838f0f8622b44388c550e5e00dc19c88a882d71a8c41989dd08e620c43da87af02d6025445688ab1152051c2888ce509923044041834f07dd05ae0b586a286e30304610436986660b2c06089670db21bfc45a43658b66163c49e436383c2076406480c107ea009219ec1b109b505562ec865f02aa05fe000833c82ab16a40aa817e86c3045c24483a107323224755435784960a846dc425786ae095c6d1435780e2368c0bc84f884470e4c241418b97fe088c0c58f88846f0e4c2434051846e01445164335848a0092141c5e11aa107c60f8828286630a8c5b043278e3a2ec218ec6a3106627744c78acd1856325a183c4450a26157217ac6a3139e19fa028c5cd00a10b9e28b8ae685b7179c0fb40e581ca1b5a048c1650b8a0a2408a875b0eae1ecc3a7809105cd030e4c480f701e6030c1ff8f24859f002c10442c183fe31b2120cd6b044f178c11380e917fe18843f8858f059e1802113c5e3000e2a5c00385e304472ffc31086ad0b1e0df41ce839500623414104421b8e72347a104c5fd0c0210dc20040cb877e032c2c8872881970efc41787290546005c065407f80fe01f44af41cf806200b404e821a834b0694248417f95c20a0c1ab415588722b8209ec6ff0d6504ee5808c0503fa0902065c39f0bc612dc1f583e7085a032a08bcb01060e141458089ff02fe045c13d8d1f0732165208bcb0102fe14144ff84810b29045630589688223144c221855c821f1bd437b8331173503a65fd8111114502b6567895703c2045c5cb40a38e2a029a022c31d0089022e3208ac8808b022c73381cf011603a411380a3097a1c243ce86b705b6045417a8209066a0aa40878d530af2140427d83df008a02b208ac2091e5103a638486f88147022c38480a30df2089c16040a3811612f4384802f089e055409d80a30d6d022e384832701163c8409e88b681171c2425e86b705b603a469a827f115e045404582d30c0a21c445887d3111103a616d84bd0f3a17a43848d35064e22bc00088b3111203a45b1888481d3088c3848327114600040748b6312562f5c46e43278dee1bd419882d085eb1c2409e42db897a17bc3ce410d85360432137c7d90ac102264aa849d0932022413742c78c7e19c43ae89ec81fb03f405e423d82721c9411e429188e611c44c78c98841b12b45f983b90e46083400b82a3199507ee260832682cf12dc5d940cb9aca28b2052cbd1014a34c203cc4bb00f20a9c0cf8c3f188a259c0dd830b009207ec6dd408b822a30bc16d404180b6010202fc6c51192230461d845d09e2059c461830305221b7436b808b058e032c1d0805f0376159c0f342c789e21b7416983031176117446285bf06c23d4417a83f7050a0b1a1b0c4f108ba315a17ac04f1ea2268c1fb82c78a16222a045c4f108ba331c61f8565096a15bc04584de85230c0c45d84f108ba181411b862912ce23141638cd70b7e217c14889511066201c2c08387198e30fc1b880f30ace2a320b3c8c1187613c422e86c511921b8435e86a10ab20d8c1b48cc7187e013c7a883f71b9a022c53b850f06c2181411b896706ca231406b80f305ea16fc5488bd111163a0435189a30e56059c41d833f0ffe0b9c40d87b086c313c41b0436989e22324350838706ca1b7436b872b0736)))) (q (q (ReplayFast.packedGroup 6 0xb5a046c70502f501fe382830480fb0c040e9407992ae078415e40758a0a061a036c62103ae05dc28583a117a501a60738cd4806305441118030805b0544111802c80cf1c744f3825106da04dc19a405982a20e5c0164047808e12e403682dc80a319f433d81ed080e1cd2024c1db0d910036150800d015501162e68a2d0c42011470484b70092014448240498b9a28b430c80451c1212dc028804904ea197c12c868f00b23bac5c24059809217341cf85930766019c0d985ac8093173402c821b0091019e02289c9073e17345168087102a10ac6b240598b9a0e7c2c98181029e012634f804584fa17345168621043a1174482403f82e2173c6f1403182a2120c242839b1e9100b60a88f4a8057054c1b0847f0b29008e0158324803712e4259802d116222b442e802310e20004455846f000e22d425188a9036200c42d985ed0bce22cc4578a89106620e4418883b100e20a440987b50ffe339467685270a46049400d807d074e2fe408a860b02ba0202018c001115222b442e88ab006220ec3ff833b1cbe22940948a4c8063001c45a8abf151222244a588ae805b12cc456885d004621c400088ab000e22d432f82530bb622a42d485ab074a0ecc0cb8ced0ed620ec55f8b651111008e01188af005a1864563402d800222ac01188af1166001c45a85c5034612e41cf84b30946217414988ad115206c43558839106220ec3a187b50ffe149c6728ced024a01f41888c4f0b2a22c40ac8523074e2f1c0d381a9045a08c404b8c1a8047001c45a85c303fa397c45284b90966128c42e88ad002706c43a040118e060292003c013117205fc00988b9007e001c00886ff096e1adc01180a50551008e687800680271b84062802d116200c445b8023116618f400988af000e00fc43880111c16229425b8c3f0736065444482a918e61ae4302804880631b2c79e4013800e00b401f8011002600c400b85e3105e12dc1cf80cb068e0f9c154845b07623a72018c007005a004401f8017008a178c25b839f1cda0d1c5f48c35082a34ea009cbb9000f001c0b588b7007e089c37f80f8800f05ac45b802d002622ac45786c311721bfc02c88a50062001c0de4059805a05ac45b801311561b0c45c816100871b1c4514031807e00445b58871114e2174444816902ca0162016c031005a00fc00885d715460aa40218023017622da021c011006200fc2eb802d15460aa408882c8806300b400885d715d60832016c111007e00c4016816b116e1bfc034402d806200b4197870b19e500c60b588b7006206c40218e0b0189010e45388ad002221744528f2b000e0aaa018c16b116e22e401880071ec100c645b803f0022211418d8166805b04440b588b70bae02640188663042e08840c28367187a066c71186030bfa0ecc016801f04b226147ce403f807e05ac45b804307821bfc45c8f2b0186090a021c03f02d622dc021888900ce001c37f8f2a8087229c01f816b116e184c4528043022206c445680110135010e01f804302aa22e2021c0430d7a08da021c03f02d622dc02186131149010e370803f0cde05ac45b80750022010c0e488888087044401f85d90cde09cc4538111115a00fc2ec801110ba12b41dc8e3712aa12643fe850f153900fe01f8111115900fe0fe804300f208ec01f40799a1e010a01fc88900222174021803f115215640d888b1114a09c4094855f0ffa1fe43d387eb10a2124c24883c1096e0ea41d386ff1172068432488ab069201fc62288af009e2922021c01110ba229c009816b115622dc05188ad0086229403c8889193a145404681b080f3004c0b585ef116e2a4c00386ff1751010e0b588b7054617bc671401180220284444809d114a01e46cd80430d5e12ec4058d6a8143004430f88ab01420cea04ec07900861abc00880d300f2010c3578011105e010c04e81fc8087004425d80430d71027603c86af10e222bc01188b30dfe22e400884bb108622c431e8c730c0a06840c488aa80f300440b588b7055a004425d83db17d622c45f888af148222241fc8871175a229408888a317ae181404e4011802201e426186b680f305ac45b86ff117201e4009824280f3210c008c16b116e0a9c03c86ff002203e44574011914e05ac45b802311660a9c43885c1053e22240b280790dfe028c15288a504fe22b404a8beb116203a43f085c102ca08d41c4838b027a1e4c3dd81ad00221d2c3a7872f06ba015c3d487ab13320be43ab80db024e0b84071413d87160e24403828105f225ba074c5c102ca06341238793100e28640f4858280f303a4062404383fa12ec35981fb00f213c40214079897604f40624043897611742428001054e0a7c13f819f062a0b4c32d80651b5e01e42e58a1d008503a600080e8841f254c4198a1904c9044611c80a28037006c0888bd90c12111c17a855d0ac6083c28b812916150c4635f831086470a845a642eb8b6e35c46688a908473011411c42e580123f02167c65f0b51028e45b804511721b1405188a281a712dc58740cb8bc60b3c069833101950b3e3918cee80b301644f0421d8002197c2d585a9076e0ecc12e813f843a04fa164c1c9154634f417542bb8ab60d3214dc2bb122909ae28888a880730cbc01c4081951220ec3ff88390fc6082c40d838d01021f0a057c6a30fce20e441886c5102621443da84291452) (q (ReplayFast.packedGroup 6 0x22dc0108025056604cc1b582ef1e4101fe003816701f2213c01c827f0bda0d5c00a824b039a052c59587950bf900e61ab85ed049608940ba86570041003607c884f02ce0054003827f001a092c2f683570e1e00e452e81cd17022cdc510814b1aa203443158794801b00340fe4067833208ea006c00701f2213c006812111660024456816700ce22bc0c0807f1cbe229a03fc1af01f2001c351883b0ffe157c526850f00b6026445840678266061c2f38084801b03e40b38007001a013c0fe8067114e11cc4ee88330d4616cc0c0818700fe03d4042406783fa397c003400d801222b40b3827f168e12e425788a9036200340fe400982ce005407c800704fe04e425f808701c202d4004845300ce046445c8711033e0dbc12280f31caa0c4a08cc6e102ce001c07c80e104fe021c004845300ce35aa070c84f010e00240b38007097e09fc08c80e111710466427800704620b446f940e1897e04e407082451e7a1c7457f857a81c30dcc38e8f3c801312fc13f8167002a001c09c80b514b604646af81a5038626f41f18009117214dc29d8f3d144208fc38e8ead01c1070e0b3800704fe114c22780331bda08fc45c8a2101c3072c0e182c11e7a1c740704009897e00540f983e907c603d424085e70012299a0d2c167002a12fc13f80070272296c08c8d5f076a125c0198a211bda08fc45c81cb079a3cf438e8578810f213c0b38007047220640fc834f06ad016e42788a9095e059c00a888904fe1a8c41988391076201c4ee88130ffe0be40d280870ac61094223847300b6098c14e801d1ada19c43e7838907561672043c6a310662774427827f010d06962af808782420d1405a400d81f2213c453816704fe00342d986a3106620c441d89dd0f6a1ffc23984930abe013c03d81211651003607c884f02ce001c13f800d0356092c1ab845108aa2fbc01089e702960acc52a400d801a0e1c07c884f114e059c003827f034a22cc00a83e5074a12444c687eb0ed6013c3fe883b0abe1a8c4a68121030222c459483b7033200fc0438236834b1c6c1258d210c62285c4f38322801b03e442788a702ce001c13f8acd08e206942d987db13ba0e943da87fb0926157c2ae807b0242110400a8b2907ca003438d824b056a3482006c0f9109e059c00a800704fe22cc0c085bb001a00fc4584253818e08720d5c4411166094c3fe8a11129a1a8c2df88af035622c2129cddd035e33f445c41ab8882059c4278015000e09fc01f8253001a06aa129c48d0ab201ec0d887490925003600a8395001a024a0d5c5e7002a06642ac81ab1aca00bc2188a3c829f0984144814e848f072412341d38432086a0dec1bd03a60092128c1c9146505f613b827b02fa0552006c1330019091e0d6817e8487394436c81fb1301090610b81fb0049088636c86d703f6279a0cec17f1e8a0872051c4b91425000632f87031d160004679408b827e06742fe86030016189c21a822080ef022c3e280a31c7219c42ae40319c9a00c202ac95110761ffc41c88130b6e1f74566838905ce0eac03b87cf0f92015439e812d041501de1d587cb0f9e1ccc0c8873c806306142518daf130200c4314807680f3255c03c89a9164508f62c785950bce1fc211dc28f006508e6427823d02cd08de6f480328463059c388832d047e067e13f8ca7109d054e4a180f8815319ec203867c8033006405440e38946038a09dc4fb0275030e00f819e8163054c06140478162011a0cbc705032d08b600f878c844f131c28440d5898e0352111c4c708d908862638400843f131c2a7421d89c622aa10dc4df115508664d888aa842f13dc455421589a622aa063c0c71155033606688aa841b13c445541fb89ea22aa0fac535115507a629888aa83b714bc45541d389da22aa0e4c4eb115506f627488aa83730ff445541b787fe22aa0d9c3f7115506b64c488aa8353118c455414182822fda026c5db0099068e088881081c70324071413b8d9e04ea0cfc203056d030e08b80c2833716dc54840b1897e02c2049c5e7012500862ed802082b712e40ad419786020c220cacc050619063625c835083131c1417f41878bce355a043c5cd010d06162818c6480eb096c03a418186b203e2089cf170225053e47a814e82ff1374455417189c222aa0b5c4e51155001e0038f4282cf001c120410b800e042a0b2c007108d0586003836482bb001c5564155800e0aba0a7c007110504f600388da826f001c395411d800e131208dc0070e4d044e003892881ef001c2f8409d813a07f2050cb9b0de22cca04ec64f0e02186c545809d0142279a04ec7011816044c04e864f01ee2da418541138c361c0432786d901423222000c00115b204741688a21043e36dc176838104b904460038c71116903a64cf8d9503be00cc4ab8b9b01d103e600388b481d30fec2198fc10941039e3b083330cce18ec3528839102616741d283851cf217e408982cc81c7347c58e83b1023626fa070c1b9043100c6580803081b705645e940d3850a32b2065c2150dce3122062c16519d607d413280e10259030e24483610742163428540bb8b6e0a140af8d8b1c7a31243418d6c815701c477d40a390360e3203bc6dd00ee17f2050c9ab0bf5027632787010c362a2c4c082fb13562e2204dcb95174502663828d23144a0bf204bc2f10e0a0cac0db86f70532) (ReplayFast.packedGroup 6 0x219c25c802d062a2f245558b010da622040ac8a4d0aba076400a81210882081405981bf07d101961d2805b839e06bc02d865f1b6e29f40454063801e004c0d7826b1159016e34f8b2500b625f202fc2e10259016e03383fb1351011e0938a4c802722e400980f90d86016c251800b000e011c1068485009e017c362861b1952222c46286dd118e0b4c086405b8d86002c00780070d4e20ec3ff88310f6a20cc50c8047041a016c6f3805f115a1b1430d88bf11761b7424982d300f6157c4f98267024204a46ed804f02ae217a02dc6c50b15011e45c8013008e22e202cc83b0ffe04a40b1812504dd011e361800f041a0ab409b861b0dba2604015c1b3043a004602d80cd1c85003e27d800f19f235bc0d789830085003e27d800f096a004438c84570af604d4631401181f222e400784b50016002427d80110056011c00984b509f6002c12480a30906013c0378025072630840ff806505a62bb44d185b3029a08240854047802600b615680a3062a394a015c00b1111004625a800b0012078c022839f031a27fc00840138d860772007c4fb0966003c38c845714ea15ec0778c5c801f003c07c401182c20364444400f91721b0c25984fb0016077424181e70726309410e821b037207d4019800f00be22e2007c00f12fa1a42007c1dd09f6260404289ab190e314410e400b80163224281806d00163224281802b01f2003c51c8011030a229445688af10ba22cc2df801280230044007c00b191202940078137059606840d9400f80160684644850305ee07740d9819d03ba140c244807f0836341a005c0f9001601c425c80c9016209ec0558159001e28e40168b0100c6121c1c3810b035e02d43638d6d118900b6005807101620324055800f1472042c13d8159097203e402386dd091618141c380af115d003e00781a10419003e00580c900e209ec0ac80ab016212e407c80471f721b7424581dd0c0a186c1c3810b015e01ca005c00b022e018c580800f0126347c071839301360162007c00b014a1b3c0eb84fb0a0a050c08b85031602083407c8047009e11f477f802d14723f3403580b501aa003c0718daa801f053404786ab10761de404f85fb07022dcc00781a2816b0954060876103a901ae32f83b30452388c2d885db027d00b600580a50d9e075c77f847d0902013c08b820d09f603e4023813700b2071c1d8807300d600b40078be107cd01ce361892480d722e42db88d712262bf4432402d8d4a20ec3bc88ad0d86237c0e8886c801701ac005801b005901ae61080730dba186c0528137096601ac0f340af93a2161a035c69d02a201ac72b409b8036121a02cc4fb041a087c5808505014a04dc04d8143022e0164047833701aa047a04dce431712388c1fd8f52812709ec0b9827b02f20592036c0710125002e0058d1f184201cc13d806b84ee05bc0aa40598c36075c05286d316020954179815d00d60592015c621016201b417b8c89037600ac02c409387360712023c1110126289c023409382a6251409e4087821235e2042c1dd00fe309410e821b081a159203fc1dd090a12242b3840d02fd019e1c9881480b7031c02d8b8b0431016e0db85fa809b17f407485fa80970af40ec8f3f0652085479c403f9692353c01981ad03ea05fa010c1b9045a353c01040398bf606cc012402f848a080c7cb4021837a06b40dc81e902fd00360d9817e8013002400688b9000e1b1435e88a305e222da004c021001a03e44278039000e35ac025800701f2213c0178133001222b400688b90072059c04488b1004222cc097863d007e22bc2dd848d00b6229a01fc5bb109e12bc0b38015000e09fc2f3809318d236d41d28033047e072c2d1894c8073001c07c884f005e04cc0978167002a09fc01c81870bce024c0128067007d00e607c884f001206c40178121004222cc45688af106a2b42017c0f9004222cc4278009001a22e4003833f005e22c42dd863d009a22bc01c88a9036202ba01cc00d1ad600e407c884f02ce0054003827f095e209c05a807f1b260b9203fc0f90042213c0258006809b00bc01c80f9109e059c00a800704fe179c0498213007e12bc4138db50f6d00fe0b385e701f20084459800d117222c431e85bb109e00244568015115206c40d58a950fd900be01c8021001a03e44278009115a059c00a800704fe176c04488a9005e061c049803f004a0a3c04281ab023601341b7402f81f2213c00481670112008445988af15a220c43da802f074a0cf2017c0f9109e059c04485db0042002400a827f00fe12e46af802f0ca501fe00680f9109e00240b38089004222cc45688b9115e2b4441887b5030222a42ed801504fe229c0d58087180100e607c80211166213c00488ad001a22e40b38015000e09fc0ad88a7007222bc0c08ad110621ed403f85db011222a419e81ab18020e94043c3e500f60e1c56b8b2880ff003407c884f001222b4003816702b6008445988b9115e2b4441d87ff1062214441c8813105220cc403818101ae0054444828b067e09fc4588d6b034218f417c87b91452085c5ec83a500fe22a40d887e70dd60414108809a80ff12bc0d480b5165a08741878dcd07c500e600688b90d861af445b82171839008607c884f02ce01fc13f8007004218ac0fe4021830e00e42f68357002a092c0e6814b05061a5438d845108aa))) (q (q (ReplayFast.packedGroup 6 0x32ca00cc7551a2e0a1c16f82ba801f1b2c0058003117200540118007115a05340148027114e1a9441d87ff1062214441c882914222f6401c848d007e1a9441c882917b220f43a3883b0ffe147c290803d0a42147c352883910521b144198807107a1d1c4098899101e1ee400c800f0e7a1f3c0678acc804f22b40a686a51066201c41e874710761ffc4188851143223ac48f89271136203c013848d0076312432480bb1b1238f43ad8bcf0f2233ac0c9403b93aa2864403851f1b12032c71e8735179e1f2c0678e38804f23ac352883110a220e4409829b11f6192432380268053000c45c8015026e00ec31e86c30d8a00a4463403b800622e409b86c30d8a2324014c0e5042e07ec4c08b3c804f1a9441d87ff106628644ee8807053631245d08e3d0fb2009a011c003026e00a445c4015800604dc00a85cd03ed0056452826d115e005401180451166000c09b88b90d86384401d403f8dd60d0c6248321063e1114119403b8b7e1a8c41d87ff1066201c508803b0dd60d0c624888906420c7c1af8b94807716fc351883910522f6400386e70a42147c351883d0e8e20e4414883313ba2224615803a8073000c09b88b90b7e1a8c3618a111c22001c01c85bf0d4620e44148bd910761ffc01f86eb18920c8418f8232807f16fc351883910522f6441e874710761ffc29082d5007b032c373803b9a2e2eba01cc51f088a0d0a00ac8b3008a097c419883b107a00543ff8747115e201c45c86450c8618ec01185bf0072001c444835f0dc61b946c48dad146d00e645c80ad1ec100564598045115e20ec3ff88b90c8a190c01180150c1618243388dad0ac500562df883b0ffe20c43da8833100e000c45c86430046166409b833d036200a4444835f002a16043e48baa80531b0c70840279b5a1582011c0031159005662487870ea5004e7288243042e27fa001c8b900061b0c38c81c91815000e45c8f611172000c3618014800722e47b088b900061b0c009401b8846109418c40039172000c7b0400f863e08bc56580df01520ba2001c0f90562002c365800311a2236446a85bf0d4620cc40389dd14321b0c00d800f11ae001c44682f903de057c14840038d9622cc0118045007e000c47b8897000e1a9c41988391062277450c88291026214436185290036053448e80410c8e05b40138e8d05be07b44f94027881211c2001c03f008a008c45985590b7e2b444198839106220f44038a191052204c428803b1122001c3618bdf003623e42ce880f000600a41618427084604b43758c750cfa1e2c1a08fa08007203c40985bf0b3a1d1c01c802706421bac0818107020200f41a58053046a04b43c587c90326000c1d54039901e00e4324820b0a561fcc09640398b7e00e201dc7b510a228644ee88070b7e14a46c480070ab222242df835f17be1d5c01d877319f629ec4c78082807f0684007403992a220cc50c88070ebe03146aa8d8b00be3362011c8b30c7a008c0228039123a1b0c00d40398c8618f42df8ad1106620f440389dd0e8e1b0c37186e5003623e4604811319720d7c18c8d89159a1d5c1c48cc080471b0c007c2f7039209440078c210bea031c15f400f85ee09540e48251184218a4063800f0d222d040f480328037072401c802303ea07a40ea801b00660bec06381df0d22180c0db897c8047198c330803f0045011600588a6807f07d4019403b82da345c30584490cf900e60e4802303aa003a011c6630cc200cc0668171036617cc729401b92ce00e2007c1c9003606cc0db8981004a003c010c0c70519006e4da8246802b188401081c9002a00fc0d989808027076c0e481a90026086c0d980c71302308200ac1c90db9004e0ed81c9035205fa007c1ad03a5002e07c88a50016005444486e1001e001c009801b073e011401d862117a608ac11e816102b217f4352863b0ec220cc41c883d01f6286441487430e8e29fc46388c3119221cc11a85bd18ea069c222818f004606d201dc1e5158218ac58081ff04f1006e00580151112001c0098e4f073e011431081610076006c06c403b9c9e0114310839f02c22f4c0ac88890d4a20cc50c8269009e006c62040319586358200ac013002a18ac5634015801e004c09b857e80270054009802d808606ba00ac0f9115e004c00780151c9a002c00386a710621ed40d7802d19da22b2016c00b002a054400780131c9a001c35388330f5e00c4727814d111206bc45988a50d4e20f43a3883b0ffe20c43da8839102620a4419880700ea0514237835f115a144467288b10a4600b41d38bd90102181401d86dd1b5a0b4c565403183c206bc32f8e23136a0bec1f6828d016e22b428884c8802b004c00a848d030a128c030898113520ab40188daf0dda1d8424c83b11671005607c8015115100ee30280be802b0054457402d8d4e20c43da8491074e20f43a3883b0ffe20cc4038077010e048c51b40158026393c016814d001e005403188ad1162229400580070d4e20c43da8013035e12441d385231066339441d87ff0f5e201c15888890dc211bc365804706be006c555815f01021824096873b0fa21cbc01d8048805b003c00580070d4e20c43da801300c601942484015801e002c00386a710621ed400981af00c612441d28889115a339403d883b0ffe20cc50c8e4f123e236406982ad00b60534493852300b2) (ReplayFast.packedGroup 5 0x1618384710a22339468a82010eca0644002400f801a0044001800b0d9602740038889035e003c45788a7114a1a9c41989dd174230ac0a6883b0ffe20e44098a19115a034c3ee82e7003a2fd42388149103a0e245488615060e2fe4458400f800e02743538833143227744038889035e229c61586c717ea11c400788d511b225ac2df81ee801f06bc444809d115e1a9c456883313ba11c439886c71856166441c87431432201c5d081410712034c3a987350fae003c459816901220224438400f8f921a9c41989dd174220ec3ff88310f6a003c18383ad0679003e41d87ff053623ec007801b0ab9004600181af0022010a009c6c71179004638180a680030004001400d81f2000c00681af0c42004c00880428027000c0d78045001a1884171857d0026062c2d986a3106620c441d87af0f6a1ffc45681eb159a0e1c16283ed115233b46728ddd0a2229341bc80ff006e0d4c26480dd071e1b1c05e87830f8d004e00181af008a003431082e304c20ac417b82551a8602d4060894103821d8401986a702ee1f742fd83fb07e620cc41d8035009e0fb401287af0ffe05f406b809500ba1db43be88ad0362157c07e84c880230bdc03c8ace801b00340168002801b22bc4528045001a000c04e81af05ee095406087610026123408780a10022386c37e814d00660c5c3518acd084220cc41d883d071627743ff874708e6013c66a827702b209fc45688b3116201540cd82eb058e2752009c045001a000c04e81af002a097c4198839106220ec40389dd10261ed43ff8ba108e211cc1738389009e33540ac8013029a22cc0d888a911620c1c6248c11022a2fe200ac00d1159004e17b800304aa03040d7800b0d3e081c05a82230305004617b825501821d8408780a11c3600cc34f801112ce01e2008c25505ee1a7c15c8957029601a4146400d80061c0c076400391721b0c79580030c360054001861b0022260414681ad001a004c7778a0a8027260416681d900261b72006c61b00222604006816b03b206dc4bf401583f606cc0158d4f03590036006821b0027085c012400f90761ffc225400d83f60032001c0f9000604dc00788b90d861b1400988a2801f005400181371172002c365814d001e234446c88d511ae1b0c7088007111a1a8c419880705f2286436281ef02be0c72007c015029a000c45c800b0d96008c00386a5106620e44188a1113ba20a442888ad0052009c453800f123a225c61580190dd60d0c3248321007211144ae8b951a2e014416f820e80331a9441989dd143230ac41e8747107220a428f85210dce334c00c822f04ae02a474640198032312c2384039888e)) (q (ReplayFast.packedGroup 4 0x26003808d0001000e001800d000e000472f800900210036003800d002b000404c8d230e0a06bc32f824d0116310c019400d801a22ca008c00700021c140d7817b0006025c36388c8801b003c00880030013001c4568009029a1a94419800111121c140d7833f02f6025c009800d0d8e2312006c9dd0e6222a400688b08023001c00087050bb607c2007c0071cbe0002006c5bf0d4620c43da81471066201c17c89dd174230ac41d87ff1072204c4c78acd02560e2428e8bf8800f001c45c400b80020b4c4f38265073a036a003cf610d86002c00082f1000e308401081ac8017000410b81fb12ce00940ec804a800f000417886dd1842094c0db81b90bee25f41948cbe800b000414b813080070c0c000c0f900060274452800d00062224003800b0d4e20cc4ee81af008a11c41c387dd00ae20ec3ff82e70e62286441887b51072204c000800f0afa18845e9816102b229fc13282d3116622c4002885d114622a403c8eeb01ce0132005c8ad008a000c007870305b20b4c0068889000e1a9c41989dd143209940ac8bd3070e11c2000c00d000e1a9c41989dd000211c41c3800f001a000c310865f00622f4a000c001001e000c32f8c1e8003000c006800b0002239400386a710621ed400781af11c2144424883a50b9a0b3a007c00f01f1) (ReplayFast.packedGroup 3 0x1fd01f20004001807d0009000e07c8003000e000c04e81a0800f000438d82210c66285c1208a60800b00040038705000603b4001800b0002001c3828a2f032e06bc007822701e2001400480170602007c127827f01d627e44dd8621002a02e407b883313ba04740098471070e30d2005c001000e000c0cb89bb145e1c140d78295001600341138025005e030a006c001000e000c517870513760a540ca832d065e00cc195830101ea2a1c5c387610de9002e00089bb145e062409d4003911200340a786a7106628640038889001a053c00180010e0a002c4e2400d800e000c000870505b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h46 h53 h58 h59 h61 h64 h91 h100 h113 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u117 := (R (R (R Z4072 u27 27) u53 53) u91 91)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1102 70),(R Z1900 u69 69),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z487,Z4044,Z487,Z487⟩,Z1386,Z2161,Z2887⟩,⟨⟨(R u7 Z695 7),Z4131,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1520,Z2371,Z3292⟩,⟨(R Z892 u66 66),(R u65 Z1679 65),(R (R Z2562 u49 49) u58 58),Z3446⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3824,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),Z1958,(R u117 Z2784 117)⟩,⟨⟨Z557,Z4062,Z557,Z557⟩,Z1418,(R Z2222 u123 123),Z3052⟩,⟨⟨Z739,Z4150,Z739,Z739⟩,Z1544,Z2392,Z3308⟩,⟨(R (R Z950 u67 67) u91 91),Z1736,(R (R Z2618 u49 49) u59 59),Z3545⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3866,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,Z2011,Z2813⟩,⟨⟨Z609,Z4081,Z609,Z609⟩,Z1465,Z2268,(R u61 (R u57 Z3112 57) 61)⟩,⟨(R Z790 u72 72),Z1589,Z2419,Z3333⟩,⟨Z997,Z1789,Z2660,Z3620⟩⟩,⟨⟨⟨Z448,Z4024,Z448,Z448⟩,Z1269,(R u121 Z2100 121),(R u117 Z2844 117)⟩,⟨⟨(R u6 Z650 6),Z4113,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1493,(R Z2326 u125 125),Z3211⟩,⟨Z856,Z1627,(R (R Z2460 u44 44) u64 64),Z3384⟩,⟨(R u117 Z1048 117),(R u100 Z1846 100),Z2686,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1113 7),(R u6 Z1924 6),Z2765⟩,⟨⟨Z507,(R (R Z4048 u27 27) u91 91),Z507,Z507⟩,Z1390,(R Z2168 u122 122),Z2899⟩,⟨⟨(R u7 Z706 7),Z4136,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1526,Z2377,Z3296⟩,⟨Z898,Z1701,Z2579,Z3491⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3829,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1158,(R u7 Z1978 7),(R u117 Z2788 117)⟩,⟨⟨Z569,(R (R Z4067 u27 27) u91 91),Z569,Z569⟩,(R Z1422 u91 91),(R u100 Z2254 100),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z758,Z4155,Z758,Z758⟩,Z1563,Z2401,Z3314⟩,⟨Z975,Z1763,(R (R Z2641 u113 113) u123 123),Z3568⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3872,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1204,(R (R Z2033 u8 8) u36 36),Z2824⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,(R Z1476 u125 125),(R (R Z2298 u41 41) u46 46),(R u61 (R Z3129 u53 53) 61)⟩,⟨(R u1 Z798 1),(R Z1611 u64 64),Z2424,Z3341⟩,⟨Z1001,(R u100 Z1829 100),Z2674,Z3642⟩⟩,⟨⟨⟨Z454,Z4029,Z454,Z454⟩,(R (R Z1293 u25 25) u58 58),(R u121 Z2107 121),Z2849⟩,⟨⟨(R u70 Z667 70),Z4117,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1506,Z2357,Z3231⟩,⟨(R Z866 u2 2),Z1633,Z2469,Z3390⟩,⟨(R u6 Z1073 6),(R u100 Z1850 100),(R u100 Z2690 100),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3787,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1127 7),(R u70 Z1941 70),Z2770⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4053,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1394,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2906⟩,⟨⟨(R u71 Z721 71),Z4140,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1531,Z2383,Z3300⟩,⟨Z911,(R u100 Z1720 100),(R (R Z2589 u113 113) u122 122),Z3505⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3858,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1176,(R u71 Z1994 71),Z2793⟩,⟨⟨Z577,(R (R Z4071 u27 27) u91 91),Z577,Z577⟩,Z1428,Z2259,Z3097⟩,⟨⟨Z772,Z4163,Z772,Z772⟩,Z1575,Z2410,Z3318⟩,⟨Z979,(R u100 Z1774 100),(R (R Z2646 u113 113) u123 123),Z3602⟩⟩,⟨⟨⟨Z424,Z3880,Z424,Z424⟩,(R Z1213 u72 72),(R u100 Z2043 100),(R u117 Z2835 117)⟩,⟨⟨(R Z627 u69 69),Z4091,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1480 u125 125),Z2307,Z3199⟩,⟨(R u65 Z830 65),Z1616,Z2430,Z3357⟩,⟨(R (R Z1027 u5 5) u53 53),(R u100 Z1836 100),Z2678,Z3661⟩⟩,⟨⟨⟨Z463,(R (R Z4033 u27 27) u91 91),Z463,Z463⟩,Z1306,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z2862⟩,⟨⟨(R u70 Z674 70),Z4122,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1511,Z2361,Z3247⟩,⟨Z875,Z1637,Z2482,Z3424⟩,⟨(R u70 Z1086 70),Z1879,Z2695,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3810,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),(R u70 Z1949 70),(R u117 Z2780 117)⟩,⟨⟨(R Z550 u44 44),Z4057,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1414,(R Z2217 u123 123),Z2910⟩,⟨⟨(R u71 Z729 71),Z4145,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1536,Z2387,Z3304⟩,⟨Z931,Z1727,Z2594,Z3515⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3862,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1186 u8 8),(R u71 Z2002 71),Z2805⟩,⟨⟨Z583,(R (R Z4076 u27 27) u91 91),Z583,Z583⟩,Z1455,(R u100 Z2264 100),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z784,Z4167,Z784,Z784⟩,(R Z1583 u91 91),Z2414,Z3323⟩,⟨Z990,(R u100 Z1780 100),Z2651,Z3613⟩⟩,⟨⟨⟨Z437,Z4015,Z437,Z437⟩,(R u121 Z1252 121),(R Z2061 u72 72),Z2839⟩,⟨⟨(R u6 Z635 6),Z4098,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1485,Z2317,(R (R Z3206 u122 122) u125 125)⟩,⟨Z845,Z1622,Z2435,Z3376⟩,⟨(R u117 Z1039 117),(R u100 Z1840 100),Z2682,Z3696⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4038,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1319 u122 122),Z2150,(R Z2880 u64 64)⟩,⟨⟨Z682,Z4126,Z682,Z682⟩,Z1516,Z2366,(R (R Z3260 u123 123) u125 125)⟩,⟨Z882,(R u1 Z1644 1),Z2486,Z3437⟩,⟨(R u70 Z1095 70),Z1889,(R u117 Z2742 117),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3764,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1103 70),Z1905,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z4045,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1387,(R Z2164 u122 122),Z2890⟩,⟨⟨(R u7 Z701 7),Z4132,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1522,Z2372,Z3293⟩,⟨(R Z894 u66 66),(R u65 Z1681 65),(R (R Z2563 u49 49) u58 58),Z3449⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3826,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R u7 Z1965 7),(R u117 Z2785 117)⟩,⟨⟨Z559,(R (R Z4063 u27 27) u91 91),Z559,Z559⟩,Z1419,(R u100 Z2251 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z749,Z4151,Z749,Z749⟩,(R Z1555 u27 27),Z2393,Z3309⟩,⟨Z951,(R Z1744 u66 66),(R Z2619 u59 59),Z3546⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3867,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1198,Z2013,Z2814⟩,⟨⟨Z610,Z4082,Z610,Z610⟩,Z1466,(R u100 Z2269 100),(R u61 (R u57 Z3117 57) 61)⟩,⟨(R Z791 u72 72),Z1595,Z2420,Z3335⟩,⟨Z998,(R Z1798 u67 67),Z2662,Z3632⟩⟩,⟨⟨⟨Z450,Z4025,Z450,Z450⟩,Z1283,(R u121 Z2102 121),(R u117 Z2845 117)⟩,⟨⟨(R Z656 u46 46),Z4114,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1494,(R Z2327 u125 125),(R u61 Z3225 61)⟩,⟨Z858,Z1628,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3385⟩,⟨(R Z1051 u69 69),(R u100 Z1847 100),(R u100 Z2687 100),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),(R u70 Z1935 70),Z2766⟩,⟨⟨Z513,Z4049,Z513,Z513⟩,Z1391,(R Z2169 u122 122),Z2900⟩,⟨⟨(R u71 Z714 71),Z4137,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1528,Z2378,Z3297⟩,⟨Z899,Z1710,Z2583,Z3498⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3830,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1163,(R u71 Z1988 71),Z2790⟩,⟨⟨Z574,(R (R Z4068 u27 27) u91 91),Z574,Z574⟩,(R Z1423 u91 91),Z2255,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z760 u8 8),Z4156,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1564,Z2404,Z3315⟩,⟨Z976,(R (R Z1768 u3 3) u36 36),(R (R Z2642 u113 113) u123 123),Z3569⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3874,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1207,(R (R Z2034 u8 8) u36 36),(R Z2832 u53 53)⟩,⟨⟨Z619,Z4087,Z619,Z619⟩,(R Z1477 u125 125),Z2303,Z3158⟩,⟨(R u65 Z821 65),(R Z1612 u64 64),Z2425,Z3351⟩,⟨Z1002,(R u100 Z1830 100),Z2675,Z3644⟩⟩,⟨⟨⟨Z457,Z4030,Z457,Z457⟩,(R Z1295 u58 58),(R u121 Z2109 121),Z2850⟩,⟨⟨(R u70 Z668 70),Z4119,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1508,Z2358,(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z868 u2 2),Z1634,Z2470,Z3410⟩,⟨(R u6 Z1074 6),(R u100 Z1851 100),Z2691,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3789,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1129 7),(R u70 Z1944 70),Z2771⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4054,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1395,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2907⟩,⟨⟨(R u71 Z723 71),Z4141,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1532,Z2384,Z3301⟩,⟨(R (R Z919 u3 3) u27 27),(R u100 Z1721 100),(R (R Z2591 u113 113) u122 122),Z3509⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3859,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1178,(R u71 Z1997 71),Z2794⟩,⟨⟨Z578,(R (R Z4073 u27 27) u91 91),Z578,Z578⟩,(R u61 Z1432 61),(R u100 Z2260 100),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z777,Z4164,Z777,Z777⟩,Z1576,Z2411,Z3319⟩,⟨Z980,(R u100 Z1775 100),Z2647,Z3603⟩⟩,⟨⟨⟨Z425,Z3881,Z425,Z425⟩,(R Z1214 u72 72),(R u100 Z2048 100),(R u117 Z2836 117)⟩,⟨⟨(R Z628 u69 69),Z4094,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1481,Z2311,Z3200⟩,⟨(R u65 Z832 65),Z1617,Z2431,Z3372⟩,⟨(R u117 Z1034 117),(R u100 Z1837 100),(R u100 Z2679 100),Z3663⟩⟩,⟨⟨⟨Z466,Z4034,Z466,Z466⟩,Z1312,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z2863⟩,⟨⟨(R u70 Z676 70),Z4123,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,Z2362,Z3257⟩,⟨Z876,Z1638,Z2483,Z3425⟩,⟨(R u70 Z1089 70),(R u117 Z1881 117),(R u117 Z2729 117),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3816,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1146 71),(R u70 Z1950 70),(R u117 Z2781 117)⟩,⟨⟨(R Z553 u44 44),Z4059,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1415,(R Z2219 u123 123),Z2911⟩,⟨⟨(R u71 Z730 71),Z4146,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1537,Z2388,Z3305⟩,⟨Z937,(R u100 Z1730 100),Z2613,Z3517⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3863,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1191,(R u71 Z2003 71),Z2806⟩,⟨⟨Z592,Z4077,Z592,Z592⟩,Z1457,Z2265,(R Z3104 u122 122)⟩,⟨(R Z786 u72 72),(R Z1585 u91 91),Z2415,Z3327⟩,⟨Z991,Z1783,Z2652,Z3615⟩⟩,⟨⟨⟨Z440,Z4016,Z440,Z440⟩,(R u121 Z1260 121),(R u121 Z2093 121),Z2840⟩,⟨⟨(R u6 Z641 6),Z4099,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1487,Z2320,(R (R Z3207 u122 122) u125 125)⟩,⟨Z849,Z1623,Z2444,Z3378⟩,⟨Z1041,(R u100 Z1841 100),(R u100 Z2683 100),Z3707⟩⟩,⟨⟨⟨Z474,Z4040,Z474,Z474⟩,(R Z1320 u122 122),Z2154,(R Z2881 u64 64)⟩,⟨⟨Z686,Z4128,Z686,Z686⟩,Z1517,Z2367,(R Z3261 u125 125)⟩,⟨Z884,(R u65 Z1670 65),Z2487,Z3439⟩,⟨(R u70 Z1097 70),(R u117 Z1890 117),(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3775,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1105,(R u6 Z1918 6),Z2753⟩,⟨⟨Z501,Z4046,Z501,Z501⟩,Z1388,(R Z2166 u122 122),Z2893⟩,⟨⟨(R u7 Z703 7),Z4133,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1523,Z2374,Z3294⟩,⟨(R Z895 u66 66),(R Z1687 u113 113),(R (R Z2565 u49 49) u58 58),Z3456⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3827,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1155 71),(R u7 Z1967 7),(R u117 Z2786 117)⟩,⟨⟨Z560,(R (R Z4064 u27 27) u91 91),Z560,Z560⟩,Z1420,Z2252,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z752,Z4152,Z752,Z752⟩,(R Z1560 u27 27),Z2394,Z3310⟩,⟨Z952,Z1746,Z2626,Z3564⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3868,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1200,Z2019,Z2815⟩,⟨⟨Z613,Z4083,Z613,Z613⟩,Z1468,Z2272,(R u61 (R u57 Z3118 57) 61)⟩,⟨Z792,(R Z1609 u64 64),Z2421,Z3337⟩,⟨Z999,(R u100 Z1827 100),Z2665,Z3633⟩⟩,⟨⟨⟨Z451,Z4026,Z451,Z451⟩,(R (R Z1291 u25 25) u58 58),(R u121 Z2104 121),(R u117 Z2846 117)⟩,⟨⟨(R u70 Z661 70),Z4115,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1496,(R Z2328 u125 125),(R u61 Z3226 61)⟩,⟨Z860,Z1629,Z2464,Z3386⟩,⟨Z1057,(R u100 Z1848 100),Z2688,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3783,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z2767⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4050,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1392,Z2170,Z2902⟩,⟨⟨(R u71 Z717 71),Z4138,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1529,Z2381,Z3298⟩,⟨Z902,(R (R Z1715 u2 2) u36 36),Z2586,Z3500⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3831,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1170,(R u71 Z1991 71),Z2791⟩,⟨⟨Z575,(R (R Z4069 u27 27) u91 91),Z575,Z575⟩,(R Z1424 u91 91),(R u100 Z2257 100),Z3095⟩,⟨⟨Z766,Z4157,Z766,Z766⟩,Z1569,Z2408,Z3316⟩,⟨Z977,(R (R Z1769 u3 3) u36 36),(R Z2643 u113 113),Z3570⟩⟩,⟨⟨⟨Z417,Z3875,Z417,Z417⟩,(R Z1210 u72 72),(R u100 Z2038 100),(R u117 Z2833 117)⟩,⟨⟨Z622,Z4088,Z622,Z622⟩,(R Z1478 u125 125),Z2304,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R u65 Z824 65),(R Z1613 u64 64),Z2427,Z3352⟩,⟨Z1003,(R u100 Z1831 100),(R u100 Z2676 100),Z3645⟩⟩,⟨⟨⟨Z459,Z4031,Z459,Z459⟩,Z1300,Z2112,Z2857⟩,⟨⟨(R u70 Z670 70),Z4120,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1509,Z2359,Z3245⟩,⟨Z872,Z1635,Z2472,Z3412⟩,⟨(R u6 Z1076 6),Z1852,(R u100 Z2692 100),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3792,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1139 71),(R u70 Z1946 70),(R Z2777 u53 53)⟩,⟨⟨Z527,Z4055,Z527,Z527⟩,Z1412,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2908⟩,⟨⟨(R u71 Z726 71),Z4143,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1533,Z2385,Z3302⟩,⟨Z925,(R u100 Z1722 100),(R (R Z2592 u113 113) u122 122),Z3510⟩⟩,⟨⟨⟨Z368,Z3860,Z368,Z368⟩,Z1181,(R u71 Z1999 71),Z2796⟩,⟨⟨Z579,(R (R Z4074 u27 27) u91 91),Z579,Z579⟩,(R u61 Z1444 61),Z2262,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z778,Z4165,Z778,Z778⟩,(R Z1581 u91 91),Z2412,Z3320⟩,⟨Z985,(R u100 Z1777 100),Z2648,Z3610⟩⟩,⟨⟨⟨Z428,Z3882,Z428,Z428⟩,(R u121 Z1249 121),(R u100 Z2049 100),Z2837⟩,⟨⟨(R Z631 u69 69),Z4095,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1482,Z2313,Z3204⟩,⟨(R u65 Z835 65),Z1620,Z2432,Z3373⟩,⟨Z1035,(R u100 Z1838 100),Z2680,Z3670⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4035,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1317 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2869⟩,⟨⟨(R u70 Z677 70),Z4124,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,Z2363,(R (R Z3258 u123 123) u125 125)⟩,⟨Z878,Z1639,Z2484,Z3427⟩,⟨(R u70 Z1091 70),(R u117 Z1884 117),(R u117 Z2730 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3817,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1148 71),(R u70 Z1951 70),(R u117 Z2782 117)⟩,⟨⟨Z554,Z4060,Z554,Z554⟩,Z1416,(R Z2220 u123 123),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z732 71),Z4147,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1538,Z2389,Z3306⟩,⟨(R (R Z945 u67 67) u91 91),(R u100 Z1731 100),(R (R Z2615 u49 49) u59 59),Z3521⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3864,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1193,(R u71 Z2004 71),Z2811⟩,⟨⟨(R Z601 u5 5),Z4079,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1460,(R u100 Z2266 100),(R u61 (R u57 Z3106 57) 61)⟩,⟨(R Z787 u72 72),(R Z1586 u91 91),Z2416,Z3328⟩,⟨Z992,Z1784,Z2654,Z3616⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4017 u27 27) u91 91),(R Z442 u2 2),(R Z442 u2 2)⟩,(R u121 Z1261 121),(R u121 Z2096 121),Z2841⟩,⟨⟨(R u6 Z644 6),Z4100,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1488,(R Z2323 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨Z852,Z1624,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3380⟩,⟨(R u117 Z1043 117),(R u100 Z1842 100),Z2684,Z3708⟩⟩,⟨⟨⟨Z478,Z4041,Z478,Z478⟩,(R Z1321 u122 122),Z2156,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z688 7),Z4129,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1518,Z2368,(R (R Z3263 u123 123) u125 125)⟩,⟨Z886,(R u65 Z1673 65),Z2541,Z3441⟩,⟨(R u70 Z1099 70),(R u117 Z1892 117),(R (R u117 (R Z2748 u113 113) 117) u125 125),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1110,(R u6 Z1921 6),Z2764⟩,⟨⟨Z504,Z4047,Z504,Z504⟩,Z1389,(R Z2167 u122 122),Z2896⟩,⟨⟨(R u7 Z704 7),Z4134,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1525,Z2376,Z3295⟩,⟨(R Z896 u66 66),Z1693,(R Z2567 u58 58),Z3472⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3828,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1156 71),(R u7 Z1976 7),(R u117 Z2787 117)⟩,⟨⟨Z566,(R (R Z4066 u27 27) u91 91),Z566,Z566⟩,Z1421,Z2253,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z755,Z4154,Z755,Z755⟩,Z1562,Z2395,Z3311⟩,⟨Z973,Z1760,Z2639,Z3566⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3870,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1202,Z2025,Z2823⟩,⟨⟨Z616,Z4084,Z616,Z616⟩,Z1471,Z2276,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u1 Z795 1),(R Z1610 u64 64),Z2422,Z3339⟩,⟨Z1000,(R u100 Z1828 100),(R Z2673 u36 36),Z3641⟩⟩,⟨⟨⟨Z453,Z4028,Z453,Z453⟩,(R (R Z1292 u25 25) u58 58),(R u121 Z2106 121),(R u117 Z2847 117)⟩,⟨⟨(R u70 Z664 70),Z4116,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1505,Z2356,(R u61 Z3227 61)⟩,⟨Z863,Z1632,Z2467,Z3388⟩,⟨(R u6 Z1069 6),(R u100 Z1849 100),(R u100 Z2689 100),Z3716⟩⟩⟩,⟨⟨⟨⟨Z141,Z3784,Z141,Z141⟩,(R u7 Z1120 7),(R u70 Z1940 70),Z2768⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4052,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1393,Z2188,Z2903⟩,⟨⟨(R u71 Z720 71),Z4139,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1530,Z2382,Z3299⟩,⟨Z905,(R (R Z1716 u2 2) u36 36),(R (R Z2588 u113 113) u122 122),Z3501⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3854,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1172,(R u71 Z1993 71),Z2792⟩,⟨⟨Z576,(R (R Z4070 u27 27) u91 91),Z576,Z576⟩,(R Z1426 u91 91),(R u100 Z2258 100),Z3096⟩,⟨⟨Z771,Z4162,Z771,Z771⟩,Z1570,Z2409,Z3317⟩,⟨Z978,(R u100 Z1773 100),(R (R Z2644 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨Z421,Z3876,Z421,Z421⟩,(R Z1212 u72 72),(R u100 Z2042 100),(R u117 Z2834 117)⟩,⟨⟨Z625,Z4089,Z625,Z625⟩,(R Z1479 u125 125),Z2306,Z3198⟩,⟨(R u65 Z826 65),Z1615,Z2429,Z3353⟩,⟨Z1004,(R u100 Z1833 100),Z2677,Z3651⟩⟩,⟨⟨⟨Z460,Z4032,Z460,Z460⟩,Z1303,Z2117,Z2859⟩,⟨⟨(R u70 Z673 70),Z4121,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1510,Z2360,Z3246⟩,⟨Z873,Z1636,Z2478,Z3415⟩,⟨(R u6 Z1077 6),(R (R Z1875 u5 5) u53 53),(R u100 Z2693 100),Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3799,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1142 71),(R u70 Z1947 70),(R Z2778 u53 53)⟩,⟨⟨Z532,Z4056,Z532,Z532⟩,Z1413,Z2214,Z2909⟩,⟨⟨(R u71 Z727 71),Z4144,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,Z2386,Z3303⟩,⟨Z928,Z1724,(R Z2593 u122 122),Z3512⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3861,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1184 u8 8),(R u71 Z2000 71),Z2797⟩,⟨⟨Z580,(R (R Z4075 u27 27) u91 91),Z580,Z580⟩,(R Z1449 u25 25),(R u100 Z2263 100),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z781,Z4166,Z781,Z781⟩,(R Z1582 u91 91),Z2413,Z3321⟩,⟨Z986,(R u100 Z1778 100),Z2649,Z3611⟩⟩,⟨⟨⟨Z431,Z3883,Z431,Z431⟩,(R u121 Z1251 121),(R u100 Z2054 100),Z2838⟩,⟨⟨Z633,Z4096,Z633,Z633⟩,Z1483,Z2315,(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z840 u113 113),Z1621,Z2433,Z3375⟩,⟨(R u117 Z1037 117),(R u100 Z1839 100),(R u100 Z2681 100),Z3690⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4037,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1318 u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2875⟩,⟨⟨(R u70 Z679 70),Z4125,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1514,Z2365,(R (R Z3259 u123 123) u125 125)⟩,⟨Z880,Z1640,Z2485,Z3430⟩,⟨(R u70 Z1093 70),(R u117 Z1886 117),(R u117 Z2736 117),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),Z1952,(R u117 Z2783 117)⟩,⟨⟨Z555,Z4061,Z555,Z555⟩,Z1417,(R Z2221 u123 123),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z735,Z4149,Z735,Z735⟩,Z1543,Z2390,Z3307⟩,⟨(R (R Z949 u67 67) u91 91),(R u100 Z1733 100),(R (R Z2616 u49 49) u59 59),Z3524⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3865,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1194,Z2005,Z2812⟩,⟨⟨(R Z602 u5 5),Z4080,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1462,(R u100 Z2267 100),(R u61 (R u57 Z3111 57) 61)⟩,⟨(R Z789 u72 72),Z1587,Z2418,Z3331⟩,⟨Z995,Z1786,Z2658,Z3619⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4018,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1263 u91 91),(R u121 Z2098 121),(R u117 Z2843 117)⟩,⟨⟨(R u6 Z647 6),Z4101,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1492,(R Z2325 u125 125),(R Z3210 u122 122)⟩,⟨Z854,Z1626,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3382⟩,⟨(R u117 Z1045 117),(R u100 Z1844 100),(R u100 Z2685 100),Z3710⟩⟩,⟨⟨⟨Z481,Z4042,Z481,Z481⟩,Z1375,Z2158,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z691 7),Z4130,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1519,Z2369,Z3291⟩,⟨Z889,(R u65 Z1675 65),Z2560,Z3445⟩,⟨(R u70 Z1100 70),(R u117 Z1895 117),(R (R u117 Z2750 117) u125 125),Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
