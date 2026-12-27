import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304224751857) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 2031736) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595480224) (lf 1144036915530088606)) (node (node (lf 117110136316053) (lf 3359011) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 136905372803301)) (node (node (lf 120409073901723) (lf 3424597) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119913) (lf 16040714443) (lf 17114734831)) (node (node (lf 6644129827) (lf 3391869) (lf 6644129827) (lf 6644129827)) (lf 106115557187741) (lf 136903762043033) (lf 25233924152))) (node (node (node (lf 13423149193) (lf 3326211) (lf 13423149193) (lf 13423149193)) (node (lf 11745468587) (lf 117660629778496) (lf 11745468587) (lf 11745468587)) (lf 55531042021443) (lf 55531981545509)) (node (node (lf 117657945956498) (lf 3260715) (lf 117657945956498) (lf 117657945956498)) (lf 106114751783085) (lf 114912455598217) (lf 16040960203)) (node (node (lf 499741) (lf 3440993) (lf 499741) (lf 499741)) (lf 864792845361676440) (lf 131955422773452) (lf 1974385)) (node (node (lf 55528894341157) (lf 102264782405656) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697948) (lf 122610245001371) (lf 8523849851))) (node (node (node (lf 1543675923) (lf 3260685) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 139651399532616) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 61029808365607)) (node (node (lf 101715094462613) (lf 3522875) (lf 101715094462613) (lf 101715094462613)) (lf 3959840803) (lf 13758980291) (lf 68726792429613)) (node (node (lf 4228112407) (lf 3457383) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 46734814781461) (lf 141303419347153)) (node (node (lf 1026919682362613922) (lf 109962437656616) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 106115691405471) (lf 1024077) (lf 140754468831420))) (node (node (node (lf 29138736029715) (lf 3211543) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (lf 12027736550504854511682) (lf 135805189808295)) (node (node (lf 7969822190145161576584) (lf 3342661) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608667668) (lf 15906513101) (lf 139104396091597)) (node (node (lf 4362346525) (lf 3359091) (lf 4362346525) (lf 4362346525)) (lf 33539064504349) (lf 135804653084887) (lf 679987)) (node (node (lf 26940786663461) (lf 119858847760436) (lf 26940786663461) (lf 26940786663461)) (lf 11806208974138999439392) (lf 69825364451415) (lf 141304358756543)))) (node (node (node (node (lf 1335443) (lf 1157564759124410608) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 109963645616186) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 778273)) (node (node (lf 954862087519248530) (lf 3309861) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737416622121) (lf 139654889193596) (lf 35737416622121) (lf 35737416622121)) (lf 1477224663142154248) (lf 136904835899561)) (node (node (lf 981886983818403986) (lf 3359063) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023577) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 12013838499) (lf 3506557) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 136903761928345) (lf 136905775456473))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 12550791339) (lf 131954281152576) (lf 12550791339) (lf 12550791339)) (lf 11953868503918762827842) (lf 1603336999258325028)) (node (node (lf 18143619768341) (lf 3211569) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607919) (lf 128107668971721) (lf 15973843146)) (node (node (lf 10805813397) (lf 3539297) (lf 10805813397) (lf 10805813397)) (lf 1116998273120665752) (lf 6107603027) (lf 62129722499121)) (node (node (lf 95119098552483) (lf 117657945423896) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 14698496154) (lf 8523833403))) (node (node (node (lf 3422740499) (lf 3211535) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 126458065109076) (lf 12684992683) (lf 12684992683)) (lf 1026937276964839618) (lf 1612345298024710182)) (node (node (lf 119307280507017) (lf 3277119) (lf 119307280507017) (lf 119307280507017)) (lf 12148170899) (lf 14698537163) (lf 16175177957)) (node (node (lf 12819112095) (lf 3309933) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 14497259716) (lf 141303419117745)) (node (node (lf 56628003282983) (lf 125355600674856) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 12839492371139302883356) (lf 69827243532351))) (node (node (node (lf 46732801155093) (lf 3473689) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 138553095848026) (lf 4228243495) (lf 4228243495)) (lf 118211393167559) (lf 1108013067185733798)) (node (node (lf 50031738740763) (lf 3375433) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447573) (lf 5436465223) (lf 9298240007367613317292)) (node (node (lf 106113677910169) (lf 3375481) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 135804653068439) (lf 17114800375)) (node (node (lf 26940786647049) (lf 136351522422836) (lf 26940786647049) (lf 26940786647049)) (lf 106115691323553) (lf 69825364418639) (lf 140203773386943)))) (node (node (node (node (lf 1122313) (lf 1157563659344281792) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 125356808634426) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 6913040483)) (node (node (lf 47830836371475) (lf 3408169) (lf 47830836371475) (lf 47830836371475)) (lf 62125695672361) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 1946378261) (lf 3490135) (lf 1946378261) (lf 1946378261)) (lf 136902151184565) (lf 5436448841) (lf 17114718439)) (node (node (lf 801734203301724323) (lf 3408255) (lf 801734203301724323) (lf 801734203301724323)) (lf 106115557138589) (lf 1117012018962432152) (lf 141303956185273))) (node (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 116561655005256) (lf 3288703019) (lf 3288703019)) (lf 117111478853827) (lf 130307766132901)) (node (node (lf 18143619751945) (lf 3424565) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607913) (lf 8560226109437932765320) (lf 15973564586)) (node (node (lf 1302559) (lf 3391845) (lf 1302559) (lf 1302559)) (lf 94902964506261946789871642) (lf 5839151171) (lf 1657386792661942320)) (node (node (lf 125905692565667) (lf 131951596797976) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956079) (lf 1024091) (lf 8389500989))) (node (node (node (lf 10134659219) (lf 3326223) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 139652204838996) (lf 15906250925) (lf 15906250925)) (lf 47833655337027) (lf 131407277777095)) (node (node (lf 119307817394325) (lf 3408193) (lf 119307817394325) (lf 119307817394325)) (lf 1482805) (lf 663629) (lf 16980484325)) (node (node (lf 14966579355) (lf 3309935) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 14295793812) (lf 9445818464107209818288)) (node (node (lf 96218610196643) (lf 138549740404776) (lf 96218610196643) (lf 96218610196643)) (lf 1144019321196232862) (lf 8523604059) (lf 1720444884831944766))) (node (node (node (lf 86321931657363) (lf 3195163) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 136354743648356) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 128108608659657)) (node (node (lf 87421711769747) (lf 3490121) (lf 87421711769747) (lf 87421711769747)) (lf 828761849185206420) (lf 7449731143) (lf 62129856897071)) (node (node (lf 105563922088088) (lf 3473785) (lf 105563922088088) (lf 105563922088088)) (lf 68723839311901) (lf 1108007568621101206) (lf 17114783959)) (node (node (lf 10920724719606218129416) (lf 1572928) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115557105825) (lf 140202699612375) (lf 1153061708313116862)))) (node (node (node (node (lf 145140367032329) (lf 3219847) (lf 145140367032329) (lf 145140367032329)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 6913024035)) (node (node (lf 118207768879251) (lf 3522857) (lf 118207768879251) (lf 118207768879251)) (lf 11216124826914795126824) (lf 114912455614601) (lf 8855486620552901755048)) (node (node (lf 4093911069) (lf 3162463) (lf 4093911069) (lf 4093911069)) (lf 106115288604825) (lf 114912858317001) (lf 17114718383)) (node (node (lf 55528894275619) (lf 3539327) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 8255168603) (lf 1153058410315186360))) (node (node (node (lf 1695903) (lf 3326217) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 126457259802696) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 129757943210148)) (node (node (lf 10330428896601853558792) (lf 3359035) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1466419) (lf 1663051) (lf 62129722662957)) (node (node (lf 6375612447) (lf 3539301) (lf 6375612447) (lf 6375612447)) (lf 94905178115550791936065562) (lf 102157552558725185994768402) (lf 132507192074417)) (node (node (lf 125906229469349) (lf 98967321215016) (lf 125906229469349) (lf 125906229469349)) (lf 11732417495893935505438) (lf 8389353501) (lf 140754468831420))) (node (node (node (lf 12013723795) (lf 3195157) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 131955757547606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687883331) (lf 128108608413863)) (node (node (lf 6789122479188201341064) (lf 3522881) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782372) (lf 14027432139) (lf 16980484269)) (node (node (lf 8191210140627843104918) (lf 3441009) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026797) (lf 1540282755446358038) (lf 1007699)) (node (node (lf 95668787273890) (lf 105565196386356) (lf 95668787273890) (lf 95668787273890)) (lf 11806208975238779568176) (lf 6376054815) (lf 141304358953183))) (node (node (node (lf 117108525670547) (lf 3211553) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 136354877866086) (lf 11745452199) (lf 11745452199)) (lf 1035941177416278210) (lf 132506789404841)) (node (node (lf 120407060603027) (lf 3162451) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542185) (lf 14966989007) (lf 69826438291503)) (node (node (lf 2885984291) (lf 3187075) (lf 2885984291) (lf 2885984291)) (lf 95509714830349899919622172) (lf 136903762043093) (lf 3080313)) (node (node (lf 128104447402149) (lf 1785946) (lf 128104447402149) (lf 128104447402149)) (lf 141300197630113) (lf 140202699579599) (lf 141304359002305))))) (node (node (node (node (node (lf 548883) (lf 141304224751809) (lf 548883) (lf 548883)) (node (lf 128104984289445) (lf 2064508) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933327044768) (lf 1144036915530023070)) (node (node (lf 117110136348821) (lf 3178789) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 1477224663142154308) (lf 132506789388489)) (node (node (lf 120409073868947) (lf 3473749) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119897) (lf 14966972615) (lf 16175194319)) (node (node (lf 87650737709102135901454371) (lf 3416479) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472891) (lf 136903762026697) (lf 141303956300009))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 11611234467) (lf 119859653066816) (lf 11611234467) (lf 11611234467)) (lf 55530505183301) (lf 59930162274341)) (node (node (lf 117658348617879) (lf 3309867) (lf 117658348617879) (lf 117658348617879)) (lf 132503030849709) (lf 128107668906181) (lf 16040960171)) (node (node (lf 10805813403) (lf 3473761) (lf 10805813403) (lf 10805813403)) (lf 1116998273120764072) (lf 131955422773448) (lf 62129856946257)) (node (node (lf 10773132750418941878306) (lf 105563317338136) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 9298023808194401632412) (lf 14899962058) (lf 8389615707))) (node (node (node (lf 1812111379) (lf 3293453) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 117661971955796) (lf 7315365933) (lf 7315365933)) (lf 954875284611965122) (lf 61029808136231)) (node (node (lf 119307280507029) (lf 3277117) (lf 119307280507029) (lf 119307280507029)) (lf 3959840787) (lf 14698520779) (lf 13429734148748914294828)) (node (node (lf 6375858207) (lf 3506535) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 5704818709) (lf 141303419347121)) (node (node (lf 1026919682631049378) (lf 116559507521576) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200686117051) (lf 1024029) (lf 2089087))) (node (node (node (lf 46730922074131) (lf 3277079) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (lf 113812943986883) (lf 1108016365787996358)) (node (node (lf 7969822190145161560200) (lf 3211591) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973740197) (lf 15906480325) (lf 139104396091565)) (node (node (lf 4362346521) (lf 3391859) (lf 4362346521) (lf 4362346521)) (lf 68723570860085) (lf 119311441649815) (lf 1666398938913718322)) (node (node (lf 31338833174565) (lf 125356405981236) (lf 31338833174565) (lf 31338833174565)) (lf 106115691421873) (lf 52232909938719) (lf 140204310388959)))) (node (node (node (node (lf 1597587) (lf 1157564759124410560) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 116560715481146) (lf 128104984289417) (lf 128104984289417)) (lf 5570601027) (lf 6376005665)) (node (node (lf 1237015) (lf 3211559) (lf 1237015) (lf 1237015)) (lf 62125695688745) (lf 1477224663142137864) (lf 128108474212521)) (node (node (lf 981886983952621714) (lf 3408215) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279021593) (lf 1712209) (lf 132507192058031)) (node (node (lf 11476983971) (lf 3539325) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 1117012018962530504) (lf 136905775456441))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (node (lf 12550758563) (lf 136352327729216) (lf 12550758563) (lf 12550758563)) (lf 11953940561512800755778) (lf 13134568224772871192612)) (node (node (lf 13745439023113) (lf 3309873) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 128107668906121) (lf 15973843114)) (node (node (lf 12684894365) (lf 3195235) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 5704933443) (lf 1657386792662171728)) (node (node (lf 99517145063587) (lf 119856968712216) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244527) (lf 122060489179290) (lf 8255135803))) (node (node (node (lf 5570224147) (lf 3244303) (lf 5570224147) (lf 5570224147)) (node (lf 15906218155) (lf 131955623329876) (lf 15906218155) (lf 15906218155)) (lf 1026937276964864197) (lf 1612349146650951718)) (node (node (lf 119309428007063) (lf 3309887) (lf 119309428007063) (lf 119309428007063)) (lf 12550824099) (lf 14698504387) (lf 16980517101)) (node (node (lf 14966595743) (lf 3342701) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 118761551593620) (lf 9445818464107210014928)) (node (node (lf 56628003266595) (lf 126455112319016) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 1826911) (lf 69826438225983))) (node (node (node (lf 46732801187861) (lf 3490073) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 139652607492186) (lf 7449468967) (lf 7449468967)) (lf 127007486189767) (lf 1108016365720617126)) (node (node (lf 50031738707987) (lf 3408201) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 6376005711) (lf 1957999)) (node (node (lf 106113677893785) (lf 3408249) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 135804116066455) (lf 16712130791)) (node (node (lf 10920724719606218145828) (lf 138550545711156) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744817) (lf 69825364418591) (lf 1153061708850118878)))) (node (node (node (node (lf 40134926082057) (lf 3162371) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 126456320278586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644359235) (lf 6778806339)) (node (node (lf 1252017190694215698) (lf 3424553) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 62126769446957) (lf 110514274869385) (lf 136904835670185)) (node (node (lf 4093878299) (lf 3539287) (lf 4093878299) (lf 4093878299)) (lf 101716973658265) (lf 7583965261) (lf 16040911055)) (node (node (lf 1351717) (lf 3441023) (lf 1351717) (lf 1351717)) (lf 139101174472885) (lf 1117012018828214424) (lf 141303956054201))) (node (node (node (lf 647199) (lf 3211529) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 117661166649416) (lf 3020251173) (lf 3020251173)) (lf 125907571876035) (lf 128108474179749)) (node (node (lf 31338296188949) (lf 3473717) (lf 31338296188949) (lf 31338296188949)) (lf 864788446912544936) (lf 8560262138234951729288) (lf 1941613)) (node (node (lf 2214846491) (lf 3424613) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665770) (lf 5839151123) (lf 1657386792527724592)) (node (node (lf 125906229436579) (lf 136349643374616) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956063) (lf 745501) (lf 1711436586065690684))) (node (node (node (lf 10403094675) (lf 3358995) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 119861129461846) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 131407277777063)) (node (node (lf 119307280490633) (lf 3440961) (lf 119307280490633) (lf 119307280490633)) (lf 29140480991253) (lf 630853) (lf 15906676941)) (node (node (lf 12819095703) (lf 3342703) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 118761551593620) (lf 9445818464106941382832)) (node (node (lf 127004935774371) (lf 139649252048936) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 6376087583) (lf 14093884496544365527102))) (node (node (node (lf 99516071190675) (lf 3244315) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 128108608659625)) (node (node (lf 102815008792731) (lf 3539273) (lf 102815008792731) (lf 102815008792731)) (lf 846776247694688404) (lf 7449862223) (lf 69826572574799)) (node (node (lf 105563922071704) (lf 3506553) (lf 105563922071704) (lf 105563922071704)) (lf 68723570810925) (lf 1108004270018969750) (lf 16577781975)) (node (node (lf 97318121824421) (lf 1638472) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728433) (lf 122610245099679) (lf 1148553160883421374)))) (node (node (node (node (lf 110512261243017) (lf 3227907) (lf 110512261243017) (lf 110512261243017)) (node (lf 32438613270563) (lf 139650460008506) (lf 32438613270563) (lf 32438613270563)) (lf 111063963566275) (lf 13060754226330580041762)) (node (node (lf 118208171548823) (lf 3162411) (lf 118208171548823) (lf 118208171548823)) (lf 11216124835161333678124) (lf 128107668906183) (lf 9150634525732254580904)) (node (node (lf 270365) (lf 3318163) (lf 270365) (lf 270365)) (lf 136902151184553) (lf 132505178595529) (lf 140203773452495)) (node (node (lf 29140078370853) (lf 92369177608216) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 6376087579) (lf 1153058410315055288))) (node (node (node (lf 1695919) (lf 3178765) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 131954818023496) (lf 4094042157) (lf 4094042157)) (lf 117111747322053) (lf 127558718357668)) (node (node (lf 10330428900450345598984) (lf 3391803) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3959857203) (lf 113813212455107) (lf 68727060930637)) (node (node (lf 2080595991) (lf 3359079) (lf 2080595991) (lf 2080595991)) (lf 94905178124557991190806554) (lf 1744981) (lf 141303419363537)) (node (node (lf 125906229502117) (lf 1376296) (lf 125906229502117) (lf 125906229502117)) (lf 11732696719620923834398) (lf 696397) (lf 17181941948))) (node (node (node (lf 12013756563) (lf 3227925) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (lf 56630687948871) (lf 135805726941383)) (node (node (lf 7969714099905612644488) (lf 3547567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608782356) (lf 13758980293) (lf 139104396091621)) (node (node (lf 1318945) (lf 3457393) (lf 1318945) (lf 1318945)) (lf 35738222026781) (lf 1540278906820018198) (lf 1007667)) (node (node (lf 126455515512999) (lf 109963242962996) (lf 126455515512999) (lf 126455515512999)) (lf 11806208975238779568160) (lf 8523604047) (lf 141304358953151))) (node (node (node (lf 117110136283283) (lf 3244321) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 138553901154406) (lf 12819226795) (lf 12819226795)) (lf 1035945575462789314) (lf 136904835915977)) (node (node (lf 120409073885339) (lf 3277139) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542169) (lf 16040730831) (lf 13503521126143398363182)) (node (node (lf 6644080675) (lf 3219847) (lf 6644080675) (lf 6644080675)) (lf 95509714816837451367415836) (lf 119311441764505) (lf 25233924152)) (node (node (lf 128104984289447) (lf 1867876) (lf 128104984289447) (lf 128104984289447)) (lf 7121298999747529801888) (lf 140202699579551) (lf 141304358969585))))) (node (node (node (node (node (lf 548899) (lf 141304224686273) (lf 548899) (lf 548899)) (node (lf 101716168319113) (lf 2080894) (lf 101716168319113) (lf 101716168319113)) (lf 9445602263833815416992) (lf 1144036915261587614)) (node (node (lf 810733705035423890) (lf 3195173) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101424440460528091144) (lf 132506789388457)) (node (node (lf 837756402579759250) (lf 3490133) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953443865) (lf 16040714439) (lf 16175194287)) (node (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 119311307448473) (lf 141303956299993))) (node (node (node (lf 630829) (lf 3416479) (lf 630829) (lf 630829)) (node (lf 12550774955) (lf 125357211287616) (lf 12550774955) (lf 12550774955)) (lf 55531042054213) (lf 1603340847750594628)) (node (node (lf 117658348609682) (lf 3457327) (lf 117658348609682) (lf 117658348609682)) (lf 106114751783081) (lf 119310502109321) (lf 15906463915)) (node (node (lf 10537361557) (lf 3490145) (lf 10537361557) (lf 10537361557)) (lf 1116998273120764056) (lf 131955422757064) (lf 62129856946225)) (node (node (lf 10773348923201055662114) (lf 109961363914776) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9298010295745849426076) (lf 14899962010) (lf 8389615675))) (node (node (node (lf 5570207763) (lf 3326221) (lf 5570207763) (lf 5570207763)) (node (lf 11879686315) (lf 119860995244116) (lf 11879686315) (lf 11879686315)) (lf 1026932878649893058) (lf 1612349146651181126)) (node (node (lf 119307817394327) (lf 3309885) (lf 119307817394327) (lf 119307817394327)) (lf 12550840499) (lf 120410416439491) (lf 13429788193594314162220)) (node (node (lf 10805829787) (lf 3178861) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 1531270608053633044) (lf 141303419314385)) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 8389304397) (lf 69827243663455))) (node (node (node (lf 46732801122323) (lf 3375385) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 131956025983066) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 1108016365787996326)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (lf 103915996995749) (lf 1062963875027697860) (lf 139104127590605)) (node (node (lf 10625612834976808796184) (lf 3424627) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570860077) (lf 135804250415255) (lf 2023603)) (node (node (lf 26940786663433) (lf 126455917625396) (lf 26940786663433) (lf 26940786663433)) (lf 106115691421857) (lf 69825364451407) (lf 140204310388927)))) (node (node (node (node (lf 1597603) (lf 1157564759124345024) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 117660227125306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 663585)) (node (node (lf 47830433718291) (lf 3227943) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446959) (lf 114912455614661) (lf 136905372803273)) (node (node (lf 1286173) (lf 3424599) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 5436465225) (lf 140203907735759)) (node (node (lf 12013854883) (lf 3359103) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 977398781112287384) (lf 136905775325369))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 138551351017536) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953940565911115702338) (lf 1603340847750348836)) (node (node (lf 31337759301653) (lf 3375413) (lf 31337759301653) (lf 31337759301653)) (lf 132503030833321) (lf 8560262142083443769540) (lf 130857723052202)) (node (node (lf 12684861589) (lf 3309923) (lf 12684861589) (lf 12684861589)) (lf 67624193466427) (lf 5704933395) (lf 1657386792662171696)) (node (node (lf 125905424130211) (lf 125354526933016) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244511) (lf 745557) (lf 13946306041455445753914))) (node (node (node (lf 5570256915) (lf 3260687) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 136353669906516) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 13208364209366475784230)) (node (node (lf 88520954912905) (lf 3350935) (lf 88520954912905) (lf 88520954912905)) (lf 12550824083) (lf 981897982156300482) (lf 16175177933)) (node (node (lf 10671579287) (lf 3162479) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 14497259668) (lf 9445818464107210014896)) (node (node (lf 1324083581899038754) (lf 131952670539816) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 864796144299262110) (lf 6376087639) (lf 1720444884832075870))) (node (node (node (lf 10182981046451145187346) (lf 3522841) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449600047) (lf 126459138850916) (lf 7449600047) (lf 7449600047)) (lf 127008023060679) (lf 132506789404901)) (node (node (lf 10404224882845128286226) (lf 3424585) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571364) (lf 7449747535) (lf 69826572574823)) (node (node (lf 88521290514584) (lf 3424633) (lf 88521290514584) (lf 88521290514584)) (lf 68723839311925) (lf 1108007568621101254) (lf 16712130775)) (node (node (lf 10920724715757726105608) (lf 139650057355316) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197744801) (lf 105785658223678075989245982) (lf 1153061708850118846)))) (node (node (node (node (lf 145138219417609) (lf 3187075) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560118009301034123400) (lf 131953878499386) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 6778806307)) (node (node (lf 1252047977422446610) (lf 3457321) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 62126769446953) (lf 119311039013063) (lf 9150666052579048063176)) (node (node (lf 237595) (lf 3391835) (lf 237595) (lf 237595)) (lf 136901614280873) (lf 7583965257) (lf 16040911023)) (node (node (lf 29139809902627) (lf 3473791) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 1794139) (lf 136904835801273))) (node (node (node (lf 148439304618014) (lf 3227913) (lf 148439304618014) (lf 148439304618014)) (node (lf 4094009387) (lf 119860189937736) (lf 4094009387) (lf 4094009387)) (lf 117111747289283) (lf 130307497435301)) (node (node (lf 10330320810210796666888) (lf 3506485) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1080961229026328744) (lf 8560262142083443769480) (lf 68727060930661)) (node (node (lf 2214846487) (lf 3457381) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550665754) (lf 6107586627) (lf 141303419363561)) (node (node (lf 99517413531813) (lf 138548666662936) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 8389353557) (lf 141304224653501))) (node (node (node (lf 12013707411) (lf 3391763) (lf 12013707411) (lf 12013707411)) (node (lf 15906218149) (lf 125358687682646) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 135805324288199)) (node (node (lf 119309428007061) (lf 3473729) (lf 119309428007061) (lf 119309428007061)) (lf 31339638464533) (lf 7315497029) (lf 15906676909)) (node (node (lf 14966579351) (lf 3375473) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 1761367) (lf 9445818463007429755056)) (node (node (lf 127005338443943) (lf 1474612) (lf 127005338443943) (lf 127005338443943)) (lf 35738356228129) (lf 6376054863) (lf 1720444884026638398))) (node (node (node (lf 117108257235091) (lf 3277083) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 136905372803303)) (node (node (lf 120407194837147) (lf 3211601) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 14027448523) (lf 69826572574767)) (node (node (lf 1335331) (lf 3539321) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 1108007568553853078) (lf 1144050661371723990)) (node (node (lf 101716168335525) (lf 1736788) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728417) (lf 140202699612367) (lf 141304359002361)))) (node (node (node (node (lf 11275534473) (lf 3285391) (lf 11275534473) (lf 11275534473)) (node (lf 1342097980676988962) (lf 109964048269376) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1613893) (lf 1876069)) (node (node (lf 118208171532435) (lf 3195179) (lf 118208171532435) (lf 118208171532435)) (lf 11216124835161333661736) (lf 119311039013061) (lf 9150666052579047833768)) (node (node (lf 4093878293) (lf 3375457) (lf 4093878293) (lf 4093878293)) (lf 136902151184537) (lf 132505178579145) (lf 140203773452463)) (node (node (lf 55528357437477) (lf 98966247473176) (lf 55528357437477) (lf 55528357437477)) (lf 7084401006900703232156) (lf 6107586587) (lf 1121531562716496056))) (node (node (node (lf 13825851550) (lf 3195149) (lf 13825851550) (lf 13825851550)) (node (lf 7315267629) (lf 136352864600136) (lf 7315267629) (lf 7315267629)) (lf 125907840344261) (lf 129757741613220)) (node (node (lf 10330428900450345582600) (lf 3440955) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3557187619) (lf 120410416455883) (lf 68727060930605)) (node (node (lf 4228112411) (lf 3408231) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 5704933445) (lf 141303419347177)) (node (node (lf 810742502202319010) (lf 102265856147496) (lf 810742502202319010) (lf 810742502202319010)) (lf 11732696719070832476190) (lf 1024085) (lf 140754468831420))) (node (node (node (lf 801725406134829203) (lf 3277077) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288719403) (lf 138552827412566) (lf 3288719403) (lf 3288719403)) (lf 12027664488512367419458) (lf 135805726941351)) (node (node (lf 7969822190145161576596) (lf 3195205) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363446580124630417428) (lf 15906480331) (lf 132507057823949)) (node (node (lf 2214846489) (lf 3482023) (lf 2214846489) (lf 2214846489)) (lf 68723839311931) (lf 1540282755446259734) (lf 811091)) (node (node (lf 126455515504802) (lf 116560312827956) (lf 126455515504802) (lf 126455515504802)) (lf 11806208975238779502624) (lf 8523603999) (lf 141304358887647))) (node (node (node (lf 99516339658901) (lf 3277089) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 139653412798566) (lf 16040452267) (lf 16040452267)) (lf 1035945575865450695) (lf 136904835915945)) (node (node (lf 102815008776339) (lf 3375445) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023605) (lf 13893198023) (lf 13503584176538181550126)) (node (node (lf 3422871587) (lf 3277179) (lf 3422871587) (lf 3422871587)) (lf 106115557187765) (lf 136903762043081) (lf 25233924152)) (node (node (lf 101716168335497) (lf 1884262) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595545776) (lf 1144036915530088654) (lf 141304358969537))))) (node (node (node (node (node (lf 141841429446674) (lf 141303956250817) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104447385737) (lf 105565599039546) (lf 128104447385737) (lf 128104447385737)) (lf 1597507) (lf 778321)) (node (node (lf 954848893111279762) (lf 3227941) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (lf 1477220814650114056) (lf 136904835899593)) (node (node (lf 981871590655615122) (lf 3539285) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023593) (lf 16040845519) (lf 140203907735783)) (node (node (lf 11476967587) (lf 3473789) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 136903762026649) (lf 141303956299961))) (node (node (node (lf 147339658756124) (lf 3449251) (lf 147339658756124) (lf 147339658756124)) (node (lf 11745452195) (lf 126456722931776) (lf 11745452195) (lf 11745452195)) (lf 55531042086981) (lf 1603340847750594596)) (node (node (lf 1253401) (lf 3178801) (lf 1253401) (lf 1253401)) (lf 132503030849705) (lf 128106595131529) (lf 16040681643)) (node (node (lf 12684861595) (lf 3514795) (lf 12684861595) (lf 12684861595)) (lf 1116994424494424216) (lf 5839167571) (lf 62129856716849)) (node (node (lf 10773348927599370608674) (lf 116558433779736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 9298023808193998979228) (lf 122060489179290) (lf 8523833435))) (node (node (node (lf 1812127763) (lf 3162383) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 125358553464916) (lf 11611234469) (lf 11611234469)) (lf 1026937276696404162) (lf 1612349146651181094)) (node (node (lf 101715094462601) (lf 3162431) (lf 101715094462601) (lf 101715094462601)) (lf 12148170915) (lf 13893198019) (lf 13429788191944442740780)) (node (node (lf 10805829783) (lf 3195245) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 119311307415701) (lf 141303419314353)) (node (node (lf 56627600613411) (lf 119858042454056) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 8389304349) (lf 69827243663423))) (node (node (node (lf 29139004497941) (lf 3424537) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 136354072559706) (lf 7449468971) (lf 7449468971)) (lf 127007083520195) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 3342663) (lf 50031738724379) (lf 50031738724379)) (lf 99517816152213) (lf 1695823) (lf 139104127590573)) (node (node (lf 106113677910173) (lf 3252619) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860061) (lf 122609976533143) (lf 2015410)) (node (node (lf 31339370061861) (lf 131953475846196) (lf 31339370061861) (lf 31339370061861)) (lf 141300197744825) (lf 69825364451359) (lf 140204310257855)))) (node (node (node (node (lf 13020446866) (lf 1157564758855909568) (lf 13020446866) (lf 13020446866)) (node (lf 8560118009301034123428) (lf 119859250413626) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 193520355377184)) (node (node (lf 47830836387863) (lf 3309863) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605737) (lf 119310502125765) (lf 136905372803241)) (node (node (lf 2214830107) (lf 3473751) (lf 2214830107) (lf 2214830107)) (lf 106115288703129) (lf 7583965263) (lf 140203907735727)) (node (node (lf 12013887651) (lf 3383707) (lf 12013887651) (lf 12013887651)) (lf 106115557138605) (lf 1117012018962530456) (lf 141303956185305))) (node (node (node (lf 13691617436) (lf 3383707) (lf 13691617436) (lf 13691617436)) (node (lf 1417261) (lf 139650862661696) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 130307766132933)) (node (node (lf 18143619768329) (lf 3391797) (lf 18143619768329) (lf 18143619768329)) (lf 132504104607917) (lf 7969930299079227113608) (lf 15839346858)) (node (node (lf 846764701413228692) (lf 3375461) (lf 846764701413228692) (lf 846764701413228692)) (lf 34638576115739) (lf 6107619411) (lf 13577312605488510795824)) (node (node (lf 99517413499043) (lf 126454038577176) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956091) (lf 745549) (lf 2072701))) (node (node (node (lf 82814444134824463330082835) (lf 3293455) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 138552693194836) (lf 12685025453) (lf 12685025453)) (lf 43435608825923) (lf 135805726957799)) (node (node (lf 101715631349909) (lf 3375425) (lf 101715631349909) (lf 101715631349909)) (lf 837768498751226002) (lf 1679437) (lf 16175177901)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 118761551593620) (lf 8892402629997261095088)) (node (node (lf 1324114368627269666) (lf 136350717116456) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1144019871287591070) (lf 6376087631) (lf 1720444884832075838))) (node (node (node (lf 10182981059645553156114) (lf 3162395) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 91277957943850287122169894) (lf 131956697071716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 118211393151171) (lf 136904835916005)) (node (node (lf 10404368998033204142098) (lf 3457353) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571348) (lf 6375989319) (lf 62129856897103)) (node (node (lf 105563922088092) (lf 3449251) (lf 105563922088092) (lf 105563922088092)) (lf 68723839311917) (lf 999917878962077846) (lf 17114783975)) (node (node (lf 10920724719606218145800) (lf 1523770) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197728441) (lf 122610245099727) (lf 1153061708849987774)))) (node (node (node (node (lf 145140366901257) (lf 3195139) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118009301034107016) (lf 136351925076026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 6913024067)) (node (node (lf 87421443301523) (lf 3506473) (lf 87421443301523) (lf 87421443301523)) (lf 11215908654132681343016) (lf 128107132035271) (lf 9150666052579048063144)) (node (node (lf 2214830101) (lf 3342685) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 12396716465226540220488) (lf 17114718415)) (node (node (lf 55528088969251) (lf 3506559) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472861) (lf 6376087635) (lf 1153058410315186392))) (node (node (node (lf 1433759) (lf 3260681) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 125357748158536) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 129757943210180)) (node (node (lf 10330428900450345598996) (lf 3522869) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1080969475564880044) (lf 8560262142083443753096) (lf 62129722662989)) (node (node (lf 4228128799) (lf 3506533) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550600218) (lf 6107586579) (lf 132507192074449)) (node (node (lf 125905692598437) (lf 139648178307096) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 8389353549) (lf 17181941996))) (node (node (node (lf 10403111059) (lf 3178773) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 126458199326806) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 135805324288167)) (node (node (lf 119309428007049) (lf 3506497) (lf 119309428007049) (lf 119309428007049)) (lf 33538661720085) (lf 893005) (lf 16980484301)) (node (node (lf 14966841503) (lf 3408241) (lf 14966841503) (lf 14966841503)) (lf 35738222026805) (lf 1540282755446358086) (lf 1007715)) (node (node (lf 127005338427555) (lf 102266661453876) (lf 127005338427555) (lf 127005338427555)) (lf 35738356162593) (lf 8523604055) (lf 141304358953199))) (node (node (node (lf 99516339626131) (lf 3178785) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (lf 963883583378350274) (lf 132506789404873)) (node (node (lf 102814874558611) (lf 3342673) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 14027448519) (lf 69826438291535)) (node (node (lf 2617548835) (lf 3162491) (lf 2617548835) (lf 2617548835)) (lf 95507501207548606221221916) (lf 119311441764553) (lf 2039929)) (node (node (lf 92919941079177) (lf 1753174) (lf 92919941079177) (lf 92919941079177)) (lf 141300197695649) (lf 140202699612319) (lf 141304359002353)))) (node (node (node (node (lf 13423018121) (lf 3293443) (lf 13423018121) (lf 13423018121)) (node (lf 1342104577880981547) (lf 116561118134336) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 55530236715075) (lf 59930162520101)) (node (node (lf 86871620378770) (lf 3244331) (lf 86871620378770) (lf 86871620378770)) (lf 97318524526761) (lf 128107132035269) (lf 9150666052578913616040)) (node (node (lf 237589) (lf 3408225) (lf 237589) (lf 237589)) (lf 136901614182553) (lf 114912791199944) (lf 9372026984762097385646)) (node (node (lf 55528894308389) (lf 1245208) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697964) (lf 104576584825607806998102042) (lf 1153058409375531192))) (node (node (node (lf 1204243) (lf 3244301) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 138551887888456) (lf 4094009381) (lf 4094009381)) (lf 125908377215173) (lf 1892455)) (node (node (lf 88520954929301) (lf 3506491) (lf 88520954929301) (lf 88520954929301)) (lf 3557187603) (lf 13893214411) (lf 68726792429645)) (node (node (lf 6375596059) (lf 3424615) (lf 6375596059) (lf 6375596059)) (lf 103916399648939) (lf 5704933397) (lf 132507057856689)) (node (node (lf 1026915284316102818) (lf 105564391079976) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691405487) (lf 696349) (lf 16980476092))) (node (node (node (lf 1220629) (lf 3162391) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 139652339056726) (lf 3288719399) (lf 3288719399)) (lf 12027736546106405347394) (lf 131407143297191)) (node (node (lf 7969822186296669536392) (lf 3227973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464594523139899412) (lf 14027432133) (lf 132507057823917)) (node (node (lf 4362346527) (lf 3506545) (lf 4362346527) (lf 4362346527)) (lf 33539064504365) (lf 122610110881991) (lf 811059)) (node (node (lf 1384489) (lf 117659824472116) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 52232909938767) (lf 141304358887615))) (node (node (node (lf 117108525703317) (lf 3293473) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 136355548954736) (lf 12819226791) (lf 12819226791)) (lf 1035945575865442498) (lf 128108608430249)) (node (node (lf 120407194820755) (lf 3391829) (lf 120407194820755) (lf 120407194820755)) (lf 31339638497305) (lf 14966972619) (lf 16175194343)) (node (node (lf 3422904355) (lf 3375485) (lf 3422904355) (lf 3422904355)) (lf 106115557187757) (lf 119311441666201) (lf 25233924152)) (node (node (lf 128105521160359) (lf 1966192) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545760) (lf 1004422578034032798) (lf 141304358904001))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1892591cb23006931b62be879c98d701a416e4c69932624fe4b7893e98cf0354065805c98cb242c4c18962975b2eb44b64c63833e2ce2630c29503dd317e5f28968905720ac4884c5d852a1cb262dc6eb0c89316622684b098af0d543df4c55862a1e62629c15d0c1d31466048626989f2bc43134a998ec62a643bf4b3f8ee22cfa46cc7f70f6d20b641688d8989b175c3e64a9b953624ca625c5150e55312628a8732988f115c3244c4588461892621c41f08a2121a620c531102530fe35987be987b16fc61dc52b0a5a2aca61cc67510021e6240bc97b102d30de0b183e0986b058455dcabb006930ce11f823907c130c65e98482955f115c28a872b12aa263c5574c2f80ce0b6a5bdc06916f530b617e82bb06ae0b62615c67f0cc520ee41d8026985310943124815857e204e40a8812984f115c2ab4c2580d20b6a611c0350df6213c48d89508fa70ebc3e943a1882e136c224439f874200a41cf46e3900a1b8a610c6110dfe29e260fc059013d2d661cb8b58983b138426f863698371c2c60cc1d70cc9305e37287b697fb11d45fe4c158cc619a438581d898271c2c3a946e78f6e1b943738c128dc71edc37186e1182700bc1cb87ba98230bfc00980bc981f0e4c1774bed88d6198a457cbed115d30362bd857296031c2c5804c0b85fa1df2604caf10ef1301e1558216980b06ac601c1d1042530064c98bff97261de2477c95d11dd20a624388ef105225c43bc4bfd8e12198a5fdc6b30c6d2fe647f896a90571dec415897297ef0c5c3cd4bf5969225fa5f9c70115f12fc6359872e97df20bc4c68bb497db260c4484beb969e0b825f4c5d7176a2f9e5948556921b25bc4864be5931e24225f1c29503e12f8658c892e919300d41dc884d129e23225edc39b07322f6a5efc4570c892f760dc86850d9218e242fc85f12f221da5d0c4eb17412d8e1868b6297b71b84017491992f224625ecc2c506fa0bb2428c30d05620fea411c03510462142393c3df0e4e183a5ebc36306692f5628a860e97a724ec4c788e897a31d842a2482791620cd441388bc979f105423c4bcd8a2a122a5e5c3890f7d2f260818352978f1b740174bc587261eea44cc82d11312f0e37b87cc912725bc4494bc18bb61f525dfc43f0c6d2e6e3708b9a977b2a6c4584bbb8dda18443224bb98c2219225dbc6110dda191a5dac5d70fa12ece2fc871b0fd52ec62368662975f09fc01e4bad904e24825d5c6750f2d2ea62268644974f2e744684ba58bb62e8e3078ba189da1f325cfc3110f352e764c188ae9263260c4984b9b8dc600ba435c92710d52e663b68b0c969b1dec3768b4c972f1a343cb4b95887615225c9c82712d921be4bc886e972325b44b788d2971f1a4c5a94b8d82ae0f3a5c5c7d109e61f3a5c4c3550f752e1e162834c909300d4077884910e325ec4384b858d6a2c525c0cb8111592e0e2ab84f10f992e06417898d0fa12dfe175863c96fb11040174b7b8a4e151244ac82911292de62f784c90b552dde21a854896eb1b9c0174b738cfa0c6c3cc4b7192d62dbe4c1898096db15e43ce4b6b86221e625b4c3c315512d9e2e887d0965f2cbc0f64b658be615d25b1c2b108092d8657782d8916f20b445b4b5f871a1efa5aec70f007920964128b5b92d61df25acc395005d2d5e5a5877c96ab1dfc4b58983115e0b7249ac8030f35240e2a2893512ba240a482c905124e22d247fc98311fd2d4e18a879c96a318a45a7cadb11652d363e78b4b92d22d264c7898c968f19145a2cb1912d12d0e578877e968325b44b78958967f17c42ba4b3d903a03ba59dc4550c892ce63088628966f205444d821c911b259c4464b35866622e641788b8966720bc4b4877e966311b458f4b2f965e225244bc89711e320ac4784b2f905225c43bf4b2d8b061e5a595c45b0aae13cc3224b29921a25bc4c94b278622201c3cc4b2588da19a2591c84b11cb259c4724b218a5e177c22d8556963f15dc2b94aef8efe228657788ae903b21d440e88a104392c764a788a096370aec1b182d89633263c49d4b17884a18a258ac6110c4d2c4e1798b1187222c3e1c7802e961b15e42b84b0b8c7618e427186df005d2c2631d863909c6110a583c50515f52c1638e850500792c0e11586b096031c2401e4aff8dfe1ac257ec76b0ecd2bee141803c95f31da43fd87ea95ef13742d44af589ba1eda1a0c3410b492bce1e583c900792bc64988aef930625aa4a0c95d12812bb616c8aeb832618f2574c0590ecd2b9e3b883cb0bf61fca572c34d02ae1692571c1030b492b861e0834c95bf13fc01e4add8842189256dc82912692b662fb8ad78bea00f256ac76f0ecd2b4e31e86370d1206f2568c82f1212155a558c00703422ac2567cac706a52b361c68aac95970e34564c38b005d2b1e1658ac5859a003a561c6ab0d62095c26e802e9583130c0174abf8e322af638b803c9577212441ec0271033206441e4ab9902a0194409c813000d2ade26586ae956b01940358ab3800e2ac6013881312f220ea557c93b0c892ab636c86d7005d2aae26485f50b452aa6162837d06992a9e35a8aa586da1eca551c46d0ad92a86262841a953f001c01a881712f6212254ec84900692a6e4138984953325844c78968952f105c3544a958102153a549c2fd13e12a464f88a8f860e26ea546c9f105fa2752545c125005d) (q (ReplayFast.packedGroup 6 0x63c26686b0922336e46dd89109b7b0b243b34dbb8f660d8c2d889e09b731e8c3d28a0e9b6f0ad41288db5848a1aaa6d9c417086a260a4bcc009059225e26d4c6650cd6126c34f498f86c61e9435a897b177a1eca4c1c6a904961ba24bec63d1237061c48d497b833e2c6a4bcc07b12ef0bc41778253037d25be09a884692cf132c26184450a9125962c189638cf61e724b0c2bb05f225760cf82d8929f10e44a3c4cb083524b62c1892b8d0e1e72125c6a904961ac2493c163060a0f8248dc2470379245654b8441099a1aa2488c5b1141d23ee0ce8b14919b09c46d44027919a009a003c8cd000d20e64668838806b246c01a481f9236207a43fc91b10fd21064a788409043253c4104837929e20da40dc9671035221e4b3888690b7259c42d483592ce20d230dc97b0c3523e64bd8946913b25ec44e488592f6221242cc97b10b121564bc8854909b25e442648c792f2231a44dc97911351d8e4b7876291b7260c4b1404f9306013a460c983122922ee4c188ba90a7263c4294183931e060a422c98f1089229646d88c090db236c4364881924e2442137c95d04dd1eb64be87ac90ab25dc3d6476392ca1d8a429c9610ec5186e495861a909f24b430d453991f614e2426c8f90a7109be452826e830722040c1404f90aa013a422c853009d00d642780349083213401a4027908a009a41fc83f004d20864208026800f2084003481f903e001a40dc81b000d2f863088be0968b18445a247d38f521f4a6a6c31f1a99350e18f8d429b631e845524daf8f421f3a6d6c68718d9351e1238d46961b1db45864d35861a34d2598c773166136ae344879c9b53091415b4da782c60bec1ed4da5803603826d1c4c90b45368628c84ae9b3f17bc2d14d9d803e08546cdc2171b3306140ee4d9787061eea6cac4c90d51364e0b584049b23141c27c87529b1f1d3427d87549b1b132438986a89b171324284498193021df26c4c01b01c5361e0e2844d0cd12ff63b98bfc97631dcc5d84d8596ae33826c1c6a50b5122c64b788b092db25bc4b6877c9b031dcc3b34d7f836e18e26bec12307fd2dce3b58b729af71da43f64d798da61aa426d8636930326044b54d7782a20d326bac061016d35ce36686cf005d35c655687b89adf08941a54847908e00d26b6c489091610242164d6b8bba1f426b4c06706ea0b6a6b3c11f05b5359656380fd0699210e013891b1085358e2f08d618a5e155a07ec0fd001d357e2d88a449abb1d342708752991314546448ce09ab7052c2014d5996de242a6abc76d0b021e6a6aac7a10f65354e4198817902e001a6a8c5cb0ae9206614b8027103222a246fc96711bd353e02f82da91bb25ec46e4d4d8d2616243cf4d498dd61f2c6a44d4b80a604940444d498aba11343334d47830e070a6a2c01b01b1350e00d858901c135060c981c5041d26064c189810f6534fe38887f2921324243bc4cc38ba2330a69ec22b069534ee23285729a730b141a54c6d8eda31b269bc76d0f3934d60dc8bd89a6711942b64d318be21fca697c2871a5b07141064d238eda348a695c145024605b2694c72d03260a1c1064d278d1e1e62692c6890f31321e35a87b29277321c49d4d238d2631b2690c6930f3924264b4898f121225b44b7899319221f3268fc72d0f662dbc4ab4d1d887a18da68dc3530696049c5614bc7806a211c41846df8dbe2f1a68cc035108e229a68bc6270c5a184c2144d158f9e344e1d789f09a231eec687c5a50b46095c686c12715ea00ba586c15302ae2c32685c4570ef2317c2ae4d098bd61f42683c75b16c134162ea860f09d2155a681c02b005a0e725a2c77b168a1922680c4e10a3d33fe3478c5492c7258c3b14cfd835a18e267dc70f07921fb267cc2a70e1e1d4a67bc76d0afa2e5a67ac24f073933ce15d89ee99e30be44f84cef8af21532676c3c500792d3e0cf8b4f18e933ae0a9857499d3049c2d4484792f2211a5a7cb4f05b12f863228be10c4931963b18c650aad25364bc894c99cf00d4049884d129e218a417c82f1211339615d82d899bb1fd466e4ce38ed21fec3cb4ce18f42313266fc2950e6533763b487ea920325bc4804cdb8e221faa499c96f1265219e4b7886699ab33544ca4cd98ffa1e6a66bc80717552e7e4038b9e91db25bc4764cc58aee331266ac9410c89334e1d4840099a3016c0824ccf8ee6002c239809f0ae9333630886b51851332e37586aa99930c641fd4cc787520f7a662c7731545325e3fb8707192d330e3d38c809983115c65fc5570c8a25044874b33966624ea65ecb4b0f9932ee5ab87d097571dac5d54cb9977631a43e84cb783a6199265ac2c50ecd32ce337866492b725744ad4cb188ae32be28a8482995b1dc42b64cab8d062efa654c1b90ce618ea653c3af0f9d32963b887ea9947260c10c88bb066532863768457193f2f9c3e64c9d8ce618da425c84b00692d1e5a3877899372dc43bc4c998cda18da64bc76f0fd53256181877c924b249c4924c938d6a1892648c7590ab1323e3598638991b1f8c3544c8b97ca2472412c82513013226395898d931a321e4c78954990b1c7c3544c838dda320660087cc98ff2dbc48f4c7d87521fb262dc44d18b531de02f8c7698f701ec1794c79864602041944c77883a153a63ac19f162920be41789690ef131ce37587cc98e307843964c6f8d66) (ReplayFast.packedGroup 6 0x15442c184e3088a00bc20b8ce89d571bfc3314ea9914a2662753c6d10c790cbe1978e1c9d4716fc2dd883c9d1b0c04740c2bb1d19150616e875d0a8218a272dc5af107930ee0ca819b1875393e2d689f49c7716b45334cbb8a5614b44094b89863a267a5c0c6cb0d550cbe19789d48a6f14dc40d4a61875e0c1c65d432f940a3a041978e3b13762e041808b8914e629842e88e39144a0ebc65d4b8986021dec4b58b9d12c22e242e88e5b14d12e260cf830105761dec4b58b9d12c225cc492886b12d22d244b888950fa20ea41db83b5171229a45168ea306020aec16c83550a7615ec2bb89b5147e004c6fc82870802056c5d2860f153a211c2888e4e9d472e7416e8e9f80be15325c4c19f06022e745c482d89cc71b14013894a970327ec5c08e4b8ba227e25c0ce3b1d3e280c71d8b811cc238ec5c08e630ee6067c15d85790f363a8c7254ea588121182751c2f7173a0b7402f8cee9d3f280c5c08e610c22067c15d85790eda1e6c17b8e9f1c9726447254ea18af21db43cb4e9f92622e743148c7705b93a760e481c7153d3a6e1ab82da9d3315ec2a44cbd997a1dea74bccc516622ec428381550c053a5631d86371d2709540de4e91983a147a747c29507b13a361af8e8b83360b62727c8590b66183441e80bb0336393a744c1f103de05dc0e74927852a249a73ac66f0d0239d428a8a7695a32b444b44e87883a064c31d4e858a4e3282741c5ad14950cbe1978e819cf2280a73fcbb51b4e39f641689989cf7328451f4e798da21eda73bc29505f20f6273ac66f0d0e28e2739c31d0f3d39c64c98991133222c445d882d1cdf0b6c19a8da707b6043c02181331cdb03bc036885b10e539ae4c887cc9cd3141423b4e678db61eda725ce4b0fa1398e71c8a269cbf1a0431c4e5d8cde1dac3314e5180da2cdc42b4e2b8872106a70cc4f70a3d0cbe19789fa97df0a2c398432f9c3a14ec7088e3b1c320cbc53489eb150a29744e88a890a5e39340cf8e50865f384471d832f1cbe297a197ce111c762fbc4f689b913d227842978e2b0ef2330c4b589691182236c5f28b4905820b0c2ab85590fa213c40a083b5065e212c2cf840f10352fbe7088e3b17de398c72e8a6a9ccb0edc1da8aba9cc70aec297885312d2398c5438e4d13a5398e4dd82bb0a5e236c4c887d1075e214c4b48e4d1cc338e45154e4d86021df25f7ce111c7639345f78e5d9cba271a726ca8713a639344b088a118152fbe73089cf1c7238944df877d075e2fbc4b44e618eba14ec0cf8b811c7228ac180877d1ca325ac4b48b9d17ca2d242ab85591ca21f4270cce111c76386452f8a5d1cbf27144ef8b811c72288270cce3b1c3229ac4e389e114d239765c08e5b9c72288a72cc6750f3139263b58e489caf206c44f821c9c3338644ea4e2b8a5e1d7c30986151c7227641d78bb5132626444ca890d1176256c715855681d703ac5594e2b8f761edc1aa86b30d960cd419989e701d203ac62e881b09e2099c4254e198a5e38ec15d8e1913a6274471588db132239563e883af1c7226fa715c2bb0a761844309861513961dac71c89bf075e0d5c5da89931322266445888bb105a0cd46d380e701d6266c409858710ae1e6c03682f705b5386671d8e19057614bc71588db13221f445024e2b8b5e16cc0cf852f0c22184c30a8e55151229ec5da8b810ed6264c5168e3d116224344da855905fe02347158ce49cab3954726896105f20d5c5ce87b711a21b2c1ec82951505395630a8613033e0aec2978bb513262644458890d117615643dd835505be339419a804105fe03a440b8861012538f62c38e3c9ca7216c41f4e5182820ed43e684f11082211c42e8e4f857616cc2d7883b06be0b7c672804105fe01b270cca031c322e744b08e4b1c9b38e45174e4b9c72344a70cc991140a0cac71c8e189c9319ec3cb4e4796b21ee2722c5cd13f1390e2158007800e2382720c2bb11b538fe5c08e39143d38f618e879a9c531da43f740ed9c5203b271dc7a90f5629aa71cc7b70f7638de1cb8aac9c6b236c4c8485f826a039c075816510be024a719c165104221f2718c6b30f6d38be40985bb107538b64f085cd13bd38ae1af8ab297030ebc5c089609c5321c454e4e27974a16ec55d4e259c4a0c1c17e89b89c4b26fc18089d89c47264c5c98e218efa387e4dd830113a938764fa8e1b8b5a27e270cce171bb925861ab89609c2f1ea43d38a0e9c2b1ea46ee4e119c22384e2e885d714a5384652f85cd14d5383e11086ac9c1b16c45334e0b8bf217ec01e4e0989f2140c25a4e0786ba0f62702c22b1a35380e289850f1575380624e84a30e9d37fe041839105dd37f64dd830b133d37ee20b85a89bf30c2c00981f09bef052c0b64df58dbe00bc220863c9be7075c3354df1845635cc3554def9ae61aa26f6c54d0aa210c42c84deb807613fc6f4c6b1049608b26f3c6770cc5379628184ff0835378e0aa80a29bc313e42914ddf8a0611fa6eec9ef1bb7344c3e84dd982a204126ebc515002612226eac5fd0a0e180c01b81550e3e19442b94dd38a0e1c7c300c0370c0917f630080390bf9374639a873d0d51373e3d287a11435373621d84ae9b970b1c3b34dc985de0bd416381be9b8f26ec182899e9b8b10e426585510d52092c2d486d31515370e13c803c9b8327ec4bd89d49b7f16c45294dbb801a))) (q (ReplayFast.packedGroup 6 0x373c30d8d6913ea0bfc17b83b5076e0aec1b18d13133e161c71e8f010f3e1dac2eb89fd1d6a26144bf88b116922f0c54e85c10b8620f42a6819b00be0b7a75ac5d705fe267c2c383b5076e0aec1b185c30f66170435985490a9a017c75a87cd132622c449f82df0336078c41e864b08b62a7275ac6eb0dda27fc3548a970d021a3426184449c670b7c0368d75808214cc2ac4ba3907a2e8c54e44e98c1e34142748533012615726b4c28f0656373c7828eff0c3522960cd82de8c831434307461b889e165430d864106c60aec4588d6919ca065474083b5076e22944bf88b90b823c1a452c363057622c46b4897b1d0233941da83b70f661704789883b1086211c4a485db1aea0ce445289990f9a1bcc3614d75916235a42e0883b1136065410e46418b2a19025d5c5790b0e26a25d1c5db1742170445fce330c1d19061b188b119ca065415d8e81075e0ed41db85c30b823c4c41d883d113621e40b288470bb6087419c88bf114a24944cc8ba28c37165445e898513263c7c45988ad116a225443586410b820d8c3d985c30b2a21dc3e686eb06c61ecc35985950c36139c5e186f313ea27fc4fe867517561aa43a585831367130c28f461b876a0edc4208a9d10ea186a43bc3b5076e0aec2ed85d70c12210454e887510c620f411b833901de3bb46ba46418b2a3c7c4598895115a26142e083630f66170c4c988bd075e0ed41db887713663c243e6861b8b820d8c3d985c3076e0aec41e819b046e1b0411e833901de0134000800310a6186c32081ea93670ed41db82bb06c6172c2ed8ed31539121675a8a9c889f170c2e08edb116223b44868b9305763a04410885d06c60b6c02f883d12f60ed41db877d149a29c454e85db0a9a154420e843f147a14344d9806100263c6c22784849367293403689b3008a01042bd855914b53c1e7898f069db7165476d8f1e9da720f411b8ed306713c7e45e85c10b860ed41db82bb06c633947408f13032a3c1e4218f0706713c661d783b5076e3c6278ec43f0a913c6e6728e81032a2aca023c533008e156278cc77d12d62e74740883d153a176c7844f178872152278ac1cf03d53c4e15d8e8105b620840218f1190ea03ba787cb9d1e1b353c2a645398002001429c4f099326248443c8f0915393c2e5778e8c90ef264c490887510de210443b85db1e132e840b2860e9e0f228c10e4b359d0208dc59a88ac99970864665481d9e0e065440e4f07857639bc16d806501dd3c162de828e970717a45c14f0389e2155a780cd5713ed3bfe1808a00851f0a3c4ea4af58f6e1eec57a8d0e9dfb1dac3354efb8d961eda77cc9e70dda279277bc67717613bd630a8613102d3bce2eb8ebc9de31b4431c428f851e280a777c52b0a5a205a776c04701293bae45a886b116623bc0348013084a3044306848a9dd3062c1164d1185ae30b2197c77d12d62e747408e6f12e624944b48b490f520b5c1db83b51c4d0a3e688832f051e1ea4502428f851e2812773c3571d853b3e2c48ece9db315fc23685729c4f3b640b28e269dcb1df44b58b9d1d0225a45a48971112a1f3c3e885dd0bb63b8476e4ee390a6185430881cf0df60a440f54ee184c609ac0f54edf84ce2aea427c8db0a8a103442742d78efa25a45a487d10bb617743e7896b173a39bc45d88ff033606540cf82bb0b763a8c61d8843153a236c37c8267109e103419982d70a893b5e20688da8f7b3b5c3de4edd9d462a7276dc8b712ea1df45004ed99d4621e2147c9bb051e0be471c89f09daf0d5476ac3351da703942d2428f851e26ea768c4250c5939c65a48ddc851f38e41478e711bb53b2e3768a26851f38e414783b71d950a3e2ca8999105a264445d8993051e27c2767c6870f2d355e18e8d569d9b16ec59bcb3710753b2e4cc882d1d7627c2764c5891c913b1e2be84b69d8b1cb4395828b1c050a3e4588e6f05760ebc1ab83d919ca0b6c19a833305120a3c0ca806516793b0e0348da7174e0b6a760c00f155a3afe11186aa9d7b149c2ac4ebb86ae3ae60af83da9d6f149c3b14e6f85760d8471fc06b05b53446197832b1a221ea44e98a8914a233a471f4d11865e39bc6888a029d2718ec31b81851d253ad6438889d043a0ce402180ee9cc31b247304eb38daa18f2756c013091539863368638821f25ac4ba8b9d117620b40874d119a22274c71fca8706021eec3db83551d6a1b4453a4d119a2238fa72ac6b70a261caa087c2bb075e0d5c0874d119caa344418082f91cc1344672a87b71d5a3acc2e58d109d67395419587d1075e38e47594eb5833e2bbc6724eb38f761edc12b86b314560e740968551083a1df4368896b144a24c4758c19f0c593ab63dd83550b2a264c48b88b112da28ac67286e7033e29c272ac7bb0f6e0cac4e78d0f1caa264c4b68e2515eb0e5c5ac8af509c616a475685509cab343c2e58e549cdf0cbc7588a02922f266441689911176264c45882bb075e0d5c73745c98c1e134401389170b913ac61958eb119d22942758ceb11c7f270c71f8e718b96343a424c2671091043e16d833507b2369c1ed8043021e0a24036885b1095343e3dd8d0f0f6d38fe15d85951c7e291c3738a1f075e0d5c17c8e710fa139b60218e6c9d630cac674c7b70da233a2757cea9066933a63dd87b704ae3444674812d005e2bd42d48ead80a63762674c2570a9a) (q (ReplayFast.packedGroup 6 0x3cda087c10f140108d615d83571b4e0cd445d88d0821f280c42783030efa25ac5ce8c2f12e2256c45d85d70bb617742e885cb04361ea415d828f021e271c4e28d110b4a15dc07289c11cb61f3c19d8335046a099c1aa8357153a00d43df89bf107a22ac35988050a220a5c39989cc9cb7176c2ee83b5075e1f2c01a89bf115620144e685150e561cc411e8296821f213c181877d12d62e74617897111de175c2ed85dd0ba2172c10d853b0f520a3c7858e5b0f9e3b8c708810f1446201453286ed0dea380c531884b198a239451a801309123a942454ee39176172c3d482bb0b4a039419d833506aa1efc13385cb0b4616942ed85dd153a227410e84cb155a05d4762c0f9001d396e78583030efa25ac5ce897111de256c2e8828f13f20c0c61785cb057634443e583af0bae176c72d8a211e56201441e8a59099e144c5ac8c3f0e55396e3e583b50bb617742bb88491e56380c762883d09aa3ab44f94e4d93e220144ff4d118a9a169402f812505b60d5461dcaad0f7d213e10d8a030ba20a3c4fc89bb060239344b58b9d104e25c44ad88bb1e16172c2d280e50c0e176c2ee853b0f520aec42787cf0676099c54e8859113a0874000819500da0b72427cf2f109327fc4028d12904f0aec79c432f8ce22ec216bc2bb05b60cd41998065027e212210dc28f04360b5c19789c70b5a270a197c7a90fa20ebc3e6832f05fe209c5278a4d148a287c64a88051e1625ac5258b9d0de630bc72d8f2a904f16b453385bf0b76213a197c7a90fa20ebc3e6832f149e29345228a1f0602201452586f30ef63cac4b58b9d1d1a16cc72d432f8f521f442d685bf0b76299c1808e4d17263c6216bc5d10bb6271c5228a6705ae0cba10dc28f104e26ec3d487d1075e0ed41db87cd1a220bfc10d8a4f149a287c64a8f0b100a25ac5258931173a1bcc6178a9d107a133c26b84d316b221c47588a4690e31b443df421b85fe1ea43e883af076a0edc3e68595057616fc2dd884f150a28ac4028a7f0de61bb454e884b006a21c4751888d12a20d7c0cd82911d0222cc45688951172086c19c80ef00023c5210dc6eb0432086c3558eef0da23b8c538484f80d20bfc3d487d1076a0edc15d8c951e1625ac47f8b9d05ba067c0ca8f3310862f0c61d884e9a231ea43e883af076a0edc3e682bb1a22293c5268a1f0602201452586f30ef621044b5897310fa2e744928e8d1e6e3ce61b08d669e6f0594713ce030c1d34462df8a010f521f441d783b5076e3c2c71348279376181c2ed85dd0b961ea415d8d1105fe209c5278a4d1e1639344b58971021e16944988b9d1176256c50f80e5185e20145258f2f0f9e0cec37586f504322a7444e883d0d56087426986d1032a06043148a469e5f1f2c795872b10ef135c41e482785fe176c2ee85cb0b2a1ea415d82d7150a169407288770f9e3b9c515880514fe1bd454e8ea306be209c740487785ae16ec2df82ff0c0e176c3d487cb1e563cbc751880506be3a0453f88b3115a22d4148895b117221ac43b872e9a2327d450085db065f3c2c7518f2b065d0b5e2ed85dd1e660ed416b432f860239344b58b9d0f5234441974f35832a0b72617c2bb06c230ba773c2bb1dcd0b5e03482ff0f520aec64a896b173a0b5c16e4f339e163b72798c1c512e225043254ee584321aaa713ce4d12e62494713432f86021ea41978ee49e170c047854f2f8f9634563d48d149e5b0d943d9823706652fbe37a8bee9e570edc1da8a9c9e531b0447d4f27875e3c82147c28f13a93c9603c812e9e47136428f4f2186ba3c7e0b183da8c37208443e813502c90a3e30d828f1e2716c44fc496d94ce2bbc4b68f1e9abf16f46af461b8c362812784c141026e02ea782c265043937ee57782da8c373c14147861b1bf626ea780c8b311de120a76fc2bb12d625a45ce88bb1692339419987cf04823b7a6fdc2bb06c60cac6e789f51e020bdc18082ff1e121f444c989911162243445d833506662dbc10c80e50b2a0aec1b1832b1b9e170c3d985c1046e280409d879b0a9a15243b2876b0eda37ec4cf805f00ea16942d482df001e13fc0c98605032200dc0ed413b82762eaa784c5d714022eac3cd876d13ed3c062e18efe966b170c59a497b8b8625ea77fc59505760d8c7808595166b0aec1b187b30b822cd44bd8efe9e0326144bf88b111722d246728e8105b60cd419987cf0fa2065402182670bba2cf277fc7d11326264445888bb19ca0cd4199883b032a3c4c44d8031043904ee41d8821107e21bc42e804700da03bc16f813b032a15742ac841110353bb62ed85dd05760d8c4bd898512fe22c445c8b4905b60cd419987cf00c221224bdc5db0bba0aec1b187b30b822cd441e8843153a25244bd87cf1326264445888bb1e260cd24bdc2bb06c6099c37a83330d8622f4458897a966b0aec59a4e539ca601b276dca4d06023b4e3be82bb06c625ac4b48b9d11762d242e183350fa217042ee8f128c37186c4dd423382f208cc10e44e990c221e454e816509d13ad62ae85570096024a6b4c3af076a0edc15d83631ad21df44b5896912e62dbc5ce88bb169221ac2e187b319ca0b6c2e0824100c221dc41e88211076210c3e68a9d10ea226c4a486f301de1b0c19c8199043935a61b1877d12d625a44b98b6f173a2d2449285c30f6633942e082411745186e782832b051e) (ReplayFast.packedGroup 6 0x110a0f3cbbd05b5078e2de89f4808f04441b187a9057614ec02381e30ba2177468981e719e2170c59a898512fe22c445c82db1cda0cd20f3c7a905fe170c2e88eec83c714ec3d48d130b62245c3e8413b8dee115466a8bc2817314c42ab4047817204441478047100e078c09d89ff07a6175c5d585db0bba0d8c3d482bb0b82170c303854d00be1cbc3e78993132a22c44ad82db05be079c398472f86c61ea437a8a9d0e5e1ecc4c2897f131222c45a48925114a2e8a397c6bd107904ee2eb8bab027627fa274c2910d7a1cb209dc6070b8617043e585db1e56399409d8f0683c717742e8880706c61ea415d82ff0b8627fc0f1897b130a25fc45888b905b62c6c7408335066601840ca80ef10ea2c745a487cf0dea08720f1c7cb0b86176c2e086071e5639946f6813b85221af4459895b0e5d011e0888f1301720a3c40383d302220d8c3d48eff1c66264c4c88995132e22c4486893f16de22ec4ad89250b861ecc2e08f3317121ea41b187b30d6a1af42e085c30b2a14ec15d84e9166a0cd4199813b0a9a017c16f81e303ce065459b86ed0c96191c39886170a1e145441f88e51036011c22e4b378a9a017c16f81951d6a1e7459b8e750e612cde37a8b3689d31ea41b187b30d7a17042e182bb076e0ed42748bab0a9a380c02f82db05be079c39886f31dcd13a61da83b7107a13a2799c2bb1362161c2a6805f114a0b7c421819f1e5f25243614f1997ca23a2719c7a90fa20ed41db87cd100e27fc37986ed1d6a38cc5d58ee7130a22c479585c31e0f17042a6805f114a20f273ace7513f53b9e1b185c31dcd3ad63b589fc9c670f4c3d48b89100e27fc3e887cd0de61bb4783890d11621bac1da83b71c66161c3c789af1082218c331844d1d6938ce2e1836305763cac42c853b1e32067c7194f198f3a27ec33789fc9e0f1ea43e686f30fa20ed41db8363124226142e187b30e46213c3074eff8b2a04441b187a905760bfc2e18eff132626444588b6f11762c6c7408b35032a17041db83b51e0d3bfe05c8111051e201c77f4f158af219bc69b4eff8f521f343e889ff0de63c544588efe9e2b3cac2e08dec9dff0ed41db87a90b860d8c4c28ee78f66211c2e086bd107508d617d8ee6822326ec05c828f046a04445014ee38b0234da760c31d103b1dac40e4b3d838a2eda242c5270aad0a2628a86ed0e5504fe33d8bb082231ea415d880310020a2459e8ec1075e0d5c17c829507b2234c46888cf116222ec5a482db19ca3a0419a87d10f9e2e2c0888195027e174437a84849d83287c2d68a22967b292c2d68a648513165459e89931322266445d882d05123c2c4f8496391c6117240ec58912c5104e209845e851322c43d482bb149628a41d7835705f23aec1ec8ce5066a0ccc740828910392cf62ca87a9057627fc6ed85dd13e20ebc1ab82f9052a1f3c1ec86f511a6234445888bb1d020b6c67283350666010c08881951679376e3d48dda954715f455149658ed6259211acec1046a280a6f6c2ff185e3a0441e42358a7602e41478803100208d4771899313222664458882d1bda3bfc785c3af1cef0d5c73b4eff900627c26f6c8bb0f520aec51483af06ae0be41ed83d905b6339419a83331d02058414480431bd93b8e3d48ee3075e392c3e84ee3851e02e440187a90656288c2e88ddc9dbf0ebc3e84235851e02e44018235133220b468889f09db7183c2d78ed382ba2aea11ac2ff1002200c68987a905761f443e78b8b0ba217745118a6506ae344411a86f511a621044588875185e0b6c03080ee9d83280c7698595017214ec3d4828f10063b0448b87ce9d830a3c05c88030b2a14ec3d486eb1db63b0448bc91713e13b063e88bb50b962eac2d185a50a9a152426d8417104e01fc03a8ec115153b6e14780b9100627c42ca853b0f52245c11a87d101ca172c2d248a585760d7c4524ed3851e02e450188031a253a962c18f1c9ad333bc41385a4821f043c2d140b9817228024b6c6c90c6d113e40b8f2a8173387c5ab80b9089e25b42d889c692db1ea42ca8d690fa22e2c2ee877d0f52170c1b1896b16de1ecc2e08ede889f02e42de87a912da113c2d88eda889f1ea46af85bd089d25b605c87a91d4a1744771896d1da53b8e2e1853b0f52113c77f4ea58a761ea43e8844f0b6225b2746c63d1cb7246c3574e51923618e205cc0b91c4628026f6c1951ca1369e33686db0c7134461d78c3f86ae369a48bc7a905f2245a43ec5150236183a288c355187d02e650080b91405099e00984868437209c2d440b9817226ea087c1510b5102e610d810f051e0c0405c8267051e043c288484f82ca210443e41e989a2183a05cc511060232544b5897310d625a45f2897111de256c78587a90f9a1f4439086f30dda203c5ce8c2f12620ed41db82bb1e56380c41e84cf09a6135c75687331d62213c05c8849146d02e62bb854d1e3a017c53682dd166207a404580b8909f24c45ce8c2f1e5620f426984d71d62133c3d482bb16b237b4688805f109d34465ce82dd032a07a468880b89bdb21c452a4d11811a205c29888db0826155a427cf2b107a133c05385511bda1074795883d09ae213c21f8eb113f5213e222884996b221c2413c12500a60212133c77b12d625cc5ce89251d1a1ea43e686f30fa20ebc1da83b704cd14463d488490fa1099e420882710fa)))) (q (q (ReplayFast.packedGroup 6 0x2dca845ccc5166242260aa809ea10f20141588754a10b18248035083858e0b2400750818f9e2e2c09c8263153941fe1648765058e003c1628de909ba105c20c86630cd60764654907d8cf21ba27d9cfb30b4941ee0968084a0f31e54106507785262aea482c1a11209102620480b8a0eb1efc839c35507c141260348163209202f47518833003141c62718444a0df1e9c2f087cca0db1614042506b8b0a036a834c8031c71419e26d84cc9fc309247f05065824e0412831c247045941860948400a0bf1dbc335505d8ee619aa82dc5eb07661f52558c42708422ac282cc6ff0ccd065e3089055032e415c82c4197962a23ec0cb50599d3a2a740f5823d1079415e0e48ee10c8d41560ce8197832e2aca829c5270a8a067c828842105ba0b843af82bf0242189c40d8243107d41460cc82bd05b92fe65fc8544920701a4481479f8d1e1e7a827c7151fa5413638887eca0971ecc3ab8626920b2f841b98d06920710944818904a0930da40d082e0a08f115c822c52f0b9a155a821c5f30ae141061ab82bb169d40fe2f48bc2a07b0ffc1fd8747101124160cf89050ebe2c5a81dc41f0c2618a281cc163016d40de1d98abaa06b1e9c2f087d0a06714bc2e68558a06314143f8502f8ffa1e62816c8030f3140ae2d190298a0e1aa2813c7170bea1fca09cc13702721f42812c7f30e6a1fba68fc29506da347a811c7a50f65408615f88daa03f05f40bb82d89f7f10947df8c288e531ca41f0501d87120bca80dc295203314543984e8b86d23a2a80bc23907b140562bd854ea02737b400a5011910e0692807c4ef0c89403614183cea01708a41e48352a0130db41ec4e3f86d638fa803c77d17220f6a802c5e908a6155a62fcc5f184d400e0a380a4a00319f43ce4fff8baa19027fec79b0f2e1a241904eeb80d23baa7fdc8070d1a1e7a482c19f1209079e0f387b29ff307643324ff783b219aa7fac6bf09a63ac279bc3731e6d156e62f855a9187208446143779042230c1bb4ff38bee168a79fc7a51e7d3fc642989689fdf0e0c1a54fed86fa0d2a75dc3ad1d753fae3d483b71ad53fa61818f6897831bcc5e0411987be04641ec4fe782423f9608d83da9fc71bcc2ed87cc9fc30cfc1164c9f8bd2327a7efc1d5054a0a127eec36313013f6e64d87b29fb3019416d4fd783420da416c4fd58f4e37727e9c2290d55329e3d48ca69fa31bfc77b4c4f833e313c3bd4fcf82ae05441a74fcd82a603627e5c08b02b60362441ccbb1106068a7e4c6130c2a204a775c19f1dd60b72482c425162e0b743ae89049f8f0c7c3cd4fc5852a07aa7e1cc1f007211e27e0c7a10dda347a7dfc75d0a893ef633d84769f7719247dcc08f1d393ede213842115653ed63898de89f6713fc2d44e158bae38527d8c6d50da600ba7d7c08105dd3eb61aa82f297a72f4c2444fab88b2116c54f4fa987320e6c0174fa789c600ba7d2c0fb0b513e8e20a847e9f430d3412483529f3f1cac5a0877a9f3b06e431c4f9b852a1cc27ccc36d05f2067c7c94f9798ba3e5649889569f2724cc4588f918c4e3e3e3af82d89f1b1f4c4c68c5c9f1706e47c4c6d50da60bb4178812d005d31c630a82bd0ec52ac60cc8ab097c30dcc36087b29743185415e88da92771e8435a86110dda31c43e787cd028624ec7c4864517c224f449f84d312622dbc4ac8b150f661cac090823f10762e844234f898dda1e8463887cf12761f3430886b51f1225644ab893316de2c5431287b309a6048411f8f869f131e843768c710f9a1ad4303872a98e31bb430887a10d6a264c4c88995126624fc5b7895b162a18945db8c710f661cb411f817709a6097c090883d108622a444482971b62068a7c3c83d1f0524ee37686b504d209845db893b0e592f661878bd89f0b053404f4f8389de050c54e4f8180c23dfe15f82da80cf0db417d88b112660b8416c806700c21d7c15e86270c521afc360841f15652c3e6ff8b0e9efb1a2c00d84b29ef710ec59a4f798dfe19927bbc5730a062f3a7bac2a900793dce2828bce9ee3110464c4f6f80a202127b6c2af0ea13dae11983329ed301a464a88a105b5327e3798453193d05ee0bd81a49ecf149c4158558991f064c6474f6580ca206a7b1cc1f0ecd3d8621c800e9ebf21b44894f5d849e0ad27adc4d71e5f210c7974f598b6e16e47324f57851a0f62612c2fb18493d56248841508893d4e20c84fd08ed241648285449ea3115c5184f4f8f520ed45bac6f50f9d1b963728b749e9b07c40f6825f05353d2e01388f69e93109c35b8eb09ce31dec73889689e8f0c0417c8a2a9e8b38943bd4f4388ae3d06322875d0aad3c9e1828f269e7f3ce479d4ed38a2a170430785c31da53cf646f883e9e77170c2e0883a9e730d9479bc6bd0f6531c65db86b518e22c52799c1ef03da08e414d4f1f860a058c1ef4f198d721cb2783c619038e191a77fc6d10ce2394672886aa9ddb1524773c41709b61112740c5a5104e154248bc91713a939d61d78f1e9cdb19c45df4e3388ae120a6f6c835107d33c628a84570aae335678c8482977b144c26a872a975717bc01e445188a202e25c4c43f16692cde02f8550966b15dc2a44b1d8c2229f24bdc57b0a99245e0238a04914b184c46f8428908b0504422418183020872397c5891255044635d872a808f26ec088804703c50a3e31c863d0d0e) (q (ReplayFast.packedGroup 6 0x95417952178bee00f290ac817107a0af4745521389c61542908c1b91f3a18ec27190b8a41f2d5c81a520d84ae095417a520b80fa0c3c6e45209955a1aaa19ec38d07160cf401784c30b4d481e28085a2a40b014404f4d7782ae35da901c4550a1a1222900c76523ff19a433191fd850207628fdc00b0012112401681c298d31f546349126a25f1bb48978bb6a3f347e454487a314d547e63d087a714d147de53387a7150d47d635786a904fa08b278cc2931e311f963f286a8a3e709ec11650a1a1421eda8f8c255005d40063b59000a1b725044ca894311021bb42eb90db184d33663b48cd88f3f0c6c403879ea3df13f420c84cca3db00bc07a85a4a3d71dac33e8664964b19fc59251e98596003a8f3c71d0fe546de0a691b6a3cb184461451e382ae47628f0c66d0cc9477e2128482a3bb19c433251db81f60d428cbc691232d47660a785a4a3af12b425891d58036163a8e9c07900b91c3638687ea99db0f1c676409d813a003a8e8c31f1b11473e27a8f22a39b025c00751cb848a0aca8e4c15f1c05471e0e98212a38b094c1a551c3a1f22fd476f51c1899611da8dfca11033e26f26e0cdc1137546f617c89baa377054c1e651b9942a1ad450851b780ae04128cec7ef233a1faa657c425195d46d63088624a367168c8d8c4f509b214828d7c3a10b4546b604d8570a07301a417d9038874f04b41d351ab8bf246a638b87eaa34f1c643f64cd58a4e115c212851519aa309a8d2c47f234712cc25a84df0891468611a89b4a33f09d410a519d82a62c1a8cdc41d0965466600d8216a32f006c10a5195850200f28c9c6b50e02296284bc36d212d4646168918ca31f077c8c54eeb85fe3baa70ac3d31c29011e168804697471e845d1509786ea425a8c6c1df122d462e3e18916a3130b4448b4f2d8f4a3cb2023c7c3008d432e25d90ca989f0c046274edf8f523b7a820c2f920813a2e17c8e8a9ee31b747b84f398f4a3ce26f5c5071bd5457e3d2915e97671dc45d9509b8e16426a76cc7731db1417e388905e830308dc0c04ee984f23ba288dc4fd22353f860c78fe0a0c7061c8314f8580ae3e128c3c4b309ee12da8c2c2f9131d2fb65f6803ca307293c5448ef314b9460659b82dca2ff1d5c3e6517d887e15428bdc5d708ae120c7a088e8a2f30b2c3b351779f0e120a61ac15f186945d640187b6a2e71dc43b3517180c20b7288acb75222945be2a8916d85ce1d9a8b5c009010945a63788edc9fbb1e947ee51678f4a0d8c0f35165887215428b1c5db17854586040831305e1457e1b187b2a2bb06e48adc30d05d945660c681d8a2af07648aac18d0ecd454e0c281d8a2a319bc3b5879c9ce7201c739514f8ed21ff471e514d830e06fa1bdc8c306f52ea65d484aea29716142a6514980be0bd28a3c22b0d55451604082f2a0970db40cf8f99130a2d0c8255143801202228a0c3130b0a02046c44d53802a01946a9513f8e021ffc1e187eca27b1fe45e2513b801a076289cc61502ee189a4a9c9530df944de37c8daf04d2449a89ac41d0c4944ce4988624a263002c042512f98d21f52896c013060a058c14a85150c1e2484491889311da256c0f88ead0c463122895c23d04860f82320c5db0c8144a64198016a24f18443235125830a06fa891c3070ef5448635c883aa23f1b2c3df511d842e08540c281c2a237106423c511990023bea88bcea31065445637a8730a22701543b34aeb8d662baa888c26b1539443e29785e1184d44362dc85b7107936ce21c8db2a217002408251098fa2441e0a08558a0ef0a3483b51058d7a0a4c39651038cde1e62880d08107b543fe1b786bd130143f604785eb0ab13c0e2798f0297072f945a48b82a1f706cc1794be380260c145f14bfb883a2fea87cc7a506ba1eca275c4eb09e61caa87bc4cb0b4543d621290f08e531ca43074f698482398a5e8c3031ed201a45e850f3847a0f62392c6b30e4a1efc1aa83d8a1e31de45788628a1df040c1a850ed86c60b6a62fcc5f0ef143ae03a8590a1d30db416d4f4b9e96145a47ac8f50a2d439e6048624a1cb25044ca8ce09983149c66050e386aa0b82870c1030b513e5628a84250e563e5431250df98d21f3a86ec52f1c6a40d279ac2bd1e6940165f28b49200a1bcc86dc7590f99436618c80e0a1af107431b50d581c2038c02880a4a1a702042a650d1896a3e8c25b50cf806a433644781cca1971b4c21b86a90a0a106a864c35d13dd431e158874ca0fb19cc83e4d39871234e2826c76f209943164cc882d07b1430e0058086a18308ac35750b985e20bb409690b8a17f0b1417690bd870a0e1c01750bb858e0bc417686390c7604b427190b984ae00ba4a9c82312a5117e2eb87cd0aae13c422f50b784520d2c14186aaa16b055c01e50b3820200f25bac26116e942c633e8b529f772c645f28f410aae157437b875d0a6214cc7dd4f4196322f947a050af862a0c5c00e50ad803a12c2855c2950ef62d0439650a98be6429e07f85a48a6f15e42a445358a6a14da852c2c51f5d03b62cf813d022a03b2851c7bb0f6e0e345cd50a1955a0e6c3dd509f8aa218d4179509d926622c47c78628a13719e484cc1d50cc9311635f8c44a12f0d8c1b983b9118e20ea84ac4670cd1424e3fc8bb3212200f42fd83c70fdd42463fc871d078a1fb2847c5c30b823ce440c508d8ffa) (ReplayFast.packedGroup 6 0x27aa9dac2a90ea130fe50c8a2d13d630fc4da4bab9756496a9d9c6810d1a11129d8c27b04ea09629d7c7730ad92b5e1e48ad6a75b089435753ab8a1200f29d4c7a11405324e53a8a8319262a229d3c6850d2211129d2c77327472b1c3b353a19f0a15ba6c5c5f50e2e362a9cfc351273b040c007539b8be232b29bcc2c526f14e6698c82250d561abc264871ea72f141c38f539599c228329c9c77525494e463578223001d4e3e2d584c900791b9e40186e6a5bb00e496e538d96224aea9c5c191001d4e265058a51008e27729c3c7f90dcd4e1648b89eea70736f40075381a6320f329bfc36306ba27629bec05d001d4dce7128dc714554dc658882eea5bb00ec1e84d579006355a93fd2dd26e24dcc98c927f0872478c9bb937ba6c6003a9b7c3450ecd49fe9b9931926e24b749b7815726c649fc219800ea4ff4dbc9ae927ea6f342f41795373a6e6478c9b8936f26324d8c96e93790862003a9bccee724fd4dde571800ea6e74dc41d0927f26e54dd6346867b0e3d4dce2d383490d5d4dc698c92dd26de055c6f5803ca6df4c648ec936c97232e44747536d9b4600f29b2d35d26ca110a9b5d0f7001d4da6555803ca6cf168c2d28ee7266e4c3a999ca71150e2a149998a78a6cb00b48fa5363807a13fc8705361962231ee1648c7aa6bf15d42b685811f090326064820ca6bb136c20b8442a6b7284c3768a14a6b3285c543804713d14d5e12c802ea6ab01dc02e535385760d5c19a5351922e286a9a7c03b07994d368df89d6a69701ec007534989224d129a3d3370a993c9e7938edea68b105423b534392e2261c3bc90f914554d0699e87510f1e202a99fc31305dd4cf624f84df0a3d3fde33e876b1fed2a4e5498a00a6771e0c3b35339900a1d4299bc05326294cd654d90f8a66724ec53f533198024c72997c02b005a0e8a996ca2506da278a995c1af04b14ca62af84769e4f39f47935327879600f2992d2590ef54b7696e9319007a055c98c9323a3b200f2990c9171c42285a98fcdcf0f52286298ec7d10f9e4b9c37692e8a637285c5058fe913414c66141827b0d5549fe93f86a8a62f4c4c48b8a1b1422284c49d8a14a62b049408252dd80724b7401d8aab07a14c4e48b8a18a62306ac0c84c4794be29f46238a40a61f128c2a6530d8c4a28425ebc2bb17ad20a653f8a771476296422b8828a6171dbc8aa866a97f32fe43bc53099426289c4f28c3f135d4c1e50a8a2913ce08d44d853058a4e27da981ca4b0a4e2962980ca4b13ce2dec4d852ff96b21efa97eca0d0a4e282a97dc4a3092215b297cc5bd148d4bde1878faea5eb4b7c54452f1a5e229ea979c2b310161d42978c5bd14914bbe18a82eca5db2a242eb8a5ca5d7175c52a52e98bae295a973ca830bae2962972ce7d24a14b8e53b845714754b860ed8190a5bf16f452852dd8992430296dc5d714b54b6660087d0a5af1efc3db8383101d4b563ba8766a5a70bb41798313010d4b463bc8a00a59f2a94966c5bd143d4b2e1c6802ea593137c22152c7858a209a962c7730ae54b0e2f9803ca58300bc2618deea57f0b1435586cd1ae6476e85e91daa57b053402b80a496672ccc89352bb83720c3417a52b98d6a314295bc2b10cf2085280ec2c520394ad684182f2a5671544958c05f1bf54abe3a8874b04e2091434282b2a55b10bc25892ab89b2106a840c02f162242028e3c1ab238d4aa61618852a54f10742a452a5a1061d9a951c6630cd619cc0ec52a18ce606b4584529f92b623bc3958bfb97f6120a854c47508e600f4854929d9b96003a94dc1b505e94a6604d803ca02705840b19012a52f15ec86943bd91960ef28e4d1c907bd03ae339866481cf039c0754e8f860e3a3a94ac08120294a4e1d084b0a523382c662528f8fee2f6a946c09900b94a2e3599074a5130a941065287846a26ba910c71b24414a16239800ea50725cc492860ea50311cc335527f8a0e055c57d527d8e2a49ee389803ca4f3221c41f5277899647d293ac47500790256020809486b70d6c701424d842a084c12682b6a4e71c5c3f94b2f8616004c5975271a0e21542937c24d056949b638d871d007949ae0dd90b90c7949a67058574a4cf1c14153874ea4cb06340c48210a4c70b1c00752618a4e319292fc3c70fd9156e293855b0ef1420603e82eea0131d1c39e82589f4f33bc29b812d1f4d2b062d285a301f62b0243bc36d0f42234c4c2899320120f6c6d8823d2102046c43b525d87b22e9c16c4cf7900e33da92dc76d0af215b26b7c38b1add49664cf9257861227c292ac5830d1a338a816c76b0cf640b2929c1ad0c75494614a8f1e97b71eec5ed87b69cd319947348668a21b1acc6254f598f5625ac4b48b6f169244347ac86f30bca1f327accf391eb144364b48b491e9e25ac5b78f390f561f445c585e7221a2a72927c4ff0d51493638c803ca497089c01e52498ff238e2923c5ff0fe5491638e87eca4871b943df524184560d4a91fc38106fe00ba91ec67117d948ee56587bea4731eec3db838d0dc948de115800ea46b1fdc851523385da31e417952318f9e2e2c61150f3848643ca80bc23f202d48be1a491f2a45b1c0c915c705007948a603a914aa44f149c54c522585b20b74314811d09aa20fa911c1a1162a090c16c522188d6199a90fc6cb0d59487617881ab001d486e12981c2a433))) (q (ReplayFast.packedGroup 6 0x4142a681270246082c2c84c6795562044a0d803d0e32502c9ff86ab0fe23ba42a688cd0b4203262c88c6701920172a21c2af28562aac24f843f0c6649fc20e8767283e2044a1685f10fba4d249a086ab28021a740078055007a370c2a682710b220c641068829802220a45008779288325c44778e32979b2f345044e3393e627dc28a8e32a85b2aaca17541f8fde50b43f64f1b8ef2115c7a08968855f50ac555933d093e18cc38093410d563c6ca0f85a50fb21d4495782af055208b2a0fc70126823b14a0f8df49e37127c380942b15564d0421f86850c6649fc3b390251a621fb42e587ff001e00fc164803d2816280c6fa810d14023884712896b12d22e745f28f1b13ed485690a8a9c9e3727cc4dd89ef13aa11442e0937f1e3535f60938d7c84170c6406c820b07f550fe4f98c2713f938ce4f98e3313f950f65248a43184e28c2830c12d20c150ee03b8b12a8434d047629420a8732a145278a5d13d626d4293943780d22fe2a1ac16b01b550ce1b194318b7a2772a17d24d0fe550b638c8ad8a857078c50154298b7a290a646cc8d0b45509e9ae9403a1b200f29fec3fd08020c6469553f78be21dc42d192fb26b94c6e98d89d6834749e40d153db823e2fe27f8cff10ef13aa601e8df3001d127e24f8ea927ee043c26187bf16b21edc407849f27ee043c1d08ee70946153402f87b709861efc1aa84a71f5217dc2d293db028a053441387d713aa03843b382f705724fee6fd8a00a7ef127c75493fb0d2a128c9fb87bf087615343db936725fe3ea4096880f073a1f741249208a7ef0e849fb85a28e53058c39453fb9d5249fc6c693fb28061a7c9b384a309224ff4a008604a847041492585070b4d4e9e52393a7149d4ffe86c84c326821aac11093e0a1b31aa413e86ae963b0c0c4cf449f9d5210749ff940321b2172c24f93330ef225aca118931163a50964fe86ed13fd508e4b5896912622d2458e8c93a63e1f3258eca75163a324aa0ed31f1979362e356803b0459127e75493ff28061a542518491093e362c86c85f727ee10ec2a6941d284300bca0fd40b0079507603c941b807a1c64a0cd341001d4fde22483a1005600b49fb541794ba293c4f58b7b136950569e88a84a1b33aa49ff940321b21a548d7843b09465032a09c1a90321504650c8d151511503e01b871f27d550362d184c90a9a4d9c9ed80370e3d502e38c82210d55502607f800ea80f0aac0c781a9031a09641f7820ca80b1ad48af50d98b4a168c9ff94031d521a5425191af0876129c93f841d0a9a4d9c9ed8a8b00a605140a686eb0d4e003c0d490d90eca1f5c0c881c503fe07ec070840304b20d54a028a1714e22a1453c8a7f224e1ad44a09342a80b1de492c896b126250145398b3314f55016a0289fb16661ad453b540593021d5c3d2930ca1b305340a292a50fde209c86c8810a80719fc6c68ee7277a1aa42d4871502a200f2a00d4031a7f1dbc69f53ff9d521a7c34b84a309224fec21d927f083a5004a0193ff0a9a4a9403d80830c9e4f72a01cd8d209a17dc3ee905f1b861aaaa00c5a51d521a7c34b84a327f610ec20e854d27b6014c007864f0e22372c9ffd3212626245c4b591b914224d34498862ca7fb36343b993af0be600f493e86ab0cd6088477453fb9b1a11241d0802d0d5e043c92591f4a7f318949f7ca9b22bd4fa638e81d50cd54f9e0da82eca7bf27ec9e4c93b13fd4e9e525893b14913dd612482f29d533dd446c93c9274e1a4426d93bd0b52043c3df86e30b9603941aa922d0d5a086450289ef066f344c6ed87a91d520cda9e4d3c91eea236477d87bf0e6a4fbc21d92f39f524e127bad2f31eea10749f3810f09860e8477393a7094619dc9ef87390d4e4fa42a6932b810601ec588802f2656003a9efd3e7021e3b9c33b84a309864e9c1d08f75083a15349ef93e9922e285c50889bd269a275c509830127d14f9e9f393a70d2200ac01684db277a4fde2d48dd9001247d29fac36306714fce2b993f180a2003a9f2c54d27ae13249f29341a4961aaa979cf7525e64e9c348802b005a136c22393bd0b524f5c0878dd9001248b4356822d0a9a00ec1539340a7d703d407f93dca5e73dd49e486770922129c25193e725e61bac08783a10a9a31e49f585cb0be64e4c9f653eb8b4a049402991b7028a15bc0708775254a0212979d3e7279219dc24f84a31eea4bcc21d93eb0a994bce01b8449005a4bca9f3d22d2792128c9f7843b0a9a4f5c26493e6a7df0e8435453ed922e285c50c8a1b1c4a373c65e4c4d945e288498f8c4ca7d710749ef8917142e28449a68a131c4a4fa63bd8af116714f9e355924b27cb4f849f1c22100794f869e5802ea7bf020c03d93dda7b200ba9ebc5a3278616a29e4cee70d361bfc3544f758e0249fc55593c9093e4f5c3ff87f10ea217dc7ba53d7a7921a4424f84a30e024f5c35486ab09860e842a693db0fb2472e3a8827123954f6e2d28a8b00a64f6675f800ea7af4f24251927f0e021fb43b38dd10d560e840c793d58a9a4f4e02a800ea7a316f452653cfa69615329e6d33705e54f2e03c800ea7931c0477386a8a78f297453d8c27147d33ce67989d4a78b067c4dd53c382a24cda639cb4918e54f0654989d4a007038c4bc900301bd4efe50883af14494ef677385a2a777385452e53b994320ebc51653b7833e) (q (ReplayFast.packedGroup 6 0xa941fe82f714025044a0e877b14362a0c5448a4112d625c43d2851516de256c84787309e0b048c6684c938eea324c2d285610a9a04a40178df705560c641fe4c93a66e25ec6954209a07a082420048cd894e00dc980940f0e3e20243ba85a50d561d9c0a5818f045a0aac200429fa63611e414f8605119a1d948418f0500aa016401e8c93181a05c2782c2cf007a063c0c6934104ee0964782802f0af640ae03f854c919b1d9c4668561007a153486c807927fe00bc353827704b10a7e23c931b0b4a4cdc2a6902b0af63e142ba8765119a00f407c829ea05703943ba8767210628048bb902aa63700e4980940f0eea169495285cb284640ae9e0931a81b7036c253c4c92055036e93f849f0c660324361868b01b6202421e93ed0922128c25385cb0c0a4cc43b28573183e026400782c726824d449ac8e1f0dd65072998c6050ece15a4466803d21b2168402e82a1005e50ec0388129064e40f2150c22105420962253c49f0d16129c25180c924fe169499892bd266e1dd43b3805b19a235f4a1a929d064d4fb601c8037281e1c7c9adcdb70802052c2d240db893e10fc34580c91402036c9ad8d9f8992367a9adc0c9093e10f421f868b1402036c98086c30c664cc42e5942726a2245c9ad93eca84f420c17682f3065201f4039802f007a088441b5331887a4c0424884a30c66169497d856f0eca015c4665029899240a28bbd2ed0ef225a45a48dcf22ee4ba497393310dda31341d7941b8bae28328bbcdcf0ef225c4477896b11762dbc50d8a8313da28bc520941b21f243fc2e1860717ae0eac26b9176a84728f453c8a8714fe296c28a86ed22f5506e4f682fd145d3b2e7658a28a693503c99b4c93a1b21684097829f805e088414f82588d87032424f86c3192619c43398d8d1b86110458893849b874d74087942699271b0c064849f0c66370c34e93f708824d2450085cb0ef225a45a48c93282350945024c93992628129a4cb1103be0f4c1aa85a30b4a1324a078127266e00f49a483a50a9a096c1528767045e09243ba86ab0af61bac8ca801f041a0bdc500877912d625c44b48b6f12b62d245018dcf282232f450d8a831482423c80c54119b9e1ecc26b94110f9e050c2e185db157550466e78a1b1506423ca03c6070e615006a0e8a7d14be290422b8f40a7ef4d7422193650d521abc86c802b0012508c01c871e9b871b0c0648dc3093d4eee30c8faaa693049c66846c38192127c319932f073e1b0c338844321061d9c3b9864f0d5609240178083024e0bc42d282f70b96280498dc78112d22d2498d8a19145a4eec544531b9b9e5002361c39f265e032424f86330c3a107498d869d0886420c0ef839f265e0d543b3877526024d2403d82f10a9a0bdc2b085a526da049c12d83a3045e092435586eb14021de44b5897112d22dbc4ad88ef169250446e787b309ae170c421883d1156252436193f72803377450253f78c0e1cc414b90851f06050c2418a9d1fc629029a4d0651f66233298dc49f087e50aa980c039281e17cc2d24dc3887e1a2c21e8b11179b4e242de9312919b20dc925800e906f1aac8ca938a81b74bd43bc80db12d22d2498f8837263a0c1c1d789bc906f4c7c3c0896916924c7406d83af10574c6c50c40db943e16f451640c9893e03243df83550f6e23649c3863324fe10742ca8aab1b86172c2fb85f10fb21f749a4876726821aa435594010572136c10c88cd04923ea40178ee9001e0434096812b007e016406d84430d3a14ec0ef8f05014e20ac3ac89ff14024f043c0897111de20dc0368dfb2602277a41bc97111de25ac45d885710ba21bc41b8015179a4f4619c8cf1866604f4077482b99e229dc51d8a7f14b2309c9e0882a99e34f4451e8a7919e2296a9e8d3c127a1036e25184a7087e036a6e1caab093e03243df83550f6e23649c3927f083a169469f85a3024e136c8db802f1f52502c124803d241205143eb87670572370c23c8b3f14024f049e889fea7eb1d5c9a953d1a8821e02980c9db19622792782c01f064a08326e1c4a3094e10fc6a580db93aa036c4fa8a011fd2267a618c77912e223bc71989fe92971cc411e872a90530ce4782833483f71e949fa40c9a4fe03242fb849f1b8634fc01b86330c3a10747f985a509b603d40a280ff27d600bc00786eb0d4e08bc41487650ee21f5c0c892e1038a07fc0fd868b080609642218355073e0bc40408c310ef2252c4b88a8114f6297451f88ef196130c651e8a7914b629fc28a84571862192a4a5c77924b225c44778941129628245098a0d08ae192a4a5c7a50b86260426b8027129638cc3614829819217dc2d280ff001e05d407a8ff309b600bc93f849f1b8605340a28d3f007210743b387ef254a0ae4980843f0d3a11e459f88111052501a980c4db005e08bc2d280e5083a4d749fb80890946129c34580db28724f44710896b11fe2dbc45d930128620d8c98dc5bd14154c0698d87a506720cd4132821d2852226c79f93009b8717dc7f985a509b61c049f54c67807a03e43f1d40b005d0abe1b68a0684171c043f840c9893e50ac21f84410c6649fc55582af28861d943b78771191a1a74633820b007a1c64a0593ff054a1aac017854d1b8603e4064420ba4fe127c319942b087e0abca2187650ee232343b7869d18ce2aac052820b0b4a1f8ca0c420ba66e) (ReplayFast.packedGroup 6 0x4dd63b793e8a4ff149c61344a7821e129ca014ac58ed21fec67d43418e3e4dd43378ee68193032493f834126f649fc0648341283a4f9493f80c906822b14a0ed0c10b42490269ec2cb1a792b162d08ac50699503622385a124822b141a98225045200bc096800f281a4d8aa08cb510b42503e563834ca6f7111c26d85a12482111c2d08ac506a64dec1128155001e00bc096805ca6f7111c2d0835304524dea223c4470b5149061659240a81b055402e48378bee0b34081900b26c50d06064927f0b46169456084c9044a5034112810115c60d041298836a81b2b1c1a553b58e1e1ffc9da54019c4a32f29ffc10106a54fe61c587bea7ef0b343b353ed958a1d9a9f2d0e1001d4f8e28185070cd54ede0fc8284a7674edc4e85395a67a292a9add43f13ed3c06162837d25ed3766827803c9b1744dc55d4cd180be2fe25aec70125812d4635490d90e3d111e1a186ae819303245a88b5d19a21edc3df8803088e340c22286932709111e0648cd10f6e1e3c3df8fa909b64e6c6688b5d01921efc7d484db16a24d6c2234cd196ba03246c5867b1dce11140158cd115f9362e0648f0116ba2d446c5868d27663b9c015802d273615e42d185a9021e3764302800900761c0c9f14601807618026c5c0c91e022d745a893951dce1114015802d273615e42d185a9021e374c6ec86050012362a9f1c22d0d594e6e9eb854ca72b03243498b5116ba4c5c780843b0192128c2a68083005e01ec2488b5d16a250349ca876d1b964fca9cac00f1ba63afa9adc67b0d1a3212780c0c916ba111c33d868d16a20e846424b5d96a2032434086891e022d7473c87bf08824cec8ba878f1f5215340968055005e003c75f89d5140a1bac4f78d131a2a26649a4c82d24c727fc4dd8e7713e13c0678080c90d122d449c25189a31227ba780cb5d088203243198f0106222c4484182ec9e030324337868116a23c04642d0d9094e3212780c0c916a218cc340866f16ba110426492a50eca1e243b6878b0a9a0bb40419349074616941248dd30d552d7606486870cde1a049fb8b5181921da45ae8b510cde19ec7738445005633443b34b5d81921fd43db4b51a4fe03243b4942b1e022d749318b50a30b49343f64b5d8ed23b9c9de85f70bea4f5c01e854d0e321e3c3f64b519e0249fc064942b16ba4e5420e869316a22864539935b14f52d46064927f28563c045a8502594da272c513896113c92fae0c4876696a31a4c2518b5d272a10742a6805f16a228444de934d142628544eb8a07170a0db417c8bea96a32d4453b8a6d1396289c8c289e496a3409453789cd14522d444f3502593aa27ec30886b527f12d763b487fb204a1fb42fb85f516b94e569ca8ee7088a1a64015932f062a33449eb82eea72b128c3b4854d1b964d2a780c0c924fe1da478092638ffa507a780c0c90ed250ac34086890ece49fc9318687083a4e6c15c849f0a9a017c7808a09137a28645098a1513ae283450384570a2a0db49ca4f01940627fc78089fca7371da43c7941e9e034dfc02f82b913aa27dc78089c1137e115c28a9365a37a4d92780c9f105f227cc16d84570a2a3c029cac2f926cb3c0416d52639b7a498a9b0c6b520814d6e4e88a2d13d62d46308819f16a225829abd42914b94cf62de8a8099a316a40878cd0a66320b473b522b8dda329a24fc771273634c42828478855f29ec52e8a81196228fa06dd37f055e275a064d22b093e19b406480db0f6e1efc40792ff072a136c8fa86a90d5e063c3278766a6433894782877b12ea20b44f7804713b226e41d78e8ea5e725a45a492db9a2a27ba915c49f0192036c3db87bf25b64bcc34293f7088248aa98dc7a91dbe3b2c3e652f38f6e1efc96d869d1ba2136c97953019d3a192296dc43d0d0648ae5ac880ea31728241d78a1ca2b72c448ad4f05942a011c4f34dc380ae003a39cca13075e289a14fc155053d1b0e96d8a86853f05342d34209a84a1f3206dc0c9093e18cc06d8685053e1104253820924561aac9a08dc30b4a129c302922b0d564f942b08f048413127c14f84a70882032406d866d0d0a1a0c319927f267a1b0c10493eb0b4a17cc3ba8f04841300dc0ed810f094e11e437587390e6a1a9c10485a50b96052c2f9840108062c4417b9321122e25a4a008a16841303fc0a681450412003c2018b1103220bdc19389170eca303450b8a1b141a175ca0e46c38d0a19b401b81db021e1a0c4058c4d0dd61ce4353918b0b4a172c2f986c2a31703fc104800f073e0b1c0c84dc39d8a4f8c6fa4c9381f21692626d2af0d551b0e36182a11326243449f8b930ef228f453c8f4314b51b0e5438a2f13a61de4183940112d10a866268ca7272a286214fc49f01b61a0c9ae93650d521abc381810f2495036e064849f0c661b0c06d86710ce636346e18441053e324c8c587670ee6193c3029341054216928c5c6731b1a19c414f876522ee1aac9a0803d04f20a849ff866b0b4a4ca42a651778e2a00f2847c12f005d0a86762802f054200f281ed361001d324e24f863301921b0c06d86731b1a49fc3388dc308820a7c4048c930c9e3c169529384992700dc9f5935a919b462c4f7429fa70a420c9194209a7d603d4353935681b70324361849f0c6649fc20e80db0d3a4fdc0ef8441094e0a7c1e988cd1012082464987671e0a16942e5803d04b6))))) (q (q (q (ReplayFast.packedGroup 6 0x4b2aa58cfa90f7d52be1b389fb1376018c1b3869b09021c84a528a4f0f421de44b5897112d225cc498949312822d2449285c31e5252645e1948aa95b2f0c73287d0a957170c732502188424082a53c00f00a60bcaa50c5c71cc951b6261851d09c90dee4b48b491dbe25d441687d528da1bdc1bd4ee184e21ab2304d0bd058a08f61a6834b01f63f92031c3670d365244770806313f9065e3718a2680c726ec0cb80630ef5065e18386e313e1018e03189f4816f1b8c50f406392e22504a4c861112d624c44b9886b112a1204a508023004a23ec0ce823d167207c421085d70bb617740cb8847109614b441888e5002e117403186450f8a182446d8049016d3b86a5389fc84c33b846d7826104d207aaa53d4a7137552a6360836f1aa9529e3bc94a3292152962de8a02a947280c4b589311e52524c4b8894129325272a50c97112825264a4fc5db281952762ed85dd29373ae454e549983921be4893549787524ee416290bd069634f41a68225037e2a2c179546d92ea20b44b5893128d9525626b86249fcb0894017437192ea20b41b88fe4a92724c435f84d3236952461b389faa91f1b2c560822507162adc877800f059634f4a298fd306a2053c01e548d89861392a45c027107a23dc54e8517291304e43075487883a31bc0644eb98b8620f21bdc83d06f63ae454e514d848e4532a36d0f311f550362ee8edca44b109c35f8624a0430c0436289451292210c0358f35102a0b727b2c19f06021dec4b589310c52108462784d512e2250444a905712ea20b44b48b49173a3d9437b9225076643cc81086c50eb6252471f8842a44b0c0442389450d8a008c91182bf032d408687986c5128a2524423884302720dac1ed4f65833e0c043bd896b126218a421089711282225482b8b9d189e3c1c810875b1d1648947b282dca0430c043bd897112823c1c322864712d22d244b58cbd0f9e13bc0a18f831d3a3bbc810526b8aa216144134f8988ca003a567c02d24d50d9e7c4836728e650343688acf0c7a3e2c9a881b7035a47d426192fea81b3e24543836728e628bc3688acf0c7a286c0c98f8b13da4cc660588a1914230b2990c07b0aa13e2ea0688709f130d9ca398f891f161b4431e932114f229fc3769487142e273c998946d122d4cc650b8a7f0da228ac3df8ca7075e50344cc933113d14c86a3983670da218f47c48f8b2642521e0d681b723ea521626194818f6e4bfc4075321a8e60d9c368863d1f123e2c990938528db0e4c43853218da21efc1aa940d264150967d58644a81b094c36881b31f52130c8fa539385ee13446fe4e8f93fe26ec74789f09f170d9c3688ace9f130d9ca3986db159e3e2431e81bb036647d443884c31f513e261b394730db618f4a0687b686cf0d9c5024f878b8e171441d436786ce280254ac585152915a60dc8f8b0c790d9e9c9946d0ad251cca40868b13de0d9c3bc44e98c623e22268c07d05e90d9e98f8a03284a25a45a489711282256c4b58b6f0f9e1f344dd89ff13fa0ed42748f071f0e355439584eb06ce13447324f8793fa27fc35986bb28ca18f40dd81b323ea003c261803f005e043441f8f871036520e30b8644a9034e4ca36931f0ad251cc34e89ef03723acc31e87790da625a45a494250f9a34542e5947927194e4ea3693930d162332a3ec575093615c2575cb9d16de457c5758b1aa72715a434e946d28e64e4c98f877912d625a45b78b49140627fc4fe89d50dda457c3e686b30b96519431e85a30b4a06b40db84c3001e03e40175393a8da27ba2b4d47328fa1b2431e81bb28da06cc8fa84cb272647d426184cb0ad151fe041855099973b142d24569805e003c16480f900ee1d9c02e85690b4922f645e89930666332c3e7547da8da1a149c2547b86c60aec199430b86020c2c4ce547995161692a39c62f019151b656786d31f6251b407d82c5217a360c1a8546d959e3ec436a86d328da51caa3bd23f0b521a94265835123d343bc8f45473940203eca39923f158216a435284c9284e3f3c1df803ca8eb1a941a85473940a4f043bd8969169251c42e58ac0a8e34ea4104546f8dda27f22b0c5610a9151b63648acea8d70ff4200816b064d51a651f85bd1461519e9b18ae28e1b17d4386541184a621c2a06c6850e6a246c35550ef859a43ba85ad0bd06992b3e56794672052503498c90b4a81b40a45a884cb09865034a08546781922b3c31e8ae328ce06c456054678192003ca32c4cb08361aa42828b50a8c7119420d545f819218f2567d4570d0a032456782c50c7a06eca2f8d77070e42f439bd2c109861cdc272546181f60e1c5c35081861e4202567cfd328a625f455b86af0b4200f40ab8acea8bf3f4ca2ed4530079515e7e9945328ad3f4e3828fd2a8b70f0401e54598aea026c2c95457807a04042d251c5a38a06f2a2ad11b0ae9514e26487030d5151462a48551010216420c1c195057a071c0c1544f97062aeaa26c03d020216aaa25c9331241318e53c89cf14e2318c4f454498eda4beaa23cd1314095116265800ea88718445ef54418e022a5aa1dc1d1282550e6337867b089550d6340868d0895509e91f834ea0bb09f413c905ca847057c54e541d9f322612961c5ef2585500e1a5827107f94f3683293cca48b1dbc92253e993ba067c4e14ac98f7e10d456440c98192105c253537b8d3e) (q (ReplayFast.packedGroup 6 0x171441d894d0df613c427691de928b1a444a28a3714e6291c3d0877912d22d245f287cd0fa21bac1d488f724fe2954a5ad123001e132c12586b10452515e9618ac0928b1a44390861103c628fc527888313d6109487a81a10332135c3628945129232eca5a48f98b8e066441d8cbb10a60b4c2a2460982260d9c03186910e42182498f945714f629cc51f8a4f11062864308813b21ea1de4120896916921f4479588f90b761b12a2bc36725f24bc4304931f02261844a2b813b0ef225ac4b48b6f29262d243e885bd141652ae60494aaa8af018c34894688c130d9c03186910c1228fc5278a73110629ec30890f504821c842dd86c5129216fc421460980c64c3c08987a10ef225a45a487cd0fa21bac1d4860900564b02946c07525194c569878ac08227044c500530f8d9e4c3a8f2c2252629302636083651aa9220e60491e48227172c031869106ce220c6b98113297e528a089c8831ae61acca2b931f0b960d9c031869103be044ca5fc5a50b4652f6092932b9dce1542089c10d0ef225ac4988b6f02264794788d15f1055044e3bc896b12d22d244b8894116de044c4158d5506ca176c2ee85bd0b82362c5244883a8ae4cac93b85cb0b4a168c261802f01ea03e4a00800e8227293c51f8a7b0c2243d43bc896b126247941208971128222ec2128a190e4216542ed85dd022616ec9ed8e6282271d84296888302ee05e489387cb0df20cec199884102263c42a5dc5a50b46130c5458550a9732f8441d54b78c2227f2a00d453280152d69ed8842a293064c8a45277801a49daa57c00f280300f43829340a6570324a2b85cb06ce1c84117932b14e628442ed877912d625a45b78b490b8652bca0089e322be17047975401942200b411785c1223e52aca0054af86ce528e97c8a72a6574cac5014c5b8996106c62d8deea657172ca2b942b0192018c34885a52656528c0298550a947169487b82ad005200b40648105001e4fac0a78145295e1cd41cf8403063241ec2a8532b8b4643dc156802d223e06d4a2886eb0d4e154494a877904b20ba400f897112d24cac10689411692528a982d30513e952ce65d8944a95f06a41118258a94707146d791270e71525e00a848aa917132c12554578b96515c3678ac0a3cb29ec51f91e5149d51de26190c0a8af172ca2b546da8b64dda9d4d3a923b5516e26594531fa65132a00c6eb1b5d4ea626186aea3b70b148ed802ea62b096487781a9001d4c3e1c282ad261d48de57192370d554c3e11281b504b12a6e1128ebf156e2a6a4dcc8f71371448e08182cd15c62de41a985f31c0b08a401e48f78596381228bc027107a23dc28b4c538dee116c3224517953a145c629406380c62802711c3bf28b52a6e877800e89ab3ca454d94a880c7018ca48437b8996518a031c3670d36018c9f4837b0d9603243df94b10aa204b4017838b27090dee1b3869b00c64fa4390931509aa1acc6b98a95122e0dec4e58a7b13ca284c180904b1c46289a1bdc3670d362a5448b86b30c223ae4711837b1e8a2bc4a434eb993ae313c4de4e2381f651da54ad47f01064c3a530c1290a9913564fe93a906ce1c8434d806327d24c54064837b09aa274454a8917137a388c3e687d10dd60ea45304a9589021de44b5897112d225cc2e1949312822d2449291371786522c117947f005d13561b387210d364c5426a4a61a7d248fc11e8d3d059a26e6a2286a889ab12043bc897112825264501896b12623ca4a49896916922f0c4b989250b86522a1bdc48106f613544e889bf28da266c54a8f451c4a50044dc896b17261bdc37c887716de524c1d994a9293513561bd848109aa3d14a00896b12d225cc37b86f912622dbc5a4892514c2276451685c31fea2f84a454a618fa20ecc54e8a031262524c7948eb889ab0dec2408a950ef225ac4b4893116922f0c3e883a9292e1824a498f2909aa52ac50344d594c251b44d0437b8eb61e844e88a2d224625c44a0949906f627ac9d984d486f72744516912312ea20b44b98925060e0b44a4b8a95136a058c0f483db02420deaa36c779061225ac4b48973197a170c2e08b6f1692249437b86f92952522a98ac3670d36018c9f4931513f94fa636684c30a3a10ec272531580c6172c98a86cf0b4a2a2c6048611290e154298ac0c906ce1a6c03193150bae2cd44e25315a9461de288fc5a521ee4c842a893eb262940862a580b780ea003a031c9fd00c60d9c34d94af016e27ea7b2cacb223d2d7e48b8a10816f1b2c064946d09021c8405b89c30ef225a44b98b49124a2d7c3ad85bb204226e47b286e3137d3d963bc896b173a24c436587af0e4216fc17e92231086252436291b5162a2ac40328c5705b52d7e3e68bc30df216ec2df94b12916245c11789bd16be00ba05bc6cb019251b43d78721296a1d6c7b2902113ba4fa405b84d58c22313c183912312d624c45ce82d91d162ce41b584d51cc5408636594b09ecb1d6c36587210ef225ac4988b9d0b763d943d787212962391c3088e2513b2488c0cf8c4f204243c27b2c6110f5e3d94a5954b593ea51b424094b50ef225a45a487cd0df21de44b5897312622e7449294b6a8db1b2ca3654b797861b2c39085bb0b7e52c4a4588fb033a090c59c8543296e391e4028e46a96f389417089d8a96b184436587af0e423d94a3694b3a9622752965c23d1ade) (ReplayFast.packedGroup 6 0x279c880835714292ea63bc86ed12d625c4498895b12821cac28586110dda521c5d4510194ee28a44f38a4b142a184417e87790f520ebc15d896b12d225d419e88db169220b40cc8eef220226e245ec7a9075e0d5c15d88bca7fb280496593fd07260d9c0318697061a1a5424094770f7e1acca4894ab03265282a55c77912d22f945a4896b1262314458a87570eba184c53b92e914ae26bc7f187cd08be43f437a8b22a9230e4c3df86b3061a52840c981ab2922303c3b28779254a25ac1bd8931083a18b2a50c39305da0bd4163949187261efc36b8aad0db2360c03b948fa88a4f5a6c1c0fb1b06476aa3bc30d0726006c3df8aad00fa05ac09780e31a8a15fc95e53fda596018c9fe543d8f7e4cfc03e8aaca7fb203c85053db836a00ba9d4c24b15814a3608182cd25194b2e9658a04a6c734f400752cba9224b2c4fe528983a24a22965d2cb14054ce65a48208a597018c9e4522b950228b49158a18a56304a409582ee9a671d946999082a553292c49d8a4ea3bf296449d8a5ca3a701140364f238ea23c8c3565037900a1f04202816b17353d962c290d29e5732ec95488129c8f1b34a3b4c5b837e061c9d4406380c6281261ec001058205e41998339075a03ba4a2cd732801220e16583508f7b044c31447379c460d32362c27b0699150615d8852867b24c45ce854111b5065e18681b50419044e15d8199187a236a031ca010d8a044c0318367067a065c39b8a110ef225a45a487bc8e6f1b2c0648f65005600b439b41978d22220c51c8945142630040cb49458d9603243d78721179627943bc896b12d224c45a490370eb6251452486e30f7e289c2a8835505fa4ac24a2c7570b76477a441c6cb0192220c37187bf0f6e15441aa8745025a1de44b48b49291a52c4017838b0ac237743ad87a925660bf450348838c221ebc348872118b6220c3ac87a91412282c3bc842521ea25ac9ed8931128a30a2441c69118b61b2c06491d30ef225a45a486cb1106282c76f8e47143d220e365877912d22d243e686eb1b2a1de44b48b490f9a1be43758bc30fa23cac28f8131153a220c8c582b12671316e30886cb01921de44b5897112d224c44a08b4917ca40dc3ac92cb287a17cca008c5b26c61c149614c5b8056130c62d93e4a6c71aa4265800f26c608a456590eea59718443d787210b7627cc8efcc29162e3da62df8f68a06f1b2c06487cd0fa21bac1d490372596474e26184e50e8a1eda81bc6ab067e1efa19ec6c50226018c1b3833d0ef225a45a4948f14221ef676f91de867b1ef43bc896916920cf450981979dbe065a3dec6910f7a1ebc39086110ef225ac49890370eb21ea48e9833d8d961edc3df8735067a4ff2169c2d317f140de3bc896916921f3437587d107524ff487b86cb0b4a168c26184c927d627d4795c51f0ef225a45a487d10f9a1be43758bc30c2225ac49890371e56220c4f95037941200f461490f5054e090499c9036a7fb43dc571931591ee003a81bca0b140e16ec2df90368d8b28041b3811300c61b144fd51e581ca4d4a8efc6e3144926e61ab82fd07b11b162e586c50f7b1b2c06485a50b461efc87b87b70aa2130c39a8a8b27d60e2c99b46c58d221b2c06486c525d21de44b8894112d624c43d786910e42184447c87bd0eb21f14a2189b914851ef634887bc9f07283415d89de91f3175c51947bd8ef218444b48b4912e225042e586cb0b461ef44f984c30f9e19148939443296227d413489df21ea3e0c0d08ea28d8b172c36586c50b4a168c2a48551098615eca5888268d8b27f42e5877912d624c43d787210c221b1447c87590f52474e5048a0b1373109487a8c2927b6251626b8f6891f318443bc8971128225ac4988969169227cc3de87cf0c8a449c0a1826913ea13bc47c47bd8b96168c26186cb29621de44f986110d8a25ac49888bb0f9613cc37c85dd0f7a23e687a8c2904823b723dec5a501ca282c4ee82bb26a61ef44028a1e91071de44b589310c2243d461482411d451b16365945b15820e2c15691e489db23dc4dc800f1ae6132c7d2411394020d9c4fd8c0109da4c7c089877913fa280c5e1896b16de1f44a4994ab13dd15864eb8edf13b113b66008a030ac21b14276811306ce018c34887a10f9a1f4437583a90ef225ac4b889411106477c4a289fd0f421f3437587d107522dbc47b826d0c222f0c47c8be123a5251634882b1128a15242c88319247e0fec0688550a3a73cec42383b30282342c51048f9875223e44ef8103059a43846858fa10986022c8e9802ea3bf1e843e686eb0fa20ea447b94b4928b1b3426185a909ca1ab41a1874527f923e600784cb1f4a316a2b0c4ed00c61a441b382c5262a220ca2885610ecd220e0648ee71f4a35ca362c0630d2227ca304d23f047913b6500811306ce018c34887210c1213b44a289fb263e13b430888f9147e293c4418a1913d643d412082bb0ef206644b584d711b652cc36248f98c224c7c8ef813b11f2282c4ee877905760d8c4b5896916de2e7445d9493169230243e88f2b1cca227408f811505be066441448f98c224c7c09d842521ea1de44b58969126223fca498b4918521f4436088f92942275a8efca0914621de44b5896916de524c5a48c090b8e52b2276ca3914da292453d89e50f421de44b5897112d22dbc4778b4917c2171c3e687d104da))) (q (ReplayFast.packedGroup 6 0x18c38086c9278d4ff63d2947aa7db16942a8814f266d4f1e98c93b78d56418c31e4cfb95b23f4c39e8d7301f633ea276cad90e1e0f2441b84eca763107459b53a989924ea29b3c6cb11b144fe6b99452a0471dc46984ee586ba1e945b788bb21f20ccc3598ee4838307045004541946228cc4ed85270a813ae65248a43288628c254ac03d0d3717c40a9814f0d3616aa3a8ca2d143227ac39fc35705fa0aec959469b8ee251f4a2a41c180c61c0454a81c10e7a1cfc3658d730d9a1d4434d83c3227e48fc3b2823c8d37018ca5686b31d7217d401e83c50d361de44b58b6f20460d54a5a8a02a0470ff4200946b024607fc2d486a505091a6e03194b320c215442a684a30b221a6c0b590098632100a75cd4ad0fe20f149b4475180c6070439e87511ae603ec67d86cf15b22b0267dd00b0eca33ea646c3c926291d463a881c10d961acc54a877912d62dbc75c882a8ea307046b9810d00c61c0439e94b30d961acc54a87510b9632343488f4512d62dbc702ce051d732a6c5014e059422284c3088eb8991b1de44b5896912622e745f287db14f629cc5168a19147e27ac9e38a5d0c2231448da82fd0576488c29885330332108c55947db92d62dbc54d87db14112a6e9bf90228fb725a45f2896b16de284c4eb8a07141a323455247518b4a03d43a2d36706910706031870103821ffca568e05019226cc5558745007a4ed425485488e8b018c3ff87010d361f94158875086934fb42d241c18e8a3bec3ed8063152a38143a283490bee17d44d9870101924024348803d280207041cf84a7001e2a6ca368b5c95370e7c3808a9b27621fb2804c69b0a3e1d443a3c2a700790d2603183490e8b38140648a9500c61c043fb87450fb60e7ca2e869b27fa17d42fb87e12802129ca46803d001e1d1c01780790aa11d1e3a3900904424eda9fec7db0e8a381406480630e0243dc2d2948d27f9517603187f7152a1f6c1cf8e0501921a44a2e85f50bee50040e084a7007a4fa40079009005e51b607c80790a9604bc2c28170a0130884804545d9c0a4fa43ed80c900c61c0487b85a527fb4fac9f6d3370aa11f963f285f50a3d26ce01594c68fcb1c043f587f10fca514c4d943498e021fac3f887e50d564c6426184cb069132363ac8c26894f132c25347db80c61c043ed93ed191a1fc29f6c3c9079651723edc7db0e021aac1148ad90e0223dca3647db87961f6c3f0940128b64fb2702c06311b250aa646c5f70bea1c0470286aa95371c040168c8d28a61aaca0584cb0692524401e4a9580c61c049fe8a9b0e7a35cc36786cd2966020ca3f8a951b06153477384450d361ac42d4800d23e6049c3f694c10b212a6e9fe80c9153651fc34880c900c65314a63c02d16b95316380802f261e51442f8911e95374ff434d93e9153652be54a802e9537018c9fe869b01924fa43808a9b27d21c042a88aab2642447c9eb85f7099652baa61c76505dd53063b2807d267d52fe18980e3040e0bd2a5ac7b30f4a20aaa59c5f1194952b61e394918bee1fc27a8c00f00ee3b1400782c90b4a01742e585f101164d5c75e855d1ea229229fec063251e50aa1a4c7e706912a6e85e8a9aa66301cc00752cb8fc248bc2d550cd8be2003c04c947c869316949f58349079938be03f914a98a725044ad86f1224e097c3964acd8d6e20ec82882dd1976188c2a2406380c6281254cd3d70aa10d9e1af823919c9018e1b3806313f5113e308844e918b2b343dd483989864f5a227cb1515621892031c06314010d862938ba880c7018c4fe406b90722382031c36700c61a5c96593fd15321acc0ef8aad021a38bc03587790dda25ac4b8893112b6250458a91b50e5a2ef45db81990342097c42190cc80d7018c1b386950d2e077c96593fd00d62a643598aad021a38bc30889b1192a25ac4b8896918a224c44a08b4917ca0664a4391b506c2154459a8827025a4b9c52c85a51f6616a42048c530c0a1a947e78a150f52390498e8533089d0d8635989b118a2068464a896b173a0c0c556810d0f5e292c1b0842715620cac56688431f021eec462880f07a60de2717c61113ce3be43bc8c5112d625c4498895b12821cb472a8bb7047244e40d14a99a596018ca5692ff098632121b0c9e71362292c50a8c95060601a43d482bb12d62a6419e8dfb0a5614b40cc81a106c238ba979c9d706062682735d259166534a613c818b03b92ea63d48e411cd501ae50089fd25e60d9c03186970d2a4b2c035831900362ea425484a30ef225c44ad8941176e071469486b30f7e52345ac4d298dda34a4a3b4ba986ce018c34a92cb00d62ea45ac8e3709860324272851916a12ea6979836700c61a5c34a801b26621acc5d453318f7e4b2a979c06313fd39063d48e40a20302640074d2f8b0a1522035ca0127fa4b2c1b380630d2a1654a488355220252b43598aad159a04b48a5806b06ce018c34a869727fa4cc43bc86ed003625c44ad89410e5a2edc9798d2ea95b018c40787b7259552ae129824f04194bce37682f725e61dea035ca2713ca292439c8a1305fa1ea415d877b1bf625ac4b4806b173a22ec5a48ca70fa22e2c16b5101a9224ff4965806314ee28a44f3861105fa1dec4b58931290e203c3db8aad159a04b42a89100a9234b2c031880f0f754cc60c99477144e27949988a12a8ef184462851019452) (q (ReplayFast.packedGroup 6 0x25da935c699022e1db42be8d330ecd489e35a893b14a229049138a2ea2d34f2450242af94ba18445408a3f084a335415785d50bb223ac474893116322c5c3129443048245a2913d335199933b63b487fd1c5233b43f55003a5f24aa449d933c92f3045c5f98a051406045c5f9868d03c62c3c4bc868f0d021a344f78021122e400c4fb89bb133e27c42eb8f26a007020418b858720052c3e3b685791e8925e64f78117100e078c5f9868f0d02245c188920712f243dc2d287450b46003c695814f09860b1c58783fea40f161c86951bb830a003a5f4c45717d134c669890cd8eda4d7c2d250a782c602f2832c9851aa93fce005809e9e8b15b4698d11b0b4533b638b8cec96ff43dc8534117822e28024d1c1bb0c79221e50f89d918d6268a3d6cb7f0f7d0dee01c800b098a04142d5425d85b227520ffc8710b4a094c093802e822f07fc0e081170d2e018c9c386d128e618f40c98f8b1e8a27bc4f8896b173a34c208bc1ff00c6045ca3986d1240e4e1c31e81b910e20e7409385a4822f07fc031924900c6097437581c10d2a077c0ff87af0f86165468785a521ee168c3eb80e509861a843b380c90f7e52c415c805b06aa41940989371001e4f040ba877b12d6221c3d6837b278227c44ea87570ef625ac5ce8975105a25c44a088bb126237ec08b89f5075601944fe942513ed221e93585488f5b1eb4443425d83fe018c924825c9c7f52c426186a8865b134ca4a429993c618444f2425d80c607fc14c806303fe070434a877912d62e74498825d286233cc9e0832d06f727d44fe89fb06f627da443ca111426282c506837b8c22489a196ccf306f627ba12ec06303fe077c12e82998b4a43dc55585a3098652c455686a501ea03e4007803d03a23fca12ec975105a25ac45d8b9d1262018c0ff94310f5e1f0c2ca87ad2782168c26484c30996169412e80f5269d09764ea80e50eb609744fa832d1cde37ec03289fd13f6113c359942084bb27c408bc75b06ae26e408b825d0661045e69889d5202e1d6c3ab89b906ae0f6c6fd8331022e05e410e88a3113e226c4218887114e069414c86b70c4a109c4fa4d31985a27521bdc77125f60deca3e8d310d3646ec1d4803b13fa27ec4fa89d513e208d471f8357133e37ec866806526821acc22747ad973a24c43ad8a111426282c4eb8a070f5a0bf42dd92231c7e2082a18c5a50e8a43dc2d180f509864d3e55693ea9b2b00e49a74aeba842169254ad0f70ece169402d929c893f1c5c6ca41ff940651540ff849f0d162a5403187190e2e51cc3bc896b007a504c31e9063156e2bac0d990a695d7387c4158aeb2861515603181ff28e62a5438b8719093e00f4a09863d20c61abc2619455037652baa2acf1d24d616929c5c247156d127e0ff8a9528e6018c38b871903821a749c5849f08fa251c01e94130c7a06b4853d0a7001d504e7d886a101ea169a24fc0630ee200f434d90f708f2516424f538ba40e52ea54aca03152a078a2b4c30d0ad12a5603181c103fe51cc54a881127da1fc254ac1ff28e62a541a494731e3a1694254849b27692a56031938b152a07fc0e094730a4611f42d28349276b03d47d8894f291a4faa54ac771152a34c29c5c1ff28e600e41a453238992092a903c1b71d653d463b892070fdd07fe50181c100c64c8c3b293b50ef225ac4b8893112824bc40ff86eb0e2e1c6401e939525f243dc2d285a3170a449c07f86a7032607149c541ff83824ed403181ff0ef225ac5b792f126461d943f88aab0b4a168c0a79337098600f47a893190d661ba412a8257296a0bcc9bf882aa76b1de40319323276a515438c803d0eca25c44a086eb03821a5c4fd90f70b4a168c07f80f509861a9c007802f2826071489389fca8ab018c0ff87f123b21d129dac0390e894c8e03181ff0fde1fac14187172645481e141869b240e00f21d1cac304920e8a626c14902a603820ffca030382368c0ff8063189a1c643bc897112b625ac5b786eb25e200f4098882b272a4be479c86b5296a314c39581211c054dc62d2814d28f94c4635a89fea46f0c340d582f49fe70b1c9884c4d989a280a7b6c30d26e131360e0881103fe368c34b8c4d0eca1de44b585a50b46130c9788f511a962a2c186838f27cd3d467a8861125f13d4641589ff13f62dbc95c86b50326457c5899430989b018c62687f283ff280c03181c10d2e1a546d18811189a07fc53b8a6d14261ad43bc87a512d62dbc3d9915f0b4a168c1aa89e509860c347b294af1a5612ae15583fa83ff07fc3758719007a43dc2d28ff301fe03d426186a10d4e003c01780c903520aac12c83ef095607143bc8971128233ee89389fa895752ac255854883ff1fcc3b2874521ee1694087814501fe03d4261800f005e4fac11194130556095c0ff83fa989b33b44084a95878a2a525aeca1521f228a20e0c1c11401082e38783c50fe10706031820b19f6070410580630e021b24a2d923693672b9c01e420b8382018c105897d8db62362105c0630416070434185f70bea25f43f2c7010d9226cc3f286ab268231347b693b5045925f6031820b03821a0c34294730e7a1cd42f885f70bea1aac3549341099651543bc8969007a2f941108b5d1ea225f2a2ad45112f9082e031945504160704a3980630e7a18f439a86ab0d52091c0c384cb19962d72a2ac1c128e6) (ReplayFast.packedGroup 6 0x3454a238993182e24044ea8b7b133d51eea1594250092516ca2e8eb9285641a4a128eb7a8f631a21b0c7a905763adc51085d706c151ee67989ef0f52511c4d3931d182e264c4cc85270ec620b43089308a8db333450a546b8da23e2c31c545d9d722812a2dd17b0da218dc31c9459887a07faa2aca15260629645148a3b075e2fa28bdc5890b4646c48bd544994ae1ef452a4e85942a0aec7424eb7875e329c75b8c16999b28a41d78ccca863297c4db89ed145e0a4c5415425a23250aa28fc7551b1e147a75cd42b0fea3374714828320d23ae260bcc1713bd508643780ee8d3727bc34d8a9aa7930fcc10b53b7a17606e410b8213054a0772620c533188142ee0d990baa6e318ec2199082a05f1da481751d18b124742612d371115b1b2431b863926ba396a149c3570576149c0b182fb046a30941d683ab115a22d45ce8be5124a234468283e1153a0a4c751537f8d9218dc31c935d037606cc8fa53718d9218dc31c935d036e06b48fa535fa6ba3d1686c8f44a69f373c2de89a79486287c52889dd134e0ebc9a4cd111cfa2ed298bc3170e5d4c1e25a84b71f461414954cd950fe549ae097814902e149860c48638a3430c7c397517b874212b420c84fd08fd240e17f89029d6f3adc4c95175951229749768360a0074aa45234fcb8a4e3b7c720ce411321021e0298125010d3e3618f879c9e8b418c3574117951228b49dc91a08147352c06c4049822e028c0248ce90f1e15342d28549024a2ab40644c17941a290c5108235135101260518117009233743fa8e290506305c75cc3cd029e1fd466e87b70d42169a72bc29513f6067c92e4ccda60e292a60bcccd009122e63fa90a08093028c08b80490d0e1e0c3b68f450f1e343a3c1c6e70d021a243438783266a45a49a886ed122e28344de8a09140e115c2eb8515052a3d044aa87308f071a04a3988b90f0625e636891aa91731eec60b8fa88093045c0248e5711724e12024c8b90146045c02486930d1e27f467989791d0b28545418a77149629bc3d486112005012645c80a3022e3e343468e8522d241a40244e859f9629da634ca251422278c53a8a47135a0ebc11a4b4f920223b448689250a8a3a1424547bd8c221bb45a78eb918d249848ba86b90d6e109428a917b141a1ea46538993132224cc3de4c6993be31a44ed52619d7218447ca9175941228cc47c83609d7328c452190db1d7145a648b8a12a007296497392e324c13f2e45c80a3022e3e343468a15150629bc4f389cd26061ea430882bb10a624bc4568c7512c21acc8ba8a289f1b045c05191190d3122e6051811711721a4c7c68d2d13f93a16779860f00be00447e548b9917227f2696cd2d12f341a44bc8a11146e29d49758a4714aa1ea47424979940a1bb48018a0d12f22822801c6ed1a2a264c49f8eb913e623b42128e329f1b045c72bc6931a6134b615789fe98d3175c66a4bdba91a52c25a7c6ed143a28844bcd0db288522e608b80a3055e49ac83489ff009327bc4f889bb009228144fb87898dda175c7c6404993f627dc35c86b70c2228144fa87a90dda344c65385d70a4e31a465f8993038e116448687631de601242df8ab2855f20045ed40a393fa045c05182af28e61e24a15469ba692262a2a0c2ff133d0abe08b80a30d124d3a051c117055e15042bc80a30d3651242a440a3822e028c4bc88b90d264c5a45cc117055e2c3c2a0ca0313f625e405181170a821a4c15793170b0618444ff86b519e627bc3d288b913aa2a6c9bf89851266521c63a854f137e017c8de81e6917333cc08b8cd905ee27541b18b4f1375150650189fb2006045c157854112f21a6405189f713de1e9467986b50c2245a454d8985130e24fc3b18c530a6214cc45c944313e522e64c28933170a25fc45c87690dd61fac3f98791075234b49fe81990342395a8b4c7fd1c520f1c3a24d2d930a24cc5c28193130e256c49f88ed0d6a18444ed85151892115c24482870c920044696500392f227fa2a0c9790a822a045398a3f15122974676c45721b62eea2a0c97922d227ea157c0a312f2045c8018769055e1a6c349947d0afa32b48ce87fd140627ec4ea89ef272a1ad454d89851266150234dc1170ed21a6a157c0a312f20abc50189fb022e27bc67989ff13ea1ad430886930f4a27dc2938853125e27542a0cc7513750abe4bc82af13f6028c4bc8ced272a20ac2a089f499db400c666cced022d150635a861115361e944c2897f126633342a05003822e4d3c3498979022e34c4157900325bd4d3e0519384a66b3c1454152fb84fe0772958ca810dda2a225e9ca6f0dda29d257dc61113f50dee50c8a4f151226d451689eb277208d2157ca73055e293a051c11728560deca3980a30f131da43c4478b83763aca051c11728560deca39947f0d0e25e458794731f62028c8d547898a924fb43c787ee86f71e2ca1581170d264ef408b8693161e51fc1bd9321001e372c3c4854886f7251c1bd847c8f1750ac4bc8699022e2bec064843b08621ba412b825518f6003c1638dcb0f1642e257dc979022e1a642c18548959f251c95244e997a61912051c1170d121a1c01094730eca1e2c3c490f7159e13a431e81b323ea13242618afb005e00dc00792b100ee03e486a80a300b946aea3292a495f71c7c9db469b9e8a1e3c7148ca50d3646ac57d52f9a7e2)))) (q (q (ReplayFast.packedGroup 6 0x9447ce48f5800e031c4fa81171cae38d4a1589ff1a5a350c47a8a049c6b149c2e589ed19e61ea471a85609cf74f7c5014e57a8561fd46c8d0a113a9045e06385cb1b2250ac15789ed13be1ea42b08527022d36463fd8efb2949356e2de89ea800f001c5004a43a6ba2d421b0c0f9025d045e4c98cf30ec5001ea01836113fa045c834882b26ae1d5c3ae8e57022e184452182d1122e27d430c86170b96001c6a185bd184b1d743ab8a891cf62a02003c2d10b7a2a2454092b1136a32843e68993120224342dd94171de610ac046800694871b8c16894a30d02245c3dec80706360ac46c8860502ae356a08bc9ef1cae180430882d1022e374c48b87bd2852295452e868914631b4477889a7a0c61aaa3dece5705a2045c48b87570eba269c3088a311486350c3de8be98d12438a3deca750f7a29ba521c2d1122e50c463486891d9528c616889170eae1d744d38a311a86511c3ae87570b7a2a245f48a3e946316f4a2e41179cae18443ae875722320b444d389170d1e045c6a18c252945045e168934f022d269e5058a1f1486294448b89a7075e350c5f48a309caf17dc2fa942b0fea1da401e8afb1c831b4438c93190fd934063a98ccd9a021d321b0c9fd28060d844f789f5199a305c83485bd256245d2666c5f70bea1ff43b4803d18fb0f148d34c6f863a16247fd4c178dc650aa1b0c9ef280631bc4fa81e30b960b4460b8c7d122e0d846a18ccd14b2297c7209448999b149c6668a831482335453a8e418f06438a6a1c58900361a4c704860502aa052c6a14ccd9c824c6a1b0c2d1286233343768360982f500c63789f503c6172c2fa85f7182e27dc4f88e570a4e1da450187f51d9e27cc22b8cbf0dd61fb436893809caf1da450187f513fe51b415d803d137651f472b546d9a9a27ec66a89f2982f500c0f185f70bea31bc4fa945d0fea1da4168946d182e00f4a3ec3a9234d51b64f8946d13fd51ee17d899ea8db0a4c4cf545d945a2974540829313693f2e18f8d2498df31bc4f74ec38d924c62637d40313ea078c2e58c6f223231f65168a5d1f962a22637c1e318de399c5014c6fa806078c4fa8c7d28ba172c0f189f50ed217d42fb87fb1df6297401e8a73147e1c3c212927f0fda242c13a827b126231bc7914c7d8ff617dc2fa87691df60aec51689b5007a0d5c761870f18f9399e4008e66a8bb1a342c48ce2a8ab13842904c7f8c1e31fc87c45318a6211646325425855606dc763540d887a00ba9a9c3ad26a5500e0638a00a75b3a8c9c9c6b903422c5272bc3571cad4c763e1931ca0970be4825449f81fe127a855c307215543763d390dca4170e44905535f8db24eb25d9c711296641345d987710fd617ec01e827b0d624c6426e8baf23de19aa566c6b91599412617d904885af13cc16b4e5785f2395a854c77321511f9669887e49b07360c01742a18f860a82761c2fb1d854ca63d794b498cf00a4560449f893e319a802cf6513a917a62f49004868314041a0531f877e500a905c0292415463e168918e839718640e55303a726387a950c00d25412d9e3d38b66a403003490052878be2168a8b3c2bb22cd424e3b790929c2b0cac70a4c8d8e3232320cbc2ab032d20de41b8ae2830718640c141fb857607ea5ebc7a517ad2b5e0ab8ad6a4d31dc49344fa784ae3e9a8f3c76f23cd2c963b98b249e6b0c0479a519987da2f12105c7ff0415462e2819328a1231dbc848517b8f864c7a833c41720cd42be41e883b153a072c4094ec78632466275ccbbd08553ade398860b07bd3a161d6815f200d072e37881cb0c8d354e1d886f90fa934c636494528587010c41440c7a8560124a1280c728d60b0c698876d0afa1e742d190af23620e8425b4c538dda18447ca86b90a2a1ea43e78113132a265c4ec899d12b624940b187310c1e1904146940c82271bb43088f950d6e1ae43d487cf132626444998113162d2ea68c58a1d13b608d44d240c7a84a50ac02482c3018e34c2147ca1d13b634444d240c78eda15f42b8856d0f3a168c23291b109860a3c1d08ec7018e2d3e7c285a4851f1db4368828f0ece01640c482ce85873ae4a159069284a0124a2e82c321c62ea46a98e851426292452b873925d228e453687a918a61454293931d084a0c5c4c98b4f132d3a16a12942b20d23ae4a2e82c30092438c6968ba898a75094a1590691d7251741618d530092438c6294d53942a29dc3d4945497533adc0538e8528921ef45098a4913ca1ce49748a3914da1ea4293918f263a14542128993120223b44868c710a8a122c2288d528f7b512437687bd148e4bac51b89e30a4e3284508875717513a1674289e6a1c71b4431b935f0c710b0ea12942b0092438ca35917b009250ac871946b0902517475c9069284a0b0c4f78c5393fa23d6a2389f513ee1bb468a8999105a264c4ca89f1121a149c3d485d71de616ec2df855708b2267c0b190fd011a27ec308876305823eac40d828d18a620fc12183dc8587285453b8a4b2606296451489b125ce29bc3d4861102c63b7c4c98997121a1d8c49285bb0aae0b04161860f1a0a116440b88f4a1c7517475c942b284a0124a3d945b1d971b4431b863903261074834946d21c61ea4a3e89a71d963be437683af250d438e5058a0d140e26844eb806905f62dec48388b721c621c2a3ec6d10c6e107483487a9134e) (q (ReplayFast.packedGroup 6 0x43dc0878de50c0922de2658c84915f0b141c490a1115e0bb43c3c7870ecd22be16288af037e09549cc8d6e915f06d45e586d71b05224e36e8d1c90db00a40dd8b0a8c17005c3bb80070c1650aa431c3171081215634483152421210616290bd217e0bbc0dd807d005d182e3688bca881b18f40648638802f27dc00b89fc81270f641ef83550c1a2fc43df406b8bea17dc805401793ea16f43bb80070c16005c50186eb0da201ac35486ab26ba08941158ad2802f27d43058777000e10344c98017012628b46708a2f102b1da42158af30bea1c5c99184c90fd62c0c96586b08857323442a4093902a28bc2eb87cd0eae01ac6608a1c80d71b443438637087a48ea00bc60b002e24e44fa401793aa27d420689930126103400b89930855005e035840d13ea182c62387af1326256400b905312b2248446985bf133e0bec0b18f5f0c1e07a4047850f20ee4a2c39640178c3a029c4dd8a0505f2317414a85d720b61f346a985bb0e6216fc3ad850f006a211c4a486c71d1622bc00b406b80d62752215ca0519c2280a035c60b13ea10344c98777000e01ac485809282ef14542154093940a175c8bf8cc080d727d430581df081a264c4ac89210eee001c03580a702ee210447e8b1917ca281429385d71de6416c2ab87cd1aa6116c3ab809290831ddc003860b13ea10344908959132601ac0bb8527140a175c82d87cd1aa61d5c65f845b1096237c420854500be350c4f94841881a264c2eb87cd0eae27d42938cbf08b233844ac860b0c3a107475c8f19147651345404093806a2104323888f10c607340008092885741dc39841778ed220548d0946880d7077c485899f00d20bec0b1806b11fa241c58c886d116e066c81c80bd011a006441888130c320af4323817718d501ae4cf816305f601a40ef861d00d6243c489894110da066c449406b83be149c30e899f00d20bec0b18b7b0b76107478c8d050856250c43580bd003201ac41984091d46181c4a592e68857149c30e819b0856238450285d721fa354c411440d93e210344ea489396f602f42dd806a881b27d4733893d121a182c83a90570c3a274c29389010b7e24fc0cd889313760be414a8f070b76103400b8ab90a89066e22c9482802f20c441d8017033607c2206c93f11621874206842b2006238415f8e8b004d274e4868901127e219c03482fb02c640e45bd80bd0b7602342068e4324fe30442eb89d29c8701ac7838e42a0eb27d449e890d20ae182c4fa8e670e4224f483a9111289a27ca6a1c31f0036350c2c485a5257a037a888c80d1a9a27ca83ac1df127e243443389010c3a267c03482fb02c62dec05e85bb081a01ac82bd27f20a7175c502406b803201ac2154dd788ae375a801c61d1c863c1c4dd440d88b210343224f49883a3c66340896c9ccf182c4fa94a5188f399c4ff493d93ea182c49cc777000e242e40a94a490ab409c42a48918b86170483b4855a42e00f240ac7f52471182e4ea89fb0c1627c2391c9590e620a34a4f83d79326256449083d70c1d182e4fb860b13f9190e0af860e87af1f541eb87308c17516c4fa944928621ddc00390030c16175c37685bf19aa190c78c460b988e1204305464393760be414a90528c171ebc195859513a60be414a905311a6256432185d50bb2182c3788a9d0e461ae475147238c0e337a305c29505f23e5c39886b30c1641d2321c2f9052a414c490819f0a4e16fc40a86f10dde190c63a8f4927261c8c41e94230c1d190e497893917ca22642ab864303d520562df82f9052a414c4ac819f0c22149c7cb8e550e6232fc35c850f08b220f441d883310aa2054448890b127a415c0f88ebd153a023c00b481591b62e8440a5053833e24cc480889311623d2482993ad03e201a4894500393ea516ca24900328da517c623c6111482335482485d50bb223ac474893116324eb46239111288551b647689f32093115c657500393ea516c801944928624124502945f8bae1bb42df8f18a8bb24c49d64f5fa0723d7c75e5049890251340ef9049133d516e80189fea89b1a4c6a1945a9f2f3e5c63a5449a8621ddc00387f5118b23143db504990ce22c48245431a0064e04a14d0a3282f29ec73d8a88a80700f49d3c3cb242d4e063bb800726ef2aac9a7caf3242e402e01e8c8d991a0b34081900aa63700dc2fb91df26ed3e363498f8ca42f00dc2fb810115c6490400791df89965132646c719045232348d3c4cb0d6145d6920800e9e3318442938cbf08b625644c985bb1aa6416c4238f191075428e96f85bd274d400e3bb80071ff750ac765c8012145395e1668d771f420e9c02e4e418fa21f341d486eb11ed2b163b48ac50ff61c3490b8bf29c6b477c52a4d5ba006294247ac7a50f522a2245cc1b921761e0a3c4c6d11f16517ca354783842e084c13981dc800f2804003811793ea41a4a52400793fa27bc08b8611000e23d445c878328561e244fd4783818e27b44ee8d5b122e0a643c190e31a863b2a45cc0c70bea17dc71a88b9285538d63b489dd053200f42de89eb0fea390247ac8f51a5b0abca1548f593ba356c7338298822f27f44f7811713ed1e263c1946a822f23d400380c713ea045c72b8e352856374c4ff89f113761e243598e3e8f131e2450248f5800e031c4fa81171cae38d4a1588f5062a031c3008783037242ec0ee820f056e) (ReplayFast.packedGroup 6 0xa9410a821704f20a040c986ab0d66280c55c943310552ae66e787b3130a25fc4588b49041229444db89ed00d20b7a521c02b00521ba24bcc2810d61250e5c28a7492570c6c4038d2690cf077410a437b9006365a089c1131a5a0dea171c76d0d021b249bf87670c7215f4171892a86f7005c433811312860dec9c289778d1e1c8a1bdc1e306f5250e88c81128d8b1b141a847558eaa1d2c13b82b292071d84481493b801e027c69d4887854e0852433cffb02251ce636f863682272814089888710ce007400b88b7018e17cc2f785cb0eda316c9c28993132a265c4cc893311da256c492882d13fe1ce437689f513de1ea468989fb127644bc65c8a03089a250c4f9857d0ae6274c04f9205183e00244bb87912141250e72a86110a2a40642128b171296122c307825f0b7e07848098818910f28140898867002e22dc06385cb0eda316c4ca895b110e27fc4bc857d0d0e250a4e9c4b50966137c2904979916e031c2e58c5b022627cc00b8867132a256c4438999105a1db439c86ed13a625e4a398c4b0d6646aa4e9c8b70226219c06385cb18b6266441687390dda27cc00b899512b6221c2f7876d0abe312c3598a43159d25e63b6894392861e5a39cca270e72272c92889ae928751ac4064887a66a274c4fa8321128636b43768ab890cf281400b8581022622dc06385cb0eda219c9c283170f3a27fc62d8993127e24cc4fe8dcb13f62eec3088bf090cf219c08980170eda1a1c98b8ecf101a3bc43b38189282206f2433ca05022622dc06385cb002e219c34c8887062e3b8a443cc5b132627cc49989f516be109448b9169269a2ce2433c0170b021db44338bf7062e203469b947312f1219e45b8113018e172c62d89f3132e24940108017266a27d4a52858110ce1b4487187910f6d219e28a860f02b6038c0708099011204b44384113916e031c2e580170eda044c2be8b8f15ee27fc5028c5b1326219c49f8887167a31a2443c8b7002e044c2be876d171e2bdc5028693018e172c6d68ffd05ee221c4064b3d93ea2ea45dd844d0ae6022c49e488798b63bc40c9887106aa33cc4c98999116220b444382d913ae39d44ce4af78d261c8e18f8ee2822722dc06385cb002e1db457b8723003e30445f48af7002e1db445b80c70b961c8c00f8c11120e2034a388993126624fca3489fb0226372c18a879b0f32157c9788611162e521c0c98947001e0b2417682f1265e04b401794ab167a4cf2089c11313f53046406868918a6349497a82f7140645eca388993132222c45b789d510562c6c64792ce8e4720340ef876d014e16047e58bf70e462fa650d8a7d15062a249138a7495ef22dc06385cb15ee311c5f4801f1bc2005c3b68c111b96428418a878f0f06064c6608a7d14a228bc54189b7148229d430881630a2a2c5ca25860e998327ec4fe8bdb125e31ae5a48c5b9bb627ba5edc611162a18a4359841d17b5314e34483151171311e45b8be915ee031c00b85f30b961db450289fd13fe27c44fd89ef0f520ebc65c844d1ec615ca608ca0513ea31a4089c9ff02262ea64a18a2682272ea4503811314392ea64f78ba9075e314a57bc8b7018e37842e580170eda160418f8ee31f8e36ac05387af03be2bdc6e58c1114fa29445418a4114ea18446238921126623b4a438caf089a15cc4a39100988f1454307815b188e2ab43da807d297d311e0648bda982327c44fe89f5182228545378a3b1bb61844212899312662c5c31285bb1ed130464f787a91bb60ebc4c9893313f6184465c8bf1889a15cc04c800f290e251a57bca050e471c8c5038a1f144e28a450e8a250227276468981128e4727d44fe89ff0dda27ec4f986110e452ae648b8a09203626f24e9c917140d250e39c89af13ca08d4509493d93aa27c481c899e916f27d42de88b6927309dc10a491384ae2382485c4e3089522de00b88b7140523f63498796916f1db4457c60b0ecd1c8e21285151f2a1ae439188ed09161b9e88b80148c170b2c166800f0996129c7d28aac802f27d430580170dc65292305c777000e4ddc305801720d21b9c50293df13f91b9ea0b860b93ea16f400b86e714050e1698d803c85d31da43fd8cfe802f1ddc0038017070a182c56282e88c170b1411588fd257e1c0c01e810106a2391c85e42e9802e0e143058777000e0b1447e8913116e040ca3388af121624e417491e3170d24e685f84c321c1244e3bb8007002e0e1447e82c5062a4c3c45b946712264bbc85f86cd0986111a489c103058a242c48982eb1aee2b02489c10300ba378c571490b80e6025c02e48b78eee001c00b838511fa22dc00748fd8e0a08a495f48b78996005c1c28777000e043c01e83cf28c244fa1c2d38107090ba608182c5217a0ba4261805d1bc616aa457d14d037e094c87743858c161ddc0038017058a22bc11588fd03220e140ed827f0502346a1c2c777000e0b149778385070e22dc56149079ab6292247ec777000e005c30588af045606ac0d78c5b23b6137458188b79ba62b02457c777000e005c16288af11fa22dc17682f3062e021c1a88b870452478c1e748b7a17a0e1426188b7001e040c47085ab20522d4247ec777000e0b1447e81bf229a09541299399069523f63bb8007058a06d445b800f0206238456090290c0a2d446bb84c32179238657b86e8916f132c45b86e909c6))) (q (q (ReplayFast.packedGroup 6 0x1fd450189ef08561fec4ff87691c8e1fd42e585f50bee1f7463a8ea50ece37140b88ba90d664d0435484c30b4217dc2fa803d254a003ca05839f00aa423a63acc7513e131fe4c2805f126644d42a74c75940627fc68d8c7513de160c4fe89fb0c2243e44c28933254e189263ac9ef17532ea44cf4c539dce16a25d4c16313e6145463f4ad793fe27ec35a89ef21f2261c4f9895b0a2a337c4dd4ac5a1f2261463a893300be153c20e862513f51c362c18b8e88571c343b48ad70855262e645860e8e1b1da4723870d1c521fac38c87e9a3b20f323caccf3130a22c473389d48e1b1da42fa85f7230a391c3b48ac51d1617dc0b88ce913160e7c47e801f0fd20f34386827b04ea1d9c35586b118a63ec42d08055025d1c366748769158a23f45018e4713e21fa472385f7079a1da45628d95175e09ec13a801f17521c3473a8d1b003e262c5628795041a070c12a940a8f2b007c4c58ac505ee1e5410881c304aa00b455b84450aa2017c63a899a9ceb3ae42a44c7599e6261445890e913a92ea63b38eb924ca062483c8548955f18445574ad78ed22b5a562c769158a10ac56bcba915ae1faa562c769283e1da4723898b18ea01243868ce913aa280c1d487e9158a2cb44ff89fb0d6a1a6a63ac7970f32161c1904ac5958a161c3cb869917e751cc2a44ac599d2275450183210f321a64a398551278e017c35989f11b8e459c4f7498b958a1da44c5941e958b3a842f88f511949262e3b48dcb19d21c344c585830f2e01243f485490a9a36cc9a5498b9c8e36543b48dcb08fa262c54ac94f2705262e3b48a950ed2372c72385f70fd20f3413d8eb90e8f251c990800e8e1b1da438692550e022fcc2fb898b0d1e1d1c680498b958a2fcc2fb92550fca1da438087ed07521c3477d8e471cea09ec13a8f230d6635cc75c947f0a92161c4f88a0313fa27ec4c5899ba1f227ba4c5c985131624cc4cd8c7513393ae677386b09d17161c7e34e758ed22be43f685f70799262e6e3898b105a3c844f74e6786da0b62629c68918a6499416748fd8b0623f272bc3c524892cb63438b2c9c8f1da43fe8e4718fa00f42fa91a89c8f1ff42fb83c71c51390e1648afc9c6b1c5484c4df388ee2fc2551c76b1545110e5848e95037a00b42214de5979a10645f84dab802e36ac06443478e2a1ac2081c017068e040c2fb83cb1a7d36b6006803d08ee1c746f94d83862e2072634c1d51d29040e1a381030bea402a489c71d001e119c3314103868e005c60d81031226360c00b866f0206005c1a38c1b007a005c00791af1541040e00b83471836040c9c74c1b8792479a489c913007a31a400b4913868e005c3b5800f12262e161c291e70079244e38d84710cc50d1e1a38b85002e244c33a82770be61ef40ab8101006e1dac37f92411ff12e1600b876b068e244c33a8d3b170a2e7e60d803c970b005c48986750ed60d1c69d8dac92270d1c489827702ae04049208b85001e0b3430484c3021d2e16265810f122709dc8348347002e2e143378913173e360e634803c973f005c1a3827720d22e143378913007a41a433789130cfa1dac4574b858ed634ec5f88b9f0c0922be0ec93e284ef0d1c00b876b115e19d469d8277183600f40808d8284ef005c3b58347115e19d469d8ecb188e1bfc69292c101f62e1413b4de193ee4c142ab4277870a09dc01e4d3b8a06141c33148af9a76005c3b588ae9b57138ca1c4d8382ae490269dc01715c6005c6238d3b068e36ac33789131b0600f25cfc4732749244e827871504521ac42d084cb12262e7a13ec27904fa3bf26d5cd3b068e005c3b58dab1b5b18145f8838522464a126d5c017188e0d1c6c1c101170b2e146b7c00f1ab7132c0874b8582aa055c72b42778e2a08a43588b85288909ce13b82730cc9350e13c827d0cc934ee1a380170ed600ec9f185030a0e198c33e91569383067c4e04d279582349611286cf0d55346e98889fa9a271ad44fd4cff8cbe1d3a634c4c918d1330657e801698d31c4c5814b07807600e41e7438597e22ebc5838664868f0e1400b876b0ece0d1c2d24aa188e22a82623c2c515f92dce4018b7295c70b2c57e4385870a005c571871321ee4c521c2cae3002e0e1487b800f22ee23da608c46724012fd636c87be948f291c52a8a7525d612125f8c669232a198a5f4c71317d92f3628084fd0cc52f2633285050cd12ea638b8af2973f47a43624b85859a2f225bcc417001d2d7e1aa87a10fa22fd46aa4b3d84aa070a57bc00d1d292b4e00f8216957300b426e8ad2916f38d452b48ad82720f6a318c63b04aa18da2afca051cf627f21c2c38502022b8c8ba4385806e00e48ef40c7863e36aa00bc017022617c4063876d22f232341c28767204e0d1c5bc42e380724c6a089c017116e044c83482e319ee50a46d6831106364e12171c11320d2005c45b80c70be617bc3b682e312562f346e58b27173e157c01e87670592003c265894721b2138ca1a42e3822641a4a1488b70226005c3b6863112560b8c34088ac8c63005c3b68767022641a445b8ab9179a0c446e582c915ee51cc8d58fb10c620e44a4782f495ef005c08988b7018e41a43b6876715722f341648dcb062217bc3ce855f001e132c4a38b51086e18d458893d705e92ae60899069057222dc06385cb002e1db418d8dab0d12160400f8c532586) (ReplayFast.packedGroup 6 0x22c285805d0e9e16847704c0b804227f24a7c0210be217d46e0841d08fa129c4a786b30fb727f4286c77912d624c48da89fa8157370420e85f518fe008406081c126ce17c423e85f70b9601ac7198dc5015600f42ca825b0a1a287451989db1412302c17e8357057625ac4b487db1d0a170c5ce88bb17ca30b416d85c1048235d44218821114621d411980ef03f5143638089f10ef225c44778975105a25ac5ce87db04b617047128a0d13be170c61682fd04823aec41e8a9d0a1a11542414e258d661de44ba882d12e223bc22b84830a161d3c93387b10c1a0a1c71283e0815728fc5168a5d007a28644f584571a16096c60582fd06ae0aec6fd89711d0a01044778483090e14340558ce69b8b16545138a3914ae279453d8a130e7a371460587a50d6625ac4b485c328022e7445d8be5001e30b422885c1007e090441d886f187a204a719c4a7129e1acc6e2877912d61f6c49891b514e5371651389e514f61f6c6054dc18bea31fc01080c126ce17c42fb85cb28a2402c3bc847d128e1d443ed86b31a375004664caaf001d323e138874e955f2abc2a84c7f818228042f880c118fe322e645945098ff31fc2f88c8b804231d263fc0c10be231fc2c8854898ff00842f885f508fa251c2fb8c7f00d6172c3bc8a99098649342a8875100ea01fc3ed802f0d664f6263fcc7f1cf21edc3dd8aad024e04b499585a898ff01ac2f88021018231fc2618c8b0b2215242a6896710e251cc0968af4991700842f887dd00d631fc26184cb18ea154403a807f155a4f7263fd3d70aa231d620e8c30855b0ab40da8216969f2a6c6478b1a836306c431c4af58dca00bc3df82530c712bc63fc8d0e95af057c83b4ac581020bd254ac77915e246d239cc5510a92164403f87388e1f1c3c3ff82a91a012746156821704aa1d3a4d9c31324211cf64f2836314f50c8e3fc8af48043008439e85f1064634fc3b78aab0b4a4fb40a7947307090c8e01085f106461cf638885f118364ea44d940c794e627ac62789d08043008456280c71a7e43dc388876f15564fb423b94730cc5031e56a87110ede17d42fb80c71b8a11dc754947300aa1542010cac500420c8e9de93ed1a7d00863888ac50ede03042fa85f715b20c8c5a7909b0a96008454a454b8e22152c265847720be2ebc13c904d0e7a1aaa2a5c3471ba209ec82643238bea17dc56c8ac501820c8c3b7937b17e10c8e23b841515ae152212cc2ab07f607d412c40218042002c6f2866327ae16a420a854b020a4af4a2883230b22048c06c4b4f8ffe395a587ca9b140e28444de904b13ad031e3b785f50bee36b4063843915292c1626e87be95af462c20a841915312b163888c8d15b24ea49938d3e95432a8401e4aafa1d6152240ac43927451c6e0b48cc881d70db46fd40c78bee17d43b780c10c6218ec5f89451037a2b6458281d501d503063b480c70b06030433d871115aa198c3328467031a4f5213ecdc113dd031e0608e470ed209f42f88b9924b611d4239919d0fea1fec3888ad51a7e420c5868baf070a47ac3378a0313fe031c4f8427d8182391c38888150e3617d42fb8aaf007a4d1413e8e5d1d711c6e38887691a7e1c6c87b847720be198c985827f1fed2abe40a80c115aa1da42fa85f71b5a15449eb805528892a562fa85f71be5298620c866292af11dc331471b8e364aa249cc7690ff63962448c16f21a91e560b189a08d373e8c4e940c1902a0302171c2e3191a00f42fa8717275105be530816e8857145448f89571ffe183c62485d91121079e41d81991881031e4f989d513f626ec28a86b51f32256466f40c188561fec3fa8e470ed2031c02481e70b0e481c3ce831f13aa280c3ca8b99161e030480a843f0d351e5672389f103ce031c02487690b0e1e7418f842b1c8e1fec3fa920713aa280c34d8ea505ee27fc2a4841d06da33cc7198f0f11d51a6e63a89f083cf031c0f38b4f1731079e21587f51406031c024842b0ff6391c3b481e70b061e7417b8ea50d361e54512870d144e28a450386110d6a276454d8c7f22cd1e560f38ea508561fec06380490ed2079c2c1879d05ee346c34d870d13de27f44fd861115891a6e2c180c7009210ac3fd8e470ed200748d9930683cf391c4f880c700921da40f387950d3624e43b3469b818e1da4723842b0092007c0f3869b285a47645d48793268e169234dc7950856031c024876913aa1d9c34d87190e2e00f449cc5a501ea03fc7d89261059d1a6e3fd8e470ed21fcc1d48e510d661a6a3cace470ed2372c3ca902708fa2a523cacdbd1b96365423e894f001d079e21587fb13fe007c06380491c8e1da468d8ad70f2a1fcc3758939191600dc9de81e7141a284c5048aaf1421079e67987a506ba2a6c4c288b113aa51ec0f38b1b00be064c2a78793049a45543c14e678016003416787669917031c3b490270ed250ba49cc76900920c5464587f30092409c01e919512711e5668d80491cce47646ca83cd175e2ea413a82f70422064c3ca899a9ccf012418a8ba9191700dc1268dcb03b92ea66ca83cd175e467a063c42b0ff61fd472387690be22ea450189f1240e161c0638f8d13aa3a9463ac9ff13de27f44fd93611375031e4f7835d0b0e27f44ff89f313ee145422b8c75018e1d9c15c90d30a9215344ea841d00be4d9263ac96727352ea672389f10856)) (q (ReplayFast.packedGroup 6 0x2466338863b23ba061433891dd18d248f23f4c76f18311ce63b787388fcb52c47d492188e7b10646ef47398cfe4262055c0ab14f51a5e233841a8bdb2dbc587447d9a061efa1ddc69721590dfe2a4906d0aa1079e4cf90a713e104ce7d8940a804303040108a00815729dc4f28a13280a29b2010c0ab00420304099870103820b8c0f386c91a6225b46bc944115d50d968318f7485c743dc2d185a5098603d46b993ea83cf04cc0f380ab277a0d220f3c0ab0e02349a099c0ab0042079c099936900720b8a14cd023194a0f1c40841338266030464540ff81fe16aa099c1e70156008409982990e2e00f4171d0f70b4a11e40a68b3e853304cc1bf81e720460f1c9b4413386fe0f4c1718133004202ac02481e70f862aac14c86eb007a04c4605877912d625c45b788bb08fa0d9451d89db14123cfc46385a501ca2f5c0fd826507750d963bc897111de250409886eb009214ec2ca87390ef225c4477896917ca25044b58b6f06ca29644f392e328863d0c8af8a6f0c0e2fea1b2c77912d62dbc2e18973124a25c44a088ef12b62e7428a8f390e563cfc35a86bb123220f443c836512b6145439586b3253e18e422b84550326277c2f68b1b0c1e0c0c0b2436594aa278c22b819b06ca120a39cc6eb141a285422b94430a2a120c508841d282618da23ec941147e297454084572886145494f8a7285330b8c55580c10266008405581e713fa1de44b58b6f007a280c14c89db0e1e282214cc77912e223bc4b58b6f19e611f429189ef0f4a1c3c4f389df0a2a3cfc22b8483083a251c4ef85a5155e4ed4007829902ea310446d470fa2be1acc35490f70b4a130c9f5437f85c604cc0558021018220441bf87170e1e1ce43b887ef21ee054c23c8b648e7302ac171813306fe1bac2ca877912d625c45b78b9d1176256c39c8a3b147e28744ed8a091e7e44141ab8c2d0b860aec3d2886f1136169461e80e510511ce601080ab05c60dfc4fe877912e225044b58b6f0e1e04c437580490e721cf454d86b321ee168c2d284c301ea03fc017800f036227eca2191928e7b1de44b8895b141a2854503873d0b8217542e181768e730b8c0998a028e1f079c55e837f85c604cc060881103ce02ac3f487f08267008405580491a1e169457890f70b4604cc26180f516fe00bc55687bf27d606c41aa87d71dce1d9c15c8a8d25662752171c0ab15821c3c1e1837f1a7a0b8a387c0ab158210b40f380c110221c3c38b94028e1f02ac3f883cb275200f2216c6d927f1079e21681e68a6343e44f8442d804202ac64680490e3200dc06094b320460f1409988108647211c79f41e7815600dc6468021186210741a4413386924ef422081ff1de102ae05585f5004203040998ad903ce29fc0e0870e83cf03040998a3d0a2a008453c8ad9191a285c2f88a5b08ae096c0559249150a0f4c2e5853b0646120c0f3841d28a227a2191c8eb11d223bc5b78be51e82248c79f855d0dde25bc30741e78f4a0aec19185150b86170422b848309120d944c2897f131224347a089250aba1bbc0f343659e72457c41f86b511be10b2191c6170a6104ce05580c1004217dc2fa813303821c3c01e41338be20304645813283cb1acc35641338bee17d401e871904b602ac2f8813300d60c8c1e985f70bea172c2ca877912d62dbc45d873903ca28ec4ed8a091e7e170c1b182bb22be1e9443786b3094e4d04007803f0d5608649e841e58be2008463a85cb0be203040108133015601ac3bc83d30646096c39c873d12d62dbc38c85f508fa17dc4a381e513be0d948af41e5804217c42fa847d128e172c0608133015601ac3bc897111de0f4c191825b0e721cf44b48be51282256c4b58b6f0e3217dc22b8c270eba19240f283658d664d0466441e58f4a457c3d985c10b86279c1b28515189212240f288188e7b1de44b9892512d22f944b8894112d62dbc5068a1513ae170422b8d0b1e82309c228887d0a2a1bbc3ac875d0a66183c79b8135215d1ce63bc8973124a25a45f28971128223bc51f8a5d15023d0c22b8d0b10fa1454377848903cf183c09a80af109d04ce05580c10be200842fb85f50b9614ec3e18a3914ae29dc01e851504b6323438c87790646284c4b5897112d225cc53d87a516de22ec4ad88ef17ca24942e185c11e723cfc228860f129a079ca28841d0906114c55d86fd026e04d4099872b0ab21ec43b0833483cf20fc46f8a7b0f4a279439e82bb22be1acc35a842d09061aac2298219157604dc19940ab818217d463f8701004207040558ad914f213b450b9367150a17c42fb85cb03ce514420e8739094e500400783d50fca1f646de43d59dce111435684df191d079e0e08a79147a296c22b8a1708fa27a40f3841d142e27a415d8a2b06ba29e451e81c10e72129c4cd88b311aa248c4c3894f0906183c475893115b62d3c1ea8ee495b710742228c6309be499a4cdc8ef0906142c3a782710d551ce635986c9268629c456d91b483cf0aec3d28a3d14b6115c4a3873914e218446328d1b0d66079c9a18adb1889079e3598d732686043456d86270342079a4a7ca2b0a1618343a79267050e273c7a383e0815717d42fb8779007a27cc4f880c10be225c4477896b16de17dc0108c7f26ce370420e80ab1816280c4a78701038201ac4cd86b32802003c164807b13ee172c22b8d0b0906) (ReplayFast.packedGroup 6 0x5004017800f1c5e05c4113405b864a0e7c3bc896b16de2e7455e805f025e168435890d904f21acc02d8e04844f03e479241c18266030439f413389da0152067c401019e0ff2082c01b20d503ae33b81c0815727a450b8a71145629e482089ce80d74c9406385ed12d501766f1805c80b7083c6a3828480ab0084075843f08760154082805b00d6089c05586e880d700245bf806a820b030401080eb087e016c0828055087610c412881330dd609f400791ed058e088c0d7819125c207148ad91610f1509f6075805500b609449b6413381d6015402d8251004210c421d81331b460414060803d274e003c8f6829900920b1c0148223035e2b0c17682f303224b842a381fd0d3509460108431087604cc6d1843f006e323438c800f26820b1c3748255279a1692099c02101822bc4a588fa91eca2ab40078083058e0bcc17781ab0651016e02a802101d610ec2f885f50bee016c164807b007a1c649148de300ba168407c802f1c1e02ae12b825518f501ae03d8021249252c47d4922902e20d84556405b95b2008407584310876015402d85f70bea10fc0608719001e4d046e582c70dd2094412b825502661f643f390b91eca0dfc179816d080231e202dd0a1001e1f646e54055818203ac20e8021087e016c02a810500d64ddc13e843b0ef225ac5b780ab044e1acc2864227893e1692082c021087610fc3b78d3f0e222aac8f1822680b701540358009004203ac21f841d018216945788b7f106e48a43a2805b00a62b542a684a50209089e5d783851eaa19aa02ac0eb083a008421f85f500d617dc01e8c8d044e030402a827d13fe1f6c4fd86b5140501562fa85f7007a1c6402a42278bea01ac2fb803d0e3232342e5800901d600840609249245201545008cf3087e107454693250fb625ac3598b9d0f7e03241aa8105044e1294786422792ea20b44b9892513ce267439489d88353268461b8a06820b0c945008a8d0fb61acc3df835524361e0c4ea894f13dd0156010876f15aa01542a6848f0946198a035c06b1b46030401080eb087e01ac113843b0862107408287d7274e003c8f6802904fa0eec04281a88777008407587d7020a4e9c0358227018216141dd87e884fb29fc5388a850d6a24620d4c43b23da012421f841d0ef225ac4b8893116de2e744a080ab0e1e1bac67d81c5140609f40d484a50a9909f66fe827c835306a4108821305560c923f4c049087e10742c2869b00362804710896b16de02ac3f4805f22951fa64fd8e2112d624c470f8cf30c2227543148dfb269a0d8c9d9470f9d7e1acc8da89e314221c3c53947d7820a030401080eb087e01ac1138431083a4d3c007803d24961c643f486aa820b030401080eb087e01ac113843b0862343c2d28af1020a040407a800f009200bc55687bf27d633cc1aa824f04a61f5c3b3818d11c20c94107937313aa27bc500894f8ef225ac5ce8ce5278a27ea470d14b200a017c54993fa820b01ac2d280eb044e008421d843f083a0304082812711c110b68da89fc820b00bc2168104844f008421d8431087e1dbc69f87111556478c1c28f551d5101ae06080eb083a008421f84310ea2089c03585f70bea2b6438c800f26821fa635987e9123327a450b8a71150a29e49f791b48fd31de44b58b6f0a1a02aa113c0c1004203ac21887510bee17d4924806b0fd22464926841d087e253c2a68431044e2ab4a0c494fa0f623864fd89fd0f7e1acc4704227886210fc20e8547094a0c94500803d0ef225ac5ce8931151a33cc0b8800f044e4d0435886b30b4204bc1aa894f0326300c4f789fb152a40924a7c62d05b2278a48cc0c101d6008421f84310ea2107406486b313f627f4470ca9514011fa601084310bee17d47178aad0f6e1f74a0c47518bee17d43b787111d522b6400784910fd10eee3b891ac81d703ac01080c1155643dc2d185a5098646c41dd8f6528fe4c8459a802f0ea242cc9f6800f1a7e0b1c0d78223009211fc75992e10322456c25881c503fa42e488f86eb0f1727ec5008e6b13f91d4601b8c8d02090eee075894f004103ae03585f1004224640758f6528fe4c842a893d70996130c8d8873d005e1e2c01080c107762b641bfc00f04420b1ca1d4133805600a44c186e909965062075cad900d615449eb84c309962a6c2fb85f50042030438c8adb0fb21f9c47080eb00f204cc01740eb8aa2017c2a4858506fe41ec007812926821acc58d832707fe28046798e1f0ea227547ee80eb140d2c6e345925291c32b6c3f387d90e3217c448c806b0aa24f5c39e91b10986132c01085490b0a2a6c2fb85f501820eec470873f00f20a946fb802f0802095ca054adb8e3201ac2a893d7099600842a4858501822a6c2fb85f515b61d9c02a837f20f6003c9a081890d6618ec3458a01260627545018fdd13dd2c3e53d89e51fba284a56dc71900d615449eb84cb00422a6c2fb85f522262382557cb1d13a923862a485850aa2209c1bf88e1001d2466010876f155e2464990929c92332b6403585f712312af66798a8d13aa27bc8768a0291c300a44709340955f132c34b49198e221dbc01080c10a92154456a891927ae0154265800f0e7206346d44a9b8182154403593d709862a6ca3f8aad29612a6e924873f940227bc4ea873f13e1266e16482ee8c6319c4318496f863236924a7cd2f1d01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27f44f889ff13de27ec82489f301ae0a8c09589d50756498a198cd991d8d0c960778338823304648e4424d80360932171c1b906260bb2099c45b02650aa60c9840c82671754242406b884a2fe2003c0ab0042001c00b81030ed2479c38e827b15f233743f5813300d64c64358866f0f1e137437485710b4a00a48db41338156008400380170e3a1da48f3827f026600ec0358fbd20bd08c63fc87ee800f28040038091a94a03aa02dc35d1da9001e15480ab191a016c00380eb0ee20244118936a812302ac38c902304f61dc40248091249200dc01d934124121acc08687671b960ae44fe8a8d13e21dec4b58b9d126227544fd83571fb2113a154cc8d13dd001e00389f685470e848d8827d23aa12b2118c7190fe609ec0e8405b81560a8c38c9249191a001c12d80210ede479c1d4827f04f643dc33592090d560744007844d021a1acc368817513ee11b43b38dcb0b4a0ae43bc80e512d624c445d82311496285451489e727ea016a118ca8d0ef225ac4ba882d12e223bc45d82a913ea08c450e8caf144908c611882e306ae3b3419842e393b632bc4f142a9941628446578a08800f03ac00394a48487048441d8243047e314214ccb0b036e00ba003c0ab0546001c105d24913e1001e10580ab191a01240038091806e00ec38c86d11af2502c93b8aea800f27fc12d80210aaa082c0758c8d015601240038719025627f43bc8975105a25c447783d3006e00ec04885d90baa27bc4fd85bb209227cc06b83a905320bdc18392591376006c5d440d780421fcc2d1876523620e8426584c308fe3ea413e84ad0b1e034c06b82ee8123096c0108555041603ac00380ab0a4e1de44b48be512d625cc492897112b624c402485590aae16fc226845908b627eca1f86110b76024454e9077107a1ae431288fb0e6610744dd850b23ad02460af808f0122183c4cf850b17b6064c82a89bb0626006c601878285330a6454e412b8ef225ac4ba882d12d22f945ce89fd025617542ec89d5153a1de44b5945d13f504ae29383d30aae04ac4f742a38fee343a13ed1b12525082e2aa825b007602ac3e1863f0ede479c38e8c97212209fc13d80eb0a4e04cc1058a2b14521de44b8896912b62f942dd905f089a11dc2ab85d90baa00d454e89510dfa01ac35592090cfe1acc08689bf0e5a0a4441e420b8ede1c7405591e704fe306c09980eb192e082c50085d50bb20ea4848825b04fa27fc4f78a9d0ef225d441685bb05322a341648ad485333f9c14c423186b20f641188330853341dc41e835907b109f601d85550ede1c741d4825b006e003c6d687390ef225d441689ef1d1e2a74128c5bb044f04841ac883c826704cc335420b81d602ac29391e704fe1c743b7866b089a155c440897325a107466499208826710642d140ab95b202ac2de80ea815702ac0108017026641343fa8a02838319f471a41338042005c3b487190bee17d42f8827f04f60e1482f86b10cf64702055c0eb01564924a5240ab804202aca15412b88b604ca055c0eb015627c409585f113ee113401085cb0be2096c64680070ef225a45f289ef12ea20b44b58b9d12621c644fe845b026642843c487d913f638fc30886b30c4a107456741339d7a33cc54689d506ae3fa416d8ebb1aea339a095c0210b9617c464680070ef225a45f28de0815704ac5008133089a1dbc9b3909b0be2172c01080eb01562a443be41338ede1c642fb85f50be23aac6f3854a825700842f88c8d0b9604ac408904d04fe4c6482f86b3089a04cc3bc8a5b1456293450b8a850a4e155c1ae8d59265104ce4b580ab16de287c52790f9141504ae500877901d627fc4b48be5004217c42e5812b04fe417c2268de0825717c482689f712d22f943b78719191a17dc2fa85cb090a113482f9375038a09e490486ab0d6200a436887b5099644943b38ea926060b244f88971112a25ac5ce812b13f627544b089ba825726f49a68fc481d700844fa40c187fa100c91f8b1104ae04ac1d240ab92d22f94242935680bb14542298c4915ae183a02dca3b185229ba02ac76f17d90086555802100b6015438082e300790086128802100ba030402a805b0b4a43dc38080eb00d6082c646843f083a00dc99b93e904fa153499280ab12d603e4498800f13f65004359842c80d700dc01d876f1709017664680370692016e060802100aa03ac02d8ad900aa1ffc01093e90e020aa41e282990ea641842a8849d0a99016e56c8c8d00b60304010805501d64fa438093671eca017414c8029010651fc2a6841d087e12743a5875319f21acc13a83290fda3724501876506aa42e40c98a01264a37f44c0896b0eae1e94498862b1421017602d80211eca03042f8805501d64fa438087d91b9601ac218800f059201ec2a680ab01f20172055cd73005e0a8c700406b9b9632342f880210aa24c843a393d712261cf202dcad900aa008406080eb27d21c0402d82991c5e0154380802127d20304075805b05324d9c099839f038210c421f85f702e20c941138751001e500435989fb13fa18440358cf9054e0744250821480d701ac05542999ae600bc151874c80b7016c128c0c11401016e2fb802100aa0704218827d02e24d9c099839f04a21f8421f80c101d61c0414c82270ea2016a14cc02100aa4fa46b987e284fb48a47178945001d09469f487430546) (q (ReplayFast.packedGroup 6 0xc6400d808100e601f405f838f27e20314259846501490e3e00681ab2176300c01e80a508d2468a062d3f1085e2c4401782ab0ab5030e02a8319003619fc2fd80c3007a11ac28684b500e613ec5d880a4818719fc18c801b238e015404b815302d2003c6c4846700fa12d425984df00af2c44255802e80ab0c6400d838f0cfe471c02a80390bee1274588405580360c641c7867f0bf60154061824d018a15fc2c28589007a11ac02b8b110c5617d417a462b962219fc2fd803d08d60f8c052800b0592303c22484050962146c4044057871e19fc00d80570be117ee0ea82a5042917de061838f0cfe093418c801b238e031417a854b007a025c0a9800f07f6119c2fac1f30cd117c623585d58a3212c202bc0c3071e0f8c33f83190036471c2bf85850b1210bc00782c900ae303c1d0808b0b5215921f1c5d5271901561c7867f01860c6402a82f51d8e0f8c1f9904c8bab10f46544055871e19fc061824d0632006c8e38055054a07cc2ea40558cfe08540ea8055078e055469f4055a4da01522ead221007a025c84a800e871f0e3c18c80c30b0a15fc06285d50be21fe4003856b9abe15ac52745f187fe0f1c4cd80a48bab0e3c003857f0b0a162404583930acb4b444b48be51abe29748198a68871f006c18c80c30bda15fc2c28589011617541c782f5072615922f6c68b276d159648393330ef225a45f285bd23050e3e1c785648bab031418c801b05621a448cb8ec7030a156c588838f835606e40c9857f0b0a030c2c4808b0baa003c1c7842f0bda17621c7c1ab0baa003c2bf80c300360e4c05281530e36080c1c792ac8bdb006c348851d071e12c22eac1b9032615fc2c280c30b12022c18c801b0592303c2ec86910a3a0e3c2ea45d98546241c99985270ef225ac4b4893117ca15648c18ef325ce250c53e45d5835606e425883a1085e138c00782c9181e1754158874f042a0a040ee45d5920e32146af856b8b5a29a22b2c57f257a06d406180c51622423a2adc8670a9700ec01b82a5042a2ebc1fd450d8632006c6c484b5096605ac26f84ed96224a6c017438f8632006c1c7809908d2119404d800f180a00f21c7c31900360e3c10a8ec7030a12b60ee803b006e13b21c7c44d01160ac415284ad07e60fe491b91d1071e0b24162800f0832118c38f8de8895b022c1268319003631541c782c9058e1e0c05282e502a605a41ff438f85620c6460789b326660a8c2ad890725ee0fc48a042a3916e297a126c3190036530c1c7821507e60fc46a68d890afe12b43ba801b0632530c1c7821507e2036415287652422303c7b682f103560f8c1f98d4d22823624256824d007a15fc052800b0546377c818424d8afe025c0aa8775001e001c3f892ad0dd611346af8a7b14e6093454244ad8632530c00d838f042a0fc406c82a50eca0bc40d58f6d095a00f424ec097093a003a256c46b0e26199a1c7c3190eca0bc40d594c306fa3db4607801b03e60e3c8e88d89095a1dbc0ea865d0cc24ab4007849f07a200f42018519101212c42718e00895b0c643b282f1035612b21c7c3190eca0bc40f981ab29863db400d816907ca0fd46a6850d01be15fc1c781dd00760a043ba80070bfe1fc21c7c31929860e441c7837d1dd21974561450d8036031428681d50cc200f428c84b48a1b077401d82811aba274c2b584ed88fe002c05244ad8632530c1c7837d1dd20e440ee828115850a8e18c849f29860e3c1be87652422006c15882a507e60fc401e8d4d228203646c485190aca12c415184a589c647d224fc09702d2351224ec467255911e618182bf22e1113e3388636885b0c446ff4401863e40021e6c76b18710eee16282ef217e020c8f843a58da2438c1d285050ca21c7c88d90d8874b1aa4355841922364d743b986730c7a4a9448d439f93de457c4ea418d831a1d945e486650e2a1a84087803c86ff1f743ef815886c31d9400386b1031e37a48f9803b006e491a1a4ccad0ae617e42fd8059001e00f438c8dba860f1c5c388847884bb17445074243a71649da099c6cf1b6a1d32095c1bb0c7102ae3b78cda812719cc7ce402182d24022003c021000e50aa048c67d18a9012620c8476800f0084003801701561c4466e400794022aac0488007007a478c0558007012604ac09980490042408c121825d1de2438ca2c863684bb008404987712492001c01e825d250e2d94265808b01364a94992897310d624f44fa425d8266024c81186eb089a27f457d8b46849b18445a342438d42168a099c0ab000e00f48f18d3e82572b0436c8225071643bc55b932726c5024e0498a0081ff3ce47c340938042024ca1540eb83160762049c0ab1b46024c4fb40d791421df2049c0ab26ee035c388804901264e1c3c48ef119e62a340c9877d12d62e74438835504b9024e92480ab26ce035c388800726ee03ac3bc896917ca25c44a080490dd627c44fe89ff13de00f44fd81332886449c30889f3038a191422680ff0756097c0e489bb01260bdc1269258812725d4416897112b6024a07fc0ab21ee1de44fd85bb026227fc4ba882d153a212c423888d048603fc183812a81ff00844dd81cd054605d407f800e82570a5485583e10d72058441e40d781ae4924003937723c60f3206bc0ab24924d9c9bb8021000e34fc2d18049099611fc4fa8a310ef225c44ba88ef105a) (ReplayFast.packedGroup 6 0xe438f8aad078b1304354427f80e60e3c007803d0976106a061c24d072612b4031857f0b0a162418c801b01860aac152802f078a01cc068838f001e09fc1f292d507db1fe41e383fe87cb0b9c3c143c58726015418c801b181e351491b82c902d20fd2061c24d095a0c6400d821501860cc2151c39306320ac481b424d80c616242c283190546017c12682c907da0f14158919707ca0bba1e2c2a300be0c6403185890b0a006c2f683ed078a064c1fe8a7b14e62a1452786110a8643c21fec01b063217b4031858507fa001c85143fd80c616146af424d80c616142c483ed00aa0c64151805f1a8a05a425684ed00360f140d5824d042a0a941fac00f04ff10bc13f803c849b015418c82a300be35140b484ad09da006c007842f049a2ebc13fc4630ba90936031858900aa0c64151805f1a8a05a412683c503e60f9413f84ad09da0ff4198880905021474366874e84ff018c2bf833100760a0413f80c50fe50f96151805f078a07cc02a83191a8a05a425684ed003617b4031857f07ca0fd4198803b050203146ae87f10abd0f1602a83191a8a0bd41f88ec68547018c2bf85850b120c6400d83c5089a126c24a85ed05460ac48cb81c5090a1ffc67c8330890b50543bc897112d225045f28a4717724bc2151c56b000e241c99982a30ef225a45f284850b7a4bb21e2c4ad09560f1401d80630afe16142c48319003617b424844ad80aa0c6403e816b1a8912ae18c801b0bda006c01b80630afe16142c4849187da0cc41f68287056215ac003890726660a8c3bc852725e225c45fc895b083a12c49ca85bd0a164ac439843318632006c1988214878b018c2bf85850b120c6400d83c500e600f42f684ed054a0fb40628215232a124428e874f09c612c2248c4910ad50f160318589078a12ac14f803d00aa006c18c80d9054a152c1758ec68957018c2c2856a88ff0c6400d82ad08fe00ba1e2c01b06320f14031858501a217b4276856b0afe03142c2858900360a7c23f849184fa168a23fc01b0a3a12c4052c42f001d018e02a83190036037c23f896f010201cc0b480a500c612441e284ab095a14342b5800702260a7c27d450d892201544b7816900360c6433f85fb007913ee86884b313a6137c156802e895b015400d831901be01cc031896f02d212441e280a50102003c20c85a30ad512ae7c4856e8923018c23f849109560aac01784bd0b4512ae255805500360c6406f8081000e044c14f807308fe08547638185001e06d423192ad005d12ae23f801b0cfe11ac25a8519005e125e0da82ab1d8d1246052805500360c6406f80810ad5018e052805500360c6406f808100c6382433f869307db0a7c2b540cf9c762932031c05512de05a400d831901be01cc06283c51f12006c18c805512de05a41e2847f00c6033a1e2c1ab251200f2067c01b0632015499880de80c7031400692c50ae61dc43b6860300c61e0c95693da818b17fc0038604814b029402a847f12de0e4c06283ed1ae1031602a896f00360c6406f8073010211fc1c7800f02d2118c01e82a508ca119c1c980cf0ff2200c3ba916d00360c6402a80df00e6020423f838f001e25bc0b48463007a0a9420c820d050209e435840a580360c6402a80df00e6020423f838f001e0e4c052802f036a065c1558ec70cfe0774061c28104f24822052c42f096612bc3488519012f51543df4055863201540628097014a0e4c0618d33181e0bb405f8203078a0fea061c05501860314349829f012e3d9423f80a501320e3c0078465227a026c00d8603007613e40ee84af032e10bc01740a5814a0f1604b809b0132030c0628693053e015423f81070632006c1e28491054a09fc1068197035600bc007842f0982518a248c03d07a211a41be82c506a20894115802f001e10bc6d043c5878a00f423485f9195911fe18c807d07d305ac6c440a5812e026c04c80550632006c05283e908ca12bc9558055063211fc6c4816b09d911fe18c807d017e015a1f4d083001e06ac944803d08d212bc28c8b1105d9029604b809b0132030c18c801b014a02fc0b583e9007a13b4217800f03564a221f4c03b07d2003421781dd032e00ba1f4d0832439029604b8f65018a1a2c20e86930186026c14f869100aa0c6400d8d8900be01f402b842f27e205d40d59289007a0294483933323f220241ff877906fa2fe44158bff12d21d74294852b130a29a45328f2b1e7d02963b885f924e5025e7b280c3018a1a4c14f805501160c6400d809721aa029405f82c9181e159214fc00700c5025e06280c300aa0c6400d8039012e05a46c4807d07d2124424b847f0832054c02b829f09ca2ab42b543e982a6015c349808b07d24fc421784af09c2136414f8565093b0e4c3df43e98d261a2c348808b071e127425791b107d112761c7808b07420fa614f8564871f06ac163839325a5031606180550632006c1c78039013605a49db9141018a00348d240c580aa0c641c781691b1201f404d80c3003600e4868814d02a64fc4062878309660b9c0da82eb083200bc270834d1e890e3e061805501160c6400d838f1b12093428685ed02d62e3c24e803d08d2382428284f7014a12dc00482c9181e1e0c0ee8193036a085401782b107f20fa421d87f10bb1127602a850d01860c6400d82a51d8e08540d584ad01323e221c7c0c300aa))) (q (ReplayFast.packedGroup 6 0x1aa2400c0f50b511fc60908acc8fdf1a3c2c38d9c8fd329342da8a668fcf11b49ba92908fcb29942d88a80848b091415a44a5801a00b425247e3a7ae4b1c2d447e19a0611123efc5e117ce40d208ec1990002414416c811d1ca51f76517800714451f6e77486b08fb31f3413687d08faf1a2481747b98d162efa3d1cf09212d1e66502906f13ed121e44a88ef18c2361c2434793940a27c4248847f218a4b6a3c5cd950fda141c3f74789862224d23c3c54d01061e2403d8753001e06bc17686d90f0e1ee23c4c02f0ea21efa3a9c4310a911d1e01687e48e8b1d140818e1c8e8b2f2c3a287468ea3138c2a447478e862f2a3a2c74707121e4c3a247498a9215342718a8a8e8f0e243dd47458dae0eea3a1c54d0e7f020c556473d8af211b433d8cc50e7738244e947398ba23b7a394c6d11d191c7617e88768e3719e482c470f8a5e1e9c2f08ca08473160c11c46fd80520894904465da4fa469a328c5870036353418f8891007200dc86887491b36465a04cc09b01322e7c007462b8ee6198a1f1c3e304e61c2c66645678ee6159c0aa8bf0810b0b1c60f92850109182e28a912d1d5a23cc476882d12b249443e5901a8bff1dac72e91fd0cd117de3b28083213d17d63b290b48bdb129c9f245d98f4615922eac5d70b9a1596502855b800e27e228ecf17001d0ade2bc876d0a6e153415182b7240a17cc2b6450d93fa281437684fb8ba21e9c3e6425984b2375a25dc7a10dda12b42eb875d194112b68728bde892b3e4c8324493858e0b249428eaa879b29845e6895685d336fc52e42af8cea1dac157831516a60f34174857928550ba615782e90ed60c541e68675164e27c44fb8a051406175c2d889f9188e27bc8e186b3094e124a157c2af092a12ae501849b800e3c4a24acd2d093619d43b585490956125424944ab858e2bf224fc6ff0e9d126e33a876b164e34b41578a03140a27c42bc858713ee26ec4cf85d71e4e311c4f74497801a39a224ac4151829124e3b58dcb1c86003a248c9f12192280a242c3510696053c806447fa88e27ba23ec52f13f1118e2da8a1e87c709cc60943a7859203c49aa438f8d1e2d4a15bc2a3179e00e4902423d9f420e9c1a6407580ea172c6b48e4a80eb15e474f8074810b05542b6407599e601d446988b113aa27c474d89ee80eb45ec6ee8993116201d49dc8c3e80eb33cc4ea82db06da0d8c5034051856e01d439185790eda08f40288b530a6e33bc13f8415088a00ac889808484ff15cc13f856c856f01d429b8441087233bc77881b7035a4f82141c1ad1de108f603a8723047a09f629b843f050508f629b80750e461db42bc8b53071e09f415b83ed0eda2c7c23487f51732113411e860302a22c3421d8431100615e42a6805f07c60fd6565940e87c72e642e583ed0eda2c7c22683e2847b172c1f6843b10061fd42bc854d0be6017c413823d07c7281462d8993127e0fd43d4944713fa0f8c4f18cb913cd0fd650a8a111776284a1f1c3f518b6264c4588cf3288e27f41f18a25197228a211ec60b159608f436283ce856f01d4391876d0af22d4c1f68431071e200c13e846324b6124c23e802919de4fc49028037056e49943b3447d88fa15e4042854c88fb1db457444638af209fe0aa827e885f27544cf89f11a2227ba1f6c5790506152203ac38f0d120fb494b88030eda10bc29b8cef00fe01d401784e3086a003c8bc847c885f1fd42bc876d08c615cc2b68099013600a4556842f01921522217c029155a180c27f935f085d118e0168f550a6d10be733939087db0fb429b43fda2361aa21fac9b7135e26b44d889a1288e32e21f6c67d0d260a0e14182a287cb4f9c01743e385f63a6a10dc21b0a990a8e2bc876d05450e3e2bc876d11fa3a84745867d0a920a0c151cf7717310a0e2bc827f007205545e7925a84ff48142a6427d8d1e20047504051a1162cc4028854c84f71adc890425991d22f94823424d833e1ad47c94239900e2e5a0f0cb150e5a44e411c81e10345091e85087bf0726203a0e1c76b0cfa1e62068c44d2335030e7748978814b05540624073a84a5032031c467086612c202bc02f0dca3472010c01b063217ec02a82b1256e3b1c01e8169004200a412a824704a606dc12c8405189a054c2c280d9011247ec02b865f092a274202bc4b10e761aaa010c01b00aa0ac418c92b71d8e074c02b8169005e070c03191bb08ce10cc2588073004210140a9812d01b101ce3a0844e80c70c64038849e80af00ac016851d038610f436f8cff0961015618c801b00aa12b402b867f0bf6471c061802f00c60ac495b8ec7014a00f40b480d900e611fc23391ba814b14742f8870909c61d3a031c0630b0a12b4061802f00aa015c00d83190cfe17ec05282c900e6127c01e83e31a8a11ac2f8827d09c6034410a824d06fa3ba4356801b00ae19fc18c85fb014a01cc24f927a849b0c640528073133503461f882ee814b12b4061802f00ae0c6400d867f238e02940688467001d034602b8319003619fc8e3800f00c6006c02b867f0b0a32a413e86968187015c33f849680af12b403185850632006c12682a30186128c24d827b09da00bc03980d1032e0e3c97d805684f70e4c18c827b181e48dc164800f160a106a13dc3930632034413f82a507f60a0c13d920884ff01cc1c7800f01a20e4c18c827f07da) (q (ReplayFast.packedGroup 6 0x6249ea49138da218dc77890e326ba1d1472d42058d120814483c6d11de218dc21b8417120d0a0e006800b0eda15f4232856d0ae6055449d42058d120a0c02890e31226014488c80170eda1a24691857d0da23bc431b82051e8a10f48f7873a9527064c77842838eda1a249fb8283001d244e028876d15264fdc489800f2542278e0e98b2492272a4c3a280510eda1a2400684730cc6278c48986d1086e307455c84e495271a240288a931cba278c8714a938d1211b402890e2951b0b2494291fe8f17413405581570f160312530c9171379291e1f689f6946311f44fb4a23885e281250ec7ed02ae1faa4aec9d513f625744dd49e38afa19ec2368aa30a0e0f42449c683112518663bc8bad17a90eb630c88db02fa19221adc3ab075a0d641ad4739875e1ce44e8ce7d1e3d24f61cd887089a30b1c49e4313862613424d9c9df1c5a175c00389ec933b11344ce473b8e7615b24d6c473254926763758e5c93373d145e6906693071a2462a4979862240b24abc2b30e9d253e5c8878080ef01dc007448d891a4b224a2c5070189250e3b68cb4927b0b141648b7923e924663648e5e856b0ffc20282750569241e4838f44922719bc87189078da248ea47dc98d0f9923b683385010d550b368bc87671d2a0b347b0406f817602f4020806e91c32f243348e69268a2bda3f8cc9512d62e7447f806906061ae44708bf917a21d843f848e180d20c0c828862308f20b840908fb6916f0b141a848af8d56140435744dd8d561ac426e84cc914339142ab48918eda11d469d925a83c34e4c35c81e091070d441a5814f079d21de376906e90cf24349ad47dfa47e0d3239fc5dd06451ba611588828cc31be41da87ce8cb310fc58d4655828e04ba142c03d03ae492c38a828487a34b142b393ae874f18e431b81bb16f90b9e457803c840719c40f941f984aa06fa0f9cd3b17e1074638887db20bd065e26e91ef10ed048e6dc87b2819f1d941764085861a0e4c04286d7155a1b640b5886700fa420417a9237058a0b2400780cf0ff204bc09183fb245e053c1e8810b09960d1a091c2a50406080432c814d01b1033e20283ff054a080c1008fcd0cb102165e2812300f6033c33f8593032e1dcc6de8393061a02140e882ed03564a1496241d18ee60b1c9428572810b1dcc1c9830d013e054c0a383fb04060214176419780f638740cb80cf0ff20c34a5081ab03f207cc2d184cb0d4a1a840e8800e83e718043b393e3059235bc01e41978ff2033c33f801f0ce60e4c03d830d0eca195ca61865505da065c04381ab1c3a16a42d284dd0742180427f8de3005e251c0f940cf8ff20e4c03d830d019e1d943b994c305da021c12a81ab1c3a16a42d284dd0c0213fc6f1802f099607ce01e83a7001d033e3308767155a07cc09480771c6a20143fc8123072601ec18686b3058e0b14173800f250a528432c86630dd613b41fd8287019e25644c986e91c961cfa374c6eb0dd21cfe3968a828dd3385c3e640cf97fe033a276c15719d507ce71a8aad07260c3417a82ef246e0b14164800f250a1964334816703e613b2330c7f902460e4c1868aad1c6a198417a82ef246e0b14164800f0cb2059c097814f01ea0fec7088a0103e628143328e170dd63202330c1231c6a2ab43fc830d024a01dc0948767058e0b14173800f014252842fe8e111402281470b865902b20ea496c4659807a37947da41238ed619f432c407b8246052436b807a8cb3200c5b544718a5e1f7a03dc1230292138c99084dd061a1acc03d835506fa19640e981ab05e2064435191eb08e1197e33c82b1041d196603d837d06aa048c0a484e309ba003c34b889101020bac00f86590d6611c656a93d708e11966186876b0cfa4f245b54471a3f228043bc896b16de0f963d98a0280f7048c0a484e309ba0c3417782ed00f606ac007841b07ca19543b343e582462bf4091814909c60c347d784dd0d2e1524177807b05da06ac20d9285003e17ec238803d07ca2b5422686b30ece19840878215050e2814500877912e225a44ad8b4917ca19644fb865f0e5a41bc532465f8f9611f42ab465992d227dc5a486e887cb0abc2c84149861a37fc58883e48247197c0a486590e7e048a32cc67f0ce6138c222867920fa36cc09186530102007c0cb41498cfa19fc0a484dd05920b1c007841b250a51420a4cb110cfa19fc33c82c9058e0c34091808301022ab4017801f0556065c0ea8659001e106c263803d029220241e38d3f1bee0fea0a4c40502920302374d03513f1197e09182e7058e1d940418aad010201ec186800f0dd2197c01782ab042e007c233869710ef1a8433146e989c610c4017801f180d197e3b28e35005a137483f841b0d2e197c00f82128247048c44887651c6a21dc90986e89123484c7b646e9861a48349c68f6d0dd21bfc83f487782460c343688aad1c6e1b5c60782f5298648dc1dd82c9001e418c2a88431082a3ae4334871303e646540b384ed825e053c1fd4123861a13b4091889124922ab471b86d705ea04bc1dd820307f6053c1e844ed8ce619e4186920d0e2a075443b8e370dae530c3358f550aa1048e276830d007a1c4c4488aad1c6e46646078123246e2e1c164800f098e37a2448c6730cf20c349068877a4261ba2276c30d02ce484c276486780563ea4a6048378dfe1b343a784d989b2) (ReplayFast.packedGroup 6 0x50fc486892113e6173428a860f0b620d8213ac6c90da201e407c8ea506361f5c13a85b104bb29945358a63146a12ec52941239e26280a07cc0790da203e45018ea51abd03e63688a0302461b44364834700f247e407c86b3122e28142b5825d0fa226544ad85b1059b299453182891469097603c8e110eda15e42a4862f059a09721a3c6d100f215ac75281230da201e48fc80f90d921acc28e935114060d1c488451d8d921b4c30283a9024601e436886b3247e34f48fc851d15022a2453d8a6925621c5c51f451d8a3a281238bc5d111f6312a28ec9ff0a3a16c451a451d8b62298c25d8a530eda4fdc2bc851c8c0b1b2409186d101f201e435989ff140627548fc8a0513fa27c43768d1f1375048e03c86d1024615aa23ece0b0ad90d8651681631369048e752876900f21b4c09191730af21524151843900b2003c1a4818f23de0c1c35841238d921b4403c81230ffa0d821bfc58720550d8635982e914062af44ff847d13e650fc487895b0fb627c2091c76900f21b4436486b3165a18140918e290fda172c3758a0313fe36fc4f983610b62298a1b0c4571e82255462541238c0a1da436a8123078631f41e3803d0e2e1fac27f83610ecd048e3b48b2d0c0a03e403c86d10d66280c1bf80db13ee048c23e878c86ff1da457987170fd613fc9b786b085931c6438b837f007903e607c82c70592003c7d88b2501064592450cdc713e103e607c87690ecd1f6e2d8851519be271a3c6c985121a27cc4fb89fd08ae228239cc1b3032117de6ca92728a63270c2da89c681f303e416287670da603e436890bd00f23ec42fb856a81f33ec43698b25010603e41888b1105ea18d42a840f9964a03e403c86d10d9228148fc86b308fe20344c18b2d240e14c4302931d13fe2654376895b189627ca302c5791d4218bc2a4453194ee284c53189cb135e289c14a8738880b16d44fa434792fe2d24191ce4b041109d65408a8914ba29ec534870f147d0636202827507fd044e29889ee81f31db436886c9140a280c4ff89f713fa12ec2de89f31d4a27d203ccfb1000e2c1403c80f90646044ca3f8083031a18d42a687650f1a0bc2191cb0500f203e43b5818d16490b3e41590f92599063654c92a481f32c6c5008007140a2c144f780070da21b2458288f513fe1de44b5896916de2d247f18f4f1fd60c8a060d05d068d01e63688079167e280a03cc0c1164a1b545828a99000e3ec43b5866f1d4a1d9c3ed818d059e03e403c85a50a9a33bc5a98604967f2c143598b3f14012d7e7648ec110191f6e26487130fb62f225a9cfb101ea20042d286a123163972587ce350a790ade7a7884e8183001c36886c9160a3ec436986b3056e2d4c4ff88f5021a1acc0608b0f16be27b44f5873f13ad2d7e3bc8969169225c44ad896b16de3c445448a19149e4ac47a78feb0e5626d415d8fe906be380a587c9af13ca0c0c58740c193fa4bd45af8777101223d43598b6516f20ea406083190b7a4e225bcc6ed18021f3a5b2c0db1fb50306359816b01820ffc14383551f812d7e3bb880911ea1acc54492b126261de44b8896912b62d24396922b0f9e0a1c18c83a901812d4e00388f516ca280c0038b531436284c3768b5f25e63e7c3038cbc96bf001c03f902b229615ec5af4b53800e2d4c4f689e50e7f1de4641896b12d2176c5b78b491e9e1cfa5b2ca81142a279c5a9cc9b22bd0ade00386d10d922c1447a86b3056e2a045418a7f142a279c089915f008e25fc3448ad916924b9c10442b78da23ec415b8b53000e01fc815914b0b0e15ec51e8a85150e29e425d8a5a856f0adc5a9c01714010ade36886c9160a1acc5008ea5056e27f40038a051d4a001c47a8b6516a62d7a5b2c6ed25da297451f8c2521b62f7a5afca1b141212ec5064b538dda3a945a98991132a2dbc4ad915f1896276a5a9c7cd0b9635a455e4b4f811625ba47ac8f51b9e286259fc779167e25aa54cc4cb08722a6259fcb6f073d2b462938ad10ef92c9e01e924b068d2c160038a05160a3ec407d85a90da2172c1a88a02964b1b44a1543518d66132c3528ac706a60d441d48b5e96371b445014b0598ce3ec2581c527170514f65f4803c84971d7429e862483a3092c0e84afb8376015a13ac27524dd2be603d8092943b3b9c6d990710d5100ce01880330df50f262c3854d00fe30ea055c76b0e224134055878b143a0f2417380c509fe2c0a57bc3c307fd2b8e3b591028cbb1dac55c928d15c64e949428bab20ba197213bc27711224e9423983d095e3003423985fe95d70e441fd4ae982ae0e1256dc76d002e2ae46cf81c100792b660288acc8fdf1a3c18d879f100e0ac42c187ef00763402567c1610c1d2b362bc876d1d421e7418d880c9583267c4ea82fb13e12af62ea89f68803161c2004ab98b02026c8214a8d858e2a32555c76b21612a8e2398662922704b412982eb0739070e18f81c28f1f19bc48943a58fea2eca126c2f9154e0db41268984868323447854205840a1db488c86d1120e19bc1a08017074a39e43fa878f15361b4488d87291ee61aa254dc56d0ae605546ea924f0c050e961a089070eda44643a290a10fea1e3c1d287670ada15cc16490888683241c368876d223239e43b387f50a6e19bc21c82a300b2003c0c7809f0d5e1aac01b8340920f08143b68ef1120e244c2bc893b8ece)))) (q (q (ReplayFast.packedGroup 6 0x103400381ff03ea20342a689130f7d07d62068f451386090c0ff893b0ed6446c3b684c3000e1c7c017902b0a9a07d4a3c471f93de06dc0dd891683ff15e40ff89c3081a3d14264824308ee161c4f784c3000e07d43c98a05008e27540dd81b30e3d1e4e0d681b70e3f332c01741f5881a3d142648243000e180483186ab0e3e1dac3378ae30cd24a940fa832083ff161c2068f450986001c40687851f1607fc3b387bf0b9618047f086ab0dd6281423f87d5133220b451146879c261f32298d4990df20ec486f45018ba2299207cc0f90a022e5c3438a0513aa0c8402389ef02062fec13a880d15c503e63438b9701f22f6c660856a81f303e434386390c6e06ec0d98793087a00bc2198b070a6242f40078b868a6314045cb85308f27005c8338b508a63005c50288a1140627c44ff8531052a51bc3c945018d0e2d7c6c180f9002e18e431b843d0866218c2808f4520c600ec8334b5f972e2d7c34380f9002e2fee31c8637123610f42198500972f1a1c5fd8b9711db3bc4368891b0c6e23b43574b97972e2fee343874528d61d143438bfa8e2f027438b4bfb9de21b447a2863720ce10f4219803b20c614025f6c43f12d92fae3b38467158d2f6e6089082938f3d9400b49378206271c00b48b58d6a067c17f893712be22d481d86271d622f6c2e1875f0c2a108c41f82dd00c2206a564c54d0a9201fc5568ac885cf1074753416f9aae16043b688c5274a45e4239925b181a47fc0aa879102de0b9c071904f00fe2ab2481c9031dd502ee0b183050175140635586af0a0213324c6c98d0e612a7e047808d153d2fa65ef895e97cf00ec9a24ae9807600dc0628c1a8cc31dac66e8ae90cc12f7e182801302c6145443588f1017a4ec475648978cc6199422681c5112d140e2818cdc912f122444b8c6096531fd43cb47e58fca2ca487e4bdb85221af46244bd186ae49724c3c9871312256c4928c4905223b4a5e7c5cd10fa3b6a578c66f15e12f263378636975f245c3b6876721062a3426584731b56106a5d6c6ff0d552b9603b937c95bf2b9436285a515be16a2572c10115c906360c682ec936b209c11e42f197560bc23eec5cd0bae1f72161c06d00020b0a27bc43f0d0e12ce2c184b7096613dc4da45e58f4e1bcc2f28cbc9757459484147ad8f5a1b94041839b0aa218d421c92b48f5b2eb45d587ac975b15445d5c44129612ea68418b9f887218f2577caef05c12e664dd89f3203627c2101c7731db215fc04d8203275d2e5e48b810313dd2e469e98766961326ec12689d48887110c5f58b08971f3c5c9d14b85802e357a5bfc5b9107d2df635a90f88a8315044ea498d931a41ba2f1c52f0bc6023c2ac4645876635aa135c64904d61912456c3b311592de6458890d05b21d846134b659e96183a5a9c50309fa168a5a5c77d169641ba59fcb2919c1197e0d5865e88eb1dcc962856d013607ca04cc47308ea1dcc04c4b2d96021d3a592c5eb22112c1633b851b0e9521165a487d10fb2211c09e884495d72f0c37b900e95331bdc59d4a698cf20ac439dd1cf0e9d179e2f383b30fa115f63b5857d08da1cec00e831b2001241e48388e094a7160c7244a3f830a06f2321c5dd0c85272e28a907702ee1ccc37a884704f5271e33790e2890f0c140098895090e3a1c5f149c38d0e2efa4dad455177d155e2bc8d368097243449f85570aba2ee40258fb892ef2614a5489931e761f94423438f8bae264c2e1903f0fca1f6455d40758af21db488c8977071e24ac560807493073d1420649118b0e1e72487ca09208e2832127c58720560c7c1e485490a9a4e6c5568913073a03241278ef1042e006c77348c3a83a2a9219ec199067a2e82196c75706590de63d489ee848f385c8bd87a90f861e843ad87570eee243c123855100be4f5c26194810d6601e4556898314220434096947f18a21eec4eb92f31bf6203c0d083d306f2134c46142478eae1ddc20e8983048e1efc3db80c91222275c9798355101e341c5ac83f3032610ec220801f042e4d324c1c6b300f2439c508490f9c2e45ec50a87c30eb21d5c3bb890f0aa2452c2a6841d141215ec3bc8515141a25ac4b8896912e6175c49888ef17ca24945ea848b0ab2056c008808b01b224443598079261924463df87b707de203a487c07f27ae2ab4a4244f389e6243a275c51518961ccc275890f84c6211a47dc6b9033a3b4247ac57d0eda2e3c00e867b08da1cea3ebc6f90fad1faea498d8a86d31ae41b481a11f211f961d98d088fb71bd43ebc3b10f9d1e3617e877b16e22a9a39fc13902c90cf63ac875d0ec20cf239ccfb1074d06c601781b1016d1c8e0aa927c8e2f02249be46618fea35ea16bce6f05ad19463d0873e83c300940f0405b8f4a016a302cc6f0ca10b3e3d782ce8693001c1a443d58e0a0f5228ec00728c90dfe84192f883a31c440e843618f521982085c2c70e7103de37f8dee81e31c44354400f81ee003a044c0f1001d01c6038800e80b30164007405380a6003a01fc03f001d002e0058088820f002c08341098016042a050c00b014100260048108868f0024083409f8012027a174c00901410b361868aea85470b3453542758da201e42b580f90d1201e436986c91d4a09d43b687230af2152421c82a315b245cc7e1834884eb3ec41bf8ea500f21b4436482750fca0ba44fc852f0b9a) (q (ReplayFast.packedGroup 6 0x37b400c420388da080a0fdc2b103f508de34581b926e20bb2119c00116b507ee18c9196834b003c01741818d922eb20bdcef10da218dc7a284db296103e673c86d11de21dac88c87f5030223b448d817b156e24ec07c878e83031dac36886371de21d14a35899a82f71b44778891b0d561c548a9876b0da218dc334848f120d05e6218854e827b11cc335856d0e4615ca08acb75052d03be841814880cb019430480ef0986132491f8793007903be86085ec80cb2b1c16584cb0bd9013603c8801177d011607d8ade80872314674403189962b1a000c49b140a170c5b7915f0f4a0d8c26b8043048222ec15d882110ea011c0ef82fb11b60114018800102f20ccc19c83b701dd00c60218b6f22be09043d2836309ae210c451882110ea22ec15d8829009a03bc018813d0465018622b84e8808b010c5b7915f0482135c17f8b7e80872e7415d836305be01945b7915f09ae047c022861d1e5e16f45ce82bb06c60b7c3d288bb16de457c11b833900863cb409e811f19ca155c181806d10ae21bc2d880ee808b2e7415d836305be047c67282a900c214fc022811500da0c0c500411596de1e941b1915f09ae126c45d82bb10ae2174437882117c208dc7968a7506720edc2ce80ee80c32e7415d836305be2dbc3d2811f22be135c67282a911b60454181806114e23f24a5c411585762e741b182df13f62dbc3d28363023e457c26b88bb05762f845d08821108621d442e88a3058620a42da825c80cb0aa445d8b9d16de1e941b182bb22be3cdc26b80650a7604542ca85b902f6339416f88211086217445182c3060638320bdc11511762dbc24d87a51e6e457c26b85b91086228c132859d11120aec46d919102f5045624d82d1231a155c1928b6f22be1ad43d28f3711760452032cb6f055207ec24d8a4d01fe226c43787a50b8e2a1c2cd836322be22ec5ce82bb231e069416f853f00ca097446d8181066907ee2cd8b6f0936457c35a87a51e6e22ec192861f14a2463c08ac1a5022a07ec13281792022227a0d2cb6f22be1ad43d2836309ae3cdc45d82bb1042210c17d88751112228c46d81a504ca0134302461f864a2dbc8af86b50f4a0d8c26b8f3711762e7415d85c701fe210c437889b1112099412e82db06020694000860582f233c212ecb6f0f4a171c8af88bb057614fc03288db01de04f412e432596de1e941b1849b22be135c79b88bb173a0aec67282df0606047c410884310ea217445182c30a7e019446d825d140a06061da83b703020c9212ed3fd17ae09740c0459b96de1e941b182a90936457c26b8f3711762e7415d85950b6a16e43f48a511042210c41f885d1146463c17f8ce505be0c0c16142ff96de1e942dc915f09ae22ec15d82ff0b3508ce11993fc84cb1e941b182bb066a07ec13282328b370bec46d4557855228021eac685218d0bfe2ce853502f207ea17dc24124f205ea154cf13000e016e02d8a048167110428f405b81660aa402d82f98326246202dc0b305521a040f18363173a339417b855705760b7c30e8b6f0f4a457c26b85c30b621c8429d805b0f8622ec7978f2d046e0edc19c80e5008603bc439885b00da0bfc4fc86810b4a27c43de89ba855327ec2d889f916de457c1b186b30166078c5ce82bb0656129c15482df00be1544677854d0192160c2228ee707aa4ef4015802d10c616a40878507221608b475c42a983c6016c0c9819f051f27c43cf89ba81672dbc059940513fd097601880ee816702cc5b783630f5e1f0c8af86b303c62e7415d832b0b6227ec75280470d122b3412e82a90aa2110421c840d0c72374c30089a6816727ec4ff81e306c62e745b7915f0d6619bc31c819319ca0bdc78a915105760b7c75287a50b8616c426b853b11763cdc79f88211136217416182ff01662f2421c844113f226ec55e89f3081a14548c5860f1cba31cc48e405b91762dbc3d282bb1b620ebc35993fd17ae086417c82fb0b7a2eb402d8a49002e184430f8a4480b70bec5ce89610f860b441958a61075e22ec5b78db105f61c7c15d805b0b962f5c0728fb30b52165435993fd04320be45d6811509ae3cb41e98b9d0f4a0d8c168832b0d1e0a3c03a8edf133220b42cd8587018a4c24098861111b620ec02694208b371e742a682f71a9d0a3e34785cb0c3a0ebc1e9836305760b443b686ab117a3b7c375893f133220b4147854d12ce017c302859a851f0cac2c18587051e27dca2193088e3f0aec5b78db10d6622ec1d793fd04320be45ce83630d561abc38190670a9215442c3805f0b3751ec16d42fb96de36c417c872111760ebc5eb811509ae0aec7968f2e85f32dbc45d83af17ae04546d884d727fa0aec7968b9d0f4a0d8c17c8043108620fc41d88891146216c43789ff154e166c67282fb00da16d429f80ef0062060446d459b82f2069408a83af05a20cac0ef8f051cee08cc46780310dea2d24077859b0fa50be616d82df05f205e44ff8843154e1c7a3cfc79f0d1e0c6c15885870b062b4a30fc59d11b50aa602f82a905bd05ee30f817a9387102c76b49139d7240823c9c10115c1147626586970a3918261df90d909861822206c7930819218e08780c50b45214e3bc8b410e652006338829e8583185416088528e3f22240d2454385722bb2223c5bf0a863dfc558424389861b5c22341ff825a2004265937c83eb) (ReplayFast.packedGroup 6 0x1f643228fff242911be2378b508ad3262c6134567955a010c47e8e67279649c2279c2c51fd909be01d8037018905fe0be817f04dd0c162b48441029102f6279883a81773bdc6628b310cee1c242b3409582c60c1405d80950179169e2e585a71c21046687981188bb33f3c30145a180f2260a2cdc773135915ce40183208ac340ac556455793f627c44ff899f13762af489689f28aa70c845b6454788722b1a29fc4731c5514a60e984968a3b06e455583151952151c17845038106268c017445b8ac227b2217c07f025d10360aa8c1e874f16142a94351929e2722184c1630612401a0ffc76508ce379a087cd5b02021694563815702aa043c080834d1f42130c92081ff005d0bfe58e8b608487090c565428f813a4df213aca5b0d8617340038a66849f387c50041db83662f620d7c223005d064685b8882830f1d0ca5840458fba2882021c769140a1dac3b28eb5030e280c88c89ff0dda01144f78191002e41a40218d1526761e144cc939b105a06dca3581af12cd06de4f79069288e44644ea8a23049e498a0c8c187140644643b689f70ed228144fc85e10ed601144f78347132624345188eb5208e16cc4f981910336275472781af830e280c3b281af0b062e547d441af8b061e1a0c8c9f90eda27dc0c38a0322321da450285e10ed601144f783471326243475a9047036e27ca022c187140644644ff876d13ee3ad43b48a05035e01144fc8877132624340c88769140a3ad43b689f7030e280c88c81af008a27e43a289d5021a28c40cd81b79d4a38720cdc9ff033627ea022c38d0eca01120cdc6110dda1e9c43b8993132a24cc49f876318e2256c9c9819b057e395455941af830e280c88c89ff0eda27dc75a8769140a30ec4628acb0f0a090c4fc8e1b10ee27d44c98549121a10ec0c8d04713e5061e78982750eda218c0c3852913fe48b43b286a723c606449ff89ee832314740db85030a5227fc0c386a709961db44fb89fb0dd63ad43b48a0519c2264c49f944313e64fa44cb892513222dbc3828611157a1dac3b280011812170c4ea934b0106271c017899f035e06440e281db0c9a077c22d828f02c607a45b2418786a206dc28e852913fe1da43b586ab0d52130c2658187005e3afc112850313de28149a580b713aa245c15487ef11a210ba0c3c51d0a5227fc0db83510d52132c35582751d6a27ec3088769140a1e843b689f7021a0bfc4f783a70d7e1b0441d840d02ea061c62085030106275467989170ec6077c45e828e8a0715442a685831dcd1036014822d1d8a18042d242ff8eca349c11580a527960bfa1a8c2750a5227fc3b48a050eda2af43598d7310c61a841d389ef01f60d421d3c769140a1db455e852913fe14743b58765238627c43f7842d122d09d628e852913fe06dc3818f1328a644fc99184c90d9a16a42d18a8b01f61d242a88deb0b06003483841b78a5227fc3b58275036e514c78941b78ed609d429489ff1e32147475289f30d021db44fb8eb50ed228143b28e91081a06dc42a83a70256020c21687550f0a1532206c9f9122a443c3758b3e836f147429489ff1e3210e4220876b04ea24643b68863036e246c28186aa836f1d9420681b7035a02942d0802f27964df21d3c6810dbe0e9a294c51d0f5e1db44fb8eb50ed228143908e7b1d4a12ec4f9451d8ed62e12281c76d13ee3ad43758769140a1dac75289f3157a338425689930eba219a23ac70117010f2e56889f6872327bc500878112d625a44988b49068e29f48da8a74868f1ea410443238bfa0c8c82e80ea86471ac427f860309ba00dc89d42ed8cfe2c3a0b6c02902d909160b4809b01b903463ff8007061e0df41628b69078603446be8169020e0d1c99882ee831b09c412240d186fa2bda066c393187621c4905407d8f42176202ac32300aa16144fa83910b7a01f45014055864601541e592f7019a03444fc8c17000e0c3c3bb807d1012063203ec30f181e01f461d40d186464bdc72740cd87960f4c0b58475140603344ff8e4d17361f02066c32307964bdc4fa8e1b06460f2c3bc8971128225ac498830f08ea280c1768193181e03340b4816b000e281428e850313fa490c4fd8bbb01a22ce2281c51d00aa2bec281451d80aa1ddc14f88010a07453455692091b1a45da23ac32307964bdc0f143cb9eca0e461c9942a864705e40f18179064627d20bcd0830b0a05e2191c3911406015416289ef21061d9415c853b227a28143d4877912d22d245f28feb064618fc5ed84670ce219dc90589ff1fc63d3c41188e707963fc4294930513f215fc69984cb25862ab486c43cb940a101c240875d08be27dc556857f1536032428e43238ef225a45a48feb12e225043d49083080e0ae4240877713fa0d848b1882311ce11d430883cb13f61a0c14f832288eb3fc4293852d08ba4c021e5c2c50c2205ec4fd439180aa26ea1b1c7f90f7505e604081788113059c9e58089025d0ce633f846d0afe11d219ac7ed194a4c64705423783720c3415886852176085c1078325257608dc97d801f019a2142192c68503720e4458542ff9d8a4df2079c3cb069a03cc61d40fd8456089407e80f3098200ba17dc9ef05be26441548a0285bf2af43e642cb8d62065c35542c3842a085c0e9921a852f2af46f0425d8cfa1c4412e84aa84cb0ea469f425d8ed6198c28186608033))) (q (q (ReplayFast.packedGroup 6 0x275456c8aa513ee2dbc21544178a2a2f7c4af8cde880316f44fa807d0802481c58440c1899643dc2a88deb082a218c060803c87f31b2c380833487bf06e47ce92110c76138c841938d086610e420b8087003e4edc2d487230ad50ed638c8e0a872316c458d437f821e01fc6b993e9280248b4017948b016d0aa618c8d92850743cc80b9476842316f44fa821105060fb455e4283855227bc2de89f505a2010c2d8854d0a9227e4413881518a5084650289f104222af415489ef0f420db416887af0a9a15242188ac7136a0ea44cf8e7f13ed08463d780430d261e5c4068a0505a201d41418ac700861a4c3cb880d1d4a45e41bf92fb160e2c3401e922d054e08a41c886930086486c7d382110e9e126425093f30a9d0e469cf86c50bb2370c2b8437f936a1532154ca050f420cac15489911bb90d06154834080932f34024400b8016440206ec15b01b90b3656d8bae82ff04a40b940ada1420c82054c83b12021f940469077153a3f2437a83b10ec605fc7db8545015a02a41ef42c79aea3f220aac5e70fb22a7204fc56d258a055404f42a3885218a214fc9f923f241bc297898d193e265c148828b124a2f3a144c0430b063482107c921123a24345a48d63133a41ba100cafd021e2b1c40a8aa083f315e430140eb84f203aa04fc09f1fe60dfa0facf5d07fd077616390fa819b10fc25940c3a0ee0f8203cc07903e9019637190691c724924032839302ba083c3688aad0dae1b6404180c3019a0c4c187929702d610bc07792bd0aa2036420b8201059a4b740a788630211030e04186950d66007c1448551088a105420b800d03f21534186859129860a7c1fc82150186077214fc12f0a963e146f493970ae90a260418b1305ea15442a6876521060bdc1fb841d082a164409783911f0a3542107c49d00c906b61878ac482bb492483486e325ae0b1471c86d1155a1b5c6ff808302920f9c80e914d1a71019692490690dc6083c0328383006205748fb8a7f147a29e453386ed0ba21f344ca895b221a4b5a0aec6e3041e01941c1877912e2256c0ae8969169225ac4988031249241a496b8c3b10e21acc08682a30f4e1c3c51d8a770a0229bc2d78bc3152a2c5420e841f033206842a8883b107e017c4098535057e2112018cc3b01f63e940188ade82bb279c3df86b302b9019610780651c72492483486e305120a7c0d68ef9198627820d6c6e320d238e49248065041e0a2414f8e170ef225ac4b48931173a2d241da89b114ee28545328b6722c60c0c2d985af0576399491181ad14dd0ed671c924920d2083c371806505120a7c1e9870f07690d9e30d87be853f385c00f87af14fe28f453c8a670ba2145437687cd0b6616bc4ca895b1896252c39886b310860a1c3df8949072a0fbc363861d0d2a44749ac4289841e019400f90690dc60f4c14f887118761efc08686b3051229fc51e89e914f229c450b86ed0c221ea4625895912aa24cc49f8b49272646d454c87cf08463992144c2470ef225c44ad828906ce05744f34289941228541448a1286cf1de44b5893112d22d244b8895b173a0aec1b38a3b136229dc5378feb22c60c0c1b08a952446211c211883a86cf0d9c18189a5051226ba1b3d18f1e9e3fac7f18847114e0d9c39687330dda145451c436786ce04521dace17146a298c53389e11356283c28a86ed192a0c0c8c78cbd12e225a45a685dd0bb6256c5a483b5108e252c39888a702290a7e71c924920d20a7c38f861b27091c3e21a820e8c370e541f983ef223910d6a378cc282bb276c77c8c4a826b05744644065a49241a4371818b13fe04d45438a4114fa297c3bc897112d223bc5f28cb1208e1074535855100fe2ab40328839290104d6371818b20d204d44f489db13ca3be44ef89b31e3504d6371818b014e41a409a84350dda186c51e8a3719861c7c14f8a348c371dac834861b14b629c4387871f053e299a3b5d24920d23844975829f0e3d186e37686e319063c6c1238a55070621c221ad24920d21b8c53c8a6d0da24b5c0d64135a0d20f4c21a8a7914724ba452b85150ef218644b4811b16922f942f4861b0dea213c09a8c910271186e3bc897112b624244a58e550c3510d683483d30dda184421a8a3d11f228cc3b4c779190624244b889690eb21ea44a08b4917ca2cac5db84c18faa09a40a088c8886b1bb492490690dc633b452d877912e225a44ad8b4918961acc96b824705bd06b683486e30da21c7c438869d06aa2d642208ea703263d140d684c10aa2017c05b8aaf15dd083e9248a04831715ec0c5857b0ac2492483492d70af61da44f7418b8ac2492483492d7270a0c6471c90690f7e15242a683f316b210d422084db016e1abc7a2818b031e083c3b387730d291da63b4875518763dec5ac4769a492245a3aac07f07d11d0e662877308da17cc0f94723872602143df471f8da218dc361c44110910c0677c906e828b0c040a243e986320fa2353c1dd1a521c14355414d88d6146c25a4145833e2d52070c145029a0382341c5db0bba1704a4d466186da175c5bc838e8ca734f45f591fe8647194c191464d8e4232243758a1d0a91187e3798a9c8c17200c8504609884a182a302cbc7002911be021831f1221106620c846e8c07010c5c74601923647122f6c7a106da058c2e185c1130a25fc4c488b1121a2d244928f8108a2) (ReplayFast.packedGroup 6 0x32244fc86eb0336198a0b7c5bd13ea1ebc021828911fa0c6c0e1413d8b7a27d409e8ea513e504f62de89f500a214744ea807d00f201d44fb8abd0cfa120400f813d140a05bc18d85fb0f5e010c2d889f90362080417d41b180861bac72e819b80922d4c431416f8a2a275403e899f13e22b040b1836d0c1e39fc48e89290b82170c1d985e9105a030a09ec25d00a101d6028807504ba281203ac7c300a219f4021813d13fe44644958a030b7a27d42bc807504ee3c4a09ec7c300a219f43908ad913ea16f4501813d16e627c209ec7c300a219f43908ad913ea010c09e89d51c36070496190a9219904f603c899f07a6014433e872115b227d470d810313de11fc11a41239446019e0818e1a80a306c44fe804300a20c6c4958123051227fc4fb89f300ce023e8348a0280cf16c425d856480a306c403c804300a2019c14488fd0d261c342c182f713aa023c0b78a02811f275475289f713fa44643fa8a05011e27e451885b30335023e88c8583157a01e410d854d0a92132402f88270d36169400880c503ce043c635886480cf01e44cf805113ee2af44f8816313fa27cc033911913fe14542b4813d0c1e1d64003891d26722812033c05113ee27f44f9845700f2007c4cf8abd13e2010c501807d0b6217042e189f9000e281425d89ff0d1e019c18a88b913f618446e5813b095a1e0c37c819312ee24cc48686270aba1b040478aba80cf27cc4fe8a03000e281425d89ff00fa01e44cf89f102c62754560836d00ce27ec0db88d3130a0e3c8958aa4836f22c4486943f0ec20be416c406786da39fc1d983b10c2204ec54e8977107a06840334051836201e402883ed036215e4501807900861c344ea816f89360842091c31b0362010c2bc812316d904f655e89f7146215a2091c68f0d12010c18d8cd9126a157a03cc0430246161c0db80790f2209344ea816f13e224d48a78807027a1a24800855e827b09344ea816f13e2048c8a79189036e09344ea816f13e2201c4ff804300f21e440918587126a280c0fc866f13f61ad476089f3229e281409e864d13ed04f6021914f0b0e4e9432e8473027a0c8c9d741f98086048c12689d502de27c40db880713fe453c50280790f22161c49a8a0313fa157c496804713e627bc25d81f913ed0936903812282df0f4c0db80790f22048c2c3816f0d121a3c144900113f627fc4f989fd0802280c3fa8051140a33b44fb416f87a606dc03c87910246161c021816f125a1a048a889ff13fa09343fa8a050dda2e644aa8b490a1a2fcc4fc424d87a6280c0e1c49b101905be8de89bb05a201e40db81230b0e010c4fd816f033e280c03e88c3049a1acc36086bf13fe1fec33a868d140a27f40e189f280f3048c2c3804300f21e720b7c9bb036e44644fd82d1237a0f4c4ff82950fea067c0b781230b0e010c0f8cac9274506de0918587008638f47458bf70f2e27c44dd89d5036e27cc3468ecf13fe27ec1268a03118a07c2126c07d049907c60918587036e27cc76489fd00863b3c4fd8bf713aa3a2c4dd8e3d13e227bc7189040836f048c0218e3d0b0e2fdc4ea8e8b13761e6c17b89f10f2e06dc501911913fe0a540f8866f13f6067c46287bb0f6e05bc7d3878a83e344642408e790d3106de091858700862fdc4ea8e8b137638f44f88797036e27f40f8868113fe0b3425d834113ee07e44f741f183e20b3624d8a0483e327ec091858700861e5c5fb89d51c7a27c474589bb00fa230c35f86c10d6606dc0cf89fd0f360bdc3e181c38cc2245c4fb89ef22f216c44fc80c908462adc81041b780fa048c2c3804317ee275474589bb1c7a27c43cb867513fe19bc12689fa8247010c4fa85bd140644644ff8123036e27ec166879b0b1216044f98abd13ee33544fe81c313ea16f450185ad13f207c46c842cd93ea005c4fa8e1b024627d42de881d13e6280c40189f10fea06dc4fd911913fe040c4f782cd140a1ea44fa851513ee4c1470a8c9f132a265c2dd85bf12b6249432189ca836f048c4fa85bd1406010c39789371c3506c64fa8017802e386a091c9f50246386a0b7c9f113aa27bc23f8cf317a1048e18f831703e2275203cc1b1024601e40db831f0086161c88c8b29140a27fc1bf816f0dd61bb44fe8665063b03ac355416f8086161c18b89d5063e26ec59489fb06fe27e40cf82f70f7e0d540b78799132622c484e8c7705c105be021858706aa44644ff831f13760c5c4ea819f1652281418e89f105ee25ec29b805f083a0b8484e88b311a6264c44a8f0b02de27ba1bfc5870ac106de18f831711d906c602185870f2e0c74003902b0a9a152403c880d036e3c5c36f8441036106de003831f062e27ec20b837f270901e62c3854d000e0c7c18e831705ee010c88c83c90ac20d5425380b722f233cc0db8079174e25720f8c007020646220b7c9f1223227fc14a89f90f86143402181df0f4e3f140f881c5002205bc33286eb0d0d105e88c8a031e26446450185bd13ea161c6718a050086244417b8e7313e20c5c4ea836d13e6105c4dd819f092a1afc36086b30c3a01f420f89fd0cc2245c4fb89ef157245e49168423156e244a211c229044a515a20fcf7901d62eb220bc68f08dd100630e87af0e42100424d855e880327cc35a872113e216f44fa804300fa1ebc2d889f9000e2034200899f02c6105c4dd80910cfa)) (q (ReplayFast.packedGroup 6 0x27dc55e8ca0802f27d400b804980a226ec03c899f0092016c4f8806713e6023c4ff80910cde27ec03a89f50b7a040c5014075812219bc4fd806713e601444dd808f13fe016c4f8804900ea01e44cf80430af22c345ef912d11ae172c13f92511a7e11cc9d2847e8123012404a89f50af2027c03389f300a226ec04789ff00b627c403c899f00862f7c04888d7140649444a18b2908fd025604f808f13fe01444dd8079133e019c4f9801300b627c4024855500ea04c42de8a030e8a27bc054886911aa0254493825110c102a603389f3011e27fc28a8079133e016c4f8805113760a54009804312b62254477848718922f8c245862313f5027e04789ff00a226ec03c899f00ce27cc009805b114227c4024804313aa0c845b689f500d2079c4818869090e27ea047c05b0092014403c8043223219d450185bd055e154c4fa406780b6012402880790cf631b419082af00f2016c028867b009231b447a832080b7012403c805b0cf633dc2be405b80ea012402889bb00f2267c4f98013011e200c3fe8807140627fc2de851513ea15e404f89d500b64a9c245405b91d6016c033408f8092023c88c867514063a840f1408f80920144021808f13f619bc5788ea116d6110a047c049011e027c4fa85bd0c16280a047c07500a226ec03c89d50a8227fc047898f00cf27bc0878f128093014406087210092019c0488a030fea02aa033c04900ea0f1c3fe904c8093030439080491406019c07c808f0151019e55e906913ea019c4f88a0500a226ec03c899f13de11fc9728dda81f301245018a0501822af402889bb00f2267c07c874513de1ea408b897913e211fc9728ddc822f1c84028807920d2155a07cca0301821c84028807901f2023c2ab40f992ca15cc5294049940a03043908abd13ee01d402880430b7a02444fa804913f61ad407c89f30cf62594529831107de0f9c32988cc81f304c402889bb00f2267c64485b10de61bd44fc8987108e043c79f89ee809316f44fa80c10e4202443d78a0513ee01d401b8051137601e44cf80430cde3a944f9851501f20c4439c90bb085a17fc0ec82c5009232cc2d086eb053d03e602880c10e4216f44fa8ea50cde024403a80370086245c47089ef1d2607641e08441247e34f2060c07500a227fc15780c1122e27bc08789f913fe4464066c5b11405030603a805100f2010c3fd89390e0e497c1904075819a045c0668051008601d433d896514a60c441f783e70ffa2754329918880eb01d406689f30182023c02889bb00f215044ea89ff01f227ec4c789ef133e004c0218515116a23c47568489083a11342d889f9128e4e8a07cc075019a27cc060808f13aa27fc02889bb00f2267c009866f0a2a03e42bc8af111220f44226848911d600044f78ac715f903e603a89ff13e60304066851500f2267c337808f00fa01444dd854113aa004c0218abd11c20714749841d0872122c6f988eb11e623bc2738b6f1132248c79b81ef05163b4a060c0cd011e010c03c85b113f232d457e8dcb2106132c3f180c0813f010c188805100f215e478a89ad013d033603a89ff00a226ec4f8829500f200744cf80430122280c07c89f5019a19ec39e89650b062ca44fb8321140a1d144f7847f13a23852066c0f913ea01d44ff8051137603344fd89f100f2267c02189f30aae44b42bc85cb1ec615c207cc0cd13f601d40488a0313e227fc02889bb00f2267c07c89f30aae040e30483a5140903e6021867b0a7a00ec38a82731a860e145f8813f050a482435886ab08ce09bc6658196819b01d4054c66f00a2024407c8a028123014403c88a113e227fc00e89bb133e010c2de89f5012219bc06689f30026145444b86eb17d22e62048c5bd13ea1ebc4ff89fb0802126c4068a5280eb014403c8043223219d45808a030b7a27d47bc8eab01d60abc048832116da259455e89f713e601240f280748123010c33a8f7901d63aac66b82390af2012457f4075a23201444dd80790a822754501807d133e27c41908aa5127217b4502405180f2267c021805100ea27dc04889ff22320abc4958a0313aa16c44fc80070152043c33e804303823aac9d184151541024603c899f00ea27dc028867d00861c8409e8a0316e6048c4f98091051223f438685830fea275405482ed00722fac4e981fd0cd102a650289f113de11fc3d49348812301e44cf8051027a280c5b989f102c601d44fb8abd0cfa010c4fa93050206275404887450fea27bc23f8a050f5238543f28993132a265c4cc890d124a20b477981e90b7e341470d907707ba51ac1ac8227015227ea081c9f500a204f45018b7313e201d44fb8079133e386c081829313dd048e03c899f00a204f45018b7313e2058c03a8abd0cfa010c24085150c1e24a4416816f13ea16345558b29024505be03a8abd00f2267c4fb851500a204f45018b7313e2058c3078929105a05bc28e819b0fea2814511820f006327e41218030833704f45018e7902df014433e804300ea1204294813d140627ec0b78091118a159c3db416f80a201d455e8079133e27dc28a813d14062dcc4f881630c1e24745a48921121a247c02187f5140a17a470a845113de1d149d189d502de27e451890350f4e40cc5d083b1153d05be01887b5094d04f6390807513ee014433e8043027a27ec35a816f13e610048468a050b62) (ReplayFast.packedGroup 6 0xfec402818c8207191c325861708b903fe21286110ef2145487a8a9512e2067c0d088ef09161fc437340fd8e761aa207cc513022101060208816819b1df44b58b9d16de24140cf883b08f23f2495c40c9a17a110431e82eb0aa101e63a9807881871d4c9e740c1810e407205acac9016d02b629988da815708a411280fd007a12fc26381a48153138426c409f96ee4f3a04acf4f108e03fa048c61115d61faa031c77d12d21e845c185c5157501362368574803b19c45df801d0cb23ec402693cb22f901363388bbf0d9210fc34b86a1003a19c421f863b08ce01340fb8666803b19c45df86c90ce210fc00e947f0e71013621f8671177e018c34b84f528a900763388f1d0b0a007421f86310c7628fc74a891b001a06243388f1d0b0610fc5df804d0122199c23584dc81231c4c3b394550cb612c2047c30d07bd01e62a4854d08764f8203ac3b91192232c320887f0e7d019e15886ff106e05240ff80ee809700d41de4049929620f2021c017140201244dd80430b0a15ec55e882f000f27cc00389f9009624842d789590936280c92489f1146227dc822935b089a1dbc38893750cc619e44ff887d00ba2b5435987bf1fc21aaa025c01717fe2802021c049002e267c03389fd008627cc2c88771002e28044dd800713f2012c4fd917300ea01e44ff85150b62280c92489f124ae058c941878080b345cc3b887f30d560d1435586a9278e063c88d843900b215d203cc771000e1c04342896d0d920cd421c89150ffe4e8c2fc85f680eb27ec4dd85cb00ea27fc38086850d921fcc35586391d860d148314075800e27e44fd80752492033203ac5d30b9e005c50089f124ae058c3c08975105a16c42d985af140641dc839887080971dc400b8a01000e27e4308804b0ece0ae42cc85971fe1012e00b8a010ef225cc492800713f201d402589fe80eb001c4fc8bd50b62058c1058a028087019c4fe8049137615dc55e800713ee267c4fc80171402010c4b5897112d225cc4ba893112822f94492882d206641142f18b210b66023422c80cd249227c492b816303d201d44fd80790f7e23641aa80c313fd01e630886b30d962c544ff8c33215d01d61c887b880cf267c02489bb000e27e400b8a010ede1c4403387e70cfe27dc3318665089a119c0e99045110225cc64a938313a9019e4cf800713f2005c50089f30b222ecc03389ff0a2a1de44b98975124a20b42d885af140649244f8925702c6183c2d985cb0b9e174c69f9077198d019e00389f90fee0332030c63d03262cdc577405b8a8e150a028c611177209ac8674049809227ec028870103be1b2435580eb00b627f465589f3000e01844fb8a31157a309c4408973008501860288007009627e202dc76f23c1014602489fb000e27e41c8800713f201244fd89ff00a227cc00b8a0103be145402d87710af6267c6fe80130efe25c44778ead0912107422686370c7a1a740c987110cd60714597405b802e28040ef8abd105e001c51889f713f241149ad844d0ede1c4418e866a80a3005c50081df0b0a10fc2bb899f1bfa27dc55e878112e225a44b9889517ca24942f19033208a16cc04683911cda18f44fe81931642116474e81eb03da0a2c14880af1c4d01260ef800713f2005c500804913fe12ac92489f115221dec4b5897112d225cc4ba8931173a256c5f28925105a01442c28577133e0ca44fb8abd124e058c92885e30b660d54307835b187627bc3df802b0d660eec62e89d504da0da47014051802e280402489ff03be12ac9248a9113e21dec4b48be512e6187400389f913e61a7c02889fd208e27dc5ef857b133d0146003876f0e2236a407582ca8093001c4fc8049009703343b887f707f101260ef800713f2005c50080490b0a37f43bd896b173a0334371928f0fee23144f889d512c227ba024c007146227dc0ef89f9157a010c4b48be5208a4d6c226905f01d611d40664043a5a2005e0248a05000e27e40668049140a014400b807900861fd403085830f3641a4056404980b6005c0258a03223227fc02485790b06045a024c04b14061f0c028804300921e241bd9384809301240258a03223227fc3e1806713f214344cc882d132a256c4fe86ed00a226ec03c899f13e23174288892680cf01244fe804b140644644ff86ed00b627ec00b8051137601e4021906913e2019c2c185490876061c4ea83211f2e1e7435980c880cf012c5018061a23227fc02d8017009201e41f681168097016c00b804913fa1ebc73d89fb00fa01444dd8079133e010c02589f30b061a3411c879d13e20c8426a853100c232d44f740618d063c9a025c05b002e01244fe89fb00fa01444dd8079133e120452380130c22115c2ea84ad1f7604ec37c892f10ca23a47948c4304ce012c20e89931e762ed4423813902822cdc05a405b802e01244fe8051137601e44cf805b140601845028ea513e6019c4fb8457157a12ec4ff8fbb11d23d2413340678092005c03c827c80c312ac02dc017009227f403c8051003a26ec4cf911913fe01844f9805b000e27e412c8a4680c3446427b405ba23227fc02489fd140a1bb402889bb002e01e44cf89f300261454033805b07da1d7403089f680cf44644ff89f30a2a01e44cf80511376004c02489fd140a1bb43ab84e9040a115c4fb405b80f227cc88c89ff140a005c02489fd07da))))) (q (q (q (ReplayFast.packedGroup 6 0x37c14b83310abe0b2c1028aaf049e006c00b82f70afe25bc07183d52286002a1eac205030a2abc0c5801686630a5c1658205155e093c00d801705ee1a2c039854b014615fc4b791872531028e127868b040a06144ff80df140a27f43768aaf003627dc55e81ef19064c14051875718b232fa14bc205155e093c19c8abd13ee005c3bc896917ca0cc422682970aba16145a74331840a2abc12783390cfe061400d82f70662161486a803913a50cc606f8205155e093c19c8185140a1de44b48be513ee19fc00d82f713ea4c1405183d51de50b2e1028185155e037c502824f0036005c17b836b13ea0b2c3bc896917ca0cc433f833913ee4c1414b80a31de611341eac4b1011610746688d448663037c1028aaf002e093c1b5818513fe28144fd877912e624944b48b4912e225044ad896b1262043400d89d506060f4c17b89fd0a1a1bb49c98bbb176e3954226833113ee2af448487d5028209a408843318afe038c6a583e3074246c425742cb840a2abc00b824f06d627d42de8871140507ee1dd86a8830b0814557824f030a07bc00b81fb0db650aa0fdc1ef05960f54402942a830b005c1278205155e0b2c17b869103f6006c1588217030a351c59e86aa859707ec34882b105020cc4384802085531a44158803b0a362cb419842798bf6100a06fc4ab2492005a06ec8050562421c3708b9b16b20aa206cc0fb07c5028e5578017014605a412780390a46006c8d880d902a212844fa40d993ea2abc2aa80d9257a129a06cc9f505ee12b406c40a3a36227d44ff8aaf05ee155425280df09f2028c16589f30b5a156c18f8a051a96175c06e86188147037c27c89f50a1646c4252824f155e006c0518bff1241028e4fa82f70b5a156c50285d70c1e056c051831e81bf27d48d884a5049e2abc00b82f70aaa1484291803d018a00b400d82a504f2447425480df095b352c253c5ad063d09e600b824f007a0a945578523003651548d882f70d16085414082790d5912962aa92bd094316b41f1449d8a5e1e9c83787d9164a117c7818b22892b0f441ef448d88e6106a243c5cb07bd02ce6558685056202cc31b447d85de0bcc0dc82ae88eb1dcc8ff42a78ce61c2c0ea82a70cce1d3c193863688df10e431b44658ce635fa22ec3d126f911661de83a50079110e19093c307c510b62c28b9488470e241629144881b03ac82f41778b5e10320afc78112e624945ea815f0a2a2b3c2ad85af12ea20b44b48be512e2256c3e1904508a601740bb895304da1c920f2c51517aa0794567815f084510ae3b8842a8397117447188e7102e072c411442b9ef615dc8bc8acb17ea01e2211c84704f6312220fc59717a9106631b863d0d16246a20bc52f18bd0a3628a872b0e620a3422a81e50ba6135c206c5b320ed0a3628a8731051a252c7cd848909062ef48098bd50ba6173c2d98aba83cb145430785af03c9100e2f8803c853b473401e41e1951e081208ac1150539008e01181e0823b0af408e440188e6106216fc7a905bd0d263b8834882f315dc0bc41ffa28e07fa1ffc76515190fe63b992808013165400441078b2a041a084c59502110fbe2ca84cc87db16542fe43e38b5227e21efc5a513f10f76a0489f887a34e744fc43c99d8a27e21e3c4c513f103d607a89f881f703ec4fc4101820227e21dec5f313f10eee26489f8874b17bc4fc4391897a27e21c7c4cb13f10e1626189f886d31dcc006847323fd05563d38154862b00ec1f141e7a1060c520bcc17903cd019e348806685fb1d0c74b427385fa0da2063c0c704e50dfe747820485331a1414c437b8f4e179a039c68b00e5008633f802086d716143aa414d8cee05321adc70916090d663b8847c868b136c25243418d165092055c22b015504ae36a812a866b1dcc551432984222812193c41509190a7e70f829e86471de430c896b12d225cc2e185c116de2d244928f370fb204e45d143218b4627e2024c51502ca21e443d8835002a480c245884f09a61bc4024431f8b5627e218ec7a90fa10c6e041821a862f2e449be41fda20207f218ac02f00ee2c4c7b681be802f005c9e0424f802e093a13ac01704e90c4600b945085f7005c91942f9802e4b5a175c01718410b2e00b858a855f005c194429f802e273a149c01714550a4600b880e8517005c2c74289802e0c9a142c01714fd09f600b880884ef005c4054273802e2a12135c0171479099e00b859084bb005c52d4259802e164a128c01713d1093600b87748487005c34e4241802e1a5211cc01714e108d600b869e844f19143ec8846843715342a8857720e108469b384aa841f005c92c8a00841727cc4fe904713ed081600b8a008403107489941ff8d5602ac35441fd80e24df20fcc0171022413203ec07d140507d6865803c83df161478e41ed83ea100a0f4c7ab0f5215920f3d0831a6611942068b1e83cb058456b41c5a75e103496241c3a17a0eea0e0c15f07660f6a05ac0b50a9906de17e8fd683631d6c1b58d66834b1d643ab85bf0b7630a421290f5048250dc0cf8ea31cc620cc28a949683371b243558cab0d52473c95740ad9f560afc05641978b8607a441d4189875e2d5c8428ede830f4404606416f8eba18845fc413f8c2a08fc0d1413d81024cfa09dc4d30851048e3df83552565045e15f881a8067177401987cc8223380c45f410f87fe) (q (ReplayFast.packedGroup 6 0x2d2406f8a050222280c3688137063a0be44f7413780e6005c1e989d5040a0c0c00589f30092037c502811114061de44b48b4916ce172c08dc87106420e145ac4111840a1de44b48b4912e624944b58b6f0f42025c2e18f371b5e177437a85c11745038607d83de817f3004102404980e602fc00589f3040a2754181824f03be005c1e987790a2a25c44b4897312b623bc5a4892501c22f5408d813702ca012443d89fd106a19cc00a848b0da2435a070c3a907a6172c55e80e3140a1dc411840bf801627cc10289d50606093c0ef801707a601f450187790a2a25c44b4895b1692025c07182cc812f08142d883230ac901ce102809713fe02fc5028073001627cc4fd89d50606093c0ef801705ee1de44b5897112d22dbc4ad8b4901fe038403e8a030fa21ad42e08be10b861774275883a81ff0ea407f40e18f5e081400589f3012e27fc4ea877912d22d244b888ef12d624c428a80bf140a01cc4fd8303155e093c0ef80171782038455e85dd031627d421281a509161f3c00a86f5178d0386102877912d22d245b387af12e624944b888ef12d624c45ea92d9063a056c0d289ef13ea038461d40ff8ef225cc4928969169225c44ad851507a6038c5ea815b023604dc1fd828710a61cc435c86b70dea0442071c5dd0bb61f243e5873112962dd468c8114817f01cc00b849b06c6280a04bc329040a2abc17b8073002e093c15889d50ef225ac81b8a03000227bc2d880bf07f60f040f1922d012e038607d842e817f005c1028aaf05ee01cc12782b1206e280c2d8816902d648b404bcd7313f6081400589f3155e0bdc0398017049e0ac43bc896b13aa40dc501800113de25cc492896916920c0c5b785c307a601f42e08be1107a21e439f86411076231c4b88941012e183c96c87d90a160ee43a781410cf227f468589f70d560894114802f08b2028e1c28320812f172c2ee83210fd629a44fe407380e627fc05f86e3002d01ce0398355001627cc10289fb13aa0c0c12781df002e1c84120863f0ef214544b5897112d22dbc4778b4901460e0c67989ef03d2025c2aa9093140a3f8c7f58f4f108e212c41888e5002a122c24489c308c1025e4f781e9040a002c4f989d50ef225cc492896917ca2d244b588c10606005c1e989f7157a2f5443e8097140a156c29790452066217c226859f0972074204bcfe31fd60ada039c355040a27ec04b80e113fe01cc4fe800b13e608144ea801701fe01944fa40e193f6025c4fe8611001627cc1028aaf002e0f4c12782f70e420ac405f8e4d01ba2d641ca850b09be357488e86eb002213a422b89f71d3227d4212848b11d623a44988b19162e350432340bf940601f41aa820513aa005c3bc896b16de00043d989ef0b621acc91f838507c604041a1922d0d59025e04b89fb017e0384127801705620d5400582050ef225ac5b780e30a3e2d64359807d07c9038e1278017056220da070c00b13e608140088aaf13fe1de428a897111de038205fc00b13e608140088aaf0ef225ac4b888ef017e27fc28a80e18916107421289f50aa2034c2a440bf802e0fcc4ea8805140600044f78837247d028e03e8c871405025e1aa89fb049e005c17b85fb05860a1c15882ab13fe025c1cb80bf03a6084c6a3820513fe002c05189f2817f005c4fd8355040a27fc04b8383072e002c4f9822d01471de428a897112b61cc43759208812f0814039c07d14061ad47ed400b840a2abc127801705ee006c005807313fa19fc04b829707e20b0a04bc205155e093c03989fd0cfe002c00b8341003a50ac02bc39700ad01ce0058205030a27fc55780df140a005c376809713f607bc4fa8779198625a45a4807305be16f44f78383140501ce557824f0036005c17b857f014601cc09683e88147026c0b48c4d01c20ef40ac40978c7e1204102861d0c22157c5ac838319e627bc3d4803b13ea3dec55e8c8280771bb43bc8b471fe2320c4b8852b0a4e14b427785dd1282072a005c205030a27fc55780df140a093c00d8017001605a40b580a3067215fc4fe86ed00e627ec2af8611007602fc20e8b47089a025c25740bf830a037c1028aaf049e028c19c89ff002e002c0b4816b13fa281437680730abe02fc0c589f4817f0814557824f01460ce44fe818513fe005c005816902d6037c50286ed00e627ec30889d521e22a542df82d5033209ec65d8bf8807706141028aaf049e028c005857f003611a401d84af236213e42b780bf202a27d42d683208077061406f8205155e093c051833913fe005c005816902d627f450286ed00e6157c0c58017040a2abc005816b01be2814051824f067227f40c289ff02d21bb4039803b005e08bc27389fb0c22155424089f508923a8c2038963168d00ee234803b155e15fc127801b0a32373425789f5074216b422c832080e72abc2bf824f0036005c17b868b00e63df48c3844d007a0a9410a8f310ef1028e00b8205155e002c0b58169049e006c17b80e306821a2c039802f04f2028a071c205155e2af44fb8017001605ac0b4815b030a27fc06f8a05049e006c1e982f713f61de44b8896912e625045a489250c1e142c28780e313fa19fc2fd803d08d630ec25a85852855038e102863f0dda2edc1a384c11211002e102818513fe037c502801707a60a5c4fe86ed066227ec308800b13ee2af43b4400b830a) (ReplayFast.packedGroup 6 0x3cc149825104ba08e44f7827505760d5c1d78edf21ba264465182aa81e7034c05b8009002e1df44b48b4908fe2d9a06ac45117422a7a069c0b700ba002477d86cb0f7e0cdc1ce8cf50492094c07985510a92099c06980d515861cd410b9384816f017400486cb0f7e2b2c1c68205050a0fb450280170efa25a45a482850f4e2d9c0b883a90dd623dc1e28ac7016e15342a882671dce137c75c80f704520d0c23d937d0a120a7205bc8f7016e099c0bf882722623dbc2a481591dce137c75c80f7045211ec9d54285870a0f8c12ac255020248b2135c679025b074c333405d87320a4450287bb0f6e1acc556810d066e04b409387a70aa23b9c2d3839b052609ac142825d13de0ebc76f8471132a265c4ad89250b5e01721cdca0508fe4b621ccc29111890e2e4ef85e108b50cde09681270663154477383e286031a8c11493aa85e727b418089de85d3236c164c7ab13dd082e1aa8dfa83c310b42b0923a82a300244ea40f39dce1aba05fceed064101e62a68029904e00a4096838b22d601e2014cc3b0dd200a403c400d904e4caa004c9f1040a02fc0068fa900120784079928f252e1e044b489ff13ee2f942ad85cd13e6411c0af40f3801a3ea41028389017e11fc850829101e61b5c1c2832107c6054491686a882e70ee42a640c395060ebc50a409f8f0225a45f285e51482297c22985df1ac100260068fa906aa081405f80c30ab64a3c0048f7b13e2267c4ff932502c625a44b9897517ca249441683e113ee14bc2f18d0502ed002600680c31f520bcc10280bf001a3ea4061878112d22f9436b90a1073605cc2ad83990712099c04f82e900120b2490486a91dd23d4c82f820a85e71dc46e58043013d030e0068389040a030c502847f264a25a45a48b6681e703cc3be40c3a1420a440068fa9071211fc1aa8205017e0e1419083e30b960544072839704321df44ba882d01860cc419b879507b5030e5178309136d00de3b98dca801b00dc7b283c1006e003402180c283a30a4485041bf968618b20b8c5d10f99042608482910f7504265cd87be81e725a45a48b67140900de1e08037252e0c4443887bf0d661b2c10280bf07824a5c3c0896b126225a45f2855b083a03cc08491b51472289c53b8a570b9a057a084ca3714aa411c53640f390e21efc83884151dce06fc0e840378ab630ec041887105e603cc1828551082a45cc1d09269006e05c4084812e87831efc85086cb0521078604081e085e71efc61d907128fd003600690831876020c17982ef03560aba1dcc38508850e9e078871107990e867c28655183d03ce1c482c5179603cc61d86d90dae070c0b88083055e04bc9bc81ab001e1d242a891730862099a0dfc76f252e020494782c5084604f43a39125046a125c0df4397a45a487a182c2670a99078621d83a6817f081405f820f03c24a5c55e8f650ef225a45028be5000d02fe107929705ee0c141c882f7041e0c1494b829304ba27bc05f8e1487231f0c1b1c47f157a0cc43bc896913ee27bc5a48e148663281c3d492d8860b0e2485241e183c22a4414943038c221bbc59d42eb8286441a16ac7a70ba232f2165cc9d08824bfa028c5d300a10b0e017854d025a1efa12bc02d005630ec5568383042504965b38257024a2d641c182470fa2172c051421b88621a5a0ebc7bf18761b5c07d80d909fe0e3c71183f4824b04943e8824705962d9c3df82c318761b5c07d80d9071e0fd2092cb670b960c841ef8125187621c4a5e41258f7e0f7c1908c3b10e21b641dd838f0d4203d407d812507921d2401e82470aa2086c24784a3263a075c33342cb96ce0f7c3e8824701f630ea161c3a916ce095c2e587d1048e0e0c71184ff01b230ea12bc7c30522095c2e587d1118a091a12bc7b70f76095c1908d0d07bd053e1d487c30586091c3e885cb06420f7c0a793370aa2136c4248ee685870be471183bf1b2e0f9c16182670a9a1d440e1882707be13fc1f142c388b20c841ef8391078e03ec0e184950dca45ac10d42b787760c82155c2eb0d550aa67a2844305e90a961c286ae852f06e45d4830484f32eac177425b86fa06148278e23007a04045c3425581f608bc6f883d0846329a4354422f871e1aa2112c38516a1084e0c2838523ea0f8c1908151164d07ee1dd8e228397413c8a386a907760e3c1c28e23007a48fc6b241a58dea187a0c2c71303f500860108039055105ae3548d25070a00ba0b2c46f19fa125209fc625027e18b209bc01b0d22447412a821680e305ac07d86e9025e01c406fc38f07c501d628a80490ef2214c37a896b0b8617045b7881904761eca039c0f507bd01263bc8b411895002e02489ff0652002c06f824f00e601244ff8685002e0ac403a86eb01f903768e786a880eb081406e8a03049e01cc02489ff002e2abc17b8075026e0ea40b24075840a0374501807502cb30046d74075840a2abc00b8169001627cc06e8a0300fa275418183d302ca00f412d877912d625a44b98001169224942e180750bba1f320b2c0df040a01244ff8cc30e0607ea09bc07d05620fec09b8c81040904de1028a0313aa2af43bc896b000227bc0f1923f08823a6206fc04913fe1b2403940dd849e01cc02489ff0d0a005c158800b040a2abc1e98e4d0db603746c78e90809301cc00589f3040a2754181801707a61c84024877912d2))) (q (ReplayFast.packedGroup 6 0x10640c986ab0ef61bac55f896b12e225d40988b9d12b622544168c2d142628544de829518ba3e6c0f5850f0392012c08c400780c2002403f89d5002e000c36880d300be1dec4b58969173a2f94045800722e600a41ab8543087211040218349060e0ff2014d1730ef625cc492897111de256c368855b1426282414686eb0d561aa402c818f2236172c5ea8163024600a44d040078ef625ac5ce8975105a25a45f288bb0422156c07483570f5630b402980071bf6064c7788ea7048610740ef8051147228cc2e6852f208a35d49dd88da80a31dec4ba882d12e223bc2ad851500a2122c2418a5708aa017430240e9921e284a045c9d50ab60ae415d9173142628248238f8280bf000c368807f00c200244ea80170ede33cc02f835701ce36047338b5b173a22ec2a184410115039e38886ab01e21dbc1d38f530ce6103202fc009002e01fc03080d319e6000c3688a090ef2014402f8a0c81af13f495140d380fe08444ff408b8ab61eac38880f10d560fbc10c84ff04ca0cca02fc975105a25ac5ce800300c200244ea80170f7e0d5416c82db0326017c31c897b0ce606a414a89bc80a301442ad4061800600244ea80170da21efc1aa8acb0882018203fc08b01a6281c517800913b2005c3be896b173a011c15d800300fe1b6c34287bf06aa035a045c00300fe1b6c65580d302a2000c03f8009011603cc50d93510d0a1de44b58b9d152630b206bca9305b1022e0698151000601fc00480170efa25ac0458b9d14364d4461686851525022e004808b02a2034c001807f0db61efc1aa80d71a0625d441680e7077a116491686ab04420b0c2bd8a2281cf340c1aa83df0642049c88d91b70ade15ec14c847f122e0c244d040d7802e1df44b5897112d225d45ce88bb12822d245f2882d01da070476f8a13141228346a98d0b08ae309c7a184510eba14cc37b864919ce407c54f40d3940a0024001801700fe02d43be896916921b6c3d385d10fa21f341d486eb0f7e39043558d2515960e3419f8df51af21a1430040ad857a045a045c009002e000c03f8da703260544056808b01ae005c0698a1a815b000c36d8f712475022e33686db08de369c7b8801d0f7e2bd4129812705862eb437f83df23163ba4333407f80060a4473c405d82c605dc1f040538f5603a49a9400787563d5a001c20513f627c4003800919e6014c00b800313aa156c3bd896b173a22ec0db94b700fe1d6402e407f85d2156a029c9fb13e20024003800300a6156c3ac8cf3002e27543bd896b173a22ec0db805d93de0d5c61681990a6a227c2ce882880a7002400380030ede399c679801713aa27c42ad805d007e0b24029405d95aa1c442ad818f26164824358802b09fa0fba029c77d12d6236c3098ba1173a06dc45d855b103e228c4f78357105216bc07340518b9a0172014c57b0ee2061c65683b5152d001e1028003000e10ac4fd89f1000e000c014857b0ee207c2014c003246a002400b8029000e27cc3bd896b12e624944b8894111de256c3b8855b13fe010c4fe899f04fe0a34181816317be113437881e5083e16641d680508053001c001923515aa1c445638ae708e60cd41fc823503aa382c1ac857b199d001e0018009000e010c2a681e10051001e10280090006005c55e800700a501762ad841702bd014e4fb877b12d22f942ad852f26b5001e0018ae90012005c55e877b12d22f944fb876f0ab64114226905f22f2001c0ec4003940a0814004801716ae01fc00185d11fa9000e02e80030aee002400b807f0a9a017c029875b048e1ea436589d704161efa029c0530012005c03f8b570b963772029c05d00062cd421885770a9a01fc7bd800907be039499b8053151603d4111810919e611fc90483550dd627bc3d48eaf1a29000e004801700fe0174240877d12d625a45a48be501161e9c1c58b6702e24efc1368003140e288415d83b7208a14bc78188db109618444728412800709b43e587a711823b7c1bd8a0d208a14bc7818ba1000602b424e408b8012005c3be8973124a25a45f28b4912d622ec5ce807f00ba14ec3d780ed08b605543ac875b048e1ea43658a0d140e28443df8559036206dc1aa808b0b92341c16d815b02c646fc02f81051341055600480170efa25ac03f8969169222ec0768ddc81ef0e3c10d40eda8361ea42e589b3008a506c1ef83af23c901fe502820500ba03b42bb800900fe01e2076c0f70169000e001840f01d903de00480170efa25a45a48b670f4e05c41368be512d627544fd89f70a5e358c1758ba1170600d44a888c505221c8437d80ad8c2202b203fc585085a1534565807f021102d646282910d961efc1428aca80bb2814102805d016a03ce004801701a717443d38e70816f3b9c221405d840a002405a805d001a172c005847f19e60ef43bc896925b22d24123845b245a1b2c11787bf0fc2048a05aca05040a231414886cb016e1e9c02e8009002e034c2bd85d1197a1bac8a380b481a7002400b88c505221b2c05b87a70efa25a45a480d30f9a390437587bf1596133c1e2803f002e27544fd89f3133e1df44ba882d12e624944b48b4913e216cc3d381630c82089c0aa883b1dea06848958c5081a7174405bc05d001200341de8459118a08a414883970d960e1491d400d817e0f7c190857b0019017650280d3016e017400487a70d96) (q (ReplayFast.packedGroup 6 0x239455e800b0efa25a45f28b4912d623fc4fa89d5133e27dc9828b7b0812117a028c00d0112017406a80690b9627d402689ff00a203941ef4051801633cc07085db0bba1df44b48b4912d63d3c4ea8035114603a44fd805113f903a63d488bb173a1f2c37682d7067629b41af833d043903865088a1513ae284c3768050809b278c3b9804d05da3e1404e838f063d01a6044800b0efa25a45a4805d06f201a206accf300161df44b48b4909021e9c2e8806901aa27fa034c2090f9a1bac0344089801a27d42d68030810b0adc1ef8101007901a633f8bb080bb1de44b48b4900d2017404289ff13de0b7c376808725d20d1a042c08500ba000c0348393001a1de44b48b4912d624c412c80870f7e022435985cb04120d1c3ab8a11141630a450440878e46000a042c00300d21de44b48b490f4e03a202ec00300d20c34006877912d22d2400f82c500ba303c0438bc515520ea41f580e1010a2d9c12d40e184824bec10a4069801a1de44b5893111fe007c03486b301c2090407640f38f520b7c1a387cb263903b600183671c71038600687791c9e25ac47f893100d21acc00187bf0173095c5ac406980d227d205bc38f0802106a050cf85063d01a64fd89d5133e27cc0348fbe81130c841ef911b2741003605b80a1001a0384005877d12d22d240768abd01c2002c3be8969169203b44ff8be5048e000c10487cd0fb21f447f1867f04ae1bac5ac8c3b01ee02243b2899f13ee03cc0ba81d3025a352422680b9153d03ce1e493cb07be378c9be40898cfe32dc04482ec81db091c2bb80ab0a9a08244138486816f028405b8c0101d90386001839301c21c8c61d824d0106372c9c184310aa103b6001824701d305c45b387cb0e460822070c0031ef605243b28178816f0284123800d0902002c67989ff016e03563be896917ca2d240b88b670dda1f2c4fd89f70a5e12743098ff0816f0284005877d12d22d24123800d0156174410440ab8cfe0bf2050c00302ba000c1c180a103ae038461d40a180161df44b9892512d22d244b8894112d62e7449880030706003424087a700f205c45b386eb04da0ea43e587bf18761acc08680a1049a0bcc3b389fd05721bb45e98611236a2bac91189b109a6145a050c003070623dc61d809f1fde0d34055821b001d027e3b28ac708ce30aa03cc57700f1003600180650182002c3be89691692027c3b987670572028473389ff01aa053c0018065001a02dc1de918b08b249f482e8fde81ab002c3be8969169225ac5ce85e513f627bc4ea899f0b5e30bc0928e6503420d7c17f40a18006030404f832b00161df44b48b4907a602843d389ff0bca267c4f981250ba218643ec813481a73bd431240a180060e0c0eb800c813f002c3be896917ca2d244b582670142091c4ff80b7001605c45b3809f04da1f2c4fd89d5133e27cc4fb852f01aa40ca05bc549016e1532050c26700060e0c06987a702e22d9c1f686eb07521bf43df87490a92153461d875120e20d3c77381290a4a105405081590601034e001838303ae02fa060c0030e46019205ac30b053d014e001839322b9001e52c85e11496014c9078ad11ece09b427881411845000e00380030ab5028e55a816f05b901761c486e903560302020c3ff0ecd001e00380038006393a003c205000601743658007016a01044f789170d0a33f487186370866224c14c83c907be172c502801716ae376a045c181054e418a03fc6ff01a5010636590a102f601046e84007840a281405180e9000e11fc4f8801706f21df44b48b4912d622ec5ce92db0c8a2e2c4fe86f9153a27bc44e805913a9001e4f880e90006028c00b877d12d62e74498805d0e421ebc04587570eb6001c3e389fd076227544fa89fb0b7e488c2dd8b33107a398c89c888b00fd001e02e86cb01d2028c00b877d12ea20b44b58b9d12621c843d7800713fa27ec4ea85bb050616fc73191b528ee315c223408b80ba03a400180a3002e1df44b48b4912d619144fa80ed13fa0ec44ea916310962a744fd8611067a3bbc76e88db0342022c05640ed8d961f3c3e886eb0b9608bc8a3849481d3028c00b877d12ea20b44b48b4900ba1c8431f80e908fe0de44f892db0c8a48c413189ef13722752074c05d0d961bfc3548385045e09548279147158e2b2c1a68b8d0929028e02e80e906f20174074877912d22d246ee805d0d96172c05194b081d31b2c5e540d38ee64782045c42121e1017602e820480a31de44b58931272625c44a08bb712b6176c2ee85bf00a2097ca03407f989e073202ec2911cf20172030c6d10d561aa448d935d1d4d01764f88c0113f6018400389ff05222814850877912d62e744988b9300ba1f541eb85bf13aa0ecc1d882731c0501763bc897112b6395400b896b00fe1f2402e89d480ff17742ed877912ea20b44b8895b0b7e41dc75b406193fe001c3bc896b12e625d4492882d13f62e744988a050dea1bcc0e8801713aa017413987c50f8e0cb461a872680bf104c56e405d92622e7413987db0c8a3f8c76e405985760d5c7b58c2c80a72d2c52c4051953a211c41e827b084e46d2025c17d0399010e375822e80830e14a58402997ca149c2288ebd00d60b040204009a09e1dcc47b92a308024e8a003c9f5000708144f8800900fe27543e1801700060184003843f003a25f43688ea70f72) (ReplayFast.packedGroup 6 0x17045da8d85164a09b484b408d8242134c41f85d711be102409d406980121df44b58b6f17c225a45a48971112a2e7449883d30c7e012c29d86b30d7e1bfc0e589bd0b86210c41f888f1156237c0344089800600243be896917ca2d2448b806b0c7e297497687cd0fb20224063875d164a2e0c611408980061bac50c86b30395021e1948a8280fb1acc24f86ff106e01e670c862a80e300245f28b490a5e17848378b83164a1f64611406b8b6200a2034c19f04c20a6c0f581cf000a047430a8df90545019608f812105c1018e00488ac8097012c1024057a032040a025c04b13e9014600480908097002c4fd89d5009600a2010c0510041012e3be896b173a2dbc482804b0ebe015a025c00900961df202bc61500ad0186359805f8dfe072a02bc6130b8a028a029c1e3005101461588319026d013e00485eb25b20504685404d81f635cc12a404b92d60cf4004877912d62dbc5f089310b8e489441d8cbb1fe20afc7db82d321e100e6004877d12d22f945a48b2500c500c61c7848c8053000c50140158e3a281a004c07d0007000c3718008802303eca134009840a0024924800280130024502400d809a19fc2368773077a07ca004c003005227fc00680150062002c0258009270a000c18c805100621b443db90e30efa25c447789f30a2a004401c88708023004410382e70915012e00a800d0006013c4388b5908820e143944015802a012c7414015809600540068053086a1b443388eff089e3bc4389843d0866246c1f786ae80a701843758cc2802b00340018009002a01461a0868b00ad00562e8800b001a1b4402587a70efa25a45a487cd0dd61aa49ae8ea7193a064c00a8ef88097012c3d3800d00061b447108969169205c437586ab12361b0c753404b809e003201cc00316b20e541f982a5070a3ba47a2820c801327fc001800900530e4c438800c801300a448b8009006227ba004c00d001200a46fe877d12d22d243d385d10f9a1bac0308eff0a19002600687ad0052003400186d1001238844b48b490072019421f84190d561bac6e984fb023500e600680030e3e38844b48b490ce2099c09283a9007200c40b988488073099c368828900061e9c0b886eb0d561aa448d8ea7173e11045ac83ef0586043c01c816c80130034001804b005237f400680030da21df448b8969169204941d48009017221c2004cdfd05aa1bac00489ee8053003401480532106000c1c992bb009e24f486140298052002c006877d12d22d240288435006203cc4f74051809e1b44001867308ca014401890e300af015c438405180061e9c0b886eb1af22122027c6d100061ee4165806480530034014800b13aa013c0c9801580161df44b48b49002a33cc2868030802b1df44b58b9d001a005416c404f801a013c3688ea71de21a2c12c935d16a21aa437585070a0a0b54050856e809f000c025cb8900c900a63398ef10326360415c89d505fe00561aa8870801b27fc4fd8003001a012c1878055072600a405380510ef2013c4b5897112d224c44778b4900290146001830f07264bdc04081ad00ca03048418dc9229a08d490086d90d5e0ffc7a940159fc627bc4fa89f31e9e3fac2128515153a211c2458831002a23ec751404f8eae1d643d48a0b141243d48a4806a809700a4005877b12d625a45a48b9d009627bc0f489d513ea3d3c7f58fe31dba0d7c0d08ce4809700a4006938500060f4c05382470316002c3bd89691692049402581df06322af4104825716b203fc61d836b13e5012e005877b12d22d247f18be519e617443ec8c8313de27dc7f5852f1ac6212c7f885b311ca104c4278618805300a44ff403b8a2a038a014c9fb001a00a401d804f001500ee014832b001a013c028803b009501463bd896917ca2d2400183d30f4e17942e88b670fb223240a0903313ee062c727404f8006482c5ec8aad229a13cc4578e2280972ab417c403b80060e0c038402980060e0c006802900160b14a1e402980621e9c001800d0632077c1c1832b014e0f4c3bd896916922f942f2850d0ba22d9c3ec80ff119227cc0a08339206627da011c459010900364ff89fb001a00ec9c28dfd0ef625ac4b4893116922f944f781e91e9e3fac7f1884710962a74472804b13ea008c55e83cb13ee4c142df8c830052117c13d805e804737f43bd8969169207a47f189711282256c4b58931009e174402e89fd0dda2d345db8e55004616fc732404f96920d1c2d6805c809700346fe877b12d22d2401d89ef03d23f8c7f58f4f153a267c5f2896b1262000c9c283930f76012c55e89f70f7e30ec35986d9010637242a883f7083a04bc31280d301ca1d743af8d75011a013a025c0030726012c2e585d100a101763b9876721060ffc1c78473046a123425181c480a31efc61d8321071e0c6a025c24704121dcc020876702f208d201dc03b0ba200c201dc0311c9e00c44ff800302ba0034710896917ca2d241958dfd07a61e9c2f287d10fb200ec4cf89f70bc6232201dc00302ba003403c823500ca0da49d2400d93fe01740448069001a1de44b48b4912e22504028848103be021c2ed85dd13ea27bc3d48f4f109622344fd89fd0dda1844893804b007501a602880890ef225a45a489ef010e0d1a028c00d00161df44b48b4900ba1204044805113fe27bc7a787a905be3fac7f186ed1096)))) (q (q (ReplayFast.packedGroup 6 0x25c098c68512d902ce098809702660ac434286c912da02cc67e846f08821a9c563923f0532003c0fe834d003e0f9c10a41318262025a099c23313dd04c63428bec81671b24059412f8b62008a04bc03f040900260048096825b0024191412980124b62001c00303f1049e0018a42824b00248b141238012191208fc0090fad047600487da8237000c50e411980122c0a08bc0090fb10456001823c821f0024641410d80061242084c0091c81041600183a281ff000ca3840f3800620aa076c009197903a600182a081cb000c99740e180123f8a06fc00320fd037600490fe81b300245ba40d5801204e2069c0091e6d03360048980818f002455240c1800636ca05dc009176902e60048bc2816300245d240ad80122d32055c0090f99028e00487d08143000c13e409f800609da048c0031459023600189ea8113000c5274087800629ea03ac003151101ae00487b2809301240268e23074a01aa036c04d0092012e0fd83e2809301f4026923f069a037c563403f93f600a424d8011008e00444fe803f140a00a42e180090ef625ac5b78611126201944b48b4912e22504028864513e100fe014804913aa2814004877b12d60004308893116de01944b48b4912e225045ce804b0a76524c57591370b86014441f8843104220ec2ee813910b6223445187d1043e050403a808700da27bc2d885550ef625a45a4853b0a7201340e68b45082200fc426406d8ec2051403691d2810f00243bd896b126218445b7806512d22d244b889410b8601442ee88db0b62002415c87d1075233cc02687df00fb1b34142407592e62494390860f1e96342c4fb406d833e060c59c84790816204a035c3bb063d00fe0048cbd1c821bac01f838f0d620c7c114845880cb002436087b3047e189a024c01113f9011e001855e80230044035855a8023281400889d5009601ac014804703be0124004877b12d625c44b48b6f0002256c5a48f370b8628447f18065146e1454030806d154a31242e0881880c3002488a40498012012c4ea80110052011c0ef878d0d6a1dec4b5897112d224c45b7895b16922f94024807513e5012600486b50f660dd479b878d03be14ec24080ab0b82210c41f883d107622ac46f81151a2e1ccc39681990c0e06943e8814113ee31042ac4047801200a4035801113aa012c023877b12d625c44b4897316de256c5a489251e6e01244e48a110b863f8c0328a370a2a2fbc2e08061157501b635986bb00d90196004877b12d22d244b58b6f01ee2b1c03287d90fa239041d483d1069a0d543d985c10d6601b655d8131006501962e58cc525d5012600489d5002200a43bd896b16de3cdc498804700d6012c29d878d0d6a17043d98375107e20f446f8065014601d402480cd034a177419140658ef625ac49885c1009614ec24080f71a2e02349d291be80c314542ee948880b3000c0048a2d14324ee402c4011810e27ec00889fe806706146ec4011800600cc008806b13aa012c33c802904ee018403286ff00d21acc03680230ee60c52036c77d12d627cc5b785c11b620244510406981ba1d2a032c9d5002b11fc3be896b1726000400a4061801202ec3be896b12d200045a4805f0dfe027c03086b31ae6260406c80fb06aa51d2030c0f70dfe0d6c0b581ff228e0f7c9e580a526f9017e004941b1bb900ce0018009002200cc5398a6f265a26040018277004100ce001801100d627540198a81266a2734514877b033e0db4825896b12e225a435986c10d7e2e7444a8b4917ca01948278f8f05b2098441f802321e202b4a4e840914b100ce00180090022275431f8277005200843bd896b12e225a44b989810b82170c5ce8895169224941b68373137e20ec0cf8261189e25347e4803308f22e8a010c6b30dfe1aac35480190cee473c8e540198d5604cc3a68271056500464fd805f00d6275401489ff009619e41588019017601f43be896b16de00441cf401980121df44b58b6f00022f8404485c1003227dc04889f2803300243be896b16de000404487b306ea25cc43589691692077c24080210032002455e899f0fa21f643d1405f809601ac4ea805f1392245c5088003001229cc537806107a614ec3bd896b0b82170c5b787b306e60044004882110ba210c455883b0ef625cc4928969169225c444a896b173a295497587d9053601a46208533032a3cd40368f4d01622e946fc851680d300245f28b49164a513a02fc00300120f4c03589d50c7e012c29d805f15024cd44e6877b033e25ac4b8896912e624c45b78895169224945f085c10b86098441d8843107e253445588df00663d3442385db0f9a1bac0e586b30142345a02fc91700d62754034804b0efa25ac0448b9d00be06fc628841d0ebe460202fd1bf0023017c01186cd1ae60efc11480108147270468b40898d66017c4f740698012245c1e9806b13aa18fc025853b0efa25ac4b8896912e62dbc44a8b49124a02245f080690f66048404685c11076210c048894d115627140cf8f4d04c200cc050c01317450246004877d12d62dbc3d9812117c225a45f28b49173a24c441d883f0bae114405680910c4e0b1c16e4091801236145da826d033231045929096811b00243be896b16de1ecc0908be1126202344e2819f1fea3cf468b408d80121df44b58b6f0f662f844b48be5169224c404686250eba) (q (ReplayFast.packedGroup 6 0x8bc95240259eb227fa009c1e313fa00445c4800f0a7627bc1e9861d004a267c4f9865100250096000830d03720bc40418fb1052d004e004877b12d22d241b0897310d625c447788950b863fac0928a9d108e216444288dd114e26ec0098f3300de071c01f80250c1a35b201fc009034e3d32013c0ad0ef625ac4ba802716de20b487c90f31eb5009e1d78370802f0d743bd896b12d225d41b885c516de2d244168c091dbe329c03180bd07b100460088028802b25ac4b48b4912e225044fd89fd16de3024028401193de28144fd877b12d62dbc6048969169225c44a0805113f9003e94b800080175274423819680130b44000c0010409000e2e3811d007100064ea8029001e002c0088001002e00fc004877b12d62dbc06386b3002a156c3b7805b0e2203c482780028023005400480110002005c01f801d00161dec4b58b6f004e031a00aca0500ea002c1b68001002e1dec4b5896912ea2dbc5a4882d00c604740444011859a005402b800f002227fa02bc001002e00fc0488008802b1f0c00080170029009e35980e68023002c1b68001002e1dec4b5896912ea16e45b78b49105a034c031800d823a01a2001c003228e035c57940098052126c004400b800227c2004c2050052078c0078a050002005c4ea800b00121df44b48b490bae03fa005c00f140a000400b89d5007e2e243bd896b12e225a45b7895b169203fc4f980750bba145403080888013003c52c8001002e1df44b58b6f01a625a45a48a210b860474091808680030814014849b001600040078a05004e00443be896b12e225a44b98b6f12b62d24492800913ce26cc2e181170b7a277400e89db17aa035404386bd00d608ec62440098002009c1e980090efa25a45a4896b16de004450281e3003a01d406980e1001a25cc492896916922af44f981171da500364d289a90bae04b2004c027140a0f4c053800d0efa25ac4b48b4912e2256c5b7801103c60074004400d8efa2814053800d03be0f4c03a8969169225c44ad8056801b009c008801d03c5000600589d50efa00340008a0512d625c44b4897316de256c5a489250116023403a40918ee64e8c1c7853e811b0384069899f137627cc28a8bef01121774769408b801a009c0088001122e1dcc00780a1140a0074338832f08da1bac3348daf05020ea414480eb22b207b4695835301e500360008a050efa029c013801107a625ac4b8896916de256c5a48203001301d44dd89f30a2a00240888bef02860222000c00b13aa2814000877d001a01d2044c0d30b86021e0708086801b25ac5b780d312e624944b48b4912e2256c013899f0b8603842d8800d13e614540308ed30bba021e54e85c110790006502877d004e0f4c4b8896912b62d240008339014e077c02b40698bca16dc55d405793e6145400480e302210006013801112d600043398773001e285471a812e807717ac1db831c804f00a44ea83d300ae00ec24d8075140a245c01389fc8077126c4ea8a0503be015c55783d300d20cac3be896b16de170c03a80d313fa00ec0564027816a1bb46c280b50ef61bb4056896b12e225a40768b6f12b625045a485dd0bb6034c2e180f9004e232201dc77d12d22d2407089711282256c376810f01f236142ee803b107a232447182690205015e01483d3010e029c24d8a0513aa093c03a89fd0dda3614127877b0dda02b44b5897112d225cc0768b6f12b625045a489250bba176c2e180d301f22e8c013c02701b209a44738056810f00a424d802903c6003c50283d3001600fc0ef81ef13fe27f43be8969169225c44ad80ad021e00ec4f94075801e27fa034c029001601a2039c441070a02a4272400f8016003a028c5c31fd6014202dc5b500b5003e108800e80b7016c4ee40698266275202cc1d5110d003e10280290b62003a00cc6ff0031003e04b800f00ea014c1948029012e003c03480730efa25a45a480350efa25a45a4896b00b2000402f4073812e3dc414c866d00e501a6034802880e71dcc5fe909b08b201cc01e4069812e003c03480758302246c7304069801e01a404b85b10dfe1b240e5808b1cc101a6158800f012e007433686ff01f9016e04480011415003e0078052809f172c026831f071e0eec5638736801f08140078a04806b027c027400f801e245c01a89ef012e1df404f89691692013e0cd86eb0e0a02ac2e585d1010900d6502800f122e016c04b83d30efa013c4b48b49006a01b2027c9691692506c5098a0d0146045c05c86c91956282402788c880b72814007891713de012404b8b57006b17443648b67015604241d486eb1a4a07fc0de8b9f1bea2b1c1c0834c801f025c059809f001e016c4f6808d13be00d46c2405b801e1df44b58b9d16de02cc04b868500d201d4517800106da031c50d85b10d66059467e846f00b60f441f184ff018a02940ab811526f901a6007877d12d22d24059809f012e01a412686850d921d9c2378ac680d303a401ac6eb0335003e059809f012e1a1401a89ed001e01664ec808d13ae036c0c44035812e02cc04f868500d201d404380910ef225ac4b48b9d11762d24092811f024600d44518059001f003c4b64069940a025c059809f002a04c4007cb89088210e456386850d9201a414c8cfd245a003c9e5828e81672754059802881fb1b2407e40b3812e04cc059824d102a) (ReplayFast.packedGroup 6 0x4c029801f0b6200da00fc5b101210076008801d005202340f1401d80020044009800305ee015400f828b0dfe00041588679106e2c44018801d08ce3aac33381f7019d007600082b10cf220dc588801d007200ec6f38f79093207dc3a782f500ee35ca01dc001162201d4067403180020ac433c8837162200e495b8059055a0534774803d005e059c5b1803108ce1aac2248741096d00c625a8741175900965728000803f019c00040138002000c009801105ee007c33690bb0075007e0008003002637f402a801100a6000400182f71bfa02042bd9295241609147738b011bdd004e001801300220bdc1588679004a007c02c8217000200c46c082e5183e054c0a388508063000433c87731b02420c1728bfd08e600f42ba84ed02962142012cfd10021004e00880010cf200943b98493002500963b9809b01322c04331401380060bdc00e80130051007600081d30cbd004e33c80130ee6007471a803c803b1dcc00e84730aea16c41de401d80024cc49be85b107b9004e33c8bfc8023004400983631409004e0298003001e083a008c0290b62004c0088779140a27bc4b48b4905be1bac126803e802300444f740138026000c6fe8015801e014a009c00113de08dc008c779002a2812001c02909360074020800100060044359809300621df44ba882d00260092020c013104a0b3a013c0010ce632a40dc87390872020c013402588fe009200ec5b10002004c001847f140a00743598fb10106154421c8635004f420c034401d800200440018013003a024c037818500861dec21c896921062d246c08daf18b611dc37585cb0d5603ac3338633004e0f7a009c0530b6200040018041008a18bc0098550808b0004020801d000600443bd804512d62dbc035835500a20774041873880a3000402884e3087218d481e405180022be42a8831106d24d2a020c01d0006010400840458d660106000806f1622010402180571b96077432b8083035e042a021c0010a061542020c0010c7218dc237812b036613449a58d8121020c12018c003003a00c4008403b8b3611d201cc0010cda024c04781b9064a0c4c36f403780023dc4588866d00c600bc04181dd15f2154413c854d08720c3c84183c904ce4df42b18474806319b403186ff030239844b68ee920c601fc5f38666804301c44fb401780021b3c6b987730dfe19e484d8bfd196e0cd406f803d00ee1c5a001c5b10ef625ac5b7803100061acc08940038042156c00e877b12d62dbc01889691692004401b80410076005c50d8a07142a282c5068a1125fa52a400140178ef625ac5b78017145e2a0c5be8a74802f1dec4b58b6f12d22d24498801716ba01ac87c8f391e9e04845128a1f1442092c01c40178f62005c53793bf06a2289200bc6b5149628a406180168083000411a8773008100de010855b003a1dec4b58b6f006225a45a489310022077c01b803b00b646e4022403b8ab601bc0008a0501d20c4437580c1088900de00087730ab600dc502938300864b6a018c55b004200c401d4045801201ac0908a09141628442e28425027d00c60008021003a00443b980450062000403d929700b9011600080110ee6008400e8045046a0102022c00100221dcc010801d008a4a942ad80b7068a112a022c001061a01bc588805101dd009e000822f21061aa41c286ab004e00bc0828223294d00c648580312549009e11780f526820f22010c08b008a00442ad80270041011604580110ab6007433c80950112011204ac0010dfe02546b986cf010615448388eb9082a3ba438d40958002009c37f86a90d5608bc7a9908304d61c6c9a581d506ca3ba2045c08b003a00440f1809180021bfc04680911ae6020c90583048123000403786ab045e45348418b13010606bc9a5408d80021bfc03d82308117009c008408980021dcc37f8679213632dc755833524ea420c04e83dd062d009e00087730dfe372c9c183f9066a0e3c33c80eb15fd0096086837e803b126c00e80270ef6281401289ee803b00740f1405b80b6281203ac1b503cd00760008011004e007407b90830ece1dcc01dc77b12d62dbc50289ff1a2601ac09089ef0ef625a45a4896b16de27dc79c8f4f0076021a037c02d0425001e0038a8280d33eb4066406390da000202fc19d06ed009e1088026808b1df44b58b6f059e1acc4b48b4900be25d4416847f013e004437f874d06520a1c62d8e070089009e01380630efa25a45a4847f065202ec4fb40218efa25a45a4805f12d62dbc04f801100d2008451740698efa25a45a4896b16de004462d80450043008487c405f80be286a013c02703c5018e7e88010804f0004008801d1fa201543be897312d22d245f289ef13ee267c4928971112a25ac5b783d30e42120431f8a0513f62af460482df0b82170c08b8517107a02c4278888b1152157414d8067015e3a244dd401381063ec2008c029093600a450289fd002611fc008806313de18740134063802627c201fc03f000101865ee8000802700a40098a0480b72d244fb89f50076046404a89fe80a300041c782a880270144009877d12d22d2455e80fe80a3004c028840500020044126805b010601842a8405b8002016c030c4392549016e00086df22de18f202bc001088210e4319903c80a30004009824d0ef625a45a4801113de0b7c375803f8d92))) (q (q (ReplayFast.packedGroup 5 0x1c8431f800f06524c940108968802b000c00a803a808b000c2d8806c80171704005403b807201f4026804f00de4534028401f803e00ce12680250005007e00185b10091005e1df822900ed001603581210a76003c03280090c4e005c41f805b04ce237c00284810851004e001803900261d9c24d824c8027004c001803922e5004e0098046802f1dec4b582010a91004e00185b100250056001800f0072016403e804d009e018c017834d007a49aa009c03900fa013402786c50045003e007802880231dbc012400d86f60032007c1e30b6200ec001800f0aa20044220863500a9004601d80390a9a154403c8439008a01d4065845c801f005c0098003003e156c01d80150072003c1988101005600441aa807f0aa24534773888304de0c82009c015000600e403d804f002616c4015838502020f8a015c6b30065005600a80030b62156c0154009801204fa000c25b0001020623e800080ff4514000407b827a000203cc0c9000101de279800080eb077400040718e720002037c8b7000101a603d800080cf024c00040638292000202fc5f5000101760e1800080b700240d14059a61e000202bc311000101569bc800080a30bec000404fa17a0002022cfaf0001010e85f8000808334d4000403f970e000201ec083000100ee040800080730b140004037870e0002018c1bb0001004e0008003058a004c09e402b849a009665a8000803b00043648fd30256255a00dc003003a006a00fcf6500010076000804d0039006e000877912d22d24001804d058a006c45b86c5170e0ea45c683cf1b5e0c7c0a986eb071e1a94012816a803b08ac37490bd0d9a0a9200dc001000601f485e40178002000c162837d061e005c42081db05c60bbc01593310036156c0688b690786041c2798169031a0fea00dc029003600041878003058a0df400b82ef03b64cc442082e3005a028415a931f02d207d200dc5b10002005c001837d058a0c3c42082ef03b64cc421b86dd19321d9c024824c802f00a44fd8001002e000c02a8f0113ea1de44b589f30b8e002449885c5084a0f4c001832b13fe1ad40088ed100be04fa00bc0290002000c0688f010b620004001837d009a2aa496f83a9009e04a2001c0290936000a009c3550021000e01480030ef225a45a4896b16de28144f785c31fd627fc7a78f39010d00463bc8b7100d5000e0098a050022027c1c8801b00062a4410786ff00021dcc33c8335196e420c998801701ca4cfa00bc67900f2005c3a5401b8002000c54886790052083c17b83391eca006c55e8059238e0ab462d822d13222dbc16786b31759004e000801d000637f402a80290022) (ReplayFast.packedGroup 4 0x118c3bd8969169216e40064009800a1dec0088001001625a45a489f10b7200244ff800d81ba0032005c015002625cc4928969169227fc966811d01ba0384091800b02c2021a009c003001e00e40128019055e004c00d8037007a020200dcfb100e200bc32780728033009c3598066802b19b403086c9013e0062000c0110b62000c00280010da63ec400a80fb0095005e00180391b01004650285b100221dec4b48b49000a000c07f85cb13fe005c00a83a9015a27f200bc3850da60894860831f21960f4200ac04f007200fc1a580fb1fc900460198011000a000c2da86c91fa6008a009c02d0062010a008c9f5000a007c3bd896916922814004c035000500160148003000a0044009400580a616c400180390026360400a800f003600146fe877b12d62dbc0358355002e02840048a04802f000c0078039055e01448a6848503221ac41c2805c8013000c0078039002e000404281270b9635dc4a28df7025236dc66940058026003c0018021041e077c00a801b00723604502877912d624c45b78d5506aa27c44fd80050902015c133811b017e35dc93e40059aaa0dbc09085c10a7620fc00488a500090086034800080370094359802b0002413c080808507c62e341c2805e802b0054022840500360ca200ac045002a000c01c80131b02)) (q (ReplayFast.packedGroup 1 0x14001800f041d000e001800f008237f2000ca05000a004400b863f0ef6000c000800b0012003400381810cda018437f80eb12da00741938666801b) (ReplayFast.packedGroup 0 0x40a00a424d80290002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h44 h46 h52 h53 h58 h59 h64 h91 h105 h112 h113 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u48 := (R (R (R Z4069 u27 27) u91 91) u112 112)
  have u117 := (R (R (R Z4072 u27 27) u53 53) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3301,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,(R (R Z4074 u27 27) u91 91),Z989,Z989⟩,Z1637,(R Z2431 u112 112)⟩,⟨⟨Z463,Z3477,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4163,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,Z2684⟩,⟨⟨Z622,Z3710,Z622,Z622⟩,Z1390,(R u71 Z2000 71),(R u117 Z2834 117)⟩,⟨⟨(R u1 Z811 1),Z3874,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1510,Z2259,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3327,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u117 Z1034 117),Z4092,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1701,Z2551⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3522,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1191,Z1838,(R u117 Z2729 117)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3760,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1422 u91 91),(R (R Z2061 u72 72) u112 112),Z2859⟩,⟨⟨Z863,Z4018,Z863,Z863⟩,Z1530,Z2317,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3376,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z4112,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2607⟩,⟨⟨Z556,Z3596,Z556,Z556⟩,(R u57 Z1234 57),(R u117 Z1884 117),Z2771⟩,⟨⟨(R u7 Z703 7),Z3789,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,Z2126,Z2899⟩,⟨⟨(R Z895 u66 66),Z4036,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1563,(R u48 (R u46 Z2343 46) 48),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨Z424,Z3424,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4133,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1772 u3 3),Z2640⟩,⟨⟨Z578,Z3641,Z578,Z578⟩,(R Z1295 u58 58),(R u70 Z1947 70),Z2793⟩,⟨⟨(R u48 Z755 48),Z3833,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1487,Z2202,(R u57 Z2928 57)⟩,⟨⟨Z952,Z4054,Z952,Z952⟩,(R Z1613 u64 64),Z2394,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3311 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z4078,Z995,Z995⟩,(R u1 Z1644 1),(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨(R Z472 u66 66),Z3495,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1168,Z4167,Z1168,Z1168⟩,(R (R Z1824 u44 44) u52 52),Z2688⟩,⟨⟨(R Z631 u69 69),Z3716,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1394,Z2005,Z2838⟩,⟨⟨(R u65 Z826 65),Z3878,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,Z2269,Z3086⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3335,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1045 117),Z4098,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R Z1715 u2 2),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z528,Z3546,Z528,Z528⟩,Z1198,Z1842,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3764,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1426 u91 91),(R u57 Z2070 57),Z2875⟩,⟨⟨Z872,Z4022,Z872,Z872⟩,Z1534,(R (R (R Z2327 u105 105) u110 110) u125 125),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3384,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),Z4117,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1744 u66 66),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z562,Z3610,Z562,Z562⟩,(R u121 Z1252 121),(R u117 Z1892 117),(R u117 Z2780 117)⟩,⟨⟨(R u71 Z720 71),Z3816,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2905⟩,⟨⟨Z905,Z4041,Z905,Z905⟩,Z1575,(R u46 Z2354 46),Z3227⟩⟩,⟨⟨⟨Z437,Z3436,Z437,Z437⟩,⟨(R u7 Z1127 7),Z4138,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1777,(R Z2644 u113 113)⟩,⟨⟨Z596,Z3652,Z596,Z596⟩,Z1307,(R u7 Z1965 7),Z2805⟩,⟨⟨Z771,Z3858,Z771,Z771⟩,Z1492,Z2215,(R u121 Z3026 121)⟩,⟨⟨Z963,Z4060,Z963,Z963⟩,Z1621,Z2399,Z3257⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3316 u112 112),Z141,Z141⟩,⟨Z1000,Z4083,Z1000,Z1000⟩,(R u1 Z1655 1),(R u57 Z2490 57)⟩,⟨⟨Z487,Z3509,Z487,Z487⟩,Z1176,Z1828,Z2692⟩,⟨⟨(R u6 Z638 6),Z3722,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1414,(R u48 Z2022 48),(R u117 Z2843 117)⟩,⟨⟨(R Z840 u113 113),Z3882,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1519,(R Z2274 u112 112),Z3096⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z4102,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1721,Z2580⟩,⟨⟨Z538,Z3566,Z538,Z538⟩,Z1207,Z1848,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z686,Z3776,Z686,Z686⟩,Z1449,(R u57 Z2078 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z878,Z4028,Z878,Z878⟩,Z1543,(R u48 (R u46 Z2332 46) 48),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3390,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z4122,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1748,Z2626⟩,⟨⟨Z566,Z3615,Z566,Z566⟩,Z1269,(R u46 (R u6 Z1920 6) 46),(R u117 Z2784 117)⟩,⟨⟨(R u71 Z727 71),Z3824,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2909⟩,⟨⟨Z925,Z4046,Z925,Z925⟩,(R Z1586 u91 91),(R u48 Z2385 48),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z448,Z3443,Z448,Z448⟩,⟨(R u71 Z1139 71),Z4150,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2676⟩,⟨⟨Z607,Z3658,Z607,Z607⟩,(R Z1319 u122 122),(R u7 Z1977 7),Z2813⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z3862,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1497,(R Z2219 u105 105),(R u121 Z3037 121)⟩,⟨⟨(R Z977 u52 52),(R (R Z4064 u27 27) u91 91),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1627,Z2420,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3320,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1004,Z4088,Z1004,Z1004⟩,(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨Z504,Z3515,Z504,Z504⟩,(R Z1186 u8 8),Z1832,Z2696⟩,⟨⟨(R u6 Z647 6),Z3750,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1418,Z2038,(R u117 Z2847 117)⟩,⟨⟨Z854,Z3886,Z854,Z854⟩,Z1525,(R u46 Z2279 46),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3359,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z4107,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z551 u44 44),Z3589,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1216,Z1852,Z2766⟩,⟨⟨(R u7 Z695 7),Z3783,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1453,Z2086,Z2892⟩,⟨⟨Z886,Z4032,Z886,Z886⟩,(R Z1555 u27 27),(R u46 Z2339 46),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3413,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z4128,Z1105,Z1105⟩,Z1760,Z2630⟩,⟨⟨Z574,Z3619,Z574,Z574⟩,(R Z1291 u58 58),(R u70 Z1935 70),(R u117 Z2788 117)⟩,⟨⟨Z735,Z3828,Z735,Z735⟩,Z1483,(R (R Z2193 u44 44) u59 59),(R u57 Z2924 57)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4050,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1609 u64 64),(R u48 Z2389 48),Z3243⟩⟩,⟨⟨⟨Z454,Z3470,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4155,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1795 u67 67),Z2680⟩,⟨⟨Z613,Z3697,Z613,Z613⟩,Z1386,(R u71 Z1993 71),Z2824⟩,⟨⟨(R u1 Z798 1),Z3866,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1505,Z2252,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z981,(R (R Z4068 u27 27) u91 91),Z981,Z981⟩,Z1633,Z2425,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3303,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z990,(R (R Z4075 u27 27) u91 91),Z990,Z990⟩,Z1638,(R Z2432 u112 112)⟩,⟨⟨Z466,Z3488,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4164,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1820 u44 44) u52 52),Z2685⟩,⟨⟨Z625,Z3712,Z625,Z625⟩,Z1391,(R u71 Z2002 71),(R u117 Z2835 117)⟩,⟨⟨Z814,Z3875,Z814,Z814⟩,Z1511,Z2263,Z3083⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3328,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u117 Z1037 117),Z4093,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1705,Z2560⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3524,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1193,Z1839,(R u117 Z2730 117)⟩,⟨⟨(R u70 Z661 70),Z3761,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1423 u91 91),(R (R Z2062 u72 72) u112 112),Z2862⟩,⟨⟨(R Z866 u2 2),Z4019,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1531,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3378,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z4113,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1741 u66 66),Z2613⟩,⟨⟨Z557,Z3602,Z557,Z557⟩,(R u57 Z1235 57),(R u117 Z1886 117),(R Z2776 u53 53)⟩,⟨⟨(R u7 Z706 7),Z3791,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R u46 Z2135 46),Z2900⟩,⟨⟨(R Z896 u66 66),Z4037,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1564,(R u48 (R u46 Z2345 46) 48),Z3211⟩⟩,⟨⟨⟨Z425,Z3427,Z425,Z425⟩,⟨(R u7 Z1120 7),Z4134,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1773,(R Z2641 u113 113)⟩,⟨⟨Z579,Z3644,Z579,Z579⟩,Z1297,(R u70 Z1950 70),Z2794⟩,⟨⟨(R u48 Z758 48),Z3835,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1488,Z2205,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z953,Z4056,Z953,Z953⟩,Z1615,Z2395,Z3254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3313 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,Z4079,Z996,Z996⟩,(R u1 Z1649 1),(R u48 Z2444 48)⟩,⟨⟨Z474,Z3500,Z474,Z474⟩,Z1170,(R (R Z1825 u44 44) u52 52),Z2689⟩,⟨⟨(R Z632 u69 69),Z3718,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1395,Z2011,Z2839⟩,⟨⟨(R u65 Z830 65),Z3879,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R Z2270 u112 112),Z3087⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3337,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u117 Z1048 117),Z4099,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R Z1716 u2 2),(R Z2566 u58 58)⟩,⟨⟨Z529,Z3550,Z529,Z529⟩,Z1200,Z1845,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3767,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,(R u57 Z2072 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z873,Z4023,Z873,Z873⟩,Z1536,(R (R Z2328 u105 105) u125 125),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3385,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1093 70),Z4119,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1745 u66 66),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z563,Z3611,Z563,Z563⟩,(R u121 Z1260 121),(R u117 Z1895 117),(R u117 Z2781 117)⟩,⟨⟨(R u71 Z721 71),Z3817,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),(R (R Z2165 u105 105) u110 110),Z2906⟩,⟨⟨Z911,Z4042,Z911,Z911⟩,Z1576,Z2382,Z3231⟩⟩,⟨⟨⟨Z440,Z3437,Z440,Z440⟩,⟨(R u7 Z1129 7),Z4139,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1778,(R Z2646 u113 113)⟩,⟨⟨Z599,Z3653,Z599,Z599⟩,Z1312,(R u7 Z1967 7),Z2806⟩,⟨⟨Z777,Z3859,Z777,Z777⟩,Z1493,Z2216,(R u121 Z3027 121)⟩,⟨⟨(R Z973 u52 52),Z4061,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1622,Z2401,(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3317,Z161,Z161⟩,⟨Z1001,Z4084,Z1001,Z1001⟩,(R u1 Z1656 1),(R u57 Z2496 57)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3510,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1178,Z1829,Z2693⟩,⟨⟨(R u6 Z641 6),Z3724,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1415,(R u48 Z2025 48),(R u117 Z2844 117)⟩,⟨⟨Z845,Z3883,Z845,Z845⟩,Z1520,(R Z2275 u112 112),Z3097⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3352,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),Z4103,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1722,Z2583⟩,⟨⟨Z539,Z3568,Z539,Z539⟩,(R Z1210 u72 72),Z1849,Z2753⟩,⟨⟨(R u7 Z688 7),Z3778,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1450,(R u57 Z2080 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z880,Z4029,Z880,Z880⟩,Z1544,(R u48 (R u46 Z2333 46) 48),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3401,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z4123,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,Z2627⟩,⟨⟨Z568,Z3616,Z568,Z568⟩,Z1277,(R u46 (R u6 Z1923 6) 46),(R u117 Z2785 117)⟩,⟨⟨(R u71 Z729 71),Z3825,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),(R (R Z2169 u110 110) u122 122),Z2910⟩,⟨⟨Z928,Z4047,Z928,Z928⟩,Z1587,(R u48 Z2386 48),(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z450,Z3445,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4151,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,Z2677⟩,⟨⟨Z609,Z3660,Z609,Z609⟩,(R Z1320 u122 122),(R u7 Z1978 7),Z2814⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z3863,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1499,(R Z2220 u105 105),(R u121 Z3039 121)⟩,⟨⟨Z978,(R (R Z4065 u27 27) u91 91),Z978,Z978⟩,Z1628,Z2421,(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3321,Z187,Z187⟩,⟨Z1009,Z4089,Z1009,Z1009⟩,(R (R Z1687 u105 105) u113 113),(R Z2511 u53 53)⟩,⟨⟨Z507,Z3517,Z507,Z507⟩,(R Z1187 u8 8),Z1833,Z2697⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3756,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1419,Z2043,Z2849⟩,⟨⟨Z856,Z4015,Z856,Z856⟩,Z1526,(R u46 Z2280 46),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3372,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),Z4109,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1730,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z552 u44 44),Z3591,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1223 57),Z1879,Z2767⟩,⟨⟨(R u7 Z697 7),Z3784,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1454,Z2117,Z2893⟩,⟨⟨Z889,(R (R Z4033 u27 27) u91 91),Z889,Z889⟩,(R Z1559 u27 27),(R u48 (R u46 Z2340 46) 48),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3415,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1110,Z4129,Z1110,Z1110⟩,Z1763,Z2637⟩,⟨⟨Z575,Z3620,Z575,Z575⟩,(R Z1292 u58 58),(R u70 Z1938 70),Z2790⟩,⟨⟨Z739,Z3829,Z739,Z739⟩,Z1484,(R (R Z2194 u44 44) u59 59),(R u57 Z2925 57)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4051,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1610 u64 64),(R u48 Z2390 48),Z3244⟩⟩,⟨⟨⟨Z457,Z3471,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4156,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1796 u67 67),Z2681⟩,⟨⟨Z616,Z3703,Z616,Z616⟩,Z1387,(R u71 Z1994 71),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z802 1),Z3868,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1506,Z2253,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z984,(R (R Z4070 u27 27) u91 91),Z984,Z984⟩,Z1634,Z2427,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3305,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z991,(R (R Z4076 u27 27) u91 91),Z991,Z991⟩,Z1639,(R Z2433 u112 112)⟩,⟨⟨(R Z468 u66 66),Z3489,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z1158,Z4165,Z1158,Z1158⟩,(R Z1821 u44 44),Z2686⟩,⟨⟨(R Z627 u69 69),Z3713,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1392,(R u71 Z2003 71),(R u117 Z2836 117)⟩,⟨⟨(R u65 Z821 65),Z3876,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2264,Z3084⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3331,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u117 Z1039 117),Z4095,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1707,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3540,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1194,Z1840,(R u117 Z2736 117)⟩,⟨⟨(R u70 Z664 70),Z3762,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1424 u91 91),(R (R Z2063 u72 72) u112 112),Z2863⟩,⟨⟨(R Z868 u2 2),Z4020,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1532,(R (R (R Z2325 u105 105) u110 110) u125 125),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3380,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1086 70),Z4114,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1742 u66 66),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z560,Z3603,Z560,Z560⟩,(R u121 Z1249 121),Z1889,(R Z2777 u53 53)⟩,⟨⟨(R u71 Z714 71),Z3810,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,(R (R Z2141 u44 44) u58 58),Z2902⟩,⟨⟨Z898,Z4038,Z898,Z898⟩,Z1569,(R u46 Z2346 46),Z3225⟩⟩,⟨⟨⟨Z431,Z3432,Z431,Z431⟩,⟨(R u7 Z1124 7),Z4136,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,(R Z2642 u113 113)⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,Z1300,(R Z1952 u110 110),Z2796⟩,⟨⟨(R Z760 u8 8),Z3837,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1490,Z2206,(R u121 Z2938 121)⟩,⟨⟨Z957,Z4057,Z957,Z957⟩,Z1616,Z2396,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3314 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,Z4080,Z998,Z998⟩,(R u1 Z1650 1),(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨Z478,Z3501,Z478,Z478⟩,Z1172,Z1826,Z2690⟩,⟨⟨Z633,Z3719,Z633,Z633⟩,Z1412,(R u48 Z2016 48),Z2840⟩,⟨⟨(R u65 Z832 65),Z3880,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,(R Z2271 u112 112),Z3088⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3339,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4100,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1718 u2 2),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z530,Z3563,Z530,Z530⟩,Z1202,Z1846,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3773,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1432,(R u57 Z2074 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z875,Z4025,Z875,Z875⟩,Z1537,(R u48 (R u46 Z2330 46) 48),(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3386,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z4120,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,(R Z2620 u59 59)⟩,⟨⟨Z564,Z3613,Z564,Z564⟩,(R u121 Z1261 121),(R Z1900 u69 69),(R u117 Z2782 117)⟩,⟨⟨(R u71 Z723 71),Z3818,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2907⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4044,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1581 u91 91),(R u48 Z2383 48),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3439,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1130 7),Z4147,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1780,Z2674⟩,⟨⟨(R Z601 u5 5),Z3654,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1317 u122 122),(R u7 Z1968 7),Z2811⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3860,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1494,(R Z2217 u105 105),(R u121 Z3028 121)⟩,⟨⟨(R Z975 u52 52),Z4062,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1623,Z2408,(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3318,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1002,Z4086,Z1002,Z1002⟩,(R u65 Z1670 65),(R u57 Z2497 57)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3512,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1181,Z1830,Z2694⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3735,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1416,(R u48 Z2028 48),(R u117 Z2845 117)⟩,⟨⟨Z847,Z3884,Z847,Z847⟩,Z1522,Z2276,Z3098⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3353,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1065 6),Z4104,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1724,Z2586⟩,⟨⟨(R Z549 u44 44),Z3569,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1212 u72 72),Z1850,Z2764⟩,⟨⟨(R u7 Z691 7),Z3780,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1451,(R u57 Z2081 57),Z2890⟩,⟨⟨Z882,Z4030,Z882,Z882⟩,Z1549,(R u46 Z2335 46),Z3199⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3403,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1102 70),Z4125,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,Z2628⟩,⟨⟨Z569,Z3617,Z569,Z569⟩,Z1283,(R u6 Z1924 6),(R u117 Z2786 117)⟩,⟨⟨(R u71 Z730 71),Z3826,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2170,Z2911⟩,⟨⟨Z931,(R (R Z4048 u27 27) u91 91),Z931,Z931⟩,Z1593,(R u48 Z2387 48),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z451,Z3446,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4152,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1789,Z2678⟩,⟨⟨Z610,Z3690,Z610,Z610⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2815⟩,⟨⟨Z792,Z3864,Z792,Z792⟩,Z1500,(R Z2222 u105 105),(R Z3050 u91 91)⟩,⟨⟨Z979,(R (R Z4066 u27 27) u91 91),Z979,Z979⟩,Z1629,Z2422,Z3291⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3324,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4090,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1693,Z2541⟩,⟨⟨Z513,Z3519,Z513,Z513⟩,(R Z1189 u8 8),Z1836,Z2698⟩,⟨⟨(R u6 Z650 6),Z3758,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1420,Z2049,Z2850⟩,⟨⟨Z858,Z4016,Z858,Z858⟩,Z1528,(R u46 Z2283 46),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3373,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1073 6),Z4110,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1731,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z553 u44 44),Z3593,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1225 57),Z1880,Z2768⟩,⟨⟨(R u7 Z700 7),Z3786,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R u46 Z2122 46),Z2896⟩,⟨⟨(R Z892 u66 66),Z4034,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1560 u27 27),(R u48 (R u46 Z2341 46) 48),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3417,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1113 7),Z4130,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1768 u3 3),Z2638⟩,⟨⟨Z576,Z3633,Z576,Z576⟩,(R Z1293 u58 58),(R u70 Z1941 70),Z2791⟩,⟨⟨(R u48 Z746 48),Z3830,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1485,(R (R Z2195 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4052,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1611 u64 64),(R u48 Z2392 48),Z3245⟩⟩,⟨⟨⟨Z459,Z3472,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4157,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1797 u67 67),Z2682⟩,⟨⟨Z618,Z3707,Z618,Z618⟩,Z1388,(R u71 Z1997 71),(R Z2832 u53 53)⟩,⟨⟨(R u1 Z806 1),Z3870,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1508,Z2257,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z985,(R (R Z4071 u27 27) u91 91),Z985,Z985⟩,Z1635,(R Z2429 u112 112),Z3297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3308,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z993,Z4077,Z993,Z993⟩,Z1640,(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨(R Z469 u66 66),Z3491,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1163,Z4166,Z1163,Z1163⟩,(R (R Z1823 u44 44) u52 52),Z2687⟩,⟨⟨(R Z628 u69 69),Z3715,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1393,(R u71 Z2004 71),Z2837⟩,⟨⟨(R u65 Z824 65),Z3877,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2265,Z3085⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3333,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u117 Z1043 117),Z4096,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1710,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z527,Z3545,Z527,Z527⟩,Z1196,Z1841,(R u117 Z2742 117)⟩,⟨⟨(R u70 Z667 70),Z3763,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1425 u91 91),(R u57 Z2067 57),Z2869⟩,⟨⟨(R Z870 u2 2),Z4021,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1533,(R (R Z2326 u110 110) u125 125),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3382,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z4116,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1743 u66 66),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z561,Z3606,Z561,Z561⟩,(R u121 Z1251 121),(R u117 Z1890 117),(R Z2778 u53 53)⟩,⟨⟨(R u71 Z717 71),Z3811,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,Z2158,Z2903⟩,⟨⟨Z902,Z4039,Z902,Z902⟩,Z1570,(R u46 Z2348 46),Z3226⟩⟩,⟨⟨⟨Z433,Z3434,Z433,Z433⟩,⟨(R u7 Z1126 7),Z4137,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1775,(R Z2643 u113 113)⟩,⟨⟨Z590,Z3651,Z590,Z590⟩,Z1303,Z1958,Z2797⟩,⟨⟨Z768,Z3854,Z768,Z768⟩,Z1491,Z2214,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125)⟩,⟨⟨Z962,Z4059,Z962,Z962⟩,Z1620,Z2398,Z3256⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3315 u112 112),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z999,Z4081,Z999,Z999⟩,(R u1 Z1653 1),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z481,Z3505,Z481,Z481⟩,Z1174,Z1827,Z2691⟩,⟨⟨(R u6 Z635 6),Z3721,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1413,(R u48 Z2019 48),Z2841⟩,⟨⟨(R u65 Z835 65),Z3881,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1518,(R Z2272 u112 112),Z3095⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3341,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1057,Z4101,Z1057,Z1057⟩,Z1720,Z2579⟩,⟨⟨Z532,Z3564,Z532,Z532⟩,Z1204,Z1847,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R Z682 u110 110),Z3775,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1440,(R u57 Z2076 57),(R Z2883 u64 64)⟩,⟨⟨Z876,Z4026,Z876,Z876⟩,Z1538,(R u48 (R u46 Z2331 46) 48),Z3158⟩⟩,⟨⟨⟨Z391,Z3388,Z391,Z391⟩,⟨(R u70 Z1097 70),Z4121,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1747,Z2625⟩,⟨⟨Z565,Z3614,Z565,Z565⟩,(R Z1263 u91 91),Z1905,(R u117 Z2783 117)⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),(R (R Z2167 u105 105) u122 122),Z2908⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4045,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1585 u91 91),(R u48 Z2384 48),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3441,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1132,Z4149,Z1132,Z1132⟩,Z1783,Z2675⟩,⟨⟨(R Z602 u5 5),Z3656,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1318 u122 122),(R u7 Z1976 7),Z2812⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3861,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1496,(R Z2218 u105 105),(R u121 Z3036 121)⟩,⟨⟨(R Z976 u52 52),(R (R Z4063 u27 27) u91 91),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1626,Z2419,(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3319,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1003,Z4087,Z1003,Z1003⟩,(R u65 Z1673 65),(R u57 Z2502 57)⟩,⟨⟨Z501,Z3514,Z501,Z501⟩,(R Z1184 u8 8),Z1831,Z2695⟩,⟨⟨(R u6 Z644 6),Z3749,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,(R Z2034 u8 8),(R u117 Z2846 117)⟩,⟨⟨Z849,Z3885,Z849,Z849⟩,Z1523,(R u46 Z2277 46),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3355,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),Z4106,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z550 u44 44),Z3570,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1213 u72 72),Z1851,Z2765⟩,⟨⟨(R u7 Z694 7),Z3782,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1452,(R u57 Z2083 57),Z2891⟩,⟨⟨Z884,Z4031,Z884,Z884⟩,Z1550,(R u46 Z2337 46),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3412,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z4126,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,Z2629⟩,⟨⟨Z573,Z3618,Z573,Z573⟩,Z1286,(R u46 (R u6 Z1925 6) 46),(R u117 Z2787 117)⟩,⟨⟨(R u71 Z732 71),Z3827,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1482,(R (R Z2191 u44 44) u59 59),(R u57 Z2923 57)⟩,⟨⟨Z937,Z4049,Z937,Z937⟩,Z1595,(R u48 Z2388 48),Z3242⟩⟩,⟨⟨⟨Z453,Z3469,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4154,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1794 u67 67),Z2679⟩,⟨⟨Z612,Z3696,Z612,Z612⟩,Z1375,(R u71 Z1991 71),Z2823⟩,⟨⟨(R u1 Z795 1),Z3865,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1502,Z2251,Z3052⟩,⟨⟨Z980,(R (R Z4067 u27 27) u91 91),Z980,Z980⟩,Z1632,Z2424,Z3292⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3325,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4091,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1696,Z2548⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3521,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1190,Z1837,Z2699⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3759,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1421,(R (R Z2059 u72 72) u112 112),Z2857⟩,⟨⟨Z860,(R (R Z4017 u27 27) u91 91),Z860,Z860⟩,Z1529,Z2302,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z368,Z3375,Z368,Z368⟩,⟨(R u6 Z1074 6),Z4111,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1733,Z2594⟩,⟨⟨Z554,Z3595,Z554,Z554⟩,(R u57 Z1226 57),(R u117 Z1881 117),Z2770⟩,⟨⟨(R u7 Z701 7),Z3787,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1459,(R u46 Z2124 46),Z2898⟩,⟨⟨(R Z894 u66 66),Z4035,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1562,(R u48 (R u46 Z2342 46) 48),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z421,Z3422,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4131,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1769 u3 3),Z2639⟩,⟨⟨Z577,Z3635,Z577,Z577⟩,(R Z1294 u58 58),(R u70 Z1944 70),Z2792⟩,⟨⟨(R u48 Z749 48),Z3831,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1486,Z2201,(R u57 Z2927 57)⟩,⟨⟨Z951,Z4053,Z951,Z951⟩,(R Z1612 u64 64),Z2393,Z3246⟩⟩,⟨⟨⟨Z460,Z3473,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4162,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1798 u67 67),Z2683⟩,⟨⟨Z619,Z3708,Z619,Z619⟩,Z1389,(R u71 Z1999 71),(R u117 Z2833 117)⟩,⟨⟨(R u1 Z809 1),Z3873,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1509,Z2258,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z986,(R (R Z4073 u27 27) u91 91),Z986,Z986⟩,Z1636,(R Z2430 u112 112),Z3299⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
