import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (lf 286739) (lf 15235375299) (lf 139104396091565) (lf 136353804124246)) (node (lf 102814874558611) (lf 1712209) (lf 141303956300009) (lf 102814874558611)) (node (lf 162730942431240) (lf 1567303803656044572) (lf 3244303) (lf 162730942431240)) (node (lf 12349513876) (lf 1876069) (lf 3359091) (lf 12349513876))) (node (node (lf 1695903) (lf 40136939708425) (lf 13503584176538449985582) (lf 131957099724906)) (node (lf 6241624093) (lf 14765555860) (lf 17181941996) (lf 6241624093)) (node (lf 3288703019) (lf 16980353229) (lf 3375413) (lf 3288703019)) (node (lf 105015911211163) (lf 136904835899593) (lf 3391869) (lf 105015911211163))) (node (node (lf 10537345173) (lf 129207314800843) (lf 1657386792527724592) (lf 10537345173)) (node (lf 12819112095) (lf 1777879) (lf 1153061708313116862) (lf 12819112095)) (node (lf 4228243495) (lf 17114587351) (lf 3440961) (lf 4228243495)) (node (lf 68723570810925) (lf 129207851638955) (lf 136349643374616) (lf 68723570810925))) (node (node (lf 10330573015638421454868) (lf 1695823) (lf 9445818463007429755056) (lf 10330573015638421454868)) (node (lf 2885984291) (lf 1794139) (lf 3219847) (lf 2885984291)) (node (lf 11879694508) (lf 1153043565163249824) (lf 3514795) (lf 11879694508)) (node (lf 1144019321196232862) (lf 68726792429645) (lf 128655343566906) (lf 1144019321196232862)))) (node (node (node (lf 1597603) (lf 55530505183301) (lf 9298240007368016167084) (lf 131956025983066)) (node (lf 120409073901723) (lf 16174948557) (lf 141303956185273) (lf 120409073901723)) (node (lf 102816082665643) (lf 16980353243) (lf 3277077) (lf 102816082665643)) (node (lf 170428463464470) (lf 1603336999258325028) (lf 3539315) (lf 170428463464470))) (node (node (lf 1812111379) (lf 128106595147973) (lf 140203907735759) (lf 136355548954736)) (node (lf 10805813397) (lf 12617996333166656897046) (lf 210015244632158) (lf 10805813397)) (node (lf 7315267629) (lf 69825364451415) (lf 3359031) (lf 7315267629)) (node (lf 12550750362) (lf 136355080077512) (lf 3539325) (lf 12550750362))) (node (node (lf 1237015) (lf 7315497035) (lf 141303419363561) (lf 1237015)) (node (lf 14966579355) (lf 14564384969) (lf 17249067261) (lf 14966579355)) (node (lf 12819226795) (lf 122610245099679) (lf 3342667) (lf 12819226795)) (node (lf 8523341883) (lf 1062978719843958954) (lf 109963242962996) (lf 8523341883))) (node (node (lf 101715094462613) (lf 6375989319) (lf 2023651) (lf 101715094462613)) (node (lf 3557072931) (lf 12765570287955625001034) (lf 3449251) (lf 3557072931)) (node (lf 3557187619) (lf 1859683) (lf 3457381) (lf 3557187619)) (node (lf 175926021685280) (lf 139104396091627) (lf 139650460008506) (lf 175926021685280)))) (node (node (node (lf 1638537) (lf 13758963909) (lf 1957999) (lf 136354743648356)) (node (lf 981886983818403986) (lf 5839151171) (lf 1153058409375531192) (lf 981886983818403986)) (node (lf 129205167038635) (lf 14832853149) (lf 3195163) (lf 129205167038635)) (node (lf 12416614552) (lf 130307766132933) (lf 3424633) (lf 12416614552))) (node (node (lf 84672462880915) (lf 8560262142083443769480) (lf 1080995317913600174) (lf 139654620758136)) (node (lf 2214846487) (lf 999917878962077846) (lf 141304358953199) (lf 2214846487)) (node (lf 15906218155) (lf 69825364418639) (lf 3522871) (lf 15906218155)) (node (lf 33539064504365) (lf 59930565173291) (lf 3441023) (lf 33539064504365))) (node (node (lf 5838675991) (lf 13758980293) (lf 141303419347177) (lf 5838675991)) (node (lf 8191210140627843104918) (lf 2040025) (lf 141304224751857) (lf 8191210140627843104918)) (node (lf 16040583343) (lf 140202699579551) (lf 3359067) (lf 16040583343)) (node (lf 8523341883) (lf 68727060930667) (lf 128654940913716) (lf 8523341883))) (node (node (lf 7969822190145161576584) (lf 14966989007) (lf 17114783959) (lf 7969822190145161576584)) (node (lf 6778429477) (lf 122060556427466) (lf 3178765) (lf 6778429477)) (node (lf 417811) (lf 7181459523) (lf 3285391) (lf 417811)) (node (lf 5570601027) (lf 130307900350669) (lf 128656283091016) (lf 5570601027)))) (node (node (node (lf 1679533) (lf 47833655337027) (lf 69826572574767) (lf 1966192)) (node (lf 2214830101) (lf 14765719748) (lf 208915598639164) (lf 2214830101)) (node (lf 129205167022243) (lf 2072797) (lf 3457321) (lf 129205167022243)) (node (lf 11584834534455804051498) (lf 129757741859012) (lf 3539321) (lf 11584834534455804051498))) (node (node (lf 1243022086335799314) (lf 120410416455883) (lf 62129856946257) (lf 1243022086335799314)) (node (lf 4228112407) (lf 66526426882121) (lf 140203773386943) (lf 4228112407)) (node (lf 3288719399) (lf 14967070927) (lf 3522875) (lf 3288719399)) (node (lf 4094074925) (lf 130307900137643) (lf 125354526933016) (lf 4094074925))) (node (node (lf 86871620378770) (lf 14832771277) (lf 141303419314353) (lf 86871620378770)) (node (lf 1297054836638056472) (lf 16711884953) (lf 1157564759124410608) (lf 1297054836638056472)) (node (lf 401453) (lf 17248805081) (lf 3277149) (lf 401453)) (node (lf 140200551866527) (lf 68727060930661) (lf 139650057355316) (lf 140200551866527))) (node (node (lf 10404224882845128286226) (lf 16040714443) (lf 3080313) (lf 10404224882845128286226)) (node (lf 385063) (lf 122060489179290) (lf 3293453) (lf 385063)) (node (lf 1387141674136125460) (lf 15369789603) (lf 3441009) (lf 1387141674136125460)) (node (lf 13356277955) (lf 139104396091621) (lf 125358687682646) (lf 13356277955))))) (node (node (node (node (lf 141841429446674) (lf 1613893) (lf 139104127590605) (lf 138552827412566)) (node (lf 120407060603027) (lf 62127843418185) (lf 141303956299961) (lf 120407060603027)) (node (lf 1400875) (lf 1567320846287601692) (lf 3260687) (lf 1400875)) (node (lf 12349513876) (lf 59930162520101) (lf 3391859) (lf 12349513876))) (node (node (lf 1695919) (lf 44535120437257) (lf 140203907735787) (lf 136355146301546)) (node (lf 10805813403) (lf 120960776175764) (lf 17181941980) (lf 10805813403)) (node (lf 3020251173) (lf 16980353181) (lf 3391797) (lf 3020251173)) (node (lf 12752216234) (lf 136905372803273) (lf 3416479) (lf 12752216234))) (node (node (lf 12147957909) (lf 129207314768067) (lf 132507192107241) (lf 12147957909)) (node (lf 14966595743) (lf 14564384969) (lf 1148553160883421374) (lf 14966595743)) (node (lf 7449600047) (lf 14967038111) (lf 3522881) (lf 7449600047)) (node (lf 68723570810909) (lf 1071986469458690250) (lf 138548666662936) (lf 68723570810909))) (node (node (lf 10330573011789929414664) (lf 5436465227) (lf 811059) (lf 10330573011789929414664)) (node (lf 2886000675) (lf 52233044189211) (lf 3227907) (lf 2886000675)) (node (lf 16107577518) (lf 1153043565163184288) (lf 3375461) (lf 16107577518)) (node (lf 139650795946142) (lf 68726792429613) (lf 131953878499386) (lf 139650795946142)))) (node (node (node (lf 13020446866) (lf 13490495683) (lf 8855504637150434525356) (lf 1867876)) (node (lf 120409073868947) (lf 16174948553) (lf 1153058410315186392) (lf 120409073868947)) (node (lf 129204361732267) (lf 14832853149) (lf 3424537) (lf 129204361732267)) (node (lf 170427658059798) (lf 1603340847750348836) (lf 3252619) (lf 170427658059798))) (node (node (lf 10134659219) (lf 128107132035269) (lf 140203907735727) (lf 138554572243056)) (node (lf 14832378013) (lf 12617969311018801217558) (lf 210015244632126) (lf 14832378013)) (node (lf 4094009381) (lf 52232909938719) (lf 3408183) (lf 4094009381)) (node (lf 104466155389082) (lf 136355549880520) (lf 3359103) (lf 104466155389082))) (node (node (lf 1677910035) (lf 6241787981) (lf 132507192074449) (lf 1677910035)) (node (lf 12819095703) (lf 16711885015) (lf 141304358969585) (lf 12819095703)) (node (lf 16040452267) (lf 140202699612367) (lf 3359063) (lf 16040452267)) (node (lf 516143) (lf 1071985919098699946) (lf 117659824472116) (lf 516143))) (node (node (lf 88520954912905) (lf 7449731143) (lf 2015458) (lf 88520954912905)) (node (lf 6778298403) (lf 12765570287405265141786) (lf 3482023) (lf 6778298403)) (node (lf 3557187603) (lf 7181475939) (lf 3391851) (lf 3557187603)) (node (lf 175926021586976) (lf 132507057873101) (lf 117661166649416) (lf 175926021586976)))) (node (node (node (lf 147339658756124) (lf 15369576645) (lf 69826572574827) (lf 138553766936676)) (node (lf 1286173) (lf 6107586627) (lf 2072701) (lf 1286173)) (node (lf 102816082649251) (lf 139103053766861) (lf 3277083) (lf 102816082649251)) (node (lf 16644513972) (lf 1062977070778040516) (lf 3449251) (lf 16644513972))) (node (node (lf 1220629) (lf 8560262142083443753096) (lf 1144046262788145326) (lf 139654889193596)) (node (lf 4228128799) (lf 1108007568621101206) (lf 141304358953183) (lf 4228128799)) (node (lf 15906250925) (lf 69825364418591) (lf 3359035) (lf 15906250925)) (node (lf 33539064504349) (lf 61030076801067) (lf 3539327) (lf 33539064504349))) (node (node (lf 5838659603) (lf 14832738507) (lf 132507057856721) (lf 5838659603)) (node (lf 1318945) (lf 1777817) (lf 17249050873) (lf 1318945)) (node (lf 8781505959783715651750) (lf 9371950412022486253726) (lf 3391835) (lf 8781505959783715651750)) (node (lf 69823216705583) (lf 68726792478821) (lf 131953475846196) (lf 69823216705583))) (node (node (lf 1269787) (lf 16040730831) (lf 139654621749462) (lf 1269787)) (node (lf 55528894341157) (lf 122060556427418) (lf 3195149) (lf 55528894341157)) (node (lf 3959840787) (lf 7181459491) (lf 3342703) (lf 3959840787)) (node (lf 6644342851) (lf 130307900350637) (lf 131954818023496) (lf 6644342851)))) (node (node (node (lf 13691617436) (lf 47834058006599) (lf 69826438324303) (lf 2031736)) (node (lf 4093911069) (lf 120960776175764) (lf 1711436585126035516) (lf 4093911069)) (node (lf 837765199746654370) (lf 1810589) (lf 3162411) (lf 837765199746654370)) (node (lf 11584834534455804051482) (lf 129757943210180) (lf 3187075) (lf 11584834534455804051482))) (node (node (lf 10268876947) (lf 120410282221763) (lf 1657386792662171728) (lf 10268876947)) (node (lf 6375858207) (lf 48934106505241) (lf 1153061708850118878) (lf 6375858207)) (node (lf 7449485359) (lf 17114587355) (lf 3350935) (lf 7449485359)) (node (lf 8389107765) (lf 131407411962059) (lf 1245208) (lf 8389107765))) (node (node (lf 117657945956498) (lf 14832738501) (lf 9445818464107210014928) (lf 117657945956498)) (node (lf 10805829785) (lf 16711885001) (lf 3162371) (lf 10805829785)) (node (lf 7583703085) (lf 17248788689) (lf 3342685) (lf 7583703085)) (node (lf 105015844126878) (lf 62129722662957) (lf 117660227125306) (lf 105015844126878))) (node (node (lf 10404368998033204142098) (lf 14966972615) (lf 25233924184) (lf 10404368998033204142098)) (node (lf 1368226) (lf 1810525) (lf 3326221) (lf 1368226)) (node (lf 1387137825643986964) (lf 15772442819) (lf 3457393) (lf 1387137825643986964)) (node (lf 13624713411) (lf 132507057823949) (lf 1753174) (lf 13624713411))))) (node (node (node (node (lf 1335443) (lf 55530236715075) (lf 139104127590573) (lf 139652339056726)) (node (lf 120409073885339) (lf 14027448521) (lf 136905775456441) (lf 120409073885339)) (node (lf 10994520702001000833058) (lf 1810651) (lf 3293455) (lf 10994520702001000833058)) (node (lf 1482900) (lf 1603340847750594628) (lf 3424627) (lf 1482900))) (node (node (lf 13825851550) (lf 12101460469257547055112) (lf 132507192090831) (lf 138554169589866)) (node (lf 10537361557) (lf 1761367) (lf 16980476124) (lf 10537361557)) (node (lf 7315234859) (lf 1826911) (lf 3424565) (lf 7315234859)) (node (lf 12752216218) (lf 136355549880548) (lf 3441021) (lf 12752216218))) (node (node (lf 12147990677) (lf 981897982156300482) (lf 132507192107217) (lf 12147990677)) (node (lf 10671579287) (lf 16711885015) (lf 141304359002361) (lf 10671579287)) (node (lf 11879702699) (lf 17114587343) (lf 3547567) (lf 11879702699)) (node (lf 1564735) (lf 1071986469458690218) (lf 139648178307096) (lf 1564735))) (node (node (lf 10330573015638421454856) (lf 6376005711) (lf 679987) (lf 10330573015638421454856)) (node (lf 6644129827) (lf 51133398278171) (lf 3350935) (lf 6644129827)) (node (lf 434227) (lf 1153043564894748832) (lf 3391845) (lf 434227)) (node (lf 4094042145) (lf 110016382146554406048989228) (lf 136351925076026) (lf 4094042145)))) (node (node (node (lf 4899151881) (lf 13758931139) (lf 9298240007368015970476) (lf 128658162139236)) (node (lf 837756402579759250) (lf 1080978823360118984) (lf 1153058410315055288) (lf 837756402579759250)) (node (lf 102815948431523) (lf 14832853197) (lf 3473689) (lf 102815948431523)) (node (lf 170428463366166) (lf 128108474425541) (lf 3375481) (lf 170428463366166))) (node (node (lf 10403094675) (lf 128107668906181) (lf 140203773485263) (lf 139654083887216)) (node (lf 14832345237) (lf 12617996333166656798742) (lf 210015244501054) (lf 14832345237)) (node (lf 7315234853) (lf 69825364451407) (lf 3424567) (lf 7315234853)) (node (lf 4094124085) (lf 1925227) (lf 3383707) (lf 4094124085))) (node (node (lf 47830433718291) (lf 6241755205) (lf 132507192074417) (lf 47830433718291)) (node (lf 14966579351) (lf 136903762043081) (lf 17249067257) (lf 14966579351)) (node (lf 12819226791) (lf 140202699612319) (lf 3424599) (lf 12819226791)) (node (lf 516127) (lf 1941613) (lf 125356405981236) (lf 516127))) (node (node (lf 101715094446217) (lf 7449862223) (lf 17114800375) (lf 101715094446217)) (node (lf 55528894275619) (lf 122610379350219) (lf 3547567) (lf 55528894275619)) (node (lf 483379) (lf 6778806339) (lf 3309933) (lf 483379)) (node (lf 175925887369248) (lf 132507057873069) (lf 125357748158536) (lf 175925887369248)))) (node (node (node (lf 1417373) (lf 15369609413) (lf 62129856929839) (lf 139653278580836)) (node (lf 1946378261) (lf 6107586579) (lf 208915598770268) (lf 1946378261)) (node (lf 129204361715875) (lf 139103053766813) (lf 3211553) (lf 129204361715875)) (node (lf 16644513944) (lf 129757943210210) (lf 3473785) (lf 16644513944))) (node (node (lf 29139004497941) (lf 1663051) (lf 1144045712696787118) (lf 29139004497941)) (node (lf 6375612447) (lf 1108004270018969750) (lf 140204310388927) (lf 6375612447)) (node (lf 129754184655018) (lf 12913288357382577569822) (lf 3391803) (lf 129754184655018)) (node (lf 68723570860085) (lf 13355938164705535475786) (lf 109961363914776) (lf 68723570860085))) (node (node (lf 5838725143) (lf 15906480331) (lf 141303419347153) (lf 5838725143)) (node (lf 2214846489) (lf 16711885001) (lf 17249050865) (lf 2214846489)) (node (lf 1450033) (lf 17248805085) (lf 3440987) (lf 1450033)) (node (lf 8523341855) (lf 68726792478797) (lf 136351522422836) (lf 8523341855))) (node (node (lf 50031738724379) (lf 13893198023) (lf 2039929) (lf 50031738724379)) (node (lf 1368103) (lf 999920078253801626) (lf 3244301) (lf 1368103)) (node (lf 1482805) (lf 15772459235) (lf 3375473) (lf 1482805)) (node (lf 6644359235) (lf 139104127639757) (lf 136352864600136) (lf 6644359235)))) (node (node (node (lf 148439304618014) (lf 113263121064130) (lf 69826438324271) (lf 2064508)) (node (lf 6241394717) (lf 14765719700) (lf 1711436585126035516) (lf 6241394717)) (node (lf 1053944579064422562) (lf 16980353229) (lf 3195179) (lf 1053944579064422562)) (node (lf 11584834534455803985946) (lf 136905372803301) (lf 3219847) (lf 11584834534455803985946))) (node (node (lf 10537312403) (lf 129207314784459) (lf 1657386792662171696) (lf 10537312403)) (node (lf 10805829787) (lf 66526426882073) (lf 1153061708850118846) (lf 10805829787)) (node (lf 4228243499) (lf 14967070879) (lf 3375425) (lf 4228243499)) (node (lf 8389107757) (lf 131407411962027) (lf 128653061865496) (lf 8389107757))) (node (node (lf 18143619768341) (lf 15906480325) (lf 9445818464107209818288) (lf 18143619768341)) (node (lf 10805813401) (lf 14564270233) (lf 3187075) (lf 10805813401)) (node (lf 925745) (lf 1153043565163249872) (lf 3318163) (lf 925745)) (node (lf 139650796044462) (lf 68727060930637) (lf 125356808634426) (lf 139650796044462))) (node (node (lf 102815008792731) (lf 16040714439) (lf 25233924184) (lf 102815008792731)) (node (lf 1425575) (lf 68725718605901) (lf 3162383) (lf 1425575)) (node (lf 1387141674136010772) (lf 15772442787) (lf 3482023) (lf 1387141674136010772)) (node (lf 15235326147) (lf 132507057823917) (lf 128657222615126) (lf 15235326147))))) (node (node (node (node (lf 1597587) (lf 55530505150531) (lf 9298240007368016167116) (lf 1785946)) (node (lf 120407194820755) (lf 16174948559) (lf 141303956185305) (lf 120407194820755)) (node (lf 10994736874783114616866) (lf 14832853197) (lf 3326223) (lf 10994736874783114616866)) (node (lf 170428463464486) (lf 1603340847750594596) (lf 3506547) (lf 170428463464486))) (node (node (lf 1543675923) (lf 12101460473106039078920) (lf 132507192090799) (lf 139653681234026)) (node (lf 14832345243) (lf 12617996333166656897094) (lf 140754468831452) (lf 14832345243)) (node (lf 4094042157) (lf 52232909938767) (lf 3522869) (lf 4094042157)) (node (lf 104466155389082) (lf 131957033566408) (lf 3473789) (lf 104466155389082))) (node (node (lf 810733705035423890) (lf 1053955576194228418) (lf 132507192107185) (lf 810733705035423890)) (node (lf 12819095707) (lf 14564384921) (lf 141304359002353) (lf 12819095707)) (node (lf 12819243183) (lf 17114587295) (lf 3457353) (lf 12819243183)) (node (lf 516155) (lf 1071986469458493610) (lf 102266661453876) (lf 516155))) (node (node (lf 88520954929301) (lf 6375989323) (lf 203416228479026) (lf 88520954929301)) (node (lf 124256223805603) (lf 52232909905947) (lf 3416479) (lf 124256223805603)) (node (lf 3959857203) (lf 1153042465383121056) (lf 3424613) (lf 3959857203)) (node (lf 175926021685296) (lf 132507057873125) (lf 138550948364346) (lf 175926021685296)))) (node (node (node (lf 1245321) (lf 15369543875) (lf 9298240007367613317292) (lf 131956697071716)) (node (lf 981871590655615122) (lf 6107619411) (lf 1121531562716496056) (lf 981871590655615122)) (node (lf 129204227498147) (lf 16980353243) (lf 3490073) (lf 129204227498147)) (node (lf 136901614280857) (lf 130307497681093) (lf 3408249) (lf 136901614280857))) (node (node (lf 10403111059) (lf 7969930299079227113608) (lf 140203773485231) (lf 138555109113976)) (node (lf 1302559) (lf 1108007568621101254) (lf 1720444884026638398) (lf 1302559)) (node (lf 11879686315) (lf 69825364451359) (lf 3506487) (lf 11879686315)) (node (lf 8389107771) (lf 61030211084331) (lf 3408255) (lf 8389107771))) (node (node (lf 47830836387863) (lf 7315628109) (lf 132507191877809) (lf 47830836387863)) (node (lf 14966841503) (lf 1777865) (lf 17249067249) (lf 14966841503)) (node (lf 16040452263) (lf 140202699579599) (lf 3490135) (lf 16040452263)) (node (lf 1040447) (lf 62129722712165) (lf 1474612) (lf 1040447))) (node (node (lf 101715631349897) (lf 14027448523) (lf 16712130775) (lf 101715631349897)) (node (lf 3557138469) (lf 122610245001371) (lf 3383707) (lf 3557138469)) (node (lf 417827) (lf 6778806307) (lf 3342701) (lf 417827)) (node (lf 5033730115) (lf 139104127639781) (lf 1638472) (lf 5033730115)))) (node (node (node (lf 1679517) (lf 1026932878649893058) (lf 69826572574799) (lf 1917034)) (node (lf 6241361947) (lf 14832672917) (lf 208915598770236) (lf 6241361947)) (node (lf 129205167055019) (lf 1810637) (lf 3277089) (lf 129205167055019)) (node (lf 1531963) (lf 127558718603460) (lf 3506553) (lf 1531963))) (node (node (lf 1243008891927830546) (lf 12175256455500821782594) (lf 1974385) (lf 1243008891927830546)) (node (lf 6375596059) (lf 1777753) (lf 140204310257855) (lf 6375596059)) (node (lf 1433647) (lf 14967070935) (lf 3440955) (lf 1433647)) (node (lf 68723570860077) (lf 13355929156955920744490) (lf 117657945423896) (lf 68723570860077))) (node (node (lf 118207768879251) (lf 14027432133) (lf 141303419314385) (lf 118207768879251)) (node (lf 2214830105) (lf 14564270233) (lf 17249018097) (lf 2214830105)) (node (lf 7583703087) (lf 14967054545) (lf 3490139) (lf 7583703087)) (node (lf 140200551866543) (lf 68726792478765) (lf 138550545711156) (lf 140200551866543))) (node (node (lf 50031738707987) (lf 14966972619) (lf 25233924184) (lf 50031738707987)) (node (lf 319523) (lf 120960977551514) (lf 3260685) (lf 319523)) (node (lf 1387141674136125476) (lf 15369789635) (lf 3408241) (lf 1387141674136125476)) (node (lf 6644392003) (lf 139104127639725) (lf 139651399532616) (lf 6644392003)))) (node (node (node (lf 1433759) (lf 117661570228418) (lf 13503521126143666798638) (lf 2080894)) (node (lf 6241361941) (lf 14497120404) (lf 140754468831452) (lf 6241361941)) (node (lf 1417261) (lf 16980353181) (lf 3309867) (lf 1417261)) (node (lf 11584825526706189451290) (lf 132506789388489) (lf 3375485) (lf 11584825526706189451290))) (node (node (lf 12147925139) (lf 120410416439491) (lf 1657386792661942320) (lf 12147925139)) (node (lf 10805829783) (lf 66526426767385) (lf 1153061708849987774) (lf 10805829783)) (node (lf 7449468971) (lf 14967038159) (lf 3408193) (lf 7449468971)) (node (lf 8389107741) (lf 131407411765419) (lf 131951596797976) (lf 8389107741))) (node (node (lf 48930482233365) (lf 15906611405) (lf 9445818464106941382832) (lf 48930482233365)) (node (lf 88521290514584) (lf 16711884953) (lf 3195139) (lf 88521290514584)) (node (lf 132503030849709) (lf 999920078052524192) (lf 3342687) (lf 132503030849709)) (node (lf 139650796044446) (lf 68727060930605) (lf 1523770) (lf 139650796044446))) (node (node (lf 120407194837147) (lf 16040845519) (lf 25233924184) (lf 120407194837147)) (node (lf 3288653861) (lf 68725718605853) (lf 3211535) (lf 3288653861)) (node (lf 1507509) (lf 1053967672365564066) (lf 3506545) (lf 1507509)) (node (lf 13624729795) (lf 139104396091597) (lf 131955757547606) (lf 13624729795))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc4e25184a1080a0c4a3a7c36f06da137a3a6c37507291a0629585af031212b4024868083e707cc2a9474b8c1e104c306437186e2140a3a4c37d021e0f123a3c37507e60e62113c00d044d0e2e078838a8e8b09dc38141b182ce06c2286c5470a191d0e19280490d291d0639d8553052b0a54001473f858a11bc245473d8826191a18ac3150b191cee1b882930aa51ce63978628836306c4077c0ef02ed1cde14c8391094d1cd633884a88e6713b42d94731873a0e52397c15d03cd1cb60e881888e570a3c36ac5530da91b4e0b385870b6216cc292852d09da07240d686d30e011ca603b864e8e4f0fd42504571835a15c2392c16d030d1c8e08583c68e4309c413d82308b5b071c0d781e68b4717840e3819a855b0144156459d87f6006c10a8398829f052c0a780e68b370fac1e145938b26189c1e986148b27189c2c486148b171c141e983848b130dac1c2458783a212b22c2c37b08d502b614f80ad0531160e1e1855d081d1606078866c85db090c11e82ed042e0a622b8c16701e205da2b0c1c703cd123e16a83a1091d15761e18131079514ee31c8375042a09141e140138a76004a00ec55d003913de2b884f689c715c427140038b16000a28ec59d0a39146e2cd851a8a07164c28145538b46160a2a8c5a30aa514d62d1853489f716b427d45458b5a154229cc5450a71155e2b085568a9f15842a744678b12119a282c58708cd140e2c2846689f71604233401d8a0a007227bc5030039004e27d801289eb13d400944e389ee004a001c4e3000519961be866483bf11bc0ef470384a21c0a38fc24105e115d62ba84aa8b43168423d471d82ee14962c985248ad7168c2b545a18b42163a38dc0c903490fae1f583ed00351c6608881a289fb13f400e471788e20d0425f471583861262389c09f02f113e6009855d09f11c461e8849689bf137c001470f806605e2232c4650db116862d185a1092d1c3608c81a2881310f424b86870aed0fee1fe83fa880f101c00c84088cd3005c00a840a83bf032c067866883bb077c00f81dc83ab075419984ac8caf195c0bb431d863a0c7c00d470b835e1782384c16d038e061a2c1c58308cd1a8621581d709790b3623782cd0d411c1e162829c8e0b0dac30b44fd8b3613f2381c1fb048d1c060b381768dff059432946fd87a61252220c15d08811bee1e683988df304640d445678b26159a285c5930a151bde2d2852d031114c62a285308deb0f040d5457d8d4e12a22bdc2bf08fd088e2be857a8203088c08046f388e20aba1c9c39f07251bc623884ba8a03140400e46ef86ea0e62376c6a50d131a2423b46a587a212521dec1a3077a11aa341c1b5093119ee237868289df13bc35245ab8b5219ec0bb45758b5616b42ba46eb88660f0a374c6bb0931139e27384788dcf1a6c2d246e586fa11aa371c16502ed064e0c9804303290dfe1bf846a8dc30f341c2452d8b2614b2297c54f0ac214ba1bfc005000e0dfa36fc15d08791b7620984a888fb11f41c346db8cb20e1a36cc05105510c2618484a289df13bc2d586b88a87131c25044ed89da150a36bc16d03111b562c7847e8da7061c07f81e68da3135424f46cf879a1292366c3d3092d1b2e1b583cf07090886110806289bf167426f44f389e6007231ec165031100d601a81788b23059c0d6817689e313c400944e78c7a164226ec4e70b42190a26dc4dd09b51b260dd84988d8f128c250832307fd1b162cf831589de16ac3234313862a0c4a293c2dd06c9141e293850708f11b0e2d884e908ed151e2be85468d83084c15146bf839e12aa35ec18f09191aee33b859e8cc3108c33046b9839e12b22a6c5930a99152e2d6854a8d6f0c6425146b586ea11aa359c30f09491ac60d7819a8d5f0a5c0c2450789da1662272c01d09ca141a356c1b503351aae0fc821c87f70fec00d46a9895a1a9e2d584ef0d4b163423c44018cee158a1c9c21307250ffe1ff84008c7718ec29246a3829a0092291c5a30a4515962d185648803100400d450f8ac2143a350c3a309150e5e10983968d3f0c5c34ec211053114a629485ad0a791a6e23c84e989d2164234cc5910b26150234bc4ad04da12aa34ac46f0cd114462ce851084d70a9c13584a88d27105c254469189de16ac2564519835e1262275c4eb0a311a3e18c868d8992128a345c405003519fe238867e8d13163c343c5a30b411a16162848e8d070b142464681864a0aca33fc34105820aca33ec30505e519ee27685268cf3084c18c82988cef16b42d5447d8cb211f233ac1990a6713bc299467385aa122a338c54d0b2616c232bc6570a4519be26b848a8cdb059c0da81768303010c0c781808cd711b426682df091919a616282b28ccf0e5c1ca825d07fa006a331c27d0cc5199608c83ca876b0dac1e983b48cc70544012466188da132c25d465f84aa04c400d465d84aa0bda32dc37908d519662b286578b46163a320c641000519560d280cf05e515a627585688ca701440c44651896e11aa189c313003513fe0a680e689e713fc270c01309c213ca26dc4db0005193e001801309b6166c278464d8b5a14a21fbc13103450fd61fb83f50035192e120864986960bc2323c1d1095519161ec86438376125a320c01d09be167427f463f89fe007231ec4950c7713a42d2463983fa07ec1e14637807e061231ac043053d) (q (ReplayFast.packedGroup 6 0x2140d441b78042008c0f141398b3213b42c78687037e1f0c24e40e38b3213b42c6864d0b1e14d434381af02da14643de81b70e4a066c0cc824f012e0f44278813901c6146a3f3c42909751f96146835c8fc7125435d86b88fc304bc0b047df85960aba27fc243011613fc00547dd8f7a1aec2c347db82da171a3ecc02f01191f4625f87d109751f5e08b81a28fab10b425d47d382a210c23e8c0cb0cc50ebe1e783ae8b170eb42c547cf814a006a3d5c2c10e7107fe13a81fe871f0e3c3d542bf805e0afa3e6c5230e011f2e0d785608f9306d424b463b837618ea3e3c1af0f7a05042b0465781e2195a36bc1c70dad10862b98420808f001c023455f8abe11e23e2c3e9094915d620985750dbd16ae0788165037616ac32141ff83fe08723e1c09d03d114ee29d83988f8306ec0b281788abf163433b86be89cb027c2ac41ed895a02e605c82a882b713b40f6415782ae056a19ac4e50abe0cd21efc1bd07be1682135c54b0cee09aa3dfc08b05e51ef60d7849684db06f40f3426584ca09b421d47bb83c6068a3dcc1cf0ca51ede12182f08f6b05740f647b3811606a23d8c3d3070d1eb61ec87ad07091ebe04582f68f5b15a42d384948f5707f43cc47a98aa614ac32940f782de03dc34546938cee1a4a3d3c04305391e96118821f04651e8e19286b88eeb18e43ba457389ca15ca27fc37d09fe068a3d0c18f001d0a56162829885270a4c14a479f85160b3c1ae479d860a183a09dc4ab0d2e02d409d863e8f37004c2b783e487070e0c176465988f2196436546758cea0bca0d3c5fb031201442dd415b82b613ca053c0a7034d1e6612e82168f2f0ca4254479585ae011a3c9c2510489195e0b2865708f10a461328290893f01140c242ab8992127a134c2ab04d20aa2030c05100c11e461d186728f1f0ca436e478d851e0ca4154478b865212b23c4c2f10f0f09fc1e144c3885a0d2c26140b5816602d425647858986112425f440982ba06ec20441418d0e14fa09cc1410272079a3acc3750eb11e0e1f386ee81df06e4077477d82a2078a3bdc11703ae06aa3b5c1bb039e05942d885b30a4a14b42768177030e1d9e07f86998376079a02ac165039a01540c442a788f61a640f4421b8662086c1534757882612aa344c6890d9118ee31d84968e83106c27e473783821dea11bc30f054107be0f782368def0d34178409b83d6026c0f346db867612fa369c1b50b411a2e0e781868d0703c436d8478890f0d8c243835e8ac305742b0467584ee0bda307c2c1053918261f983f1003515de1d182328a6314c4233453387ce0e52280c0dd06cd13de1458230843f07e410f4463826206a21d9c1cf02ca1bdc32143af86d6104c1c286df0aca15da1b8c5670a4a0cb61c382ed88c605da171c50d060a1d7c17982ed05ed030e06180de857f031402c4291817618fa0c5c1890282062a10cc29104320aaa0e9c2b504f61aaa09fc2bf05761802091c4d5094501ee0708123020d00761d9807b05c600740e4813f09ee16a209fc1d30ce9007617181d105a2007205bc5370b620eba00ec1b502ce0cb42d2859f0a4a14cc33b866d02f206c40cc819b09561a5c0748033005202dc09f8501003a000c286851f0c12041c1738370865b06d4341867506521d5c2ff42e38f0606d40b381d1095a16c42d786870a6a1a0c24b872d0332066c04b824f09f215b427a852502ce160433683e501d20ec43a0855883a70cbc19681b502ce1a0c0db82e305fa0bfc0cd84e10a7218fc2d981d2875f06641d784aa8a8b167c2a282e88a3b14e42d443b380f6059c36983b30c5607240d6868a87670b441d9851d0a4614fc3b3451d82ce06b40bc80330e710ece16881ad0392134c0b383090c120cb419783290bfe183c29085230a6619dc29f8199033612ac0f382e7027e056427d863f0766039428e460f89a611bc24585710e6e183a286c3050539089e2868226863f0c7c251473786321cda200c6cb08021b7203dc16700f51a2e3b5876483a7074c20c84aa8807100c345473986320a7203dc77d00f61e140e487388f0b11e42cc84f789da1d9a03dc1670c5207240d684790b1e163429185350cee06c42c881790336066434b84ab01d202dc0148095027e007427b863f09be147c28981070e7601ea3c1c1c90eca1ccc25647398e7206b43b5c5410a7e14f429285350cee06c4380819b0ed606623c0c2c90cf11dfe16783050ea51df60e484ad0b6216cc27484ed08f21ce60d68738836f06dc3bdc3df092d1de609684968eef07ec3bac251042d1dce3af82a087f30c3c1fc84a48ee30b0c14c42c7858e0a723b7c30f05391d5e0b382fb05c61c1c0cd80330ead1db629281788ed71a5c25580e9016e04fc31f84130a3918ee31d81788ed3084c14f476783921d960d6872e8ec70b543a947618ec20bc228dc51b020d089600682248ec3032417b475f814a00b402341b382ce06ca3aec3ef094906ce0d987128eb7093c270451d8a3a041a3acc3ef073100d60b381b300691cb60db8497024a06620cec16d0e5905ce0cc819d02e601ea33ac167036a1a0c24b824f0cea156404b809f03361d5e0bc85250a6d156618084e30ab11d5628381788ceb059c33a439b84260e6a3a9c2130531193e38081b101d2193a3a8c20f053119d60d881250cea1482135c33104d510162e884130ba5) (ReplayFast.packedGroup 6 0xeec00d425b86760bc412d825700e6061430e85a30376173a2d1c61b08ee16842c785350d620f442f0816d0b451ac62f1816d038e1ac212dc33b099e096c21184c0896b12d4012482d871a11aa12dc70304b60d2c260402b8056002a415c827047a08a41e2810b1051209e1e1814b0791209632385dc9043161c2ef472382f2174a25ac42f078308a400543bb885e042c1e24349866e0aba137c7230eca159c14e425b84f21c0a062c0c5074908b60da819e84530df408a83c4818b0c1406240fb80fe021c41240c584de096c1d48229045a03ec1e0876107760a7406283490969031617980a5018a0ac425a43c181f6096c1d4822d0422209c14e40fb84b61fc412d83a9045a0024108829d09660904415837d0782208401280fb0036057c0a94827867a209a415c3c5022a20a40858024905300f400d4825904a006a259c2f10ace0bda137c305075208ac116825b084609bc23483c3078a08f414e882709661ca2413c2f30f9e00b4412c749001509be004825b0f0a0d3421184bd075208b4235837d1042084414e801b04ae09bc1e082f69047095c0c24821853a00f601e800a8fb705943ed481d8eca1dbc2b3c0c904ad096e359881d0406096c19285670c3d1ece2db82b90b69159e30d84790b1e16342b286770c3a12b40e885dd0b1617821d7c2f506be02f4351425b8c3a080c39182fb075e16942b384e90f66182a10bc777042e096c178481f8392178240ec3a9045a08ac19d84cf060a0d723d9c58b0eeb11e4311472385e211640108702875f0ebc24c86fd0e151c7e30c84130c2d194610583a88c730afc15845c386fa00c22b1c6030bae1bfc2e1451b88460f1225ac47308d500c6018800a875f14642ee416182a20582004c3050011051e0a4814702690dfe1d7860a83c3159c1c2860a823719440948111078a12d435a40098236146c00481e282370cec2b1400982360dfc00481490f6607822b1c00906fe046c3df87b7001507860a886390015046e08d851b06fe0e3440781e10a360dfc08d838d0ca2203c38f80248237146c08d81da88b30bc4179877704ae158a08dc00906fe054408d86390eea08f4005822d08b20a72348c76d0b6111660a381490d21046e0a8872302350dfe004837f08b2083c3b2881b8116002a354c7bf0d520bc213bc02504ee1eba2eac5e50c4618bc314881b0ba920662ef8167036a02dc3e4480b88f21ab62f2880b0c61101620285d88bcf179c319801d0bad116622c81dc8d2300f4348445986fe0e34328845886ff0dfc004876501161aa404281a10a361ab40f181470016083434846ad86760bc2354c1fb00151a8e17a825705390dfe1bf81dc86af0d5c1ac845c86ff002422c84b706fd158e116829c86ff0dfc0fe846a86ff0dfc00544898bc217742f286590bc511663b280c705e21c0c01181da84df116409a4257805a1ab20b1c25708b900260b1851b004a1a8c1378819001109be1bc881680131a8c0b1851b004a075c3b284a50e060bc41928085028e05240a881c50406158c004861d0c3e12b430585b10ace09ba004c0090912207435483a6903b0e8c22e8257042d1226244817e8ac71a8c25281630e060bc4192851b004a075c0e282030ac6186a354c2110d2304d400d4593837616822b1c5630d5218ca2b1c4790ac6163434885928d47058c28d802502921a8c40e837901cd207640c801f103a08b400287650d5a0a7240ec01f0012001410b8017011a1d9240dc3d10f9120661be880e902f053408980e6902b075c409c1d90049204630a86270cb218b21d7c619075e185a407c15102920f12405c01d0ba9158e2b185690cee165425684790c611ab6052808c82c7058c33ac0230042076a324c1670d59058e01186750342202c0b1426f8e0a0e242c580f10ba1058e0b181b700120d2c324823904de085c116880d899e0d720b1c0230cea06840b1880b86f220220b1c675010a06841d3821102c5202607e80e68e0b1c1430548039006039a0b1c01b0046058c09a46c38d8612b2365c5f90bfe1b2c2fe48078baa174c2e886590b99049e0938558900b006c11e859a900705340f147658cea1c0c17b472988ba05143f0452788d2166c1f587748a3b0a2c293407580ea1ca2204c3d1081105060a0876488b714740cd435586b20d5414c4161828e1172099c45f08b604cc0b048018036085414c47ff85a61ff618b829c86170cf41854741883a1d023adc163080e04d234cc45908a204d2094c2f305e2021411e801a813b06ec2a085a50b621a640f486430d9204a409d809d0eb51f7e23787de81870d9c061835c8ff7134c35b40e3838e038a373c6e70931045608a80248ff3100c252445788ae0d820c9c17f032606123fbc4d50d8d1fd6047801b018e1fce08681a28fe310943f7c42700490c36188830d00351ec61b587b08fdb0ddc1bc800a8e2f073c31646f3839e06221cbc469072d09661b0836504b20a32071c0e308f1198e1a087170de2076433186f2859b135c16647eb88fe071c07142b38566016601580588e37033c38d4317862e0c6c00d411b8786046c1e347d988d212d41e147278846166c1e384bd02370df40a4811a8647128c1918726861708f400d830b00fe0bca164c36106c60b2414640c5818a1f6222ac36108aa0d7a3f4c0a901bd1c961e885d08a37033c06382f2893b))) (q (ReplayFast.packedGroup 6 0x1a1c07141ef8c4a17440dd8656832b06540bf401980320fac0f78085016e0fb4188824d0c960bdc1a682770486009412dc1d70e1a002a0f7c01907d20f3423c858f0d0e177c3de861c83b71164094c29b05e5006609480b7067602dc17780190846064c0f784bb098211a440787d9078a090c12d81da85df133c05b429b84ae0a8212dc2fb08f2163c34381270c3904a605b82ef061a04a413b849d069a0a6c0054019802e006412d449d86f6090c37a42ef816e108c08883c5078e090440a846905de1e12224c0150f0d096e12d84490035076e25b81db05e5015e02b800a889311a411e872683b703ec0d081da884f02c406c40eb8082143205bc0b701d60e92212c55d049903ae075861e87f305240d243b7822206a214dc37d084a0094213822884db099c11e83c884cf127400d40eb81d6186a09ac11102690936186812883df0c3c3e240eb89de02dc1d480eb064a0b3c182867d0f3e115c2d187b708a2112405180bd0012037c114829b007700ec00541bf834a068c0428111003505662cc84ed0b1e1a1c0df87c3093104160ac826c81d702dc1d4870501d618343ba858f0aca0414095c2cf0ca1041610186e1001103ae05b84ef0c161c1417084790b1e03ac3fb861c81d70f4c2b286870ad61ec42c586fd0d9a04ac075824d014213e4009851f0a9207bc1da83b7083a06bc08241ef84ce07ba18ac0bd0146037a16cc3050f3d038e2e7860b03761b3205bc61f016e0bd43ac861b01c60c5405b86370806021407183ef0c3611e42c6867707ee07140d240e387f202de05b86a305b2038c31846a38d46186a31ac2d70c691a8e35182d9016e0bd418a86ef0c120fcc3c343158bbe11e438f83148d470b6405b86a28df71a1c37d87c88f0f01143f940b7816e0f9c3c34789836a059c0cc40b78c3e02dc30e44dd860a1c9205bc2d9016d103639285ba816f186c23c858f09d21a1c2ef861702da07440d780b7092d0bd61c8800885b318dc16c86090c3611e42c686770622187c04286b9064a0bd41dc81a885b3064c16c43f78e3e12aa16cc2d90c6e0e441d583f7081a005c12a825f0f5e1e521fbc61f0f120fda16cc63707fa0fec3f3849f064a0f3416c87ed08f213bc2c7863309ba17623f6c1cf0c611f9e042830d05e50b6630f82d90c351f2e23487cb102a133c359c34b0fcd18de359861f0fde1e7431b87ec8fe70c34150423b85e60bc4042823b00351fbe3c4879d0f9717743f647898f12186a3cac30d05421e5414c479d80120e623c4c1c505b11e1e00486ee8e67203c3eb4425848210941e14651860a0a622eec08b03490ce63f6846a847f08fc01242d988f213a42e7809d0c3909be012808905f1083621584c080130c140044109821a06aa004c009021217720fec2d90f4d07861688456828b1c140f04109801204240a2415f871616242e84145841e082c1d34109801207ec0fe833d06720094413814502120e74168826e821300240fd833d067200940a282f7010a135c084820d0036057c09a45dd83f60bc222bc45706bd058e0e385dc828b058c0044109828a04220b1c20f0ca10426084814b02c6006a37ac7610f0e209c012408388da12fa004c6f501060024399879d0d511cce3a287610e66068c089833900491bd604180090dea1c6409446f58012020c386878885df0bbc37a4277869a022c3bd8276889b113409a47b38e3e12a23cec7f305e20bcc128808500351e2639982ef03491cce3d7800a8caf188c30686570ba1039e08680e68e17104c2be44b383761c4208cc119035512062f782b90bf50e3619d880c84b7108c402408381060b44286838d060a096c1d187770965096e1c683a704b61c2c04182d10a1a00fc02283050f4e08ac06184810dd61b940054183890a060a1c6c38d01060e7412d870b8c3e1a8e35185de8dd712cc3b287030db7008412b46a3803a173a138c28d004209c435146c5904e1e1c375438d81060e34235848502fd096e041800904b51a9630585710b9d096e23684cd0db506763628518824f12640d786c90b8d042e0d781bb0b8d0316062861c81070c1404140c58932125438583d10a32178a041c4a504b60314041810b024e0e7c352861b0c3e067439284790b1e13a434385df0c3a185c2e781d11031067630f85eb08ee163432685df0bf616ec028819c8bd71ecc09f82bd0bd51c9616987a6824f020c12d81268d4b1e7412b8764824f0b8435280e30326049a2f3c3d10879049e40585e70bc210ec2c785950d0e088c09346a58bca188c31786310c52191e20986470e661f2a071c5e90c5a038c319443b8bc600742e9412787a21c443528413087a10ec050824b024d17862f0801d0ba100be017800a8b3b1c942e94357838e17a2085c08300421c0c3b04083821603141c680830f11042e062821510621e22041c7870fde1e1c11483c5004a002c415814502160a741ab859d01060bca418c33d05e603ec05e844908960d8a3c4c789075520be02087fe8f13084c062478784821e2237bc2410f0d1ac60d985588b47090419c82f084b7129412d43bf8bf61b642dd415b82ba056c2cc4107833e066c09e810684b7096c1a680c50b46007c1c686f705e6094404380fb00160efc40445a3869a008425ac70305e1096e062838d0012085419d82f304ae143415b825b0c9612d41ddc0250106) (q (ReplayFast.packedGroup 6 0x6600c806b0676133c16c4073801e08ca035c33b003219f4167806b005a1432035c06b06760c14178823d00321dfc184867d00e61edc32582cf011a096c00580bd0dca0d8425880fb079a0282046c025003e10bc046800b06fa043a03fc07f0b99023600f81170119043e00b80150b06103c12183c080d70064182833b059e19f43bf830905e2101c087870300120084142827506be08c405180df00d61432087c12b0031022e0a584b9034501fe0b186348033022c00c842303de0cec182867d04ee133c32587b7041a12ec0a38469042e0f9c08e4019860a0cec0f780b70116006403f810e8033022c19d81ef04ee0c14325811900320c24317867d00e61edc2f28025085e043c1ba84b50239043e08c801906760c24317867d00e618a40f785e50c220f641d440878c120e5203fc7b705e601fc04386090471006619d808b02320c140878423099e006410684bb08d2046c299812882370fb4126410f81160cec18287b70cfa043c100811b016e08a4182811b0676208c33e411b81160cec178823d049a06fc1f9811a8403043c045833b060a1edc33e81ef016e0804114c229010e0fcc11cc66b0015080619d81ef0cfa095c28682b7016e0c24100808a821f022c182833b0f6e19f411c801f0452021c005810f06fa202211cc33b060a07bc094808a841b1edc17882f3047a01fc1f580fa82531edc10b812883df022c08b826f085a090433281ee840318642ef861d084a16841e683d90e9a182a062c3f50949028630e83a90bbd022e19d830505e207fc04584710691022e08c861b06760c1417882350612022c05b80a109ba110c06284cf062a0a241438703048e11240a38201003610441cc847b0b1e15ac30e860b076a185a062c4430c3a177c06287eb0c410316221861d018a177a089c5ff061616fa062c619035e0f442d040a181160cec18282f10cfa02842678315050e1c0c0a3842b05de0d84169877281430c2404582e101420adc08985df0c3a18842e8847907be1b4c2c780c507ba047e29186b08227164c30e40a1860a143414b8298811717bc30b833b0612083425f84dd0c3a0b84045844308f6163c2ca86870446110c08f861907a21bb438880a10ab20a0c1a5408b867619f4042808901160c14178823b003608e4089800a841b19f4044830505e2133c18a8289050e091c11f81d704190c56267867d060a0e341b182d3062912fe30b833b060a19f417880890ce6021417084bf023e11e42c786870a46173c32186c9037612cc0b283d509ca1c8a2c9c6190b9e12041e88592897f006c11c8113097d19ce184861c8cd70de41ca465f8cbe129225ac3cd075103162c78687018910962e781b50c39044e0128113102a068a1c7c0410ff10c26264830886f706ec3aa4119899a04621a5c4410c3109e601982fb053907be1a5842d048207bc17c837b103504662368279071e0464212833b097510962168814871f11b4168833b016e122a19cc777078e1ddc1c783ca84f311b425a802306961acc04184bb04f20bc417c830d084a0ce40d083090eb5109625a834b08da1acc212465d8a4a195e35285de896b0c141dd833b096919461d086728c6f173431ac5f90dfe16e2306c6050bb21bfc2e243ed82220fb41e245eb8e9618522eec10d0351170e0b285cc8b17063c335433985f2022c19c457581820d920a9c10302a5152625686bb092d08ee186823a8a43148437145438e3e1afa1fcc3f90351130e37486b8897f1efc11d800a8863103c218865c87330054333426787e2099a1a6c39900120e5208cc11709860464012431183b212fa137c02504b7076408c4117822e022c3bd41198112046400f834d0622090c1374117885e045c12d837b04860f2a297c1c50e1913fe36c852f0615131e30a83ef0c4d129e0c88490890f0f3c2ba445f800a117a22dc30f08b511861bd85c282370dd408d445f8fea0242198c3310d25116e40e844c88b30ee427f4297852e1baa228c2d301d508b60b3822c86930b041a4444d861e0a62221c4750bd507ee0fd8792820f00a408343af85be063c248430b82da0c2a17ac46108be0fb421a42718eda02720edc4d3061102de0ed80b703c30bd41dd41db83c202dc18282d10776076c3bb800904ba09c41d7422b88da1ad20edc305025608ac243867d017a076a218c25f081d10962368083097619d43e943e9904a18521ddc305060f0b4414c4277847a0c1c17841e1816e0c1433e82d103c209dc14e4147828e13021d4c16d035e1ef40e3845a874b17f432985bc8617071c329429b8042007c2184147860a0a6a05bc0b70032051a114c30d06160bc20a3c77f0755047611483bb001502de1d2801980320cec05b40198032051c08e431183b217740054147816e051c3e5879c828f0ff43f383fa823b02dc19d801905ea02dc08e878508d2051c260844307310bbe05e802484ef02f412b414780320bd405b811d0f0a11a42288398823b09dc00c82f505360c4418680b700320bd41fd86ef0732051c234837909760474226427780320bd414d830d08a2051c00c82f505361144377827685370bcc15080c704ad09de228830d07321a641bc811c8033006430d41ef848210920cac3e90a85006600c80b706760b641d440e387fe129a00cc3a90032114400486350329006605b84c7003207bc30e84790b1e) (ReplayFast.packedGroup 6 0xd1c072835b0b160b642ef816d00320e9c30385ef0bf616ec147830b057614ac27f831506250d6e266846d068e1e441abc60b06760d463fd861c869306141be800a8677177c0e383330c320f643de4333835e16a4276872f0c31039623684cd01ca0d2c2fd40e58032181c147846d099a0d1c2ef85cf035a071c305833305a2123416c8349074e064432e8229067614dc30e83690e0a1e243308103064a0f14072845307d60bec280434f898219d406f4333899a1adc16882d90746133423683470bbe182c30c833302321872199c5d707b20cca1a5c34109750d2623684cd0fb60d1e25e84bb03ae0aa20a0c14109650cce3e385d2865b204c04141298aca1a1c1c28495040604a2157c3410cfe1f44157400980120eea13bc34f04ed0c6e17f8714861b0a3c15c86d48503133c35082a90975089e30583d30c2d07b619981ec83870aa426040c382ca070c38986e6813b073c04e4063840600340fb829d018600cc140822700c50be616f86bc85930e74337428986ee002a0dcc11d053d03ce1ed81b901e60cb2141c74f070e0e14076820681231ce418c80410ea2100c335803a811f0b4c14e8751007500fe00c86c4801700fc00540818102002a016c02d0015001e003808e800b00140484267800a023a02dc00500b50926020831b0d81090e1f780a30456099c1f98609079a0b240ab824305120be4141824885f30fbc11583cd0146099c0e782c98c3a187c2e783b3037601242a483250d2a02aa144c1cf0c65092618d8248849b11b4266826d03b2075c126426d899a11b404184bd085e0aa2051c375014611aa133c49f0c11028e05181e1003211ca051c1e107e60c3400c860907e20fbc1f383370b460bcc05184d905910786304826703c201140c5426787e60fc43e7818a83c30fcc186860905e60c9419b8451031600cc133801907de0f3416881e104da0a242eb87dd0b8d0a26410816502ae16c431d852d0ac509b614485d884cf182404283f304ce0ee417c8609010a0fe438d83470049099e1ba826704d90d1e1ba80190dee0fc40db81be866b059419a43458082031219ac0f106690cee0b280f109f6148219ac09d03761c72139c1cf03761522121c1cf0bb10536269824281fb053407e425986821bc20e9c1650179046632281bb0232169200bc01701ae09cc0e940df802e030412c401784b2005c06f4331869e10a4378431f885a10bc012407d80fa1c6c0d280cb05610c56192866086271c142a940218042007c21a40ab8bf60ca4303401784b2005c05587e486130c6436842ef8992090a154c34505510b6623684cd09150ab61ba83e70e610aa61a38024851317a40b38381075a1d341e684c707e618cc0da87c90b4a149438787fc850706ec1e683e70c5a190c2d484ed0a5e1cba13fc5450929081e26f820709c109561e283cb04aa09120f1c1a90346031c0f1427786a20092124c2d104920a743a8803c84eb16fc15e85fe84e3110c30085c1057617d2124c317100102fe05f835e83ef011418d829c824b104c31440e58a6e15542d2819b03320ba424d80e503ee0924092807484df177c18585ba83a7074c1ae426980860996169873884b71e2c338878c84af12a40a184ac849b00941a287d48487128418f840283070ebc021818284670ca435c42198742086410980d50ca21e84119835b0ec508fe14c829d04ba1f3a11dc2cf0ea508e607682930aa508de287854f00ca0aa4069832504b108c63c683290e6908a626886c6842f0b6c10b4221839e059408b421981aa123a10bc3a309ed083615b829884130b3c33c42018f4a008439081ef86ba0d940e9c0ab01bd062e168850c831311943dc416f8352068c063877c82c707140d18157839e0d5a0aac11d0d56008402c41538bb21f04319414b8a7a19dc2a0852d0d721d0c379411b823601620a3c7170c7a174a095c1cf0c7904a617d8294823b0b1423781d30d29046e01080cd0d561f7a08cc0f107b20dc208bc1bb04e1043e2f583e881af09cc13f836481ab0e841cb40bd8376073c364809d0b52149429684ed02ee1d9c34540b3803202cc31986250c56104c2af40b3817a0c3c17982f10032043c3bb844d056e0b4c16080b30be616fc31686210e2e17fc2bd80510b1a19dc326854b09561a5c0ea87b9043210740b8816f0c8102ce3bb844d056e0b4c23f85970a1e16342a5864d0cee08dc01982c1003202cc31381cf0b7a17f4030833101aa035a087c30f00320b3c095876f0e060a5c05280210046197c3dd40d78bfa006431385f10eee113416985bd074a01440b8816f0956086420c8640816711fc2c686770166035c07dc4130d7d035e00c847f0b2e143c2ca822305c2185440883cf04060994095844d046e17dc16982c1006608242e2860500c2035406b833502ae105421e40b38dba00644088477040616342cb812b089a08dc2a5850f0bee0b4c16080330b8a18140288221055902c605980b1031102f61928019017a03ec189830f06b20d5422d8765010a1fe205ec0bd0c5503ee192801901f618b4277862881f70c9400c80bd060a128c192801906aa080c07d810f022e1b7420085b10d36184208bc57d0c45043e07d841309de188a07dc8110c6102f6319862f0e161892046c3d507ae13d2029c4f509e2000c04680530315023627e84db00a609a2035c15502a5)))) (q (q (ReplayFast.packedGroup 6 0x11a4183829f05f60c5c01080430b760c2c2ef861d0fc6089c088873303c500862e786c90c39001e23687fb0c3e11bc00480ab079a001c17d861f0fc61872003c2d100221fec1e6846f08da187c00480ab0532001c30f85cf04e61872008c14d08de17ec23680090c3e00840bf801080430354236800905a2187c23784690906121401081f7075e021c0a0800e804311b4004861f0023173c30e81cf0c0e1dac3c5400f8bde17ec30385bb00a20aec118400988da11a4182818b07760b440078765052e022400483cd047e04c40d180110ea2200c01640118776080c30f80fd01ce1aa419286b9028a16c2004c3bb060a003c3b2820305a2062c0ed846d0c3e0024010801100c21ddc17883250d7218742d88227028900863a8866b0059004600783bb040611b41bf861e801f008400783050b460b441dd818b03b611b4234801103ee001c24e803f001608f400d806d0e91001e236846904ba001a008c021001e0c142d183bb03b611b430f84690b9e00742ef80df004a004412e807b037e11640a8858280230c142d180df004a11a4399400f855a0b441dd800f01d601840088526801f11bc1dd83050b46087c1688469001e085c171877703ee1d843f8859a802300443f84071873a199a010c1e1029d004616f801108de0034208802101b604f40388485019208a4006861f09ae0d8417d8365088a113c20880cf019904d62e581d30c0502f62e685c3017a184a072c5cf01ca1872067c135062d03362ef819d0c390326239861f064a033c06481a502ae12bc2d885250cae090c3a6407181b6135c16f8071019a124209ec0db09ae0b7c0c783af00e2033622580cd06c904b61e68235078d047e19f8343004903861bc837702dd01d6167831700ea0a741b3801b00821fa2051c31d0949007e00f81e281230b4c0484083899e0a0435084290105025e2628322811b082c14c407b81460edc2184075859e1a7a02fc31700360844183403787f60ff441740018a4606d40b381790362160400086870f921264127809f0f36017c34387c9036a1264127812d00ea1562000c523036a1c0404685350d0e06d404b8037086e1c4439b84990f92093c17f84f90a3e01ec03b82e509c6142417d83d90a46059c0ba81970aa6007435686150c9e05e423c81f503e200cc000859503e6183c2a385f7027e0892046c687036a12643e4824f0e6e047a02fc1b50f9900de2918687036a12640d987c9049e19b409680130ade13d42ac803700ea08ac1f240378d0e06d424c8523006e06cc0b387c9049e19b409684f90a3e138c28481790a6a1c44000808d00be056c23c407b836a059c0cd822d027a01ea046c7eb006f071c34380370926025c00c87c90c520f643088175032e17541ba83cd0a6a1e2408183c5079210b40fd86fa80eb1a1c0da87c909320bfc046824f0a6a06d40b3807501c2154a01bc2370d0e06d424c87c9049e10dc29a852302ce154c0d9803707061e6c1d881c7033101d61b983d700e908de34381b509321f2412785350a4616440d9812d0ab2038427a422f86d2154a0cfc3750a3501d629a873b076201d2070c2e505260384116407580ea067a115c523036a059c2c883830471025e04b8106840300cc14e4097812e148c2b840978d0e190c00e843702ce14d40e4872d0d92093c324809709f215b41f287890762004c2ad86870d9214d40e48649012e190c12781670aa60b9418041f384260b3c14f41a983521b220f8c1f103e506a617d82a282670dd409940df860a037a0b7c03b053d053e1ba834c8267028c1a6412f868a0a72034c0690239035e2c2834908d501be11085ce80db053c2194007879a101c2078015026206140b1806d034605bc0f181a9102e157400f802d08b2001a036c5df0c3a0ccc3de406180c20b6c1d184d709220a2c037829f00da15da037c4d70f2211a41d1873f00c20b6c248828b001a082c1088201042e01b4037818b0ffe0d9406b8023003e0d4a06bc13301ae091417a8435088e04bc1e44201843e008c13e813280c30a2c26b83a305b6003c39f8200809f039c005404d809e01343204039807201820f7c1910d09070615d825a82831c7c083c00d0c3d03960e7833481bf022432a403783821de41764001806e0004083408b86f20a22041c2a906220092032c543002f04a42d7400d8106133400682d108da0b2430c82f9002e01942ef81c70b9e0504347861c80cb11b426683470822020c0a6801705a20b24006861905f2187420485ce802f185c1158082801b020c16882d90742133423682c9001a0934136824306ea19d440782a901bd003604182d105b20e84266846d059200341a08065069e0a6c00b406585a21334331400d899a11b4168808305b20e8416480190bf6181c2f786170c3216ec147815d001a0aec17780510c3a022c1a3841100ca179a045c5df04de14a42d640658af215fc285823700ca034c06b408381ca0b4426682d903de020c0a8808b0852112c2ba802481170b4416c808b074d07be16882d901160394154842b074d022e04580e503de0aa42158356811703940f7808b055107be3fd82d1099a11b43c8848d062603943058315049a20540ec8705050a035c13e835d03de01bc17d8619045e080c3d6861c862b133423687910c160cec30e4313899a020a072c4cd08da0d2c26682d108da) (q (ReplayFast.packedGroup 6 0x16bc34386430016173c007c02105a200240c08219001d002e01e8475001600da00bc03d07ee002e036860a801300ac305803d005a01e430f80170c2e106c20e81cf045200ac004861d058a089c3828007025214ac29f85af0d0203dc08286b902e20c9434a87df0092063401785690b4e125417d8707052a1e9c022815505660afc108800b03be042400d402f870e0e1407f81eb013602d40374017805a08a430e803d0056089c03c861f0e0a073c00b84aa805b00f40158705001a0d4430f860b044e0192015c02b06ee021a015c0070cb600b40158185005a00ac162829f00ae001c038402d805a0b140038695056a00c413d803b01160872016c2c500f600b401780c9037101be103863e807b01bc01e8007077901be01e81a500de044418b8007007a1c342c2802d05a20a72037c03d0e1a001c0378585005a06aa037c08100de097c12983c680df00f404080a700dd0206003829d05420b5435a833880df00f438c801a807b001c01e81a1018e1614065881b005a020435a80cf01b6035c04b83f5064206dc03740db853a0a8416a833881af00f40038585019600b40c280da8197001c372403d8df2001c2c2800d000e11ac0db80d7076e0c741fc80250196118401e80c481af035c06dc61d01b302542e740d7800e035a067c31f0ef9023618e808c819b072409d81e50a221384090817281930b0c3b440ad8192109a02ec15d071603c40808440804f0b4c09740138b1a193431e81650b3213b42c785230aca07a40bc801300ba009c06c82830a29023604680ac80170234005406b88f21664276858d0c9a163c29a81c702da06bc38485ad033203d403540c989c6145a058c1cd0c7d02b614c829d042220a2045c007091e0b540c8846b01161da204fc38f0539026616b80ce8053119c28285030a72155c2d2819905d2126c081812c80271664276858d0c9a073405881e88007000c064861a8007004c1e6860b05f600a412784790b1e148c2b280f103760f8c0bb82ed02fa05a40b58389013e13d40018205015a17ba009c01305f6182c078809906e2169406d85230b1e125c23c80cc81b703c417686830b56033630d82290c39026630581bb0c3a08a430d86830f8a1c12014c4a50c39004e064816505f6186430d84790b1e1654291822301de00a43058119019a187406d809f0496004c2ad83028053186430d84790b3213b42ca822305f60e0404c80df0e5e073c0e581cd01c2092c01440e18c3e00641ba83ad02ba10fc220841108420f34130853a8133186423c858f0b2a088c34382fb0c2e12cc30e809901b71b3c22040998c3211e42c786870c2e12cc30e859504460bec04c86df0e3e1a3430f4099879a10e4155855f0c3d00a6305861b02ca186423c858f0a4603bc2cc84ed0b1a19dc2a880df0e5e1ed42b086e30eaa072c0e6809901d213d427184e109e6144c13180290522036c00c860705260baa06fc1bb0eba187206dc6b90c3d032604a8350815b0b3c056860b01e2032423c40ad815a0e6c104861d04760c5c17d8213073e186427383d10e8e185a056c21301b60fec16780ac81b71dfc06d83ef0f021a3c30f80ab0e3e15f206dc61d079a139c17d823a80e70e7c10982cf051601ca068c36701ba038a04ac00d0c3e05d4249800900da003430f801d0bbe0254010c2d1000e0c141dd80210ea2196c40d4095801a187c0dd82d102ea001c249860701a20bec36484c30d0e0ca404a813481a3187c100822081670f143f0845c812b05940e7868080f3132c00386a1066209dc19640298052025403c4047808e1e62037c245078d01863de83a90b4a0b9c281403f80c20c6423a806f007e09c402080c507fe11e42c785650166080c10640b38d960ae42f885ed0cb217ca02dc1ad0d2100fe18c82b705321a3c18c82b7041600fc1fa81f7008200f405280a906fa1be423c858d0cee19340ab81dd00b6183435c86bf064a10441af867d01a20a1408a8254807f082c12e82030d6e13541e680610d1e19a401f840b04d202cc23c858f0b1a159433b80da816700ec24984750bba02cc22f40db82be043a01fc03f04ea19642fe82bd0b7903562fe85ff0e7a176a030c319056e11d4104829900c209c2064c58f0aca1a1c29180c8819f084c0708392819b03c4283817a819306ec0be82ed00660e2410181a8817b1f5c0e14091882e18fa044c2950e0e046c08e4087800e11aa03dc0070cb501c641681ee8017002c14e406f86321292036c00705a20b22030c0910722129202fc2130ee1013e1088770806f050401b40438b760af42fd403f8b720af42fc4037824a188a010c6b50ec900461eb83d509e10026072860a800f11a40038009073a004401b8394802300440038009073a135c16884a68023002400382d108d207dc0384009800e135c004846d0c3e11bc00881830bf6181c2dd805100c2073c0e085ee802311b400382290c3e004417d80e501790046003846d05a2187c14e8033045201bc30e400785a20024236861f08de1fec05586b9039e16bc34380070b9e00840b282fb053a00cc08b861c800f001c236861f08de002405586b90b62153429681cf0bf60b4423481f700220a740fe85bb00a20c2c0c4818d0bbe0aec07a85ef00be082c02740118d5e001e003846d0ff6187c2378009002202ac35c85af0d0e16c429685fb05a2) (ReplayFast.packedGroup 6 0x74167800f0632004c3d580330ebe009400a802d8fb6173c03b8754804b003c02f87710406010c408802d004a1f6c0ab803100b60fda012c08508c61292009c01d0412011c00e82cf001e0c6423c858d0c9a004c02480748027003c23c858d004a193433b858f0a461594023801d059e0c640248157012e01fc052878b0b96176c07986cf035a00d40094049853a00563af80c50df2005404640258c9a19dc023801d059e0c6400787390ebe01b40348049064a015c01283f90d7201d2023c01d059e003c023820908f2163433b80990bb218542e286270c0a0dac0b282bd0e55011e18c82990e721d7c037401d8632048c00b8319008e012c3d582c10eba11e42c785950b1a159411184eb0cee003c14c80c5094a0f343cc81f90b9e014435c801d064a177c158807d00b1012e02383190eba003c003847f0b1a193433b858f0a461594023804d0632031425283cd0096001c23f859509d6088c2c785650bb2014630a85f700ba18b2025c093039e18dc052878b01461b0c25585cb065e020c079863d00960a0a023c04d008e014400787ab0ebe018c0ab800f0fb6013402887ab00661a9c1fb85d900c217a2031c31905820a6410a8751034a06dc1fc807880a3001c23f858d0cee026430f4047809a003c18c80510f560b0414c8047094901860d68754808f19a40234051800e026c2ec86150bee189c302836b02ca0c32026c319009a1d74026800f00a2001c23f858d0c9a19dc18c84a3018a018c03a86b9064a01a4030806a80c701ec031877706aa01a2026c04d001e0144003831909461294201808900c6055c23f858d0cee193403a80970eae1782044c06900de0d52026c00f00a20c64251804d0949014618c87ab00a61d7c034404d88f2163433b804d012a1812026c4790b1a193402685c90b6a01442fb404d800e02242058131079a058c23c858d0c9a01342e885bd0c4e0146028812a809b11e42c6864d0cee163c2b286370c1a16241b584ab0d2e1d5c102847d083a10140a385bf01da0132052c5b70f161712051c62d0f1617fa03ac0750b8901ce039829c80eb17a4185860480df01b43a28068803f04342ee801f00dd01ce03a80730531028606a83290f16161c40f878f0bc5026e23f858d0cee02661198094812f044c2f140958bfa03ec2ff409187fe0c22045c0bb01710226044875f00da01a4128835481130a74150835904a201aa043c1cb0161021620580a280c30184062875d014a1ddc150408388320242040c32500d501ee031806c80f3047c10e828d004a02fc158406580ca01a203bc1ad0bbd01d6035856700d901ce3a287030db601a2038c2d70d390116039804507f60262002c2e1000901be170826680db0bdc303406b85e2181a034c2f30c0d019640d860680c702143034061861e181a02bc33d0c0d014e19b8606809f0c1430340498482181a01ec03d077d011616b824880870c84027403d8086005a01cc481002d001e0038270806f001c3f64031800e1222017c0070d5900b600388068057001c3114029800e18a2010c00708e5006600383aa802f001c30d400d800e1842005c423032a002c00b8007099e070c30d861d00d6177a005c007038a108c26782590032181c005808303b2205423484b70c3618742fd828707da0084006858f0b2e04e401486870a1e05940b88497092a173c0de82fb05fa1c9427183630b76010c28480d300710036003861b08fe003424040298c3a163c2c686870c9a190c24a86530b9e0bec20640218846133c005808308d2205414381d7079a02ca005c0070032181c21184cf04b219d42fd828f0bbe05b430d80210c1618740e281af00160aa401280af018200a423f85a10b1e16340ac83e307c219342a5855306da0dbc0294029800e186c021851d0901002e21184cf0bbe05b4010860b04b217ec30e80190c0e04dc0058325064e0cac25d863f08d2203c1e680a100c201dc3a7400b8846133c2ef861d035e006430382590bf60a3c0b681c5005a0da4117846709f600a400587a90a7e14e42cf82ff05fa00aa016c007029200643038423099e09642fd828f0c36187440783cb079a08d42d0827f0086120417d828b099e0b741b3835d01ba0aa41f58160805706bc0f4872d01590086267837508460f9c1e1802100321ca414381fb0f0500861f3819e802f133c05e400f800e064a006c28500e9002e0b685310dad002600c8606800f00242ef800d0c3e001c168800f09ae122c2468017031e055c00580210a5a16c42c38325016e02aa010c0090bbe05b40d3401781b20d42007c351001a187c00485df001e005c00e80210876191c2e8813302ba003430f80090bbe0d440d781c90c0e1e2c2d984ed03cd008600b861903020a9400485df06a206bc006861f039205b42b085410a5a069a00bc6190012177c006861f02da0d440d78561029617ea007c00906ad002e26b867b000e0b3400485df06a2003430f82cb02da0744340800b0d0e0bec00485190bbd002e162829d052a01a40444009801600f430b80090c32003430f81cf090d002600485fb000e08a430e800d05a2025426b861f0b9e1e440e786bd0bde16ec15d805104b6181c18280630775002e0838351039e005c005800f0ed600f4113806d0b39003e005803d044e00840a0800e8043002c01e806d044d002e30581cf002e))) (q (q (ReplayFast.packedGroup 4 0xb6027860f006600b201ac3fb01521152018c04f0582014c047801c8003163c00085de805f000c00b4005800a054a015c0050bad00a600286328007009c2e784790b1e1a1c00186c8804f001430e402580ce115a009c54b0cee0a3c194879704d607b412b80128047152c33b82b9051e008c045878a804719dc01187410f2d008e2a5867705720a3c3c5879703da086c0a18012803f083c3b9401d80d601a40ff8638803717ec147803c802b1384043863f01f2061a009c573083d00163478004801b11c416082ae800b0c6400982d3002a001426a828b01a1001600a80130632003c00682c700861dc4020820b0076007400d802f00260c6400682c7002a1dc4105803b008200cc02182d3003601cc00280248037006c086801f0346014c0db824700d5003601380230052187c01b801500260b4c18c87530056121c00640238c3e00540098209003a004c1698319004601cc35380a08047005400982d30632099403882990082021410584a5007e04c401d847b03c6007c2c680230cee1c0c04087b2802b005400982d306320a740208090802b005c0098319002a0b1c02080c50c3e11e42c686770a85005600a80278026007618c8026802b004c1698319013e11e42c686770c3e004c169831901320a643bb87a300d5004e18c8123002e) (ReplayFast.packedGroup 3 0x173c30f8437037617ec2f7803908f61a242d0858d05fe004c0118010800b00142e7802708f213a404e4005805217640dd84790dce163c17d852305820a740198004803b01140174001802e00bc00080290bb206ec37384790b1e1a1c2918643049e009431383d701861562000c02f0002007423c858d0cee013c01086b90cb60c940478069003e0192012c01d06ea0084235401d809e0114160860f00a60074018806b006a07fc33580250561007602782c100a60072000c02f008a00b423c858f0b1a166434385350cee13b4000802b0b8e172c2e4810b024e125c0ea81c905720a9c1278159019a079a000c001004d)) (q (ReplayFast.packedGroup 2 0x423c837b0b1e00cc3438643096607cc1e6861706ea00641ca40058c32000600b8027000200242e78005005e0114006800b0c2e001c23d858f0b1a1a1c326854b06361a2432182fd07ae17ec00d805502ca0c9c00a400d8b9e0b4c0dd816506f609e437340058002133c0064001802e0004002801d004e) (ReplayFast.packedGroup 0 0x78017004e173c0b280050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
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
  intro h27 h28 h32 h48 h51 h52 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u20 := (R (R (R Z4042 u51 51) u84 84) u115 115)
  have u112 := (R (R (R Z4141 u48 48) u51 51) u115 115)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u65 Z1685 65),Z2794,Z4129⟩,⟨Z612,Z2011,Z3083,Z612⟩,⟨(R (R (R u20 Z977 20) u28 28) u52 52),(R (R Z2351 u42 42) u48 48),Z3385,(R (R (R u20 Z977 20) u28 28) u52 52)⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z2541,Z3833,(R (R (R Z1318 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z312 71),Z1803,(R Z2832 u51 51),Z4158⟩,⟨(R u6 Z653 6),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R (R Z3206 u94 94) u122 122) u125 125),(R u6 Z653 6)⟩,⟨(R u6 Z1060 6),(R u106 Z2372 106),Z3563,(R u6 Z1060 6)⟩,⟨Z1468,Z2687,Z3874,Z1468⟩⟩,⟨⟨(R u106 Z460 106),Z1892,(R (R Z2885 u52 52) u64 64),(R u106 Z460 106)⟩,⟨(R u71 Z720 71),(R u112 (R u106 Z2250 106) 112),(R Z3261 u125 125),(R u71 Z720 71)⟩,⟨(R u7 Z1127 7),(R u112 Z2414 112),Z3616,(R u7 Z1127 7)⟩,⟨Z1499,Z2745,Z4029,Z1499⟩⟩,⟨⟨(R Z550 u28 28),Z1958,Z2911,(R Z550 u28 28)⟩,⟨(R u1 Z798 1),Z2276,Z3320,(R u1 Z798 1)⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),(R u112 Z2484 112),Z3763,(R (R (R Z1210 u72 72) u84 84) u96 96)⟩,⟨(R Z1584 u96 96),Z2770,Z4085,(R Z1584 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1705,Z2801,Z4136⟩,⟨Z622,(R u112 Z2051 112),Z3096,Z622⟩,⟨Z1032,(R u112 Z2358 112),Z3417,Z1032⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2565 u52 52) u58 58),Z3841,(R (R (R u27 Z1345 27) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z373 1),Z1828,Z2840,Z4162⟩,⟨(R u70 Z670 70),(R Z2193 u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z670 70)⟩,⟨(R u6 Z1073 6),Z2394,Z3572,(R u6 Z1073 6)⟩,⟨(R (R (R Z1479 u89 89) u94 94) u125 125),(R (R Z2697 u84 84) u115 115),Z3879,(R (R (R Z1479 u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z474,(R u6 Z1915 6),Z2890,Z474⟩,⟨(R u71 Z727 71),(R u112 Z2254 112),(R u112 Z3293 112),(R u71 Z727 71)⟩,⟨(R u71 Z1150 71),Z2421,Z3670,(R u71 Z1150 71)⟩,⟨(R u32 Z1538 32),(R Z2751 u125 125),Z4051,(R u32 Z1538 32)⟩⟩,⟨⟨Z556,(R u7 Z1976 7),(R u121 Z2936 121),Z556⟩,⟨(R u20 Z847 20),(R Z2297 u61 61),Z3333,(R u20 Z847 20)⟩,⟨(R u57 Z1225 57),Z2488,Z3780,(R u57 Z1225 57)⟩,⟨(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2781,Z4089,(R (R u32 (R Z1610 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u106 Z1730 106),Z2806,Z4150⟩,⟨(R Z631 u69 69),(R u57 Z2078 57),(R Z3104 u122 122),(R Z631 u69 69)⟩,⟨Z1039,(R u106 Z2362 106),Z3443,Z1039⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),Z2579,Z3860,(R (R (R Z1422 u84 84) u91 91) u96 96)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1850,(R Z2855 u115 115),Z4166⟩,⟨(R u7 Z691 7),(R Z2218 u105 105),Z3242,(R u7 Z691 7)⟩,⟨(R u70 Z1093 70),Z2399,Z3579,(R u70 Z1093 70)⟩,⟨Z1486,Z2707,Z3883,Z1486⟩⟩,⟨⟨(R u27 Z484 27),(R u70 Z1938 70),Z2896,(R u27 Z484 27)⟩,⟨Z735,(R u112 (R u106 Z2261 106) 112),Z3301,Z735⟩,⟨(R u71 Z1156 71),Z2427,Z3733,(R u71 Z1156 71)⟩,⟨(R u27 Z1547 27),Z2755,Z4058,(R u27 Z1547 27)⟩⟩,⟨⟨Z578,(R u71 Z1993 71),(R u121 Z3037 121),Z578⟩,⟨(R u20 Z860 20),(R (R Z2323 u105 105) u125 125),Z3372,(R u20 Z860 20)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u57 Z2505 57),Z3823,(R u57 (R u27 Z1232 27) 57)⟩,⟨(R u1 Z1649 1),Z2785,Z4108,(R u1 Z1649 1)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1748,Z2815,(R (R Z4154 u51 51) u115 115)⟩,⟨(R u6 Z644 6),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z644 6)⟩,⟨Z1048,(R u112 (R u106 Z2367 106) 112),Z3512,Z1048⟩,⟨(R Z1450 u61 61),(R (R Z2592 u82 82) u122 122),Z3864,(R Z1450 u61 61)⟩⟩,⟨⟨(R (R Z446 u2 2) u42 42),Z1880,Z2862,(R (R Z446 u2 2) u42 42)⟩,⟨(R u7 Z703 7),Z2231,Z3257,(R u7 Z703 7)⟩,⟨(R u7 Z1116 7),(R u112 Z2410 112),Z3596,(R u7 Z1116 7)⟩,⟨(R u32 Z1492 32),Z2736,Z4025,(R u32 Z1492 32)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u70 Z1946 70),Z2903,(R (R Z521 u67 67) u91 91)⟩,⟨(R (R Z761 u8 8) u48 48),(R u106 Z2265 106),(R Z3312 u96 96),(R (R Z761 u8 8) u48 48)⟩,⟨(R u32 (R u20 Z1174 20) 32),(R u112 Z2467 112),Z3746,(R u32 (R u20 Z1174 20) 32)⟩,⟨Z1576,Z2764,Z4062,Z1576⟩⟩,⟨⟨(R Z601 u5 5),(R u71 Z2000 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z601 u5 5)⟩,⟨(R u27 (R u20 Z903 20) 27),(R (R Z2328 u105 105) u125 125),Z3378,(R u27 (R u20 Z903 20) 27)⟩,⟨(R (R Z1292 u28 28) u58 58),(R u121 Z2523 121),Z3828,(R (R Z1292 u28 28) u58 58)⟩,⟨(R u65 Z1670 65),Z2790,Z4125,(R u65 Z1670 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1693,Z2796,Z4130⟩,⟨Z613,Z2023,Z3085,Z613⟩,⟨Z1004,(R (R Z2355 u42 42) u48 48),Z3386,Z1004⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),Z2548,Z3835,(R (R (R Z1319 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z313 71),Z1812,Z2834,Z4159⟩,⟨(R u70 Z661 70),(R (R u106 Z2169 106) u122 122),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u70 Z661 70)⟩,⟨(R u6 Z1063 6),(R u106 Z2374 106),Z3564,(R u6 Z1063 6)⟩,⟨(R (R (R Z1476 u89 89) u94 94) u125 125),Z2690,Z3875,(R (R (R Z1476 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u106 Z463 106),Z1895,Z2886,(R u106 Z463 106)⟩,⟨(R u71 Z721 71),(R u106 Z2251 106),(R Z3263 u125 125),(R u71 Z721 71)⟩,⟨(R u7 Z1130 7),(R u112 Z2415 112),Z3619,(R u7 Z1130 7)⟩,⟨Z1500,(R Z2747 u125 125),Z4030,Z1500⟩⟩,⟨⟨(R Z551 u28 28),(R u7 Z1962 7),(R u57 Z2927 57),(R Z551 u28 28)⟩,⟨(R u1 Z804 1),Z2280,Z3321,(R u1 Z804 1)⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),(R u112 Z2485 112),Z3775,(R (R (R Z1214 u72 72) u84 84) u96 96)⟩,⟨(R (R Z1585 u91 91) u96 96),Z2771,Z4086,(R (R Z1585 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u106 Z1721 106),Z2802,(R (R Z4147 u51 51) u115 115)⟩,⟨Z625,(R u112 Z2054 112),(R Z3099 u122 122),Z625⟩,⟨Z1034,(R u112 Z2359 112),Z3434,Z1034⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2567 u52 52) u58 58),Z3854,(R (R (R u27 Z1346 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z396 65),Z1837,Z2841,Z4163⟩,⟨(R u70 Z674 70),(R Z2194 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z674 70)⟩,⟨(R u6 Z1074 6),Z2395,Z3574,(R u6 Z1074 6)⟩,⟨(R (R Z1480 u89 89) u125 125),(R (R Z2698 u84 84) u115 115),Z3880,(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨(R u27 Z477 27),(R u6 Z1920 6),Z2891,(R u27 Z477 27)⟩,⟨(R u71 Z729 71),(R u112 Z2255 112),Z3295,(R u71 Z729 71)⟩,⟨(R u71 Z1152 71),Z2422,Z3716,(R u71 Z1152 71)⟩,⟨(R u32 (R u27 Z1539 27) 32),(R Z2752 u125 125),Z4053,(R u32 (R u27 Z1539 27) 32)⟩⟩,⟨⟨Z564,(R u7 Z1977 7),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),Z564⟩,⟨(R u20 Z849 20),(R Z2302 u61 61),Z3335,(R u20 Z849 20)⟩,⟨(R u57 Z1226 57),(R u57 Z2493 57),Z3803,(R u57 Z1226 57)⟩,⟨(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2782,Z4103,(R (R u32 (R Z1612 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u106 Z1733 106),Z2808,Z4151⟩,⟨Z633,(R u57 Z2081 57),Z3158,Z633⟩,⟨Z1041,Z2363,Z3446,Z1041⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),(R Z2588 u122 122),Z3861,(R (R (R Z1423 u84 84) u91 91) u96 96)⟩⟩,⟨⟨Z421,Z1851,(R Z2857 u115 115),Z4167⟩,⟨(R u7 Z694 7),(R Z2219 u105 105),Z3243,(R u7 Z694 7)⟩,⟨(R u70 Z1099 70),Z2401,Z3589,(R u70 Z1099 70)⟩,⟨Z1487,Z2713,Z3886,Z1487⟩⟩,⟨⟨(R u27 Z490 27),(R u70 Z1940 70),Z2897,(R u27 Z490 27)⟩,⟨Z739,(R u112 (R u106 Z2262 106) 112),(R u112 Z3302 112),Z739⟩,⟨Z1158,Z2434,Z3735,Z1158⟩,⟨Z1549,Z2758,Z4059,Z1549⟩⟩,⟨⟨Z580,(R u71 Z1994 71),(R (R Z3050 u91 91) u115 115),Z580⟩,⟨Z863,(R (R Z2325 u105 105) u125 125),Z3373,Z863⟩,⟨(R u57 Z1235 57),(R u57 Z2506 57),Z3825,(R u57 Z1235 57)⟩,⟨(R u1 Z1650 1),Z2786,Z4109,(R u1 Z1650 1)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1751,Z2820,(R (R Z4155 u51 51) u115 115)⟩,⟨(R u6 Z647 6),(R u106 (R Z2165 u105 105) 106),(R (R Z3183 u58 58) u61 61),(R u6 Z647 6)⟩,⟨(R Z1051 u69 69),(R u112 (R u106 Z2368 106) 112),Z3517,(R Z1051 u69 69)⟩,⟨(R Z1451 u61 61),(R (R Z2593 u82 82) u122 122),Z3866,(R Z1451 u61 61)⟩⟩,⟨⟨(R u106 Z451 106),Z1883,(R (R Z2880 u52 52) u64 64),(R u106 Z451 106)⟩,⟨(R u7 Z706 7),Z2232,(R Z3258 u125 125),(R u7 Z706 7)⟩,⟨(R u7 Z1120 7),(R u112 Z2411 112),Z3613,(R u7 Z1120 7)⟩,⟨(R u32 Z1494 32),Z2738,(R (R Z4026 u51 51) u115 115),(R u32 Z1494 32)⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R u70 Z1949 70),Z2906,(R (R Z524 u67 67) u91 91)⟩,⟨(R u112 Z772 112),(R u112 Z2266 112),Z3317,(R u112 Z772 112)⟩,⟨(R u32 Z1178 32),(R u112 Z2475 112),Z3749,(R u32 Z1178 32)⟩,⟨(R (R Z1581 u91 91) u96 96),Z2766,Z4080,(R (R Z1581 u91 91) u96 96)⟩⟩,⟨⟨(R Z602 u5 5),(R u71 Z2002 71),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),(R Z602 u5 5)⟩,⟨(R (R (R (R Z948 u67 67) u84 84) u91 91) u115 115),Z2329,Z3380,(R (R (R (R Z948 u67 67) u84 84) u91 91) u115 115)⟩,⟨(R (R Z1293 u28 28) u58 58),(R u121 Z2531 121),Z3829,(R (R Z1293 u28 28) u58 58)⟩,⟨(R u65 Z1673 65),Z2791,(R (R Z4126 u51 51) u115 115),(R u65 Z1673 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1696,Z2797,Z4131⟩,⟨Z616,(R u112 Z2042 112),Z3087,Z616⟩,⟨(R Z1025 u5 5),(R u112 (R u106 Z2356 106) 112),Z3388,(R Z1025 u5 5)⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R (R Z2562 u52 52) u58 58),Z3837,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1823 u52 52),Z2835,Z4160⟩,⟨(R u70 Z664 70),Z2170,(R (R (R Z3209 u94 94) u122 122) u125 125),(R u70 Z664 70)⟩,⟨(R u6 Z1067 6),Z2382,Z3566,(R u6 Z1067 6)⟩,⟨(R (R (R Z1477 u89 89) u94 94) u125 125),(R (R Z2695 u84 84) u115 115),Z3876,(R (R (R Z1477 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u106 Z466 106),(R Z1900 u69 69),Z2888,(R u106 Z466 106)⟩,⟨(R u71 Z723 71),(R u106 Z2252 106),Z3291,(R u71 Z723 71)⟩,⟨(R u71 Z1139 71),(R u112 Z2416 112),Z3620,(R u71 Z1139 71)⟩,⟨Z1534,(R Z2748 u125 125),Z4031,Z1534⟩⟩,⟨⟨(R Z552 u28 28),(R u7 Z1967 7),(R u57 Z2928 57),(R Z552 u28 28)⟩,⟨(R u1 Z811 1),Z2283,Z3328,(R u1 Z811 1)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R u112 Z2486 112),Z3776,(R u57 (R u27 Z1220 27) 57)⟩,⟨(R u32 Z1601 32),Z2776,Z4087,(R u32 Z1601 32)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R u106 Z1724 106),Z2803,Z4148⟩,⟨(R Z627 u69 69),(R Z2060 u72 72),(R Z3101 u122 122),(R Z627 u69 69)⟩,⟨Z1035,(R u106 Z2360 106),Z3436,Z1035⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z2570,Z3858,(R (R (R u27 Z1347 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z399 65),Z1839,Z2846,Z4164⟩,⟨(R u70 Z677 70),(R Z2195 u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z677 70)⟩,⟨(R u6 Z1076 6),Z2396,Z3575,(R u6 Z1076 6)⟩,⟨(R u32 Z1482 32),Z2700,Z3881,(R u32 Z1482 32)⟩⟩,⟨⟨Z478,(R u6 Z1923 6),Z2892,Z478⟩,⟨(R u71 Z730 71),Z2257,(R u112 Z3296 112),(R u71 Z730 71)⟩,⟨(R u71 Z1153 71),Z2424,Z3719,(R u71 Z1153 71)⟩,⟨(R u32 (R u27 Z1540 27) 32),Z2753,Z4056,(R u32 (R u27 Z1540 27) 32)⟩⟩,⟨⟨Z567,(R u7 Z1978 7),(R u121 Z3026 121),Z567⟩,⟨Z854,Z2304,Z3339,Z854⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u57 Z2496 57),Z3816,(R u57 (R u27 Z1229 27) 57)⟩,⟨(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2783,Z4106,(R (R u32 (R Z1613 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u106 Z1736 106),Z2810,Z4152⟩,⟨(R u6 Z638 6),(R u57 Z2083 57),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z638 6)⟩,⟨Z1043,Z2365,Z3470,Z1043⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),(R (R Z2589 u82 82) u122 122),Z3862,(R (R (R Z1426 u84 84) u91 91) u96 96)⟩⟩,⟨⟨Z433,Z1852,(R Z2858 u115 115),Z433⟩,⟨(R u7 Z695 7),(R Z2220 u105 105),Z3255,(R u7 Z695 7)⟩,⟨(R (R Z1105 u82 82) u94 94),(R Z2406 u48 48),Z3591,(R (R Z1105 u82 82) u94 94)⟩,⟨Z1488,(R Z2721 u61 61),Z4020,Z1488⟩⟩,⟨⟨(R u27 Z493 27),(R u70 Z1941 70),Z2899,(R u27 Z493 27)⟩,⟨(R u32 Z745 32),(R u106 Z2263 106),(R u112 Z3304 112),(R u32 Z745 32)⟩,⟨Z1163,(R u112 Z2464 112),Z3737,Z1163⟩,⟨(R u27 Z1553 27),Z2761,Z4060,(R u27 Z1553 27)⟩⟩,⟨⟨Z590,(R u71 Z1997 71),Z3052,Z590⟩,⟨Z898,(R Z2326 u125 125),Z3375,Z898⟩,⟨Z1269,(R u121 Z2519 121),Z3826,Z1269⟩,⟨(R u1 Z1656 1),Z2787,Z4110,(R u1 Z1656 1)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1795 u67 67) u115 115),Z2821,(R (R Z4156 u51 51) u115 115)⟩,⟨(R u6 Z648 6),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R (R Z3184 u58 58) u64 64),(R u6 Z648 6)⟩,⟨(R Z1056 u69 69),(R u112 Z2369 112),Z3519,(R Z1056 u69 69)⟩,⟨(R Z1452 u61 61),Z2684,Z3868,(R Z1452 u61 61)⟩⟩,⟨⟨(R u106 Z454 106),Z1886,(R (R Z2881 u52 52) u64 64),(R u106 Z454 106)⟩,⟨(R u71 Z714 71),Z2233,(R Z3259 u125 125),(R u71 Z714 71)⟩,⟨(R u7 Z1124 7),(R u112 Z2412 112),Z3614,(R u7 Z1124 7)⟩,⟨(R u32 Z1496 32),Z2739,Z4027,(R u32 Z1496 32)⟩⟩,⟨⟨Z528,(R u70 Z1950 70),Z2909,Z528⟩,⟨(R u112 Z778 112),(R u112 Z2267 112),Z3318,(R u112 Z778 112)⟩,⟨(R u32 (R u20 Z1181 20) 32),(R u112 Z2482 112),Z3756,(R u32 (R u20 Z1181 20) 32)⟩,⟨(R (R Z1582 u91 91) u96 96),Z2767,Z4083,(R (R Z1582 u91 91) u96 96)⟩⟩,⟨⟨Z609,(R u71 Z2003 71),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),Z609⟩,⟨(R (R (R (R Z949 u67 67) u84 84) u91 91) u115 115),Z2337,Z3382,(R (R (R (R Z949 u67 67) u84 84) u91 91) u115 115)⟩,⟨(R (R Z1295 u28 28) u58 58),(R u121 Z2532 121),Z3830,(R (R Z1295 u28 28) u58 58)⟩,⟨(R u65 Z1676 65),Z2792,Z4127,(R u65 Z1676 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1699,Z2800,(R (R Z4134 u51 51) u115 115)⟩,⟨Z619,(R u112 Z2045 112),Z3095,Z619⟩,⟨(R Z1027 u5 5),(R u112 Z2357 112),Z3390,(R Z1027 u5 5)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2563 u52 52) u58 58),Z3840,(R (R (R u27 Z1344 27) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z370 1),(R Z1825 u52 52),Z2836,Z4161⟩,⟨(R u70 Z668 70),(R Z2191 u59 59),(R (R Z3210 u94 94) u122 122),(R u70 Z668 70)⟩,⟨(R u6 Z1071 6),Z2393,Z3570,(R u6 Z1071 6)⟩,⟨(R (R Z1478 u94 94) u125 125),(R (R Z2696 u84 84) u115 115),Z3877,(R (R Z1478 u94 94) u125 125)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1901 u69 69),Z2889,(R Z468 u66 66)⟩,⟨(R u71 Z726 71),(R u106 Z2253 106),Z3292,(R u71 Z726 71)⟩,⟨(R u71 Z1144 71),(R u112 Z2418 112),Z3656,(R u71 Z1144 71)⟩,⟨(R u32 (R u27 Z1535 27) 32),(R Z2750 u125 125),Z4049,(R u32 (R u27 Z1535 27) 32)⟩⟩,⟨⟨Z554,(R u7 Z1973 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z554⟩,⟨(R (R Z840 u82 82) u89 89),Z2289,Z3331,(R (R Z840 u82 82) u89 89)⟩,⟨(R u57 Z1223 57),(R u112 Z2487 112),Z3778,(R u57 Z1223 57)⟩,⟨(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2780,Z4088,(R (R u32 (R Z1609 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R u106 Z1727 106),Z2805,Z4149⟩,⟨(R Z628 u69 69),(R u57 Z2076 57),(R Z3102 u122 122),(R Z628 u69 69)⟩,⟨Z1037,(R u106 Z2361 106),Z3437,Z1037⟩,⟨Z1417,Z2573,Z3859,Z1417⟩⟩,⟨⟨(R u65 Z405 65),Z1847,Z2847,Z4165⟩,⟨Z686,(R Z2217 u105 105),(R (R Z3237 u59 59) u61 61),Z686⟩,⟨(R u70 Z1086 70),Z2398,Z3578,(R u70 Z1086 70)⟩,⟨(R u32 Z1485 32),Z2704,Z3882,(R u32 Z1485 32)⟩⟩,⟨⟨Z481,(R u6 Z1925 6),Z2895,Z481⟩,⟨(R u71 Z732 71),(R u112 (R u106 Z2260 106) 112),(R u112 Z3298 112),(R u71 Z732 71)⟩,⟨(R u71 Z1155 71),Z2425,Z3722,(R u71 Z1155 71)⟩,⟨(R u32 (R u27 Z1541 27) 32),Z2754,(R (R Z4057 u51 51) u115 115),(R u32 (R u27 Z1541 27) 32)⟩⟩,⟨⟨Z570,(R u71 Z1988 71),(R u121 Z3028 121),Z570⟩,⟨(R u20 Z856 20),Z2317,Z3341,(R u20 Z856 20)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R u57 Z2497 57),Z3817,(R u57 (R u27 Z1231 27) 57)⟩,⟨(R u1 Z1647 1),Z2784,(R (R Z4107 u51 51) u115 115),(R u1 Z1647 1)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1742 u66 66),Z2814,(R (R Z4153 u51 51) u115 115)⟩,⟨(R u6 Z642 6),(R u106 Z2161 106),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z642 6)⟩,⟨Z1045,(R u112 (R u106 Z2366 106) 112),Z3472,Z1045⟩,⟨Z1428,(R (R Z2591 u82 82) u122 122),Z3863,Z1428⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R Z1874 u5 5),Z2859,(R (R Z443 u2 2) u42 42)⟩,⟨(R u7 Z701 7),Z2223,Z3256,(R u7 Z701 7)⟩,⟨Z1110,(R u112 Z2409 112),Z3593,Z1110⟩,⟨Z1490,(R Z2725 u61 61),Z4022,Z1490⟩⟩,⟨⟨Z504,(R u70 Z1944 70),Z2902,Z504⟩,⟨(R u32 Z751 32),(R u106 Z2264 106),(R u112 Z3307 112),(R u32 Z751 32)⟩,⟨(R u32 Z1172 32),(R u112 Z2466 112),Z3739,(R u32 Z1172 32)⟩,⟨Z1575,Z2762,Z4061,Z1575⟩⟩,⟨⟨Z599,(R u71 Z1999 71),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z599⟩,⟨(R u27 (R u20 Z900 20) 27),(R (R Z2327 u105 105) u125 125),Z3376,(R u27 (R u20 Z900 20) 27)⟩,⟨(R (R Z1291 u28 28) u58 58),(R u121 Z2522 121),Z3827,(R (R Z1291 u28 28) u58 58)⟩,⟨(R u1 Z1659 1),Z2788,Z4112,(R u1 Z1659 1)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z1798 u67 67) u115 115),(R Z2829 u51 51),(R (R Z4157 u51 51) u115 115)⟩,⟨(R u6 Z651 6),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R Z3205 u122 122) u125 125),(R u6 Z651 6)⟩,⟨Z1057,(R u112 Z2371 112),Z3524,Z1057⟩,⟨(R Z1453 u61 61),Z2685,Z3873,(R Z1453 u61 61)⟩⟩,⟨⟨(R u106 Z457 106),Z1889,(R (R Z2884 u52 52) u64 64),(R u106 Z457 106)⟩,⟨(R u71 Z717 71),Z2243,(R Z3260 u125 125),(R u71 Z717 71)⟩,⟨(R u7 Z1126 7),(R u112 Z2413 112),Z3615,(R u7 Z1126 7)⟩,⟨(R u32 Z1497 32),Z2742,Z4028,(R u32 Z1497 32)⟩⟩,⟨⟨Z540,(R u70 Z1951 70),Z2910,Z540⟩,⟨(R (R Z786 u72 72) u96 96),(R u112 Z2268 112),Z3319,(R (R Z786 u72 72) u96 96)⟩,⟨Z1193,(R u112 Z2483 112),Z3757,Z1193⟩,⟨(R (R Z1583 u91 91) u96 96),Z2768,(R (R Z4084 u51 51) u115 115),(R (R Z1583 u91 91) u96 96)⟩⟩,⟨⟨Z610,(R u71 Z2004 71),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),Z610⟩,⟨(R u20 Z952 20),Z2339,Z3384,(R u20 Z952 20)⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R Z2537 u115 115),Z3831,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩,⟨(R u65 Z1679 65),Z2793,Z4128,(R u65 Z1679 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
