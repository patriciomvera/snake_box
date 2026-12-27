import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2476952 : Store4 := (node (node (node (node (node (lf 548871) (lf 128654538793122) (lf 14564368537) (lf 3424565)) (node (lf 1695919) (lf 846777897163456660) (lf 15973531814) (lf 3482023)) (node (lf 119307280507029) (lf 69823216672815) (lf 8121147447) (lf 12214255623)) (node (lf 2617548835) (lf 1053955576194228418) (lf 3227907) (lf 12214403126))) (node (node (lf 73733) (lf 15906218149) (lf 121510733455565) (lf 3178821)) (node (lf 10134659219) (lf 12416639145) (lf 129758144315562) (lf 3416479)) (node (lf 120407194820755) (lf 1153025970829459616) (lf 8389615707) (lf 10201735192)) (node (lf 29140078370853) (lf 5436465227) (lf 3244301) (lf 138552693194836))) (node (node (lf 40134926082057) (lf 16040468655) (lf 69825364451407) (lf 3342667)) (node (lf 86321931657363) (lf 4228358187) (lf 16980484301) (lf 1187973)) (node (lf 14832345237) (lf 46734412128323) (lf 140754468831452) (lf 16644186232)) (node (lf 11745419427) (lf 5436465225) (lf 3277079) (lf 11745419427))) (node (node (lf 1417373) (lf 797232803100295312) (lf 7181459523) (lf 3318163)) (node (lf 10268893331) (lf 68723570810925) (lf 17114718383) (lf 15704563818)) (node (lf 10671579287) (lf 1477224663142154248) (lf 141304358887615) (lf 100066832859176)) (node (lf 128105521160357) (lf 1531270608053633044) (lf 3227943) (lf 128105521160357)))) (node (node (node (lf 9518817198302440767492) (lf 7315267629) (lf 1794139) (lf 3359031)) (node (lf 270353) (lf 1396180759832092694) (lf 16712016041) (lf 3424627)) (node (lf 7969822190145161576596) (lf 12819292319) (lf 25233924214) (lf 14227767303)) (node (lf 6644097059) (lf 7315497035) (lf 3350935) (lf 136351656640566))) (node (node (lf 1122437) (lf 3288719403) (lf 139103053766813) (lf 3162439)) (node (lf 1237139) (lf 136901614297257) (lf 7315742797) (lf 3539325)) (node (lf 1946378261) (lf 1597507) (lf 1040507) (lf 12080783412)) (node (lf 12148088997) (lf 7449731147) (lf 3162383) (lf 138553095848026))) (node (node (lf 756683911430455428) (lf 12819226791) (lf 17114587355) (lf 3227987)) (node (lf 99516339658901) (lf 4228210715) (lf 8523735147) (lf 11275378728)) (node (lf 2214846491) (lf 13758931139) (lf 1153060608667254972) (lf 17046839422)) (node (lf 1384489) (lf 663629) (lf 3522841) (lf 1384489))) (node (node (lf 385031) (lf 1499299) (lf 15906709669) (lf 3473761)) (node (lf 12282159251) (lf 16980091061) (lf 202317522370640) (lf 16912523388)) (node (lf 14966579351) (lf 58829979623499) (lf 140754602934462) (lf 128654135607336)) (node (lf 8560118009301034123400) (lf 120960776315076) (lf 3457321) (lf 8560118009301034123400)))) (node (node (node (lf 1204359) (lf 11879686315) (lf 122610379350219) (lf 3506487)) (node (lf 1319057) (lf 12819308727) (lf 61030076801067) (lf 3424633)) (node (lf 1269787) (lf 140200551833775) (lf 141303956185305) (lf 15704342535)) (node (lf 11476967587) (lf 12249124497688531386436) (lf 3514795) (lf 14630469704))) (node (node (lf 73735) (lf 4228243499) (lf 1135028616763637916) (lf 3408201)) (node (lf 46730922074131) (lf 16711622837) (lf 8389501005) (lf 3441023)) (node (lf 10478020867438799962132) (lf 5570617411) (lf 2072701) (lf 1187912)) (node (lf 30239321546787) (lf 100949364644900102929465414) (lf 3293455) (lf 139653681234026))) (node (node (lf 630829) (lf 1450033) (lf 17114587343) (lf 3473749)) (node (lf 6641530511650192507012) (lf 1414197357230506010) (lf 8523735087) (lf 12214902838)) (node (lf 2080595991) (lf 1630279) (lf 69826975096895) (lf 10201137176)) (node (lf 26940786647049) (lf 5704933395) (lf 3277083) (lf 26940786647049))) (node (node (lf 1302673) (lf 33538661720085) (lf 15839592612) (lf 3391851)) (node (lf 18143619768341) (lf 139100905971869) (lf 202317387923504) (lf 1187847)) (node (lf 2214846489) (lf 12175328513094859710530) (lf 17249067261) (lf 100067638165556)) (node (lf 7181017131) (lf 14967054535) (lf 3260715) (lf 7181017131)))) (node (node (node (lf 1597587) (lf 11879686309) (lf 122060556427418) (lf 3522875)) (node (lf 1812111379) (lf 12282290327) (lf 109412288176132714901618730) (lf 3187075)) (node (lf 10404368998033204142098) (lf 17248542897) (lf 140754200232120) (lf 16912539772)) (node (lf 1400995) (lf 14832738501) (lf 3211529) (lf 17046683720))) (node (node (lf 1122439) (lf 7449600047) (lf 8523604059) (lf 3539273)) (node (lf 46731190542357) (lf 16711622825) (lf 15906726093) (lf 1089543)) (node (lf 14832345243) (lf 13624729795) (lf 141304224653533) (lf 14630920282)) (node (lf 11342766243) (lf 14966972615) (lf 3195157) (lf 11342766243))) (node (node (lf 1679505) (lf 11215841098488869093392) (lf 23623090208) (lf 3391835)) (node (lf 30238247673875) (lf 4094074909) (lf 16040943791) (lf 14228168788)) (node (lf 6375858207) (lf 1695943) (lf 14093884496544902398014) (lf 136349643374616)) (node (lf 1333091880732508168) (lf 1744981) (lf 3211553) (lf 1333091880732508168))) (node (node (lf 1433735) (lf 1387141674136010772) (lf 16040927399) (lf 3375473)) (node (lf 1261025489527685140) (lf 4228309023) (lf 1007699) (lf 11274616839)) (node (lf 10805829785) (lf 129207314784459) (lf 3162371) (lf 128654940913716)) (node (lf 129204361732267) (lf 14497136790) (lf 3211569) (lf 129204361732267))))) (node (node (node (node (lf 286739) (lf 1417261) (lf 16711884953) (lf 3473717)) (node (lf 927837191354318982) (lf 1499191) (lf 2040041) (lf 3506545)) (node (lf 119309428007063) (lf 69823216672799) (lf 8523800631) (lf 12214919222)) (node (lf 2885984291) (lf 1679437) (lf 3260675) (lf 116560447045686))) (node (node (lf 172037) (lf 15906349229) (lf 139103053766869) (lf 3195205)) (node (lf 10403094675) (lf 12416639129) (lf 130857655943338) (lf 3441021)) (node (lf 86871888846994) (lf 1153025970829394080) (lf 1024123) (lf 11274616849)) (node (lf 11342749859) (lf 6376005711) (lf 3260685) (lf 139652204838996))) (node (node (lf 79790579942186610048679940) (lf 11745452199) (lf 69825364451359) (lf 3457357)) (node (lf 117108257235091) (lf 4228358171) (lf 16980484269) (lf 10200743941)) (node (lf 14832607389) (lf 46734412161093) (lf 140754468831420) (lf 16912449553)) (node (lf 12282290339) (lf 663631) (lf 3408153) (lf 12282290339))) (node (node (lf 1679517) (lf 1499317) (lf 7181459491) (lf 3375457)) (node (lf 100615985504407) (lf 68723570810909) (lf 1144045712696787118) (lf 16643981317)) (node (lf 12819095707) (lf 1477224663142137864) (lf 140203773386943) (lf 11274879016)) (node (lf 128105521225897) (lf 186922681532436) (lf 3309863) (lf 128105521225897)))) (node (node (node (lf 1204357) (lf 4094009381) (lf 12765696389844703002698) (lf 3408183)) (node (lf 401425) (lf 1396180759362191382) (lf 1925227) (lf 3252619)) (node (lf 7969822186296669536392) (lf 17114325175) (lf 25233924214) (lf 14228185172)) (node (lf 6644129827) (lf 5436448837) (lf 3416479) (lf 138550679928886))) (node (node (lf 1220741) (lf 3288719399) (lf 139103053717709) (lf 3227975)) (node (lf 1269907) (lf 136901614297241) (lf 7315742765) (lf 3359103)) (node (lf 4093878299) (lf 4765294659) (lf 8255266907) (lf 12214255633)) (node (lf 12148121765) (lf 6375989319) (lf 3211535) (lf 139652607492186))) (node (node (lf 368645) (lf 16040452263) (lf 14967070879) (lf 3375445)) (node (lf 117108525703317) (lf 1414164371881672730) (lf 7449960527) (lf 12080021509)) (node (lf 2214846487) (lf 14295802051) (lf 2089087) (lf 92369177608216)) (node (lf 26940786663461) (lf 663625) (lf 3162395) (lf 26940786663461))) (node (node (lf 647175) (lf 1499283) (lf 15637979301) (lf 3490145)) (node (lf 12282224791) (lf 16980091053) (lf 202317522370608) (lf 17046683653)) (node (lf 14966841503) (lf 58829979639883) (lf 1153061708313116862) (lf 136350717116456)) (node (lf 8560118009301034107016) (lf 120960776315028) (lf 3506473) (lf 8560118009301034107016)))) (node (node (node (lf 1335431) (lf 11611234469) (lf 121510733373595) (lf 3359035)) (node (lf 1450129) (lf 12416639143) (lf 109412288176133265261609034) (lf 3449251)) (node (lf 6107144219) (lf 140200551833759) (lf 136904835801273) (lf 16643981319)) (node (lf 1351843) (lf 13758980293) (lf 3547567) (lf 15704342600))) (node (node (lf 188423) (lf 7449468971) (lf 1135028616360984732) (lf 3424585)) (node (lf 29139004465171) (lf 136901614280873) (lf 8389500973) (lf 3473791)) (node (lf 10805813403) (lf 6644392003) (lf 208915598884972) (lf 14227767313)) (node (lf 30239724216359) (lf 13893198023) (lf 3326223) (lf 138555109113976))) (node (node (lf 9887797121271134814212) (lf 26941189365801) (lf 17114587295) (lf 3490133)) (node (lf 7822122132367603810436) (lf 1414197357364723738) (lf 69826438324271) (lf 589829)) (node (lf 4228112411) (lf 1468216364241534982) (lf 69826438225983) (lf 116558433779736)) (node (lf 10920688686960707141640) (lf 6107586627) (lf 3440925) (lf 10920688686960707141640))) (node (node (lf 1433745) (lf 169328817643556) (lf 15570862244) (lf 3457387)) (node (lf 13745439023113) (lf 1135011022027194524) (lf 1007735) (lf 1187975)) (node (lf 2214830105) (lf 12175328519692063694914) (lf 17249067257) (lf 12080185396)) (node (lf 7181033515) (lf 14966907031) (lf 3309867) (lf 7181033515)))) (node (node (node (lf 1597603) (lf 12685025453) (lf 999920078253801626) (lf 3309887)) (node (lf 1812127763) (lf 105015642742935) (lf 131407546245323) (lf 3219847)) (node (lf 87421711769747) (lf 17248542881) (lf 136904768684216) (lf 17046683655)) (node (lf 1351717) (lf 15906480325) (lf 3227913) (lf 119860995244116))) (node (node (lf 1237127) (lf 11879702699) (lf 6376087583) (lf 3162443)) (node (lf 46732801155093) (lf 16711622809) (lf 15906726061) (lf 1106053)) (node (lf 10805813397) (lf 111063963566275) (lf 141304224653501) (lf 15704342545)) (node (lf 100617059377319) (lf 16040714439) (lf 3227925) (lf 100617059377319))) (node (node (lf 1286277) (lf 11879702701) (lf 193520355377184) (lf 3440987)) (node (lf 30238650343447) (lf 8389107765) (lf 140203773485263) (lf 14630469637)) (node (lf 10805829783) (lf 1477224663142154308) (lf 14093884496544365527102) (lf 138548666662936)) (node (lf 1333091880732491784) (lf 46734814781461) (lf 3277089) (lf 1333091880732491784))) (node (node (lf 1695879) (lf 1387141674136010772) (lf 15973810374) (lf 3408241)) (node (lf 1261021641035644936) (lf 8523341879) (lf 811091) (lf 11275395112)) (node (lf 10805813401) (lf 129207314800843) (lf 3187075) (lf 136351522422836)) (node (lf 129204227498147) (lf 122060287819926) (lf 3309873) (lf 129204227498147))))) (node (node (node (node (lf 548883) (lf 4094009387) (lf 136903762026649) (lf 3506485)) (node (lf 1187857) (lf 1396149973036613654) (lf 1908905) (lf 3359091)) (node (lf 6789122479188201341064) (lf 11732696719070564040734) (lf 2039929) (lf 589831)) (node (lf 6644080675) (lf 5436448843) (lf 3293443) (lf 119858981978166))) (node (node (lf 303109) (lf 8707709976289488486564) (lf 121510733455517) (lf 3227973)) (node (lf 1220755) (lf 16711622839) (lf 1941613) (lf 3473789)) (node (lf 1286173) (lf 1153025970560958624) (lf 8523833451) (lf 11275477032)) (node (lf 12148056227) (lf 7449747535) (lf 3293453) (lf 128657491050586))) (node (node (lf 79791760533807327459983364) (lf 12819226795) (lf 12913288357382577569822) (lf 3457359)) (node (lf 117108525670547) (lf 8254906429) (lf 1135037413930401964) (lf 10201636888)) (node (lf 8117414157133615939732) (lf 11953832472922519257092) (lf 140754468700348) (lf 16912621692)) (node (lf 12282355879) (lf 5436448841) (lf 3424537) (lf 12282355879))) (node (node (lf 1679533) (lf 1482915) (lf 1594332548849745954) (lf 3408225)) (node (lf 10671562903) (lf 12685058221) (lf 7449976913) (lf 16644087928)) (node (lf 14966579355) (lf 1663051) (lf 140754603065566) (lf 116559507521576)) (node (lf 8560081976655523119240) (lf 121510599237829) (lf 3408169) (lf 8560081976655523119240)))) (node (node (node (lf 1335429) (lf 7315365933) (lf 12765696389844703002650) (lf 3424567)) (node (lf 663569) (lf 11437512784544503480342) (lf 59930565173323) (lf 3375481)) (node (lf 7969822190145161576584) (lf 17114325167) (lf 25233924214) (lf 14630469639)) (node (lf 10699552938607316860963) (lf 7315529805) (lf 3449251) (lf 139650191573046))) (node (node (lf 1351813) (lf 4228259887) (lf 139103053717661) (lf 3342663)) (node (lf 1220629) (lf 12416622761) (lf 68726792478797) (lf 3383707)) (node (lf 2214830101) (lf 5033730115) (lf 1007723) (lf 12215001142)) (node (lf 6641602578041397330052) (lf 7449731143) (lf 3244303) (lf 136355146301546))) (node (node (lf 368669) (lf 16040583343) (lf 140202699612367) (lf 3391829)) (node (lf 117110136316053) (lf 1414197357364871210) (lf 7449960495) (lf 12080685108)) (node (lf 4228128799) (lf 14295867589) (lf 69827243532351) (lf 98966247473176)) (node (lf 22542605918217) (lf 6107603027) (lf 3195163) (lf 22542605918217))) (node (node (lf 385055) (lf 100067639050386) (lf 15906414757) (lf 3514795)) (node (lf 6715326495144419672198) (lf 16980091037) (lf 1657385143260282928) (lf 17046741118)) (node (lf 8191210140627843104918) (lf 58829979607107) (lf 140203706269886) (lf 138549740404776)) (node (lf 1400875) (lf 118761551593620) (lf 3522857) (lf 1400875)))) (node (node (node (lf 1597575) (lf 12684992683) (lf 122060556427466) (lf 3391803)) (node (lf 1204243) (lf 12416639127) (lf 109412288176133265261609002) (lf 3473785)) (node (lf 6107160603) (lf 1144019320927797406) (lf 140754200363224) (lf 16644104312)) (node (lf 11476983971) (lf 14832738507) (lf 3383707) (lf 16643981384))) (node (node (lf 319495) (lf 4228243495) (lf 1826911) (lf 3457353)) (node (lf 46732801122323) (lf 136901614280857) (lf 13429788191944845393964) (lf 3506559)) (node (lf 10537361557) (lf 13356277955) (lf 1711436586065690684) (lf 14228267092)) (node (lf 30239724199971) (lf 14966972619) (lf 3391763) (lf 139654620758136))) (node (node (lf 1286289) (lf 3288719401) (lf 1144036915530023070) (lf 3539285)) (node (lf 7822230220957683957892) (lf 1548349) (lf 17114718443) (lf 1089608)) (node (lf 6375596059) (lf 13893165251) (lf 14093884496544902529118) (lf 119856968712216)) (node (lf 1333091880732508196) (lf 6107586579) (lf 3522845) (lf 1333091880732508196))) (node (node (lf 1695889) (lf 169328817643540) (lf 15839297700) (lf 3309933)) (node (lf 18143619768329) (lf 1564735) (lf 974947) (lf 10200743943)) (node (lf 10625473221738958618640) (lf 120410416455883) (lf 17249050873) (lf 116560312827956)) (node (lf 7181000739) (lf 14899937478) (lf 3522861) (lf 7181000739)))) (node (node (node (lf 873787397950718084) (lf 15906250925) (lf 120960977551514) (lf 3350935)) (node (lf 5570224147) (lf 855785096552431766) (lf 130857723322570) (lf 3375485)) (node (lf 120407194837147) (lf 855787295642878112) (lf 8523849851) (lf 17046757502)) (node (lf 29139809902627) (lf 15906611405) (lf 3178765) (lf 128657088397396))) (node (node (lf 1368199) (lf 11879702695) (lf 8523604047) (lf 3195211)) (node (lf 46732801187861) (lf 136901614182553) (lf 139104127639757) (lf 1187845)) (node (lf 14832378013) (lf 1613893) (lf 141304224522429) (lf 15704662122)) (node (lf 11745435815) (lf 16040845519) (lf 3211543) (lf 11745435815))) (node (node (lf 1417349) (lf 11879702697) (lf 193520355377184) (lf 3162463)) (node (lf 10256524826167014998022) (lf 8389107757) (lf 140203773485231) (lf 14630821978)) (node (lf 12819112095) (lf 12101424440460528091144) (lf 14093884494345342271550) (lf 139648178307096)) (node (lf 101716168335525) (lf 186922681647172) (lf 3359011) (lf 101716168335525))) (node (node (lf 1433759) (lf 12416622757) (lf 15973810342) (lf 3441009)) (node (lf 1261025489527685128) (lf 8523341871) (lf 1666398940256026706) (lf 12080021511)) (node (lf 725166411895472272) (lf 129207314768067) (lf 3195139) (lf 138550545711156)) (node (lf 129204361715875) (lf 14899789974) (lf 3375413) (lf 129204361715875))))) (node (node (node (node (lf 548899) (lf 7315234859) (lf 136354006204568) (lf 3522869)) (node (lf 139273) (lf 1396180759832092710) (lf 16712016041) (lf 3391859)) (node (lf 7969714099905612644488) (lf 12819292335) (lf 25233924214) (lf 1105992)) (node (lf 2886000675) (lf 5167996997) (lf 3326211) (lf 128655075131446))) (node (node (lf 565253) (lf 1433647) (lf 139103053766861) (lf 3342661)) (node (lf 10403111059) (lf 101717107875993) (lf 8389501035) (lf 3506557)) (node (lf 2214830107) (lf 1153024871049330848) (lf 8523833435) (lf 12080021521)) (node (lf 11611218085) (lf 5302214727) (lf 3326221) (lf 136354072559706))) (node (node (lf 684626317392527492) (lf 16040452267) (lf 14967070927) (lf 3195219)) (node (lf 117110136283283) (lf 4093992987) (lf 1957999) (lf 11274616837)) (node (lf 1302559) (lf 11953868503918561476612) (lf 139104060407996) (lf 17046683665)) (node (lf 6715398561535624495238) (lf 5436448841) (lf 3490073) (lf 6715398561535624495238))) (node (node (lf 918828892453732484) (lf 1482899) (lf 15906709701) (lf 3440993)) (node (lf 12282175639) (lf 12685058205) (lf 7449976881) (lf 16912449541)) (node (lf 12819095703) (lf 58829040083011) (lf 140754603065534) (lf 119858042454056)) (node (lf 8560118005452542083208) (lf 121510330671253) (lf 3424553) (lf 8560118005452542083208)))) (node (node (node (lf 1597573) (lf 90673421238059478307651620) (lf 12765696389844702937114) (lf 3473719)) (node (lf 1187977) (lf 11437512784544503480342) (lf 61030076801099) (lf 3408249)) (node (lf 7969822190145161560200) (lf 17114325151) (lf 3080313) (lf 14630838362)) (node (lf 11208532131) (lf 7315497029) (lf 3482023) (lf 14227767368))) (node (node (lf 1613957) (lf 7449485359) (lf 995415378645057692) (lf 3375433)) (node (lf 29138736029715) (lf 12416622745) (lf 68726792478765) (lf 3408255)) (node (lf 4093911069) (lf 6644342851) (lf 1007707) (lf 589841)) (node (lf 1368103) (lf 7449862223) (lf 3260687) (lf 138554169589866))) (node (node (lf 630813) (lf 8781505959783715651750) (lf 140202699612319) (lf 3424597)) (node (lf 117110136348821) (lf 1414197357364871194) (lf 8523735119) (lf 12214255621)) (node (lf 6375612447) (lf 954875284410613892) (lf 69826975227999) (lf 100065759117336)) (node (lf 26940786663433) (lf 5704933443) (lf 3244315) (lf 26940786663433))) (node (node (lf 9961593105864873607174) (lf 1482805) (lf 15839592644) (lf 3195235)) (node (lf 1253401) (lf 139100905971885) (lf 202317522141232) (lf 139271)) (node (lf 1318945) (lf 12175256455500821782594) (lf 141304359002361) (lf 139649252048936)) (node (lf 3020251171) (lf 120960574849172) (lf 3195179) (lf 3020251171)))) (node (node (node (lf 1335443) (lf 15906218155) (lf 999920078253801626) (lf 3440955)) (node (lf 1543675923) (lf 12819292311) (lf 109412288167125515646877738) (lf 3506553)) (node (lf 6107127827) (lf 17248542909) (lf 140754200363192) (lf 16912449543)) (node (lf 1368227) (lf 15906480331) (lf 3178761) (lf 16912449608))) (node (node (lf 581639) (lf 7449468967) (lf 6376087631) (lf 3490121)) (node (lf 29139004497941) (lf 12416524441) (lf 16980484331) (lf 3539327)) (node (lf 12684861595) (lf 13624713411) (lf 208915598884924) (lf 14630469649)) (node (lf 10846892702916925472774) (lf 16040714443) (lf 3178773) (lf 139654889193596))) (node (node (lf 1417361) (lf 3288703017) (lf 23623090256) (lf 3359067)) (node (lf 1237015) (lf 4094074925) (lf 16040943823) (lf 14227767301)) (node (lf 6375596055) (lf 1630403) (lf 14093884496544902529086) (lf 128653061865496)) (node (lf 1333088032240467976) (lf 12470404363979179180050) (lf 3178785) (lf 1333088032240467976))) (node (node (lf 1302663) (lf 169328347742228) (lf 16040927431) (lf 3285391)) (node (lf 18143619751945) (lf 4228309039) (lf 974931) (lf 10201653272)) (node (lf 10805829789) (lf 120410282221763) (lf 141304291885304) (lf 119858847760436)) (node (lf 10994736874783114616866) (lf 14899937430) (lf 3178801) (lf 10994736874783114616866)))) (node (node (node (lf 1089541) (lf 12684992677) (lf 122060489179290) (lf 3547567)) (node (lf 10109185061857406386195) (lf 12416639157) (lf 130857723322538) (lf 3391869)) (node (lf 120407060603027) (lf 1153025970829459632) (lf 8389615723) (lf 10200743953)) (node (lf 29140078338083) (lf 1695823) (lf 3195149) (lf 136353669906516))) (node (node (lf 1630343) (lf 12819243183) (lf 8523603999) (lf 3260747)) (node (lf 83418980732527781374738436) (lf 9150418326558640242840) (lf 139104127639725) (lf 1089553)) (node (lf 12684861589) (lf 46734143692867) (lf 139104127525053) (lf 16643981329)) (node (lf 12282306727) (lf 5436465229) (lf 3227927) (lf 12282306727))) (node (node (lf 1679493) (lf 11879686313) (lf 23622975520) (lf 3277151)) (node (lf 10256632915856606773254) (lf 8389107741) (lf 17114718415) (lf 15704342533)) (node (lf 14966595743) (lf 1477220814650114056) (lf 141304358887647) (lf 98967321215016)) (node (lf 128104984289445) (lf 186922681647124) (lf 3391779) (lf 128104984289445))) (node (node (lf 1695903) (lf 12148056213) (lf 15570878630) (lf 3457393)) (node (lf 1261025489527668744) (lf 8523341855) (lf 8523817079) (lf 12080701492)) (node (lf 1335331) (lf 981897982156300482) (lf 3219847) (lf 139650057355316)) (node (lf 95669055742114) (lf 16711885013) (lf 3391797) (lf 95669055742114))))))
set_option maxRecDepth 524288 in
private def p2476952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24c048805700aa156417a82f30639241e47d87490c9a13fc28187410e5a240e1ff8902920b215c332490389060a9428d49018556043247fc64d00ea01c4211845491f7193402c8055089210c421a88fb0e821cc447ec58f0cce16362c686910a1d20d606b883491f715bc40548f981ce226a47bc30b0acd193602c80550c9a112421748eb907223c2326c74911c2016402a842f082223ac39684350e6a193439848f18a4a2372326c58f0cc619942ca858b0d56193447a88f10e8123d627f88ee91e323c439e85250992155427b83dd067a120c154847304c622c2478c07300ae12dc250826903fd23ae3a4843511e223aa479c48308dd23c629487489003200403748e991d21a32477c58f11db21fc28348eb8a061cc42c7866311d3165435585b291cf02ec13b48e58d26183245dc8bb0a19238e18a832291c3016402a843291bf07fc25148b180ae1b040c981ac90ff21fc34842a98126023c15488b091bb13242aa48db854a1cb246cc15708b9235e1ff874091ab0e0420f48d387961cc2468c3cb09d1233e1e584f0919b12942a348cb86ae0cea464c3cf07a21f5a463c26504ce0072462c2870c1a163435885568afb1a6c2be47df8fbe01ba1b7c499092a0e241b742b3856607aa461c0b704e9230621a84188b3b167402948bf85b614da3e3c0bb07bd167e3e3859e8af70b6c29a45798af615e245ec507017622ee34b883707bd22e605d8274916f07c40fa840d0816044c08b836d06d21f5a31dc6990c7522d605480ec91670a84458c1bf03d120ee176883a915f1f9c1bf48ad8aca15a418787e891570e641a748a99152130426187e100ce0bb42a248a98a82150c17587e0914f010407f48a587fe1e8a451c4390f4d228620f841507fa029c21481228fc310a43f0489f861615a244ec4ff0a0d226e20083f89133223c1f048978d0218d244ac4a508dd224e41c8554912306bc240488f8a1e2236417868e90fb100c43bc2bb0a3121d6201851890e714cc40fc8290d39194e201851a86bf0d7c3718653004a008c13b85ff8bfe162c406c68f0a1d194e329888c87470e8c43e465d8d321972329c35f0dc621b443b86948b670bec2ac458980de16242d9459185b60b3a1fdc3cb08b90d7e06b83fb0b22207c1af43fb87f616461ff86d70da616442f2c02700460f8a2c8c64d0b1618c443a458f8796115a1fdc3fb01ae0d7e1af858f0c0621ca1afc3f906a2009c010835e87f7035c01380230042223c1fd82f501ae009c0128023004215d437388910dae0f8c326864f0ca6162c2c685910b861794351860501fe14dc0b782d5101a146c18e848904a2076c363480d804a008c4064891804e00843f983f9086a0d4436983cb06ba18cc2c6866708ad0fee06b8027004600842b986eb07f6223e1ff86d70da60f2c1f1864d0b1618c4332835d08ae0d4421a83fc87f7009c01180210da60f2c44786d707c619342c586310cca0d7422b8351086a0fea447c3cb004e009401180210fe60fe421a835106ba18bc31885950b161aac2ff85590a0609dc446c6cf04c61b2a2f6c2e90a89164e2c985ec8bcf1a4c2f3482d890e20b2445c43d0ab91f0e3e1860091131f0c3274887837e11f2442c4511107137c2b248818492020a43fc58d0ccd21f61d2855490f70ac428c48798d4217fa43bc58f0c6a1b4c43ac0270042209a439c0250046203428c486790ce17f22e3c66d0b8d21c62c686908b971a642e5486f8b1a1a44284486d8a02142a435c2f5050d16ae03781190b56173634d85cc90d3142c415855890cf165435585588bd3163c2f44865888e0dec20f48638986019a430c57310bf121c15c851690bb173434d85bc90b70a8414e48598d1e215e350869e90ab120c23d4853905217f2428c3ff0a35213e1ff85188fff009c01187fe909b0ffc15c851a90970ffc424c4830a35211e1588516908b0a1c3e885fc908715cc28b4841886a0fda41fc44b07f920f6263847c8c0f164c303483b85d6019a41cc82b0a1520de2c88652906b0d441fc481f8ae615d440f483384ee20c6329866d0c0920be350864c905b0acc28d482b8d1a20a635686aa904f0f2c1b148258d221a4c33e482388920ff2410c6350d021a5240fc6eb0a3a1b9a40ec26b103709a400e45e18d16178240cc575102f0a9428b46138b2a184a40ac5710a81204e012802304ed204615285188bd718dc2f5480f87fe120c158851a901b0ac413b86ca90170ffc404c4830a29201e26785568c6f164431b4805896e150a401c06f06a620062d6862b8d1618aa1afc63506be1b4a3ffc3cd07c11ff628687e58fca17fa3fdc2e9064d17c633b85f08ff30b6c13947f78732019a3fac4b10966014a3f3c3950fcd1fce1ff83f68fe318ec34c86208fdf11cc238839b069d1fa61dd87e88fdb13841dd80828fd713fc2ab47e9849a020a3f3c3970a811f96350868e8f931f2400447e3833611d23f0c42700cd1f7e2d587dd80a615fe2bf859e8fb715ec05a85798af200223ecc37d09411f5e00480530af21a642ce47d58d3215e23e9c68d0fa31ab430444bf897e12f403347cf86f61f3622684148f97140c17d85568f9301bc2be869b0b551f1e2bf87c58b5601ba3e1c58d0d451f0619b849c8f7f06fc23f47bd834a099c13f801d06960fb23ddc1230016019a3dcc02b014604d4091807100cd) (q (ReplayFast.packedGroup 6 0xf40e3434f805e0d3a0d6c02d0359252e015894a91430e4c45049658912146a4b1c37b082925861bd84a092bf0d64240495d86f6135c24e46738d0219ca4adc1a703d5180634986008ce31a84338459f8a3a133c268859f0a6516a62d4806e8b3f14744a889550b3d25660b7845e92af0d841b1832b068d2556171853692a708e411b828692a30c0c3fac43f0ab1167e2cf87f4929f02dc17182748b4b014c33085a48cff129c29a45f98cfe1a04334457d8afa00222bfc25900a615fc2fc46258d1618924a6c22d04560a1a311c69b0c45252e051813501a925261a8847a928f1484299494589aa15b24a1c4c70ad9248621c8920928311242b6493f90ae19ea34cc1af01ae0a72314c6990c5124f617d82ce9277108c2a28419082a088c09b87e700cd24ce35186670a6e04bc22c490992121f2a498c4f3125b142c3f28272925310b421580668fdf1fbc492c02f08e51a1e34384fc910300f44404903805600bc1f648e387fe0faa470c16707f916a634c85a891430cdc1c0481b805600bc1f7466d8ade1592327c51d0a651836299888907b90afe349864e856b18d414f80710d821bcc0818741056a183420182bf07fa22d414c88a108fe144449642bf8c6a0a7c15f8939083d0afe14f8635056a19b42118093012201cc03880570d8201d402c833907020d3c40d82bf0a7e14e449288e2903701d419c8059070211dc24d846e8c1b18d414f83f50cda18322e2c6930b8919b6499866d1039183614f81030e820ad430683f68cdb0ce420f460d80e21bcc2ba8519057622d215ac2b502061d0402a805907fe10ca15ac66d0e8a040c3a08635053e01c402a807500b20fdc06b82b50e5202a4091826d083e006c1c0860d0e921a7e2b989248c1b1f5435186930c1a1cb4348c50305f60a2215ac8e102061d0414f83f70cda01c437982b5116919b6081874100aa016448184328c671a4c31942bf893e06640ff427d81ae0ff2081c6350206108c3a2827d0e7a0a4642c88fa84fb18d4081869108461d1420083e50a0a024c048866d0e9215dc27f851d0a0e1a3c350869f0a6614dc25282d508ea11bc191832704fa121414882be8cdb18d4348810308461d14200829f00e21bcc26a856d06161cb440d85011252141a304c5250aad040e49d829f12621cb428088e10d22141c34686ad0c121cb41fe80d70de601c445a81030a020a2417d866d0ae21d2249dc63511c20a7c360807500b20d5c1a788c71272107c1c084b708de11d424288b0927301c402a89378156048a498c29f1262039c1fe8357103924d6410835a903b1b04379881c926701c402a826b024524c63488505080d22861fe80e904d222841be801c925b01cc03a8299052e12042b484e2903700641ab80ed07f91a46348829f07ee03a41fa86c10de6206a348c6910e8a0a7c39685010a120fd41ab89298d1e1a8434f88c70faa1ca2463c6c10de6231a348c29f07ee0a7c36086f30d2203a41fa881b86ae206a348c9290e920a7c28786910d1a1ab4304892c925f0c5418e492d8e5a035c14482fb0e5924a614f86350a1e1a4434686ad0c120fdc06b892901ce1cb42b8856912570bd4144492980e21bcc03a805911fe03b400c80a7083e0e04493c571124b13542b2469189fe1a443a449218a4e224a2cac59507ed236e049809105ea0bec46d8324923f035c3f94917837211f242cc8590a1d18d602a80590c6a10c2487c8d70fa9242e241847c8c6b1cc448585710c6a1ce43a4890f0e81242e31a8741122e1ce414f891f0e6215944858748923f13fc2b287488c6b120c31a49198d6613bc3dec6810cfd18d648b863500ae015436086f300b2146c28a8539085e11f423881dd032e1ef40d649178c6a01cc02b805500ea016448c8741123e2484241846f08e2245c217834b06fe248e0ff84a0924301cc03a84e30ade202248fc539101124662638919094a1cc448ec3cb123713a42c6867c911b141c44683dc923318d414f891908de11dc1fa49198c6a016402a829f085e1b04379834b07ea0fdc23b80a908e2064c00e491780ea016400d819106fe128248ac1a9090a11ca447c88f07bd1fee049809105621fea488c48508dd16b62d6806e91eb23ec46bc8590a0d18d639c805500b210bc218840111ea18d446b46918a0223fc396463592221d24390829f0a1e1a54348868d0d021a4c35686350cce182439883fd07960d442b8845f06c215a407a82f511fe1cb4489c50105112446398890f89fe242e21c88ee91eb242c3a4843907fe1cc43a488f50e81242e14f84010ae215a403886f3052e22d2483c66708bd23fe2b8889e8cdb024c04882f5064919ae336866a91f7147c474c4a70a65165606b8288856b024404782b5080a165245fc5730126024418582a50649207e29185368fab148c45f464d80121f542eb429f853e23ec47f89070c9a10d440f874107fe23a2484c4e90d571aac356867891d31d243a2851d10920ac4394890b0b661cb240fc8fb053e1cb448388ff0e8a1d2421a85090a3a23a22cac0cd021d162e40f8536853f0a7c4848741120e142214fc8fb11fe1d143a4851d120e10d404980910d1a1a3c2ca858b0d561a7c2ac853705ea0b5418e829f05b61ca2486c35707f1242647d874911fe241c21a82a504c61d1428e87291212242e35585950d3a22fa484c7450a3a) (ReplayFast.packedGroup 6 0x1e0c17d828907620a1a4dbc58f0f1d267e3b687670872267c3b588390aaa131c4cc88f10ed1267e3b384390eca0f344db87691372192c414899f0aa926e64dd8519057626e24ddc40313730f7c05d874a936f1be4363872311e21ac435784fd0bba177c4c08463116e10342058113022e04541b4836b0b0216842d682d705fa0b3248fc435123d26d60b7845893670cac1a949b18a121daa4d7c3cb099213a24d6c3ff0a2926a6332858e932b1004475c0e707ed15262a4880b132a10e421f843d0ece1ddc3d487a70dba1ce44d487a50e6e1c3436d83d90f22142c347869510f21ef444b83cb099223aa4cac549101625dc37687b50e921edc3d5877f135210dc21d87b1131b142c34786950d2e21e43de88970cd62604027c76f0f321d1c38d86eb07b20f2c47584cd0b5216242eb86210c5a013a4c0c46107a617d2027c79907961dbc1ec835306c20d6c0208347009e25f60ba845e91d713bc274825704aa12a42d486210b3a255c16c81d104e5152640585490f6a237647787988a93202c2a488dd0f651a86350875a91bb23bc3cb45498a921b34394877b135223ac3bc4635878a115a2a4c9ad0a9225dc2ac8555132a131c23d847d06a218d44be89810796070c2838695112e0d6c19e88af88e611bc11081ac8c6b25dc46e4549915e26bc2a486b110e2141c4c6454992062654283868f10f2152431a88ef13521e4a2a4c54907d522be45789af91e226b635886b510e219ac283858f0f2926ae16b81a104e522be45787ad11de1e4a457c4b7115e150431a892907ca00b423a49a9896e22bc4948540934f0a943c049a587961e4a457c4c30a86087c10a8475093e12841a583b7115d15261f480ad08ce09d416a8548934716cc40b878a93431de44cfc4c713312676478879c933312dc24e85410a861f9c4cc499b896e15042a1846f073226660a1842e8763036c0d781b107610f0617d8289050e036c06c81af076306cc2c0847d08fe16b4263835106d60f041d8497d8f261b54398897c932f0d2c19d499591e226324c9c3cb13230954277498f85fe0bf43ef498d8dca1d044be87ac931703c422c4989880a0aae1558518930f045c3eb4877880a21da4c2c25102de0c924c1c3cb06c1260617d87870da21cb44be497f811a022422e497d92ea10b4215897b897e20ec2a149798e72005400880130c3d25de294852f0f5525d62a0854505da12fa4b9c5bf0b5925c60ba85870bb518660ba83710c32176a4b7c6f50e3e25ac3aa496d8bae05d24b5c3cd08ae11641d185a30bb605d4093812d081a0f7c15f865a92d318541b8496788a2114c00a49258dc61c4c39f875908b2115c0b981710e3b0f241e187de8e33141c27f85010f191c5602081da8e1f0704240470b8f1216cc3da470781020ed4381c4a3042e07fa37fc03f00760fe237dc5210a3e1e9237bc5b311e21e1a379c16502451aee01689248cef003c33b869a8b67140c2d946ad8eba1dbc3cc86a1879601041b04039811e00e234dc34b06fa0fbc24e8217083a12e43dc469380160034136468b803606641bf84a28cc312741da86608d130fb40a083e88cef0a7c2108676843b098410e8211093d1a1e136803b007a0a72342c02d00560a02340c03f007a1202330c661093e11d4337c1910cdd19de208842500ce085e24e8217094519be10981ac8cc31f041a6837f0939007636c801c8cb31b4432c46578dd2195a324c6e50c91191e37686468c8b1b5432246438d9a190a31fc6c50c7d18f6364863c8c3f1b7430f40838d82020a30ec6c10c3900e60148038808f00a40234045810e0112021c087008501160188044808700c402140838d76020a00ac0150105004e009808280230044041401d8e16007232cc7030039195e38c801c8c931c5400e46478e3a0072322c7070039190e37f801c8c7f1bdc00e463d8df6007230fc70f00391876379801c80f301e400e407780ee007201fc03f003900f601e801c80f701ec00e403b80760072029c61d00a5002630e800880df198403745858cc216122d1c6770b45161e33b85868b0719dc2c146198cee18fa2d8c68b0b61160634585808b7f1a2c2df45bb8d1616ea2cdc68b0b35119634d846487af1a6c1eb46158d3618f22f7c69b0bdd16e634d85b889fb1a4c27e45f58d421a1a0c6c6a10319027e350809e8bbf1a8432c45dd8d4218522dac6ad0b6916be35685ae8bab1ab432b420f8c3e083a098c61f0261174e30f86188b93187c2e443b18d020ec21c8c681072113f634484fc8b6b1a1427e44658cde11921ebc64707ad16c632483d6876319141d843918c860e42107c5f5041d06362ef818c8b5f17740c641318baa04c22d3c5d30261027e2da809e80df16c403745a38b5e01ba029c5a700a516862d080528b0f168c02940098b0e00222c2c5850011160e2c180088b03160400448b78a5a22da490c4ff124122b601f88ac92a3140c4a847ed807e1fb206ec03301b905d60448174817f008c05f47cb8a521f2a12cc08b04b1037e01980de836f00d40db4353806e0d4a1a2c02706890d1e0138346808b008402240438042010a45ac51d0fd51fee2ba87fa915700bc45542a9890e0aa2024c03b116900e601c804881a300ac06840d38056034a06ac02b01a909860498260808f00e4023417d812205f23f4c03f0fd103b601d80ec838f))) (q (ReplayFast.packedGroup 6 0x177404a855301e60b6408bc27502520b3a079c4c710f21db437387430e2e1e8408b8277116e1e2c144828712a6025c0d787c50b721f7424080bf0f2e0d440798388916f131c45b87a087af0f5c2fa4117898e1db437387430e2e045c3c5828712a606bc0e687c50fba12043cb835107130f141b04117899224ea04ac76d0f661e84284868f10f226ac34688290ce2177420486e70e861c5c2ab87cb05fa1e2c3e289950eb602541398275033a02bc05b896f0afa1f741b384610952124a04ac7cb0f161e844ca875b0e861c5c2ab82fd0f8a1db43d98879135619c437382d905860b043ee809504ee02bc49d838908c2045a04ac7cb0f161ecc138809512771ebc134826b0cae0df404fc357132d02563e5878b0ce21b9c37487430e2e0e2427d8461022e025404f80d707fa09a41ab803e871312541c48498916f1e5c4ca826904d61d6c32b804106ae22440eb445b8f661e843b685090d1a20a42ac82fd05fe1554347887913561a5c3358695112e1ef42ee84090e861c5c49d88b704e609d40ce845b11e225bc26787c492df17342f781f705a2026408c445b8ab20bf417f87430e2e04a409688f105a2116c0fb83a30bde1f1245bc55905fa0bfc16a82d9116d24ee26387450dd2066c13b80ad11e21ebc33784a3093e0de425d846d00ce10941f748b78ab20bd42aa84cf0dce1d0c38b87c50b521f742eb88b708ea129422c816f07920c8c12884f0919312ec23a48b7867a11643cb817510df0f14433c04106c520ce1ab84808c7718ec3dcc6ed0e9222a231dc63b084615142a08223103620cc43384351276106420a805900ea1ee41f784b71141219e2118541103622a425b88f10e7920ce211881b0d6221bc326c7411151134e03584d30c991ade26887c48cab120c4d1464d90161e82269c4d30e9217262e487a289a7134c31d45ab846616aa31dc6d90e6a22a230cc975084e10a44bd44d3884615142a082230b92016447184d30f7223022e4c4230a8a1504111881b127612dc2608067026e04fc20e83ef0a930ed445044d384460b5440d83ff11c60fa4056813f0736019c13a88db10cd01ae4bb854900d61dfc3be877708720f543bb843911e226842aa43d58d6a19ac107c58f0ee5045e231857d0f8a0bf426987ea822b13243e5406b8a9225dc03586eb0e361d1c3b787b70f461eac1e681150f6a142c34786950d2e20bc43c85df0bea1ef433587c707be0f744d580bd016a0cbc08b84370876083c13982d5100a1ec423185830af2176c1ea859c841f0cf43a3871b0dd6066c0ce84750af2160425284b70b3a16b43d8838b099a13a208bc32f0816115c1c383a10b3a18ec2bc846306e104563d183cd0ede1d1c38d86eb10fa1d7405d82530f8e04540cd8655086a17243cc804101f6035c24184730fde0cd41fe4115879a094c3e3819d0342192c41785d50b6a1994206840b08ae044c08b8333070a1f5a035c54912ee267c08a806b087210fc21e879b0db61c3439b87a90a161a3c3468697105e21e4414866b0c9a1f142d685a90bae083c4d587c707ba0f7c05e87dd07ab0e2c4be420f8f361cdc38686db079e0f442c0819d04ee09cc05e80bb05ae05d43ee845f078a1e42035c20f0a161a3c3468697105219ac2aa806b0f52131c35b406b8ab20bf417f897f0aaa177c41783cd076225ac2fa840b07ba0f7c22c800100d6123c1c380bd0c31083e3d085090d1a20a4107411592ee04543d087a90f6610e41ea85590b660ec43c5875b054a21d21eac3cd0d620afc3e3887d0eb504564bb811507aa10e421f843d0f361b6c38687370f4e19343e285ad0b5216fc43e8755017620cc12987c70342194432a88970c0e09d416c859d0f2201041a183c506c520ce21f8439079e0f4438686db0afa06742e68737017609dc2fe86050c2620dc2e3879107c6229c020834302e603ec3ee811901be0b5c49e464d85fa155c26384d30c9920260ce81a111910f564bb8555098e0f5435bc8f10c9b26643d2448d84ee10be41883e287ab25dc2aa84c70ab20bf417f83d50f3e1c4c39f83cd076225ac333866509fa177c205848f13321eb21eac9770aaa131c2ac82fd05fe083c1e683b11012100c4b789990cce19943ab84fd0bbe123c20543b1879a02ec3e3864b0caa1754303840d058609d2129c0bb10661f1a107c555098e083c4cc879c841f122c4ce41158d5e177c35883b10f3e1b8c389873f0f4e0f3421c84fd081a102c0898117022a0d9410787ad133212dc2a185410942050c10a8247085e07fc1cc819108e9083e19986af0bbe1adc45b846306d20dac246857d0af216743e282d70342094c10743b18d620ec421c879b09061cdc38686db0c020afc28a84030eaa1e4405d827704ea06740d082d90f8e0f8c1e083430b390ec61d8879b0e6e1c3436d86b50cd61ac430082bf1012100c3aa8791017609dc13a819b033a068416c86350b3a0f041f0833d090611ca1e0c3cf07a215e21d8c6b50cd61ac415f83b107820f343e388090806115c1e5875087831e74241899a8763202420186b1057e1abc4c086b50cd6177c300881307620f3427e840d0f8e11642318113022e045437a864d02e90ec6358860110261ad4335897f0d5e260447286b30e121d4c3c783b109fa118c241881707821e0a1d8c7090d6a19ac4bf86b111ca1acc1ea8483102e) (q (ReplayFast.packedGroup 6 0x267605e827891d7100c47545b9857e27342ac843f086a155c1198601081209cc26989ab04ea27440ce80bb0b9e17444ce85f1080607dc2d783f70b72039c3808580936310fc3ea86a310e227244d849d38f8a17344e8c4d304ea02d408c49cf833a26124e6c3d1016a0f7a4e4c7d50d460afc2f286a70cd61a7441488710c020b6c283827309a626ac13a87130e7e067405a81d4874b011429183a505b61f543518601139209d405d887d0e9527263ea86a70cd61a7441486a30c020afc17e82ff05b6204c13984d3135609d40ce80b5017627224e5c87d10221d3a4e4c87d133b1c7c37a81d4874b1954487876a843711642aa845702de0e9419083250b52086c2eb82f3024a05d241bc6e505ea10d4368c0e707fa09a413583570d0d19563ea86a70cd61a7441486a310e2180415f82fd05fe0b6c13984d31356204c13a819d016a141c389873f03ab267c035c43d0da10116035804503a908de38e8456845f13243bc41d583aa1df2103c22f046e0764020877283ab1ca436688a883a716a43e281d3130a22ea0e9c0b9016216741a0857c8293081c16840f382ae0a22022c06b01e605243b687b7008a1d6c4ce87b3017614a437387430e2e10240e982750bfa18143098829106e07540ce8655087e10f44e387c505fa0b341198556938f1f1c4c2c3cf07a215f20eac0bb081226743d981d304ea18142e385fd1052184c30185e90a521d0c38b81d5059e0b342ac855702aa08cc21e87c50b9a1a6445387968d3305540b9811907a2094a06fc09b01bd075617a82fb0f160a943cb8041114e26140ed41d381760b640ea869912761e2c241819b0a521b9c3a1871707b21e5c0e989c70aae1ac415f83e1067a11ca4e3c4c7137721544dcc3570fdd074e1e783d11012074c1a1864b07c51a6617d893b0f15075605d82770c0a171c41b85fd10521f4430185e905ae0b6416a85290dce1d0c38b81d50ab2155c21f843d0d321e2c144828712a603640d8899f8b5216b42c083410b391a6615287970082229c0ed816f04a20c9a0eac2f505f61e2c152831f064209440b781d50d3203e24cec0bb0a521b9c3a1871708121434347887909a626ac13b819d1342267417f82fd099e266a45bc19503fd21062fe88791052156421a840307ee16bc073878a808b10243b6804510fa1eca2d7c60b0d5e0a242ac80d71081074e29487d10c2620a414385590aae25440d8843d133d0116285868f10f203bc37387430e2e186413986e70e86142c3478879135614a438b80ef0c3226f417e82ff0d1a20a434b866b09a622dc21e85a90b3a165c4cd82fb0f160a8c17a86950bd220bc16a85af0bea0c7c0c4825103a60f741a180448c33142c34788791356134c34b866b0d1a20a4294819d1342267417f82fd0aa622da2d7c4fb0a161a3c43c89ab09a61a5c335868d105203bc29486e70e861c5c4de82f505fe0bec17e82c1116e1e2c21e82a301ce266c14e81af0b5d0526079806b029214a429687b10dda1d2430c47b9869e11d20a4c1490f71268e134826b0c8d193622d81c307fa111c1c4445b83860d641c441498292116c4dd864d0a161a3c346869710f220a4335881309a626ac13b80bb134626e44de82ff05fa22dc21e89c4916f22dc0ba8458937b142c347887904ee02ec4d584d310261a5c335868d10521a542f487eb0ab210fc21e89bd138b16a42eb859d138705d41e4845e9383021c04581da937f07bc16849bd845e08dc0ea49bb881200940ce81a10c9a142c347868d0d2e21e4414866b09a6268c4dc899d1342154c17f82fd0da2266e285868f105e266a4dcc6b90de222a24d0c50b0d1a20a42ac843d087e155c347887909a61774417819d004a26824d1c6bf010a22a24d0c999133e0f3c1ee832f0be9267e2c185810ba216b408c899e8c9b1b94326499f84660b4a4cec50b0d1e21e4269868d105220bc2aa8557087e10f417e899b8b5216b42ce83410b0226661e880b511750d061e7834107b925ee389873f12f617f43e88613051225cc04d82ce92f7134c13a80b50e261cfc4b9897b0c1525ce144895312e603724bdc5dd059e16ac1664975867a11d245bc5d70b521b461d1845682931b440a446e192721062368c6d10a86150417582b50fc200b401784748da318ec45484b709921cf231dc4b709921b820a4c45b029210fc31d88b70da1236e15d82a50e9d22de35886b30c021ef440984d3135609cc16a85450a860ad445b88a88c7718ec368c5570f96236c368893b8906205a31dc45b034200940a4843f086a1ac435786b30c0217743de84d30c7622dc45482b50a8a0b5420c811111b60b3a45bc4a50d721afc2e4463b8a86150416a82eb056a09d43f080bb116d05260a4863a916f21f4362414985fe155435a866b0d5e177445b854505aa0b3c0a48458916f22dc2aa463b8aaa24ec46d863a9277102422d85550d621abc2ee860109a6204c49d82d504e609d4167819d016a04642e7863b0de20ad42c085410b7212dc39e493b8aaa151445bc2b50c751b4636888a88c771ad433588a90b1e1b522e4c4eb09d2095438e45b9879e118427e44d385b202f413a445b8d921c9445440f380d603cc29487490b921eda079c06b09a618ec07987b687130054008803c81e7116c04ac76d0f6610f421f84350a121a3c43c89ab0d1a1f4434a88970bd2) (ReplayFast.packedGroup 6 0x5cc09880df01f1173e3b983cb04ae13ba2e5c6fd0e4e1f1436587dd096217222ddc2fb0ee20a9417e82ff05ea1c9c37e86cb0a6e14cc16a82dd05be0c840b784b10fba1f1421e84590cc620a44f8423190fa1d3207ec7270dfa1b2c283868f0d1a1a5c42b88290cd614dc299806b05ba0b7c11885570ab210fc26880fc8b6f01ac2d489cb0bae0e344be433381ce0a8c190831f053a05e411e864c84631c9c37e86cb05fe086e17e80fd8f8a12c43ee4009808a002416d87d50436275c3d186a70cd61a8c438863311ca180413a85090f6a03f44ea82310f1a262c144421b8ede275c3d187d50d4e19ac35186330c02148c4d5890f0f6a03f443e875d129e08c43c682f705f21d1c38d86eb046d03f621a887d07fe0fd41a886ac817f039c134826b121a1a1a004c0bf008a0b6c29180090e461b1c37c876708720cc43ea82ff05f60bf4351869d0ec2180443885d5105209cc13a85550a161dac15280fd109e1d9207ec3cd016a13f4205818501f9002605f80450a46002419889f9113a1e9c19887370e1a045c43e8a050ea90026155800904360bf417d82ff05b6204c13989ab04ea067419984390faa1a7435385d5105219ac2db894f015e10e44bf838513da1c022dbc7d50d4e19ac34e882907b227ac28cc97f00d611642d4812d12d90cce17d870d0e6e1e144f1898913ea1d5210dc2fd05f60bfc17a82db0a620ccc3ea86a30d3a1a9c30088710baa20a4335881304e626ac13a819d113a1c4c39f821b091f253c0578385887201ac22b87c50fba15f41c283d30815086e3c4873f0e2610e43ac82a304350cce4fd87a680130b6c00483310e1a1cdc3cd87d50d3a184c41482cd0aae15644038233087e2722198c4391405060e351869d10e220a428388a30ab1002617d8153001224ec3c1400985b61f54351869d0d4e18042ea88290cd6204c13984d3135609d40ce80b5030610e41e68555081613f41d4848f06660cc41b8864100a61bbc0044331870a115a0c1c0b50faa1a9c335869d10521a8c15f82fd05fe1c3439b81d482a719544fe40fd87520ccc3e440bf830603f43b78409008a054c05f82ab8c0e1aa43ea415182a2026c08c40bf921e1ed429181170e8e1bac16d82750faa1a8c34e88e50c66184c16780bf0b7627640a882890f1a08c615288a50a3102fe04c87a30eba02fc20282ab0b6e1e342e5828902a204620a9c18301fa1dbc204804505b6148c48787b50faa1a8c34e86010c66184c13a887d0eba16ec4a7860104ea1d74057876f04e606744d586330e8e1c6c37581530b4a276c16885f3046207dc23084fd06621ab22ddc0ad0f4622941f6833d10de1e620a9c15313b116ae351849190e2227207ec1830812011429180fd0922280c08b86f90e460b6c21f843d0faa1a8c34e86010c2620a413a82cf059a155c04c85aa8923148c24845b180261922192c789064a1d62248c9e7022e202c000411785b6045a000c40905b61f54351869d0c0221c4309882904e626ac13a82cf059a155c2ac819d013208cc21f81190b9e17442dd85f1017e07dc24884fd0b6200044ff850d0e7d279e4f389fc822f2554351869d0c02184c08b4a0994061c2439984090faa27fc42b8753140f100c2d749e78e121ccc20489e7129e28164ff8a038ab228064fb86ae929f25543e1894e93ff10f421f82db0faa1a8c34e86010c2620a413a82cf059a155c05785aa93fb1e7c4fdc9f9113903f60c1804505f603f43b28761121e27b43b549f98d1e27de42b87d481fb060c022852301f9272e3ee806b0f89179e0d08278864b10d44ca40fd93be0bec07e873313da1caa07ec2fb05ea10244f185c50bce272c4fa8033006200d438080fd054a05bc192825103b127d616d860104ea02bc4a78273033a26ac40987d50d4a1a7435386730c2619ac1b389f385fa0bfc11b436785fa0bfc16d843d0aa616b43e285810fba25bc1b384ad08c2124a4f8c4cf0aa9272e30082db04ea0bec3ea86a70cd627ac4f8812d08b210d44f283ff139527c63ea86a70cd61a7441482fd05fe01ac30089ab102627124f7c5db06bf05d438e845e8043008c010835f01f527b61ff881093d71c2443b86f493d3001423285b493cf21f43a949e58f0623ac3a949e38d461f524efc7d50d4621c44ef889d0e7d277e3ea86a30c021a9c335869d1052184c352867310e20b6c13a82fb0a161e244ef894f025a1d6422c89e1854620da4efc50b0f3e0b6c139819d04ea26ac409840905f61e2438982fd05fe0b6c03585ad0f8a1f744b784ad11e21c4c21a8553132a1d64057858108c20d9c24949dd86c61cba1d1c2fd05fe0e8a4edc27313561f5e0ce87d68747142c347887913561f743e2843d074527664d582750b0e02642e8811887471ac433385d907461f123fec7fd13550e8e1d1817508b9060e022818313af1f5435188710c020b6c28382750f6a02ec4eac87d0eb90e961a187988307011429183a503052746351869d0c0213f430982cf059a062c24881f7009a068408c80b504f1272616d85a30ba21f54351869d0c02184c4e882ce83070b6c3ea869d0c2620a416685570ab208cc0c189b08b7312440fb41838faa1a744148559087a10fc2ab82db0c260b3411982cf0d4e19ac3518601057e215c20485e5139a16e439186f90b461f142e88119017a09e41ef81831309)))) (q (q (ReplayFast.packedGroup 6 0x14a417d82fd0e0216a41d185d7138501162048529008a037c2ac82ff05fa08dc39186c70df21dac3b2850d01761a3c34b88790cd6134c13a845705ae1c7211bc5290ab20bf417f80f903df1b5c39987090f3e14343fe868f0d2e21e43358617046d03e6294855905fa0bfc2aa80bb091a1a643718713099e0ccc2e680f905ae06844d582530bfa0f444c2861303de0b44026811881f31c4c37180bb01de249407c86668d3302ec24685290a1a074c34b866b00d5037e29480df0eda1c8c36386f90ed61d9428680bb0d1e1a5441788790f7a0f8c269827504ee0cf416b819b0b9e155c26487690c9b12dc23a45cf887a10fc17e8553066616a438e87dd0bee0e3c12c84ec81bf10f421f80ef081214a406f87a10dae1ccc384879f0a1a1ff434786950d2e21e42ee87bd0bd219ac30b85cf0aae131c26484d10f3a1f1438e85cd0bde117c3268277033612dc23a849d04d209ac19b801c8c9b02bc07b8119059e0b4c13881f7030e075a2e7c7090e6610f421f843505ea0bf42a985a90b9d185e16c88c28b9f1c2439986d70db21cd438e859d08be13bc1c1816f04a220ec18e82950b2d037e21e843f081214a405d848d01be155c03487b30dc61c4c2e1c4d10b860afc30089cd1356134c13b819d133d170e2948435081202ec24680690dc61b943a087130c2e10fc21e87c50c9a131c26487ad0b86049416c84bf0b9e0b322e1c7ad0e2602ec24687c50b9a199c30b86e308121c7422f85a70d320b4c0f684b7093d169e2f785cd033a07dc4c289c705a6192c4f4811880d302ec21e843f0a5214340e9868f00d221e44d08276891b0234044808708be03fc2e2866681bf0bf405d843d087e074c3d986e30e260ccc06f80f9857e18043e389cf04ed037e21e843f05fa074c38985ad0b7e02ec141848d05b205cc26985a70c0a037c2e380f8891b14a421a843f087a0bf40e986e30dca1d0438983330c2e193433e86670aa602ec0ea85c30919193610182d703421f841298419130a04444df448d8e261b8c05d80ef0fba1c742cb80d701f613bc2e481d1071e12322cbc40707ed0756294882f10f227344d58277033a07520e9c0bb0a1a1ff43478697105e21e42e3881304ee06740e98033006203ea022c529008a1c94364876b0e96165c32685588b2f1d2c37c87230a5210d421f843d01ce0ff41a887630da2155c1e584d10a0e16a434a8597112e010c1b046d18d921c94326c2f50c310116022864d0cab1e7c477878e8c9b193439f88ed12fd1936294855905ea03f437287410eb21866151860781ce0a74134826b038a1a1c3268357107d173e0f6849e81fb14a42ac82ff0ffa081c285868f0d2e21e4335881308b2115c0ba85d907921f72022c435008a1e8439a86d90f3e1d4c073850907fa1a3c34a869706a221e444b866b00721e3c15183cb08be0d6c0b7833d020a02b44a582770832107c0cd87e1084e0ce41d988c9070101162948009008a155c07e85cb811a022439f85b791da117a022c0450b6e0234044890681fb172c30084d30b9621c42858759086a039c3ca83fd06a21c4c37182bf139a18cc21e843f081214a407e86650bba13441e587c506b617341a181190fba0b5c16745cb898e10d429486170b960b6410382cd059e1ecc3ac81ed0222039c20c841f07fa14e421383390766127c1c045cb8812172c3ac86c30dea01422e5c66701fb10f421f84350812039c1fe83510b961c4c3ca84d1079616a407e45cb8a161a3c34a8879112e204c02885bb8062260c38240518a5218644de40458b6e014402245b790e2142c4f0875880a3081c0288758840f142c3f284d280a302f416c843500720a8c07383fd024a199c134826b01aa04140b7845f0b4e044420f833900970f2c32240458cce01143fe87130eb20a8c028804b0a520e8c41b4045808a009c01183e31062204a022c2fd087a10fc02282a30dea271207ec5d712f9011617a8435008a1ae436886f4808b0bf421e843f13890026022852300121dfc07e8775040e202c3bd85b709221ac22dbc77b11ae1ddc21c877b0e4e1bf4365853705be227443f821a840f002402285230efe03f43ba880b040d0e36268899086670bfc17e87c4840f00243bf82070d6221c444e877a841f0c1c118420780121dec02285230efe1c9c37e86cb041e142c347869710e2215c33582071266086e2ac82fd05fe14dc299845700d60b741c687de840f10f421f875f0a161a5444b85e90d1e215c39386fd0d9614dc29982dd05be086c2ab82070f8a1f741c6838f10ce1dca10dc43d087e1c9c37e86cb0435083e3bd85ab0e9a1dec07e87750e521b3429b853305aa0b7416f820f0b6615643b882f50665083e3a687270dfa1b2c21a843f132a1dc43e5850b0d1a1a5c3e8866b12a616da098c43511d503f639386fd0d961d7c07e877b0262083c351869d10ae0afc47288290aae15644038435087e0f543a6893b0ee20a24143895301b206c43e285ad130a16043b9833f07b90f5647584030b5e1dc2107c0fd0ef604c410783d50ab108c63948011002a004c321420f8ebe03f43bd8131087a10fc299853705be0b7439386fd0d9612c43ee87c509a2155c35987bd13261dca098c75f0b761a8c352869d0d4e1aa42e287bd105219ac118806b041e1bf417e82ff0e4e16b42df82fb0aa6173c2e582df0172) (q (ReplayFast.packedGroup 6 0x1d6421a873f0e261b8c0d882950f1106c621e843f0c02134c4d588e5057e0bec14381b1036627344cf429581ce09ac13483fd02bf0d5c32440518d661ef43588601057e02ec13b819b07c60cf423a84a5096e1e544d787ac800f001435886330a520a5421a843902be1dac3d987a7000e108c028841901de02541f7833d0f2a0d7e1e5886680d310040344295800a057c149c795043b1ad4335858e82bf20e400240c3884610041f580c307d2206c07383f9066a09a401f40b7878e12a4274404586c226cc4334005808a001405b87b30a521c2c2aa80090ab223c43d686e5098e0bd40af826b04d20874340415f852609ac134815f0d010a4e13582690cee1a0205bc0b7031715dc00440b7800a011405b818a84e3059420e418b801214a42ac88f10ed215542d98761098e0bd40c585290aaa16cc3b084c704d609a431e821d86ae0ff414c84808317062c13582690c7a057e383835708aa120403e815f0526087418e853b0cc1062e211826b04d21a6c31e40b7808a14a4002855905ea16cc05b85090d1e1a5c43c866b102626ac0c581d38d721bd438082a3017f100405f418b92fe074a0a4c1750b46176a07ec1c5090102de286868f10f2185c40986970cd61a5444b87fd0a5202dc2ac40f98e3e265439540b381661bd205bc03712fe27ca04ac13501460342002c0450a5210d421c80050ed61ecc3d386e50e82108c20a80070aae13243d68379107608da028c4390f4e10d41928759080201a443c85ae800f10d421c87a708461064088873f0e2610f421f852905f60bf42a98333064a1e2400382d704ae26ac30185fd0f7a184c0a484ea800f108c39f87130e821b9437180070c0618143de85c700a202dc0b988a70f2901463ee85c907060142003c0ef0846106439f87130e821b9437186170fba1c741c18795107601042a384a50b9219f431980fc800b10e402283d90a52001404a87a8800b0014285868f10f2185c40986950f7a177421e843f087210d40228529000e1c8c37c876708461064088876301f2155c16982cf040a08cc16a87c500de151c3ee85fb094a0f1412c84f081f31be4391843d087e0bf42a9806f0bf60f2c27484ef04120962003c0050a161a3c43c861710261a5c2e38695112e17a421e843f0872011429487fd01f2155c003870d0e6e134438e85ad0c561e4407fc04103dd001e2ee84350a52108c20c811105a60b3c0038089010e03fc13889c0800f08cc21e843f08720f6426480370f8a17bc0fb8003000e062c1eb41ef86c226cc1b140f98ffa142c34788790c2e204c34b866b0d2a225c3de843d087e10e421a82f505f6154c07c81ef0e1a1b7439c878506661f741c183c910761724277845f071e09440b7831d052a0ff41a8835b0f2107be30b88130aa60bf417d843d087e00dc199871d0b9207bc3ee838f10ce1e0201bc0370b7507be21a84230832206c2a9843d087e0ccc2e487dd094a0e0c0f785470e6220ea0f7c0ef00820f1407ec36106c60d4419e83fd07de03a409a80d080d3108c40d83e907d6106420a80ad026a028c0918337072609d403f807105aa0e0425f8546800b011421e843f087210d429480f900d21c343aa89950a161e14347868d05f600143e54069886a01a43ad850b132a1004346878b0fa20bec2ca406981f210d42118419082a044403440f9811a02242db4069887a10fc21a852900d21b1c37c874b0a162654347868d0d2e1d842ee87d10cd61f2c4a9893d0b460b6416b89ee80d310d4285868d0fa201a401980350dea0a2c059c9950e0101a6285868f10f2204c34b866b0ce217743fe843d087e14a40348557059e0b4c16c8233138901a621e843f0a520bf42a983330b46176c2f7836510360d7c16c827304ea0b440ce80ad016607dc1f7857d09160e4c450846100ea124c028c83b11990116294804500a215642aa82ff05fa01a439186f90ece1dac3b283cd11e2133c1998615117a03f2034c5290ab20bf417f806903de14a42ac83b101f101a6034865483a714a42ac82fd05fe155426785a30bb6074c28c82d904e901a6294855905fa0bfc2aa80690f4e1c4c39f88f1099e0ccc232c61501fb0f344b586670cca0afc27e85df07ba102c197838706e101a628580fd0d2e19ac4bf4051887210fc21e86db0e1a1cdc3b3879b0f4e01a43fe850b040e014434b82fd0cd6271211bc4b70a8d074e0ba871d08b9037e01c80e70546041418d8606808b1024294804501be16cc38587610f061cac11b80fc81bf10fc21e80df0e461b1c37c876b0eca1d8428582fb0f962664347868d105e21e43e88973050e254c05d87c70f8a09dc0c0898481bf10f421f84090a52037c0e987330e121e7c3c1850d0ffa0bec3e5868f0d1a21e42ee87d10c2e0a24143895301b206c43e285cd0bde132408c81f705a5074e21e843f081202ec24680690f661b8c389878905f6170c3e54069887a10fc0e982fd00d1037e21e843f0a52037c39987090f3e1e0c17d87cb0a121a3c34680058fa225cc14489530006001404e87c50bea132423240df8b9610f421f84090a52037c37187130f120bec3e5897b05b20b5c26883a38b521c742eb817508be199c15f88e5139a25ca06fc2070a161a343e880df00a200cc01a828f0e010146285868f10f2204c02840df8a161a3c43c88130d2e19ac438843d087e) (ReplayFast.packedGroup 6 0x43da876f0a121a343e88695112e1ef4347887900121edc3a3871b009a0564034827304ea066c0568117067a1e641e5836306b603e40e881cd075613bc11c806f0b46186c2e083050516025c06e411787de14e423a40f9867a0d7c3cc406980021ed40268159086a1dbc284868f10f226ac34b866b0f6e1d1c38d86eb05aa0b6416282c1009e1d7403487ab132a10dc3c682f7138901a63ae843500d1013e00087b501de1dbc28486970cd61a5444b85e90f7a1a3c33888790e921d1c38d86ed009e1eac21b898d0f6208dc49487990d5a0f2c433833d065623240cd871504aa200a027c4350ede26ac3a3871b0dd6108c20a82370a8e0d943d884a50b92125c1d78461009d02ce20083ea809b000446e402588460faa000c0010a5204c416d80250e461be402687650faa1a8c34e86a70c02184c414866b01660cc416782cd0ab2201c2ab81550466274a059c2fb0ec2054c21a88eb11721d2a026c0250262000402685290df21b1c3918a010ab2201c2ab8435087e13441ff83f50fe616b41ab80d70bc202a431e817f04d206dc3b0828f0b3e215c305404d8002009417d8761054a01343a5840510910136012800105fa0bfc37c86c90e4a1c8c09880ef009a10d421c843d0aa61d9c2d485f70526108421287d500ce1a9410187bd04b213bc1e58762809b1f54353866b02a500960988001009a02cc294833105b603e40948435087e10f408b87d50d461a7442b88e51052155c08c80250e3e281c1684119806600d437a828f0665009634e8613059a08cc16786a30c02009403785a30f8a17cc2e889d107a2261408c819d1339045e07c8129086a14a4198879b13ca045c50441298a52280a07cc52905b628042ac81d3025214a44a783310e1227fa059c2fb016610d407c89e505a207dc37a833391d61c02168c71f11d61caa0fbc7d50d46180434e86130d4a19cc16d8025087214a43fc82751356134c0ce80b506cd03e616d812901f21c240e9c0bb03631f540a8c7c304e904a639980bb091903e6294894f08720b6c3ea86a30d4a1a7430086730c2600943fc82751356074a059c0b30faa1a9c335869d10521a8c07c858f0e0903e616d860104ea14a417e82ff0a3102ce17e82ff05b614a44a787d50d461a7435386010c261754414866b004a1fe413a89ab0aaa067405d80af0e661c2447884cf06660e144b7404d800204c40d8843f08720b6c29482d1076201343ea81170d461a7430088e50c2609d414482cf0132037442e8150809b10f421f8439086a0b6c29480f901661f54351869d0c02184c41482cf059a155c26884c900de168c2f985d1078a0464026812903ee067413c43c5800602641e281f687630ffc17d88db10910096011802504f10e8e25884e885a310fc21c82db0a52253c16887d50d461a74300861304ea1fe44d582cf059a02bc0ce81190ba217c4414855709a213240fb42d18a52253c16d87d50d461a9434e86010c661ef43398613102609d43fc89ab015e067401b855305fa10fc21c852903aa0d9c04584ee83a702bc0ce8366836304c4500813105a214a42ac85b305ea074c2948555099e156417e82ff11e204c416882db0faa1a8c34e86a70c02184c335897f03610b4650085290ab20b44382858f120a1f52168c2fd05fe14a44a789e30b8a180401089ab03aa0a563ea890508ad0756046871c83630ccc2f781b108b20134096812704f20b440ce81f68363052422c41318002002409885750ed9054e2c787628263000400482950aea1e8409887a9087216dc21c87430e2e0ec2098c6e70e861c5c0a986b1057e180431985b70f2e0f2c0ea875b026206c43c541d58176185c4338277068620243e3415388121b9c3a187170a52054c21f843d03aa1d6c098878b05f61f2c42084d11356134c1d141d5887a10fc37387430e2e14a40ea855709a213243e285890c5a1e5c1e584650c6221e42ee85a688cb01042e141d5887a10fc37387430e2e0bf42a983330f2e0f2c0ea41538e8a1b9c37487430e2e14a42ac85b305ea1e2c0a987970b76181c3ad43b18a5215642aa88f105fe0bf41d884cf08ca1f12301c0e7080604322f3c0e7080624022e6c19b0b97120c4dd45c390ce0d8419f83528b4f02ec26989ab0b4e09da22ac49d0a7210520eac455079602ec333867d09de095c22f817303aa1f7431885c28b770f2c2948555099e0ccc2dd84558c0218cc22a85c38686219a2ddc6670b1d16de10e879688ab185c4d587dc87af0d841a88854852b000414a83d708aa1ac435a86330cd616dc3ad848f880a123a2dbc3ff0f2e01041e5858f06c210d429dc35107e911561ff84550eb6123e15d884888ab14a41ff8559086a0fd43f9835101ae0d5c3cb80a900820f2c1b086570c5e09a43e882890f150f5e000857500110f1e1e58796878b0b5c2f342958012000417d815310950a4e4718095083109c6138841482a70a94002c5750f15000600282930ed60b6c294800102a61e7c3ea869d0c2620a41668557052a1562000c73f0e261b8c3b582db0a5200043d3843906621f5417f82fd0d461a7435386010baa20a433587f904ea26ac0ce848f0a310a5611989b082a714a40a9429393f60012000c3d90a52277c08b83d90a52277c000405188ea19bc250400788ea0cf41ee4005800a001c41c876b0f661e7c358829300a2))) (q (q (ReplayFast.packedGroup 6 0x6ec183829c812f003c006800b016203643628097003a100448140978162025c04e800f001a002c19986490a0222ea22ac2fb0dd902c6007800d00160ccc324850101620ed434687d105120bd41da86970cd61a543de802f005a11d425286d5079613a426385670dda154c22b40b1801e003400583330c92140405886ed08aa15c432b4455874a1a3c42b83db0837148c29943db805e00b417740b18666152c2bb800f001a002c1da86970cd602c400e838f07af163c32240b1801e003400583330c921404141854b0aee0b041e888bb016a02c436686c5055e1a121eac30112a61faa1e2c4010d890cbe1978564878305cc22f43b5801e003400583330a1e19221d8c30b0d250e96007800d00160ccc2848648871f00bc015800f001a002c1f784230872187a1c2c58d0d610d9e18685668667120c35d432f8ace114c228830d01050c1620182bb0a350bbe252847485b316d434e42d189ae1c0a165c3b50839038e015802902f2038c08242c5805600a414e8105049605e404142c1801a002c174826c852712ec25c8066846b0bbc17880668467150c2a082ef05e21fda10ec4e9104a1422107c1a908e1081e16d81f784ea20c41ef41ed8ae621f20e6c16101d905661d581590f89067614482350515062e00980150075021e046808713b905561e6840c82a702ec28687e504e904c62e986a882531ef427441198a520bf404ac4d10aad013e2608862808b0b644ce40099356134c13b87db0b39001e04a804d000e1dfc29487270dfa1b2c3af8009008a10d421f843d0ee60f2c08c804f0b521624085862d0d46215c31980ff07aa1d32027c4d104aa013a08cc3cb087a10fc21a85290e4e1bf436582fb05fa154c3b885a911d61d34020810b0d461a9431987bd10ce0d84274833d06a212941fa851108dd042e05780f981be1674079c4b10a65037e16f8536808b001c3bf85290ee6011410e855881870aec2018848808b001c3bf87730a52011410e8554817f0d1c31285a0808b001c3bf82fb0ee20bf417f82f50ebe013404a877300720f2c39386fd0d9a133c2c4862d017e1d3402080c3008a1a8a05fc2a50806039c301810b017e05ec13580d4818714a405782fd0dfa1c9c17f84cf0b521b2c06f86330185037e26383cb00820f5a061c667126618d42ce40af85ba12cc29a4095809a14c40c5404d800e00243be85750099013e48c8556808b18cc022404d800e1df43bf8009009a013c3bd87750ebe141c34688290fa21a5444b868f105e14a44778435087210fc21e8777012a1d3405787eb09921de4263874d0e4e1bf422a837b01861dc4144897307a2025c1ef40c38e521b3415186070612083a057c7290d9a0bd417d86190ee102561e580ef0082101c034c53b06c1013e0038772809b001c3bd877f0a521c9c37e875f0ee6142c347868d0d2e17743e888290cd601ac026874d079623bc22f8435087210fc3bb80c3084610643b881110f96254c49e812f029101362858695112e1dfc07783cb11de219c21a8439067a1ddc2118419012a0fba003c001000e0aac02687a30faa1a9c33586a305b61dbc45c84d30ff2148c3a3871b0dd6013c08c82bf04ea02d426987470e361bac1ee84fd065e0e944ed404f8faa01a4353404d8ede00e448787b505b609d4056879907b20f2c45283ed0faa1a8c35386330cd603e422f875d02de0aec0874007800200243db857500021edc027804d0ede1ed428486970cd61a343e88695112e1ef434786710bba21e441787a3040e1ff43a487470e361bac3768009000e14e405784f90a5a25dc1ef88bd07ba1ec43f080ad0eba0cf4464819b0cde24c424f82c5098e04c42d28675096a17240ab828901be1e32057c9cd0ede1d1c38d86eb01e602bc094815281e71d1c37587b101e604a42da83dd065e0cf423a866f093e131c09885a10b4a189433a8345096a2342098c3c9071e13a2094c0bb079a0f6c09483cb0f3104a622f814f02ea175c32e844507560d6c3cc4119833a20241e083c90bae0462079c27707c6066c4ba40078ede10d410387fd0f6e1d243a3871b0dd61bb4003852d12ee1ec425b823705aa20ec1c183790b4a128424e841b0cea07b42638111096a0b2c0ac85c8800f1dbc3e882070ffa1d1c38d86eb0252001c3d88131015a02ec05a875d01e6054e2da83dd08c611842c083a50b4103ce3b787470e361bac1e7854701e60b5425489da826309d416a8546800f1d243a3871b0dd61bb411b82d5107609cc1c1819b1012001a094c7d10ede1d1c38d86eb094a12dc3d880af015a02ec05a875d01e616d423184610afa16042ec85a10792046622f814f02e903ce21a87490e8e1c6c37586ed09f60f343d5841506ca037c24b84930f1a07cc0fa83af133e056407940af8e8e1c6c375827707c60f7c1d2880880d319ac2c78798809f00043db8069009a10d400087b50a121a343e8804f0eba10044ca85950f19013e00087b50ede142434a88970bd21a3c43c87490e8e1c6c37586ed0012185c07c8119084610ac29c853d125225dc3d584370876013c4c681ed0f62232424f84a10f32066c1db80410e2a09dc1bf81d704aa02bc19481870f910466000876f0a121a5444b80f901de10d4347887907de02b404a827505aa08dc3d8852d08321eac21b843b13190136000804d0f69045e0b8845880d3) (ReplayFast.packedGroup 6 0x238c05087f28a2b14543a0863d8a46123231dc72d0a02142434788570835087626388d3043918b60cb81c68a2b0ffc42484830c5a15cc28a462d85620a9439687490c3f140c003461b8126024402b805505e60c9a2f6c5710bd9186621e89f08c1b0064091460990ee21ec068460780e6015c0ff46058e420af4201882d01a9043e26884ee821b0d0c1ee40d58122023c02a810f021a028406a46038906145a2f8c4d1060222d22f7c6b10d5e0afc42b83dd0a66176619e88948baf222402545d3856a129c39e841506fa231a2e8c37d0829173e24287be8b93129c30641e5837207922e1c1411156170600c80d2845b08b404a45bb849a0c5403f84e28b6f112c09084188b6b0ffc1f444bf873a050c03342f1897e0bc42a245a7837a11f22cfc571110a160429f859588a6162618785688b0315c41b3c4e106cd14fe39680130022005432c453d84ce099424b82630e060cdc19c8481122a071a29dc2fb0f960a1c263889085970b2c20c423389aa11ea005c00b046508d600582348317002c0c5404f8016013a149c00b0525116e005845a8713002c1c44079801601e203bc00b00ed00ee005803a8a73002c343407b801601ea01ec00b007900fe005803e8a33002c494450d801622a2285c00b107513f600587e080cf002c03344bf801612fa094c1290d2912e6005803b007e12e4324850f0d2e19ac1fe843507ad12e600584b889f30e4c1bf44eb80161bfa25cc3ff0dfd12d609b8122892f002c3404465801600ec01f83fc871f131c1c743db842607fa1e2c2e9027a15121dac13d02f90ec6280892c874b1354240438f896a1422155c2ab0ff10cce26a8566865f112c1fb43038872163a16bc57706410b160d781e6840f13cc27c888c834315d428b4153882a0ef424e40e3829a053c2ac40b1830209ca04bc3d10be9017e2f081b680bb06843eb405b89921822017c1510a6900b60e384808053140c181828902ae156200fc5030606036c144400d879a0032007c501121d003605d82068017025c1da86970cd6003c006800b0052196413183db00ba00bc016801f0ae223fc1d883c5086a11640b7805f0106016c19140838482098202fc3b50d2e19ac04b800b001e0034014865907b6007c47f843508b205bc13183b10ae200bc01682a10642016e29f8474803f002c007800d005219641ed8497058a0ed434688290d2a1ef43478879105e0ccc32482630c8614c435f86b9003e1bb402685290fd624840e485550c3e10d41c786d900b618fc05d861702a60f8c16b85ce80b70a84360805d00b6017c07180e70f7602c41fe841f0766020a162c4c7001e003400580290cb2098c16283c5065e1bb2162c00b001e00340148659092e0f6a04bc00b001e0034014865907b6125c04b86c50016003c00680290cb2098c1ed83a50dda039c23282a311fe0ec41de82c488cb002c007800d0052196413183c587b615c41d88566874b025c36283b50d1a20a4007800d00160ccc32480290cb2098c360805d00b6017c2a580070a520a9c07187bb065e24842328554865f002c007800d00521964131854b000e131c141c485110d06ee29481ba812f206c36c83b50d1a20a43478879001e003400580290cb2098c32183db0176185c13b827505aa082c2a38545092e15c43768529012e06ee17f87f4812f002c007800d076a1a344148119094a0ccc32483db0d72007c0ea863b0439012e1e683de8053003c006800b0666192428083a50d1a1f4419782890d820f6c14180d707fa06ec376809702960d44025828710521a5444b83c5005203d44c186d4837715c44564097801e003400583330c9214041d2868d0fa20cbc14486970cd620a40dd86d5078a0f2c46c8096878b133c44541bb81de0a0c007800d00160ccc3248501074a1a343e8832f0512035c1fb86970cd60f6c36a840707960e3c22e4097801e003400583330c9214041d2868d0fa20cbc14486950f7a025c35f86b901ba25cc2e086d50b460f2c015c94d09dd00a636286bf0d7200ac014816f029204140d982b70d91012e007800d00160ccc3248501074a1a5c025812f0cd606ea025c3c5001e003400583330c9214041d286970cd6012c22f43c5801e003400583330c9214041d2832f0d1e1774417812d024e12e400e890302e60f1225cc3df09f20b3a25ac68d08ab20a43e5432f85f61bb41ed828305ea0bbe2b885688507003c006800b0666192421a8501074a1a3441482830dda0bbc294855885df1154141c02f005a0bbc14142c188920dfa141c4b50506158c1974283896a003c006800b0666192428083a50d2e19ac34a87bd086a0a0c2b384c709d609444da83db05820c8a25ac57107b7003c006800b0cae148c1ed800f001a002c1998649091b21642994097801e003400583330c92025c32c82630c86143c3478857091a1f5432b448d801e003400580970cb212d424688fe896b002c007800d012e196424b82630c861bb4000800b001e003404b8659054200a401681bf090a079a246c00b001e003404b8659092e0ccc324850f0d1a20a41318643086a123437680010a5215542ac82a1098e0bd40df848107e60a72246c00b001e003404b865904c615c4246449784c6003c006800b0666192427f86ed0ae223fc246c3b108a611442b384e101051196460861e83771b541e5845e8163)) (q (ReplayFast.packedGroup 6 0xedc2d2c41f104610542c6c139014d15ee12581c68a7714ec3db85210f5514ee28e85270f51145e250849d048e07fa28ac24503fd0bc602682f10a81144e1d9833906fd1246243847c88ab13842b640a782c2029a217c485000d0f6e35787ca851f0bec1474389872a0e02198c41f082a04e409142f380c210ca053c0a70245062e026801103150b0622884db0ac90ad626e85668553013400980150022195a039c24b009a01ca085c52302150a360e4828c800309bc000429f8a0614ea146c54b000d08ce28f85c88003152c00041cd8a521bda0a4c0890291064627f855481bf148c06f40af8a4602ba0acc52b1301055e1de87068253148c2bd410f8a5216ca050c5291279024e12188b6812306441ed408f814e0732042c04d00220054009849680eb0134440407380260e22026c04d0e6101662ff827280af066c155405585f60a1a026c08f00ae01640268075069e01542178467098a01c62ba89ac80ab01d4042804d090611c415a80550aea150202ac093012201cc038805700aa231c40e8193035a0ae4179892e80eb0134047807300ae006c19b8075025215d43a280a1094e248c39e4075811e0cd4042804d00e601d4217810e8253006c02680570906145c23882b110be06b2087c4e310a90216026808f021e006400d8337117e0ad402b80590c0e021421784c50bda09b2042c2b5102a1284042410f809a15cc15a808f00aa01641a788c7021e119c40a861b0a260fac0528608821f023c02c89ad069d02163a2873d094e0282026c08f009a1ca4042834b118d021608787450e6a02842528741010a0134394808f067a01cc0388075094e1cf40ab888d11de0f3421a85d312f1043e042810f0e8102163a08749025202143a440d58872115a042c74109fe013439483cb113a1a344388829056a02143a280a1096212cc30c408585d208dc28a404d8e8209bc0428745021e1d2444e868d10521d140878749025213fc03980570a2a0354263849f03fe124402640d58d1a20a43a2810f0e9213fc3a487cb009a03543964129894a10bc39e83cb113a1324094410f811e0cf415a881508ce043c26383cb0a1e1a5444b894906b5043e252891c810b1d0408780a1094a023c19e83cb094e1cf40ab85070d2a225c1ad8351010a131c24f807300ae22dc2404085811e028425284a70e7a055c04288ee82af01d402c85010e5a0c2c26a856d093a1f0416040858142129c39e8435010a1404396830b1289021605084a70e7a12cc25883cb0a0e1a3c34a868d10ae1ef444b87d109de02142918954810b0f2c047833d06b60eac1a883630de2021403980710d7a01d42d2859d0fba17ec11985a902b2096421d815710ce073c4bc828d0e421cb4073882284670d4412a8725090a08ca087c74101421bc404286bd0e9213fc28e85070d1e1a54346887110ae1ef44148955079612c425986050c1a167421f85a9045a043a047c33100ae016423784a5085e1cf426282a90e82023c28786950f7a0a7a047c33108de0aa43a083cb094a11cc0cd82b50122023c039807100ea08c4287868f0d2a21e43de84e9098e11ec23e8357031e187445781dd0152029408283ef0e42239c39a42a9856a16d439a833108de10bc239819b00e601c403a858d046216ac154872d10c21d24271847d03ba146c39e84c908061c8405d827708aa17f22d5c8b108e5163602b8059066211bc21787fb09890a7e1e584e9135e131c3a485ed0ae20a7c2b2442f894a12dc21743318662120c3a043318b1a0cc2217c0a10e890cc621786b1094a16ac3a284a70e7a12cc25883cb0d6216ac3a2807300ae11d430c874909aa0cc424f4619856a01cc03880750c1a10d421c86e112f11836358851d0c0a13fc33386f1010a1af4499845d0aaa1f7407186b68c0b13fc30c45ab856a14c440a874909fe145411b82e9090a013228ac2b5102a1d24039807100aa01d402c873d11e210e421a8979083210543068380885f19f433383cb014213a43a284c7085e1cf426487490ae2159421a858e885f01cc02b84b7093e11d4198c19103fd0ace2d5864e81ab024c04784851165028603a807300e202843a080d5046209e629188590af50356131863a81a3148c16d802e8143120c05085230a661a7441482630e5a03440398265038e0ac428b85730e9220f43e540a181a2028439a807300e201d411888b101aa1c8405d848308e60cf421780d50e42028439a807500e601c4118821d85b622e206ac0a105760352068c0a10e6a024c047807300e201d424480d10462148c15c81eb033614cc35186010c0a040e05d82db04f1035620180d481a31224049808f0565028628a80a100320d2c48a821d0e82015408183e907de1004068421d856a16d2050c515066202840df872d0922187424282b50cba1d042808655043a11ea32ec0a511c5195628a833101420d4415a81bf0e5a124430e873110da1a5444b83cb06b60cf405283ee8143124430e8731090a14c402b805908fa11fc26a8351098a0f2c23782b5067a02843a089350a1d0286050855f135912462428093011e07960d181e486631d2428e851500e601c403a865504620cc400c801b04da15ec15486a309221d02198c81d12721cb4281851d00e601c403a857b05f61a74198882912f2156415a88c08cab231c31fc34b12290ace0d482b28143) (ReplayFast.packedGroup 6 0x1456134826b00f5092612488a1002203a6074841e849301fc0b188a1083d08c62ba887c826f05ac36a8249049a1202074c13902c6048a00bc71d069a1afc38e834b002e1b1407486cd026e055c00882f50cae148c1188483002216c405b86dc84631c7436280e9002e0d2c22481378d9a0bd420c84150e320444091837b00c204dc28a8547093e195c26385230e160c543238263046216442ee86af116a120c324470b8e3200ec385471d81d21b3400b871d02d6055c00a87068e3b03a400b85d10e0d1c664b180108e0f04c4383834e8e1700fc411470780ca145a36ec647086a21a432440e98dba120c07446f787fa0fd4201808e8ddf1b2437b46e98f6e1dfc37481288dc31b843db442f8d9210ba074c0170dde03a437284350d920b2c17a87070f6e1ecc122882b03991c1e36486e10ab21ac435988710f7a1c643d687950dff129c4d746e18f6223d43da46c9816e1aec3da40e989061bbc36480170a0e03a229ac4e30109141e21a830705960bd4223801500220aa42d882630c860b6c05b85350a0d0e4e3db80010ef908be117877e81d3005c18386ef01d104c61c98337069d03a616586c905ea121433080e907fa1b8414d84170902098c08884c7026219fe3db87b30eda02dc1464131826219fc37bc5070de31ed4000877a8cff1a3c34688571052155c3d8867f0efd04c605b8131094e1eb2377c01708921b9229ac68f0d1a215c41485350ab21ba2376c0b7000d1b0e01086c28dd3129c3d846c980fe2284364468589ee02dc34287b28dcb106420a80ab0dc3228419b807a8dbb151c18b85408db31a1c1fc4131816e04c43bd46d5888e0052363c5290a5a1ec21bac0a306e90b2e291852d0f5d091605b8506802f0b2c36386c500260914126849f002e228420a83f10e1d1b160b581630831005e00b86c501d91b463c089af0f0d1aee05b85030f11147e28f86ba8d9b0934122849e8d771aec3db46c780360d3c03183930d8e1b260b58163082d1b1e00b812308391b161f58375826a048a165c07f01021b141ba807f002e113420a82cb0766048c09a83eb10461004134804886eb006c3638375069d1b1e040807f0f9a1b1613483148d7f142c2a346bb8a3a14943d7451f8a3a147c3d846858f5a08cc3cf45b58efa1dec47a87788abf0e7424e428f8a060a3a17cc42511c50bde17b82f90f8914060d482ad050113fe009868481db0b2c450841c816f02dc28086bf0f1613fc3c6855f0d7603b418789450f0e129c47d80ed0abe13fc3c686bb0f021a943de83cb061e250c27440ed89fe1e342af86bb0b6a1e0c29f835907fa0fd420080ec8d771144229853e8b6b13fc3c6855f0d760d6429f830f0b691b061328267007d16d63c084ff0f1a1afc3c5856d098e13543c383cb0b6917662ec86a48d7f13fc2cf878c8d770fd41ec850507fa1aec203463b83721172076c0ed0c76005c35ec47b090212140e346bb89fe1e342af80e50c761ae623d8481090a18b235bc0bb0ee11aa624281a30fdd1a6e13382650d0d17663de889709d217641ad461987ea0fdc1ac80e5031515862c787808abf140405b87810a1e02dc28084ff0f1a13842af86970cd6163c21a856c8abf13fc28080b7061a1e3225cc48508f9044e089898687af09ac13484b8816f02dc0e1c35508a611440e1855f010a071613581c504d21a1c24041c384d623dc1aa8453086a138430c81c30a1e1a5c33583d686ab09ac44f83550ada1a04134868707f90d5618883130ac2070c330808500f60d54167c29b090104c616d812902620b3a2a2c8150a8a0bb4027469981ce0a8c14e467f85b619fa1aac355002900be05d802e8d0f0d5c01f468181d618ea22ec48508fd0a661ac8309060e1a0205bc45d09fe1a1c4d183570d3213fc4d183570652098c3bf875d07b21d1c37580eb053211fc24084c70cee1ec43cc850f0d1e1a541e588790f7a225c2748617016e12ac2d08625090a0d1c433876e8d330ff43cc8693886a23f2343c0e70d32226a22ec4ff0d36268c1ab86930eba039c15183fd0f3210d4343803907960414287816f0d2e19ac22e469389fe1e8c131877f01761a4a34dc0ad09fe1a4c3d1469986ae268a349c4f7111d1a1e07381bf10b609a44d1883302d60ef412686858022005432340e981d20ff2340c0130cc119de26c84d7031519d61be85168cc30d5c1ac8011007d070e0e1801309be257a22dc1c508b60ff20a0c14101a51976287868f0cab215c4a342198432098231dc4df09c2062a1aac3550c320ff230ec82f1351186e3b789150efd110e13382650c8d110611e826085cb0b9c172806683230ffc1fa40f9894a2342057c4ff0a5e1a3c34688571052046422180af099e11040c840af85fe02bc29780f888871a3441481190d1e215c057852f0ab2201c22180f98b5203e20fec1fd002512fe1b487de809b013425f400b809a002a11ac04d0469013e026804e85270134149445b809a116a009c04d002500460268010802b013400a4619809a259a28cc04d0a311436026850c8c1b0134456450b809a142a27ec04d09f9182602687ec808f01340234607809a1fa2033c04d00cd17fe02684250842019a2fec40107d916c602680150b61174e02685d308a6114400845d3809a114c228801312ce19222e4c04d0a3213122dac4a711f616ce49f84e88b57))))) (q (q (q (ReplayFast.packedGroup 6 0x24dc33a84808327006c0c98507072e11d200bc467002d1c7e20a808100fa2284192402d80fe058c1898389083e006c19c802c8b1314cc4688796889f0c3422a444d837a12e2099c57302660d9e2268882826715cc1b3844f00260054008803f0265113e2b9844f0b11169e26c85a68e3b1fbc45781ad00ca0d3a383c6e1067201ca37fc4d90945162e28e858b0aa91bce1e5853e87730ee41de847a847b090411e847c848f090c123847c8c0f13243c9407580e601d4303847c807b00f401f847e8ddf15d442f4465802a004c232424b88fe11ec12584e28dcb13243ce407388fe01cc23d46e1876e0ecc23d43bb88fa0eec23f46dd844211bc1cb806682471474091422188e6088423746c58dbe1c4439d87de8d530e7426246858efa239c3ad42bd857a194a1c4c41f0712106233ac3b3083d19660d38470820f0fcc083415182a214da031c06300c2131232bc475002e11c2324c5230a521eda322c4b70f610ad618682b4803b004400a801c89ff004400a80130c890076009801c8033006427f43df817a0f7a323c2c50f65190e05b899a82a70df40a9421b92fe086a2d7c5030b5d18de2948908838b13840e2428d84de0a321f3c0b7111903b61f380ec8ba3006c35445a5889216922e4c0b7121d170e1e687c6878b0e742e4431b86360f122d9c42307d113e61f385c284470cdc27c404d8446013216cc52305b21f522d8c4b708e116ae0c9826c858b12dc23782c508e116361cc846e8abf06943f742c58262024638c8091094104d620c841f072a0e042af84fe81a7066c16240a3814604d4069455f8032141c20f4139827224da29fc5b30a6514d620a858d083d1456186830f01f914260d584748a0f0edc1c044ff803609b227ec7830ee21f1c3a744eb90ae0a5a25ac3bb0b55125e10987d8859b0df42e882cd05e5085e1bd821688d70c2c2b6444186f2157a154c30d061e0aa2217c1f5133d0896291822486eb10641f7816306e90c9620c837507dd0c8e275801511a90386070803a862b191c1f74089811a022422f42f3803619d2166c41f02720a4a12dc0c9050108d625287e2844b0b6c16641e38bfe1062091c8730aad03f600885b0814f01941794017862a03f400b839902620d3c00c8335083e04e4053883f024504de1e5878e81fb120c00b81e309fa04dc0ab8399066a006c00c846b063208d413680fd0482142c1124235846a096a18cc247048612020f1c31503c610d4224851f067a1a143708485000e098c0e686b10d5e21c442b85090f6623a43d64315869604da0f1c137002e104438c8156802f120c00b4157888e112c00a413387fe055a00bc137002e0cdc20a408390ae1ba200bc137066e006400b841d04e212d42a34017889204dc19b841d04e2005c00c86f30266018425a8335010615dc0f140838aee0c8c04184410901054e13881530e32005209bc483026d03b632380ed11420b5e03f837483f310741388936826f07e409b8423115504de0fc833d090a22ac09b83150f661ed43ca876b07960b5c00385070ef6140c3518633052a219c1924315826e07e42428315016e0c64003413783f20c5400b813708ee250216bc26704ca19220fcc6dd085e151c0fc848505d21bb43da80070d76164416b442f83f21b74321842e88872084433442f890a1b243708007085e10d40e686b10d6621c43de85090f5a1e5437f87b2885f099437242d785ae145429a438f8c6e1a0a16bc26904d601e20b0c16107f907e636e846b0e3e190c4ae8707069a0b5c242895d071e1bbc34688290fa210bc24f86c5010a090c0fc8657090210641f883ea885f136423b853f053e13fa1c7c6c904ce099422186c1092e19241c7865883f31c7403381f909d50b5e36e8643085d078e16b81e30645054e1bd815283f307e412dc25b04491c7e36e86430d9212144ae8707069a0b940034707826209c438346438dba1214131826904d6190c05b86488c87268c134826b0002190a104c4ef041213a236ec6dd002e11244a246dd802e1b7238ec061023e01e40ff470f82f6041a383c1310e0e1c640094497810a1c3c24b46578e320de4362849f03f2195a38cc49d048e1282385c12100ed1b76224856d082a1b561db88a08d9b02dc44943b586460c7c15783b48d8b07f424f465780ce07fc06280788c8f10542b1841c8b770bec3c1456382ca0dd2286c2fb0f1513ae008812282af06440ab83f883f71e4c433875682af111c0c5413788920fd2074c4a70f0d005e00b81370d9a03a424181fa81d3006c074815702d6005218ac3e5115507ee0fd81370d9a143418a842f89d610ba286c6cd04c612144ae859100221bb42d841fb826e005c0fd84110ac61272283c7d50ef513ae132826700ed07ee09b86cd002e03a445583e50bfe0fdc0b380a903f600ea074c01906fa03a20ccc5750a1904de2758335026e0662275c4830a0e005c3238423033205ac22380750a6a093424086c109d610ba283c449033113ae2838307088e004a18cc26504ce13aa0ccc0170332006419b80e8862f1e8c0008774852f1f54124c8fb0ef1066600b86470332120c24282490b761b24003826704ca125a124c3e5052e0fda0ccc1990c8d080617285008333005c2ff846b061a09244418319062e08940cc82008c8f22ac00b459184d216420fdc1fb12c2004a2c8c26b00ed) (q (ReplayFast.packedGroup 6 0xcba130c26504c1125e1ab847a8883110400486c686df1bec1b787ae837b06f43d8852b0f550c9624187ef033611da12ac255064a219a247c19b0fdd11de3d187ab002a1d721b7c52b0f51099e29086f2830f061c1b7426184c6099c343826088d70dac25f446588721e6a229c791079a1e3a227c767079a1d92224c5bb0f451106296852f0f490c8e44e887f07f50bc6264863684c30c8c23d422384ca0982026c2230099050e00d855e824309941338076801712dc17888050016050c090426184ce145c19b8076827704ec12ec321064e08fc130404d896e20142a0814300ce087c02687b8844712f42a087e7073200fa09ac25d0ccd00963cc848b07b211043b78025094a191414987b70d1204a419e86a30c660f2c1e3805790ce1d72012c44104de11bc1a680570f6e088c2118025026a08da02bc05708e111061ec82b9114a2592111c46f08e202443378223076e127a209c4d712bd06461ac83b903210f1e24787a2875b114c0094397818a01da09fc43f027d0e263d1879b026e0352127c5d70c9d056e0ad81448383004c0e081fd09b2093a168c3f907120fd213fc75d09921d5a138c3b900e5020604084d711bd0506064848704ca050413883970a260eb2138c26504e20e6c13388cb00ed09c606482650282121c423857300f600f41568201015a14ec243851b042e1294381827f098e245419e804703d6094413883e30ca20afc3de86a305a20e7629987b685a3193c1e384ec84e31e6c452813701aa17e42764141890e085c01e826700ee0b441be8271073a050410043f388721e621f2c48705790b9e26b84d90025032614982e70192140203dc2e90a0201ec064804e83bf077c19341d188fa0eec271407b80f600f4203826703a2099436c43b382d62382168c0130e0e0b4203dc48700f315d4423407780ee01e201ec48504ce099431f803c80f301ec03c8012875b126c23d438b8ae6205a108c21104c10c561c2810e8127024c251431384d609a434342c18bfe0c5215ac033006a0a2c38042398aaa08e42ac425b8626004a129c55d09e6156a0e3c04f08d2096a07ec573056a0b042ca801080a3064c1ee403f896e014200ac3cd04a5004e00880fd048a1a5c33584ff0796071c21a84568023004c00a8011007e0b2a1c4c3f302d201ca1c0c3b900e605a41fc43758a0600020e8c26304ca012434381d086cf2154191c57b08fd08562e78357090a09ac134803c80ff01fc3d5404d809a050c23a8399066e019c10a84a083bb21541ab84830b96063c0ee871c85df1edc21c87a885231ac4472869084bb18cc433424b875a08220f4c4390f0907460b483f48387247c34841bd8a4a149c3d241b98dda1ed20cbc4630be9062e19c817f8dc20e020b3c1bd04ba07a20b1c2e90aea150a0afc2b912c9053609487708297065c1dd847d09b2126c1388012827303443bd403b87ea0fe42288453015200ec0c584dd0d15048614984750356069428b839500cd03b624b82f280ff16cc0768024805b002422383f1049500760a6814b0511003e242820e80131124004869f0892002400784830902105420f8139005a002400784830902112420a841f014e1aa408e858d00cd003e00484490ade19b42b484d502c6003c00484490ade220c165400f8012112433684d50ade15a40b186088013112400e800f0646002403f80fd0242208c0b3894480ff00b426d807e8243003c0048449128a0d6428a400f801e048422484b512820c8c18586b882430d64007401d824200740908009089214544a241218892003c25a85710ac9003e004832301fa003c075882304d209ac0af400f8012112419180fd005a003c1c58822801f058c4a0802d08ee0d5c1c487ef0d8204842d540098892002425a846b0892002425a800f005a05fc03fc8650f9e01fc08f837482ff11240bf882301ae003c00484b512820bd419186bd04ca143c347868d09d61f44489878a82ff0d64004401d86f60d642d2400f801215c41b3400988920c8c00481c7061e2512004c1c3089200b419181c70766112419181c702c60bbc00e8941098e02dc1a883570d820e242da81210d0e05fc0048787001e1eba004c291016e1d0c37387170f161e5c12283cb0d1e1a54346891b10f21ef444b87d1095212ac26984ef06b60d844a6833f0afe0744004416382ce058c0dc882285df112417743b3907e0e2e1fa80e5080d071e0088464832b06540e34375888210ca00ec02d0f421e7422484a706460074187856d098e04dc48d4331899a2642192c3430fbd0c8e224844e8597120c0394217890e169a0dcc1b9083d01fe03f837b066106e61d983390711064e1c5845682c306ac464413f8b52042a09ac13f010904ce12f895a810b013c0338547043e11c2016c02d0892085c4a287cf08320dd40b1801700e900b6224802d010a17fc21181330902088429a83e507ed04ce01684df0892021421182cb026617fc263801708ee16941fe84130d0204d40d58475094a0c8a042c41508321b540c980ab064a1a1c0b0402d889225040428425084200b42278485097206e4187866108f502164a08449082a106438f837502c6021400b86e0842f13544a285ff042e113c187808489031b84450846f00c61b72191c323048a1e5437987b286471a3c34a88570f7a1622016c44f0ada0c2c016862d0646) (ReplayFast.packedGroup 6 0x1ac11780bf0cce199431988570252131c25284e511e6215419e835106b6181a05fc4c901721ebc2a5806b045e09fc26784d1088202fc37280bb022e054406882e305c212c436240bf8a9609fc13284c90ed202e43d784c7088221541a8890b0c0e26940d7804106c218c431c88570b260764273853280d7132424184c700d61da448a885503520cd401e87ee80d70724241854b04fe0ac428d84c90c0e269402080bf112e19a406a87a510a201aa079c2570966233a035c4c9017201ac3d740bf899226943038483098e25241b040b9833202a42a58483098e068403c82bb045e09fc03886e50b9a0052038c48300e102a626487a48103160410d407580820f2c47d86a30d4e18cc335836110ce00dc2c7808906560d4c21d880080e7120c14d406b80ae00242018483005a06642408441053601cc479889504421aa42628533082e0e0c35186a50d3a1a9c08886f70c661ef441486130cd60d4405481430e16198411386ad0da2140c17d8951014201ac02d82dd05be1b12039c48300ae0a6c0168199090222ac20a40578012100c10a808100e61a8c352869d0d4e0afc31987bd0ce620a4335807500ad0206241826304d222ba02bc523067a022404080570e0a1b4c3cc878f0ea2045c26483dd07c613ec27b83d101721254035811903e210ba02bc0890796115c22f814f00ae1be43b7874b0eca132421e83dd07c613b427b83cf01ee08b4401835c80af0f2c4d7805681031da44d281fa80eb12942538769134a1e4c3ab84830082070423740738582098c14b4027804e01d40398667059501d601386a70cd60b2a039c0270f221d9c1e584030eaa01043198363067a14c429d8072804f14c429d83ff080603cc040833d004e1d7403a858f0cca215c039c533094a23ca013c3ff080603cc040833d0a6214ec1e58027017e199c351845f0a6e14cc0b782a505aa129423a846f0a2201ca05fc3ff0f460afc2e182630efd009e1e5843901aa199c3328663057e18cc42b85df105214dc29988fb041a12c401384f707a6113c1e68555068e133c310862901fd009e013840d081604ac19681350e6602fa09ac3cb0b86098c393875f00a601043208361074e0dc2079c5310a761e64229878f0ea203cc09a81930ccd04d609a8193857e170c1318772826b196c35188fb032503ce298853b01021c141f986d30e5e1e64229878f07ba192c41782bf1052175433286a31266102c22b85370a6603cc1d084e5041a263c129408181021d4c09b8765026a0e22040c3cd07ba194441788970cca0204181835f0edd0b2e201808101121d9c3d586db0e1a1e441e5858f087a0b2c43386310c66215c33e838d027d0b2e19e85310a76120c23784a50a660ffc35182bf0d4e19ac1c484030102098c16541938872102c06a858f03260cb41d083450fe20dc2165c00709ee1f1c3bf877706061dca160c48301d90ace241826085330c4c47c429587da09e61a5812084db10b428c804f03560484135c34b08e9091e21b83bf08ad08f621a8944809b002c026400d8f221dcc3c7800d0ea108a63d2879d0eae00343bc42258a9e163a10dc4510759086618383090025085e05b83d481db004401780ed08e1078e0ee890a83830cf41b1416d8122195a0abc4050a35053621186be81c710fc0718458822f10fc08b414b816a09da09ec5e3036d047e1cd84c4823b01dc1f7411b8a3a086a01dc0090075040e28188c4818f135424e4077818e01da072c11b00ed03060608076815702ac03b40a5814a01da062c3cd06860f9a040c0810eb9024e43c85ae81031d442c7807588721d52039c32704320c82008c011097604841be82cd06ae055c18c86fe802301cc00884bb058200bc2ff82930906052c13680c505f101ce004801109760b0401786c9000e12ec00885ff090a052c25d8011058217fc149808100ee047c06281e307d60fc42db8072805f09ac13480768023002425b8649094a09e403a80110f661dec3cf875905b600ba008c075001212dc25d84a50906024c00880a904d60a6415282690a721a1c166844b059502a605480e50c3e053400386a3057e0702072c7a30eba03943bf40a98f6e0e4c281878a8023129425b800900ea12ec24180930c920a4c10b8011023a174422582cd083e10643f780770b22126c09e819b015212440b681af05ea040c3db87a10f161a142818844820714cc3518601020608943d1875d11ce1dfa112c5330d46239415f81c1050d040e3b8874f02061e0a0e0c4f70a0613f2072c0bb01a101d61128279001212dc32484a500ea1ecc3da86f10ef608a43ca4075844a12ec24180e5012601d40088247047a1bfc0e0837d0e39024e1bd84d701260eea114c3cb0a7e153c14a422584f212dc159822507ca1eca040c37b01010896004822507ca1ed2112c4a502521a9c335869d0c261a943de80ef052604941f287130f2a0f2c2c7845f087e10f40a484d105fa13b4114822485670f943bd4279801212dc25282790efe0acc3be4279801212dc28282790cfe08543db80b70c9214343c582450d1a20a43e88557050e12f626384b5835e12e213cc4a504f1128e08f807685830df41a582c0804b00943bf423f8c761af210cc23f0431116e242807b041d0a6e00d835706cd0a6614c830908fe09c414d845a865f05ac03a4265890e2132072c40301ca))) (q (ReplayFast.packedGroup 6 0x11c0f5825f122a083c0a0811e8143045c2b98025060610fc21e81a50f361e441e585750f521b6c3b38039060e04fc0fd82110d461a9434e86a70c2a0afc3de86130cd6117c18480f302de05dc16f8173024e1d5405085e70f090c263de83cb09620d041a18391135e0dca183c38d0d560462181c117043a1e442b980250b1e198c414810f05f3098c3c2421d89061ddc10e8483022e15d43d481a50eee1f54351860105b61e6c2b98025019a22e428188db0ca61d5210ec1170aea1ea40d287d50d4618043cd82bd043a1d520d2c48307fe045c2b9802502be146c15882a505f1045e3c88303090602fc3bb83070f5206944fb867b0f4a01ac08b430786060bf642f82fc86070094181885f0906211c00343038a0624ec3c242fd890616041c5862d090611fc10d860c85f31e1428180cc85ef15c42c088850ba614542b441f383e607c401842f381fe18ac10242dd8c5e20a43e881c38386043a169c0530c4d096e188825a859b033c284806682d305a402441c5838a086a165c387068d0b0e263849f058301ac26487ac856b10f40a4429b8a66037c25784ad02ed09ee429827a852b10ac28c850b0986150a110c22102ed021e04389708063021c018846a84ab021c0188254827f00c4043813e80bb021c018805c8523021c2bf428f810e00c417b41138062021c08940af810e00c4057410b810e042a13fc0311309099601880870c8509660438031131d0526018814883ab00c40ea411b8062046a11dc031010e25ca119c0310b0908c60188582845f00c42be4221806215e2108c031010e1f12102c031010e16b20fdc087006216a2037c031010e01ba029c08700a5077e04385a083af021c3ee4177810e167204ec78308ca043a04dc529016e15543e581e88053021c01885dd016e1f2c08782fb0d22085c01483af12e601bc04e809b0be617d405082d3040a16e20a2c23b042103961e6888e806f029c179403582ee0e5c0728144806300c40ef87128067199422b403180660a942418035006207ec38b86ef0df201cc11089ad0fde066c01b85eb03ad08860fd85750e2d07ee0fd870d0e02088438d8503056a184433583030e0908860fd870d01fa1c440358705040f129c13341fb80660ac40cc87170e02002438d85030dfa0ad40f0c9f70c1500ce01a803303c21c34004871b03f61c04147860f112e00da0fdc48310a20784386884901da015c0cc871683c3120c4288709079a194c37a8035006200dc3188639105e164c2e183dd0dfa0cf448a84730df2066c0eb41df8a1e208401b41dd881a0b0c2ac41b98a4614bc3d4415784361862046c2fb0205022e136808984f20fba043c0870e7e091434b866b0111021e045808d0112199c33486330f7a13c425288f3067a021a041c22d04b1005e00b80258106057c01240838372009437780250f6e12240ab877f0106050410741578a62148c3d18489057a1d7405d81570f5611dc025819b057e11c435184a507390766221850e83830f2c4ab41b987b222920d2c3330d3e0ee419741938522043a0a7c009029d055e0048156829f1294008851f0a6504ae01281b882530f0c21b8456802f1ed43cc850f0d2a225c1e5857703261edc0e0833d06c61a5c335868f096612c425287470dd6005c47e845f029e04bc2c385db02ea01043b78129090a11c2094c857035204a200bc57703261edc0e0833d0f6a143c3478857094a04ac32b80170f46081c29b40178f6e064c3da87990a1e1a3c42b812b0aee070400b8695112e0f2c19e836310f212cc25884a50e8e1bac1a581dd03b204842cc877f0fba06944aa41dd833601043b7820f0ff21dfa0ecc043039204840dc41c18f6e12cc25884a50f6a1e6428786970cd61a5444b85e90d1e215c1e587b70e8e1bac47e845f02de053c0d2853705aa04bc2d085870c4a176c0ba81d90f461d1c375871b08de11d40cd81c10ede010438a8361075609520ecc6eb07b2255c237847500821dbc0e0c1e103bd069629187b68343091441284f083271edc31e87b482fb033c027412b8a7614dc3db40cd8ece0a343bb404d819a0a52012c0c3004a04ac2ba804d0105055e09a87b6825700943d1815702550576013884882af1edc3ae80bb026b192416d815082570acc3bf41298faa1dfa012c3ff1092020c15884830049044624f84a1076e0dfa041c0830332120c08840838f621edc25380830d4a1ef403588d10f3104762418078822f129c46841118222045a041c0830f46045c094875d025609943cc876f0796010403587b10f6e129c468867d0c660d841a88363067a1e8c241848108e623cc1108997034a1aa408e412b8106045c374412981060f1a08bc0710f4503462ba82b105d20c7c193815d063605f2041c7b10906020c068811187b21bbc1188575108e20643bf8073064903561ee833d11e5034647d87b681071ec447d800903321eda035c483060a131c24180d110aa0d4403580d5135a21442b982b105721e643ae876f079601041b080830c610356263848301a211f403580d510861ec438d86eb0e8e1e643db875d0f46133426583cb11f61a8c35286a7057e1ef4335858f08be053c0b985a90b46197c22283cd0b8608cc086833d0b3a03cc30d40d585620772068c47d0aea068403c89ad03b902fe158884281730aec0ab406b8186152c26480b90f5e) (q (ReplayFast.packedGroup 6 0x2c05b80cd023e02043d5809701421e9c08580a901d6048a085c11f010202843d387ab012e042a08fc1330f56025c05087a7023e048a088c0b70275026e0a2831c812f10d404b80a10f4e09143468829028204cc3d580a10f4e002c05b80cd0136121408880a8828310d408fc1330f5602843d3800b016e0854066409781421e9c005843502661eac05b811f0f4a06f404b87850277085400340978f3602843d3800b0eee091434687d110521a3c43c882f087a10fc36d8217042208142df809709f6118c23083df04ca08bc05a814b041609d204bc6150f3619c443c843d087e10d405087a7016e1b6c04b85f5079e09fc09d80ef01ba0a241458553030d04ee3cd800b0eee02843d380b70eaa165c47380d703020a2a099c5710b0204ea08fc43501421e9c0058777016e249c3d5811f0f0a03ac000411f80161ddc05087a7048a1a343e88829016e1eac00087cb097a0152075c1bf0826086442d802f01d619dc41940d58ae20a542b8854481970b84043407d87920e8a005c00b0f52032c3c2811f00fa1e9405087a70196091434b866b0d1a1f443c287910b1e10d44a2830f01aa0c340d784130025047e3d5853b0265032e005811f0a761eac05087a70f52227434688290c0a1a3c42b80b70db600b4065400b84c602843d3800b0f0a143c34687d110521eac34d829e801701f43d28571001503b613e869080fb0be4076807d02821eac10d8571027715a41878883002501f60a082f901da01f43d5830d0275050605087a70916050209dc571027609042b341418f520dbc253848c82770ba42f68571076904ce17d80a10f4e02dc36d83150306091421e868d10521f4410b813e82470c543c2411f838a23fc05087a7101a1ea442b830b128a23ec3d2411b8d360fd2085c9770d9903e6126816b077a004a076c0a10f4e038e44e882b022901c6347807081ab02843d380b710d5032e08c807a80bf017c10240b98462176a04cc29109dd01c605082450f4d018e1568062800b00140388783001a1e2c2ba81990f0a0f342cf87810f1a0f2c0f484570cce0afc241884709f901c63c0880f00e21dc404c8761000a1d3c020848307960ffc0c882d106a20d844fb863080e301c43c54099890e21343c1800d0dde1e2a002c48301720012018c519040600c424c82c9081d001615d88750f060034002408587d60fa4065834d01090176206840b01320db41b4805c8147147433386a30d6224cc08d408d8a1e1eca03dc1fb0215018e0d4820f04c611cc252839b024208041a585c1066e0cd405680a3008e13e40f3841d00f611ec0d781b900c6131c26a8141011a0354224878302061e8a046c78b011a1eda06ac0d5091a1ed206ac24f011a1e12037c06f0bf502fe1b4840a805b1a5c335868d1052038a008c281005a0482006c01110c2120c00880090ae603f41ec80ed01aa02fc11480730fde180c38e81e3031e0034263847f06a223ec1e585d881db07b400840d58022034e0e280d501a615cc2b540d58d020c4c1fe40d384b60d6416783fc80af1dcc05d87508023015c00883d9004d015e10a8011804a14c41ec864900ae028400880d30a061e0403580e90de5034e1ec80570142004424180250a6201ac06988f3112a053c09186a505f61ef436840d387b2015c050801100d6120c012833d01a6001c14b82bd0d461a7415f882907c61f2c35b874e81a70094069843d086a0f6402b80a1002201ac2418531090219240bb814300e60d9c1a788ab06b20e0c20b870b0026089c06a87cb0d9e1e043c380e902ba26ba06ac43f087a07ec35886af057e215c2f2864f0a6e037c14d820d0d89034e1ec8057014200440358483004a14c40e6858b0d5e0b6c42b824902ee098202bc5310c920f3402b84830bdd015e02b83cd01a6129406a40d3804a10e44a386a70cd6043c01284390ac1015e0128439079a14c4324864b105e0afc2ea86650d4614dc0ee85030ac100de1598141024200dc0a94011802205b409888f2804f120c152838b1092009c0768056805b1704030813a802b057c0168215002a1edc07c850d0f16140c24182bd008e174432487a10a0a217c08f82b90266059c0ff80d30d62155c16080110585034e3c5860111ca1a14069828681f31e5c0af8483005a0af43ad80150f4202840fc866710be047c15f85c30ef900b624183050f2e1db41e5875b008200b43de88970d420d8c1a8833d10aa23cc26380f8805b0694016878a834b00543db850305660e4a016c669002a1e5c0af81f9034a1acc32884830f421edc07687af0902016c01684f7014e1aa406a41f985de163a0d2c0150f2e1edc286858f0aa2098c1c9402d89060a9428d80ed005a10520afc79707fe057c241885101720a943c580150eda0ffc3db819105a20d4416e86a0832b090c0ca401583da00540d2877c802b1d6c43080090142120c0f5838b0f4201cc3f7819b002907ae24185731359069624180be82db00440b6417789061204107891500c604841a4843303f105ce05a80bd044104f6119813c82df0f2c468838f06c5053601786c880f70ba403d8546822312dc2d8846f069a0d2c285814d022208dc109851882bb19ec33c88571052042c0dd81fa822f133c108409586020252050c1170aea1ea42b98025043a0ac408f80a10a0605743c2411f856215d424481a9057a) (ReplayFast.packedGroup 6 0x77c2d8819b00ae091434687d10ee21d3400f81e880af0914347887900b209dc16a82370732019c0af843911fa015c3c741f9848a1a3441485290fa21a3c077895103f1056e0ae840102b507e617d80030f95016e1e5805a83ef043c2b041e98a521a3441483150f960bec21a81e883e710e40a040e38ef2038c3b840dd845e03720f6c0dd003b10ec00e845881bb16f410880dd0339077621b81dc818f1354063800f093e06541d28339024107ae01383f483d31a3c34688290fa21a4400180d701de04ca0f3c4b7093e127433781310c99078e1e683de838b1214162406d80da133403841a5838a0d520ccc149010e254c104415b82b60faa0bec00b0a9205ca0adc1a503320fa2045c17d01150126047815b0091077e48881b3069a146435f41dd887608420e8c0d509820d3448880cc839b0e041fa41c381ca01aa0dfc475026206920b2c00b02ee059449b41ad828612720b5c9f707b5052e046805d0a2e002c0bb81650025045e2938439079a163c33386650cc60afc2ef882907ba102c4788555022e0d0c19f83a912d104be03587d50029045e04a8951022e1552046c4d7011903b620081b3090a146404240d187960bc2009c01303fa1bfa019c655006502fe270844c811b052c24e406f846e05dc02e850a80b710fc21e854d0aa613bc104822d00de020a022c435028100060008029031e04d40354001813a000400a8263024201e417d854b01a6016c35886b511ca19ac021843506ae03b2021c58f006d00c60468173072a05fa000c09d0062010c2a5800101a612ac27b826f0186009406084a5008a063c0688037095209a409b8357017e0cf423a833b035a087c2a3816b07ea0ff40738026817f0f2c1ee8651105e225c33288670b1e117c21f8087025a04bc0fb4045813a00c425580250872011405f85df0cca18d401b40458872010c018800109ee009404e852501820b0401b858f0cce199433182bf0bbe20a41ef840b04a60dac12c40438a96010c10a80d28087027425280310352016c3588601090a11c40cd846f095212ac0078015004a030402281df0b36027402d86b10c02066c01281c911ce010c04e805b067a00dc3588633104d06f60df81d08353085417d8078806306a404e8525094a00c416081bd0872151c16a82e905d6142c00a834d08de11d4242819b035a006c2a583ef026e02b413d8554837b151c16a82e90a1600541a683ef08ea02b40d2819b02a60f5c03c827b022900c625281bd0022057421c851904da005404e8525018206cc16080370186163c1e586670cca19a433186010bbe19c43de882906621554129861709ea0bfc01841bd8a3209b400a854b094a06cc061828d03730a6406941b3890a19620a7c15f029d028e21c80a28353063c035414f829e019a0a2c14d028a004a0d2c1770ac6002a0ccc54911420b5c0b9419184c6037a0c7c4a70139037e00a824501021df4347885701be02840c8843b0d2e19ac040801502521df43478857128e12c40048537041a092434687d1031e1dc405b86cb03ae0a3c1088287035e06cc3af84d50971064600a88fd0ee5063e3b980150616143c347808110ae1df447e823d0491061e12b8254804714ac01140bf8a5602fa09dc44d0275060e2048430801710740054177882a002a0b9c419001505b6251800a82d7104400541698842002a0b1c4250015057e214800a82bb108c005415386ee002a0a7c42700150536225800a82970dec0054145888e002a0a1c37d001501761bc800a8047008c02e40718a5601c20a0c0fd039902fe1e680be827f008c0b9413b850608fa03fc0a100fd0156281805481f30a9c07c4139865a0b2a07cc0e7037e0a740178357106603e41fe408d883e002a002c005011904de002814c826b001417b4133800a165a08fc0050271047600286468217001428a40fd800a1aea069c0050d910346002867e819b001437840c3800a1daa060c0050dc5027600287ac80f300143c44073800a15da035c0050f6500de0028794804f00142034025800a1e7a00ac0050ef500460028758801b00141cb80c1080d00260dc80090c910016002880f018600141588025001a00542ba807905d21bbc008846902c500960858505004a00a4004800b01fa01ac3ce8207023d009609b8005004a00540cc80d104c6094404e86b30f7a13c42528162804b152c00280250712198c4148263013900962988137000a033401b806b0f3a129c29f400580e6009401385750dde001c281893b0009009e00a811d001a1dd44fb86650c1604dc0398025004e0f9410a8753000a117c34880f10269009e08e8015001a01cc01283170a06009c0024073823a21840698081002a00343ba80730555048e169895681030204099411d8906202c2b9802510962134152861f0009042e08e810b0f1e003400a8123004a15d437780070a06269c301411d82161e3c006811d0029048e085878f001a047e00a857505f9042e0f5810a822710f409f410b804a203c4258773021615d400a89f70d5e182c0e189a682171dcc1ff8811109e001415c8374819b14142978529019901ce2418073091d03360058009005102a6089840e81430024005409787ea05a41fc4071892a07cc2494029804a1ed2001c0b7100e00a4001823a8017025c3d4800b0eee27dc0384097823e02043d580a10f4e)))) (q (q (ReplayFast.packedGroup 6 0x2dc1ec840102ae089c05f830d006a23f421a81dd128a0fdc1fa862300e6035c1a8815905160d6c1b08347039e12a42784009802e001c017806b016e01ec02b80050d2a1a343de889710521f440478009011608140fd862b0bee01241e580ff03de00d404184c7097206bc145828701ea016c191407b802e00bc00381f900d500be0d28110800f00bc05b8007002e08542e486cb0ee20914347868d10ae20a4045808f0be201ea041c209010613ba055c43b02e20fec02440a982c6019a04ac16302d2019a004c0090129000600081c2814f000409740a58002060a04dc0090151000e0048002800b000400240178002005a041c0090105025e00082a881270004053409180021a82047c0090c09022e0048950810b000437340818012102a039c0010f5d01be000807280d700043c54069800201aa02cc0010ef9015e000875a80a300043d0404f80021eda024c0010f2d011e0008432808b0024207403580021db2018c009129d00be2e480de804f021c22f401f80120b8c05e8150801b06bc209400b8286232a004c00900030034000808104c6034a000c00d016e002c06180c109ea13cc00a802707b2035401481b9002200dc00f83cb0082000404e82c109d205bc33e867b0c0219c430b89ab092604e41c382d2804f003405b8025002a13dc27a84f30102034c014802701ce007c000809d058200dc4d7867d0cf61a0c15f86710cd6124c24a836503ea07c4017832906ae232c1fe833d086a0f84028813e804f003405b8025002a004405d800b018600a400f8001013a009c01b83cb135e010433e85c50c6603ec41a8360801b00c4022803105d2011c005800d00f2030c01280810052012425b8237006a053c0b0833d024206b426380370f960f2c17386b10d6a0c1c0a382bf0c6619ac1f188670b1e117c09682b4806b02040068029004a011c01a8078809300340408029008e01e4000803f0139011e1318031801a04d400680cd0017116c040800d0052002c10a80fc80170854006801f002a011c242800d004a01e4014809d0a4a00dc2e8811700920adc02783571372029405580e1034e00c40a783f1001605f4084817b0db9013e00680790052027429282c108ba06bc0d48102809300940088027039a26e40cd88e705f6024a023c01f090a011c20080ed010a130c1e24047808e12140068037079601e4014801f05820274000801503a201240ae81150d661ef4276825103ca0064055817f001501260068011006e0f2c03c81c90582027400080c1087223c435886af0d660bec0c9860111ca19c40ac87bd050e036406d861709da08ac0388189027900fe0688036803f0034298801f009200fc02781e7023a135c23c82190d31013e024800d003e00fc0668025096e00a4008804f026e0d5c0a18719028a07aa027c00d002a10e42e1861d006d00fe00680290a5212dc02b803f012210e41b280370b1e199406685df09ee102a024c00d003e034c066401f81d6034c00f800d005212dc24281b30b4e01240a7814500dd012603c8025006b045c01b400d810200d41318069001a013c01a80490f321a4c04740498092016401a407f848a1a5444b85e9079601040ec8187067a068411a81da80d3003402780490f461dbc07282450d2e19ac094878d0d1a1f4434a88970f7a1bac05b8799079603142c7845f086a10ec096806901de0662034c7990eba009c0208068809f116c01a4049808a00d6006812b042a02dc003800d0efe013c01a80490f1a12142e880190fde02ac0cd81a700620ec40a7814d05aa151c00582710982062a027c04f006a0124006840100fd00d602780ef001a01243d8877f0f1a022c01a812a811714ac37580b70f460f340728245016a1a3c346869702b2065c3e8866b045e04a40f6404f816e001c006877f0eba143c3478879006a1e8c473819b090a009c4dc81cc806b01240ef8485001a1e6425284c3009e0f1448e82ed098e04ec2268497122e00d43304049801a04ac00f81c4805b035c0ce400d8092098c0068049005a022c122868d105207cc0a08435011f0abc174869b023609841fe81c70202151c14081ab029d022e22d8048805b003402482af05d203bc25b8237008a116c016814f02c204c445583350f82128417381790766026a016c2450d2e19ac34688290d1e177c05b8527087200b44db823908b2055409381290291012605b8007042a02dc003808f01160124122868d1052050421a8097029e130c0d94097890a17440b9817702621b7400c816c811f022c05b81c5000d022e024803f02b6003201fc15d003e08dc285834d00ba00fa024c0b7000e0124293843901161b32024c1c50dda003407c801f0091022e47e8606801b003413180b7000e003404580b7000e03ac006408b808e0a8424281670379015e25b826b005d003602b800d00b31a6c013809680af01140064049870a07ca022c26d05d2022c2a3400d8dda116c006401f896e077a006c01f048a1a3441481f3001a09143468829090a007c02b81a7029e038c122868d1052015c0cd868f10f209cc13b82d5015a151c02780490089015e23884730986053c0be808f008b0114099400d890a007c287868d1052015c0d385190346077c027846d07d20fbc00c800c80af11c423984c309820f141a5817f028210d421c8176803f12dc24289110366) (q (ReplayFast.packedGroup 5 0x66032829300ba145a001c68d0fa220a434782fb00061f2a00ac00505ca019c02381ab000a06fc140400d84c60012004c00508020132003c26f000b00240508005002a03040348007031e251c35186a7057e1804335800d004a00dc4e683cd0f8e007c1e5858f021a006422f843b019609ca006c00500d20024003818f013a005408f800d09ea13dc03480a1055600dc4a386a70cd61a742ea86a50ce6030401180110062163c094806d086a10ec03a80710186131c242844d122e15b409d830f0cc1008e05680a1080217f40598157069a02fc1868455014a030c21a812500450036002800d00f200240508069000e063c01b89470d4e19ac35287bd0d4623943008015013a047c15580ad007610042fe80b302ae0d3405f80a5119e030c01c870f039600ba01dc06905b600dc1e580110252117c00e80f105160674058807500bd00360d28008800f00140348055002a0034012801f09ee002405080c1014e27dc16d82ab000e1a8c33281d3016a0afc01b80198796163c086845f07ba10ec0438175067e067c05c400d800a00dc1e5800900d200544fb80070c16199405681a500f2006401d80110b1e117c21a80f1128a0bd4085800d0509015600480a1000a015401283cd00d2005406080a713ee0b6c16c82ab000e1a8c305866503a6061405a82bf034a00dc03c8129003a0f7419f80dc80ab001401b83cb001201a400a89f7000e182c33280ad034a01e400c803b0022163c22f843501e224ac4a2403b814210042fe80b302ae0d3405f830d08aa029401d803902f6041a017c0d70515002600280150012034c10a806913ee0b6c332802f004a074c0038011015a0a8c073803700720f2c4ac8104805f01a44fb867b0cca18c40698215018600a406083d90372004401b803107960104079822500fa048a004c005019a001400a802900d2085403c816b00d2131c25c81af03c20152003c2db0361001600480a1005e001c02c806b010a02dc02d8057000a1a3c34a868d0d2e20bc3de88970fa219ac2e180ab00920f2c1e0802b00e600d4048804100a601ee12382f280a70704310862703f6092c0294073816e028441785c3009200ac0558879039202fc10d8073086e08142f0862b03de117c07a80f7051609dc0c081b680e702dc024802b078218d403983fa8057254c015407383920124042807b073e025c4a280730996082404c407b840a084431281d70382082407a84c7096a0a2a02dc0090142001c02c802f00d6021405b80ef0092143c1e5868f0d2a1a3434b882f0f7a1f44335805b00a203140f1812908be00740cc405b8092143c34687d10d2a225c3de868f0142) (ReplayFast.packedGroup 4 0xe0038005003602dc122868f0d1a1a5c42b87d10b8e19ac00180a10cba207c2528191041a003c16f8013096203a400e8015004223ec09487930ed201fc3ce401591f61b7c4d280268027031c0024003848a1a3c42b803b0c7a091434b85c700061b0c0068017048a1a5c335868d10521a3c42b80b70232044c0fb4003801a006c122801f002e1a34414868f10ae02dc077801301d206ec0014013800a0abc007806f103e0b54009806102f60972009c005011a0abc007801500ca006402e825d02f2004a00fc68f105e00bc3ff80308037091434788570036007c2528946803f006c122868f10ae251c0038005007a01640c880470962091434788570036207c10680e90d2e19ac2e3868d0fa202dc00f8475033600243618055003a0b7c0eb8329013e0d5c1b28045086a077401683fc808b0b7c2ef804500a6020404d82c709f606d40c6404789aa011a02cc01b048a002434b85c70d8600c202ac1210009014e0ea84568037006c31e404d800a0a4c067808880370014026801b0241013600284a5003e11d40d5804d012a0fba026c00500ee0b340a9809e807300e400f800502c20b3405483ee808f0014131849f02420654419403b894a106a01cc06502d2052a018c871016e028c00b402f8dae02bc3d1402380a60d8200fc2790009))) (q (q (ReplayFast.packedGroup 3 0x14005814308ce0054030809302c9003e01c829302c60132003c007001d006e22f812d0876052200cc00100d100161308004802b088c002400f801e0012001c53d0009000600a8003003200d400d80a100a20124006806b0a1e1a5c335868d0fa21a543de8085016e0f2c000802b003a117c094812d00fe052200dc003003200d400a800d00d60f64024850f0d2e19ac34687d10d2a225c3de80a1010a02dc00483cb00ae00ac1e08041015601ec0114019800a000c00a80a1001e24541cd833d002e01441e68899015a080200bc03d00090056001800d070a0014035804f0d36143c3e9829e800f001424280c900c5) (ReplayFast.packedGroup 2 0xc0038019099a132c01b80170186002403a8010800f02840008003000a00a4006803f00f1000e00180010139001600180190002063a001c001000a00dc1e584d50142069400384a5001610d44a2830d0005002e0198018800f004c002c001001a01e401480050872043c35a866b00850016007800700aa)) (q (ReplayFast.packedGroup 1 0xdc1338003098e132c26680090002002c061800100060064003802511f61a9c33586a3057e00dc1e5858f00ea006c025400b890a125c02a40098002) (ReplayFast.packedGroup 0 0x1400c80070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476952 : (runProg 6 (evenMask 217) (s2476952,get4 s2476952 0) p2476952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h32 h44 h46 h48 h52 h56 h58 h64 h96 h100 h105 h107 h112 h114 h115 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2476952 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1056 u69 69) u93 93),(R u107 Z2253 107),Z3566⟩,⟨(R u71 Z313 71),(R Z1321 u122 122),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3830⟩,⟨Z557,Z1552,(R u57 Z3003 57),Z3949⟩,⟨(R u1 Z795 1),(R Z1901 u69 69),Z3321,(R Z4065 u100 100)⟩⟩,⟨⟨(R u6 (R u1 Z36 1) 6),(R u70 Z1102 70),Z2360,Z3632⟩,⟨(R u65 Z396 65),(R u96 Z1406 96),(R (R Z2751 u113 113) u125 125),Z3875⟩,⟨Z619,(R u96 Z1636 96),(R u57 Z3111 57),Z3980⟩,⟨Z856,(R u7 Z1962 7),Z3375,Z4121⟩⟩,⟨⟨Z161,(R u71 Z1146 71),Z2396,Z3670⟩,⟨Z448,(R u29 Z1430 29),(R u114 Z2796 114),Z3902⟩,⟨(R u70 Z677 70),Z1698,(R (R Z3205 u122 122) u125 125),Z4010⟩,⟨(R u115 Z937 115),(R u48 Z2016 48),Z3427,(R u115 Z937 115)⟩⟩,⟨⟨(R u70 Z277 70),(R Z1212 u120 120),(R u57 Z2505 57),Z3756⟩,⟨(R u107 Z504 107),Z1499,(R u115 Z2850 115),Z3930⟩,⟨(R u71 Z723 71),(R (R Z1824 u44 44) u52 52),Z3246,Z4033⟩,⟨Z992,(R (R Z2141 u44 44) u58 58),Z3501,Z992⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u6 Z1073 6),Z2276,Z3572⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R Z1345 u25 25) u28 28),(R u114 Z2688 114),Z3837⟩,⟨Z576,(R u96 Z1566 96),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3957⟩,⟨(R u1 Z808 1),(R u6 Z1915 6),Z3328,Z4074⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u7 Z1113 7),Z2365,Z3642⟩,⟨(R u89 (R u65 Z408 65) 89),Z1410,(R u56 Z2756 56),Z3879⟩,⟨(R u6 Z638 6),Z1640,(R u57 (R u29 Z3118 29) 57),Z3984⟩,⟨(R u114 Z886 114),(R u7 Z1974 7),Z3382,Z4138⟩⟩,⟨⟨(R Z190 u100 100),(R u71 Z1153 71),(R u107 Z2420 107),Z3701⟩,⟨Z459,(R u29 Z1442 29),(R u56 Z2808 56),Z3906⟩,⟨(R u7 Z688 7),(R u114 Z1725 114),(R Z3210 u122 122),Z4014⟩,⟨Z951,(R u56 (R u48 Z2025 48) 56),Z3439,Z951⟩⟩,⟨⟨(R u7 Z293 7),(R u121 (R u89 Z1257 89) 121),(R u114 Z2580 114),Z3761⟩,⟨(R u107 Z516 107),(R u96 Z1520 96),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3936⟩,⟨(R u71 Z730 71),Z1860,(R (R Z3260 u123 123) u125 125),Z4043⟩,⟨Z1002,(R (R Z2164 u105 105) u122 122),Z3512,Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u70 Z1086 70),Z2304,Z3578⟩,⟨(R u71 (R u70 Z343 70) 71),(R u89 Z1349 89),Z2713,Z3860⟩,⟨Z580,Z1578,Z3095,Z3969⟩,⟨(R u65 Z824 65),(R Z1926 u46 46),Z3337,(R Z4104 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1124 7),(R Z2379 u112 112),Z3653⟩,⟨Z425,(R u96 Z1414 96),(R u56 Z2767 56),Z3883⟩,⟨(R Z656 u46 46),(R u1 Z1655 1),Z3158,(R Z3992 u100 100)⟩,⟨Z900,Z1979,Z3388,Z4161⟩⟩,⟨⟨(R u6 Z263 6),Z1163,(R u107 Z2425 107),Z3712⟩,⟨Z468,(R u29 (R Z1453 u25 25) 29),(R u56 Z2815 56),Z3910⟩,⟨(R u7 Z697 7),Z1746,Z3230,(R Z4020 u100 100)⟩,⟨Z963,(R u57 Z2074 57),Z3446,Z963⟩⟩,⟨⟨(R u71 Z301 71),Z1286,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3803⟩,⟨Z528,Z1526,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3940⟩,⟨(R u48 Z746 48),(R Z1875 u5 5),(R u96 Z3294 96),Z4048⟩,⟨(R u29 Z1013 29),(R u107 Z2201 107),Z3522,(R u29 Z1013 29)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1095 70),(R (R Z2325 u105 105) u125 125),Z3596⟩,⟨(R u1 Z373 1),(R u89 Z1362 89),Z2726,Z3866⟩,⟨(R Z602 u5 5),(R u96 Z1622 96),(R (R Z3101 u122 122) u123 123),Z3976⟩,⟨(R u89 (R u65 Z835 65) 89),(R u70 Z1949 70),Z3352,(R Z4112 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1130 7),(R u48 Z2385 48),Z3660⟩,⟨Z434,(R u96 Z1419 96),(R u114 Z2785 114),Z3897⟩,⟨(R u70 Z668 70),(R u65 Z1679 65),Z3198,Z3998⟩,⟨(R u115 Z928 115),(R u71 Z2002 71),Z3413,(R u115 Z928 115)⟩⟩,⟨⟨(R u70 Z273 70),(R Z1184 u32 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3735⟩,⟨Z477,(R u29 Z1487 29),(R u115 Z2845 115),Z3918⟩,⟨(R u7 Z706 7),(R u115 (R u107 Z1789 107) 115),(R Z3234 u64 64),Z4029⟩,⟨(R (R Z976 u28 28) u52 52),Z2117,Z3470,(R (R Z976 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1294 u25 25) u58 58),(R u115 Z2627 115),Z3826⟩,⟨(R (R Z550 u28 28) u44 44),(R u29 Z1546 29),(R u57 Z2924 57),Z3945⟩,⟨(R u96 Z771 96),Z1886,Z3317,Z4058⟩,⟨Z1034,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3546,Z1034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1057,(R u107 Z2259 107),Z3568⟩,⟨(R u71 (R Z314 u69 69) 71),Z1322,(R u115 (R u114 Z2675 114) 115),Z3831⟩,⟨Z563,Z1553,(R u57 Z3012 57),Z3950⟩,⟨(R u1 Z798 1),Z1905,Z3323,Z4066⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u70 Z1103 70),Z2361,Z3633⟩,⟨(R u65 Z399 65),(R u96 Z1407 96),(R (R Z2752 u113 113) u125 125),Z3876⟩,⟨(R (R Z627 u69 69) u93 93),(R u96 Z1637 96),(R u57 (R u29 Z3112 29) 57),Z3981⟩,⟨(R u114 Z875 114),(R u7 Z1967 7),Z3376,Z4122⟩⟩,⟨⟨Z162,(R u71 Z1148 71),Z2398,Z3675⟩,⟨Z451,(R u29 Z1431 29),(R u114 Z2797 114),Z3903⟩,⟨(R u70 Z679 70),Z1704,(R (R Z3206 u122 122) u125 125),Z4011⟩,⟨(R u115 Z939 115),(R u56 (R u48 Z2019 48) 56),Z3433,(R u115 Z939 115)⟩⟩,⟨⟨(R u70 Z278 70),(R u121 (R u89 Z1246 89) 121),(R u57 Z2506 57),Z3758⟩,⟨Z506,Z1500,(R Z2856 u120 120),Z3933⟩,⟨(R u71 Z726 71),(R (R Z1825 u44 44) u52 52),Z3257,(R Z4036 u100 100)⟩,⟨Z995,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3505,Z995⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u6 Z1074 6),(R Z2297 u46 46),Z3574⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1346 u25 25) u28 28),Z2700,Z3854⟩,⟨Z577,(R u96 Z1567 96),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3958⟩,⟨(R u1 Z811 1),(R u6 Z1918 6),Z3331,Z4075⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u7 Z1116 7),Z2372,Z3645⟩,⟨(R u89 (R u65 Z411 65) 89),Z1411,(R u56 Z2757 56),Z3880⟩,⟨(R u6 Z641 6),(R u1 Z1644 1),(R u57 Z3122 57),Z3985⟩,⟨(R u114 Z889 114),(R u7 Z1976 7),Z3384,Z4139⟩⟩,⟨⟨(R u6 Z259 6),(R u71 Z1155 71),(R u107 Z2421 107),Z3707⟩,⟨Z460,(R u29 (R Z1449 u25 25) 29),(R u56 Z2809 56),Z3907⟩,⟨(R u7 Z691 7),(R u114 Z1727 114),Z3211,Z4015⟩,⟨Z952,(R u56 (R u48 Z2028 48) 56),Z3441,Z952⟩⟩,⟨⟨(R u7 Z294 7),(R u121 (R u89 Z1258 89) 121),(R u114 Z2583 114),Z3762⟩,⟨(R u107 Z519 107),(R u96 Z1522 96),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3937⟩,⟨(R u71 Z732 71),Z1866,(R Z3262 u123 123),Z4045⟩,⟨Z1003,(R (R Z2166 u105 105) u122 122),Z3514,Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u70 Z1089 70),Z2311,Z3589⟩,⟨(R u71 (R u70 Z344 70) 71),(R u89 Z1350 89),Z2721,Z3861⟩,⟨(R u29 Z590 29),Z1579,Z3098,Z3973⟩,⟨(R u89 (R u65 Z826 65) 89),(R u70 Z1938 70),Z3339,(R Z4108 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1126 7),(R Z2381 u112 112),Z3654⟩,⟨Z427,Z1416,(R u56 Z2768 56),Z3884⟩,⟨(R u70 Z661 70),(R u1 Z1659 1),(R (R (R Z3179 u46 46) u58 58) u64 64),Z3993⟩,⟨Z903,(R u71 Z1997 71),Z3390,Z4165⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1164,(R u107 Z2427 107),Z3713⟩,⟨Z469,(R u29 (R Z1454 u25 25) 29),Z2821,(R Z3915 u100 100)⟩,⟨(R u7 Z700 7),(R (R Z1772 u43 43) u51 51),Z3231,Z4021⟩,⟨(R Z972 u28 28),(R u57 Z2081 57),Z3454,(R Z972 u28 28)⟩⟩,⟨⟨(R u71 Z302 71),(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3806⟩,⟨Z529,(R Z1532 u93 93),(R u57 Z2919 57),Z3942⟩,⟨(R u48 Z752 48),(R Z1878 u5 5),(R u96 Z3297 96),(R Z4051 u100 100)⟩,⟨(R u29 Z1019 29),(R u107 Z2214 107),Z3524,(R u29 Z1019 29)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1097 70),(R Z2326 u125 125),Z3611⟩,⟨(R u1 Z379 1),Z1365,Z2729,Z3868⟩,⟨Z607,(R u96 Z1623 96),(R (R Z3102 u122 122) u123 123),Z3977⟩,⟨Z845,(R u70 Z1950 70),Z3353,Z4114⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1139 71),(R u48 Z2386 48),Z3661⟩,⟨Z437,(R u96 Z1420 96),(R u114 Z2786 114),Z3898⟩,⟨(R u70 Z670 70),(R (R Z1687 u105 105) u113 113),Z3199,Z4005⟩,⟨Z929,(R u71 Z2003 71),Z3415,Z929⟩⟩,⟨⟨(R u70 Z274 70),(R u96 Z1191 96),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3737⟩,⟨Z480,(R u29 Z1488 29),Z2846,Z3921⟩,⟨(R u71 Z717 71),(R (R Z1820 u44 44) u52 52),(R Z3235 u64 64),Z4030⟩,⟨(R (R Z977 u28 28) u52 52),Z2126,Z3472,(R (R Z977 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1295 u28 28) u58 58),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3827⟩,⟨(R (R Z551 u28 28) u44 44),(R u29 Z1547 29),(R u57 Z2926 57),Z3946⟩,⟨(R u96 Z777 96),Z1892,Z3318,Z4060⟩,⟨Z1037,(R (R u107 Z2221 107) u123 123),Z3550,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u6 Z1065 6),Z2265,Z3569⟩,⟨Z315,(R (R Z1343 u25 25) u28 28),(R u115 (R u114 Z2677 114) 115),Z3833⟩,⟨Z574,(R Z1559 u32 32),Z3052,(R Z3955 u100 100)⟩,⟨(R u1 Z802 1),(R u6 Z1909 6),Z3325,Z4068⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),Z1105,Z2362,Z3635⟩,⟨(R u89 (R u65 Z402 65) 89),(R u96 Z1408 96),Z2753,Z3877⟩,⟨Z633,(R u96 Z1638 96),(R u57 Z3116 57),Z3982⟩,⟨(R u114 Z880 114),(R u7 Z1968 7),Z3378,Z4135⟩⟩,⟨⟨Z163,(R u71 Z1150 71),(R Z2408 u43 43),Z3684⟩,⟨Z454,(R u29 Z1432 29),(R Z2803 u120 120),Z3904⟩,⟨Z682,(R Z1716 u50 50),(R (R Z3207 u122 122) u125 125),Z4012⟩,⟨(R u115 Z942 115),(R u48 Z2022 48),Z3434,(R u115 Z942 115)⟩⟩,⟨⟨(R u70 Z279 70),(R u121 (R u89 Z1251 89) 121),(R (R Z2511 u50 50) u51 51),Z3759⟩,⟨(R u107 Z507 107),(R u96 Z1518 96),(R u56 Z2862 56),Z3934⟩,⟨(R u71 Z727 71),Z1852,(R (R Z3258 u123 123) u125 125),Z4037⟩,⟨Z1000,Z2154,Z3509,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u6 Z1077 6),(R Z2299 u46 46),Z3575⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1347 u28 28),Z2706,Z3858⟩,⟨Z578,(R u96 Z1569 96),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3961⟩,⟨(R Z814 u25 25),(R u6 Z1921 6),Z3333,Z4076⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u7 Z1118 7),Z2374,Z3651⟩,⟨Z421,(R u96 Z1412 96),Z2761,Z3881⟩,⟨(R u6 Z644 6),(R u1 Z1647 1),(R u57 (R u29 Z3123 29) 57),Z3986⟩,⟨Z892,(R u7 Z1977 7),Z3385,Z4159⟩⟩,⟨⟨(R u6 Z261 6),(R u71 Z1156 71),Z2422,Z3708⟩,⟨Z463,(R u29 (R Z1450 u25 25) 29),(R u56 Z2810 56),Z3908⟩,⟨(R u7 Z694 7),(R u114 Z1736 114),Z3227,Z4016⟩,⟨Z954,(R u57 Z2070 57),Z3443,Z954⟩⟩,⟨⟨(R u7 Z295 7),(R (R u89 Z1263 89) u93 93),(R u114 Z2586 114),Z3763⟩,⟨Z521,(R u96 Z1523 96),(R (R u56 Z2883 56) u64 64),Z3938⟩,⟨Z735,Z1869,(R (R Z3263 u123 123) u125 125),Z4046⟩,⟨Z1004,(R (R Z2167 u105 105) u122 122),Z3515,Z1004⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u70 Z1091 70),(R (R Z2323 u105 105) u125 125),Z3591⟩,⟨Z368,(R u89 Z1351 89),Z2722,Z3862⟩,⟨(R u29 Z596 29),(R Z1586 u93 93),(R (R Z3099 u122 122) u123 123),Z3974⟩,⟨(R u65 Z830 65),(R u70 Z1940 70),Z3341,(R Z4110 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1127 7),Z2382,Z3656⟩,⟨Z431,Z1417,(R Z2778 u50 50),Z3885⟩,⟨(R u70 Z664 70),(R u65 Z1670 65),(R (R Z3180 u58 58) u64 64),Z3994⟩,⟨Z909,(R u71 Z1999 71),Z3403,Z4166⟩⟩,⟨⟨(R u70 Z271 70),(R u56 Z1170 56),(R Z2432 u112 112),Z3715⟩,⟨Z472,Z1481,(R u115 Z2843 115),(R Z3916 u100 100)⟩,⟨(R u7 Z701 7),(R u115 Z1784 115),(R Z3232 u64 64),Z4023⟩,⟨(R (R Z973 u28 28) u52 52),(R u57 Z2083 57),Z3458,(R (R Z973 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z303 71),(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3816⟩,⟨Z532,Z1534,(R u57 Z2920 57),Z3943⟩,⟨(R Z760 u32 32),Z1880,(R u96 Z3303 96),Z4052⟩,⟨(R u29 Z1022 29),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3534,(R u29 Z1022 29)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u70 Z1099 70),(R (R Z2327 u105 105) u125 125),Z3613⟩,⟨(R u1 Z383 1),(R Z1373 u123 123),(R (R Z2747 u113 113) u125 125),Z3873⟩,⟨Z610,(R u96 Z1634 96),(R u57 Z3106 57),Z3978⟩,⟨Z847,(R u70 Z1951 70),Z3372,Z4118⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1142 71),(R u48 Z2390 48),Z3663⟩,⟨Z440,Z1421,Z2787,Z3900⟩,⟨(R u70 Z674 70),Z1693,Z3200,Z4006⟩,⟨(R u115 Z931 115),(R u71 Z2004 71),Z3424,(R u115 Z931 115)⟩⟩,⟨⟨(R u70 Z275 70),(R u96 Z1194 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3750⟩,⟨(R Z496 u43 43),(R u29 Z1490 29),Z2847,Z3922⟩,⟨(R u71 Z720 71),(R Z1821 u44 44),(R Z3236 u64 64),Z4031⟩,⟨Z979,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3477,Z979⟩⟩,⟨⟨(R u71 Z311 71),(R u89 Z1297 89),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3828⟩,⟨(R (R Z552 u28 28) u44 44),(R u29 Z1549 29),(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3947⟩,⟨(R Z787 u112 112),Z1895,Z3319,Z4061⟩,⟨Z1043,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3563,Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u6 Z1067 6),(R (R Z2275 u100 100) u112 112),Z3570⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R Z1344 u25 25) u28 28),(R u115 Z2682 115),Z3835⟩,⟨Z575,(R u96 Z1565 96),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z3956 u100 100)⟩,⟨(R u1 Z804 1),(R u6 Z1912 6),Z3327,Z4072⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1110,Z2363,Z3641⟩,⟨(R u65 Z405 65),Z1409,(R u56 Z2755 56),Z3878⟩,⟨(R u6 Z635 6),(R u96 Z1639 96),(R u57 Z3117 57),Z3983⟩,⟨(R u114 Z884 114),(R u7 Z1971 7),Z3380,Z4137⟩⟩,⟨⟨(R Z189 u100 100),(R u71 Z1152 71),(R u107 Z2419 107),Z3699⟩,⟨Z457,(R u29 Z1436 29),Z2806,Z3905⟩,⟨Z686,(R Z1718 u50 50),(R (R Z3209 u122 122) u125 125),Z4013⟩,⟨Z945,(R u56 Z2023 56),Z3437,Z945⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 (R u89 Z1252 89) 121),(R u114 Z2579 114),Z3760⟩,⟨(R u107 Z510 107),(R u96 Z1519 96),(R u56 Z2863 56),Z3935⟩,⟨(R u71 Z729 71),Z1858,(R (R Z3259 u123 123) u125 125),Z4039⟩,⟨Z1001,Z2161,Z3510,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1079,(R Z2300 u46 46),Z3577⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1348 u25 25),Z2712,Z3859⟩,⟨Z579,(R u96 Z1570 96),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3962⟩,⟨(R u65 Z821 65),(R u6 Z1924 6),Z3335,(R Z4102 u100 100)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u7 Z1120 7),(R Z2377 u112 112),Z3652⟩,⟨Z424,(R u96 Z1413 96),Z2762,Z3882⟩,⟨(R u6 Z647 6),(R u1 Z1650 1),(R u57 (R u29 Z3124 29) 57),(R Z3991 u100 100)⟩,⟨Z898,(R u7 Z1978 7),Z3386,Z4160⟩⟩,⟨⟨(R u6 Z262 6),Z1158,Z2424,Z3710⟩,⟨Z466,(R u29 (R Z1451 u25 25) 29),(R u56 Z2814 56),Z3909⟩,⟨(R u7 Z695 7),(R Z1741 u100 100),Z3228,Z4017⟩,⟨Z957,(R u57 Z2072 57),Z3445,Z957⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1269,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3767⟩,⟨Z527,Z1525,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3939⟩,⟨Z739,(R Z1874 u5 5),Z3291,Z4047⟩,⟨(R u29 Z1009 29),(R (R Z2168 u105 105) u122 122),Z3519,(R u29 Z1009 29)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1093 70),(R Z2324 u105 105),Z3593⟩,⟨(R u1 Z370 1),(R u89 Z1360 89),Z2725,Z3863⟩,⟨(R u29 Z599 29),(R u96 Z1617 96),(R (R Z3100 u122 122) u123 123),Z3975⟩,⟨(R u89 (R u65 Z832 65) 89),(R u70 Z1941 70),Z3351,(R Z4111 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1129 7),(R u48 Z2384 48),Z3658⟩,⟨Z433,(R u96 Z1418 96),(R u114 Z2784 114),Z3886⟩,⟨(R u70 Z667 70),(R u65 Z1673 65),(R (R (R Z3181 u46 46) u58 58) u64 64),Z3997⟩,⟨(R Z921 u51 51),(R u71 Z2000 71),Z3412,Z4167⟩⟩,⟨⟨(R u70 Z272 70),(R u56 Z1176 56),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3733⟩,⟨Z474,(R u29 Z1486 29),(R u115 Z2844 115),Z3917⟩,⟨(R u7 Z704 7),(R u115 (R u107 Z1786 107) 115),(R Z3233 u64 64),Z4027⟩,⟨(R (R Z975 u28 28) u52 52),(R Z2086 u43 43),Z3469,(R (R Z975 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z308 71),(R (R (R Z1293 u25 25) u28 28) u58 58),(R u115 Z2626 115),Z3823⟩,⟨Z538,(R u29 Z1545 29),(R u57 Z2921 57),Z3944⟩,⟨(R u96 Z768 96),Z1883,(R (R Z3311 u112 112) u120 120),Z4054⟩,⟨(R Z1027 u5 5),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3545,(R Z1027 u5 5)⟩⟩⟩,⟨⟨⟨Z35,(R u70 Z1100 70),(R (R Z2328 u105 105) u125 125),Z3620⟩,⟨(R Z391 u25 25),(R u96 Z1402 96),(R (R Z2748 u113 113) u125 125),Z3874⟩,⟨Z613,(R u96 Z1635 96),(R u57 Z3110 57),Z3979⟩,⟨Z850,Z1958,Z3373,Z4120⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1144 71),(R u48 Z2392 48),Z3666⟩,⟨Z443,Z1425,Z2788,Z3901⟩,⟨(R u70 Z676 70),Z1695,Z3204,Z4009⟩,⟨(R u115 Z933 115),(R u48 Z2013 48),Z3425,(R u115 Z933 115)⟩⟩,⟨⟨(R u70 Z276 70),(R u96 Z1200 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3754⟩,⟨(R Z500 u43 43),(R u29 Z1491 29),(R u115 Z2849 115),Z3929⟩,⟨(R u71 Z721 71),(R (R Z1823 u44 44) u52 52),Z3245,Z4032⟩,⟨Z990,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3479,Z990⟩⟩,⟨⟨(R u71 Z312 71),(R u89 Z1303 89),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3829⟩,⟨(R (R Z553 u28 28) u44 44),(R u29 Z1550 29),(R u57 Z3000 57),Z3948⟩,⟨Z792,(R Z1900 u69 69),Z3320,Z4062⟩,⟨(R (R Z1051 u69 69) u93 93),(R u107 Z2252 107),Z3564,(R (R Z1051 u69 69) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476952 ok2476952)
