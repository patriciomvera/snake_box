import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (lf 15906349229) (lf 16040714439) (lf 15235375275)) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (lf 1396149973103722518) (lf 999917328870719638) (lf 1666398938913718322)) (node (lf 10805813397) (lf 140200551866543) (lf 121510733455517) (lf 3285391)) (node (lf 125905692565667) (lf 40136939708425) (lf 8302034753247350751392) (lf 3342663))) (node (node (node (lf 1679517) (lf 109962437656616) (lf 1679517) (lf 1679517)) (lf 16040452263) (lf 6107603027) (lf 16980484301)) (node (node (lf 18143619768341) (lf 138552827412566) (lf 18143619768341) (lf 18143619768341)) (lf 101716906541208) (lf 136903762026649) (lf 8523833435)) (node (lf 6375596055) (lf 14161600707) (lf 53332690034775) (lf 3162383)) (node (lf 96218610196643) (lf 972891882211803272) (lf 1892579) (lf 3539287))) (node (node (node (lf 5570256915) (lf 123157382692916) (lf 5570256915) (lf 5570256915)) (lf 3959840803) (lf 14698569875) (lf 1958063)) (node (node (lf 50031738724379) (lf 139653278580836) (lf 50031738724379) (lf 50031738724379)) (lf 102816351084699) (lf 122610379350171) (lf 2089087)) (node (lf 88521357631641) (lf 125907840344261) (lf 140202833862871) (lf 3178785)) (node (lf 792726454291169416) (lf 7315529805) (lf 129757741859012) (lf 3260771))) (node (node (node (lf 46731190542357) (lf 139650460008506) (lf 46731190542357) (lf 46731190542357)) (lf 103915996995749) (lf 990910679573217428) (lf 17248936145)) (node (lf 981871590655615122) (lf 139100906021045) (lf 51133398294557) (lf 17249067261)) (node (lf 15235063971) (lf 113812943986883) (lf 1843297) (lf 3408183)) (node (lf 1417261) (lf 5436465223) (lf 8121016421) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 109961363914776) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 53331750412361) (lf 129757540335786)) (node (node (lf 5838659603) (lf 119860995244116) (lf 5838659603) (lf 5838659603)) (lf 3825639449) (lf 119311441764505) (lf 15168323762)) (node (lf 14832345237) (lf 139650796044446) (lf 139103322218709) (lf 3482023)) (node (lf 125906229469349) (lf 110514274869385) (lf 9445746396616225063072) (lf 3342667))) (node (node (node (lf 148439304618014) (lf 123156577386536) (lf 148439304618014) (lf 148439304618014)) (lf 11879702701) (lf 5839151171) (lf 15906676909)) (node (node (lf 119307280507017) (lf 126458467762266) (lf 119307280507017) (lf 119307280507017)) (lf 1531963) (lf 136903761928345) (lf 1711436586065690716)) (node (lf 12819112095) (lf 46734412128323) (lf 53332690001951) (lf 3293455)) (node (lf 95668787273890) (lf 120410282221763) (lf 1859747) (lf 3490139))) (node (node (node (lf 14161191059) (lf 138550545711156) (lf 14161191059) (lf 14161191059)) (lf 12550824099) (lf 51132995510293) (lf 17114718415)) (node (node (lf 10404368998033204142098) (lf 138555109113976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846779546229620890) (lf 999920078253867210) (lf 1720444884831944766)) (node (lf 123156108132508) (lf 1026932878649893058) (lf 122610245099727) (lf 3457321)) (node (lf 1400875) (lf 14027432139) (lf 129757741613220) (lf 3285391))) (node (node (node (lf 10182981046451145187346) (lf 1785946) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 103916265447573) (lf 1761367) (lf 140753462198480)) (node (lf 1946378261) (lf 139100905971869) (lf 53332555767837) (lf 17249067233)) (node (lf 8338730055520019054755) (lf 127007486189767) (lf 12986944728738600452128) (lf 3359035)) (node (lf 4094009381) (lf 7449731147) (lf 8121016361) (lf 3219847)))) (node (node (node (node (lf 145140366901257) (lf 125354526933016) (lf 145140366901257) (lf 145140366901257)) (lf 11879702699) (lf 14027448521) (lf 68726792429613)) (node (node (lf 118207768879251) (lf 136353669906516) (lf 118207768879251) (lf 118207768879251)) (lf 8120639513) (lf 136903762043081) (lf 17181909208)) (node (lf 2214846491) (lf 6644342851) (lf 139103053717709) (lf 3178761)) (node (lf 1026919682362613922) (lf 119311039013061) (lf 6778806307) (lf 3424597))) (node (node (node (lf 13825851550) (lf 138549740404776) (lf 13825851550) (lf 13825851550)) (lf 1466419) (lf 14430150867) (lf 139104127590573)) (node (node (lf 119309428007061) (lf 125359358771296) (lf 119309428007061) (lf 119309428007061)) (lf 94905178115550791936065562) (lf 1794139) (lf 141304224653533)) (node (lf 12819095703) (lf 55531042086981) (lf 69825364451407) (lf 3227927)) (node (lf 2751782949) (lf 13893198019) (lf 59930162520133) (lf 3318163))) (node (node (node (lf 12013756563) (lf 116560715481146) (lf 12013756563) (lf 12013756563)) (lf 33538661720085) (lf 1531274456545656852) (lf 16040911023)) (node (lf 102814874558611) (lf 33539064504349) (lf 999919527894007962) (lf 141304358887615)) (node (lf 2617548835) (lf 1630279) (lf 140202699612319) (lf 3309867)) (node (lf 102815948431523) (lf 14027432133) (lf 61029808365639) (lf 3391859))) (node (node (node (lf 117108525670547) (lf 2031736) (lf 117108525670547) (lf 117108525670547)) (lf 828761849185206420) (lf 1540282755446259734) (lf 140753461969072)) (node (lf 4093911069) (lf 1135011022429847708) (lf 68725718556701) (lf 17249018081)) (node (lf 29140078370853) (lf 127008023109831) (lf 141302345490653) (lf 3277117)) (node (lf 11611234469) (lf 14027448523) (lf 6778593321) (lf 3441021)))) (node (node (node (node (lf 13423149193) (lf 139648178307096) (lf 13423149193) (lf 13423149193)) (lf 11745452199) (lf 15101206729) (lf 1941709)) (node (node (lf 117657945956498) (lf 123159664394326) (lf 117657945956498) (lf 117657945956498)) (lf 101716973658265) (lf 136904298930389) (lf 140754200232120)) (node (lf 2080595991) (lf 13356277955) (lf 9298167940976811344028) (lf 3244301)) (node (lf 2751782947) (lf 972891882211819716) (lf 15504023779) (lf 3359063))) (node (node (node (lf 5570207763) (lf 109963242962996) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 14698602707) (lf 1648378493358686254)) (node (node (lf 7969822190145161576596) (lf 139653010145376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399648923) (lf 104576584825608357357895706) (lf 140754468831420)) (node (lf 1318945) (lf 117111747289283) (lf 123710025195727) (lf 3162395)) (node (lf 101716705222821) (lf 1679437) (lf 7315693605) (lf 3490145))) (node (node (node (lf 29138736029715) (lf 125356808634426) (lf 29138736029715) (lf 29138736029715)) (lf 11363464594523139899412) (lf 119311307415701) (lf 140203773452463)) (node (lf 120407194820755) (lf 68723570810909) (lf 68725987057755) (lf 140754602934462)) (node (lf 6644129827) (lf 56630687883331) (lf 8265145767599913156766) (lf 3424565)) (node (lf 11745452195) (lf 15906480325) (lf 130857387704486) (lf 3252619))) (node (node (node (lf 117110136316053) (lf 117661166649416) (lf 117110136316053) (lf 117110136316053)) (lf 4228276247) (lf 999917878962176198) (lf 1007667)) (node (lf 10805813403) (lf 69823216705583) (lf 139103322218715) (lf 3195139)) (node (lf 95119098552483) (lf 1035945575865450695) (lf 123709890961617) (lf 3195205)) (node (lf 12685025453) (lf 13893198023) (lf 15906463915) (lf 3383707))))) (node (node (node (node (node (lf 548883) (lf 92369177608216) (lf 548883) (lf 548883)) (lf 8707709976289488486564) (lf 16040845519) (lf 130857723248842)) (node (node (lf 1677910035) (lf 138551887888456) (lf 1677910035) (lf 1677910035)) (lf 1396149972701069334) (lf 123709622509781) (lf 1859795)) (node (lf 12684894365) (lf 140200551866527) (lf 139103053766861) (lf 3326211)) (node (lf 125906229436579) (lf 12101424440460528091144) (lf 9445746397716005191840) (lf 3457353))) (node (node (node (lf 1679533) (lf 116559507521576) (lf 1679533) (lf 1679533)) (lf 16040583343) (lf 5704933443) (lf 16980484269)) (node (node (lf 10330428896601853558792) (lf 139652339056726) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136351858458792) (lf 136904298930377) (lf 8523833403)) (node (lf 6375858207) (lf 15235375299) (lf 69825498701915) (lf 3211535)) (node (lf 127004935774371) (lf 1663051) (lf 15504007363) (lf 3359067))) (node (node (node (lf 10134659219) (lf 125356405981236) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 8043744303020015894674) (lf 17114718439)) (node (node (lf 50031738740763) (lf 136354877866086) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844221098) (lf 121510733439179) (lf 69826438225983)) (node (lf 123705863954585) (lf 125908377215173) (lf 123710025162911) (lf 3211553)) (node (lf 828755251310133384) (lf 6241755205) (lf 129757741858980) (lf 3309923))) (node (node (node (lf 46732801155093) (lf 1638472) (lf 46732801155093) (lf 46732801155093)) (lf 103915996995733) (lf 972894631594852500) (lf 17248936113)) (node (lf 981886983818403986) (lf 139100906021037) (lf 68725718605853) (lf 141304359002337)) (node (lf 11476983971) (lf 118210990497987) (lf 53332690051105) (lf 3424567)) (node (lf 3020251173) (lf 6376005711) (lf 6913040457) (lf 3473785)))) (node (node (node (node (lf 1597603) (lf 117657945423896) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 53331750395977) (lf 130857051963562)) (node (node (lf 5838725143) (lf 123159530176596) (lf 5838725143) (lf 5838725143)) (lf 8120639541) (lf 123709622509769) (lf 2039929)) (node (lf 14832607389) (lf 139650795946142) (lf 123709890928797) (lf 3514795)) (node (lf 125906229502117) (lf 119311039013063) (lf 1859683) (lf 3342673))) (node (node (node (lf 1433759) (lf 125355600674856) (lf 1433759) (lf 1433759)) (lf 11879702697) (lf 5839151123) (lf 16980484301)) (node (node (lf 119309428007063) (lf 136354072559706) (lf 119309428007063) (lf 119309428007063)) (lf 34638710399003) (lf 8265118743802991411352) (lf 1711436586065690684)) (node (lf 10671579287) (lf 55531042021443) (lf 69825498701903) (lf 3178773)) (node (lf 126455515504802) (lf 13758980291) (lf 1876069) (lf 3178845))) (node (node (node (lf 10403111059) (lf 139650057355316) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 1531274456545771588) (lf 17114718383)) (node (node (lf 87421711769747) (lf 139654620758136) (lf 87421711769747) (lf 87421711769747)) (lf 855786745484361882) (lf 999920078253867162) (lf 1720444884026638398)) (node (lf 123156108132504) (lf 1026937276696404162) (lf 140202699612375) (lf 3162411)) (node (lf 1342097980676988962) (lf 13758980293) (lf 1892455) (lf 3309935))) (node (node (node (lf 99516071190675) (lf 1835104) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 1540282755446358086) (lf 140753462198448)) (node (lf 4093878299) (lf 851282596235411612) (lf 68725987057741) (lf 17249050873)) (node (lf 1351717) (lf 127008023060679) (lf 1585320401457250336) (lf 3391803)) (node (lf 7315234853) (lf 6375989319) (lf 6912811049) (lf 3375485)))) (node (node (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 15101206735) (lf 1639370194458083372)) (node (node (lf 118208171548823) (lf 138552693194836) (lf 118208171548823) (lf 118208171548823)) (lf 31339638497305) (lf 119311441666201) (lf 17181909176)) (node (lf 2214846487) (lf 5033746499) (lf 139103053717661) (lf 3227913)) (node (lf 1026919682631049378) (lf 114912455598217) (lf 6913024067) (lf 3473749))) (node (node (node (lf 1543675923) (lf 139649252048936) (lf 1543675923) (lf 1543675923)) (lf 434227) (lf 14698586323) (lf 1957999)) (node (node (lf 101715631349897) (lf 126458870415456) (lf 101715631349897) (lf 101715631349897)) (lf 94905178124557991190806554) (lf 51133398278171) (lf 141304224653501)) (node (lf 14966579351) (lf 11953940561512800755778) (lf 69825364418639) (lf 3408153)) (node (lf 89462576903014139050622984) (lf 14698537163) (lf 59930162520101) (lf 3375457))) (node (node (node (lf 14161240211) (lf 117660227125306) (lf 14161240211) (lf 14161240211)) (lf 11363464596172608782372) (lf 119311307530389) (lf 17114718415)) (node (lf 120407060603027) (lf 68723570860085) (lf 1810525) (lf 141304358756543)) (node (lf 2885984291) (lf 47833655337027) (lf 140202699579599) (lf 3178801)) (node (lf 11611234467) (lf 14832771277) (lf 61029808365607) (lf 3424627))) (node (node (node (lf 117110136283283) (lf 2064508) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 12617996332616565440534) (lf 140753327751344)) (node (lf 4093878293) (lf 1135011022027194524) (lf 105180088500219139439820828) (lf 1157564759124410592)) (node (lf 55528894308389) (lf 963883583378350274) (lf 123710025179345) (lf 3350935)) (node (lf 12684992683) (lf 14027448519) (lf 8120770601) (lf 3506557)))) (node (node (node (node (lf 368669) (lf 98967321215016) (lf 368669) (lf 368669)) (lf 12819226795) (lf 1008921229322191048) (lf 1941677)) (node (node (lf 117658348617879) (lf 125358687682646) (lf 117658348617879) (lf 117658348617879)) (lf 136901614280873) (lf 123709622493337) (lf 8523849851)) (node (lf 4228112411) (lf 13624713411) (lf 9298167940976811278492) (lf 3260685)) (node (lf 6912548903) (lf 936859236700815496) (lf 1876195) (lf 3408215))) (node (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (lf 483379) (lf 14430134467) (lf 1958119)) (node (node (lf 7969822186296669536392) (lf 126459138850916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015911276715) (lf 104576584816600607743361050) (lf 140754468700348)) (node (lf 53328528793625) (lf 125907840311491) (lf 140202833862875) (lf 3195163)) (node (lf 97318121808009) (lf 5436448843) (lf 6778560549) (lf 3514795))) (node (node (node (lf 46730922074131) (lf 126456320278586) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608667668) (lf 121510330671253) (lf 17248936173)) (node (lf 120409073901723) (lf 11658617006051033448476) (lf 53332555816989) (lf 1153061708313116862)) (node (lf 11208532131) (lf 56630687948871) (lf 9371954918371161194654) (lf 3506485)) (node (lf 12550791339) (lf 15906611405) (lf 127008761233574) (lf 3375481))) (node (node (node (lf 117110136348821) (lf 119860189937736) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973103820838) (lf 999917878962176150) (lf 811091)) (node (lf 10537361557) (lf 69823216705567) (lf 123709890977949) (lf 3219847)) (node (lf 99517145063587) (lf 1035945575865442498) (lf 123709890961569) (lf 3342661)) (node (lf 15906250925) (lf 14966972619) (lf 16040878283) (lf 3408255))))) (node (node (node (node (node (lf 141841429446674) (lf 102264782405656) (lf 141841429446674) (lf 141841429446674)) (lf 7449485359) (lf 8781650092566125297862) (lf 130857723248810)) (node (node (lf 2080579607) (lf 139651399532616) (lf 2080579607) (lf 2080579607)) (lf 1515577) (lf 119311441764553) (lf 1859763)) (node (lf 14832378013) (lf 105015844126878) (lf 139103053766813) (lf 3416479)) (node (lf 99517413531813) (lf 114912455614661) (lf 9445746397716005126304) (lf 3195211))) (node (node (node (lf 13691617436) (lf 117659019165736) (lf 13691617436) (lf 13691617436)) (lf 8781505959783715651750) (lf 5704933395) (lf 16980484325)) (node (node (lf 10330428900450345582600) (lf 123159932829786) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136351858458776) (lf 123709622395033) (lf 8255135803)) (node (lf 10805829787) (lf 8338874188302428700867) (lf 53332690001999) (lf 3244303)) (node (lf 127005338443943) (lf 1486230763086635074) (lf 15504007331) (lf 3391835))) (node (node (node (lf 10403094675) (lf 126455917625396) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 1744981) (lf 16040911055)) (node (node (lf 50031738707987) (lf 138553901154406) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844221082) (lf 121510733373595) (lf 1720444884832075870)) (node (lf 123705863938201) (lf 125908377247941) (lf 140202833862863) (lf 3277089)) (node (lf 828759099802173576) (lf 7315497029) (lf 125909249589412) (lf 3309933))) (node (node (node (lf 46732801187861) (lf 1736788) (lf 46732801187861) (lf 46732801187861)) (lf 99517816152213) (lf 990909030104334484) (lf 17248919761)) (node (lf 1286173) (lf 139100906021021) (lf 53332555767885) (lf 17249067257)) (node (lf 12013854883) (lf 127007083520195) (lf 1585320401457348688) (lf 3506487)) (node (lf 4094009387) (lf 7449747535) (lf 6913040425) (lf 3506553)))) (node (node (node (node (lf 13020446866) (lf 119856968712216) (lf 13020446866) (lf 13020446866)) (lf 7449468967) (lf 1513254010252525640) (lf 1941613)) (node (node (lf 10256777031044749778962) (lf 125358553464916) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3825541145) (lf 136904298930391) (lf 25233924152)) (node (lf 8117414157133615939732) (lf 1597507) (lf 139103322218701) (lf 3547567)) (node (lf 810742502202319010) (lf 114912455614601) (lf 6913040483) (lf 3375445))) (node (node (node (lf 1695903) (lf 126455112319016) (lf 1695903) (lf 1695903)) (lf 11879686313) (lf 6107586627) (lf 16980484269)) (node (node (lf 119307817394325) (lf 138553095848026) (lf 119307817394325) (lf 119307817394325)) (lf 94905178124558541550665770) (lf 9150593986187843141784) (lf 1711436586065559612)) (node (lf 12819095707) (lf 46734412161093) (lf 69825498701855) (lf 3227925)) (node (lf 1384489) (lf 14698520779) (lf 6778806341) (lf 3277149))) (node (node (node (lf 12013723795) (lf 1523770) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 1531274456545771540) (lf 17114718439)) (node (node (lf 102815008792731) (lf 139654889193596) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 999920078253801626) (lf 14093884496544365527102)) (node (lf 123156108116120) (lf 1026937276964839618) (lf 122610245099679) (lf 3195179)) (node (lf 102816082665643) (lf 14832738507) (lf 6913024071) (lf 3482023))) (node (node (node (lf 117108257235091) (lf 1867876) (lf 117108257235091) (lf 117108257235091)) (lf 846777897163571364) (lf 1540282755446358038) (lf 130857723101360)) (node (lf 6241361947) (lf 1135011022429913260) (lf 68725987057693) (lf 141304224751841)) (node (lf 29139809902627) (lf 127007486173379) (lf 1585320401323032608) (lf 3440955)) (node (lf 7315365933) (lf 7449731143) (lf 8121000009) (lf 3391869)))) (node (node (node (node (lf 11275534473) (lf 136349643374616) (lf 11275534473) (lf 11275534473)) (lf 12819243183) (lf 14027432137) (lf 1941733)) (node (node (lf 118208171532435) (lf 139652204838996) (lf 118208171532435) (lf 118208171532435)) (lf 66524279119913) (lf 136903762043033) (lf 140754200232120)) (node (lf 4228128799) (lf 6644359235) (lf 9298167940976811344076) (lf 3178765)) (node (lf 1026919682631073957) (lf 119310502109321) (lf 6913024035) (lf 3490133))) (node (node (node (lf 1812111379) (lf 102266661453876) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 14295916739) (lf 69826438291535)) (node (node (lf 6789122479188201341064) (lf 136354475212896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559979) (lf 104576584825608357357961290) (lf 141304224522429)) (node (lf 14966841503) (lf 117111478853827) (lf 69825364418591) (lf 3490073)) (node (lf 97318121824421) (lf 14698504387) (lf 55531981545509) (lf 3408225))) (node (node (node (lf 7748434236364146507923) (lf 119859250413626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363464596172608782356) (lf 121510330785941) (lf 17114718383)) (node (lf 120409073885339) (lf 68723570860077) (lf 53332555817045) (lf 140754603065566)) (node (lf 6644080675) (lf 47834058006599) (lf 140202699579551) (lf 3375413)) (node (lf 12550774955) (lf 15906513101) (lf 61029808136231) (lf 3506547))) (node (node (node (lf 99516339658901) (lf 2080894) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163456660) (lf 122610110881991) (lf 1007715)) (node (lf 6241361941) (lf 1564735) (lf 123709890978005) (lf 3162371)) (node (lf 55528894341157) (lf 1035941177416278210) (lf 141302345490649) (lf 3547567)) (node (lf 15906218155) (lf 14966989007) (lf 16040960203) (lf 3539325)))) (node (node (node (node (lf 147339658756124) (lf 102265856147496) (lf 147339658756124) (lf 147339658756124)) (lf 16040452267) (lf 1728595) (lf 16980484325)) (node (node (lf 117658348609682) (lf 126458199326806) (lf 117658348609682) (lf 117658348609682)) (lf 136901614280857) (lf 136903762026697) (lf 8389615707)) (node (lf 6375596059) (lf 15235326147) (lf 9298167940976408625308) (lf 3293453)) (node (lf 6912532515) (lf 972888033719779464) (lf 15369789635) (lf 3424599))) (node (node (node (lf 3422740499) (lf 117659824472116) (lf 3422740499) (lf 3422740499)) (lf 417827) (lf 14430134419) (lf 2089199)) (node (node (lf 7969822190145161560200) (lf 136354743648356) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911276699) (lf 104576584825607806998102042) (lf 139104060407996)) (node (lf 53328528777241) (lf 125908377182403) (lf 123710025195679) (lf 3244315)) (node (lf 101716705222793) (lf 7315497035) (lf 130307497681093) (lf 3195235))) (node (node (node (lf 46732801122323) (lf 136351925076026) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447603) (lf 990910679573217476) (lf 16040960209)) (node (lf 120409073868947) (lf 103916399665325) (lf 51133398294605) (lf 140203706269886)) (node (lf 11476967587) (lf 12027736546106405347394) (lf 9371954918371161129118) (lf 3522869)) (node (lf 12550758563) (lf 8707854109071898132676) (lf 130857387475110) (lf 3408249))) (node (node (node (lf 810733705035423890) (lf 123158724870216) (lf 810733705035423890) (lf 810733705035423890)) (lf 1396149973103820822) (lf 972895731106496662) (lf 811059)) (node (lf 12684861595) (lf 8523341871) (lf 121510733455565) (lf 3227907)) (node (lf 125905424130211) (lf 1646665) (lf 141302345474257) (lf 3162439)) (node (lf 12684992677) (lf 16040714443) (lf 16040878251) (lf 3441023))))) (node (node (node (node (node (lf 1335443) (lf 1245208) (lf 1335443) (lf 1335443)) (lf 4228243499) (lf 1712209) (lf 130857723052202)) (node (node (lf 5838675991) (lf 117661971955796) (lf 5838675991) (lf 5838675991)) (lf 3825639465) (lf 136903762043093) (lf 1728691)) (node (lf 12684861589) (lf 139650796044462) (lf 123709890928845) (lf 3449251)) (node (lf 125905692598437) (lf 119310502125765) (lf 9445746397715736690848) (lf 3244363))) (node (node (node (lf 385055) (lf 119858042454056) (lf 385055) (lf 385055)) (lf 167129056133164) (lf 6107619411) (lf 15906676941)) (node (node (lf 101715094462613) (lf 125358956118106) (lf 101715094462613) (lf 101715094462613)) (lf 136351858360472) (lf 136904298930329) (lf 2072701)) (node (lf 10805829783) (lf 1613893) (lf 69825498701911) (lf 3260687)) (node (lf 127005338427555) (lf 13893214411) (lf 1859779) (lf 3440987))) (node (node (node (lf 12013707411) (lf 136351522422836) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 51132995624981) (lf 16040911023)) (node (node (lf 10404224882845128286226) (lf 139653412798566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844155546) (lf 122610245001371) (lf 1720444884832075838)) (node (lf 88521290514584) (lf 954875284611965122) (lf 140202833862815) (lf 3227941)) (node (lf 828759099802157192) (lf 7315628109) (lf 1062975421309026468) (lf 3342701))) (node (node (node (lf 10182836931263069331474) (lf 1753174) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 103916265447589) (lf 990910679573102740) (lf 17248919729)) (node (lf 2214830107) (lf 139100905971885) (lf 68725987057749) (lf 141304358969569)) (node (lf 12013887651) (lf 118211393167559) (lf 1585320401457348640) (lf 3522871)) (node (lf 7315234859) (lf 5302214727) (lf 8121016393) (lf 3187075)))) (node (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 14027448525) (lf 68726792429645)) (node (node (lf 87421443301523) (lf 126458065109076) (lf 87421443301523) (lf 87421443301523)) (lf 8120639529) (lf 123709622509721) (lf 141303956054201)) (node (lf 1302559) (lf 5033730115) (lf 139103322218653) (lf 3383707)) (node (lf 1026915284316102818) (lf 119310502125705) (lf 6778806339) (lf 3391829))) (node (node (node (lf 1695919) (lf 136350717116456) (lf 1695919) (lf 1695919)) (lf 97318457409704) (lf 6107586579) (lf 139104127590605)) (node (node (lf 101715094446217) (lf 139652607492186) (lf 101715094446217) (lf 101715094446217)) (lf 94905178124558541550665754) (lf 9150593986187708924056) (lf 1711436585126035516)) (node (lf 14966579355) (lf 55531042054213) (lf 69825364451415) (lf 3277077)) (node (lf 22542605918217) (lf 120410416439491) (lf 6778806309) (lf 3342685))) (node (node (node (lf 14161207443) (lf 109963645616186) (lf 14161207443) (lf 14161207443)) (lf 33538661834773) (lf 1531270608053633044) (lf 16040911055)) (node (lf 120407194837147) (lf 33539064504365) (lf 990912328639266970) (lf 141304358887647)) (node (lf 1335331) (lf 1026937276964864197) (lf 140202699612367) (lf 3260715)) (node (lf 11745468587) (lf 15906480331) (lf 7449927751) (lf 3359091))) (node (node (node (lf 99516339626131) (lf 1884262) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571348) (lf 1540278906820018198) (lf 1153052362329948336)) (node (lf 2214830101) (lf 1135011022429913244) (lf 68725718556749) (lf 17249050849)) (node (lf 55528894275619) (lf 127008023044291) (lf 123710025212113) (lf 3522875)) (node (lf 11879686315) (lf 7449862223) (lf 8120999977) (lf 3416479)))) (node (node (node (node (lf 13423018121) (lf 138548666662936) (lf 13423018121) (lf 13423018121)) (lf 16040468655) (lf 15101206733) (lf 2072813)) (node (node (lf 86871620378770) (lf 119861129461846) (lf 86871620378770) (lf 86871620378770)) (lf 66524279119897) (lf 123709622493385) (lf 16711876792)) (node (lf 6375612447) (lf 6644392003) (lf 8265136760400524181660) (lf 3195149)) (node (lf 1368103) (lf 119311039013001) (lf 13060754226330580041762) (lf 3539285))) (node (node (node (lf 3422724115) (lf 1474612) (lf 3422724115) (lf 3422724115)) (lf 3557187619) (lf 14295916691) (lf 69826438291503)) (node (node (lf 7969714099905612644488) (lf 138553498501216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399648939) (lf 104576584825608357357961242) (lf 140754468831452)) (node (lf 8191210140627843104918) (lf 125907571876035) (lf 123710025195735) (lf 3522841)) (node (lf 101716705222823) (lf 981897982156300482) (lf 7315693637) (lf 3440993))) (node (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (lf 11363446580124630417428) (lf 121510599237829) (lf 140203773452495)) (node (lf 102815008776339) (lf 68723570810925) (lf 53332555817037) (lf 140754603065534)) (node (lf 2886000675) (lf 56630687899719) (lf 9371954918371161194702) (lf 3391797)) (node (lf 102816082649251) (lf 14832738501) (lf 130857387704518) (lf 3539315))) (node (node (node (lf 117108525703317) (lf 116561655005256) (lf 117108525703317) (lf 117108525703317)) (lf 4228325399) (lf 122609976533143) (lf 1007699)) (node (lf 6241624093) (lf 8523341883) (lf 123709890977997) (lf 3187075)) (node (lf 10773348923201055662114) (lf 1035945575462789314) (lf 141302345490641) (lf 3178821)) (node (lf 11879686309) (lf 16040730831) (lf 16040960171) (lf 3359103)))) (node (node (node (node (lf 1417373) (lf 1376296) (lf 1417373) (lf 1417373)) (lf 12819226791) (lf 5839167571) (lf 15906676909)) (node (node (lf 1253401) (lf 136353804124246) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 119311307448473) (lf 8389615675)) (node (lf 4228112407) (lf 13624729795) (lf 1826911) (lf 3326221)) (node (lf 6912598055) (lf 972891882211819656) (lf 15369789603) (lf 3490135))) (node (node (node (lf 5570224147) (lf 119858847760436) (lf 5570224147) (lf 5570224147)) (lf 417811) (lf 14698569923) (lf 1958095)) (node (node (lf 1269787) (lf 138553766936676) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 122610379350219) (lf 1153060608667254972)) (node (lf 1297054836638056472) (lf 117111747322053) (lf 123710025162959) (lf 3277083)) (node (lf 828759099802173604) (lf 5436448837) (lf 130307497435301) (lf 3228003))) (node (node (node (lf 29139004497941) (lf 138550948364346) (lf 29139004497941) (lf 29139004497941)) (lf 101716973740197) (lf 8117540287063797563540) (lf 16040960177)) (node (lf 837756402579759250) (lf 103916399665309) (lf 68725718605909) (lf 141304359002361)) (node (lf 12013838499) (lf 12027736550504854511682) (lf 9371954918370892693662) (lf 3359031)) (node (lf 837765199746654370) (lf 5436465227) (lf 1071983720075411622) (lf 3424633))) (node (node (node (lf 954848893111279762) (lf 125357748158536) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146674166186006) (lf 999917878962077846) (lf 679987)) (node (lf 14832345243) (lf 8523341855) (lf 139103053766869) (lf 3260675)) (node (lf 99517413499043) (lf 44535120453701) (lf 9445746397716005191888) (lf 3227975)) (node (lf 15906218149) (lf 14966972615) (lf 16040681643) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ab6286850f00492aae010802305d52aa61ea841a8fa31f443404aa782fa170a552c64b15470c0436b4aa18456192c3384a9f843e06a254ec86910ca2a6e431892b884224aa54cc431090e118254bc0fd099d1c863f38720952b22ac24e887a948b1a04522846a952708d41294a918dca1a42547c69b14692a363068a8b8d361aa2544c63b0bad27164e2844a8f231f843c84a8785821a22542c60109a129b62428a6c950703c42b347678eea1d9a540c6010595014602880de94ff190c36a4a7d8346176253dc24313b929e618d85c094ef091c3444977886211e23cac79512ee095253ac2e112cd110e003800b08851c96392802894e718944924a71884e148451e4a6f852e1a323dcc7bb0f7129b621888e694d718f436e4a69867a1702533c60d0b85299634f82d30d591c1638287ec94c727ac3564a618d5227ac36249518b52254252fc2f50dad2976039827294b70a8c03c82a68bfb17f41654a5986d612441cf4a5789221a5a52ac06304ad294e3fe87638fc21d8a528c7ff0e16112a527c063149b1e3c2264a4b8b42180a524c6250b85291e3cf87bb0ec929163cd87ef0fa1245e20f8357065e11ac48b844a94870b343564927883e249a520c9e30fb528fe20f8a3d810e11b2387c78d010e1c3c3cc846c9477107c225416182c21a2251cc29b0d2528de20f844c946b149c3624a338846109447a48f191e209f2518c6eb0d250e06237838101451be63f486f891f323e40144a2f86a211ba516c08708dd28ae02f82548e93018c3a447158e2a0072514c41f0def018c22646f58dee1bd2513c35708d5268621c89a0944b00a431c87290f621f2a177c31b07960d32176c2ef003e0bb2511c4330995288635d86b90a2623b250fc04d012d28761ea83d10b81286e3238a19834e176250bc949076d27fe1b889fe942b0f5c1a34a1380160dbc508c5d7141f176c32381a8941b283443e848d10f1283624884a31131282e1eb834c9413191c3384a078b321712052c293001e0292502c5e30bca2082489c5051225280e252858694030da42eb48d78ce6085c33447cd8b32235a3c1c7cd0f0527fe32285d693fb18342e049fb8686119a4fcc6430bb127de17b89c293eb07f401249f3853a1a524f8c29d0d2527be2d085d693db1aa44f5c7f70fd527a631e894a93cf125434849e58a4e270c4b2846a8f3b1f843ce49e38ff21e624f0c29d092a1a5a4efc4330d1127762cd868893b701cc06e805493b306244ebc59b07cb18542e143e387c60f924eac2d3055d274e342860493a3123434849cf86320dd24e6c2e10d79272e06e82ca9393189c01246358c6a1b124e3c3430b81237e46f8758938b237c3c849c38a4e1b224e0c553137f195c36a49bd86d6175a4ddc3df074926e610f8030936f13642b3456b8a5615ac1f2c3e50d891d5e3f787568e6b1eec39a49b5890e25ca4d9c3430b8911fe1b5847e93630cfc22e47078e0e1f7a39cc7e70e7126be09a830a935b1b241f786c69357090c162472380520324391873b8fd21cea4d4c49d0d2d269e23583ed0d89269613585c6934706242e14749883e113a384c7090e9126862a483b309a1267e3188024933b190c36b499b8fde1fb24ccc4870d2d265e2438694932b121c348499389221a424c8c8ef0ea9263e3738690931b148c364498b8a3e11ea4c4c4310906150423d498784f6261c3af475d88661d724c3c70f130b1f6c3464983876a13423aec4f509951c36386875c8f1f1c143c749818eae1c16382897f8fba1a324bec9710d191c2e385879492f7095c4bcc79512ef1eec3ad49758fde1e3a4b9c29b0d2d25c63ed87f78ff21fda4b7c54b09011c0638080c892db1364356496b855a1da6387876892d30dac4a049678c3a1ae24b2c79d0fc21ff23bfc7d90efd1bee01487230df61d340e549418862121423e474f92821d5a380c73f0e021d3c0e54963891a2586378869092bf1cfc3e4874e92bb08d4169825292b7042c28d83cd07b618224a4c3cd12912566218848708f5255e2e285c307b218a401249558b8a170c1ec834692a710044a6495183ba182a4a7c63b0c152536111803092971b9436a4949879e1ada4a3c6870572132a4a2c1cd058d250e324893692831fbc3ee493f80ae113249ec04d0d1124ee18185550db924e621b8688926f1b8436a49358dc21b5a499c10b058924c61628135099524be06e84ca925b021c13e492b865e112a494c19b04f5249e043806308da113448bc9170f31249637086b89247185c30149218aa2153c018491f8e0a1d5c12a491d8b421a2248dc63d0dad246602e844c922f1c3c3c648f38e1e1e642354175800a05d44794915888210fc00649138a060092172c2e511d92446172890f85c60092486c2c912170924484c24b0019241e302860b040224161e780249207185c35e49018c7a181247fc6e10d6d23f61d6802491f71954329803091f31c8c38bc01d0df61c5a37ac6f5000923de2d383b50c1123d600288f3803a1bd43f3871491e31f6c477c7f90ebd23b63118621004923ae1d9854f099123a617b86c691cf0dac23c48e58bc222c20cec19d033e238e00280290df21fa439148e18e4600a246fc7070fe1237618e831b0c05236e0d185da91b305ec13848d78312171246ac8d111a60a3c0c4881e91a70a1413688d1851620da467c0fb0049) (q (ReplayFast.packedGroup 6 0xdfe3be8b4507ce16ac26b8b8d112622b445b88491142233426a82351642107c3fe87ff0f221e741bf87bc97271df459048f391e61f6a5c8c633171f166c30e86030d6e1ae44a48b8a971b166c30e86b70d7217041eb8b8b8216145a5c4c807170621925c3c1a90016056c4aa4b8592ca1b125c1c06309aa113226bc3e7168a1df426b8b83115a2284466842716421ff43ce8a3d0d22128440b4b8196420bdc143819b17012e0e2cd861d0b861adc35c81fd155d2e065298b4296ff0324034872d0e792df617b827c96f710041b94b7982d62dde3128b758b36170a5abc5990bad1c9e2e1859910dd135e1f3883710ea219c40f8b4516ae1c9c26b4b718c4a1702393c7fd0e0e2dc226bc77d16ea1e943ab85ab10e221a4222886b052a1b2417c82fb0d8a19ec34687db0fca278c3dc846b08da0c542e883ed09ae1c940b6872696af08d43be8b77105e209c21387bb16ad2dde11a877d16ea1eec213886896eb1f745b84b738b3217021f3c3e710d92dc64388b6f852a1a321f3cb4510ce21a443583e7106d2db63fe84db84761ef21f3c81f0efa2dac26d8235084e0f9c3dd87fb16d90f9e1f38b6d8d9221d21f3c5910b1e163421387fd0ff61e743d2846b096e12d406283e689b7134c43984db10e92da630b86b689b705cc4e187fd0eb21aec16682871525135e08f82f90d8a0fb438d87210e5e1d1426b84b70ace03045b444d7846a136c26b8715059e09645498033052601a25b5c2f710e92da6155813f05262a4a1bfc7b908d60dfc2b247778bde20b21bfc31507c21134225805d06fe0efc3bb4b6789521a425a6cb4d018d2d9637e873c96c7044c01d80e7018d1df635186a5115d0f9e2f883e68eef0ccc3bb877d0dea16541ae4b618e621c923c0c7bb0ff50f9e1f3835d000a1e025afc23512ea1d5c3dd82571526163c2c8806500ba0b3c37a871509ca2d76198844a918717944614b5b874a1bf43c34b598bde20925abc7dd168d2d5644588890a42221a5a9c81d0bde21625a8c741027d2d3e21084d50aca159c1f1871b0e8a04fc07380ef096e11343c887a6969b1cec4704b4b884e11b22b5c5670ad6139447c4b498e0e2d1e346881b851e0a2c40d48558d461a8442a4b45968a2d1c452852f11312d1e2918527112d2d1645c88a30a4222ba5a1c23b04f52d060e78606967f118c18c847c967b22d426c88aa9677154c2aa80309673077455e4b37872219b2238c08708e12cd6148828f10052cce45c84d9115d2cc61a285c6965f07745858604965b2c2c3014b2b8c161f0c0ef4b298266026a593c3ff06f52c96590884c964704bc06f4b2185ee1b22574c02b0abd284e2d4855b848a1a222abc55b005a155a49cc69f0d3621823fcc4350b4e1a223f0c5a30bad1ec63ec87b10fc21aa23f7c7e90a3611723f4c463021211723f3c24712711f4e27e87d28fc31aac169884109b220fa3ecc69d0d3e21523ebc1ef0c091f4600382470fa11efe0ae87be8fab05cc4ae47d3897e14043e180248fa301cc3e7c27104de07f40c747b18f62215434e86a88f930ed419247c38c0607d430547bf83e206323d8c85709b221523b9c5a3142500763b9801c800b1dcc00240298f6200a2394c7c90e511c6e3e4871a8e071f2438146ff8f921bfa393c7d90e4d1bf63ec86fc8e8f1f643a347318fb21cc2396c7d90e591c4e3ec87128b2f1fa42cb47858fd21e123a6c7e90e991d2e3f3874a8f7b1f843df47bb8fde1f423d2c7ef0f491dae3f7876a8f471fe43de47758ff21e8a3b7c7750edd1cde3ba87368f531eec3d4479f8f761e7a340c7d70d011f063ea86808f7f1f4c34047bd8f9e1a022cbc7bd0b2d1ca63e085968e4f1efc2cb471f8f86165a014c72900511c6e3938028803b1c7c00e47198e320072381c71b0039001638180048dff1bfc00246fd8dfa00123afc2910ebd28be34688b493ef1a8c4fb4a1b8b4a286a4a7c5a1129d23a635188e88f3307c4574475f810e1a343ed87f90ebe1e64140827d032e19fc51785dc963f042c28e8b1d80460bca1fbc66b07ee19ca58dc5ed10ed2c662d085de962f004c1cf4b15851224b23f6c7ed0d192c4e00980bc8eb31f843ac47df8fc21f7c3464b118b32061c2e147ed8fda1f72587c12f05892c3621388869617186430d8024961323b435c4b0783aa0b0a390c72100512c162ea827a960713b416c86ac9603083c106827a95ff0bfc57ec52d0d91017e02f82d904a92bee07a82548e3b00743d8871c95f314bc213846a95ef1a1c1624af589b22222579c66b07aa19c2578c233010e0a2413f8a4708e12bbe4cd879a95db1a6c35546f98df200124e9c9d305852bae02b82548ef31fa43bc4ae982ba064a573c01301692b962038351073d2b8e0b2816305852b863198adf86a2175a56ec69d09b21aa256dc96514792b661b285d68fdb1fbc3f686aa95af12a434b4ad58c9a1b72569c1d5058d2b460ee82c2959f0d8c23e4acd84860b0a565c3370b812b261b18478958f152c36e4ac5884e2222561c4190ce12b0630c8602957f0d042e04abd85960b0c07e8906939318a44e4477d8fce1df255dc23b05ee0aba55cc43309fe1aec5118ab78992080455ac0fd12920092184c131026a2562183c30900560c1a541c7f10f6e13b454186ac95670bfc29a86c895630dcc1f984010cd92abe28985110049) (ReplayFast.packedGroup 6 0x15b4159840b02ae004411381b2840b0814104820d03660acc06485f30e7a1c4c008471f841223e2188c7bb089e0c4438f46ff8d1a1f744ba873084a31a343ed87f70d9214ac29686c70fba1d5c061876b12ea05b411a86ff0ed625d40b8816d02e608d427282cf0f121c7447087bb0c6e082438f8311055a094422746ff8e4e1bfc211844b06221eea37fc6ff0dfa1cfc39280c904120aca39bc68d0fba1d5c06187db0fee25d436286c70a5a14ac17c87318e421c944708715059e0ca437e8727884a0174526432988460ca4225408d84fa2c045b0808c862b1d043a18721059e06c61f185648233207c143881f0362046411a87270a3e149c36183150e621db439b86bb059a0abc05f84cb0872219a393c81f02321c9c39887fd16411cc63ac8a93059a1cdc35d472785521ae41668a930eaa13763fb8b24823304640b98b210a3e149c18a861d0efa226a18ac63305521ae435b850505d607e43354119862a0bec08c431589ba147c2958527062913760b9886d0c3a05cc436816b17021c9a0d8c1b111d21ff43ac8a93059a1de20d8c8e9103e06c4293852b0a5a147c18ac7fd0eb2030c3fd876b02e205b411a84b10e620be443388e108720c5439b86b9059a137412a47318e62219c3bec73708720c52398c7fd0eb2030c3fd876b0ec608d425886b9059a0954157805d00c6032439e8731011a09f208cc17310da18743fd876b0ffa1d8c11a86b9059a0abc08c827c83630bdc40f86c50ffa1d643bc82cd03622a4a3bcc6bb0e6e1ae20d8c7fd0ec606c45a147378a0a23b2399c5a903a618122b1c41f08d90dfe0438802818708d4168806504a9030600282a901861a8c41988cd112a13fc06086b7119618742f788c081870014061837f119a232441888930ac6147c2938383870622822b4c25501d20aba2b1c83111920a544b8868c89bb1cec3a681cb056200d406443e78b320f921efc5990b850e0e2f485f3118a29b4441437f90ca0d7e27f8b688187001443980c310c90c5e1048722862b1aec35b8ab70995031601a8b7e81870aa4060c4ff0d6e1874060400f801e0aba060c4ff0d761adc10084331572030408380251292133c0228b228183080421984ff08c2119424e83d90692009418d8a96800b1df41f380051096212441d8841107e135421080c11086031411d80c2818b210441f852317221b12061c7fd0f221ef4225858b064e2dc2060c23b0a462c8426a84210ffa1fec3ff87910f7a1e943dc844b0b1e164425b84b50aca0cc406283df16b5029626e8b5c800b0014435400f8ede2002002c23507ce0dfc3be80051066233444a88af0842135400788cb052a1a343ee89750eae1eec225858b014a23040608a93059a259a060c32702d618742e340a582e62d7a007c89509aa10844198235014a23044f388190526018c06186f7018205ac3c687970a3e1e8c39b858b0d221244442800f014602042e2895508760c6424040c189aa108411a80c30dee05b40b8878d12ea1dd43d187b5096e12d42b280c1018a0c5c1dd88f4814b08d40b9856913ce2062002c3e706fe1df440f8005014a148c45685ef17190b3e27484e50e2d096e14a813d846a2e5a052c81f052a029434687db0fca1fdc3dc86c5027a17bc4538b91115904f636482f905f60aac5a740a5903e0a54449868d0fb61fdc3628b910bde2232002c77d000a224c45688c90a462c8426a84210ffa1e4437b89e7102d001611a84690efa00145c985230a5a14ac44488ab0e66229c4dd88e10e4a1c843bc877f13ce20341498063027a02942b486f702e21e343c987970f461e0c386825505a21c54348849110f6003c196840b070617ac18a835e814b018c14982350ac613a42728715059e05c412d87550eb61e8c3858735089e02941888332827b14b42918235084610944bd86f902da1cec11a829300c6095c34887550eb612443b4870b0e6a21ec22880a5065a04f438b80c9059e2aea4ddc2f917221b1a4bdc563088e13a4272878913762e3a3c4c16d02e228ca399c523046a05cc3c487330ad22e3a399c7890a46158c5c781730526018c5af873312f51e26291823517122e3c0b9829300c6095c3ad870b08a20cbc3c44b898ac6111c5c48b8f93ce20325c4c17313770a4c12b875b0e6a25ee0528789932621ea155c4d5084208d414980630dee1e343cb87750e1a12dc15582548ad30a4c061c06312f61bda002c7ff0f721fec3d287fd0f2208d41548b89112222ac21084d50a461ef437b84b7096a162c06080c501860e8c00288bd171e187435c86b70c12042c0f9821d0a2e077c1eb815d0b8d001618b85910df200143a18789027e15a41dd89ba97132e245ca8b8d971a229a5cfc423084a1bd25cac691092217c443d4b898ffa1e445c48b950842135437b8691092a2e344084b95971a22325c4c7fb046a2e243dd84210be21a44248887697131ff43c8867b0d2212545c4442f885e1bf21f3c3e706fe207c5ca85ef10d92e564ca887092e325c45904b478be621fa1f3cb95168e2e7c29183e711592e8621687ba968f2d1c5cfc3e711992e561f388b6968f2e545a34b9d881615925a3cb930ffa1c1c5a38870973717142e081ff03192e6650e841a972f0b3c0b88252972b26541bf43e78c3a0f9c26bcaaf0d6d0f9e318859b0d7207f40f985c70c0a182419e83fd142d))) (q (ReplayFast.packedGroup 6 0xb4457d41578d462c82008c4d3046a147c2938011105e208c4128439099602fc295852d0d460bdc363815716921db20abc2b3055e079410482cf11c10046008815710c90046293852b0a5a147c26986a3046a00444488887052a096c5b784390fba1f6c265876b11de02fc0a8c2f711d22d0c58082b303321bea01fc6a3164208d4296852b0a4e00fc417882310361a3417b88e90e4e1f743ed89750eae23bc0468b431602018c37b88e104ae0544211403f8a5614b425886a3046a00fc1498157112229bc12d82f711d21f743ed87570ed623bc128827d16862c04041819911c21cec3a680c91111055e25888710a5614b402d82f902ad00fe293852b0a5a1a8c11a8011112200ce14a82f711d21a343ee87db0eae23bc046827d16862c040008003006600fc0cd88e104ae1eec0b98596802312c443882f700211d3e35186c905f20bec43886a314de016c3f287b90361094611a82d11455055e03182930d4608d453787dd0eae094412b405b80c60a4c11a8a6f04b61f744ba875704ae05b402d40c18d461b2417c82fb04b61d3c5b787e50f72055a008c2950d460304008474f852a1a343a780c284b70a5412d488983960aca16ac2d50d56079c156483f84762df2002c005106d1fd6038810c8fc71b2417c82fb0d5a1aa42b281b105aa0f0447c47df84fa020423d47b18792106a002c00510e91ebe4cd8a648f5b139c57a4005800a21aa0f1c8a5055222d42f788b103c61eb438687f50f6218342f485f3116621f42cc89c68f5b0b4c45a85ef116222940f18a9302d617a42f988b310fa0d0c50341e39116137c53287f10e0e28ba002c1e30552001449c82f70e5a21a2077c1b10ace1c840778b508e97203402c874a8f5710c4231474b8a4606c42b288e10e2e1be41dd842d09691d0e08280bc8e5b13642918a6513d61b22391c70514c9078e0f18874881717cc4424207840e072a0f1c40b09620aa4002893903c620a417b828702e308d4169872d0fe21fac3ac87690fee095415786c70d9226b4074803502e20474391472d846a0b4c53286ab078e1d0c27980ed01ea0abc12a87590ed913ce27987030f5916e638282d30bde08d453286ab0fbe1db42dc80f50e53260412a45b9878e08d416984f30f561ebc3d68739003a04f40f38755056203240008003008217a439487a283c7102c2588235000a0b4c154893905ee1d2c41181e3050a1f8c36487fd0ff61d644cd876b14ca2c0c35582af055a13ac0f387190e5a1d1c2dc882f107e0a24401483f89421a522dcc29703ce20fc034825902a616e241fc001006a09642dcc5b902ed1f8e1428527104a206c4cb882e83c708d416985690fc61b243fe87fb0eb2266c3b58a9304aa299415782ad03c6054c01a84eb0e3a1c0c3a8873f107e03223f1c569046a0b4c296852b0fc61fc43f587590ed21fdc12a82af055a1b1c01a83168fc7149c412852b0a5a15a41698a650d5613ac38f868d132a20ba38fc2350fba1f6c3ab876b0fee2a4c15686c703d61c7a3a5c2a912720a1c380c5690e011cde39b8569846a0b4c2b44701896208d4169870109621cde11a82d314ca1aac27587430fc61cda380c7f10fd61d643b487f7152604f412a82af055a1b1c364816d006a082429687008e6f1b243fe87fb0eb21dac54982af055a1c540b687370e9620fe01381ca8ad32c0c3f887eb0eb21da42b4480d9606237c02f48018a5614b411a82d30fc61fc43f587590ed21fdc12a82af055a1b1c02c83168fc714ac296823505a6299435584eb0e861c5c38e88e10f8a1f8c36387fd0ff61d643b58737055d1f8e11a82d304120ab4309876d0eb21f523a1c2350e851e4e2758b9c8f07054c0f181ca8efb0d0c2e44779868611723b7c33d08b91cde11a813d04aa1c0c01a873f0191096e4c0825a8817001439b88b910660a1c2738a650fe21c1c3ac8791046a0b4c15489390d1a2a4c12a87d5119605ac03188c11032279c451841f1476102c3de4737800a0aa449c82f70e6e21aa0b8c23505a618dc10488b3055a16843b6876f0eb21fd454987d50d5605ac53388b0803708d43f887eb0eb21ef43b482af055a05640e5801b02e2032402e82588ea71ce438a4743827a079c4b587548e8320a411a82d3116a0a542f788b1145e1f743ed899b0ed61fdc35582ad0d8e18340e486330b36181239bc4e714ca1fac3fb86c90a5614b436382d3046a1da41568209055e1fc43ac879109621c4c38d88e10e7e03240328259089a054c211473180ca0962389c42512311c4629989a68e130fb423546ff852a08d416987dd13361d5c3b58a650d56096c54980c304aa0f1c0b6805d0e2a1ce43a580c903960ac20d8c52b03610016002883686531aec35c86311225016e39088e1059e016c2118a4c80b7018402d871506521be2361c5910b1e1be2002c86b000a21ca211c423084a1be22b5cadb1385102e2c583270b890c560b181de82331d843fd827d0d9202044c540c18d1a1f743ab813d01861f943dc87db0fee1a8c0b682510e6e0bec17c86c302ad0016060800502321a8c43a4119823221d2113c41f11450816249836b08f906ce197844e82af0c5409f856a802308d434687dd0eae095c031805d027a030c3f287b90fb61fdc3f187090ed61b1c364852d0a56081437f872111c21c443a087530e2a1cec167813f0192) (q (ReplayFast.packedGroup 6 0xa4c4294ba5821603fc1634ba387b20d225cec6a10a5e1b125cbc49f016d2e561e583b6972707c40ef4b9181fe03825c7c26f04e60a6c0c7446f8a4e15920bac331065605d21f5c46f07d611b211bc16f046e095a143c28712b92e362d086511571197632e858497130d5c5c1c4270a4211aa5c0c4f90d6d2dfe213852f08d92df6350852f0d912dc6213852108d92dbe2738a3a96c313242018602822f194c2a786dc822b045408b86c896bf1a7c3554b5d89be1a743564b5b8842137c2264b51834a17723d5c4890f5505de3a38176969f076c3054a4184460c2a299c1db06020b2a1aac53306aa11aa3cac32b0df91c3e37586908703018c20f879504aa1d543ad89e30e6a0e02385c421145214bc387412185fe09f409086c8810b0bfc042827c8d031a34520846e8b771f04340870b0e1a113c2dd8256969310cc2324b2b8a461a8436484b705ea02fc16249f58b1a291212dc28b04b51d964fa87648ee3108459542db8e061dc416d4b2b80c62032591c7a30fb52bf635182fb15f903de07b80f3146d2c86249847a95f714ec36c4af58d422c9256dc2fd16021b1a55cc1db0c092a5e4cd8a970d5111262248256956f18ec4de4a9792ea1eec2d8844a951304d409782c694cf163c2c886f494931254517c29f0d2928ae3e089f58f3e28b24f3c4a70d2102f605e80bb024e05224ddc7bb0f3628f24d3c06506620cac47a499f8f461faa4cbc3fb099d1c7e241871e93170b34139432186420fcc1bd48e386b20d6c471498185ce0ba4012497b8d721adc2e1810b13e925e62108b8292e30354267496b8c2a19a23cac41f00c61e54227494986320dea48fc4270f79149629284709233179441948e7923e1d8246fc2c503e60b2a45ac67d04a522ae2c882370f7905d60b7817491131684544487b85ae184435548298b2208dc3dd48018e2e2002406c2d309be09544bc844c900704ac04b480187d6048c470420b84fa082c13f435388520d4c23747df8d0a2caa3e2c33f018914c629886348f1718ec2ec478988fa0ffc4e7476d868a17023a7c421096d1d360aa81768e97107c2368a410d190c4638e83108e8b1fac3ba84b48e831c2c3e0473b8e7623820d9c41f00c606ca39dc6c30f451cde18f83f906e51cc637686908e5b128c34847238c5e267a38fc43108c11c0600e878a8dff16644de456990de29b4433452b8916239a211c1eb0d550a4e0cd8b42823b047441b42098d1a1f6c3fb815682db0c6c1e5834882b31084225411d800a21d2062c431090a1172002c00510d5006e0ac81ca800b207c00282d30d4608d406282f70e5a21942738a650fd61da43fb82af0d9226b4363811d046a1fac3b482ad04120abc3f8875900521c6c47087510e7e006c2128423019205b4398428791be2992062c00505a61a8c11a84450a56148c29682f705260a1c2b487370fe21fac3ac876904aa031415745b9886210cc5a242938d4608d4149880d0a462002295c6a305ee1cb436487fb133614aa2cbc34308c514ae143873686231f1430942f9883e11aa128c49111cd00462918b24800b21cc00886eb0009078e24e877882e32a641688a2281df0c442644011802205c4417828701dd04f630a85c081df22d441782d30d4608d412888ab167a148c3968a6505f60be43f887eb0fe61d643ba87f70f72257412a813d02da1d2c077417180221a8c2958829052a078c2588171111628bc3a082fb05f21bfa0b8c445052a1a8c258817105f616e2295c81b12fa004435182f70d9226b4296868d0d4615a416987dd1336299435584eb0e3d096e273872284a31a8c17b870082a31efc30440338b322922008c01110e2207c3fe870716dd00460088033116e20a445a81570a3e165c0a88b450a561d120a8c80f105222dc2588151091217cc12841518866147c45b84ff099602fc41482950d4608d444c85350a66096c5b787dd0fb61dac47781508b2f147c45a8597168a1cec3a2c5e911651cee45a852b94da14aa37dc5a90d11165e04f88b5086613fc26582d108ca17bc45883430a5717cc43e43838f4a12f2019c6a300662c8218bc12f00a90c4609784ce827f04fc38d874485a303ec022807c806700cc43842cf81f61192019c5270a3e00440198383106100ce40f8033052e1a343ee852300221a8c12d82f70d8e21a43b5851f0d4608d427f8a23017e0acc15782cd0d7a082428f84ff08661324511852b0a5a23843a681cb076a23b40a782ab81a60032128c51f0d460a542f482f704a22d1443d8a6d1151094611a843309fe0aac51184610eaa02fc07d876904a20aba155c43309fe1184511805701f6094412a403380660042128c2cd033323b435e40c1846a0662019c5270a5614b429186a3046a030401988268183149c28f823508660304418881711420a545b784890fb623bc17b87de818310cc28f84ff1446132405f85270d46030440d882510061a3424487dd08c211743b58abb00ee0f2c16680250c5a1af2060cb6f0fba1dac351823505ee0abc166890280230044435405b846a095415782ad00ba047418b4011802200fc40f80c110ca1a8c36482ab0e9e22ac27484e500b5030643280c110e100fe2918868802300fc008815682e7187435e405b80c60a4c35186c905f20bec11a8a6f04b61f744ba875704ae05cc0b6805b0e3a18d43c483108333) (ReplayFast.packedGroup 6 0x10fc5e84cd585ce18b435c472988ca015c3944cd39476112c2108896987b05ec61e4a038832280a668c689199f0914666c2470019255634282708f5705f44aa448989121eac03c846107ae2abc4c08ccb830a09d23d5c0790f5533260488480998f16642ec4cc58dc2325249ac64b1269330e23187e900f915d62ba857108b933061da86028a33018c426851910e532fe1b7800c929b100c09a894c997b19143238030997719c433481fb045d1d1e3a3871899730ed46304cb786e200c265ac9b308c132ce32986dc99631694657c5a3001932b64cd8adc99570fcc1b94ca98936141c2304c518a7a3142653c641194b08ac3364ca385c22734137807511d9328654c871b020e0f6401248fd91fa132a64fc433144623f626480d511f9326e341860b0f860c524bbc48712ed2c1e1718b0685230a444034c959442325464d4c9d893a2a4264dc6b90d6e14444c04c9782f609b264ac62b13012dee2ec8b7b0bb52cc60c185c6936710c464a889d0d0626cc3c541d983b200c222ac45505ce0ba459844558d0e09cc64b84550e461af264cc2c9025a038264bc68700f609ca598c683004a1c8c5984a5b84da296c1394bb18dde2ec24d9c431192a227421b8435001a1a0c0ad81a3104a17bc2f9889b136621e264ac431086e10d400686830bce17a42f08879104a226c649c17d1365324636389ad1449323e0708025025a0b8c0e882c2991b0afc62d4c8b8c7e1904018496d89621f644b64c8980da2fe23bbc777105617a445d47778bc21dda643c8bf0bde20c2642c1ed05b52e4616482c3025a2e42591c41f16461a32641c64506d21772640c6170c0d31fe28084fd004931f63438435086e09c40bd800c98f707f40c94c7983fe09ca63bc551006131d634183d907b611925dcc189134617141ec8bb898e711dc5944c7182160bc2637c8ed0c09197632d865c98db0ff421c84d112de1324617c0ff185d31ae0218096961f04d45874c698d0a176c3f082210351141e283850b0049319e27e84ce98cb2454631cc63119a1a744574c638d361a844564c618c12180c10e81de98bf17a440e4c5d8c06181c2d48c5b8436077a62ccbad0d6d315e084826e98ab0d0c3bc85c10b8a1fa41ed81ff00490c5e342868302660c5a629c3f9063e0eda628c3ad004a13ec06784ca989f196436e4c2f825630ba626c5830cca1602625c4df1515312606a82c8988f1784422440d812a00321adc13100a90cc62738527122e107c34d87fd0ff61ffc3c8879d13361ee451d8a3708d62a2c356846f066203cc1ad8611081906f64a481bd002931161f887b098870bdc11d82829883023c0064a618d36298261fc1ef045d30f60d181c29877123423c4c3983fa0b0a1f4c7f70eea1b2436284b5041e0fa45124c37847620d261ac99f0d5130ce09883049863007c28e4c2f8096037a3d6c7ad1116137c4524c2d85de134426480ff07ae1472615c10705e530a62a98c278ca61b52473c8e7125930961ce839f07a20d32605c0130389203611080308a3310844064005849a001228ac51500421462406c23510190b5634f82d4800b1b040024771846a1dc259fc435167d1db6313876c97cf1a7c6054ba98c8e2ea2298c6a10a612aee3518aba978316a45e04b198c9a2c6200dc1e700350c5610c831497930fe45f345bd8b7a2f225c9c15d1725200e0258802984701b402a478f8f1e112a610c3730352176a60fc2490d11307621886889837148c26c8564983325d451d426588ca09943444c17800e01f260ac4e70e0a2a2a609c4430d113046031828904a9303e1448a54981b01e414c827098170b4c3554c0989423002603c165035130160b286889807056c0d44c01853e1a5a5ffc29d0d2d2ff60b281aa97f705740c74bf9893e11825fbc1dd0c0925be21c896e97eb0a6424f8079162514961ad852497e708cc13f4b1584662c525f8c00900f92fbe53186c697db128434b4beb8a4e107c273846b15de2a2a2b6c3c7078215b25f4c15b031d2f9e18f8374948f149c4968a4708e12f96121868897c7001c06f4be18d92047e08f846c97bf13c43564bdd817e26aa5edc4b50d522f661d1860d0c050cce54b833297af10fc344470987de1c22388c9e30fee1c42497c441125d2f560c1827297a71ff43fd8791133627f42254bd1876a13225e7c0dd05911c061698254881b1c042064bcd81ba133a5e5c31d06912f2618e8ba2978f1eec3b0892c8f03109c3c08b7c927b013c49e476f886a1dba4fec32713fa1aa25e2c07908c125261cf894907412f0e18f8602959b0b845664bc183ba18225dcc27104da041c5dc4bbf848609b45dec2dd05be00925ddc2450b3e09c413685c30b8a041c1ec8bb9840200921f6c5270d8a11ac1f6835c976f076c16182230c092ed614d829d00292ece3d487fe8e3710c4243845c8d870f6c0858024885f10b421742418f4a1a8425a874f0d920fa408d803501d2083c38d872511c21cfc37e86c3018e09043dd4bb1975e143c55688ed169b0b8c35c40ed897a12d408d80ed16992ebe35d82e50d6d2eb647682e90d752eae20c84970afd2ea60d285d888131e4c2b28567081203c447c4ba794da25a409980968fbf091c2d08245001a090c3ef831f0bad265e2198997144527d611989f486430e84190839c85270a4c13d827d0336021c4094293913a)))) (q (q (ReplayFast.packedGroup 6 0x56c00649e586ae2792311c4390c4611ea6fbc009012d188e23c8bc90c4535062f58830985f18bc6fb4623899230bc26844c39226130c3118d4089b7136c3f84e238c6206042e349a5934a1af2710c06b0019257e4af80c89b6b210c2c688449a1700b46854c51987231442644c6d880231b265ccbd118620ed45e88db51971387e1d987c29c3b0c0c0068dc9888237226d9c59b1b3d2d3631e8615169935fe34f8db29693288c5a4812d01f52d362cd8cf70c0a2e4c2e3462d922618b45a64cc19242192c1808cc11afe092c2604d938766385c6c988ea9be30ecc6f84e1b8436320425f8b689c331b847034529885614a40ce4e179616367a70ac64b0061384e17a86da9b330a543ea44c189823662708c02d005e192418286da9c1f0c04706cb390019382e5a98d1d16bf34845af4e09899603ec2324e078c7a1b525b0c5a7076a2d82702c95d106d2a1634180dd150a2f3a6d3c01f1b4d380e2a586d48f9310fc3e44e0181220032646c6d3191a13425fcc07717f137fe0ea8bce9bfb08640b181aa9bf703740064df98866127c22e4df78a061ada5fcc43317f137d61d689109be7129414c8075028a2c4a6f8c7c3193d37be0ee81689bdb0404081826e95932b246674deb8cde1ec43034bc5893e2f126d0c6191b4137a65858dd69bcf09241644de584360b126f1c7670501378658586411681330659c84331982003430d8b0b076a31fc4b84ddf86ae11c26eec4eb0c1e2a2a6edc2330231373e30d8dce9bb321ec38a4dd78b52367c6eb80309973002c2d38cb89baf19046a14dd58b4e0ed43e14da1875a2f021adc24b1b420d6c0184dd38b4e0ed46cf8ab91b29315e62b80249ba303542684c49848631240124dbf882e36fa6e7c2dd045a07540c2820299832ce400685a71981373621c80dd049636844d082cb0a9a372e0ed8030967316a41248b389b93092c6d04c9f98fe327a6d2c5a7076a36921eec619075a105419f84fd07b9371e20a83dc9b8b260435e4dc3977a090c16282c301aa37023e4c5a70f9137060ea80249b7f18641d684f707b92f7e1d683dc85b30b645ef4bfb83e22fea6dec1251b7703e40a34db98832122c2bf4bab89ea2eaa6dbc073169105ce6db818b122605ca6dbc1fd0c3a166c0c18981075a31826dac4d101fe27226d3c43300f6369a6d9c2d3046a0ab26d8c8fd099a1a1c6d7c5f9059136b663f8a229a2b34544974dab8a9e309a5e7c24b179d36a64e6818b122527b64f686c69b4f31fc2324da586c60c926d1cd4508c50ea621f84cb099203541d480249b43037449788df058a134463f8c3902160f3428e4d2d8d0e0b2a55cc641157130e627b8d2c831b30e40c64d9f876618fc3014d9d85ae1ab26cdc45d08ca01e42564d9991be31fa618c0231861365e0fe82f29b2b10fc01880db09a1364e07f84d09b232ef4121807e9b1f07cc3044d8d8a9215340184d8b910620c42f888be921f1af419c890e947f219c4328a3f100d362620f8a26851f0a3c40f4d8787ea100c3374b61887e03bc5b08d4f006136163728aa49b070b043044a87950e1822540c685098e2a02568c24915a1360608380549ae709246b94d7f8aa2092c06e85331a2935f60d082249af7036c1654d7987fe100c2ef4cff8492169467f8d77834e00c248cc919118135d646388330bd622126b9c1dd059535c606d853d099933fe67f803095d300bc5744d6f8ffa2c926b6c7fd0ec620fa136c15f0d1101fe139826d053a01fa57dc6e715f535ae49c8d698d5a359e690884c9acb0ffc1ba404b809600326b1c85f10ae139c4284227844e22526b0c0251abf01dc6544b6187662d826aec8570a4e214a6adcca9054d3566432887310d62dbc4334d57913a28f440942078562081c1574d558bfe074c26680cf0049352634f8d489aa7352c0124d51854e1f3a6a7c603043a18226a6c7fb02ad352e32a81cf0c09036606c800c9a930b4c1584d4788fa3516021800c9a8716a40ec86049a8316a40e986089a7b033c06c8d3d004928d643a886710d633e451a4d3f899234ec2674d3d8e66003261bc233186d34ee09780fa9a7305b41a483d7099134de27a8a0a9a470c7418d843f0c1233dc46e82bf09a204d46914d358516210a699c1d50c1134c6124800c9a5f1a142d48d1e9a33090c68c4d1b887e00241da8d1a9a5b13ec0124d2b8212042c1394d2990a6021c4024d2784461b52692c05109a1348e20180309a430b4c41b4d1f80aa003268ec8c5119217a44184d1b89a203fc09680de9a332ef41394d17825a003422084ca9a2b00c41fd8bcd88822f32689ca99090e010c23e4a5d848e2972688c48108f212544014d0f87960c6c1a34d0d909e216c2f5881c9a1700bc1824d0986320dca683c29904dd3416468887081f7011407d4d0388820032178c02100460bc2680c47506e533fe0eb816899fb0c0467dc303006133e649c86a310bd33de111821b0c0933d609a812d099903ee07d80de93ab08d44ea4cf390a6107c4284ce999d2223264bc29b192d33c614d826c99df22fc46285e5106133b646688a10a4e22da675c5a50d1133a627388b099cf139c4354391872233961e8834699c726cc3bc4ce1833a09ea66fc025075a2cb266ec2430c0a18645858c49977a312266dc21f06153366095804b013922a646284df1151335e12582ca97a3) (q (ReplayFast.packedGroup 6 0x21bc6ba858d049a06f442c832909ba217a0decd750b1a0e04126886d037a21ca6bac5510a9e16342c58d74955319c4554866a9aeb00c44368d751b4928a651488189b6728f440c4da58dca192c36b4d938b3635d630a8cf6885310a41c08872926b386c49a43298dd60ca43484b178dd62742254c4a9152110a6426886510ce107c214499f8c1a19aa214c99f10d50d662148359148913a62528419162d019603284e9089934860598870848310841204c8f800e323a3c0c6a10f01156e119855a9943169c690448985321222629c6c3194127063268e030b4226744e086d50aaa314a6a4c6ef19aa2ab462c4d418c9a1b9c36a853b0b42151436b813518a726e42ef80310436182c67b83cf18a5338613e808b0112338202dc3ef00b50fa635083e886b703741ad4a358d8228d2647cc8f01c51cc624c87309947090c6514d378a9e364a697c6e11c21345e09a8d169a431a0c697498d8d422632244c431091131a60058c6895931a1c5644bf98a022fe268dc01f1bc1344e32a8e0e887f10fc6d24d11886e344a686c2351a91340e68d8bd093ab1a7c4ea4c97848a325a650c2011941322621b8c88984710dc6114c678866319a597c5a9165d34062cf8e2299f309346824cf387fe34023b6c5990ed932e63608cf8972b0c6c5ca46c384021b0a4cfc23509ce1a7c4cf8a64985f17844364c05918e17844604b678c2a36ca506c035040d244e2cd861d0b8228342e144c3865e218a059c0b307031bac5b484f9185e2d9c3758b690c2e1ae44898e3109f230bc0fc866b0c8219cc0fe86930d220a841cb81c10356130c2d48c0486531bac194862507021adc2ce891303fa07e42e483910ce530be2818505122623b435c8ad783f225ee33983f708350e06617862512f502ce1c08963016518de31b8690816702cc1c08ad719e61a3c21c8cb902bd33ce0598cf307021a442488afa99e702cc67981508c6f1b5436c8dab0c9618da679c3810872124423c83630166057e21c847b0b36185434485c3009a057c0064ad781660e0452b8afb15ad2eee372869295af0e040598a5702a1239e0c18bba8ab7018c14488e6870302cc2ad838115ae2314378872d13e6220c00b8ccd1a812b5e2ad80b30e5a054656b8150945f129c51743818166156c1c089e90de21cb44f98017199a34340cdc017199a35d417b886f10ca219c40388630336207a666c189053631865dd81c3838e070c11581aa93e7129c4f94c01894e3002496c5851b7613321c0c3810ab505462cd86150b82170c687815087031cb44338c370de21a4c3488285094e2134432880710c620dc69083808e5b1bc4396455b90e624b42ad80b315f7166c30a85c10b86343c0c5818318c12b5e2cd86150b82170c687818702fa3182515cd0f0b8128366878a039a9e2e4c30449d1853e1a4a4e2c4e710ce21d420f8bd313ed156e059892d0b3618542e085c3066e060c681859b0ab632e46668688925b27a449684dd9272215c6b1885310c235ac29384dd0fd524b64f480b3037b2194435893909ce38142cd86150cf6170419381bc8b0f0a7456b41bd938a35a20b0c29f15ad02ce0b089630b0e058445f88c51c8e1bc42518699016606f240ec4a30d2d20161a884070731161e0b086f113a205846f18d110b0e21646798805094e0a7c059881d0be2213a402c85310b62014496884f094606f2496c32f06ae17ac516881d0f360a6c4ba87491069161e437858710d91d9625184a710fe20441ab87651259161e0b08de3141a161c501829f0166389c43c4a03837a38a22c3cd110b0e390c059c6f10832280c2bf80b307420e7c18c8d368b0f163434f8285152206f45158e3e837b1bc420c85870afe041461c8147005a06f430d8672941b05846f18d110ac22bec2f18a0c95f7128c34f84a71c7e16341428afb145728ac17b8e3c95f70a1457d82f51c7b08ec5e3c41f0b1a2f1a688c6f10d22128c6884a2b844e2214451881906ae28aa6f1cde302c138de14488069bc71bc43494d119c82223a0b0c9e902c118de21c8491006204b40988de309a10586437886b10e638dc71e81611a22219427386369a2310e414e8d1109961244401847a9c9721b4724c5e5103d38f6435886f02c238f434b84911a213916273886482c321bc0b0886a8c47125460041619c8a1a5c26986371c7a391434b843908f230c46388bb50c462b241b18a0b07420f4c28e81091a5605845c74e459c8a21b2723c5e31105391671e84911c8524fe118867f127e09ba721c5e310c5390644685e310ed38f671e884c9c0b21d467c8837046a3814439463789622134432828510da163431b4e3f8bc62022702cd690fe21ef457ec41f10cd257e48b88828c6f21d467c887305ee30dc6b58d210fe21fac3ac87bd0fee1da42128afd0d8e0ab415788371c0a18dc3c180c312bd2816502886c9c6f21344378e3710d538f643a886510e621b4433833113ed38ee4378e3990c6178c4364e3790ca21cc43a893905ee219c4e1833110d938d61ed83d30ce538ce42288430bc620e24f2c6a3083e2792718c6eb19aa244c62c4381810e0e02717c5e3109d344621c84cb09922f246884e2d843e06aa6f1cbc90901156e2cf855a83370d5c20f819b1bc538ae0fb81f904e538a62f188789bc728b4043828d1bc61e82713c5f1104928ae11d8a2a9c4b) (ReplayFast.packedGroup 6 0x24fc71d40b3815202cc28f838110ea21cc65c886b164a1fec4cd8e451ad502a63a0806b092210e434b831704862ed414e86890b360c741b383630872090c34486fb001a0374054854d18e600c402a8269067510fe2cf8c1e86773794164431780d61d04248869706760a8431684390f3e1bec21f851f0a9215344b5800d062e33bc4358e4512bd25ae2d383b51b1a19045a7495f8d36373401882f503b61b246ac8bce887f10e4616847b087e380248cc6730cd2085c117474180d61d0419d8795940a21ba19dc87500d61e5424889730872188c37d89930dd621ac439869b0676147c2a4854d122e373412580dd00620bd410d82c90d920b343fd899b1c8a1ab248bc00d012e2b3a19dc33b001a24bc58f843908f60cec00680951b9a092c5428d8104362f3a442c22b03891e563ca8e3a8df7092437d483b92e6333424880168f2b01ac21c87950f3f04f44ee833712151e5603587418872166c09e86151a1e2ae45438d8d09a1103e33181c4873b20fc426431d873a0c74612439b830e172219dc43908f211ec18f880309a106560ff819485e70804179423f8e821bda035c06b10cd08f6225823f047a1e52194c6e514710c5e48c88c680d71a2c26d8329011e20ec035408f848616a40ee8d2319ba18fc01880db059236845de406b86521a2c26d82431aea315c0548ae90d16136c19482431c6235d40478c5700d6322c05480dd061600c468a88df058a0fd436181c3845e19b2035c0a90a3e0374341824300d62c3c09a8317059a2a0402b8bcd09a63652054c0dd0d062a144b584d0811f35d434183290d16136c1218dcf18ae03740478ae903b613441d68c48811f1a2c26d832904860cec7188d7518ae037414d86970b4e1a0c0478c8b061600c468a8dc31b920b142698a0b0d86103c28f8b27059a19b4432839b0386255405480571b110e6e341858b04d606ec02a839b0102107c2b1879b12be1e7c34d88c71182245c442495f918a257c45f43918d8a1a6c439408f8d16136c19482431c6235d462b80dd05361a5c6e78683005a01ac1c8808f095633c40e18bbf00ae10541ca82cd0c320eb45ef84d109a6147c6cacd8910c935d6194868b09b6090c6ba84410d11362620f8a370f1a1e444f187f110e636cc34d86ac9b03037418580311a2a0b143618d9e872303742208243005a01ac047826b179e2c3c1c8408f81ba110402a8b2906b501ae035808f00a935d634584db0652090c62b4d59859a298a691c64103b6337262bc9e500192afe5fd818f03fa2f3a4b5c3ad17790e4606e8441048623f46e484d1056a0eb462b40a980d602a402a433b8d16136c194824307220cea313c627157d0e463728a9113ca04f431e839112d52d9e00f818b12ad0cee34584db06520cc4121859b16ce04f430a8ab90b86060c0c5833b1b862ef40128d2306162c3c006844100de0d6a19dc3ad06760f5c689cbcd0019323614d8bb8951f090c5de8bbf04de062c03a80248663166c30e8da90b850ca643383310d16136c54783290c66166c30a8b670b862ae43018605006207c406d819b19be110412587c1161e04cc6c04bad8dca1b5a547c3310d16136c68987fd10d60ca44398a8f10ea166c5d68cfd0a9e194c70f83b30daa2544305891519192eb62998117175a00c2690c2a10d25344e19887910652356463bc3270279274637289d098c3154418186d897af0c0c5d64a43806214ce521824b01ba14ca5d6c0db1ae600ac2a88e1d16db0ed46ca4a438caa076c68985a713fb0ed430543318d16136c198862d8dd618b45d749f3876618fc4f28951001927161258b0f11be30ac02a4331906e21cc4338865138a21d4436886f066221aa2e7c6c90d8a0bd43198b3886631a6c1988a8f0a4e107c2e789f493cb169c5eb49c58d16136c41dcd850dca36ac63b89e8906b0ecc6e88e168f8300ac06d84cb09a20f3458f851d059204241ad819b876a0774006415182a220d4059819b0a7220ec57d419b816614e442d8859107638ba0a8c1510f8202cc29d85390de227cc0cd883b8de2128c20c8699176a25223e0c86f10ce1f0441d49bb8d3e1a8c466483b90ca02cc29d851f137621d20a8c0b30a7214f44228031107616340a88db4907702cc29d884b107a147c41d89bb883e235e35188d6933f139c4ba899b13fa2dba49fc18918c11e8e5d688fe89b7136c438413d8b3604f233ac60509bb2e4c2e144db90de213426d84dd0f4620dc71888650b1a21b42c5867510d6271443947a39aea02ca26dc86f109a137426d88648f3f25d44cd87bb148624fa26dc0b309b61e7c71888368f3f20dc28f87a30b0e1e7a46bcb6d02ad1e7e5b5879f114222dc46689e511051e7e34f886704761e7a3d1c8730d3e201c433841f047626ea26dc0b30a9e154437284db006236943258e1a89b702cc439854f0aa21b9426d8da50061136e4a68305042a267c3768afd09b51bb634f8ce70d51136e34f84da89bb21c40decd21037a137437641518f46054226ec86f049a163426e815182a221b226ec5390a7a1f0430a84dd00611f062c6886c8f47185426e46ed90de21340de87a30dda13e45b4479f883e1f043cf8d8910c51e8e69081bd0a7214f428f886510ce107c11a824d10e61a7c3e087a30f3e1fac6c48b5f0062183443184dd8de2106446b4429845619aa0decd210852))) (q (ReplayFast.packedGroup 6 0x247421980df15aa340c69b8a2e81bf19342d0891d060a154449087d31752037c49640f985221a3206fc019086600242d188fd0fc234fc267831908be037c66c8d9b054612b407c80b494532d7c5a9435f8dc20d7a21fc599067a10fc4848688930717b42f78820860b3274182494586ca0e6248ec433123a1bec299824b141600344908b6c925b153c2a8892c860b260c54086e50c862a444a286d50dae1544182821f14520d6a540c9830dca36ac3218c61154600c2531c31f0fc128be1b985d6945317742d18cf2942b190c4a54a0b8866153c32983b31be213442d38dfa93071b944c14a058b3631524facd0b022d279e2508bfe939705b426749c5893a25ca4dfc4a10541257e0b6895f0c0d1f263e48db70019260e6d58c9d0c7a27a42a8853b13062aa41158030930732744a9495f82da16f4305495390de251e43185eb103d25162a789be925b0dcc1a348fd837a0c7c1a348358ca2182a40cc08f020620642a8830315a9206608186e51b0a36ac01848178cb200341b287e0901b37b40a447c18602313a081c08f0b42040a3cfc2690d2d18b650d80308b0b1a6c53186c48ae72fec1644195835235e2081c195011e06e40818a1b0062036c09a8d728207023c0ca81b90c5a24545f2863b111218dc1a88cdf01aa040c29e854d0ae600341da86030c1a21d4432887310d62fac433410386b6040c0184573826604d44e241038ca2076c3058103076a0032266c2170426176210ec5730aee1a420fdc219043a17620dcc3ff0806175a0cac08f0b42065404781b90de2191420981bd0ce219a40fd8c390b0a15fc26684a71b790d2e451884b162a206218ec8951452228a0dcc195011e1bc431d88890c6e0c740dc8439069518de0ea861b0c090d2e34884a306e5065604785a10329097e0108b1c832b0d2c124862d011e097c17a863b03ba2cbc31b85d90c0a03540d1860d0c2a0b240ca82cd08721d9643a8873069e21ac29388668697097c316834b122a20d21a5c08f06960d6a31bc3b30c9e25422adc02f005a0c2a0e8c1d105910656124808f17ca156c0188cff032a2e322adcbe50f810d2e06d80b3001a11041a5435b868e26e44a985d886972f9426584d1163e0f341da851d001a0424125833b06b5097e3168dc9011e168412f86450bae0db4706425f811e097c124863b0695097e316825f011d10a618f800c84bf372412f8b0b001a035448a898287ef1694006425f84be2e3401843a986ca31a21a5c5d9034e058c6bd8030868f176c40685d6837b0ff41fc85d682d3176420085da811f01ac047853b13d105461ab89f4811f01ac4b1806b0e5a023a0a3c33b179e34c2081c24b1395023e035868b011e06f40a8408f811e190403586f1028e040c1a3808f02d2085410d8af30cd62ef46248bcf003e0d2a0b4c06b07522ef420b81688753090c4d582c301aa03745fd807e82d300bc1bc806b0de219c4334821102d10d3e34d86c913d62bb20b4c61916160d3c06a8cd716721f24006408f80d605a4047434b83fe36420b4c5390a7a00c2047c14700d60d1c0b4830b0166023c1a58d17001a36fc61c8bbd1bfd05a603586f1068e090c0818bb102d20ea412f863f00610ea65798dc2868f040c03586f10f3e34820e6c69b17dd05a611781ef03f20b0a081c06b0de228bc00b81030a7214f4018822b02d20a6c34c81c50ae60884338416980d61bc451781030a7214f4018822b002e051c0b48a41068e19c20b4c22b0a7a14e45d886f10d2215cc3388673101a05a40e08249033707fc0c9410380d61bc451780171762040c015822b03360a6c0e281c719b606840c28dc9001a06e661c83a88337040c115802b00d61bc45178017028e2ec40cd82f51482336c2148af3038207140ff82851872009406a88fd1b621074166855b0d21066e081806b0de228bc00b8bb10d22066c06a8b0b00d61bc432084288337066c0dc8c390d8625120dcc1cd1a5a132a0cdc22b0de210a4339821d02d215e44a382c682d300ac017821d101a0b2c16181c101aa365a081c06b0de228e403586f1145e005c5d88169061600c4209810309f630e411683f703ea07fc17981c117fa0b0a0b4c06b125a04a417a80db0de228bc0a38bb102d2186c61c8c510b0636c420e82cd0d260a142ad416980d624b4059806b0de228bc0a38bb10d221a4c1428637045a06e40db8c3918a224bc6b88d170d061a1c0cd81688c6f01ac059834b1b7e0bd406d86f10cd619cc2bc84cb1a2e355420e868705920b342adc55b112a228c31b884a8ab7156c43288670eca08cc71947658d3621bc3b28bc71c7d156e45088931092156c40b492d9762097a3cfc90500d5075e0058b9a828f01ac0eb853d0a72051c01843478ae61a420a3c6150b362ae2081c5851b7a051c265810315ed075e035879f068d073649781d7039a0ea400649058de2279a1a3c6f1027a18546878dd3142a0d1c20b857f094e24b23cfc06b176204f4059825f1a1e285467a47418b3607544e486088c6f156c40c43179a1e0c5c48285c08b8b08cc608431d987223f218bc5c503fe170212fc0b301b637246b9800c816700ac0168b6c80d701ac054854b0dca18da054c0a900d602cc18b825f06390e065298b24863b392c437425f8872166c30a8afb0d12170c248825f0d2d0c5e059806b12e6188c14d8491002e) (q (ReplayFast.packedGroup 6 0x21bc61883eb029e266c439886d0d3e1bb411d858d0f7618443078a3287d704b40988ca11a0610e462d860519a218345af88728787037c089825b087200c410c8bd715aa168417a8d0319a20f0c0cb89f887c3024c590439799ce35a212dc87104b60e5c4fa43dd8192054c158425b87ba166c02a8219072e21941f0886f10e621ac426825b0bd220dc40f861513450f861cb83dd0b36044c326867487bb2bcc02a8219072e044c06f8ad50c9a168401882f51a0630cc094886510ce107c44485d906e6065c1e1886b10e621b442684e70d3e08ec3af8a97100e1d8413d8285051e068c7108ae6878730dc4688986872f037c1cb86530766254448a8d3709a21a1406e89f2872f33f406f8a6a8433037c70c420b85160862101c7190e2a1bf4101808904150d7e47288b2860b16943e742ed8312172210cc2331645080e39086f501120faa089c0550226023c32c80df1295044e43886550226037c4338ac71b26086457941918bc22162089c05508d2080c089853309b5044e101805503220bb4432886f10e621ac08987dd12ea31dc5b741138b561a342f385e911a21a34142811310c50bb61018af2850f255c0c380248407037c10c419181be192c49b40df9242037c0c88da4838f16845d4419180aa023c2d085510a9e0d6a050c4e70fba1f6c3f2870712ea278c3dc8a83146e0be42b185650ace0f8405040df80aa152c0e381910a3e14cc26d886510ce107c435884d10e621bc11d825b0d3e20dc10187dd01be17343dd42038bc21a342f4891d050a044a0e3c87111120d442d08ba90a96147c0d080df051e1a320d0c05510c9064632a86e11269044e436881f045606240e3801301f1028608980a1027d052622f88ba81bf1f6c4f182f910cd034e2f7881e81732d1c41540958476291202ac0df00aa14ec3748baa80ab064463f863d0a022c2c3998dd501a6037c1ee8433012a06840068d3d048e01cc02a81310db902560c88c7f0c7a140458587331baa0524069830501be10cc50581a1001a21c405c8485012a11ea05cc6dd05ea04a461988d1017203e41e18807010e219a05cc49f00da02e20d0c0df0292064431e8c7f0a022c2c018841107661f4a0c8c43311d60524069863d150200c20a4c0d3060a037c1ee863d06be10cc015853304320684269850118fe2c2c0a487991baa346c0e782291bae1a142cd84c50cda003436e82f5072e0644039805501362fd458a419185da080c0b5828703210e5e242847908f60e146d14287872e127c0368c231626020414283c30d1a211c42e828711910f0e61b88f0872f21c404d80f900aa1f7402b87570e01068626380df0342034c10c834315e50866015802f15aa16841ad41a18a6600ac2198e0901a715442a78031043210cc0d080df178a152c1ee863d14260e5c19a800d048e01cc23083c301a6230a1e1cb0b004a08a459b43978866284c299854b01be11946db87c91a7e205c1e141a19242068410ccc7f097e346a0d0c0df07ba18f410c8a4317f218f406f83dd060a0864521835f19820bb41cb8335068615440a582a50fea2ba40068dd70c1a20bc550822b03420e4c0e2482f945220ba521cb0b004a08a433547999616354a369c6670422181210cc219098f0c1443842198aa2037c1cb83350f32052c1af8cc105da131c3698343060a18f452187f515d200342d482189487037c1cb834307ba2c2c0128d4b0b422bca50cc5e110dd1e666448bf91bd20032263c3dd0cce08a46eb8025001a2fe40a587f4872f0e5c63f84bf1a3624821cbc5510a9e00c4263830501be18f42198b1f0f32087c10a86710cd61854152845d072e0e2c58c8b148f33267409e8798898f15442a7803101be0f7418284c7161600946a585a10b361e665798870898f154406f83dd163a1b4c50c4219854a0bb458787dd13361d5c3808057021a131c3058d4f043218343cc8e0a8feb034c3fa4a19948615442a783050c7a10cc09e84651a7e01c41da800d03b228646be8b14963f37e406f4b1d8866199c1148dd716c20094006807108c9290e2a8854f14852c563bb8870961f21bc58785e110852c3e2f08a6f10212bee1c2866c95ef069400981c0945303e46438a290fb9230e5948054905f22f4461882e817302e45cb801305450e5e325822b038a1e641cb86d315411e660df879904492bce617886e95d319344908a1900192b3e3618c788e0330dc4688837109a1c044394aa38b321a22543c243098128666588a1887870c7c59343bf87860efc2b24a8586ca0c92514c99b1451037e18280df10e12a065e884c909960eb40678b0b1a7922ee44085ed117519d630a86748f6310cc2688dad0f62186c116866c941718f45058cfd0db9282e32983b312a2282a496c5e311610d662c983588ebb05b41a4860707a21d7248ec45f0bce17a42cd86151346208206fc0df11fb21bc2f388628fa723f4303475d842219b227ec22d030a071a05ac0190169117e2f085e710fd057e14c8bb881bf037c2a58ad508be340c27e875d169a115c0af44fd81be27042d084331a6e1ba42a58ad508be340c3268d390fa6140463f84fd1616106c30288fd83de19b23e9cb4915a91d7656a85a1086623ac265812d06b5117e32685a10a961f046f8893b0061037e21980df09ea14ec3ae88eb17a22b54096837313722c6206fc64d0b42) (ReplayFast.packedGroup 6 0x1ff43b1879d04d2310a131c5c902b60ca414d8a31147221ac28f8b2910e6201c43a886709ce1a6c0438865138a005c61e82630afe2c9442687fd04761d8c3ce828304d311c40cb8351081e1772131c5570866090c34485a313b600320adc4d30b92013c25586d102b62a44439886b00aa1a2c26c8a95114e17c4413415b89a61b4443984d30956056c1ce84d904c509962eb8661073d098e434843308ba098c2b985a30e1d098e219825d848a33aa0adc5c909a612ac368825d02b621cc435887509b2297424384a10d36201c40f886710d20a340438527086609845928d6d10990986121868919d632ba0adc4ab090e1274269804f02b6002c2d1843514220c64132415b8b422dec5f4815b03ee07fc5588a1084bb12ac24e8487009e0974347826304d609840fe87cf060a2fa40058b7a84c7168426984ab04ba1a3c02787d104d2098c229868884d309c44aa8687048a1194508831900190976255849d0b92013c349826904ba110437a8ba30b7a002c387c31914211bd637a80231c5625ea220c4ab093a121c2698465086a1102380c8730dfb136443446f592320f444bd8bcb099a08ba368c6eb18b112ae2e4808309a6015437287a309b5020e041804f10da207c444836b095515ce2d08cd0895717c4431446b9c8a21ca041c5c910d615cc2358819009e12ac2e48b45049a21cc403886d10ea219443388690b0e218c1978b6f0f1a1e443fb80828ae711ac40c804f095617245a2824d013e19d4439887510ce21a451f856b8f3a1ff404144ab84861bac5d782e10d7223b469580ff0ae511ae2e484ab08d6161c2b58a31050a21ac403857f109a21d4433823b11120d44523456b895611ac2c386750ad6201a33ac5c910d515ae2bf886710ea32e4293856a89572bf4432446b8b9212ac14e8a3110ea219c4358cb90afe149c4e187fd0f3a1b3c23544ab8b92013c255870f073a219c33a86cf86a2222233ac8650afe362c49c88750a4e270c4b282f88cb314bc17c45c98de228e42e4800b0b46284418f863b0bb206a40fd860a844f089c02a83c28b9b183457645c98de228e44b186910946110622088888a770b24161812d148111061b98cab005e14ea1e1c4410786221a2bfcb6b10990a065a18d290501013e027818307cd14ee3228cba885b1ff43ce8a3e809f013c2168319027910b62cc8b57085a02d2220c3c315890e1e43984df10c90bf65b58b42809f16640068247191a14ec0278691016a0bf424e84a3070d0bf6655837305fa06a40b443878b3200341238c8d009e02d434889f10a7612ac1c3813c85fb133450440b58b3202d2027c53b0b3200341238c8d16ce013c4e480250b820d041e882fd0c8a191c61040b5941e2d5a027c6f10dd6166400687e7048e1a2422085150a761b946328053009e012420e8c8d0afe02d40a5810d05be172205ac29d0b0e203405a45c989b62d142cc886510ea21cc5e98b248aff16640068247191a00ac0d4855f8b321e2a2acc02f045d14ee2cc800d087a29da216ca390cb6268a1cec6910de221aa17ec5d90cda13340d4427b8536325c13781e980e6003209dc5410afd025e46f8c2b0589020e3f887a70d36055c26c8427096e12d403ec69b15161ab41de80eb1909017e02f851f12b2020403e8d6b09a62a6402b839d1322157a03ec5590fe1017e34d84870862172402b846109a60862021c4870862010c230846307ae0d240048319167e025c09984788087121c218805f0a3e25dc4ac8043198601f418c80210691017e29d887300be1d643f8875b0f721d5447787f70eae21d416884870d2e0a1421888370d36376c17e869b10da21ec431886b0466048413d84090d59017e29d84870d2e0a1402b85cd05a2005c43a883710e6201c436886b0d3608cc11b825704aa017c0b581e904f6020c3db87b50f66266c3fb8a8b0d921b1430785b305ea18cc38c87bd027610bc434413b88621bec4d087b11b9a25ac006408390c614ec43987930ace1c5409d808305fa102213dc4310cb1020e24386970a7621cc34d828508621b243fe876304fa09ec0408083032e256423e8a670dea07041ff87bd045610b4018854d8a9a21a232cc4d309b21c6c4e588688b9b21d42e4ccb9164a1ff43ac88730abf30dc41b825505a621322a5c54b18d515663b1839c8aa323a442641d1849207422a7c48708621e244ac454b805a04cc4e789768a771bac4ca45338862118c6618043001225646b2847c8a3b22bc631891e89b71eb445688b709aa224a263ca670c250fae09983e0864b1a14343832487c3156402a855e8787108420f889686eb231445f825b8bc2232204ec0090139086659289eb1ad5068636786d1026d037630d87d70cd5015602a853b01ba381a08bc18b0b85037e0c3895681bb1ba402ac0df01ba015450a808e80ff34ac03f4113863e0dca06ec0dd10e10396314866c81bb037c12d80e50226039412d86530766268408b895101aa037415f800d161623da089cc6d1a162b1a072c0e50b360f0c06f811304b610e4018821917ae29ac6818131025a25bc265837519a2134c1f081a101f21f744ba899b100e21cc41b8d690cee1bda072c63d0432044c0188bd7078621bc0c8825b01be10e40898031043229ac0988bd71a060f0c4b7837507c2015407c812d09961f744cd84d1075a147408480e50342))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac43986fd039a1abc26388c11096231c3f8858d04661472368c60507fa1822345c683087610e41e7c6050c160f3c1db443d887a10ec006466f87ae118a111c8190a2a1bac11145c585920b0c096830a8447219440c851500fe088c2e2866f09a6206428a807f0ceb219c41b8927100d19be40c8b170a2917164328a4910d620dc434880712f21e5c38685c5059a185c35c4443888633aa111c51f1032145433786d50db2088c1818943006119be43a881910d21986291886a847f08cc11f407180e20032328c233181d184e0ee8de68be3164c5d04225886e10d40068683192507661b283350731069e01881a703b2194411245bd8b460dbc23c853f0ae711f412084788ad7170c2e0818b068a00922b4c07b0a1611820cac1950061063e0ff818e868f06e41a344c79146161445044af890211ec1b584ae898716645dc44ab972a04f2245c0cf099d11fe0cb8476882f186420b866888ef16843c5446f8b422cb2235c23b10a5110643784298bd2207a207c6e90a821b6a1fbc42118690f6635186a5077f21d4123c05510d1057e14c80130312057c473893f140e091c19b800c873b1b1410786c8866708b433943238d76143c58443058c0e241c337832308260eda0facd0b0dae100c36c415d87b2117203fc6eb00fd040e22e846107b2233a03fc2e10d76057403f805509fe040a0aec2e10d7629d412180071612007c0848b8e80ff0b8435c86bb07b629d41218b9103ea2abc012807f021205745c742fd84860b8464c8acc85671e943fb8b2a83cb0efc22541cb85662aec0f281ca85b706c409f8566853b2dfc2978b84850714245b4427b8c4a23fa132cbd9096903c614d80f084c7118c1eb8a9884bb122c23f424f8bae1a0c6648cb0848311dc0998346840b1a8412086c482c700541d0415b840a26f40498cbc81e72c9442a8e311971013e361810b0b4e013a033c6c30216169c2e3804f87ae0c6c6c78024806f10d419e84650d86171a00ec99b12ea1a742108b5d0d52112c0f680f3078a1c54381801d0e5e1dec3e3804f006e019c12784c70f7500de00180370665013e4ba842108960f141978612807f1724435803f009e147c50a8874809f00fc43a816300aa1b9402789c1112d013e027815b02c6097432186e515ba183433589e90b4226740dc84cd026a00c212ec6e500aa1fc43c888671326265454e886c82c7058c078829d100d058e01f815b10ea01543728643010e058c4348b710aca1e6c203899b0cd2183456e41638f6e1e743678470807f03c414d86c1010600fc33a81630b96147c293856882c71b0407881630cea0a6c3538083007e127434d8bb5053a0a140ad825d0d5a0b3414187fd0ec6168431d85d9032e098c2bf828084c7127434880f1176a0a6c2e4804f04ca090c0038073086e098c2318461171e0f5c00f851a84cb090c2d085d904ca0d94712827300f609ea141c6c90d8a2c9417a86330486168459c82698ff21f9c006425d8fe21fcc3ce87b9100e219c2378ae508e1058e33a80f105361b04041803f093a1a4434d8bb5053a0a142e4843114b229b41b58969174e104433085dd026634444dc855d150e097201fc15b01e20a6c3608083007e0e742e4828304d2286c2d2800b04861b045f284310b722dec0b182db005a0dcc2eb86330a760b342c242db82c6090c1858ae305960b7c0704283886e0a0a134c0f105361b04041800d086a0a0c01f4263957e297201fc0f105361b04041869b050a172401f843310d60976131825d1099098e0ad86a90c1a22242d0863b178615ca12ec6c10afe1a6c3f5899b0fee270c11d86c10afe1a6c4338487023100fe07882850b9221ac01f869b0d82168431d85d9164a065c3fe876305fa2132078c5c9177603c4435825d007e21d212ec26317761724078825d10d503c607888650b9221ac5dd887502b628c4439824d0d3609a43c689750f221fdc3da87f11506159454586ad078207b43f182da84d309a4433804f02b61a5c51880f110e61a6c24883f708a20c1402b87fb13361ab4166826f048a091c65f888887ef130c436430588961084592881910d109a6027815b01e209a42c3888906a2218c436886505f20cbc60c879a84f7222431d8b2f08522cb2134ca3101e22eec2e4887308d209344358875147e0c14434869b0f3a20646b740f18b9221ac34b8487177603c412ec8670a4e21d2078ca31177621cc43a815b177628c434b869317da121c43389a9002e0974126869b04f6159c2b283f70ff6266c35686a901e20f0413482a919090fde1268b25060a21a41cec433050509ee34d815b0f6a1ecc4cd87f7164a090c35682cd0ff209ea12ec697090e2fb45188bbb0b92093412e887510d621a44338b45060b109c43988070ad628f212ec6970b92013c182863b08661f441ce825d00190e7621984870016168c3f085d906320db46d3839d07c2277c1218d24873b00ac0d44305809e1f4434b8487135218ec53183f7037a28ba141c5a117c9098659988cc82b717240ad829b12e628c4130848709b6098e21c888906de15ca130c15b053628c443985c910d6056c4b9826109423912130c5c902b60a6c518886b04c60a0c130881909b50986269887309b221a4219892f04c10a0e2e4815b053628c4435846b14720a6c19489c5002e09a6403887510ce2134293808713ee) (q (ReplayFast.packedGroup 6 0xd0419b802f17260ff2409c90b0d110ea61d48cce83030604012480d867a1cca3fac43508c2117403b88ed121d1956218848712ee11f409986548fcf01b423047e3848609a40ee89070c250ff6302860907fa0eda10fc2c30a76171410f85d88f8300bc01583e10f811f862cc89a28fb31a0c21e85d70bb20dc46bb47d7810e2dfa21dc48d087630ec23e85431bed1f4e31d86048fa301bc68f47cf8f9e0cec26584cf07f600c23e7c0db1261108e16b842311691dc61688096806f09c401b8274877f148429383be8e4701a40008a0c806f1a1401b8cce88b7116c0c5caaf05ce062a22dc45508b61c8c03d82e908ca16fc19e87b088b71dc422d89a50a1b167c286477188aa119422dc3451b89062e2898aaf0e46062c22d82730d0a333c19e85c688b72abc0c585130e46116c2e38d010a191d7e26c8d9c8dcf059c3e446a597e2305c37e465598d637dc1a484628bd7041c163432f89c61c62113c98f1a821f3c426848d0932129c02a8227112e221c405832f107a0a243b880a911410cbe2468227094621e4373889d147217ac4124227844e195430a859b19ee059c4f4422790da123424c84a709461b9c197858d0d82089c35287d0865f1b0411380551102223c409832f0ebe1e6c3e8c9e90a3e11b23afc88f12ea334c3a484d30ebe316442246a58f361f3c42686c1091a1264113805504761eec35288688f9f1954181830100621b9c0b38c2682d32e1c0b447c999f61b623e3c4df003902f614c80bc808726d431180428f6f1ba455281670da914fe29f854300610d1e65e89b90bb902463db847d08f2024c04883468f6f1a0c46d843c8db714d45f045b582ce1b6a109c4110cd104ae663821318050386070812b000d0386025812b01c10a0e3778282889316d42244713946e112c38989a68f67284c0f446e389422fc2287c43904a114362ce81e880bf121c054862312e6110c02f4305860a217c3a280550fb10c1628688610dc60c12286c7b30c2e2e0442a430580aa185c31e8b690a1e2ab4286830506451ece3778cb88f63333c139445588aa060c068425d8a86024c12e406180c22932386c68d0fba266c277870d078a2a2a08ac52d022a159a00ec975003a2d6a065c0cb1a3d1dbe24d84610ede01b23cbc6df0dad030e068868880b7030c02d421992720862376c6a70dd911b6234846c8ebb19043ae46d388761e5a2b9c00b0ae5085e10b86d28dfb10f46a346af88661bf22dec2450d5d11be31d846e886f10ec2de408381e2020a071c64d1495034621a80e2801b034400640cb8196003206bc0d7001901b6036800c808f011c006405380a60032026c04d00190126024800c81c710dc0064045808a0032004c00901c5038600480e08133002404c4007800e03821c3c38710d11eb603b850b13f51eae45688b70a422282125c22504951e8e26f870a8f3321a421088648f2f2cec23c4793927a02623c7c077094202da236cd5708da289c04388088f17201c146881e8cab1b9c36c86d70caa059a3c4c7d90d511dee29788668ebf22a444746ed9ac61bb4432475b91ce01bc1374745937624e442f4743883e23cc346473392162772387c41f0e211c3620f878e85fb0cdc4a2407382122abc27f807303e20bf2050c7db01421fdc1ce46fd80ee14042304151884e054237bc02b0b891bd6529892889af288417182e509ad02460488cb086b704d41ad40bd80f202f2375ccbd0bb91b36208839e84a309444de46718bb206dc33846af85362362339c36f0fc1192e08381fd04d60baa318c8650dee201a28cc865100e20dc28c88688af310ec005800909220d8c23c847d0266245a2b9c59f0f55110e71b8836872f188c41d438b90e624e41cb8864860b07cc0fc83048153185c054422380620f84325894a844304d436b40a98dd61adc35c810b0d22088401281f90ce615e44bd849d071618c402a888901510886375810b0046143428883d31232088c51c82ea84270884109866a84a312441b58251080615ca0b2c16508851aae59c843c8c7f01d43a146318d6e2e2c35c406f80de003228ec631022d131e50e891887ef0e1467241678a8a059a1cac40307c1059e2a38030828f051c19d816712110dd600585a516f50a8e24c89608497127450241d78b361bec4ee8b9b04960cf4006416982d2176c5bd8d0903ad096e00580071c4a170a0dfc43d1545066e3a286a88163185458586170c8217dc31f863b0cb6197c2fa863d006204b41ba80b1117e23141ca83070c260b240d5819b049617940068831037e0a8c12d4395860e0e3e12182c8816302c431e887485470a7c34840b18c7a18ec30b8b0b0c2a17d4320863f00620dd40948135025a197c32d85f70c66183417a869b10de0c1c30982c903561a1c121824b09a2066c00680b10d2627b4269865d185e2cf2058c2a30d220a7c15084a7094202c428a810c853f0a7c0e08017071e0e5419242a38d360a8c15289ed0382134c057810c86eb04a409a865b0c6618343618cf50cba0b3417a83750a3a1aac63182f5098e136c1fb46ab85be0c1a28ecc63119a22b445b88bf118a148c366858d0ff614743dd823b0466217c16f88488a3b109c21088a1132a224a1bacc63059a0bd41ba86ab0fd61fdc36388c11196178446343f7839a230442588c7115e22542c6823307ed131e17a8309168a) (ReplayFast.packedGroup 6 0xfec1e741918322216a169c6ab17c9072e2d185a508190386070847c82b7124c0ad836b0ee611f42d28e0080771dac11d88e902ae0bdc41f8adb02420fbc046802900761d440e542b19c0211ea157c39d15060b6a07bc0f71909028634d80a08193333c343849f00f2032213bcb7f04ee2df2156cccf0eb502461b5849301210a5e36b86d519ee2cea0a9c6f10b36185409e866908262e5430140bb8d3a136456e86ad096a12dc0f683bd01d60c4204ec07917ea054c00982990286333c04e80ba852b1a0c2cf859d105509e64f1856301121fdc38786c9073a09e439d428983ba075406b80cd075600920cbc77b10321542078c9d100aa21a440385a10c9a071c2ec8289032e175c1a8822710d6219c14a80f1106d0a562908af085132cec50a4261890a0d0c11287e884b31b2436586791609081e0c58465068a0cf44c087b083d71ba43db8aa50c921b9a0f3c2250ef107262868464835b006c4bf4173801a00920a9c153181a05ec068415380f230340c28ca882770cd422e411b8c2a1f4a08bcb77022e147430e85c11406205c1e58d0f155e371208bc33102e503d60f98aac81930cd423140c18b36045a034c5a1156d017641d88c680b307541644041876a242a01cc357010e0a2447789e317e628b41a98ddf0a4a14a2013c9c90c52357a00dc13b10ea006c034899b0d3e0b4c3568757049a206c002805900b9006e4cd869f05a605ac3568757035a006c67c80c08037266c5f3869f05a61ab41e3801b03d61dac11a8703063a1cfc3dd804105f600e4013800107b901064cd869f05a61ab400d876b1afe27540a9804080d305ac43840418966009e00d899b17ce07ac34f82d30d5a0f1c38e87510e061cfc3b58235040e010406480270236098202ec0c10d3e08d400d899b05a61ab45f383c7063a1eec0f585610eae0954223803909e5016600d899b17ce07ac34f82d30d5a0f1c3ab8d99052a030418840398036266c5f381eb0d3e0b4c35683c703920cba00dc757046a0b4c12c899b0d3e2f9c35683c701ea006c2d583110eae0b4c549828b133605ac11a876b05aa04ec17b88ca80371d5c11a82d304b2266c34f86ad01ea2a4c00d8447007201a44cd869f05a61ab45f383c702761dac11a872b0e5e1ce4381887b03ce0b5446082b105f612cc064401b8eae08d4169825913361a7c35680f517ce0f1c549816b0f76006c14b8059117a299c6ec401b846a1d5c1698259152605ac126801b1a6a22f200dc99b0d3e0b4c35680f517ce0f1c3b5823510f620a4381871d0e7e1cbc3a88723040e137c4cd869f05b20b4c3568be70ed608d4223805d0f76032408d8d7f13aa0e2c00d41c993361a7c16986ad09c62f9c1e3876b046a0d6c0e442618f0635fa0e4c31d0f7504ee09d899b0d3e0b4c5f3860d03721ba43b582350f76162c31e86050392098470982ac84c308d4169869f0ed606e4374899b17ce18340b588710c7a1ab402a82610d4e0e1c26985450a8e350c5ca80d1069104ee4cd869f05a61ab426981b90dd201543b586a7046a0e1c43484270966219c15785410906262417a813b0b06103c20981271c2910be2c6889a87cb166c480435b896610bc0a98d0c837301544cd869f05a61a9c0dc88a50e021ab21a4ccf90e51098630381c914be0ab20dcc99b05a60aa44b6886a82d706e40b5899b17ce1dac0b7860d0d3e0b4c35684d304c10c760f587470e99098611386e5193a27a431e86d705ea04d46bf81c90c0e257c1fd871b044505be130816f13360b4c18e88af16ba225218ec26113361a9c113886082d705ac130c055037305bc43a416b82d621a20d9c1b906b505ae169869f02de06cc13082270eae1a9c11a87af09b6136424384a11132203c21382890f7625742c5816b07c909864cd89750d4e22bc1308499091a129c44a84df063906ce3ab899b0d2e0a145f3895d0c1a05ac5ba416f82de0a8c0d9416f90d605bc16982350b56266c34f86ad17ce0f1c581876b069105be4cd869f05a61ab45f383c716061dac11a816f06930c4417b82d482df266c16982a912da21a44cd8be70d3e0b4c35684d30c1a06cc3ab8235055210cc5b0816f04b2015c2328a9908c212741a4816d0eba34e401080231062319c077840317c6077c4af416f93362f9c34f82d30d5a134c0d9843310f60f1c58182a912da1dac11a816f0b661c7438187510e7e081c05f84cb0a3e0bdc46b8d7f00821e0c1c5c027019101a61448068836721e43608757133625d416986a7046a0934154838b10ca207437881b30d320a1412a87d500c6207c60088068367128c24684a710c6219c0d98806903b023c3ab899b05a60aa4436859917ce18345b985c302d6280c5498d0f050a207243cc99b0d4e0e1c532486189b6299242ec69708c20a1457547d38b421f4a3a6c5b30e99200e63f84c111be200c4ac48559bf60b2241dc5e91065037e63f850101bd19de7008d1e80cb25d44cd82d90cee0192418c0ef07c21322130cc6304c21ab4466448b922a042c083848b076a347a417c4f501b614f4511482b80da118a413c00b0b520ff2412c9151bf6133c6fa87ce8ef71dec362480598c620643a243278c2a166c193477b8ef621a21a0cb93005e2e52193c5c30b821efc1a0833707f90be651d83270aca201417c40cb881a032a40bc59b16ee187450185c1172a))) (q (ReplayFast.packedGroup 6 0x1cb4029405b87462f02029c07d00a61b94194805b132603c429080c7026a246a078c0530dca016c4c989e90c7a03a637281f50442088a063c6e5154a14841118395082232ea02dc05b10de01f40298329128d01f603e805300aa11143538a91018e12542218518818f1b945528c2916761f22041c5e510d901f6433807d00b621ba03ec86b0cea027c029805510d201f402984a910c501f65c487c70f35016e06384450106014c02a864d0b4201f402d85d8818f03c4029408388ea014a03ec0550a9e17640d48c071825016e0b28a9e80a71114435805310d22064426808f10ea1a9c40284e70106047410c8d691ace0bdc19887f10fd6073431187590ed2110c02d883680a721ac43a807d0ff6266c29184210f4a014c2d580ba80fb21ac210805309ce01f405acc77089500d601a80e9018d01f643a852308421a9c222880509ce1e343c887750fe22a2c30684b507461b1431984a280a721ac43a844500a603cc43488190afe1a9c402807d0d920cc42a884e7016a1fac3b487f10eb2213404780831ace047441b805b0c4638da079c07d10ea1a9c222880509ce1084291886d10c624ac3c689750f221dd43da87f1096e159c54586ad022207b41ce840880fb139c3fd899b016a01f443440b58d4e111440286ad011e20640418d6680fb1a9c222880509ce21d43fd899b0d5a2a2c0f687a50ffa1e442108523096a12dc1de80eb15360c42029c05302ad01ae03187c680a705bc435807d016a21d4222808f10d2148c353880509ce0814035883700a608fc07986c50d92090c31982f5027a18542cd80c1157a2cdc0ed822e847f11142164053888a21d404788690a461a5c02982af10cd014e07986c90b9e090c17a813d13ae277419b826700a60b12102c445011e161c193416f80fa02d4222808f02ae05bc4f0832682df1a9c0ab8a5700fa0a8443580b500d621d4222808f10d2148c402816f109a2c942bf886f04761ff4403881f0ec60a320b7c52309ce0aa4121816f0ff6266c5458b5d0ffa1e44210825108960f14642416f8b9e10f44ee415790da02d4437807d1c9102d603e886b10ea1a9c222880509ce055c2cc8083016a0cc44338219083e267c40c8bd30f3621a43628ae10cb102d62cc899306d61bfc05a85db0cb6096a0abc06910d60cc443a844509ce020c433886d0432107c40c8869040a1b3c32c407d80fa0d6c0b086cc80fb01a4435844502ae2064434835b00fa1a9c222880510da21bc2c686230842139c11f880682af0d6c43588750d4e1114402884d02de1fec0ab83970a4621a404785a10a1d0e5e592887482af0d6c43a844502de1fec198815686b711141ad808f010620da1adc83710d621d4434852302c21a9c222880509ce25cc248880706b6219a03ec16100d621ac43a86a7088a20142738807106e020c047839707860cc403e886680d716ac4358875088a139c366806b10d2108429186310f1a1e443ba87f101751b36126867590d6139c19886748d8307b418846ab8202053234cc0a910e508163cd879d12ea1ff451d844d06560812157c7fd055e1ffa2aac0d7058909463fd87a50ffa1e44270844d01d212da035c43900d6166412840af893a02ba23ac6e50c861a44325894b1852155423a83468c971b944ce454f8a9e1b7231fc59d14f109161228bd48a431b6436a83030c9214822f8c7dd0fb617c44778ce085f321f449688b2808310cc27f819901aa25c402082f883a3144455784ff1222323c0e8429586860a544e3462b8a222abc27f81d3104d187634184608bf710541d045e3835637f43208604817b004c14c863f017916ce1b486cc855f1e443ce82ae89831c6c2608a988b47166c30a85c30b8205f419e890b018506363df818c836729fc0d9899c8b070c94485454f805e00ac1f0454b82120ba413740b78286310405b428d851a24a2120c9bd14da25a432282408983152c2a743218efe1c92112c24303ba030a0f1c4c1074902be1a189a903c60c842338225015d158e544855c8ac3144455786b515ad156606884648a8f00bc32481c28a8b0a64665454183d21182294cc411a3d14861f080311a4e1b6228ec079053231f45e244f38b462a12271c5110c560cfc6e344c18f0a238201bc0790532062401b44b3923225ec2ac841a894f0dd406844a38b36180a057c0af00290dd60d183748917007c07281f712ad111e3418b3101a110be32585c6881f01dc08643ef8266287a1eec49f08cd0f1e2ce859f1c4103be5de833a81670f1c21980b3076a169c0778c7f03aa34cc1008a88815702ac0538462878f036c1e38a2309fe20bc4858dad00aa0f7437981d50dee07e4361843309a21a242fd866a87bb036c1e38a2309fe36b402a890b11be075437b82cd105e0bd42698875061221cc34d86ad0fd61fdc19886c8878f242c21981350266130407780db058a237c1d68d73091600921c5c40d1a3d0be621987ce855f1ee417c407d90d228f43ce886f10d60abc03e438789b221bc157883686b7109c0438b710f3a01f2157c233084e29c4157879b0b1a266c3d280ba855f109c3c087bb0f7a0bfc3cd87b50ff629c41574353885e227203ec7a70fe21ff425b84b502ae01f21a4cbb70b890cc643583bf10cd0cbe3ce8ddf0bc6204218ec6ed0d5102e64c180b885f72f041e6882685b7141c38f42d58c16) (q (ReplayFast.packedGroup 6 0x21a417a83ab06360ec467e80e705461fba01cc039106d039e43a88730d3a0aa424c84a1066205ac11c860d10d6181426c88370c66219c3af80e6825302a409442258dbe135a094c0d11026168402588730087010c41b409b81a201fc04d84a10cde092a03fc48704c5012e020886900fe21cc34e82430ff20bd40258683083a034421882250c260b345de82df0fc618cc4a68147005a04a418188750d8e1fec4cd87a504a20bec5e081bd07460f2c1e48255066212d426c803f06f60be424e839884ab12642c042518b9a21ca025c2430ff21bec5f28a7b0f66347c098804b028e09440ea82b5171d09461c7860718ea2ef20a3c8fb1481012e300838f177a0f341e5846480830154059830b0082086c1c78bbd075a319a020c4330df602cc02a82f50ab60c2c52081471446133c1da88130496168415184330df60104059805507c21304243804a828f015443a84330df60104439869b09a613d463f8dd51026051c2d082cd0d861ab45a087eb097e1fdc3648331090e256423c8e011792012e02582a11351031e17980c68497034425087e681cf148c21386a1173a1ffc3d484b5096e1ee414e85670aca039c5b183bb0ea505c62d48170847f1fc43ce8b7f10cd08e656e886a84471174371846484432abc09d421d972a1702103c465040e0d142df8dc4843318542cd89c7033f180c6228668811b16a45fb403b91c608e40cf4001935a08ec01d800101190726341818b068a0722102c0791a0d07d626b86b113a6075455741138c7a1b8408986d683cf006c6a641d78b4227fa0e8c51303a107065688d73025e03f400341bd977a0d142e3818304d615620b0c27304de09140c480d11ab504ee068813b02c106e6068813b02ad06ce115860d035f19ac2bb866c833f10ac3dd419d9b820ff20cbc23315b505de20c866882e7076c0ea828900620e9c1d88172817b127c05e851c82bf0624079815e81ff022c13e81230e95028e119869b0d1a1f6c47787f715b61f743ab899b0f76108c16c827f04fa028c405870d0d0220043a540a38d1a1f9439a87dd0eae08cc0318651149a028c0d780fe82e309246f7416f8b3218544e3416b8fe21fac3b187f70d920d2a0b2ccbd198d058e31d866c82c3034422e8461067e01c4012415781a215020aac01303822bdc0d1803100da02da0a9c0b316c2242c6fd82cb132e372a020c4d709fe0104485882482a316840d9404189fe01043598b60825719ec2c5899b0f4a09943c44119893e0a5208acd871a5d044e18183010062192430b894307f6181c15a86b882230f7c321812a81ff13c4277875712ea113c12b82550892055416b81770e3103ce1e38954802b0d0c24b841901be0e840c3801481bf0d0c24b84190a0e079c0b140bb80ea0f1c4ab40af8fca1ee43ed87f7022902162428ce28107061c3be404b8af2242c12586fb010638b42ad83090062322c11581db009631ec62981c10cda0e341c986fd08c5010e078824d00a61a9c43588650072127464e88750086219c21880af02c215e402f808509a61c04062846102e21bec37e80711b1a0e145858ca6815f014c43280390086219c2188c9d00090216126805310ca127411984310d4e32744d4828510ea1a6c150857900be242c37d808305ea156c18481190062266c0ed86ad059a012e42a833b0ac6012c23d408388621dc4230846310060f5c28d80ff1265010e078805310ca00e464e886f10ea21ac1df8043109a26a4142869b049a020c40f82a1010a173c0688004810b11a40298865193a21d424e886f0ff6266c2f2886d015e0a542698a8c810708cc1df869b02c2201c043835901061ff43b1879d010a2fcc51e852508560672041c05310ca058440383bf0d3618d41ce86c515fe1c84125886d0106266c5818ddd1bb1020e04387610f362fcc2ea8470808721d434d82a902d61fec5924039808603c443a869b10c621bc02988650072121c4338357066212844038ddf100e21bc12687a10f3a1d9c3fe86350d8a110c119812115e20d642e9819d08562912021c05310ca00e4243886701e20cc4250886310de21ac12680550dca21a434e8b8900861e6c43681b9109a1a4c2d182a080732a4401c404390de0154434815110cd00e601c881f10c621bc078886b10ea010c43485230106219c2138b890f36266c3d285e50175020e01c805310ca10c400240438072014c4328433000b03c44378875000a213440f805310ca09340eb80828073218c029886510de03c4435824d1522302443a880708861a6c119804310d210cc06f84d309d613b4260833110ce0d5c01c8ddf15e2291c3aa879d033e0bfc42e87fd05ae18d447c40df80a62194548804310d210cc4378e3901e6166c06f845c81e7014c432843301e221d4126833d01e60cc4399821881e70cf421988750e66017a021c05310ca03c454888750d363024403886b049a136429183870432219c0218431101a14ca078c2a3011d031e0ee8ad104be209a047c05310c901f60de811280a7031c353844500a6089c40288750b92023c434842109be01f44b0848d01e22f4c0cb863302a503c62cd807d80fa031c02986f1147217243ca40c780fa1114029822710ea1bc40788691091a031c434808f0b421a4c31d8889054203743388c39043a2f4465540f1920a014a063c837100e137c385886680fb) (ReplayFast.packedGroup 6 0x26c0ea85ff004a0ee419c858308ba1704269863d06a218cc43a842710e61a741c887fd0ff629842c2879d0f7a1e940f6886d08e612dc2c8808901d623d204dc5a7058e18244ad831b08b9024e05988f680ff135c3fa804f8d6a2b4c55740398042219a011c00b000a025c2d386fb0042008c083810900ee040416381530f26076c2ff804f08b2258401c404f8016001404b87f90042160c3f48401093212741bc80310c9a051a011c00b000a025c011831b0bfe2e942324023800a18f4010800b000a025c2d3802309421e4c24c86fb0c1202cc43487f9056e353c31988750aae2d1402786bd021a21cc09c8391025a1ffa027c457020a160c09b84010061008e37d800b000a025c2d386090166007c0108461155e141c0828023007300e4025c557026e322a01cc8fb03421a42011c86900420014040863d0c6621d4439869d053a219a010c005001610c437d8039004600840068096804310c424387e9003e00842d38335067a0c6c18c86551a9e11f423c86af00ee32a4369809308061572011c03908621bec002800b0046009403f804b009e025e48585fd1025013e21880390046009403f87f90b4e0ce41d582430b0617045f8836306de188c3ca404b808a1fe42d383ab1b05008e01c84310df6121c00581d50046117454c80b100831a14485831b1a65008e0058431090e00e402082e303aa008c02588df0d0a242c69988f7009e0c7c28d847d08f210ec05585710d29012e0058431090e00e402082e303aa008c37d82b9014e012a020c1d505860b1c342890b1a6623dc18f80e0807310c42438005001617dc62982c71616007c5d28102800b002c59c80d1008207540ed80970d0a242c0028487003200e401287e9066a0cf418c847d08f219540998623032a1e5201cc3db02b9006630188dd07561fa401240058082025c160890b0d0a002c59c80b303b6075406880050c0623741d583b1004a00c43f4849909421e4c5d68557026e04140808464800b010404b82c1056e242c342800b167202cc0ed80d1007200c4002831900321cc43cb81f511da155c23280c302021e4c09b4019812e242c00283190082076c01c803105821a140058b390166034404d846508ba126424e84a106f21e4c35580188137025c4858005063201040ed803900620b04342800b167202cc0ea80d10a0e0f6c04d8025093a128408283790f26006609b864b0aad001602081db007200c42fc860d012e0b0415b890b04861a140058b39016607540688325066a0ce401280a910e604ec2838457020a00143c98691026e1b942ab400581a230240d480190bbe1e3c09986dd000a20da09dc13b0282103a09dc8690f2604ec348896108c21b9408081478aae04da09dc49908b20cc4086813904721fcc096c7b9136e21aa061c4a10fe900e606180971216090c02081d500162ce4068812d06c20c641b68465155e00e4439412d808217e40058b3901661a641518bad10ea21a43068557080a08e420387f30f7204a660d886a818702a402085f9012e242c0058b39016621cc306868510d22cb408481010252030c4334129864a116434889610dca19942ab840481870d441ff83f30dba095443a8af915de08e204dc45d0fde0f6c1e68602812f002c59c804103aa03443fc80c313ba04a416280970136055c22e813b1796097c0058b390186168404b87f9049601040ea809b027613041bb80d108c2351403889dd08ba2f2c1e881290c0202cc0ed87310f2e155c0a68405026e00c204dc00b1672030c2d0849d01a2277471d4097801604a416282cd167203443fc8041016621a40ea84d302162abc283802510e61a7404d80971a3e01fc04083eb0dba21d411f86ac812f01040058b3903aa2abc09480d10ff2025a04dc00b167201040ea8aaf02520b14085802501a21fe4016809b012f1ecc04b409b81a2026c68f41298082002c59c80c30b42180406887f90166076c0ea800d008a035c012803100fe04b428383d707a6118c24e8128825b002c59c80c30b4203443fc804500820754006802500fe076c06b80310c0202cc30e8465093212741e8812986ee10145d685568167076c0ea80b3193e31fc01883fb132e344c16089e48083002c59c8041014e1a144fe890a814f1fe46fd82ca8083002c59c8041014e02c63fc80450595029e053804100162ce406886850486242c305831b08ba12845f882d10bd5029e020800b174a02c45858b3913a618145de89110d0a169c02280968083029c02080b187b60f3430340418016029c5d28040814f002c59c80d108c2119424e880d12bd010601286370016009459c80d10d0a166c583804100970a8c28d40418c3a119424e895e8017002c15f82bd0ff201040688dfb008a003409681471616181c02583b7172a0f34232404b8ab60fec4a5404180160afc37d8433057a1fe42d4812d028e0f3c16a89e90ab5002e020804b014e0774309800b104e02a412f400b814e184c172860d059a1bec21881dd0b52002c02082f501621d9467e865305aa27a2058c0a7008207742d4800b044e156c05883ce81cf077436182fa814f012c02080d102521fe42d382bb01ce121c18481470c160c6c18f83b10e361fa4231897708fa1a9467e855d0ae2029c34a40e7815204a43fc82bb0b4e039c30580b10c11039e09487f90576169c068804b0082)))) (q (q (ReplayFast.packedGroup 6 0x18f402485a10c6e00e4047824d00aa013c380804310e60064436802110d2002c03f80d1048228042eb87c119fa00c41b286dd01ae04cc01f890b1856347a01cc043003221b42f688630bc221bc03483310b42006443685ed10c601a4027886500aa1e64047870110e6006443680210c7a21a443380390c1a184407183a3096a1e9c3c888ab0e25023e02a804f0e02010c439801910da012415480210c7a21a441b82430bc221bc2d0808f0662219c213800b04d2219401c860d0c1e038c1d184b50f4e1ea43c887f301ee1ab201cc86710e632b43cd803880172544005808c811f1684044cab700ff17b4431405f988e210a027c04310d5012600c8043185e21bc2d0805510d61c04426887310da008431e88690bda175c431835100d20cc4433842717060254095879a8087014c31e80190dd2010c4ce886f0dd216d43bb822b1586117a021c1eb00861ba431e8d0b009221ba025c58f0b22080a024c0550b4229fc09a81671372086c58c8835063e0f3a021c00510e200646174041802612944a44023800a0a44438401d8fba172c11985f106a61eea00cc0190c7a1854020859b0c0601540f5804a8033013c00c809f0226008402081db0c7a185404680530086166c30183a300aa21a40118303056a0aec46a80310762204c20e80d109b61a343ee87a5096a1eac00e8b54804704f431e86150b36180c02a8b9507f632ca00cc0050c7a1854027808d0b3618dc0218023138e034425680190e65008e31e859b0c2a180c0278113008202340b981db00aa145401186dd06060ad415d8031029627741d883a7009204340ce402380aa166c31e86150045012e30a859b0095013e2cd863d0c2a180c02080550097170c1a0813c8087166c31e86150c06010414b805f009e3114025863d0c2a01042cd86030086015459d86dd00fe2e545a6407f8c7a1b7430a80410b36180c6858043927602340ed8031087a2cec021405f8c2a18f42cd82970dc2180c020805500be1b746c9807f0606023415f82b5057600c40a5843d183a0ec41fc83a7090214540ce8c6b021901fe31e805f0dba364c30a859b09ba010202fc6150c7a166c30180550aa612aa029c00510e1013e02a804f07920fc431f83b6809f124c336821103de08bc009839f07420d9c5ca404b842e19b2021c3b107f2380424040418c2a0f9201fc90b0aa900e656f8b8280430084434869d10e500b630281730c05008e30183fb0439008602a88730d3621d2002c039000a1b940a84005800a21340118021023a02a4439805310ca21d400280a910e6017c0164039815221cc0118042805b008c0108005109a0cc40f388368047008c0168039009e271402080a910e632740108331000a213434f803e808300e424e89c5009e00b4002884d08621e2c02d80a9008221d43a2857f0096279450981570f6631fc231861b1c5602243fe876300fe21ba044c005109a2c94474851f0c662bec4bb407f847624a440f404b800a15fc3a28875109a08ec3c5804b10d2148c4378b250dea207a02dcccf15920d8c1f78940807302a401c808900b628e403f4089932a016e02d899910ce001442688730d3e1b9443a802d00420cc4027801700fe333404487fd10c60cbc4374089800a2c9203fc87300420cc40168005109a1a7c027803f90ea00142bf878b007d016e016829b12a500fe1c0803e809f02a4439805313ce2192025c02110d500b6054802c8083327423a8952807f0014426823b052620fc1bf88668073089c00289e90dca18f40748c2904321b5c21884871676086c10a895f1bd61fa4585402d807e21ca011c08f0d3100860788698801718341d1819a800b02a44398053000a2192003c86509aa21aa002c00b000a18cc0108023083a10cc43480d115a235cc07e80bf0082001c11288ed10ea16e45e086a10ef60e8c1c187fa800f002c01180d1086600e4020802110e60cc4011843310d21a7400580d11ae62b4405f82cd038210740028633000e1b6443a83910ff6266c3d2825100b612f2003c00b004603445688d7301fa2c2c005802301a22b4416e8041004221cc198843310d21a746b980fd000e00b405f80e7086a1a1c20e8683178206f41d184bd0f4e1e74025849d0942114c34783730b7a09c45f485db08da219a025c00b004603446b9843317822b4407e8007005a2e54073879f08cd0106005802301a235cc2198ad101fa001c09280e703821264398858100722ef41ea83c9178100e66b98ad101fa031a011c0050df6008c01c80d7191500e6011800b0ff2169c16080390c120c6c0208ba5059d010601187f90582169c01c860906360eac1d186fb0126090c05f82a3044621a401080050c66134c28d822510ea2d1435084b917661b1201ccb0b000a008c0668c8a80471bec002800b012e1fe412180230bee17d416382010d8600e419c833d004a064c083894f0c82196c32f846103561a4c14f89be8073119422e81070dc5008e0058005012e1fe437d8023007201042318465009e1264250804a809f013c26b404186720104012404b893a024c43488730d3a008419885a70f261fe400286330016134c22b851b0756160c1a8840106f2193443a804b02721b143fe87ff0f3a1ee457c8567113100e637d800b000a025c049886900461fe412182310b4e0c340108bf109420a8c03f83310072) (q (ReplayFast.packedGroup 6 0x1c1c53785e1008900f628f852314da0d7a007c0950076007c00786a300d20642007c00f012a00ec0048283003e00f43fe8707106e21b44268a6f0bc20474022c807012221ba01ec51f1649003e04a803b02ae031419a848508c2007c0708009032602fc07d8045119e033c2d481d3033230dc2bf8c6f059a18cc42686a3001e23a201dc01f00761a8c426403b80120a0c055868d003e1f6c3fb805a805304ac126401f90ea007c14185b9055202541be800900a6044c35080d1029e107405589b30d1a1f743ed87a50fee278c388839d0d921b1436d8af91696238439280030df21dfc01e835d0ba21eea00fc87500a60024055897d013a00ec29180950052038448884850d4200244c686c505ea18cc0fa80a9003d00ee141886a805300a404e400380060c4c076402985060024055868d0fb61fdc12b86a10406083c4f187dd106e21b4433842715f2047c414871100521f2c31c858d007502a624f80eb08c2244403b8198813b055c30b86bd00aa244204cc97d16490256127805280e7169c1d5860280ab04940ca805182e6036c645401f8d42007c2308cb501a214bc2e7401f85a2007c08382e3182e088200fc1990c26007c110400980122604288805300a2072404a824e80a33314004898105c2014c04e828300a20384271814d02490146141800905c2014c02888750afe03e43ed87f7131a21aa028c2830012260431082e10a2202541748113024a046402880b3032a1194230812f07a201545f1812d194e02a202dc3311649002600480990192081403c810304e62fec64a805312061ac43e987768013240c0c58aaf013201cc0bf8ccf00b633140044073998a240c64a86b10c5607a40c581570a120264029809d0012065c039857f143222c412a88c084a325f412b414d8d1a15fc3ed87f70299080e5ce86c50a4622620cbc5a10481061621386a104ae14bc17a8bdd096d053612b8874813333144818aaf0316014c0c289030a12062c0ab8053013a01cc2bf868d0fb61fdc435898d10e900262848157032e2abc2898203029a062c0398099060e002409b42038b4e322c5968c6f0762073c018418580f2094405c417f84e605fc1398185015105860b0820284af26345be889884ab25f44c641c980f2095204ac98105c211543178345039210bc23240738c2e18ac64a86b5155e090c6e7809500e602a212ac33f07b9027604e805284a30b9c2a2409d8046048c244809d08b6093e03f886c82470a3c029411f8246047a126c33509e5080635b86bb040202cc55a8192849704943044051832a02cc097805082e703541248b2f02e5092609585a70c0508962d28a7c84270dc412441ff8d0a169c0b982c882fb1664112821d145602ca0b8c17d034605c20d0c48f0a7e10f40ff82b0826704cc0d08bc1042509261fa824e83df168432781ee844f089c301423f8c0618dc113c1250049089608981c103a206a2111c0cf032508762b98116843716644ff421580320dd43e18117030602ca109c183022e081e0998203829602ca0ffc48f086d07ee09280b283df04cc30141e781aa06520ebc4270d422e741ce86db07da1c2419041a982e6064a0c1c13902820092071c1ef0452171206fc7e10b320f7c07186430b82060c0d48b5701be13343368385173105e648580310c5a07ec0bc40c38b32191c0d2822b0bba19b406185c081cb08b407241d18b3e2a9a0e0c59d14d105e60b982ca825b15340968030823302cc69d819481d7127c4d840df8cae2d5c1f987e116ce151a00ac01501d6272408c4015802a037c314877c82cb137c210899b0f4a2f6a0aac9b902c901b62748369002610640ec822d02aa07fc0bc866d00da02dc65e41bd834a1baa0d5c14502821602025c67b0095028629380a080b7121402d402d811a00b2081c4550205027604e80bc8343007c3a0419d8962145a004c4b10011066e25883b6832f12c42ab4195899e21a20c9c4cb10d1036606c886882e737ec434416b855621a20b3c4bf10d105861d7886882bf1404434415d8a0a21a20adc4c510d1033e067886881ab035443440db81b621a20abc4ff10d1054e281886882a314f4434414b8a7221a20a3c53710d1050627d8868827713e4434413989ee21a209ac4f510d104ce1d98868825b1524434412b876a21a2092c3ad10d1045e48a8868822b10e44344113886621a2086c6a700422c0a085c6a700421ab2025c67d00950426145819680b7032402d41058122056a081c18b040d0276252809c82032d64027408588d2021207ec431094d03de2cd811681e3191410940eb893e1eb2074c6451401039e14c815e81c7190c66340e18a221f1206bc24903a1030630f80c0819b002c43a40c7990e01f2061c31907ed02ce2648868816313444344005800a0582055c0051a0902a60028d50814f0014257409b800a347204ac00514b5024e00282a6811f00141524089800a1bca03ec0051191015600284ac809f001444f4049800a2242021c005108d00fe002881480730e9425d401980fa175a005c0050032002c43840198c2e24943708b690032185c089863d00aa042c17581f903e6045463785a7142e320200cc6170dc2044c31e8cd50d7231644c086d7079a3172005c01910da286402180490016147c1988ad503ae33f2005c5a100aa006443688690016109c04488668017) (ReplayFast.packedGroup 6 0x289201ec06b0fb900e6029803d111a00e458d403d81560004010803d0072017c45f8ce91162210c43f868d0fba1f6c3f28975133601943fb88ef0f721ab4354800b05ae0c44460832d0ada02bc0d8845100c6042409f405f80fe00e6055886510da002c50c803d00be00e4010868d0fba01a40514039807a01a40008021116e233434687db19da00e4450405f90821a3400088490016212c050883d00d2017a01ec03d00a5014606a8b0b00a100f601e886c810f02942c0403d9432014c0058865007a021c03380b90c76071c11281a0810f021c41b886d004202ac34687dd01471f6c4cd887b05b221d404cc8670042278c47787f7083e1c3438786db0e2e04244704087800222fc043863b0b4200f425284190116004c27483a106ca0bbc560834c8117000406340738d1a1f1c3ee406784ba041465e87d8807b002c029803d00ce22340348b1a80cf21b401e806900e6022c03385ed1011019e2d0802100c602ac34687dd12ea266c3ab8b5b10f60b6411b81150d1208c452a85af00ce10945cf81750e2a13bc228408b800201a4043c5ed110501ce01e884300d217b441c404b828e026201ec05310ca000441b80ab007a22fc03988c0807b033401088370156020434687dd0fb6266c3ab88ef13c60b6443d803d0466194443385af164500f6010880b0e1a00f4025820a8103000443940739022226c20f808701450086000802080cf018c2dd405b8d42080a01cc41f0fee2bfc13c4035825602c2014c1130051007e56c890a803b1084586400180160002004c42112ea112c195844d00b61e943dd823b01ae1cf43c380350071001e26a852308421a843ee87db0fca02bc4ba87a50fee0fa43dc80cf089612d41ce8531061e078a000c05300ce02ac00f8001003a002403980670156000400e80090d4221944358007106e108429187270d1a08cc10487dd0fb602bc3dd808107d216542c98b6480cf014c00f89d90246000400e800900ce01ce44a88b908421a3426a87dd12ea02d2033c01f00020074004806710ca21ac003884d0842031417082430fba0acc3ed4067803e0aa407b401f800200740048067003e2dac43a8865084221ac4368523019216b446b406780a621d4055866100771a8434687db10ca21b443584210bc2135405783e8803f014c42688750486185c03389cd05c2000400e8009003e0a14091802311a609bc2a5817b033a38841e685a700e611bc2f186631816052200fc617139a134c1708001003a007c0458af2803f1a344be87dd10ce1e940c2400180a60024000801f01ee166c30b801d0156213408e81d112262ddc2e081170c4e061c19b828702d600ec28f820910e900060008052803f185c053861700a224443098117017e007c4d781db03fe33da00fc911058e075400f86bc817f185c0288911007602c40ea812b1219029e0a9812500aa2f0408b403b817e064c00fc15d0049000643a8af30012007401d80ab0d1a1f6c4f188ef0fee172c07088650afe029c2a88b25003e147c234811510d621342968000814f21ac3518859014e17b44298069109d038630b863b0b42180c092824900a22e34046823f1216244416289af02ba003a01dc03b15e5035e33f823c8077185c00e863b0b4207bc49182490c0a049466789811b8a05740b3815b007608fc0e981f1039e0c1c13980311c4235143558136819f13940f24081884225d404040c98842263426a8a50818b189434680f9050a02ac0918ca3151e0f5c17640a7883e149c4e1803d0d961d0c33c87091602096451240818f4a113401a874e80031f743ed87f711de20fc0008081013e029a05fc15303f5019e17086b880c322342f78822803b014c00e80c500ce01840648c0480c3352430b86ef1762166c4b386b7017e2aac0308aac8193007406280670d42352405586170dde0024432886d10de20dc210858d046617b43dd88630ec210645d8857f1252207c1998ca7155a14fc6dc40c58c2e18ec2d08605017f1bbc5b480f50645019e377813b022a051c100401d8dde185c6a4801d1762166c4b386b715562ab409d81f300c307f4368860900ce066a00ecd49015602fc3468bb110ea352400480ab0afe1f6c3fb8061135a031441b8b7d110e2274210801c818b1bbc09d8b68817f352405580090b9602fc2bf868d10ea018400fcc3701561f6c3fb88ef0aa226b4432801f10cd02fe2d0863b0c2e1bbc31b8aad0d7e105c48840a98202226a052cdbd0325027606d81510325026608a852a8117168412182e117ca022c21e81dd0a7502560a8803081172f94169843d0ab6077434540618d460c1202dc4210149011601e885308d61a8c090403d8a6a022c3a5403b91da089a00fc0ff16022892008c4e100c1003e08b81a88013014c004800f002209ec5398625155e07f43be401180120a0c007827b14e618942b040098506002443a801f109a0f6443580ab0d1a1f6c3fb8011003e2134004883701561a343ee8757046a003c0ab86250d7a0b345bc8252803f003c312801f10c6166c4e3401f803e179c4374033908a179c41c401f801e18940e080330eda05bc004891112161af455780d7162207dc0f881bf031a1bdc558855b068d003e0058875003e0024141800f00a6044c35085b901560262007c053003e025400482830076003c01e883710da213408e8af50ffa))) (q (q (ReplayFast.packedGroup 6 0x15bc245401580a623f40078007003e20dc0408015007a2192013c8810be620b200cc97500d62d6a00bc50b12ad003e029801f00521664003802d0066003c0a880db002e009c04e80b1026a018a00bc01f0832005c0a08183139203141168162802f027408b861502e20312007c019006632f40078027002e04d40a081830096272401780770061009e08b81131436017200bc00f002e32f40138031011e0034015c1a51109009e2cc84130296015c0c9876d01aa122c012400f997a166420c802700ca003a013c0e900e1003e006816f001e00c430a80c2801f320c0a581610346003a00cc0330b32009c00c802b02a2036c020805d013a02c4031c141062d017610e805c8083050c0a88419094a0bf40d58581121627240c1806302c500660138cbd0082012c017803100e200640a08183139201de114866b0afa19b2038c62d022d006665e8599006200cc02b80190b32272426681ae805f00cc017805c80cb122c0c1406383f2038a02ec59902d1015e2cc81930166035418b404b997a00cc10e804b0062069406186eb13921cdc0a081e68097104c0a5804b01ca060a025c17d032603544e440418832129417e859901d20102019c599022a27fc0198773008202740a0863b0c2a08fa020c59902aa05e2019c0330b3227fc08a814700962ea401880db013a02c40a081831a1e27241cd4033822a04d4241843f08b9009e3b68113026a126c013846107be1dbc03b81808053014c43a883710de001c00f803300ae00a4040886500821a3421487dd1336040c3ed86150266166c55c803102a2014410e81930306078404c404190ca10a430a813300821a343ee897510ce201c63b87488083106402040578c2a01442cd8147022a064c05884d3027205040c1812b047e0754485863306920b2c16682f5039a0a1c04d403380a600b6040802d106d00a60298007003e00cc01440358bd2179c4104033826a044c04e859b0c2a322c12488128053001c00f80150d1a20dc01480708037009c0e8876e800f014c43588750102001c00d85cb00661a32010c40b1065006e00f8007001a21d400380890036020434687dd003e166401a8021106e1a343ee899b021a1f6c43284e701320b5c08540218fba266c4ff8115175204b401880db0326134c545860d004100d64cd80ff106e139c02e401b90ea020400f800700ae1a343ed87f7006a1a343ed87f70fba20dc00d808680af007c3b68599050e057c0898056807b137c210868d007a293202bc9ff175204b41118030806713643f287b90fb61fdc29180d3021202bc0758a24801b046c3df83e6800f014c43a886b001a00cc43280810d1a007c2d58c15106e1f744cd84e702160b340f680650142219c3f287b90fba25d4003831100a204541e083c50c261594228851f00ae018c05888070256242c33b403380661a343ee899b106e017404084e701fd017605f801b10a100ce42080a5035a215a006c053001a0174006811d003e00cc34687db10d61fdc01ac089006a03442dc8106806b086431980d3019e147c29182f500a200d404b403398be216a006c875001a1a343ed87f70112007c2d181010c660862006c089003e020c019801f0112020c0068071812a029a006c01f011200b409e8083068a0cf448584310b3618540cf828703a2322c00680710715020e1a18485010a09844e480830efa00942fd81bb1c6902562f38094803f007c029402180d218ec2d0819e80130084004412180420592057c021015d047e010831c8233008456d410980420e72000c00118e1041e01085ce8207008416c409b8002026a080c001146903fe0108d6881f7000417840f78042324207ac021024103c601087ec81db00844d640eb804206c2070c021164903760108ab281af00841f140d380421b12067c0210d8d0226000808880fb000403e40bf8002224a053c0011189029600088b68147000446640958002220a046c001114101fe01086a880db000442f401f90da178400f886e807302943ed401f8016007a001c021131a148c21380031705007e066886d0002028c0538837007202040368089003e01fa016c68d00531f7400d884c803f008408980bf0d1a1f743ed801b0fee021c2d0863b003e00a43068b0b0fda057c0f380d5059a36ba014c0290c76168408980f1047e00b4046815f032601c41f58d1e810f00846ae8b2480db00e40898135019e027465e806d0b42025405a8b0b003300640f3406d8072044c09a809d197a01b424b8419010e052c01881a504562d44504808f038a0e242ba40cf807220dc6b380cf0c7615fc61b80d30a3e05440a5834f036600c2069c135022602cc0b68728819f01b424b84190afe021c28f815102960d3c018860d194d021e09a8113010d032630685a10c76031e30280dd0cd6084411740c58b4218ec302841902ee19b410b8c3e812b18ec0f78249171a023404a800e817f0904536836b12d2072c0de812c814f033434680010102028c3ee87db0fca266c3dc80a7011208e4306863b0cd2101c09440a78072029c21880b5890610dc31d8889038e089465b853f081a11ea02fc86300be219a053c5cb10ce029601089e30fee109c2978b9d0e221b6c1ce8a248007000c0eb40a381a621b2036c4970832044c009806d07420cfc6b0405f8042278c3fb842716fa2e7436d8355041e) (ReplayFast.packedGroup 6 0x5a004c01f000b002c002801d001201a41274009800603e43ed89e30029001600080cd000a00241274007800600042cd802b0c2a189c5658023004a024c0034011803200a44e4801a801b1a343ee899b12ea000400284df0f8e05645ae8c4b001a0f142db86c0801b10840084005801a0014009805100b2003200ac00310ea201c3eb88668007002c001400f802a003a003c2ad000d00ae0608006805314340034023977a001a00cc07b000d005e13780068027090c003400585ba001a001c081000e004c00082430006006404f8017008600a4002828f0d1a1f74011800c8053001c0018001048600640098017004f1664021861500610016003859916ce090c03c876d177a001200cc0070532062407980268027001c00080030026106400c800701ce18ec00386150b362ae406081c28033039c220400d83060032009c0070002000c00980e7051e00a400c40238f8e2192009c0070112039c12186150b36004c0288acb018e045c71085291915000e011808b004602e40018023005a00d41478777006600ac382807e806b008c3bb800700f2008c0018001048600d42838acf018900d60038079094a090c0e4861d177a34645fd821e805b000c011828f0d1a1f744cd8777005a00ac03f402d8002134c006c00704860032015c60d0189003602880130019000e01180b910ea02240118009051e000c3bb80c9001d000e147837d00020aa43bb85cb005a094434687dd0fb61f943d287f713c61ee402d8129041e035c435800310cd008e040824f004600ac5794023849e00d443a8007017a008c4368a19012221ac31d85a10a4600ec090879b0ff609dc4334035810200d400080070486373c02880130306003608b8195001a04940774035806a093a009c00700a2004a01ac87500130224003800100a2004c003800100a2090c08b8009071e0cec4d589af061602c409885ff0c0204ac2fc803f047d008e00380bd10c9004e0ee86130b522ef430c824a8013001c00082cd177a105400080510c32049402a86690162134c319851f0b090006005800700120a1401c828f004615fc43a8081002600d402184c30fc21f340c48ccf0c1a272418c80bb04ea05145ab82cd00020d3c28f865c806b002401c8013051e008c127802b800e37cc58580348027001c004808110ea0a3c01c8089002600ac1988037049e03843f087fb0c1a266c08f402b8026002414780230c76001c3398225199e388401580fb1a0d00ae015803d0cd100ae109841a8027001c004828f0102008c1428091017a004c198802b187a13f407081df0ff6266c08f860d0fa500fe3e880068073001c004828f13b22bca01bc0070012008c1478037017a093a004c00b001100b6218810480130024051806d003a172c34687db0fee23bc0164015800e18343f080df0dd20442004c009002a0072018c089098e12ca017c8770be6208a00ac04302360c542af4009801200bc00580cd0afe261400e85cb0fee23bc5be802d10a5002600a80b900820074005802f0b4203345d4857f13fe00c4087868d0fba1f6c4cd87f711de00e4076842109be312c01f886d0b620022020c01d002a02e40038431001618ec2d080b513fe11dc112867301122aa466781e9036e06d4138403d800e2c2c31d85a1175227fc11286730fbe00c421e806f019500e600e85cb112a00b4428402f802a02e400e863b048e168400a80cd060e00e4017868d0fb61fdc070851f042900e6003863b0b4204544f786731752089465b8ccf025a103406c847b026e347c0c980ad0af61aaa016c23b05ee046407a80f6802b002c00e80150d1a1f6c477857f00d211fc1404015800e00b420c8015007200741d4804100ce1294306857f0c2a0114019803d00fd01160038b0b00ea051430a860d060e00740d5814102a2052c2c48667034e063c4c580f08087001c2cc8b66808300b400e8039018900fe34687dd12ea112c432403d8fd621d43fb8b7d015100e60038039002a15fc016801d0b9601a40668b0b1be625f434685510fb623bc140820d01ee03740228886806b001c20c84a50532004c2748c3d0b660d9401a8e21016d00e60168419003a058c116863b0b42181418a8476802b00b400e801500720314003863b0b42106424b81d90c322c2c2b4847701d2066c64d4039800e125c08985691616031200ac01d002a00b201accbd194a00c200ac0070832125c0ec8ccf0c76089400a81e90a0e38ac56781628067137c030402d801600b2007c00f0d1900b6016802f90ea1a343ed87f706620382016c069003900a6003834300f2127c2cb846701a2111c3618244804f2ee4003400f8fba266c007401f93b2001a00ec86f000e2bcc2f489d9103d006e2b58006802f00d40134015800e125c0dc400f95ba01fc26f888a801b02741038030800f02ac005887500a6001c00b80150b96003c040800d0033027c0398864801b003403e8043007e01243d1804e801b1a3401c801d009e023441e880b110e137c5274007803e0054006801f002a05bc3b680170b32172c007800701fa0a1c285801b019a014c07c805f0fb5005e029801f000e00540078017106e1a343ee80810032219200bc5990862120c21b80290a8611ec093840d04da16641ef8017189900a610d862d037e086c3168cbd090610dc2188599008e013416d871f08f6)) (q (ReplayFast.packedGroup 1 0x1e00380090042000c59a8011001a002400e8005000e009a008c00b001200ba003c0050012001a005c00500120074001800100261db400880230126) (ReplayFast.packedGroup 0 0xa602040058005001200740018001166a001c12381eb001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h52 h53 h58 h59 h64 h91 h96 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u117 := (R (R (R Z4097 u32 32) u53 53) u96 96)
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1103 70),(R u71 Z2003 71),(R u117 Z2745 117)⟩,⟨⟨Z474,Z4107,Z474,Z474⟩,(R (R u27 Z1347 27) u59 59),(R Z2222 u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u70 Z670 70),Z1575,Z2362,Z3324⟩,⟨Z878,Z1803,Z2483,Z3651⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4036,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1155 71),(R u57 Z2070 57),(R u117 Z2787 117)⟩,⟨⟨Z528,Z4130,Z528,Z528⟩,(R (R Z1422 u91 91) u96 96),Z2265,(R u57 Z3117 57)⟩,⟨(R u7 Z704 7),(R u65 Z1681 65),Z2383,Z3382⟩,⟨Z925,(R Z1851 u116 116),(R u121 (R u117 Z2525 117) 121),Z3724⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4055,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1234 57),(R u121 Z2109 121),(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨Z590,Z4152,Z590,Z590⟩,Z1471,Z2306,Z3211⟩,⟨Z766,Z1731,Z2414,Z3469⟩,⟨(R Z1000 u116 116),(R u6 Z1921 6),(R (R Z2588 u116 116) u122 122),Z3771⟩⟩,⟨⟨⟨Z434,Z4089,Z434,Z434⟩,Z1300,(R Z2166 u122 122),(R u120 Z2893 120)⟩,⟨(R Z628 u69 69),Z1514,Z2336,(R u120 Z3292 120)⟩,⟨(R u65 Z828 65),Z1773,Z2435,Z3574⟩,⟨Z1057,(R u7 Z1965 7),(R u52 Z2649 52),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1126 7),Z2016,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u27 Z490 27),Z4114,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1378 27),Z2253,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u70 Z677 70),(R (R Z1583 u91 91) u96 96),Z2367,Z3335⟩,⟨Z886,Z1829,Z2487,Z3670⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4040,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u120 Z1193 120),(R u57 Z2078 57),(R u120 Z2792 120)⟩,⟨⟨Z562,Z4134,Z562,Z562⟩,Z1428,Z2269,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u71 Z720 71),Z1698,Z2389,Z3388⟩,⟨(R (R Z945 u67 67) u91 91),Z1883,(R u121 (R u117 Z2532 117) 121),Z3739⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4061,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1260 121),Z2135,(R u120 Z2840 120)⟩,⟨⟨(R Z602 u5 5),Z4165,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1479 u125 125),(R Z2323 u125 125),(R (R Z3234 u59 59) u64 64)⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1742 u66 66),Z2419,Z3512⟩,⟨Z1004,(R u70 Z1935 70),(R (R Z2593 u116 116) u122 122),Z3823⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4093 u32 32) u96 96),(R Z443 u2 2),(R Z443 u2 2)⟩,Z1307,Z2170,(R u120 (R Z2906 u116 116) 120)⟩,⟨(R u6 Z638 6),Z1526,Z2342,(R u120 Z3298 120)⟩,⟨Z840,Z1778,(R Z2459 u64 64),Z3589⟩,⟨(R u6 Z1074 6),(R u7 Z1974 7),(R u52 Z2656 52),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4025,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1139 71),(R u120 Z2043 120),Z2771⟩,⟨⟨Z504,Z4120,Z504,Z504⟩,(R u27 Z1385 27),Z2257,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨(R u7 Z688 7),(R u1 Z1650 1),Z2372,Z3351⟩,⟨(R Z895 u66 66),Z1836,(R u57 Z2497 57),Z3710⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4046,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1216,(R u121 Z2093 121),Z2797⟩,⟨⟨Z569,Z4140,Z569,Z569⟩,Z1453,Z2276,Z3198⟩,⟨(R u71 Z729 71),Z1710,Z2396,Z3425⟩,⟨(R u52 Z955 52),(R u117 Z1890 117),Z2547,Z3756⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4079,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1286,(R (R Z2143 u44 44) u58 58),(R u117 Z2845 117)⟩,⟨Z612,Z1487,(R Z2328 u125 125),Z3246⟩,⟨(R u1 Z795 1),Z1746,Z2424,Z3524⟩,⟨Z1035,(R u70 Z1944 70),Z2606,Z3835⟩⟩,⟨⟨⟨Z454,(R (R Z4099 u32 32) u96 96),Z454,Z454⟩,(R Z1319 u122 122),(R (R Z2195 u44 44) u59 59),(R u120 (R Z2910 u116 116) 120)⟩,⟨(R u6 Z647 6),(R Z1531 u96 96),Z2348,(R u120 Z3307 120)⟩,⟨Z856,Z1789,Z2464,Z3602⟩,⟨(R u70 Z1089 70),(R u71 Z1988 71),(R u52 Z2663 52),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4031,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1148 71),(R u120 Z2054 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4124,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1415,Z2261,(R (R Z3104 u116 116) u122 122)⟩,⟨(R u7 Z697 7),(R u65 Z1670 65),Z2378,Z3375⟩,⟨(R u27 Z900 27),(R Z1846 u116 116),(R u121 Z2516 121),Z3716⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4051,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1226 57),(R u121 Z2102 121),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z576,Z4146,Z576,Z576⟩,Z1460,Z2300,(R (R Z3206 u122 122) u125 125)⟩,⟨Z739,Z1724,Z2410,Z3441⟩,⟨Z988,Z1905,(R u52 Z2554 52),Z3762⟩⟩,⟨⟨⟨Z424,Z4083,Z424,Z424⟩,(R Z1294 u58 58),Z2158,Z2850⟩,⟨Z619,Z1500,Z2332,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u1 Z811 1),Z1760,Z2430,Z3566⟩,⟨(R u117 Z1043 117),(R u70 Z1950 70),(R (R Z2642 u116 116) u123 123),Z3854⟩⟩,⟨⟨⟨Z463,Z4103,Z463,Z463⟩,(R u27 Z1334 27),(R Z2217 u123 123),(R u57 Z2925 57)⟩,⟨(R u70 Z661 70),Z1549,Z2358,Z3319⟩,⟨Z872,(R Z1797 u67 67),Z2472,Z3633⟩,⟨(R u70 Z1097 70),(R u71 Z1997 71),(R u117 Z2736 117),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4015,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1105,(R u71 Z2004 71),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u27 Z477 27),Z4111,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R u27 Z1348 27) u59 59),Z2250,(R u121 Z2942 121)⟩,⟨(R u70 Z673 70),Z1576,Z2363,Z3327⟩,⟨Z880,(R Z1821 u44 44),Z2484,Z3656⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4037,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1156 71),(R u57 Z2072 57),(R u117 Z2788 117)⟩,⟨⟨(R Z551 u44 44),Z4131,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1423 u91 91) u96 96),Z2266,(R u57 Z3118 57)⟩,⟨(R u7 Z706 7),(R u65 Z1685 65),Z2385,Z3384⟩,⟨Z928,Z1852,(R u121 Z2528 121),Z3733⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4056,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1249 121),Z2112,(R u120 Z2837 120)⟩,⟨⟨Z596,Z4155,Z596,Z596⟩,(R Z1476 u125 125),Z2307,Z3231⟩,⟨Z772,Z1733,Z2415,Z3470⟩,⟨(R Z1001 u116 116),(R u6 Z1923 6),(R (R Z2589 u116 116) u122 122),Z3773⟩⟩,⟨⟨⟨Z437,(R (R Z4090 u32 32) u96 96),Z437,Z437⟩,Z1301,(R Z2167 u122 122),(R u120 Z2894 120)⟩,⟨(R Z631 u69 69),Z1516,Z2339,Z3293⟩,⟨(R u65 Z830 65),Z1774,Z2439,Z3575⟩,⟨(R u6 Z1063 6),(R u7 Z1967 7),(R u52 Z2650 52),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4022,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1127 7),Z2022,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u27 Z493 27),Z4115,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1379 27),Z2254,Z3052⟩,⟨(R u70 Z679 70),(R (R Z1585 u91 91) u96 96),Z2368,Z3337⟩,⟨Z889,Z1830,Z2488,Z3696⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4041,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u120 Z1196 120),(R u57 Z2080 57),(R u120 Z2793 120)⟩,⟨⟨Z563,Z4137,Z563,Z563⟩,Z1431,Z2271,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u71 Z723 71),Z1701,Z2390,Z3412⟩,⟨(R (R Z950 u67 67) u91 91),(R u117 Z1884 117),Z2541,Z3742⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4062,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1261 121),(R (R Z2138 u44 44) u58 58),(R u120 Z2841 120)⟩,⟨⟨Z607,Z4166,Z607,Z607⟩,(R Z1480 u125 125),(R Z2325 u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z790 u72 72) u96 96),(R Z1743 u66 66),Z2420,Z3517⟩,⟨(R (R Z1027 u5 5) u53 53),(R u70 Z1938 70),Z2594,Z3824⟩⟩,⟨⟨⟨Z450,(R (R Z4094 u32 32) u96 96),Z450,Z450⟩,Z1312,(R (R Z2191 u44 44) u59 59),(R u120 (R Z2907 u116 116) 120)⟩,⟨(R u6 Z641 6),(R Z1528 u96 96),Z2343,(R u120 Z3301 120)⟩,⟨Z845,Z1780,(R (R Z2460 u44 44) u64 64),Z3591⟩,⟨(R u6 Z1076 6),(R u7 Z1976 7),(R u52 Z2657 52),Z3873⟩⟩⟩,⟨⟨⟨⟨Z187,Z4026,Z187,Z187⟩,(R u71 Z1142 71),(R u120 Z2045 120),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z507,Z4121,Z507,Z507⟩,Z1389,Z2258,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨(R u7 Z691 7),(R u1 Z1653 1),Z2374,Z3353⟩,⟨(R Z896 u66 66),Z1838,(R u57 Z2502 57),Z3712⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4047,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u27 Z1220 27) 57),(R u121 Z2096 121),Z2806⟩,⟨⟨Z570,Z4141,Z570,Z570⟩,Z1454,Z2283,Z3199⟩,⟨(R u71 Z730 71),(R Z1716 u2 2),Z2399,Z3433⟩,⟨Z972,(R u117 Z1892 117),Z2548,Z3758⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4080,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1291 u58 58),Z2147,(R u117 Z2846 117)⟩,⟨Z613,Z1488,Z2329,Z3247⟩,⟨(R u1 Z798 1),Z1748,Z2425,Z3545⟩,⟨(R u117 Z1037 117),(R u70 Z1946 70),Z2607,Z3837⟩⟩,⟨⟨⟨Z457,(R (R Z4100 u32 32) u96 96),Z457,Z457⟩,(R Z1320 u122 122),(R Z2196 u59 59),(R u120 (R Z2911 u116 116) 120)⟩,⟨(R u6 Z650 6),(R Z1533 u96 96),Z2351,(R Z3313 u96 96)⟩,⟨Z860,(R Z1794 u67 67),Z2466,Z3613⟩,⟨(R u70 Z1091 70),(R u71 Z1991 71),(R u52 Z2667 52),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4032,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1150 71),(R Z2059 u72 72),(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4125,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1416,Z2262,(R u57 Z3106 57)⟩,⟨(R u7 Z700 7),(R u65 Z1673 65),Z2379,Z3376⟩,⟨(R u27 Z907 27),(R Z1848 u116 116),(R u121 (R u117 Z2519 117) 121),Z3718⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4052,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 (R u27 Z1229 27) 57),(R u121 Z2104 121),(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨Z577,Z4147,Z577,Z577⟩,Z1465,Z2301,(R (R Z3207 u122 122) u125 125)⟩,⟨Z746,Z1725,Z2411,Z3443⟩,⟨Z989,(R u6 Z1909 6),(R u52 Z2557 52),Z3763⟩⟩,⟨⟨⟨Z425,Z4084,Z425,Z425⟩,(R Z1295 u58 58),Z2161,(R u120 Z2887 120)⟩,⟨Z622,(R Z1502 u32 32),Z2333,(R Z3261 u125 125)⟩,⟨(R u65 Z821 65),Z1763,Z2431,Z3569⟩,⟨(R u117 Z1045 117),(R u70 Z1951 70),(R (R Z2644 u116 116) u123 123),Z3858⟩⟩,⟨⟨⟨Z466,Z4104,Z466,Z466⟩,(R (R u27 Z1344 27) u59 59),(R Z2219 u123 123),(R u57 Z2926 57)⟩,⟨(R u70 Z664 70),Z1550,Z2359,Z3320⟩,⟨Z873,(R Z1798 u67 67),Z2474,Z3641⟩,⟨(R u70 Z1099 70),(R u71 Z1999 71),(R u117 Z2738 117),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4018,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1120 7),Z2005,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u27 Z480 27),Z4112,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1375,Z2251,(R u121 Z2943 121)⟩,⟨(R u70 Z674 70),(R (R Z1581 u91 91) u96 96),Z2365,Z3331⟩,⟨Z882,Z1826,Z2485,Z3663⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4038,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1158,(R u57 Z2074 57),(R u120 Z2790 120)⟩,⟨⟨(R Z553 u44 44),Z4132,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1424 u91 91) u96 96),Z2267,(R u57 Z3124 57)⟩,⟨(R u71 Z714 71),Z1687,Z2387,Z3385⟩,⟨Z931,(R (R Z1875 u5 5) u53 53),(R u121 Z2529 121),Z3735⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4057,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1251 121),Z2117,(R u120 Z2838 120)⟩,⟨⟨Z599,Z4156,Z599,Z599⟩,(R Z1477 u125 125),Z2311,(R (R Z3232 u59 59) u64 64)⟩,⟨Z778,Z1736,Z2416,Z3472⟩,⟨(R Z1002 u116 116),(R u6 Z1924 6),(R (R Z2591 u116 116) u122 122),Z3816⟩⟩,⟨⟨⟨Z440,(R (R Z4091 u32 32) u96 96),Z440,Z440⟩,Z1303,(R Z2168 u122 122),(R u120 Z2899 120)⟩,⟨Z633,Z1517,Z2340,(R u120 Z3295 120)⟩,⟨(R u65 Z832 65),Z1775,(R (R Z2456 u44 44) u64 64),Z3578⟩,⟨(R u6 Z1065 6),(R u7 Z1968 7),(R u52 Z2651 52),Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4023,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1129 7),(R (R Z2034 u8 8) u56 56),Z2753⟩,⟨⟨(R Z496 u3 3),Z4116,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u27 Z1383 27),Z2255,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z682,Z1640,Z2369,Z3339⟩,⟨(R Z892 u66 66),Z1832,(R u57 Z2490 57),Z3707⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4042,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u120 Z1202 120),(R u57 Z2081 57),(R u120 Z2794 120)⟩,⟨⟨Z566,Z4138,Z566,Z566⟩,Z1450,Z2274,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u71 Z726 71),Z1704,Z2392,Z3415⟩,⟨Z951,(R u117 Z1886 117),(R u52 Z2544 52),Z3746⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z4077 u32 32) u96 96),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1269,(R (R Z2140 u44 44) u58 58),(R u117 Z2843 117)⟩,⟨⟨Z609,Z4167,Z609,Z609⟩,Z1481,(R Z2326 u125 125),(R Z3237 u59 59)⟩,⟨(R (R Z791 u72 72) u96 96),(R Z1744 u66 66),Z2421,Z3519⟩,⟨Z1032,(R u70 Z1940 70),(R u52 Z2597 52),Z3830⟩⟩,⟨⟨⟨Z451,(R (R Z4095 u32 32) u96 96),Z451,Z451⟩,(R Z1317 u122 122),(R (R Z2193 u44 44) u59 59),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u6 Z642 6),(R Z1529 u96 96),Z2345,Z3302⟩,⟨Z847,Z1784,(R (R Z2461 u44 44) u64 64),Z3593⟩,⟨(R u6 Z1077 6),(R u7 Z1977 7),(R u52 Z2661 52),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4029,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1144 71),(R u120 Z2049 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z513,Z4122,Z513,Z513⟩,Z1390,Z2259,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u7 Z694 7),(R u1 Z1656 1),Z2376,Z3372⟩,⟨(R Z897 u66 66),Z1840,(R u57 Z2503 57),Z3713⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4049,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1223 57),(R u121 Z2098 121),Z2823⟩,⟨⟨Z574,Z4144,Z574,Z574⟩,Z1456,Z2297,Z3200⟩,⟨(R u71 Z732 71),Z1721,Z2401,Z3437⟩,⟨Z978,(R u117 Z1895 117),Z2551,Z3759⟩⟩,⟨⟨⟨Z417,Z4081,Z417,Z417⟩,(R Z1292 u58 58),Z2150,(R u117 Z2847 117)⟩,⟨Z616,Z1490,Z2330,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z802 1),Z1751,Z2427,Z3563⟩,⟨(R u117 Z1039 117),(R u70 Z1947 70),Z2613,Z3840⟩⟩,⟨⟨⟨Z459,(R (R Z4101 u32 32) u96 96),Z459,Z459⟩,(R Z1321 u122 122),Z2201,(R u57 Z2923 57)⟩,⟨(R u6 Z651 6),Z1534,Z2356,Z3317⟩,⟨Z863,(R Z1795 u67 67),Z2467,Z3620⟩,⟨(R u70 Z1093 70),(R u71 Z1993 71),(R u117 Z2729 117),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4034,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1152 71),Z2064,(R u117 Z2784 117)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4126,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1417,Z2263,(R u57 Z3111 57)⟩,⟨(R u7 Z701 7),(R u65 Z1676 65),Z2381,Z3378⟩,⟨(R u27 Z913 27),(R Z1849 u116 116),(R u121 Z2522 121),Z3719⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4053,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 (R u27 Z1231 27) 57),(R u121 Z2106 121),(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨Z579,Z4150,Z579,Z579⟩,Z1466,Z2302,(R (R Z3209 u122 122) u125 125)⟩,⟨Z752,Z1727,Z2412,Z3445⟩,⟨Z994,(R u6 Z1915 6),Z2573,Z3767⟩⟩,⟨⟨⟨Z431,Z4087,Z431,Z431⟩,Z1296,(R Z2164 u122 122),(R u120 Z2888 120)⟩,⟨Z625,Z1512,Z2334,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z824 65),(R Z1769 u3 3),Z2432,Z3570⟩,⟨(R u117 Z1048 117),Z1952,(R (R Z2645 u116 116) u123 123),Z3859⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4105,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R u27 Z1345 27) u59 59),(R Z2220 u123 123),(R u57 Z2927 57)⟩,⟨(R u70 Z667 70),(R u27 Z1552 27),Z2360,Z3321⟩,⟨Z875,Z1799,Z2475,Z3642⟩,⟨(R u70 Z1100 70),(R u71 Z2000 71),(R u117 Z2739 117),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4019 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1124 7),Z2011,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u27 Z484 27),Z4113,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1377 27),Z2252,(R u121 Z2944 121)⟩,⟨(R u70 Z676 70),(R (R Z1582 u91 91) u96 96),Z2366,Z3333⟩,⟨Z884,Z1827,Z2486,Z3665⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4039,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u57 Z2076 57),(R u120 Z2791 120)⟩,⟨⟨Z556,Z4133,Z556,Z556⟩,(R (R Z1426 u91 91) u96 96),Z2268,Z3158⟩,⟨(R u71 Z717 71),Z1693,Z2388,Z3386⟩,⟨Z937,(R u117 Z1881 117),(R u121 (R u117 Z2531 117) 121),Z3737⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4060,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1252 121),Z2124,(R u120 Z2839 120)⟩,⟨⟨(R Z601 u5 5),Z4157,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1478 u125 125),Z2317,(R (R Z3233 u59 59) u64 64)⟩,⟨(R (R Z786 u72 72) u96 96),(R Z1741 u66 66),Z2418,Z3491⟩,⟨(R Z1003 u116 116),(R u6 Z1925 6),(R Z2592 u122 122),Z3817⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4092 u32 32) u96 96),(R Z442 u2 2),(R Z442 u2 2)⟩,Z1306,(R Z2169 u122 122),(R u120 Z2900 120)⟩,⟨(R u6 Z635 6),Z1525,Z2341,Z3296⟩,⟨(R u65 Z835 65),Z1777,(R (R Z2458 u44 44) u64 64),Z3579⟩,⟨(R u6 Z1067 6),(R u7 Z1971 7),(R u52 Z2655 52),Z3866⟩⟩⟩,⟨⟨⟨⟨Z161,Z4024,Z161,Z161⟩,(R u7 Z1130 7),(R u120 Z2040 120),Z2770⟩,⟨⟨Z501,Z4117,Z501,Z501⟩,(R u27 Z1384 27),Z2256,Z3097⟩,⟨Z686,(R u1 Z1647 1),Z2371,Z3341⟩,⟨(R Z894 u66 66),Z1834,(R u57 Z2496 57),Z3708⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4045,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1210 u72 72) u96 96),(R u57 Z2083 57),Z2796⟩,⟨⟨Z567,Z4139,Z567,Z567⟩,Z1451,Z2275,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u71 Z727 71),Z1707,Z2394,Z3417⟩,⟨Z954,Z1889,(R u52 Z2545 52),Z3749⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4078,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1275,(R (R Z2141 u44 44) u58 58),(R u117 Z2844 117)⟩,⟨Z610,Z1486,(R Z2327 u125 125),Z3245⟩,⟨Z792,(R Z1745 u66 66),Z2422,Z3522⟩,⟨(R u117 Z1034 117),(R u70 Z1941 70),(R u52 Z2600 52),Z3833⟩⟩,⟨⟨⟨Z453,(R (R Z4096 u32 32) u96 96),Z453,Z453⟩,(R Z1318 u122 122),(R (R Z2194 u44 44) u59 59),(R u120 Z2909 120)⟩,⟨(R u6 Z644 6),(R Z1530 u96 96),Z2346,(R u120 Z3304 120)⟩,⟨Z854,Z1786,Z2463,Z3596⟩,⟨(R u70 Z1086 70),(R u7 Z1978 7),(R u52 Z2662 52),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4030,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1146 71),(R u120 Z2051 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4123,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1391,Z2260,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨(R u7 Z695 7),(R u1 Z1659 1),Z2377,Z3373⟩,⟨Z898,Z1843,(R Z2511 u53 53),Z3715⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4050 u32 32) u96 96),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1225 57),(R u121 Z2100 121),Z2824⟩,⟨⟨Z575,Z4145,Z575,Z575⟩,Z1459,Z2299,(R (R Z3205 u122 122) u125 125)⟩,⟨Z735,Z1722,Z2409,Z3439⟩,⟨Z982,(R Z1900 u69 69),(R u52 Z2553 52),Z3760⟩⟩,⟨⟨⟨Z421,Z4082,Z421,Z421⟩,(R Z1293 u58 58),Z2154,Z2849⟩,⟨Z618,Z1499,Z2331,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u1 Z804 1),Z1754,Z2429,Z3564⟩,⟨Z1041,(R u70 Z1949 70),(R (R Z2641 u116 116) u123 123),Z3841⟩⟩,⟨⟨⟨Z460,Z4102,Z460,Z460⟩,(R u27 Z1328 27),Z2214,(R u57 Z2924 57)⟩,⟨(R u6 Z653 6),(R u27 Z1547 27),Z2357,Z3318⟩,⟨(R Z868 u2 2),(R Z1796 u67 67),Z2469,Z3632⟩,⟨(R u70 Z1095 70),(R u71 Z1994 71),(R u117 Z2730 117),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4035 u32 32) u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1153 71),(R u57 Z2067 57),(R u117 Z2786 117)⟩,⟨⟨Z527,Z4129,Z527,Z527⟩,Z1421,Z2264,(R u57 Z3112 57)⟩,⟨(R u7 Z703 7),(R u65 Z1679 65),Z2382,Z3380⟩,⟨(R u27 Z916 27),(R Z1850 u116 116),(R u121 Z2523 121),Z3722⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4054,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 (R u27 Z1232 27) 57),(R u121 Z2107 121),(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨Z580,Z4151,Z580,Z580⟩,Z1468,Z2304,(R Z3210 u122 122)⟩,⟨(R (R Z760 u8 8) u32 32),Z1730,Z2413,Z3446⟩,⟨(R Z999 u116 116),(R u6 Z1918 6),Z2586,Z3769⟩⟩,⟨⟨⟨Z433,Z4088,Z433,Z433⟩,Z1297,Z2165,(R u120 Z2889 120)⟩,⟨(R Z627 u69 69),Z1513,Z2335,Z3291⟩,⟨(R u65 Z826 65),(R Z1772 u3 3),Z2433,Z3572⟩,⟨(R Z1051 u69 69),(R u7 Z1962 7),(R Z2646 u123 123),Z3860⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4106,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R u27 Z1346 27) u59 59),(R Z2221 u123 123),(R u57 Z2928 57)⟩,⟨(R u70 Z668 70),(R u27 Z1553 27),Z2361,Z3323⟩,⟨Z876,Z1800,Z2482,Z3645⟩,⟨(R u70 Z1102 70),(R u71 Z2002 71),(R u117 Z2742 117),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
