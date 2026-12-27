import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 17314627602) (lf 136901614280873) (lf 130307766132901) (lf 3506535)) (node (lf 1946378261) (lf 4228358177) (lf 130307900350637) (lf 139650057355316)) (node (lf 15369347237) (lf 1679437) (lf 2089087) (lf 15369347237)) (node (lf 4228259887) (lf 1810635) (lf 3457321) (lf 4228259887))) (node (node (lf 1695919) (lf 104466222637210) (lf 130857454854310) (lf 3375481)) (node (lf 8117414157133615939732) (lf 6778560579) (lf 69826438291503) (lf 139651399532616)) (node (lf 1433767) (lf 15906480325) (lf 141304291885304) (lf 1433767)) (node (lf 3288719401) (lf 16980386013) (lf 3408193) (lf 3288719401))) (node (node (lf 1677910035) (lf 8389107757) (lf 1049465172316979368) (lf 3383707)) (node (lf 12819095703) (lf 12027736546106405347394) (lf 24831082546) (lf 136354877866086)) (node (lf 8560118009301034123400) (lf 14966972619) (lf 3383707) (lf 8560118009301034123400)) (node (lf 11363464594523139899412) (lf 15101321423) (lf 3342673) (lf 11363464594523139899412))) (node (node (lf 119309428007061) (lf 4228341807) (lf 130857723322570) (lf 125355600674856)) (node (lf 123156108132508) (lf 128107668906181) (lf 2072701) (lf 123156108132508)) (node (lf 3288703013) (lf 6241689621) (lf 3178773) (lf 3288703013)) (node (lf 3825639465) (lf 8302034753247350751392) (lf 3342687) (lf 3825639465)))) (node (node (node (lf 145140367032329) (lf 1531963) (lf 129757943210148) (lf 3309933)) (node (lf 6241394717) (lf 1441185969646010416) (lf 139104127590573) (lf 126456320278586)) (node (lf 125906229469349) (lf 6241787981) (lf 210015244501054) (lf 125906229469349)) (node (lf 4228243495) (lf 1826971) (lf 3457325) (lf 4228243495))) (node (node (lf 3422724115) (lf 1548349) (lf 136904835916005) (lf 3473785)) (node (lf 6375612447) (lf 11953940561512800755778) (lf 131407411994831) (lf 1835104)) (node (lf 1384489) (lf 5436465223) (lf 3162371) (lf 1384489)) (node (lf 11879694504) (lf 139103322218701) (lf 3391811) (lf 11879694504))) (node (node (lf 1253401) (lf 103916399665309) (lf 61030211084363) (lf 3506559)) (node (lf 1318945) (lf 15436726471) (lf 25233924152) (lf 136355146301546)) (node (lf 1342130966160048171) (lf 16040845519) (lf 3195149) (lf 1342130966160048171)) (node (lf 103366442524820) (lf 140202833862815) (lf 3473749) (lf 103366442524820))) (node (node (lf 7969822186296669536392) (lf 8523341855) (lf 1941613) (lf 136350717116456)) (node (lf 11409866916) (lf 7969930299079227113608) (lf 208915598639164) (lf 11409866916)) (node (lf 7315365933) (lf 6375923735) (lf 3277079) (lf 7315365933)) (node (lf 66524279119913) (lf 6913040483) (lf 3490145) (lf 66524279119913)))) (node (node (node (lf 147339658756124) (lf 11584834534455804051482) (lf 1892455) (lf 3309935)) (node (lf 10805813403) (lf 1441184869865881632) (lf 1135037413930401964) (lf 138550948364346)) (node (lf 56628003282983) (lf 7315628109) (lf 140754603065566) (lf 56628003282983)) (node (lf 16040468655) (lf 6510321741) (lf 3424565) (lf 16040468655))) (node (node (lf 3556941843) (lf 33539064504365) (lf 136904835915945) (lf 3219847)) (node (lf 6375596055) (lf 15302492357) (lf 140203773452495) (lf 126459138850916)) (node (lf 128104447402121) (lf 6375989319) (lf 3227907) (lf 128104447402121)) (node (lf 3959840787) (lf 6510338127) (lf 3227973) (lf 3959840787))) (node (node (lf 84122774184073) (lf 139100905971885) (lf 13355938164705535475754) (lf 123155503644696)) (node (lf 6509830173) (lf 1477220814650114056) (lf 141303956185273) (lf 2064508)) (node (lf 12550791339) (lf 1513254010252525640) (lf 3326221) (lf 12550791339)) (node (lf 12416508055) (lf 1843297) (lf 3408215) (lf 12416508055))) (node (node (lf 1270031589472165906) (lf 12819325087) (lf 68726792478797) (lf 109963242962996)) (node (lf 55528894308389) (lf 8560262142083443753096) (lf 141304224653501) (lf 55528894308389)) (node (lf 11879686309) (lf 136904298930377) (lf 3244315) (lf 11879686309)) (node (lf 8120639513) (lf 7181459523) (lf 3424613) (lf 8120639513)))) (node (node (node (lf 13691617436) (lf 105016045559963) (lf 1612349146650951718) (lf 3424627)) (node (lf 12684894365) (lf 11880144576919061954627) (lf 61030076833839) (lf 128656283091016)) (node (lf 15503532199) (lf 15906480331) (lf 141304359002361) (lf 15503532199)) (node (lf 12819226791) (lf 8389369933) (lf 3359035) (lf 12819226791))) (node (node (lf 99516339658901) (lf 68723570860061) (lf 128108474212521) (lf 3441021)) (node (lf 12819112095) (lf 5302198343) (lf 1076488969238724782) (lf 138553766936676)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 3449251) (lf 6789194545579406164104)) (node (lf 29140480991253) (lf 69825498701855) (lf 3162443) (lf 29140480991253))) (node (node (lf 101715631349911) (lf 1135011022429913244) (lf 131407546245323) (lf 139648178307096)) (node (lf 123705863954589) (lf 128107132035271) (lf 140754200363192) (lf 139654889193596)) (node (lf 1053944579064430763) (lf 123709085556937) (lf 3260687) (lf 1053944579064430763)) (node (lf 12349390998) (lf 1585320401457348640) (lf 3277149) (lf 12349390998))) (node (node (lf 12550660251) (lf 17114325167) (lf 13429720636300764741676) (lf 128654940913716)) (node (lf 11611218085) (lf 13893214411) (lf 140754468831420) (lf 11611218085)) (node (lf 15906349229) (lf 136354476007624) (lf 3277089) (lf 15906349229)) (node (lf 12416524441) (lf 1603340847750594596) (lf 3359079) (lf 12416524441))))) (node (node (node (node (lf 40134926082057) (lf 136901614280857) (lf 128108474179749) (lf 3391851)) (node (lf 6241361947) (lf 4228325409) (lf 139104127639757) (lf 109963645616186)) (node (lf 15369412773) (lf 5167996997) (lf 69826438225983) (lf 15369412773)) (node (lf 7449485359) (lf 1810587) (lf 3195179) (lf 7449485359))) (node (node (lf 13825851550) (lf 855787295844155546) (lf 127558852591782) (lf 3408249)) (node (lf 1302559) (lf 5167980613) (lf 13503516619794991923246) (lf 125359358771296)) (node (lf 15503581351) (lf 15906611405) (lf 141304291885280) (lf 15503581351)) (node (lf 3288703017) (lf 15101304989) (lf 3440961) (lf 3288703017))) (node (node (lf 1252017190694215698) (lf 8389107741) (lf 1117020816129196200) (lf 3408255)) (node (lf 14966579351) (lf 127007486189767) (lf 2039929) (lf 138553901154406)) (node (lf 1400875) (lf 16040714443) (lf 3211529) (lf 1400875)) (node (lf 11363464596172608667668) (lf 17114603743) (lf 3375445) (lf 11363464596172608667668))) (node (node (lf 119309428072601) (lf 4228341791) (lf 130857723322538) (lf 126455112319016)) (node (lf 1368229) (lf 128106595131529) (lf 68726792364093) (lf 1368229)) (node (lf 7315267629) (lf 22817767492) (lf 3277077) (lf 7315267629)) (node (lf 3825639449) (lf 9445746397716005191840) (lf 3375457) (lf 3825639449)))) (node (node (node (lf 110512261243017) (lf 34638576115755) (lf 127558718357668) (lf 3342701)) (node (lf 4093878293) (lf 1441185969646010400) (lf 1135037413930598604) (lf 128655343566906)) (node (lf 125906229502117) (lf 7315529805) (lf 1720444884026638398) (lf 125906229502117)) (node (lf 7449468967) (lf 1663131) (lf 3244337) (lf 7449468967))) (node (node (lf 10109040946669330530323) (lf 4094124085) (lf 128108608659657) (lf 3506553)) (node (lf 2080595991) (lf 125907840344261) (lf 131407411994799) (lf 136354475212896)) (node (lf 10920724719606218145828) (lf 6376005711) (lf 3187075) (lf 10920724719606218145828)) (node (lf 11879678120) (lf 139103322218653) (lf 3457347) (lf 11879678120))) (node (node (lf 10330428900450345598996) (lf 139100906021045) (lf 61030211084331) (lf 3539327)) (node (lf 53328528793625) (lf 1646665) (lf 25233924152) (lf 138554169589866)) (node (lf 12550774955) (lf 8781650092566125297862) (lf 3244301) (lf 12550774955)) (node (lf 101167217803412) (lf 17114587343) (lf 3490133) (lf 101167217803412))) (node (node (lf 7969822190145161576584) (lf 69823216705583) (lf 68726792478821) (lf 138549740404776)) (node (lf 1351717) (lf 8560226109437932765320) (lf 1711436585126035516) (lf 1351717)) (node (lf 90673421238059478307651620) (lf 22952001606) (lf 3424537) (lf 90673421238059478307651620)) (node (lf 66524279119897) (lf 7181475939) (lf 3514795) (lf 66524279119897)))) (node (node (node (lf 1417373) (lf 11584834534455803985946) (lf 1612349146651181126) (lf 3482023)) (node (lf 10537361557) (lf 4765294659) (lf 1135037413527748780) (lf 139650460008506)) (node (lf 161631296618535) (lf 14027432139) (lf 140754603065534) (lf 161631296618535)) (node (lf 11745452199) (lf 8389402717) (lf 3473717) (lf 11745452199))) (node (node (lf 3556974613) (lf 33539064504349) (lf 128108608430249) (lf 3375485)) (node (lf 6375858207) (lf 125358017413317) (lf 140203773452463) (lf 128658162139236)) (node (lf 128104984289445) (lf 7449731143) (lf 3260675) (lf 128104984289445)) (node (lf 1482805) (lf 8523620447) (lf 3211591) (lf 1482805))) (node (node (lf 101715094462613) (lf 139100905971869) (lf 13355938164705535279146) (lf 126454038577176)) (node (lf 6509830169) (lf 1477224663142154248) (lf 141303956054201) (lf 2080894)) (node (lf 15772016811) (lf 1513262256791076940) (lf 3162383) (lf 15772016811)) (node (lf 12819161239) (lf 53332690051153) (lf 3424599) (lf 12819161239))) (node (node (lf 1270046982769180699) (lf 17114325179) (lf 68726792478765) (lf 123157382692916)) (node (lf 55528894341157) (lf 1663051) (lf 141304224522429) (lf 55528894341157)) (node (lf 12685025453) (lf 123709622395033) (lf 3277083) (lf 12685025453)) (node (lf 12416622761) (lf 1876069) (lf 3457381) (lf 12416622761)))) (node (node (node (lf 148439304618014) (lf 103916399583387) (lf 131407277777063) (lf 3473779)) (node (lf 12684861589) (lf 1613893) (lf 69826438324303) (lf 1638472)) (node (lf 11745435815) (lf 14027432133) (lf 141304359002337) (lf 11745435815)) (node (lf 16040452263) (lf 8389369885) (lf 3391803) (lf 16040452263))) (node (node (lf 10470228117) (lf 4094074925) (lf 136904835670185) (lf 3473789)) (node (lf 14966595743) (lf 6912811079) (lf 1144045712696787118) (lf 139653278580836)) (node (lf 8560118009301034123428) (lf 14966989007) (lf 3482023) (lf 8560118009301034123428)) (node (lf 11363464596172608782372) (lf 8523604047) (lf 3195211) (lf 11363464596172608782372))) (node (node (lf 119307817394327) (lf 1135011022429847708) (lf 131407546245291) (lf 98967321215016)) (node (lf 123705863954585) (lf 128107668906183) (lf 140754200232120) (lf 123705863954585)) (node (lf 1417261) (lf 114912791199944) (lf 3293455) (lf 1417261)) (node (lf 104465954029718) (lf 12986944728738600452128) (lf 3342685) (lf 104465954029718))) (node (node (lf 102265185861787) (lf 17114325151) (lf 13429788191944845393964) (lf 1474612)) (node (lf 12148088997) (lf 15772262603) (lf 140754468700348) (lf 12148088997)) (node (lf 8707709976289488486564) (lf 123159866572952) (lf 3227941) (lf 8707709976289488486564)) (node (lf 16711622825) (lf 1603336999258325028) (lf 3408231) (lf 16711622825))))) (node (node (node (node (lf 145138219417609) (lf 136901614182553) (lf 130307497435301) (lf 3441003)) (node (lf 2214830101) (lf 4094107681) (lf 139104127639725) (lf 123157785346106)) (node (lf 99517413531813) (lf 7315497035) (lf 210015244632158) (lf 99517413531813)) (node (lf 4228243499) (lf 14832722075) (lf 3260715) (lf 4228243499))) (node (node (lf 1543675923) (lf 103366643761306) (lf 1071984270166769830) (lf 3424633)) (node (lf 2214846487) (lf 6778593349) (lf 13503584176538449985582) (lf 126458870415456)) (node (lf 1892519) (lf 8707854109071898132676) (lf 141304291852512) (lf 1892519)) (node (lf 1369121227842879528) (lf 16980353229) (lf 3522881) (lf 1369121227842879528))) (node (node (lf 10671562903) (lf 68723570810909) (lf 1117020815994978472) (lf 3441023)) (node (lf 14966841503) (lf 13826064583) (lf 3080313) (lf 139653412798566)) (node (lf 58827831877675) (lf 14966972615) (lf 3227913) (lf 58827831877675)) (node (lf 103916265447589) (lf 15101321375) (lf 3391829) (lf 103916265447589))) (node (node (lf 7969714099905612644488) (lf 8523341883) (lf 129758144315562) (lf 128654135607336)) (node (lf 1400997) (lf 128107668971721) (lf 208915598770268) (lf 1400997)) (node (lf 4094009381) (lf 22817767444) (lf 3162391) (lf 4094009381)) (node (lf 8120639541) (lf 9445746397716005126304) (lf 3408225) (lf 8120639541)))) (node (node (node (lf 11275534473) (lf 94902964506261946789871642) (lf 129757741613220) (lf 3211631)) (node (lf 6241361941) (lf 1441185969645944864) (lf 1135037413930598572) (lf 1523770)) (node (lf 1026919682631073957) (lf 6241755205) (lf 141304358887647) (lf 1026919682631073957)) (node (lf 7449600047) (lf 122060556288154) (lf 3375413) (lf 7449600047))) (node (node (lf 1220629) (lf 4094124077) (lf 128108608659625) (lf 3539321)) (node (lf 6375596059) (lf 13691846853) (lf 140203773485263) (lf 138553498501216)) (node (lf 10920724715757726105608) (lf 7449747535) (lf 3195139) (lf 10920724715757726105608)) (node (lf 3959857203) (lf 1135030266232406172) (lf 3490115) (lf 3959857203))) (node (node (lf 10330428900450345582600) (lf 139100906021037) (lf 59930565173291) (lf 92369177608216)) (node (lf 6509830175) (lf 44535120453701) (lf 25233924152) (lf 139653681234026)) (node (lf 15772000427) (lf 1712209) (lf 3260685) (lf 15772000427)) (node (lf 103366241058964) (lf 17114587295) (lf 3539285) (lf 103366241058964))) (node (node (lf 7969822190145161560200) (lf 69823216705567) (lf 59930565189709) (lf 139649252048936)) (node (lf 29140078370853) (lf 8560262138234951729288) (lf 1711436585126035516) (lf 29140078370853)) (node (lf 12684992683) (lf 22952001558) (lf 3490073) (lf 12684992683)) (node (lf 3825541145) (lf 7181492323) (lf 3375461) (lf 3825541145)))) (node (node (node (lf 1679517) (lf 11584834533905444192282) (lf 1612349146651181094) (lf 3359091)) (node (lf 12684861595) (lf 5033730115) (lf 1957999) (lf 123158724870216)) (node (lf 11745435815) (lf 13758980293) (lf 140754602934462) (lf 11745435815)) (node (lf 12819226795) (lf 6510321693) (lf 3506485) (lf 12819226795))) (node (node (lf 3557007381) (lf 68723570860085) (lf 136904835899593) (lf 3391869)) (node (lf 10805829787) (lf 1630279) (lf 1144045712696983758) (lf 1867876)) (node (lf 101716168319113) (lf 7449862223) (lf 3350935) (lf 101716168319113)) (node (lf 31339638579237) (lf 6510338079) (lf 3457353) (lf 31339638579237))) (node (node (lf 119307280507029) (lf 851282596235411612) (lf 13355929156955920744490) (lf 1245208)) (node (lf 10625756950164884652056) (lf 114912455614661) (lf 136904835801273) (lf 138555109113976)) (node (lf 129205167055019) (lf 123709085573325) (lf 3211535) (lf 129205167055019)) (node (lf 12752191654) (lf 1585320401457348688) (lf 3473751) (lf 12752191654))) (node (node (lf 10671595675) (lf 140200551866543) (lf 68726792429645) (lf 125356405981236)) (node (lf 1315079681447624741) (lf 1486230763086635074) (lf 139104127525053) (lf 1315079681447624741)) (node (lf 12684992677) (lf 136904298930329) (lf 3178785) (lf 12684992677)) (node (lf 12416622745) (lf 59930162274341) (lf 3506533) (lf 12416622745)))) (node (node (node (lf 1433759) (lf 105015911211163) (lf 128108608413863) (lf 3506547)) (node (lf 14832345237) (lf 4899512387) (lf 69826438324271) (lf 136352864600136)) (node (lf 127005338443943) (lf 15906513101) (lf 141304358969569) (lf 127005338443943)) (node (lf 16040583343) (lf 12839492374438441746460) (lf 3440955) (lf 16040583343))) (node (node (lf 12080873621) (lf 4094074909) (lf 1117020816129425608) (lf 3506557)) (node (lf 10671579287) (lf 6912794691) (lf 1144045712428351662) (lf 128658296356966)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 3514795) (lf 8560081976655523119240)) (node (lf 11363464596172608782356) (lf 8523603999) (lf 3342667) (lf 11363464596172608782356))) (node (node (lf 101715094462601) (lf 1135011022027194524) (lf 130307900137643) (lf 102265856147496)) (node (lf 123705863938201) (lf 119311039013061) (lf 136904768684216) (lf 123705863938201)) (node (lf 3288703019) (lf 123159329751244) (lf 3326223) (lf 3288703019)) (node (lf 12752044182) (lf 1585320401457250336) (lf 3162463) (lf 12752044182))) (node (node (lf 1286173) (lf 1144019321196232862) (lf 139104127639781) (lf 136351522422836)) (node (lf 15369314469) (lf 15772278987) (lf 139104060407996) (lf 15369314469)) (node (lf 1433647) (lf 136354476007576) (lf 3309863) (lf 1433647)) (node (lf 16711622809) (lf 1603340847750348836) (lf 3424615) (lf 16711622809))))) (node (node (node (node (lf 145140366901257) (lf 1116994424494424216) (lf 129757943210180) (lf 3457387)) (node (lf 4093911069) (lf 4094042145) (lf 139104127590605) (lf 125356808634426)) (node (lf 125905692598437) (lf 5436448837) (lf 210015244632126) (lf 125905692598437)) (node (lf 7449468971) (lf 1827019) (lf 3309867) (lf 7449468971))) (node (node (lf 1812111379) (lf 104466155389082) (lf 130857387475110) (lf 3449251)) (node (lf 4228128799) (lf 6778626117) (lf 140203773485287) (lf 128657893703776)) (node (lf 15503581351) (lf 1695823) (lf 141304157634784) (lf 15503581351)) (node (lf 11879694508) (lf 16980353181) (lf 3547567) (lf 11879694508))) (node (node (lf 10604445847) (lf 103916399665325) (lf 1925227) (lf 3473791)) (node (lf 8191210140627843104918) (lf 15436677319) (lf 25233924152) (lf 1917034)) (node (lf 1342104577880981547) (lf 16040714439) (lf 3178765) (lf 1342104577880981547)) (node (lf 103366442524836) (lf 140202833862863) (lf 3424597) (lf 103366442524836))) (node (node (lf 7969822190145161576596) (lf 8523341871) (lf 130857655943338) (lf 1376296)) (node (lf 1400999) (lf 8560262142083443769540) (lf 208915598770236) (lf 1400999)) (node (lf 7315234853) (lf 22817570836) (lf 3211543) (lf 7315234853)) (node (lf 31339638497305) (lf 9445746396616225063072) (lf 3440993) (lf 31339638497305)))) (node (node (node (lf 13423149193) (lf 11584834534455804051498) (lf 1062977070777794724) (lf 3285391)) (node (lf 6241624093) (lf 1441185969377509408) (lf 1067481769849749676) (lf 136351925076026)) (node (lf 1368103) (lf 7315497029) (lf 141304358887615) (lf 1368103)) (node (lf 12819243183) (lf 1810525) (lf 3391797) (lf 12819243183))) (node (node (lf 29138736029715) (lf 8389107771) (lf 136904835915977) (lf 3187075)) (node (lf 4228112407) (lf 15302459589) (lf 140203773485231) (lf 139653010145376)) (node (lf 128105521160359) (lf 7449731147) (lf 3219847) (lf 128105521160359)) (node (lf 3557187603) (lf 1826911) (lf 3178821) (lf 3557187603))) (node (node (lf 88520954929301) (lf 139100906021021) (lf 13355938164705535475786) (lf 102264782405656)) (node (lf 2214830105) (lf 1477224663142154308) (lf 141303956185305) (lf 2031736)) (node (lf 129205167038635) (lf 53331750395977) (lf 3293453) (lf 129205167038635)) (node (lf 12819308711) (lf 1144037465621381278) (lf 3359063) (lf 12819308711))) (node (node (lf 1269787) (lf 12819325103) (lf 59930565189677) (lf 102266661453876)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 141304224653533) (lf 55528357437477)) (node (lf 15906218155) (lf 22951804950) (lf 3195163) (lf 15906218155)) (node (lf 8120639529) (lf 6913024067) (lf 3391845) (lf 8120639529)))) (node (node (node (lf 1679533) (lf 105016045559979) (lf 1612345298024710182) (lf 3391859)) (node (lf 10805813397) (lf 6644359235) (lf 69826438324327) (lf 125357748158536)) (node (lf 1384615) (lf 14832738507) (lf 140203706269886) (lf 1384615)) (node (lf 16040452267) (lf 68725987057693) (lf 3522869) (lf 16040452267))) (node (node (lf 10182836931263069331474) (lf 68723570860077) (lf 136904835899561) (lf 3416479)) (node (lf 10805829783) (lf 4899528771) (lf 1144045712696983726) (lf 136354743648356)) (node (lf 128105521160357) (lf 14027448523) (lf 3416479) (lf 128105521160357)) (node (lf 33538661834789) (lf 69825498701903) (lf 3490121) (lf 33538661834789))) (node (node (lf 88520954929289) (lf 1135011022429913260) (lf 13355938164155175485482) (lf 138548666662936)) (node (lf 88521357631641) (lf 128106595147973) (lf 140754200363224) (lf 139654620758136)) (node (lf 15772115115) (lf 123709085573321) (lf 3244303) (lf 15772115115)) (node (lf 12752191638) (lf 12986944728738600452128) (lf 3490135) (lf 12752191638))) (node (node (lf 12550643867) (lf 140200551866527) (lf 68726792429613) (lf 126455917625396)) (node (lf 1315106069726691365) (lf 1486246156383649867) (lf 140754468831452) (lf 1315106069726691365)) (node (lf 15906218149) (lf 136903761928345) (lf 3211553) (lf 15906218149)) (node (lf 16711622837) (lf 1603340847750594628) (lf 3539301) (lf 16711622837)))) (node (node (node (lf 1695903) (lf 104466222637226) (lf 130857454854342) (lf 3252619)) (node (lf 14832607389) (lf 5167947843) (lf 69826438291535) (lf 138551887888456)) (node (lf 15503532199) (lf 14832738501) (lf 141304224751841) (lf 15503532199)) (node (lf 8781505959783715651750) (lf 15101305037) (lf 3350935) (lf 8781505959783715651750))) (node (node (lf 1237015) (lf 8389107765) (lf 1117020816129425576) (lf 3359103)) (node (lf 12819095707) (lf 6912860231) (lf 811059) (lf 1884262)) (node (lf 8560118005452542083208) (lf 13893198023) (lf 3547567) (lf 8560118005452542083208)) (node (lf 11363446580124630417428) (lf 12913288357932668928030) (lf 3211601) (lf 11363446580124630417428))) (node (node (lf 119309428007063) (lf 1564735) (lf 131407411765419) (lf 109962437656616)) (node (lf 88521290514584) (lf 128107132035269) (lf 1153058409375531192) (lf 88521290514584)) (node (lf 7315234859) (lf 123159329751240) (lf 3522835) (lf 7315234859)) (node (lf 1515577) (lf 9445746397716005191888) (lf 3318163) (lf 1515577))) (node (node (lf 2214830107) (lf 4228358201) (lf 130307900350669) (lf 138550545711156)) (node (lf 12148121765) (lf 128656686547147) (lf 1153060608667254972) (lf 12148121765)) (node (lf 3288719399) (lf 136354006106264) (lf 3424553) (lf 3288719399)) (node (lf 101716973658265) (lf 130307766132933) (lf 3457383) (lf 101716973658265))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x156c00d454d8ab2006a008c5510021152e2a580108a67153400840018a660002298c53100011e161f48784908b08144224841840a2102430c31505fd217e21b84dc90bb034c0f1828a90b7027c1d68859802e097242bc2fd08c9215617e846090a70bf425484608c0f184c30346358c6a1322428c00b00d916463138590820f041c20446038c6e180a427c2ab081d18d631a8622909b1ba427c484b829e087a2a9c553003521261dc85088a9f00442ef854e908f11a4206452d8a5a00022d8c61f0b61211621d837709bd210e073821e9083002c1bb806a8c6b18dc31a84e6907f129c28b483d892e141241dc157043d20e621b84d8906f10ec26e48358556101a37dc227043e025437d448d88fa118a245c48b002e1232419c11f03a920c609281dc905f0054009848e810f18e42f38397010e13a2416c3bd0a11202e25f880b0a0d20ae1d883dd06520daa414c015002e0952413c0c504f920960e581c7013600ea411c22f0d1518461f486108c2f185c260474b81e21d2c3fb482184f6145240fc2ff071920761f483eb0d79154e31785528e971d2c0dd478588261e141fb47ed89821fb41b5481b8a4e144240cc01b008615643078568902f0d8c2e483fa902b00fc1b7481381d6071a408c46b09c9203e3ba83628b8f189c2e345f18c4e17c2406c5d306d515ae313856a9017202c3234087810e0f62405c5ff0825202624a8462900f0dac20988058bfe1752401c7f10a091e5626287518f2a0d8a2e5c5cb0ea206f2400c2650a0d1ffe15d87728aaf155c00d47438e8613122f1c5e307b117a62f585e88ffb00fc1b647fb84e6144a312c625098d1fe63aa85e485030a041ec47f781e21ca23fac79d0a091fce23483f68fe319142fec6270bf91fbe07881bb0e961caa3f6c5d10c6e185a382c2bb054a0dac38283628f77077c01685c58f76132229bc03306ca171429b85e501a60f623f5c7870c411fa601f87588fcf0e3c27b47a78f4e1caa3f2c22909f9032e06583dc8fc71e9c1fc47e1899a1c4c1fc46dd89821b7426547df824a109a3eec12508451f6e1d084fa8fb30fac1fc45a58e66070a29fc53f0b491f5e24b84128fab0ecc28244eb87260d943ba84ea8dbf1b7c2f847d3892e10523e8c1f503951f3e1c984e48f9b0fac23682a707ed1f2e01681ca8f9311ac27347038a3213da296c6310a5914be29782a10e051bde37b801a8f8f00cc1b347c5892a043c20a47c383ca06b411581ba8a8f151c0084763847e0794370c76309d1189637086248f8300cc1b247bf854a0fda3dec7a707ed14ae0f584c88a5314ac29447bb8c5614f41b247638ec618e23dcc23f09d11ede01981bc8f6b13943d1c7a30c69184615283f70b920d8a251c01b0946156c2ef86108b7318bc2dc4259862a0ac212bc2590026095a0e8c0e303a2072a3d9c11f02811ec618f82ac8f5f0c7c15847ad83ce000c02646ff874e1bfa3d5c2c3083d1ea60f284c88f4f1c4c26247a586ce17143d1c5370f43188c262479f8a121e76322879b8a7213122dac6130b691e6631484c48f2f11a420347958e9e188a3c9c17500311e460fe84da8f1f080c26d45cf840613622a0c5410b9e0daa3c6c7450c651e2e1d9876d0f131cd41b545d38c4e174a3c3c6410b9d1e162fc85ec8f070d5419245dd87da0cb615d841286570cac196455d8c5e177229ac01b0a6a15723c0c1df09b51dfe2e286370bc91df60fb84dc8ef7092c27e4779893e14122bfc6270afd17ce2f9872a8eef1b7c2c847758dbe171a3b9c3e908251dc615d836a8edf047c210476d876614223b5c4b10a211d4e08f87528bc71d142f147018332008a31fc7010c7d1da60fb84da8ecf163c2d0432d865a14122c7c6370b1d1cde39b85048bdf18dc2f7456d8bd615b229cc5390c491d9631286270b451d8e29c8625098d1d8628483350a0d15be318856e8ebf13243a385088ebb0dac19985048eb7092c110475983ee075a2c0c22f09d114ee29d85808eaf122400c47558c6e18d22cbc53f0b2d1d4e0f981d88a7b14f42e545f386ce17262f986130b911d462f585948e9f18dc2e2474d840213723a5c7070b251d2626685070e8f18843a2c6410c7d1d0e20987418bf2188239bc7370c7d1cfe10785998a82166239bc5410c42132a2aac01b0e6e155239ec42909ad16de29e85b68e7711f427c4739857e0dac19a84128e6f14bc2b780708e6b174c31386448e67132c388c7110b1d1cc60fb81d88b0b183c2c2472f835a08d40dd45f98c8217e2396c31f00311cae15283fa8e530fa41fc47158a3a0dd426d4317862e1c52393c40b08120c84156471f868e1c7a392c4b3068e008a391c15708cd1c8608c843108451c7e0ce80228e3b0fac22b471b84e6145a38cc151044d1c5e1c482268e2b0c6427b47138bde1c4631b86228bff184c2ff46e58dca0002387c27304411c3601683648e1703ac206470985420fda383c53b0be51c1638085ce8e0714b400047018a82170a378c00101e61bc237fc3a500311bf612786e88df7118c23381790df30c6400c46f78aaa1526008852f0a9114a629480008deb00d4379c0010de30044294862f0a8d1bbe28c85108ddb188426246eb84e6087a374c48509060062373c23f09cd1b9600d852d0c621552371c55500351b8627286df8a7218e236ec6150c82188236dc11f0845) (ReplayFast.packedGroup 6 0xe15d80030066164c2c685950b6a1e1c29e856d05a61dc41b287ad069a0ebc1c780c911b70f9426783e091b30e6437948d780da01a405b80e0902f03c440b48d58842109c469c42f0589234601a88cf854e0a8437948cd8abe18ca403c3ed100d1f6607987d89197120423f8018900b0dbc402841691930ce416448c7857a0afc37248c584a2094c00c472d89f213dc12882530e59230627c84f70812027c3c9488784be0882441c1751105221601985cb06cd220e04a825c8f0308840b682268e7f0424204471187be0f9c05d80de8c1307dc39881d504e2011a2adc55b07ed17ae0fb81d48b331524076444b8962145a076c33101661b8a056c2b706dd00be01781af0379020e20084030649009e013866680ff00cc29587110379009e013807e8103174c1b74027804e09940f08235035a020431c86330b2216643a281bd01da083c10885070ec200c405681870aae006c29885871105020611a81ad0f72139c1cc839b0e7e153c2a48609010211e42f5858d0b321d1410782110a0e1d8405681870dc502060d680810b2222140de8031113502062ce86450101009e11a81ad04ca142432286430eaa166c3dc84e7114208440f080830622153c304854b0b2208d40d685eb037a11e401388868103083c225850680ff15c4104808100fe19ac28f8781075e23141b888c68f0306b4132822b0a1219142c8878106ea19343dbc1e30f6d1e0628f8781045609940d685090c8a164428f81bd00661e44326407f810215c4460807f0da1231e1d084f709f620a40bc8255012a02641c683e5066e0d6a03fc1ad07a208ac46283750caa01fc0f348c58a3e0ebc10483a107c613dc27d809902f20952460c0810ae2230436848c3867e0b12460c51f035a099411581e10a1219142c881bd11820dd445f48c18f2222fa040c0810ccd156e383855a8eaf121c3ab48bf806619523afc0110b8102063af81e1035a1b3c132822b098e188c310858f0b361d140de8211041e1d8428380ad01011d7e3af86ce847308e427441ed83da034c14745458a8a152a45ec591037922ee1bb85ba91731024206843505591dde3bb87b883cf079c3db48b78eee06f23fcc7b90ff20f5245ac42909b91d9e0f187668bbf0ddc2ef48b386ee10bc458c1fd09b90a5e14b82c0915f03942324899872a2262184c3dd06120f62456c12103a915560d681bd0422083c01880ad0aa922ae15182c0915311f427e48a78cb61322452c3110a910d3e0f5852b0066188c2c7834e914711f42064767835a1d9a450c23709ce057c107488988ee167a109c50904d609b427484e507aa222411b830b0ded01c61078213036201c244fc4c90c461d542c0489d8eaa1ee2399c73303791cfe0d6873e8acb1594021444d804a0db20a4c44d0291226e07686f28e7f03b40af873f0b19226601a8364912f00c41b248958bfe156a26fc377085e137a3aec3bb0eb90cce199836a8f130eec3c4877891130edc44445718ae219ea449c4fb09ee20a40bc848e912313ec27c84890dfd16861d9836c8ae315c4354407f83c208ac13281ad0b1a16542c785990e8a14f42d08211041e141c284828b051202b40c3833500fe068c2a985750a8e03540198365061a0d9a43ec87d0f810a7e2a986e30aae14c42a3887d053d15c62b886d28ecf08ac3b3458586ee1612447c5cb06c922360c1818b0255222e26486230e9e154c2ab86e30a8e21f414f85310062171214fc29f06c5222619583d4910722140a445718cce07842b886668c970a941fe45718ae20ecc37d45718ae209b44414585886a135a2b8c6450c86166c325853f0b2208cc0d6826504560a240de8211041e06840d1803100e215c42b985850292221e298888587e216223b3c03310ba1d9c0de48838c9614fc11580cd051522061ca80d107b108ce0d6823310ff00d40de4081804e02042aac1870aa921f61ca83910a9103b60d680ec90f703942064231872208c23afc26503de1d7a23dc47b10f30044305487787da169a43ac1110dc90d3e11581bc84630d3c1ea40ed846203b40dd4873853603ac205487183421bda437c3ed0576201a116c347058905ae214841e828b03bc11681a3028a05aa436c52d0ace010a183c42f09ad0b3614b836506c600c416683070b5d21ae1bb879090d3157c2c685d690cf06b42d3416b88de05aa432c1fd09b116be15485290b5d218e23484f68fcf11a43f347d387220a9c1b1465b83de079432d46fb84ca14222ebc22b0bad0cee19d834505dd19060ab86fa8c6f065c0cd80e88c63048c213462f868a0b22313c3ed0fa5187e40e846b07ed187611787c88c370fac1fb46198d8e11ac35a4617869212f430ac01d079d184e061804685b7108421382db0889183e23085ad092517ae078872e8bbf10bc26e45d7835a078407881ba8b7710d426e45ad88c205bc233459f81de1ca2008c59f0021006e2ef801a8a9b183c2a645338c1e14ca000c60f000114c630f85308af7187c2bd45458c3e15122d5c6310b75160e31885828acb18bc2b245898c4e16222d3c6370c2d156631b85588b3718dc2cd455f8c82157a015c5a7005515462f585508b5317ac2eb42998c260a620b5c61302d5130630e84c08b131864260455f8c2a13022adc61b09810a662d582988ab316a414c45518b5a0a620b5c58902d500ae2af802a8037)) (q (ReplayFast.packedGroup 6 0x282e0d8855e941310b421043c984f60f2428b4207808a081a503c11b03b528160fc8a04939310cc25889c8940b09ec02281da940708fc145406583f2003c0324a0186b60f9a4ffc57b0a9527f60f9883293f7149c28a499183e62642452c015012e2292471c25b002a026404f88a586b60f82437c3390589178e08181ca8937049c13c81d4865f12c42598022850b127424d4283892e21ba140c32f098909fe1d98393050613a413f84c90c4218ac3a285e905021db213fc3b304fe0a142f1876c85070e4c1d986390c6618f429c87450bd213243b6828307b1022611f85a30c721914471828b0dce1ee40b18923011222924fcc0e708cd1e3e2e7878f06ee11024fbc1fd03f60032425c24d109527d60f9892c93e7045c48e49f181d2071c4f7c16d02b127b613c89aa93d7011406349e981fa102a401c4971006189a4f3c0fb038d08b6210822d08452796081840c93c70034174415382a6008a4f0c16f09f1277e0738159004218dc4eec42713b7108421582c493b312cc28949d7824a045c22149d58af203524e9c42b0f55274627e89cf849e093400c49cd89f613dc1278756889712c428b8345084d0f1e1e3844a9287141c3b084a282d305a44a1416182ca05823a3c7471001272e079872902d206ea4e4c2c30849271e0d681e50db924fe1f5893e805f078c01749c58796270e1e680228e7f042439f840b064224b24e0c09f04b526fe1c98810937b10bc17582e706ee00324ddc6e908c526e6127824d0432006437f82fb0719260e0ec8423130610824dbc50b0fe2256a4dac4ad136709ec01149b1874a0e9c462884c924f249c27b49af87661dc24d6c431084126ae2598516935302f403d49a7812e037a4d2c42b0841268e03b82249343125c33c493d84f6192613c802281170e4c1d987050c8a190c32485c70ba61d542f4836306ca0dac27284e912260a9c04582bf08ee24f2297c1b10a5d1e36400878d128d267e0938420933b251c4cdc78d0df51e1615282bb0f090eb600983ac93330fa41fb49978cee1a9447a8652932b0ed443a4993866e0c4c1ae4991823607521a9c03303c60d4a4c7c0e7044d26360a18466931309e44c4498b895a14424c4c4af0a25261e0ce84b8930b0bb4177831b0561260e060871e9303066c01140278a02009a30fc4470c3d1f6623787d8896f024c00c44b5896a008425b40278366009a03fc1f100fd1d2e0f0874a8faf0fb43eb497f894e109a0a4c15f02911eae3d5802292fb0e4c3a8c751099925ee25d892092f307f445d497787e2226a4bac103104925ce10184dc92e309cc0ea496f8726189245bc235116d0f4e16783d30ee125b60ff81ca92d707cc0e34969846a139a4b3c20509b9259611482d28523045c0ea41a583ee13620c0c28b052206040d249638942141c0c4895a92c303ac3f1495f8c460fa42f783f691d323a41b5495d82c605a4148495b87d210524acc10d01d1255e0fe8046902711ac1f587c907f208a4409495581120a2a057c509015e0db24a9c24312a30e6c27442a387320a8c1b1494f83de132a4a6c42909b1178629a85e1077d0aa601981c280530aa4298802906cd0cce19a83328ebb1e1c3a2875c9297040c0e6494984ce1284283479785361e5a4a3c22f09cd251612082888db710b436d45758aea03524a1c163051115462a585470a6216e42a8494183ba04bc0eb4713898a1c4c1fd493f88d60fe249ec75f06a124ee2f785d092730a6c3cb84e4926f07ec26c49358496087a499c15708c924b60e581c7013624b2498c1c7048f091c1248018925f072c0e384090816026c190892d82f200623a6c4310e9924ae1008203001924a6191809f0031249e374825309f5249608e84209247141c3b080a703061b8a490c1250841182e008860b08f1247e01a88810efe0d9248ec1d503b22326060804690fb0bc446482ec8fcb07c406984cd0c5a14fc3f2828a809b0a4c1b540098066034c482804d10fa150c004491b82e6069a48cc09500f524561de82690a15244e1d983d4911b146c27b46f1854e0a8437845518e720af417b85508b3f0fa4489859f111a245248bc36f06620db22cfc59f0de5245643a86e30256058c2a4488d8222223420a491381de1bca488c36701e20a840df81c3097e06bc2ca83f90a6205a42a5430786e20c1a3bbc7770e5d243e2558154921b129c289490b88ee242612084e6920f02f40234905847603cc0e14903821e240601f81dc91ff068c077812a8e9708ac0d6874a91fb174c2d048fb892e141a47cc26f0a2d0d4e069804a86570cac1a948f787260d8c2e386390f7123d61c987c090c70e3c43148f384d21bda478c39306c502a625683cb0a2d029e05380a90a11063e0c781a691df007402348ed835e169a475c1f3039505fe0c4817f051123a615d835091cf092c0e6416182c20a22015c031005515161c987b8800b151400248e58662104a471c23f051121fe11e887e8ecb13243b2828a85730eec15c836a91c314cc2ec839c91bf10c426e407f847e01fa2e5c0330b961f02431c86307ed22de45b84e68937126c2a948dd861a13923f5c4c9065f1fac1b742f5865e0a5614a82f48ddb157c37647e183d601fa3d6c51b0a2102162ca828b011202141b24595811e022c1b2434d87861452169c7a309cd05560aa846283d307a407883eb0fc1) (ReplayFast.packedGroup 6 0x12e24e2ca3704b21ebc158801500f60e3452684fd00d227141e0882915a610fc56ac1f315512b4e56589811559271651b87af09ee149451b82590f5e0ac400a807b071a13f427b8a4d00d20f2c2868829159610fc4c889c4959718c40114a3780d228dc3d782b1055e0acc12c801505c211842328ac301ce2b1c5658ad1878a2b12565c01f159612f4567c3cd15912b361c986a49597129c219808b155a2b26558838c958f01ec0a9834907192b0e230819708c903e607c80e8832720fc429890d079a14344bf84630326008a51bc0690536265c3d782b1055e0acc12c8a4d002a005c1708ac3086620743d08ac5075e0f0c51b4ac5871a0f8405a807a8f43265c3d04ac3887e2b0c56083c50782008c31881230c6e2ab40864ac1932e2b02561c997071a01ec05a83e115831b3c53d84c50c4617bc3688a210c361b1a55fc023157b046c0ea81dd03f2011a55dc105038d2ae629083e5016a037a51bc6d3152e141432285f10a720fdc51b47a18d9e1e8426286230bde1b441fb8a20956f0d0c4304ab5878a2a8a559c14d08c92ac605e80e703b92abe1a081cc8d3f1dc434f4aad83ba07540fa861295571a9c345876c95530754553c12100452a9609381dc95470b8416f83de954309943434a9f892e2002345c2650d152a7635b8a210f292a6e4be86a6904729e4274881110452a6635f869b0bba1b1a54bc6bf092e1b1a54ac3c106952a4e0a78464952323ec50a4a8f94a2053c546c46308ca2a2e17e84bc951314944484a878182008a542c4ad12792a0e1d18018950313145344a7f8f7219ea53bc09d150101a653b840314fe01a2540c09f039929fe18f88b914fb0e3c14d8a7b8f2a1b3a42bc14d10ae008a53cc5810d0d29c629187688f431b3c3d0899714e129de3d7806894eb008413e4a738f2a1b52538c75509ca1b42537c247039928be51786d894db0e4c2744a6b862a0ab2534c68f0dae009c33e4a678c421d1428386d294cb1a4436c80270cfd1fc636b86c90d3a1b0447d82bb0fe21f5a1a7c67f035a0d3a03fc1ad00fd26864d0867694c70b5c1624a6183fe072252fc0eb02712976023834100d9296e30c84e685670b7c18d82b294b3005400b825a949b0b5c15749978c321b42034c069132e29342018a4f14ae008c03c80c5071a218417d8157055a118c21584bc94af066452ac15101d1293e13a8277004529364cb806904b229340628a0c949b0e3403c8a0d84de008a4cbc069149a0b7c170829b149e100c2158435132e21845288023141a2944011893d097a118c07380c104be076429281df09ee28ac52986450a7213343674a5394261422528c19d032a118a527c069149a0b5c14d82b104b2290c00a899701d6008c03d819d071a11841d7893d0c62207412f86d30a1219142f883fb0d69293615782ad08060c544cbc9971487031405f838c932f008c380819501d10d06049807a83a710dc045c5710d1901a60458021003e290c201899705f20bf41a18337068222e415682e105c610e413e825f00d20f8444680c90d1a1b4411781d2934f071c0e681f5134d074e367866703de1d92034c25f103613f446289ef01d2074c0e7876700d201ac04b803c94970fb420a47678d1a19ec35487670ca9292633d8a458f8e19524cbc08b0042007c4cb827c93af0ab44eb8a44948f05640744a4581d2005c0ac49979486100c0458021003e097c1e58a4100de01ec00a80130126025404884fd11720ab40e682e105c60b5c16f842b08720f841a58495095a0564074810f03a6073c03586d10d9e229c311859b0c4618a43a785ff132e105425f83ed104608443454a438116008400f82b104b2005403d827d14830f2c1c64a3f8d661ac434b8a3d85761f5a51dc6b3092e1ac2515c6d70db228ac3574a39898a1b0251bc4c50d6d28d636186a504fe1b02519c1c7039a28c60fa803a93cf08044f34a198402071a50bc6d907661ab250ac3b30d49284e36983b30d51022e5098273011610d421482ad142e0c541d78933100f1b4c35f86c7042e125c40348038da61afc40186c6936f0dac10bc6bf05761a6a045ca1304e6097c1588259055e005c18d893305ae10bc21d8a29075e0f0404586d10ef613f4086821701d2043c36986bf0d8e1ad424b89b681170ebc045481d903a1acc1f686b08117097c0454a1384e60a6c50983c1144e28b2509ca1504e60a6c50c8a1705c20b5c16f842b1452284c516ca2d0da128be47886ae945b1b3c3548a2b87261e52514c933096a0d2a50bc40304e60ab450b831512660e3425a821d083603a2509ca1307bd28961d986aa83d31b1c33386b50d9e07a433d4a1584e60abc16b8a15075e0f041a48a25144f149427b4a258da2097c3ef808a943b045c0744a15853609cc12c8933071a285410e84b5083603a40758a1c94470ecc3514a2187261a8a50fc1c7039a07fc01d408b8da61afc35a86a90116142250ec6c70d6a1b3c50dc3eb0e25286650c82f913a128661c6821909f9285e20182ad062a0c6c1c6834b043a0b1c20e80e8942b0ac4157831b05ae0d2a509c2f914230ac421a89d10a41283e1278018941b0f1405c83e085bb0b7418d82ac8e8314841ef45b780ee026c11244c1848e268a167c2bb059e16dc26044cb80da217c007412d81e2078409644998996256a088c11109321052265c7410995))) (q (q (ReplayFast.packedGroup 6 0x100c1e1838d07c201e406f896d009e2502335c7a50d9d185e20182ab048e088403b8a3283cf0c5412c82470806087c1108a6f029612da031c1d303ce1ebc27e806310520ac2031c1e703a61ebc03184fd04a6231418a84f70a3e19ac03482af085e1d642f589a9021e0e341d7861713f2200a538c879008d1856010861483cf074c3358063055e10ec0f3808b00c6074c15782e10562005412c82b30f5e01a453681d710f226a41c6863f87822aa20f3c06303a60abc170866b14e2018c0e982af085e10ec17082b30cd601a43d782590562005c00a8a590356266c07280e308ca2b4456284b50782067c01141d383a6018c21a8429080619ac034829b11721ec45358015002e18fc27b84fd09a209540e5802d0eb226a41c683af0da62a5c28286450b8e0d9a0e9c063086a10a4201866b00d222e43d8863f03a5000e001823503cd29b626881fd0e21074e18d843514d61ec4201801514b2266c21484b5086a074c1638a9515222b145688a6c9523133c26a80d9155129b6554847903fa184a335c06314da19ac53ec429085e0aba536c0630a3213dc27c831f0f5e1bfc0ba88b8935f1344289466b80d2018c14d8a7d05620abc21d8a6d135e2a0435c86c30cd619fc1f488169503203c12b49af935e038c2f54a7d8536018c20188b9135e29f41b185c70c72095c3684a7d80c601a4536c34d13bf1b441c986a8938b2b3436149af802a29644cdc1cd038e080c01d434d8a3a0d32031ca7d00c51cd61288a328daf1cd43b843d39336160212bc4e9045e1ee433740a98b021a32031c9c504ae02a403184fd14da01a453582ad002a1b3c34686d3098a18843a286fb075e0e344d4883084af02a412b89c500c613f453683d313be1b5a1e9c0a904ae271403184fd150229b414d83d3098a18843a28787155629945488683135e1a22548c26515221bea1e9c6c50d421abc26286210f0e18a42da879505760f4a540c0a904ae271403184fd14da01a422184b514d60ab418d8829058e2a540f98ad5128201144f9425795022714054806309fa29b412b4a81938a02a403184fd0c7e29b621c82ab118a29a64ff86d294cb1a9454f868480a7075402981dc94c70994341469d80f60e32141ca2f1472131436482830d3928be31186210e9e1d142828a25092e1b0c47886a4944b1b2c47886a68feb2a6c365466d8a121a2c24b897c83b729b435440d7805a0732031c0a90cda035c4e2806903b6018c2168a6b055a0c6c00a86d3152e0b1c25a89df0fea0ebc1c6834b135211e24ffc68d004e19ea031c9c500d2100c054866d03b60a6c2908a2d055a0c6c00a8a6b0886018c4d4838d134f0f04286ca6307cf008c0938637084d018e552802307820f7c1f281d700c60dfa0edc0a90cda035c4e2840300d20a6c17082df085610e4290850d07be0f9c1d783c10da62a5c28286450a722a044d380990e221f4402781f5154e076a4efc68f04ca1fc24ebc69107261a124bec2650d1119b606b80a90cda271243cc0c3017a0e32336c01d080619b421c89d68cdb0074201866d13ad1aae37d868c8cdb148414d8ab50a19197640087d50d0903661e2838d016a0f9206bc0d901ae095e034885314d627fc23288311562030c1c640d9815218fc06bc0d701522714201829b05c20b7c21584390cba03642b88a6514d2196c4be868481b3071c0ef80d90dae289412b465d8a420f9c1ef83c5134e299453487950732196c1d784c50c4618842c7878706da0dac3d2808d004a19741d78737092a0e1c230465d8d261b14340866d057a226a31fca6b055a11842328ac3002a2b1c00f84bc81af296405489c501ae0ab414d84390a1b1b3c06cc4c50c461d3c51784c50c421d1406c8a5303de099432e425781b21a3c36a86ab0df618fc47840d9899a18843a28a5304ca1a4413f868481af29640548521138a0ab412b840300d20b8416f8aa307ce0f141e0809904b61c440b687d103ea118c027898103b502a64e280d909ee13f403480d7015224640d483af079614345318acb10f20ab42218ad5105121e621c82ab118a277c34786c90d8219f41f681ad0b4e174443c49df95a6229a43cc7fd08f328dc01141a98a2e2adc1c640a9938a100c03480a9035211841c38516835318dc01140d7938a03644468069079a277c28b8ac909fa08a4034829b08720aac4628adb08ca0e2c36780a3114e196c310862b0f0e17a40d48045018e032406b801902b61aa4415868d0cf6023444582610ec906a645386230e9e29220bdc6730f8e194206cc9c508060fcc034829b15ae00741e689df088e145428b852715b20b8416f843905560f840d48adb01b202dc00c815b02f6075c11481df0da21b3c26286230eaa18d4274831108f2023443c4adb88be05341c6807500312b660348ac994d62b2423249df879a007400f84030a2e12e4215841b055a03a400b89de95af2714201806915ae0f0c28b863715b20e341a1802295b301ec00a8091055a0b8416f83e095af01a44fd83af07961b3c2628ad3804618843c38acf86da00fc51bc12103b927fe5358ac30045271651b87af09ee0ac415782b304b2005417089c515a214944e2825915a611943d78069159d03d64ff80f4811b1e94046879495a728dc3d782b304b20ac400a82af05c227145688a27003a007c12c8069079a0e3428b80bd1062) (ReplayFast.packedGroup 6 0x5d412e40698216103201ec03d063e0ac403481d283b712e428b4069880600f418f88b900d200f40ed866d8dfe198e1c1878083b700f414d86630872076c1c78a730d9e229c311875514fd198e3d8803c8c77091c4cd44199496106415d86988c2f12d4163834b0045143654983850f01132e33386b5102e19ea225c77f06c50f9e3ce8132868b07f453842e393be02a2170c34909750b7e1c986a685bb246455742d787260f4a159c66d0a0906a610d8464834f198c24b86648327045c0ea813701d104ce54b8504826301e411340e1868a0d2421340639356048c011405b829603a201ec0630266096449981330562076c02d82af05c60b8400a825900d204c427b84d10a3e0b5c01e80e1034d04c602d8a7d026204cc158801703b60abc21d810d002a293412c82b300c601a412e822100f2064a0d3c06d034d04c602d8133055e10ec1588017002a29f403181db00d21c0c08681308267016c031843514d624cc02d84031172005421a8a6b03b601a409984f7099e134428f803d03520b5e43c81d68353038426581a7808e075a099c05b080622e418d8017002a29f421a82c714d6018c0ed806902661fd41d78806832708844218389145226aa099c403026304c4268825d108625c2098c5150a260f2c08ac6370971016e031805b04b224cc098805b087e018c0998a4d04b20acc0348193144e12d408a419380b604c40318133087e13f412c80691386064c074813712e1064e08b843e826704c402d82af05c60b8452682590566076c0318069053610fc0c98933096a2b0408aca39152a008c0f38151022a04cc0cf419384b224cc1588017002a0a6c0d4881d0326079c01083cb034e1b5435b867d0d9208fc36f41a7932e069c3de8a90834f0f8406f825d034e210c0fc81388327039412e821e8263016c1588017149a096415982af00c6076c219810d032613f40988a271472185c1f3419380b60ac400b81db055e10cc08682e1149a0964159806300d20a6c0c98933153a0f9c56083c10e81064e02d813183b60ac400b82af08660434526825900c601a40c982d680b70b7c31d806302620b84535837914720b74201806912660b5c286837907820dfc29083e500b620c216fc063080604c417082dd14d60de451c8a6b00c624cc16f413183b604c431d842b055a0c6c535840300c601a449982d7134e227433d42d783520b5c421844b1355227636784c50c461b444ef889c8c77018c27e842b055a0c6c535840300d224cc16b8a271472143430bc3c1071a086c074841d08362a5216bc9c3044e03a41c4841b0a2d04c620182d7026229ac031893314720ab418d82df858e110c0f38a95092a1b3c26286290bfe2a62098c131053628b2098c2d7055a0c6c1638a6b0806018c098888d1472110c49984b5152a079a098c2d7080629ac031893309fa076c1568015007a01a414d8443144e06a44e180e1044e03a41c4810f025e04c428b806d092a1b3c26286230c521d3c2ff867b0d8e292c3e3865285af018c15589d10806018c03482d705be10e431d829b12de28ac51a861712661b3c3fa84c5075e28ba3fac38d145201e41414617853628ac179838b0c2e089c32081430d9e2a5c26286230fea180c1f6845692df27ec1c38389126608844e182268c770aac21c840303b6018c034863b12de0f041e28a9a92df0b7c0318a1107bd18ee1e18517092a185c499838d00ee00640a580e9021e1b3c32d84c70c5217fc3638a4b0d7d185e55b838b078f055c11341db80c601a40ed87af0c2e1ec20edc06903b60b841578403078e0de41bd84d5039601543ac43c783b60b841578403078e13541ba8824878f01a40ed82e1055e100c1bf87d103ea01540eb41e7804604544d541db80c601a40f3877b0536076c15882af002a0f1c217893312de08a440e89970d6a0fdc383863b14b61b424b7c21f0f4303944cd41a980f20f340d44661835604840cf43c783b60abc031806903ce1dec14d89f908660f1c49989970cc21b3c3d084c507d6188c3a78a248cc31adc35c86610d4607bc4b74a9d803e007403c84bb044e039c21343c783b60abc4fc80630ef601a40f38a39078e148455183c11537008c38bc1510e2d1b7e30f86df0f911fd6364866503de1fd2548ca9d0d7127e64fc81db00c61dec03481e7053624cc40e87a094ab258c37b49f980c601a40f38a3903b60abc17182b1002e005452682b3053610fc4fc8933096a2a5456a4a3980f20f141c649f98ef60f0c1c683e100f2145c06f893301f620744cb81ff092a18dc4b681a7005a04e408789f907ee17b438385f90c52256c51c49f98f4a1ada0edc0690806076c2148435053627e24e1c21b02a206a452089c293f31d640fb803f039600b41b385c30f0e19ae10b836e83b7018c03481db03ce19ac1c4822701ce2ab2335c42b08060ab400a831b05360e3403c850d13f20d2c20e80e9043619ac0e649f9883603a410d8a328a1b100c28649a7880614841ef80d9134d26ae52a8022878f0f0c1e3838d135626a603c80228507008c0a8812101d1076e031877b080601a40f3829b0c2e110c15680150636076c4d489330da6284c14149a98a421c444b6866b805a19aa401c461158612f20edc06300d21dec30b844308060ab400a8a1f04520c6c40186cf098a188c3aa81db0da1200e03481e70886)) (q (ReplayFast.packedGroup 6 0x1b4435484c50c46188412187450ef2035a04bc1330d9e025c1d786bf0d6a0fa426286230c5218842ff87450fe2035e3aa83e90a0a142425086d111e60eda04bc6bf02661ad404b852102661b3c21e80d705ca03241f484c50c5217fc3f886230c5a14fc31087450da20fa43aa868b12c623cc33d833103ca280a06bc6cf071e1b7c0ad84c50f2a188c15382a10e9e0d943aa83e914fe169c37a867e812f1afc09986b507d2035c29081330d9e10f421f84c50c4607cc3a782f305ca025c08d8a5906b2071c3a080eb05f6265c3f1411b812e0bcc08d81730031025e04b8099039105ce082882482370dcc00580dd01b60f7c00c8357020a071c0b9811a85e70e3c36f8365020a1f2a06bc1330d6a0fa409986cf087e10f426286230c061d543a780d70b6e08a4123824906b21d0417982fb132e2a5c52d844f0d9516de26286210e8a16dc4cb86170fc6097c075822100ee287a2dbc0fb02ae287c2db81cc81af0e3c1cf86df06ca091c08280d692df0e7c1ac83de92d3151c4aaca0b0a51130607284c0832b06541104951807a0c924a2c1ad0b11237637f83a511b9242634281ad0ce51a561d9869491bb231446e48f388ee1f8c0b284e6823704e408d8022846f11dc11b84e691bb04144b5455f835a157a409c5810d1113061ed82fb08c90f6e260801887ab0e04549432987aa152419485bf07b51bd60d786f48feb18e404487f384ce0cc2065c0110a92170406547f1893e0afc20940cb8dc60d44065479b821e07521edc6e306a203341ed42438c4618a431087550d1617fc3a2890b12c6090a364c6c91096283a3ccc8c509f91b26110821f00ee1b221dbc7550d160cc21cbc2a707ee0c443ca4243876e0ee43718549072e090c274470386220fda364c14f00311b06316853f0c461d54121895509d11a2e3aa85ef08ea23744cc457d85f60c920d1c1a31289126618784e4848b09144a8449785361fcc01e433192a623ca089c39b0b2a13a2059c2a708ea0fda00dc497098e126431486210bfe1d143eb88fb0662099c059801b0afa044a326c5ef0eaa204a323c3210079181e05a84cd8122037a22bc6bf0c4e1b1a158c9f514b225aa11ac6d10f1a1a320cfc1ef03e21932099c1330da5057e14e899482671b3c1f3813302be11f420680eb033e08d4084867b03ca131c311858f0f861a3211ac3e70266057c23e840d033e040c4ff415f8d9e04cc1f3823502be04244b582530eae10320afc79d046a2a5c0cf81330566185c1d7897d0d160fb40af84690eae121c20083a704a624b40e681df01260e3426682f30562188a0afc19f0c2e1a2c1598443046a2a5c09983e70fea23141d284f70a4a0d6419282f312fa13141f686230c52180c2ff844f08ae1f5c0af81850b4e082c3818146846b1e6c3228234865b14e43d4867a846b0cb411a4453900219ba196c19f0c2e1a2c4be83ed0872298c54b87990bfe0cb211ac9ff033f04cc0cf846908fa1d5c2438401152e01dc1d3824f112208d43ad822504be295c0a185250e92008c1e0838d05e6191c36086c911f6181c2294749803e0f1440f42358266067c3ab824f00ee11f411a84390442097c3f886478f3a221c30b42358266067c3ab824f00ee11f454b8469046a1b0436483ed044a08840a1825f08a223ec303c6070c8d08d654b82210cb6097c3a441338da61b3c0998235121213124b2ca8b08c5242636886230eaa0f9c404c9e508d2251a099c1330d191ec6200847f125916761f784128243039c0908a8c846b1314099859d0d1a099411a872f835a19ea385c58f0eaa25a439784690e1508d633d86d10c461d5429c823512d21d1e234820e8b3b04cc34684c5152e0994533420f8b3a19141078507028620221ffc235035a083a1f3c3ff0079079e3a384c48267067c09988cb0d9e1b4403b846912ca05be0ab82248267067c200846902de079c3d8801506320c8c18e86cf146608a4369813307ce1d063a0838c8267131431186210eaa1d142738a1702651ec62488a6f1262004c51841e7896a11a422186d313ea25ac18c8323063a08a40f383af0266190c3aa84e70da1079e1c68079058e0d2c0f34617952e141a158c603089d05be0cf8469056210e4369816f0922005418c8323063a09743d88617075e04cc44ec6430eaa1b44441c6e70cf5185e1c68079043a2af430b416f82de05e43d8c21f0da6097c54b87b08563110c3698a970562124400a831906460c74367865b0e6e0ebc1c687410cb6284c39b47418a420f7c1b98ab885631b4c158816f02f2087a0d5c3930d29067e01e8741033e10340d586ff1152093c00c850d85f624ca0d5c175151e1434454419f807a103407e8741007a103425a8443033e289c37f81751511067e07283a109fa093c12681ab00320d64071832505f2067c40bc27114191fd627e8891074214920cfc227033e26a23a0c74112660bf41c58157078e118c52884bc8f7b24cc0ab80e905fa118c0cd84bc8e831b4c3a0803d13c91ec628386450a7213143f843e7875e0f9a3a0c74101fa1bca3bfc07703a51d063a082b185621b3a3a0c6f301ca087c44182268e07160c07646f3807a1032172c3e505ca0f8a158c25f05611b7e1cf8a828dab11cc48443ad88e61bca00bc01707590ac632d88a70c4214e43a2850713420ac447d80890d850ac604486ca83a7) (q (ReplayFast.packedGroup 6 0xb407585f2835706ac34a83d2865b099415d878a826f19342fd86430c4e23ec087825f0bd5045640585a6820b1e6c40240f994761aea03dc48708b901a608b80f913de278200dc6cf026e01ec08283e700361ed403486ff108e0cb4081811480d31224080840c803704dc00d807b087a04141f38511108e01a42d6844313ca1d5c200848709e21f2c0e6838d103e00e44c9833f0de901a637f84ef00d1211e03d8813898a188434687298d7e1b1c394867a86a71a1433783530c9d20461a182fe8f9713f43ab840101260732381c10911d510f628d83a10f5a1ed43ed8515123220444c34105887e01ec09b801b020a1c0c3da843d01f61f2a408c34307191c0e21e85ad829a07cc07d811713e1041637f83a7087a04141288a1e887b1314310881d0d1a157c33d42e58d5219ec1a98654829b09e428b412f84f6145a03dc137003601ec21f847d025e0e84446412f826e01ec21f847d00360f9c20680e508ca0bec23184af0e82110c4c9838b07020b2445484f70dea05d42878019004602644f5407b826e01ec1f3847d01fa103203dc137003610f4097851b07420b943d6807b071a1164446412f803604bc25784ad026e16b4121850f03e605344f945ad803604dc097820d032712b40c986e908b20e3403a8095157e143c27d4193895e12b427b84fd0a1e20a40118adb0325083637f8381090a2aca097c01b026e10f428885170b5a083438186e901f604ba381c3b70f3119d61868702841b16b426286230bde097c13d881108d21ba424284f100fa063c423820d03be07944f986750cee002c1f48812841b01f4262862d0a7e188c3a785ef0c42083425f81ad121219d41fc83f70fa605841508968841b166c2d3820d109b19d41f48676908f1a1c344866f07d2025c0f281af0db9204e33a83f9022e297a106c22b05161ccc064802d014201bc1c5898d04192046231874102a516b637f83810b592026115867a826f04dc368470b83ea011a196c343071a040c16e4137826e0cb4385868d07ce1314311875510111c2e1f3868d0cb6229c311870b0cf501fe33d807f0ca90cb6368813707ce0cb23e5c2dd0c6e0e341a184b8865b1a34196810905621032196c32d01fa211a3dac01f003a12e2196c32d0c72251a3a0c4ad10a91ca61f6855e8dfb261c4fd46f586fa278a1a7c2fd0b5904de368801b087a04dc1a786fd0c92007c2568343132e1314311875509ca0e3c1728a4101221a721a7c34f0da1192628a819d1365183e4cb87b488d70bf4307434f826e006c28a8511033a131431189b50eaa16da09bc4c5026e1ae400d852708d610fc31485ff0d860fa43488649092a143c20a810f069e12e44e389910cfd0d3e2578023140a195c0ea81f3069d192628b83c90c9104de35f8137132e1bd209bc01b0a4e11ac21f86fd0a1e04dc262414d804601144a041378c5217fc35a84af092a256c087802303aa250409b80e908be053436f88788dfb006c235893d0a2d11ae23589970da21bd6262861f8c461d5430ec9470d1911ae00d82fd095a007c235860f0b730054191869c88d70bf400d84ad08c111564e28812816b05d4206407b816a024403d42f58bde1d5430188110c3e1f24235893f061a08a40478165043e151c0a185b908a20bd422a42df85be1b2a2dbc82313ae288430e82de889f09d432043b785f611821b9c5810d090bce0fa81c8826700c4378401b8da604cc35a801b0d9d025e1f4809682371ba41d386fd09f5025e39486f107ed006e35f813306e610fc00d812905e5006e08d8133087e025c2278373076e0fa400d87410dfa1bd208dc097089e0dcc1db84690dd201f433d83d109c219540f584c70c4617bc3a78729133203cc15386f10022046c44b401b8dfe121400d43b786e604cc21f812905e604cc21e8097089e00f42db8a27098a14e427e83b70cf51d0633d86550d1a07ac0d686dc8b6f113c04b83a10a4a125c2db462f93260d7419e8460892f0e944e784f886e70dcc367401b8252006a1b9c133087e04a4227837300372a5c35f867b0d8e079400d437386e61b3a22ec3a509ed0dce317845d089e025c099843d0d7e19ec1f481e5098e188c31085390bde1d1424b83730a4a13dc37e85b686e70dcc1db84f10dd21bf406e868d07c60ebc37d43b7876e273c107868c8c5f117404b862f0deb149427d464787d21f8a317c45d089e025c27086bf0cf60fa40f284c70c4618842f7874f0b1e166c3a285db00fa13f423483f9133203cc317868d04ca08ac40086fb0ec21552317c0dd00fa0f4403b80a1005a0a9c47083648bb71ba427e445d889e025c37f845d049a16de35f867b0d1a0fa44e3445d812e0e8429283a71099083e132822b035a083a227c6cf012e04cc21f844f0a4a090c46e84fb04961314310874515560acc1d98a64889f025c099843d087e113c0f989f2825f00543cc8253038e07340978093071a1174074444f8b6e113c40e85db118a191c462835900160dcc1d082e90dea0c94278862f12dd1bd617c82c88bb70e8427e846912c225aa227c3a10dd200f422784fc8b6f0dcc0ff803901ba2142227c3a1124e231427883b786b215f2198c4fd14c200e437442f3952e1afc32a86c703e2006e00d8736848726c4493417382ae287204bc0970da5046e2ed839c81af055c0744097812e04cc36786bf0d6a) (ReplayFast.packedGroup 6 0x22143cb88b6853b02d41c9849300920e4c12b86390ba6171c47883930cf61a6c10b88970ee20a741b783b510d9124e00180b3016a0dec26e81df092619ea202c86506f50c8e53588ae816b000c05a82e30f9602d2171c37712e502d605a80b300060b8c2b88523126d0b8e34289d70d2619bc1d9853712f2193a0bdc37712cd03e611786730e5e1aba00dc6510cb20e4c00d40b5816a1ddc05940b581f2275c34280b30cde25e405a864e81f302cc0018777045e25e407c817b01c624744fb848709a621f415584050c5e1d0416482ee82f7102c204829b08d22a0427383930c72171c0bd40f980060b8c31c85c70f360a6c205840702ee124418c83230b72290c07c479b91e205ea3bbc1f7117616b2249c77710e62a02167c205117502ce36886bf0f6a02cc1e88003092614743cd82cf0fdf13741ba85ac892702cc1e88003034a0b3c00181a5092614423e5c1f70b591e4611781ad0f211ed6059837100061ed428e879b09b91ed600184d68e5f09943c840b38da21cbc0fb86b5000613743da837701651ed62d6872f8d521afc39787b187d21ad2397c7b10e5e1a323d8c39300d11e6e0fb81fb14d11e460f18033117a02223c7c6fb10ce190a049c09300751c360fb870d03911dd600d867e83570cb40d540c183f615c205ac2570eea23d2034c8cd04ad006e1d983d28007000c00d80c100d202d40c9c51900f6224428a86ef09ee11f43ab8811130e025452040b5803601a406080030a3222441f386ff09ea02d2034c01b0006030428c878f00d20e843ed888d02f2095421e80950f3501a63c780c10f22006c00185190dde01a427b84fb105205e40c9848e80d3006c00185190a2a09ec377819d0dfe01a437f83a7033a1ba442b479b8a321bbc27b845907190456333868d0cf620240f081ad02291e4606080030036146428a878f088221ac12f87668f1f0304001801b0a3214543778243130e0d0c3c683a50ebe23144b580030036030428c82430dde14544c383430f1a1d7c3c781f710491e3628c851509ee20bc2fd475f874a1bfc462817709f11d1e04a8099103e0e3419b83e48183000c00d80c10e2b10dc2ad8a688d2b224403d88c48ab70f9c0fb810312ea178c20680390ead041635f86b507d21a52060c0c10036000c2ad843b03f61ad433d87150a3e041238ac6bf07d21a340d686959426193610b87ec8ab71afc2ad80c181821afa06cc51f07421f6c27b88c506320c7406c85b8820b110c4f940c18182006c100843b0d6a0fa400d80030d36085c2008105118a094c1d285fb05f60c5c28f852e8bf7290c34e432b82ee071a0afc51f0f21030600d800302be1a343698a97100219142e985fd08ae043c39885eb018200fc02385a10f1e147c354415f8036000c12184d100fb090c3a384830dd213c449681c901c600e448e40038d7e006c0af8435065610dc03e85fb0a3a110c00186d08bf71b4400d807d02be10d421b85fb0cf5121e24385148bf71a34333869b13be202453f81ad03c218e42c4888f0b8e16441f78031006a0a8c44d432b80fa006c195815e8007000c33d432b886e29a2001c68d0cce1a6c001865482bf057c00d807d0656147428884930876156e35a83e90d1a199c33d81ad10d1124e35a849507d21a3434d867b0ffe06b444a432b86561b4435a843b0d1a199c4ef867b01e207843bb432b8c9a1b420afc5fb003610ec03e815f07a21b44167c68d0da61ad434d867b07d20a940d688670ab6124c167864308ee0c2c1cd875f065517ee03e8a688b971ad4308869a89271a3412b8639128a19ea11ac3230925057e34a86d2822b172c32a40f98f6a145a03ec6d1022a006c03e8437086a07dc07c815f0e2a25d20afc68d0d8e199c34d89df042e1aa41f680a90c72171c2e985fd0b1223c43b88739082e06c40af40f987ce03e208ac235003601f421a811486270cdc189835a822b1b4c54b81f70d8e1a6c10b85dd07da04142fd825f022914be5098806846b006c03e813787ce07dc07cc7b113c901f6368807d046a122c4cb803d0a5e1a3409b86bb01f21e323c8c3710ed114be00d834d0a3a14443da89870e3e0cf429782010e2a27ca297c4410f1e0dc44f14137846a006c09b86d2846b1ad403e801b046a0d3428e8487950a144211ac68d003614bc100843b07d201f4369869b042e0a94200822f04ca1e441ba84871016125411a846914b2118c235816d11c51e4610089f2820b1d6401f81048a5f01f400d844106e214bc28e87688a5f006c346874708d208d61f486d3046a26744a384a1093e0ef431c86e30be2162429783f68e8f048439885eb0182294413e407d80fa1b4237ac1f7127a1d642f58aa901c60114412407d8d6a006c03e8997103a16dc31c85f107f203ac0fb81cb038e00b411484eb0d5101f600d807d0876193635a80b38d36277c152880f015101f6346864d003601f435d8a2103ee29e431c85c706ca00b40e581c901c603fc52c85eb09261d0449e407d803607dc1f4866713be1aa405486390c6617c42e38889016623c41b282a1005a25540e581c90a8e03fc52c807d0031193600d86950876193234ac6b50a02277c34d8a130e0904de0fb81370d8d193628085230be707dc3c785ad904a038c48e44878ab616243a34003835a000a22ec1e1035a1fba221c3750f21100615281c9038e))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c150873900ce14b437185bf019a0ed41a883d6812f15ec2e5402f903a14642e388990b2217c435f87f70cce0cec1c784fb04521fdc33383f7012e0a94017832d0d350cee3e085cb065b211432a41ab892e13da0aac67b02aa06ac36841558da21ad4261802502aa1afa171c377059b10ec4b341558d52277c11f82cd0c7226fc27686c708d20acc52782d7004612bc0aa42d780f20f1a166c5f10b8e15fc2e985fd11e223d43e98899112e0a8415286550d3607f41bb827303ae137401f843b06da245c33383b503c2167a159c2fd095a1c8a0d5c6a90da606ac35f4235802e08d212ac98f03b906ae1d983930f7218e4319863d0b8e174c3a285e9112e03040d541498d1a052433d41c18a3e07dc22185ac829301f41e083c5075e052437d86450ba607dc01188ad03321ff4398414980fa0f0c369411587261d3c3aa893911e102ee21c873e80d311f408186f30659009636786bf0d1a01a41f683e900fa0ebc06180250c2a209c05d811502921c5419686a70d9a095415941498c2a209c1d786bb059a1a8a08ac07d07d20ebc29181c1034a10d409b852e817701f40a48571109a19e438a832301761232012c07d075e0f2c1e6811507da19cc4268679004605f4012867f0a320cea012c22f072613a431c863d0b8e174c2f4836506da0dac0998025118d070635c86bb05ae1a8a034c07d075e030c03486a50d1219dc0e086150d8a209c166c6fb04ab19142e987e90b41070633b811580fa0f2c1e6811480d31a34061807d00d21854413867b0d521b4c3ac82650eda00fc47e864480d301f403483af0a3219ec34a81c10d2a17ca0e0c57b06f501a603e83cd079601a408a867e80d301f41e683cb075e01a408ac1f7022a008a034c673004608bc1c9817d09d201a431c863d0362174c2f481ab86d604cc46341498d0219cc33f83930ee9045613c88ac81f307e450340c38d9e006e171801b01861a3425f83c307820ebc0d980f90742147c3ed84f7045205e441482550132045436286fb004e19142c887b70ca60dd44228a00822b0fb43d8847d0d8d03e625f83c307820f141d780f900461b14361817d12fa0f4c4ce850907320e6c32187550b3622841ff854f0b0e052207cc3af07860f041f483ed01f21b4c37d8027022a191421b85d30d3e1bec3218755128e11a42038a6b10061b1a08acaa10d2e1b5c28440f987d20ebc1e184bf01f21bec01386450c8610ec2c887550f62045411587b712f2195a08ac94708d203f420440f98db21aec115843512f2124a061c68d05c6006c1e183af0185006e17181150d7e1a3416681b30ae20fb41f4801b01f202ec35a843706461b1a07cc1b3090e1b4a00dc1b30ae20fa41d78523003602ec26d81aa803712fc0d986d10036070407c41ab8d721aec0d586a2859b0f341e582cd0a320fb4011851306761b1a289c5191312207219dc47d095e294428942cd875e1b441f486a9038306cc1c982570ff218e42e385d3059a0daa08ac6bf0d1a0b8c1d7811501871e3c36940bb86ee002c21d833b079e030c05d8840822b0b8c0e083af022a06b42a089790c991506368851910d60dee35a869b054a1dc438285410ba104560e086d10a321cbc44882290e5e14641bd81ad0366195408a87b7071e163427b847d0e511cbe28c837b03661ad433381150fce1d2a26dc20510710dee0fd857b06f6136a2bdc43b126d15062f7886287b3175c2a0858c83831a341ec86a881ef151c2a585290af600c40de81c103c203da317c50114a5135626a8a6c805706bc015400983c600222aac3350aa91546009873489af28e456842bf857e1e2205ec0bd14b9027604e88a482230e5448f406787da0442032c06500cd113e257844e86070f0c3d6429586060a52269c17912510f660d68393119a1ee2131c263019a1d921adc47d08110b8e03e86ce832700d41ca888e82670ed406683d881b300c43e989cb02661542060c2670942142a059c3b3107901f600180b3018201f428f83a101b21f6c27b88290dd2025404c84d7071a0f941b8810585fa0d6a03ec0b30182064c171800306460414269820300f9134e05980c103260b8c00183230f960416082867a864711f4203832308110b8e001872f05c61f2c397448d88fa101c155862f08fa101c15588c10812038c48e89f709a60394177848d068e0b22397c19300061cbc0bd8a688e5f1cbc243c4870d190cb623e82eb82061022060c0c101660bac28f8193000607f426e83770da61afc354868d065a1a6a060c7cb0d1a0bac059851f032603044f985708e5f064c36946af89e2213c46244f582161022082c68d035a0412243c2650ecd0bae0c980b300060bac0d284d903f6022a175c3a101b21f6c27b817910521d1c12a41938166146424380b30a321454377827b0e3e000c26c89f710ca135c21e898706f60cf417586af112201ec0c984f511811abe37783430f5e1e3232cc319080d1336084896a816b040c49740b38da202d400180b303ee1fba059c68d045e133400180b3016a19ec3378493004e07ec4f94493835a124c32c466f86ea22c2266c0b50a3a000c26c81fb09ae0d341ba827b0a222a144c3833d06861334328c38f022913361f284cd0719193e1328790816b1b4405a86be853b15a402140b5816a02cc001829d02061c9a14ec68d053a1aa2249c03303c6) (ReplayFast.packedGroup 6 0xf8202bc0df07820f14148403d86e2110c33781fd0a3e07540eb81ab0046210c16883c106ae08a403b838302220f84090803d00ae265c35a86d305d22a5c15a86d109ce05ec31c42c7865a001402c82c703560dc4023825508f2181c1c1838906ae0f8219bc04102210cb64bc8058858f0e841634321848e0864269831907190bb6110821f00ee1e8209ec01d0042065c4c08227043e1dfc09e42918c2611e20a4c04708f1016600284c300b2006e00d814880b30a440028059078a0f04309881708f10a46002829100b10b1e28f89cc85230f141e081fd004609bc456423b84761be42034055926601541c64059800a037c02c86d105220bb425a89970da62a5c163825f0612141c0fb86430b5a1d54337832d14b50b1e168838b07060b1a168c22701ce09544ab81d4858f0b1c1c6807705a22a541aa80190296087c114817514b6016c31c810f0bfa115a176c00501be0164368815705da097c40b82fd1266119c23484950642141c18e864303ee1d542d684e70cde0cb611489e708810c8636286a10f0a1aea18ec5070c861d5444142ed800a0f1c41d8077071624cc08885eb03ee045c2d684410cdd016600280590dbe0e7c1c1814b0202089426988b8854f198c36f4059854e016400280df04be0b1c25a881705da01dc1c58219152a0d5400c8101146622e423486d306132a5c44e850685db037c1c68a6b066e0be417680130296040411288b90c760442176c0190922101c20688db01ca02641124059854e12d414882c7000a016403b838b05a22a541aa8019055a052c080821f02f21032168caa908f207f44834059800a0e34113815101ca039c01182550e4e075419b804700b2236a153c005054e0e8c36f88cb07a90a9e15380770716232c49942a7871a0bf415340a7814e0a2a153c817078d0a4600280df035508ee2058177080d06ae03c8271044e1e0411086df02ae039c3a485eb002a097206fc51f07421f6c0d5824f139e0c7418b83e507be28e41ba80de846309cc28a422388aa1b0a0cac1950449080617782ed06360d720e8c1fb106d05ee2fe87730d7d055627e8325139d041e1d386ff0eae041a09bc175021904b60ab81211266118c0ea82fd033a12f208dc177021904460bc825c819b046c0d5405580ee232a017c07b00450016066802f098600940028111025a122c0fb827312e21d6407380e303a21bd41138931104a0f2c17c838300aa1c6c26e833d12a104ce1398290825b092c28c84f909f620bc3af899a8223033401781110d521b4c4cb8a970766141432187550f9e1b42088c0050986009412580cd096a00bc0fb81c701fe039407186ff07b624d411287310ef60c6412f8817071200fc18e834b056a0dbc2ea85d30bfe19143698a970222288c3b98a1482232a5c28540cd8986009406680d78566113c0118a4f05ad033601784c3004a0014066852301ae1ef42f984691432080411481cb005a1aa427586d081af130c0128005005e033429180fb0be503360ab824b126a089403b86e913362a3c2604041802a0102059c40908160c8431d804180261242017c0050986009402082730eb200fc0fb8971021e02cc01785ad01c61bd405a85e3108625e41e583e7005a08a438d840d092a11a406b80cd0d49035e06684eb0d85033620c86010b5219aa060c10301ad02ce0fb8137016901060208005005e148c0d284350a5d0106002802f0081025e12389310392042c01c8018808307dc2d68523026e173a017c1f70ab602d2004c3850445001635f86a9098600940028009005e125402086d10cf608fc1c9871b075e14dc32a897909d2085c40686388083002402086d3093e128433d83b307261ee429b86390c7a171c2e985e9112e168409988188083130c012800500121b44017c495005e1b4c54b847d02ae118a004c6a90cf6001400480410c72130c0128545005e1b42004c0410c8a00243ea86808013010400486450c721f542a286d88013010432284c3004a1b4c50980b30a160024363404d857a1672020c67b0d5203042e98005012e174c2e380c10ad600141f9865514920b9450987c100821dc402683910b5d030633d84c3004a001406085d304e625e40fe81d7042e2052060c4c3004a0014354802f0da2171c47a8654812f284c3b889790d3501ee1e682770a2900be28c8007912201ec4e740058cf61ad401781550986009435f8a1307d2001433380f1000e1dc449d872a800f1aa436986bf000e191405986c70c5e002612f86c909061432003c0f103c20fa42f885c70afe16442e983fb0fa624442d082a1006200cc01f852d0caa150c0fe800703b2043c0964005805e1aa450981110d7e0fa436981290012168c2f3864501661b1c04b82170d360dac15282310ba217542f7874f0b6a0fdc39587c705a2059c0024097805e284c35f86d301821aa40aa84c3004a0b2c04b850b093e0b8c32a80d310ba0c2411d80ca812f10ec12f81fb09ba212c36481d706ee1bfc17d8a70801304a42e987710d36002421d817b0ca900be35a867b02aa130c01285190356046c234802f0d5100262e3856b0b220022017c02f0bce207428c86bf0d8e025c1c784fb045203342bd866703c203c43fb85f70b2e070c43588be819b14641bd869b075e1e1424a86ee812f184404b86670fee17b42fa85f90f0e14f444b86670996)) (q (ReplayFast.packedGroup 6 0x22643e9836d0e7207943ec8329019600fc11d865501f2199a0e2c6cf03d612cc10e81c5024e26920e2c4c50c421b1c33d86b5038a1a3211dc0f112220d8450d411d8866047210ec1eb043a204c0124235898a1ca4310421f8d361efc35a421d87960f3406241eb84ea1c5a0ebc279146d074e257814c839710e44f4404b8d5219ec32a852b03d6034c315856d1202012a0e2c3eb0abd06a6348855f0cfd064634187ff0d0d05ee0fa81d682eb1d5c00c84fd02ea10220afc95f098905560ff873e808304844308407008208ea0a5c4b31249047608e842481a30344145413d84f2276209bc3cb0ed504d6254846a8203047c0fd89831065037e255846680f7001400480df003e0f3413b807900f620fc1a685190442089c0bd82c681bf00240028273024a0cbc4b889af0841031601182c5096618c2031c2030bbd00260318009000a0e2406f801d018a089c1e380e70976235206fc02302a2089c157819d085e02ce162863080c70024002812501c10026002800900c6072c06f80b3085229f42458101026a04dc123811b03ee0e340e381c901fe12da09bc2f90f0504d6002800900c60404059842f0852072c06f812502360e3403b8135043a03a407586d10cf6265c37386390be208d209ac12503aa055419c84d482031b7c1c1814b044a05d413740b3800a04b4031c005016610bc162815f0202018c00e84bb0fbd040600280b3085e0b140af80e3084e0a440d440b382be0014059810100c6007403c84bb044a039c210410181c603942108291043d02ce002800902be0744162837109ba037c0598101048e09240e2892b073e0d6403184d710c20bc2080c101026e018c00e897a820304644d684bb032218dc1488135027902ce004837101be001405983370812101c08081d305aa1b7c04c83e0846b1ad449f823482bf001440b815e858f216c40f801510b1072e17e81ca801300241638005024a046c02b8429085e072c4cb86d10d6a277c27286390b8e0d8c152869a839712a43914009801200140e582c7024a015c2188429085e046c168821d04320e0c07484fb09fa13440bb810d0d6a1b1c1f584010d350b461c683a50dfe273c0a58224858f205c00442af82921c0438f84208523067425d41cb937208340ab84fd044a01dc3744123832e12ea08dc343067e1f7a004c11b0042007c0048005024610bc16187ab067a072c39087af1379072e08d800502460b0c0aa4123824619b41c18221044e216c0bdc0e70bd5048e08d8009000a048c157817b09160a440e5886f067e0c9412382ec85230024002811b0246122c15781cb10de0cfc192838d00ee00640a5821f03a609be092805a846b192c34c417b800a046c0048235067e0e340bd824b05d905ee0968431083a05ec27d825589a2075211ac11b03970554002417b849a086c4ac4155824a1f7c41881d506860d12091c4a90c81046e08d8009000a05ec11a8155085e09540e5812284ab0b5c0d5c90f004505560bd8155058a00140d581cb87061c6425d4155800a0b5c0aa417b8236148c002817b039610bc26c8123097618dc38c815100ee087c0e281d283a3108c20f819b0975072e162835f023600240bd848b000a0abc0d584bb0e32054431b80770716087c192879282f700140afc2d7026219020aac2c5159604c62558022823719b40af8009000a05ec08d842f024612ec0a88637043e093449a810c8247108409180e70262008a08dc00502f6057c004835f058a0abc0d584bb0e32054431b838b02aa24d408d41ab884e2b2c0738130835304943ef883103aa12ec0fe88ee82bf057c002417b8d92120c17d84fd03520e320afc1fb106505262118981083d00260028429001204b60928056801300140048523025a16140a440b38852040c059414988520524490801d05ae12ea096c0050852101439e403d858a00f43934009800a10a4004801f0042015c08882c313a60cf408c89bd0556273c421412186860cfc20f411181c61c9a02bc421068e108a004c0050852015c00484290cda01f600d80770eae101c02c84fc8013033423e835b00fa13cc072800908c901f623e88a9080e016615589ce80af0014214866d0646006c03b875708120b1401ec0e30845006e1c6881f062a1962002c00500360f0c03e82730699006e00284c3007a006a02ac6bf0d8e013e1f68450807b00f4002805906e2057c0fb81ab0b76015412f881707820d5c02b89970da21b4c0fb86170c861d5452d84e504520e3c0e381c907c2038c304804f0e61015e00283c103ee0bf42d6893302ae0c840e382250392038c1c18731009e0f8202ac00500b20dc40fb84dd03aa075c1768247073e0d6407188250396013c31f88da807b00f412f800500b20dc40e8812d02220154090827104de008c12f82fd00ae073c4998157023603a202ac00500b204b41b881d1007a09bc138825f086a0154369800d0c2e19142e3867b00460d5c178829b148901560bd84810dbe008c1e082fd00a905ee204893301ca2592096c059000a00f4137827104be25e422181fd0a3e008c02b81218da6265c184405785fa1c8c096849508d21b4418e86d2807b0b1c0028059007a007402b8047146d04461b8851f074213ec12789cf06b21c4202bc1fd115900f61b8803d00ae06ac01183c106ae011c12a81dd00ee181c421825d0cc6) (q (ReplayFast.packedGroup 6 0x1dac0114017808e003400280210a1e005c21787aa802f003403d8021008e143c0088005018a008c092811b00ae26b426784d1001e0764025801702b22704074810d039200b41c783650b8e18e441186d080970e342fd80910179011e00680050042031402385168023031400685190a2a09ec0068005018a14643b580b4801b1b3c00880c5001a012c256881a80970314006893d13f50036008800d009611f43a0404b8022012c006805d0d1a1314311874f0c421e1c31485ff0b1e17bc3158067088e1aa435f86b50cf620241f481e5035a226406c87c280d311a43a0406785fa12b400f834f08ce1bfc072806585ba290202ec011001a12b4062804b05fa145c288825f003e214c23386e909de039452087df05ba0d0404882b505860de426286210f0e0dbc01f80650ecd003600880c500960084028800300ba003423e8323080e0aac460850f00a201a4001835b08fa0c8c20382ab01c60a6c3ca838f115205d401180750132031c0ea80fd040d003601089b3002203140108051098a188c315856d0c5217fc2c7804b00ba000c05282c9016a1ad424a87ff12b6043c0ee81d5007e01141be800d01a6264c17d845f08b2096407482e701d61f0c033867081a7083443c400d83220d4c4c281f3001902d60108022814b031401080510d7d019e1c0879880bb031401089b30a2d01464d9883e8097035c008402580360e3440f83e7063221ec113401180220314028805d00960092028c4c5014a0144062805d000600443118629023a1d542ff82230b6e02d416f839313ae21dc1f68947036204f403382bd053601342248558816b1d542db811506e5029600886d080cf040c205405f9366145202ec011018a149c40d876b0c91014600880c5009709cc4fd40118d9e1b1c02586bf018a00841f6814b0d520144346823500ba097c0018011020602d42a881cf148d00463468003064e1ad4008805f0ccd004626286230bde1f341f685a7036218b429f86290bfe1d3c0f78145010a00442e080a500ce0a7a052c6210f0e0ed447480a480bf07cc07d811712d6246c09d405d818a1a3400f804b098a18a431085ff01a61ca2028c0c50096052c00f86bf0e3609cc24a8347067a014433d87a90c5218ac2ff856d04e61774525869b021e25c40ee803f05ca07e402e805f05de0ba41f3843e8297031401089b303b5034e28b87c500e5014649a80e700e5012e062802100961aa4367868d0d8e064c0d9814b00a21ad433383eb03de253c36e86230c5218b40bd81b10bde1d3c0a2853f01a612c428b825f010a151c29985290ac60a843ca861b0f4a0e3c23487e5006d034e4a7862d0a7e18ac2f486210f0e18a40a286230c061d3c0bd81ef07d61b744d98517092a008c05181270caa034c4158199010a21c40f6419984c2082c371871d0b56152414a808c83271044404867b03ca1ea40d6819304c6188c31086dd0fc21d3c2c7878707d60fc432a81bd0d6a052401886670a5a226c2b385b30722010c1b1891711560dba0bdc7d30b921f32052c62b0bd218843c383b506da02941ee414b80960084092810301d215440ac41498db6047c09c8a050e4904e608f8a08824f01140bd405181f61d4c08f88eb12d607cc4128051123604e2025c0c500421c6c13984b1004601e43ad822701ce20c402286cf0cf61954019804a820f046402b40cb854a1e92023c4b10045008601081270009008606281d3018a011c09380210dfa053203ec01d004201f43104047818a074c0938047004a1314310801d00420314346807d8e5205344c0827900e7075438581dc808f1b3c0238275018a23e40cb8935092a113c104812702fa008426286230c5218b43a785ff01961afc02686a90d8e19ec1da83b107da292c2ee88990a9a104c34d857306d201f4039802b10ea199a065c4c50c421e1c13a8ace808f09d4227812702fa0074010881d098a188c31485ef0e9e17fc0a484951302065c49a80cb020e104c15a897103ba011c55f805f00ba10fc1008216820f1af435887cd020d0526062814c820f1af435286b10cee0ed41d887d911321bda065c21d0596032a03ec439020e01f2093c9ed018b0f2c1e680c5004503c62148148818b03c406280050296243425781270842134424d414b800a0f341e58199055e234c4bf40c581e203141d7844f004a1314310878706da00fc0eb40c5829603c4227868f095e0f2c1d7812704f2109c4ed82b50d6e03143348aad07b219f2062c0f1024e12bc21083cd079610cc062414b898a03c425783af0c421e1c1b582b50c6104f634286ad06e6251c4a983990759047631186210eaa088c08e86a70cf21514365411d87da06a408e839304ad0476339855f0d0903c60e281eb00f6001436386b50d1a0fac0a5823b0d8e1ad41f5867b035a047433380f10bae164c09e87070a32265c1fc411d89660ebc08e82b50fd9052e34d814b0cce08ec404845d0cf507ae00284b303d508ee0fb849a83d710a44cf414b8862052a0e2c1c503d60f341e583af098a18843c3836d007e09e423c421d898a18843c389b6838b07140938279155907160e2821d03d707ac012421d838a1b1c33d86bf0f520fb4310855f03d61a3207cc90306d9036606c87328197131431585e90c421e1c31485ff0c46163c3a785ef103a05f413a86a90d8e19ec35a86bf06d6) (ReplayFast.packedGroup 6 0x12a401b89810ac2028c2b24087800219ec031869b040622d446f86b5001e0a941b1836713be00b446b8253039100060d980010d6a01d6214804b00061b4c00489ff040a217c16783750a460096191801a80030004152869b0366000c36982e3010d00060d9804b00061b4c024836700620094368851f0d52284c004868d13fe06b440482650df60b8c3c586450c861a6c15b85d30b361684000821101560a72012c1b30096000c36984e10a460dd4004802513fd012e0fe894d09be1ad434d82a500961b4403a867b11ee110c3544087801227fa03ac00300961b440fe894d0d6a137c34d82a50da61da41ba86a913be284c47885c30e9e171c3a285e50c72021c00482130d19012e02582430035012e06c80030da600f603d89fe804b081446f401d8052001200dc01b0dfe0094128801c804b0014014801b0742038a00ec0ff0095006e00d801d03fa00140018009024a07640ea8045003e0b141488aca803b22cc002401b800a000c004801d0852006c3ab817509fa102408188288037001400e8429025a009400e8005085229c401e801b00ea0abc418403d800a007401e84290006185405e403d800a10a428f8307007900760028025000600243e588930a3e007441784fd012a0e3430a82e101ae022a00ec00300121f2c449851f004a022c00284310006002400e8107023212ec4d640e7802a20bc3cc401d8006007430a869c804b000c00280f1004a039c27e80090f9620a2078c0e709ee13440028431017216b407140e7800a0c6401284310852123c0bc84fb0a3e134419580e38006002404540d9840a00aa06bc1191359034e3328a3d0cbd00e601c82f2801b11f4493873b0e5a027c00640cf891213d2063c20306ea22d200bc349002d014602881c6818b07cc4c189fc8187038c20d8408817f24140df81c3035e08f446740bd8fba24841a384ba8173147c27b40b7817202dc0ee40b586e2148a058c23f0551007e00f8a74814b1f440e480ff04b50246250826b0a0d0206216873e80ff12a409840578842015c25d407d8a0a0634284404180821d5c1d5824f09f501ce23e84f7080e0c7c4604069873211c42724067819e0602009c013029e26ea032c31b063e0f9202fc12500bb260c0ea405595760062028c10b0031011e071822c80830e8427b402b88621362014c4310201009609082fe804300643ab8834802f000c1e740118856101a006c8cb13c9000e001800d078614740028137002e26cc1a640038d9e004400683c30006262c008800313120092001c011001a146c00182b30d1a1b4426286230eaa01a44a34003801a146c00883c301ae00a400181d30d1a1b4435f89b3045e145c24a80230082132401086290c4218b425f85ff0f0e14fc20a817f005501060f281f10cf6049c32a4021845e132431a86dd0c4611a41f483ef0eaa163c35a858105d60e6433d81bb02ce0082015c00d0792125413d80a307a2140439c84150bc203e2014c83f04f20142008c0110d9d009600683c300bd0046363802b004a003400883c30d1a08bc01481e503e207bc33d86550cce010400180470f46296a023c66702aa1952020c4e113fa052408f89b3132e1ad452d89c907d618e42f8821e80530034346822f09c20f4428084c90c6a188c3108469132e11c423987550b1e1e1c2c08953071e151c2ae8041064e017401486bf07da0af44aa40298d1a12c401481390cf6011c3334041845e00341e189b30a2e12e40208667008e19ec01181271062040c53888610819011e0d6855f037a00c44bb4041829227f403f4029803e040c08d8064804b1b1c01281df03de04cc3334025808e003435f83ed07a200ac01283270786140426486dd0c4618843a787550c061e1c4a98041073209cc38d82f5092a0154239854b0a8e16c42ae805d05760af4014405d86d61fac05883be80ab18d402a822902861baa020c4e10082183a023c025096200341e1871a8083132431187550ec61714274867b005a08a44a5402f81aa0a3a012c0110056008c270800d078609dc03c870f044e08a415380e7004a25c44cb81df0c6900ae01586d1001a0f0c017843d00820044011800d078614541d083030686290410c87da805f010400683a1078604dc01787db12320e3418b881e808300341e18515074202fc52183170e9100be09b8011005d00ae006851b0da10086115823301ed004600683c3002209e428a401789661442008c011002e008401580c30cf900ae00683c30d1a19ec03e87a8804300341e1814d033609e400e8072802f00341e1814d0336065c13c80110a360074375897103ba089c039822903be00fc037807704ba056c36786d109921fac311862d0cf61afc01582bd0eaa13a412288d8802300341e189ec801b0314010800d000a005c253801102d6014400282c300b9004600680c5000a005c008807b004220fc028827b05fa214c2dc8134802f00340028011002e10a4020807b0042011c4bc89210962019c13d81011062049443c85eb0ca1019e21487ab0e4a03c2023c017001a011c02ec0050852044402b4047801a001400b84290079005e00b80c510420034008807b000a017421780470a1e1f7441882b5007e1b442db80810c7101760068017003e0014023850f058a049412a87dc809729dc4cd4047802e03140974017802e00340028021018a)))) (q (q (ReplayFast.packedGroup 6 0x2343468031098a18843a28801092a01840f781f103ca199c32a867b0072120c1db40618062023434681310d36131431087450ec22004316853f0c46166c3a785ef0d6a0a943cf844709c202143a883bd01960e84030802d097e0fa42518183030e0a3c1448215019208a40378098811b00c4056825f04d2099c06c884b099218843c380a10d360f4435a82a509c20ae43a8808d0a9a17641ce8301139e04dc00c40ad8062028406c84c50c421d14056850681b307bc0f881e50cce195433d824b00720ea419840ad892a18b429f86230e9e17bc34d86b5054a111c27080850ea201841f486bf0e46230c3ef40a188fa043449982fb139d018635a869b0f4e087c33a816108f500c6363803100c2020e09886d300f6131431087450a0e185c24a81250fbe277415a801f01420a02030c3d109c201ec34d86b5098a0a941f586230bde087c3e6846f008f01ec06c808d11c100fe36386b507d604b2018c07b0da6131431485ff00622a5c54c40318062131201dc75709e204da018c3a1007618843c3874500c219ec34d81e500c61d7404e8047024a020c27e881713ba08a441884bb022200fc0be8121015a1b8c018852c813b0e84020875709e201dc049c221102e0f0408d838c80c301ec369803b00c2131431087450496185c12f822102660412030c03b098a18843a2824b074204143ab80770eb603dc4a5825f038e1e7c2838061075e125404e87df067e0e3201dc3d109c201ec26286290bfe024c125803b103a1b4c51f813901d6071c47383a101ce28c209cc7a70d35024e03d80930d6904b6376869b0f4e06e406540938cf6079404983eb0d8d024e26286230b1e17bc10f869b0f4e0a940b380d9062200d601a88e080770e84125813901ce092c049803b039207cc0e7812c827307d40e3805f01f600a2030c06100b904de03b8220826b07e4005413380ee1d5a098c6d304ca1a32097c00300f904b6014822c824701f427d40dd8be214e42c480dd07f1048620680eb0b49019603282ac823b118417d801882330ff40b280f4822f01dc0b74115855621ec11380790046072c3304111858a074420181250fbe048c074410d874213f2070c2f90649020e09280e102360e841c684fd0436273c07483550105042e303838c812f07d404b40ff8c72191407f4107878a0f04011410587421dea05ac185016903fe3f988fa81fb0c2c188830f0896244a00dc7450eba006a07bc0e50449024e12589350eb6024c07281cc81b709042a4403983ea00e205dc1ff017502c632d80b081af079433d400b801610cc08f80d701fa063c4194001800207a206cc00114f502f600082da8173000429040b1800219a203ec0010a4901ee00086ce80bb00041bf404d800219f2014c0010889006e05e807d0aa5003e15e804d01621292002c11f00b900060028003005201ec346800f0ae200043e5400f801e006a05ac0ff028d02ce47688c680ab0fa40f289cb003a03cc0d785030e2614b41498772808700cc0214039918a00e402a407184ca248c143856f0a920574038405183ea231401c8050814706bc29840a1807e20c204cc0a10bb500d6046803507ea02fa034c6d500d102561b2890506ce0c3415085470a6206bc43f408b823603da035c2d907c101160fa875b0126239a01ec4750a9100ae1f480ab00d9009e26486210eba01d437b4025939e0e84454401d82d20584323400f805600f4013800500f6007400781f7000600940458375008900960598024808b036c022806a807b000c06c86d2804f138400180b50cf600ac001837100f61a3401382cd0caa000c32786d2804f1a3401386d28057000c00286d3012a00f4270802a812b1aa41c980950c8a190c2e3875509d208a43864095800a0024369850904be009609285ea80371b44051807b0382147c1d0800500361f6c05c88290dd2025404c802507ca04141c6402587820f141c3802481471b44051800482030a142a340ff8b061b8a07ec13f02e2050207cc24112ba18d2023c0470811021e043854681ef12a423340f18c321392071c47308e2151a068c23d01a1037e084872d081d02ce00f827d033a02ca062c11f018903760da84c8816b001421781a5016a1df206cc07b003a27fa015c1fb0a4600aa06bc4330f650356219876e818f067454340bd84d22122058c4170316104a053c269014d02be1de80ae81571de424f88e4814b0d941b1889711a1028e28f8306811707dc09281d511921cc2043c3350306154a03ac4c90c461d541cc84990ea101a64a980690a8e1fcc142850680db1a2c52a406384d220b2025c2330aa900de0f180b0804b008c0a980de8013000c5094001800a000c0128a130002170c3a286d30df6002434640258002171c2e1804b00061b4c02483d106ea147c368875d004a031c3a686670012171c31c86b51216254c2e6853f0b861d1434680a904ca08bc37d8399077a151c2a485530aee068406a828c804b18e400186d30cf61b9c234800900ea1a3410786188003000433d8063040600941ba88df001e031c35a804b0a3e1a6c00182a506ce00b4036800901ba0292012c0010096000c04384cf006e1ad4291867b00c6009201bc04b010e133c00086a90006284c33d80630d361b4c02482a506c60d9c1ca89df0012006c34682650df61e2c32282b50ba6107c21185a1089a) (ReplayFast.packedGroup 6 0x99400a400f801e00c40118029004a0fa426386230c5218842f787450f0e002436e400f808a1b1434986bb07d208bc263889f0c4618a431085ef0eaa17fc3c38675128e1f2400d839b0e7200742a3860d001e2552022c0450d621a1c5508015898e227c31186210c5a00543aa87450a7e251c47d81690622182a022c0450d1225f4025404587d2131c31186290c4217bc3aa85ff0e8a006c4b1895300c6009a00ac2650d8100261f485ff0fe206c40578397012200240228014809b0e6c11c404b845e131c44f86230c4218b436083990eaa1d1429f82370df6200405380870511011e0d9803780f619ec01b8010808701e413883c6806f000c11f81e50dc2131c31187550dce0c442c7862d0a7e18843a285390da609fc3ae8089014e0e6c3fa826701f2059c2a980370ae9010623f850c807f0ef41368508807b1274283400180020ac201dc00113bd00e60008996806b000452c4033800202e2018c0010d8500a600086d8804b000435c402380021a4200ec4770079006e23b84e702ca0fe200ac1b1015e231c29a86e30b7a14b417b82988027214c0d5401180021b42006c83b02ae022c40b40098fae189c47d8189118d001e26486210f0e1d140578026800b214c16287de8003000c03d800500fa00040048011092a003406b84c70c421d143698801000d004623e84f70e76027c231846102da0c5c00c400980120014369801101ae004c35484c70c4618b429f86210e8a18a42ff86b50d7e19ec39b83e90e86163c3a785ef0a0e2524076805511321f4c2cc40138022001436980090cf6000406b86a9098e18b429f86210e8a01f435a86bf00261bec066868c8027128424f83b90a06034400e888a80130004002807d00120034039842d0ae2001e003868c80230004002807d048500263ce800500221b4c0048504802312540098001088e001403e86d309c2002437d868d098a005431486210c5611a407e853b0f0e17a4008836b1102035c15a847b084e059c0b1810f023e04ac3334015892a1ad420884c50c4618a4310862b0bde1d3c29d87870bd21f4c1b5833311020ad4213841f021e047c333802903de0b2c47f85490b660b0414b870880270014354400180f60014000879d0da600243554011849613e2000c00500fa001c002807d00220e9c1d289cf09f200441c78469000200640bb89cf039a1eec4964011800a01f4008877b09fe273c18086b501ae132431086d30cf6188c3a780010d52226436383b308de006c2a3401188d20044000c67b000200fa008c0050496048a002c07b0046004c0088031000a035c23e8015033e014415589e4800b01ec00280250da6079454b879d08a5009600a802183de199a00ac4390e060424266809b0d5e1d5c06f400583be10ac002865b033e033c02880150041004601880130046004423e8025020a02c432d81e10099004603d80310026008c01984b5098a18843a280110da500ce0ef842b00bd00c603d80310da5009623e8439106a0092018c039002600cc23e8023074204340188229118a1a34098867b006a132201cc013014200ce00980390105004600883a10066010201cc4c90c421d14009804100460e8400884b50067185c12f803b021a09344e783590556038408a4011813a0042018c359055615f2008c10d00b20042009c6d300f6004c01986b5002600c402184c50c421d142628623088e018c35583bb0d1a1afc25083e90dc6169c2d581b1118e14b415085590072057a021c0130f3a00c401183a100c6104424a84470d1a04c426286fb128618b41d781830a7e035433381ef051e1f7c09280c9084202f40354013802601ea01cc30505ed004e01886b5007219ec0f284c90c4618843a28043122a004c35f83e90e86252405940438d6a1324310878706661d14311858f0e9e018c00986bf09420fa405985530a9a155c2d382810ad202540d78042807300c412583a1020a00e42ed845b134500e60828485007100d63cf86230c42163c2cd874500962002018c0310da500ce0f3868c806301ec01a803107a2138436386b5026211bc23686c70d6a0fac34684c50f3e1bb431083bd077606c43a288010066011a022c2a10dc900d601886c70d6a1a3409883eb098a1e7c37686230c420ef41dd81b10bde1d141fb880100670a8424e86e4806300c427083d10046000403d867b03ca01ec26486230e9e163c36386b508de11b401a80a480030824000807b0da62a5c40e86c70d6a1afc33d82bf03ca037432387370c0a191407983bd009e02d447d400180f61b1c35a80010cf60fac09481e509921b74311862d035e04d43a7858f0a7e19543e38033054202fc48280a3036e1bc42c58066806301ec0828031105e11a412586b50d7e191c07588e71462071a018c10500f61b4c125803104be24d40728045038d00c623480230d8e1ad41f580310cce13143cf87e303de188c310862d077a03bc2f7874f0e8a14fc3e68507010a0402018c4330189008e011807a80270e84009402380621b4a009c08d0026018403783c50782093c03b81950045023625584a9011a0f14011406187420184046c4ab0952008c03c838d05f611644e8406f8dd20472030c01300731c8c17d89cf022e0062018c031011a1a3401c847d098a188c310858f0e8a200424a846114d6228c07587c3074219ec17d87988073)) (q (ReplayFast.packedGroup 5 0x4a005c009023e0014012891c8013000c0028009033e1b4c35f84c50c461d3c3aa81130c421d144a486b51216001a004c0030012207430c8129098a0b4c31186290c4214e43aa85ff0e8a03c404783990482003c0058014801f1aec005c0470fc5001600880010036005c011804f000a01640158045024a0a0c01880530432003a002c0010036013c0098005002e000c1e880490da6199c01084c50c4a01d416986230c4218b41cd82410eaa1d143ae853f000e14cc3f98063034200ba002c01b0002007c02a8129001600fc13884c50026188c16985ef0e9e1d54272808f000a009a00dc02d0036008c1698229005600c2016c00300360b4c26286230e9e165431087870e8a18a42ff86d30d7e1ad43ae80af048201b200dc001007201640168469002e000c369801b055600da016c03908d200a4025840d005a0a6c3d2403980061b4c26286230c5218843aa85ff0e8a1d744a980630d6a1afc23b806c805f15e4017401388d2004c01c404f84e2013a00bc001025e017c13982310ff6013c00b405f8da609fc354403793ca00da02cc097006d0156040803680a3209401b4047808e03d2027c127006d01360608036809725b401b40458bc600da01fc9fd006d00d612380368063071c01b402b820600da014c109006d00960f98036804707d401b401f83fe00da00dc037098a188c316853f0c421e1c3a2875507a2012400080970082006c28381a712a607bc0d18023015e007a011c4a1000d006e26286230c5217fc3aa862104d2007c06981ef0035007e3a286bd0eba01a200dc26904ce1314311862d0a7e1d5431089530eba006a00ac81d0d621acc12080ab01fd00260008005806e03ec0b94001800600140108005000207c432a4001806e000409a811f13fa1d4c00f80c7058a109a000c0370012042405d84cd000200d4156840c80131a3400480150051003e1cf83c105f20e32004c4c50c421e1c3a286290bfe188c2f7800f004a0024018400f8eaa0134007400987d2002200ac4c50c5217fc31187550e9e188408986d3001f1d143aa803f0d7e003c35a400980121bb2007c237005500160088003098e188c3aa861d098e18b429f86210e8a188c2cd8755000a02a436980450d1a138c02682650512029c038828a800b003c011801508d200cc0258037000a01fc06189e5078a02dc032404b801e11a401184c70c421d143698005092a1972022c4710d8d009e02386190d6a1a6c15182a50231008e00780150856008c30f84c6804700dc23482ea802b000c34686d30d6a04c4025400f8006004436986bf001e0fcc00a868c803b181c1f2401b804e15344ea80f8802b) (q (ReplayFast.packedGroup 3 0x10ac02e800b0dbe041c1ef83e30626042a005c00f098e18843a286230eaa254c13f86a700c61d74005800c801f00240038001024a0132003c0070da61afc00786c6800f1b4c35f84c70c421d144a486230eaa254c000862d0a7e0024003804102b6090401a801905a601dc4438168801f131c31087450016188c3aa89530c5217fc1f688fb015609a4006c5530dc6038c31286350732036a004c0090021002e133803c8013000c00484c50c461d5400680f114b608a40058001071e001401981250076024c48383890c0e20c400783e3102e0cf405e400f80660072006c0010012003c16982290019003e00080090086) (ReplayFast.packedGroup 1 0x1ec001801100020024002819f03be00a402840018da6001c007800900660004002802b024a016c074815100ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h45 h52 h56 h58 h59 h61 h64 h91 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u109 := (R (R (R Z4136 u45 45) u56 56) u120 120)
  have u106 := (R u121 (R u109 (R u105 Z2096 105) 109) 121)
  have u107 := (R u121 (R u109 (R u105 Z2102 105) 109) 121)
  have u97 := (R u121 (R u109 (R u105 Z2107 105) 109) 121)
  have u73 := (R u121 (R u109 (R u105 Z2109 105) 109) 121)
  have u42 := (R (R (R Z4119 u56 56) u106 106) u120 120)
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),Z1416,Z2580,Z3791⟩,⟨(R u6 Z638 6),(R u32 Z1590 32),Z2786,Z4062⟩,⟨(R u81 Z878 81),Z1905,Z3211,(R u81 Z878 81)⟩,⟨(R u7 Z1118 7),(R u109 (R u105 Z2307 105) 109),Z3512,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1477 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),Z3858⟩,⟨Z682,(R u42 Z1701 42),Z2824,Z4112⟩,⟨(R u91 (R u81 Z935 81) 91),(R u70 Z1950 70),(R (R Z3312 u96 96) u120 120),(R u91 (R u81 Z935 81) 91)⟩,⟨(R u32 Z1168 32),(R u109 Z2358 109),Z3615,(R u32 Z1168 32)⟩⟩,⟨⟨(R u43 Z478 43),(R u32 Z1496 32),(R Z2696 u120 120),Z3881⟩,⟨(R u71 Z729 71),(R Z1769 u3 3),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4155⟩,⟨Z1002,(R u71 Z1999 71),Z3341,Z1002⟩,⟨(R Z1294 u58 58),(R u109 Z2410 109),Z3696,(R Z1294 u58 58)⟩⟩,⟨⟨Z569,(R u32 Z1536 32),(R (R Z2747 u113 113) u125 125),Z4041⟩,⟨(R (R Z789 u72 72) u96 96),Z1839,Z3158,(R (R Z789 u72 72) u96 96)⟩,⟨(R u6 Z1069 6),(R u42 Z2135 42),Z3412,(R u6 Z1069 6)⟩,⟨(R u32 Z1386 32),Z2483,Z3757,(R u32 Z1386 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1428,(R (R Z2589 u113 113) u122 122),Z3816⟩,⟨(R u6 Z648 6),(R (R u32 Z1609 32) u64 64),Z2797,Z4084⟩,⟨Z886,(R u6 Z1920 6),(R (R (R Z3234 u59 59) u61 61) u64 64),Z886⟩,⟨(R u7 Z1127 7),(R u109 (R u105 Z2315 105) 109),Z3531,(R u7 Z1127 7)⟩⟩,⟨⟨(R u1 Z376 1),Z1481,Z2675,Z3862⟩,⟨(R u7 Z695 7),(R Z1716 u2 2),Z2844,(R (R Z4143 u56 56) u120 120)⟩,⟨Z951,(R u7 Z1965 7),Z3317,Z951⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),Z2369,Z3623,(R (R (R Z1214 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z527,Z1513,Z2703,Z3885⟩,⟨Z739,(R (R (R Z1798 u67 67) u97 97) u107 107),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4159⟩,⟨(R (R Z1027 u5 5) u17 17),(R u71 Z2004 71),Z3373,(R (R Z1027 u5 5) u17 17)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2418,Z3712,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z577,(R u32 Z1544 32),Z2753,Z4045⟩,⟨(R (R (R u81 Z840 81) u89 89) u113 113),Z1847,(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R u81 Z840 81) u89 89) u113 113)⟩,⟨(R u6 Z1077 6),(R u43 Z2188 43),Z3427,(R u6 Z1077 6)⟩,⟨Z1390,(R u57 Z2490 57),Z3762,Z1390⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1451 u61 61),Z2594,Z3824⟩,⟨(R u70 Z661 70),(R (R u32 Z1613 32) u64 64),(R Z2803 u120 120),Z4088⟩,⟨Z905,(R u6 Z1925 6),(R (R Z3258 u123 123) u125 125),Z905⟩,⟨(R u71 Z1146 71),(R u42 Z2340 42),Z3566,(R u71 Z1146 71)⟩⟩,⟨⟨(R u42 Z431 42),Z1486,Z2682,Z3868⟩,⟨(R u7 Z704 7),(R (R (R Z1744 u66 66) u97 97) u106 106),Z2849,Z4147⟩,⟨Z987,(R u7 Z1976 7),Z3321,Z987⟩,⟨(R u57 Z1235 57),(R u43 Z2387 43),Z3635,(R u57 Z1235 57)⟩⟩,⟨⟨Z555,Z1525,(R Z2722 u61 61),Z4024⟩,⟨(R u32 Z755 32),(R (R Z1823 u44 44) u52 52),Z3096,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u81 Z1041 81),(R (R Z2034 u8 8) u56 56),Z3380,(R u81 Z1041 81)⟩,⟨(R u91 Z1356 91),Z2435,Z3718,(R u91 Z1356 91)⟩⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R u91 Z1572 91),Z2761,Z4051⟩,⟨Z860,Z1851,Z3199,Z860⟩,⟨(R u70 Z1095 70),Z2266,Z3445,(R u70 Z1095 70)⟩,⟨(R u32 Z1394 32),(R u57 Z2505 57),Z3778,(R u32 Z1394 32)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1457,(R (R Z2619 u52 52) u59 59),Z3837⟩,⟨(R u70 Z673 70),(R Z1661 u41 41),Z2819,Z4108⟩,⟨(R u81 Z928 81),(R u70 Z1941 70),Z3291,(R u81 Z928 81)⟩,⟨(R u71 Z1153 71),(R u42 Z2346 42),Z3589,(R u71 Z1153 71)⟩⟩,⟨⟨Z459,Z1491,Z2689,Z3876⟩,⟨(R u71 Z720 71),(R u43 Z1751 43),(R Z2855 u120 120),Z4151⟩,⟨Z998,(R u71 Z1991 71),Z3333,Z998⟩,⟨Z1277,Z2392,Z3661,Z1277⟩⟩,⟨⟨Z559,(R Z1530 u96 96),Z2729,Z4031⟩,⟨Z769,Z1831,(R (R Z3100 u122 122) u123 123),Z4167⟩,⟨(R Z1054 u69 69),Z2048,Z3386,(R Z1054 u69 69)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2458 u44 44) u64 64),Z3746,(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u109 Z622 109),(R u91 Z1578 91),(R Z2776 u56 56),Z4058⟩,⟨(R u81 Z872 81),(R u109 Z1880 109),(R (R Z3206 u122 122) u125 125),(R u81 Z872 81)⟩,⟨(R u70 Z1103 70),(R (R Z2270 u106 106) u107 107),Z3472,(R u70 Z1103 70)⟩,⟨(R u91 Z1409 91),(R (R Z2563 u52 52) u58 58),Z3784,(R u91 Z1409 91)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1417,Z2583,Z3803⟩,⟨(R u6 Z642 6),(R u32 Z1593 32),Z2787,Z4078⟩,⟨(R u81 Z880 81),(R u6 Z1912 6),Z3231,(R u81 Z880 81)⟩,⟨(R u7 Z1120 7),(R u109 (R u105 Z2309 105) 109),Z3519,(R u7 Z1120 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1478 u125 125),(R (R Z2644 u113 113) u123 123),Z3859⟩,⟨Z686,(R u42 Z1704 42),(R Z2829 u56 56),Z4140⟩,⟨(R u81 Z937 81),(R u70 Z1951 70),(R (R Z3314 u96 96) u120 120),(R u81 Z937 81)⟩,⟨(R u32 Z1174 32),(R u109 Z2359 109),Z3616,(R u32 Z1174 32)⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u32 Z1497 32),(R Z2698 u120 120),Z3882⟩,⟨(R u71 Z730 71),Z1778,Z3052,Z4156⟩,⟨Z1004,(R u71 Z2000 71),Z3352,Z1004⟩,⟨(R Z1295 u58 58),(R u109 Z2411 109),Z3707,(R Z1295 u58 58)⟩⟩,⟨⟨Z572,(R u32 Z1537 32),(R (R Z2748 u113 113) u125 125),Z4042⟩,⟨(R u81 (R u65 Z821 65) 81),Z1841,Z3178,(R u81 (R u65 Z821 65) 81)⟩,⟨(R u6 Z1073 6),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3417,(R u6 Z1073 6)⟩,⟨(R u32 Z1387 32),Z2484,Z3758,(R u32 Z1387 32)⟩⟩⟩,⟨⟨⟨Z187,Z1439,(R (R Z2591 u113 113) u122 122),Z3817⟩,⟨(R u6 Z650 6),(R (R u32 Z1610 32) u64 64),(R Z2800 u120 120),Z4085⟩,⟨Z889,(R u6 Z1921 6),(R (R Z3236 u59 59) u64 64),Z889⟩,⟨(R u7 Z1129 7),(R u109 (R u105 Z2320 105) 109),Z3547,(R u7 Z1129 7)⟩⟩,⟨⟨(R Z391 u41 41),(R u32 Z1482 32),Z2676,Z3863⟩,⟨(R u7 Z697 7),Z1731,Z2845,Z4144⟩,⟨(R Z973 u52 52),(R u7 Z1967 7),Z3318,(R Z973 u52 52)⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),Z2371,Z3627,(R (R (R Z1215 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R Z550 u44 44),Z1514,Z2704,Z3886⟩,⟨Z746,Z1799,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4160⟩,⟨(R u81 Z1035 81),Z2005,Z3375,(R u81 Z1035 81)⟩,⟨(R (R Z1319 u89 89) u122 122),(R u109 Z2422 109),Z3713,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z578,Z1549,Z2758,Z4046⟩,⟨Z845,Z1848,(R (R Z3183 u58 58) u61 61),Z845⟩,⟨Z1079,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3434,Z1079⟩,⟨Z1391,(R u57 Z2493 57),Z3763,Z1391⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1452 u61 61),(R (R Z2615 u52 52) u59 59),Z3830⟩,⟨(R u70 Z664 70),(R u1 Z1644 1),(R Z2805 u120 120),Z4089⟩,⟨(R (R (R Z919 u3 3) u17 17) u27 27),(R u70 Z1935 70),(R (R Z3259 u123 123) u125 125),(R (R (R Z919 u3 3) u17 17) u27 27)⟩,⟨(R u71 Z1148 71),(R u42 Z2341 42),Z3568,(R u71 Z1148 71)⟩⟩,⟨⟨(R u42 Z437 42),Z1487,Z2683,Z3873⟩,⟨(R u7 Z706 7),(R (R Z1745 u66 66) u106 106),Z2850,Z4148⟩,⟨Z990,(R u7 Z1977 7),Z3323,Z990⟩,⟨Z1269,(R u43 Z2388 43),Z3644,Z1269⟩⟩,⟨⟨Z556,Z1526,(R Z2724 u61 61),Z4026⟩,⟨(R u32 Z758 32),(R (R Z1824 u44 44) u52 52),Z3097,(R (R Z4164 u56 56) u120 120)⟩,⟨(R u81 Z1043 81),(R (R Z2035 u8 8) u56 56),Z3382,(R u81 Z1043 81)⟩,⟨(R u91 Z1365 91),Z2437,Z3719,(R u91 Z1365 91)⟩⟩,⟨⟨(R (R Z604 u5 5) u45 45),(R u91 Z1573 91),Z2762,Z4055⟩,⟨Z863,Z1852,Z3200,Z863⟩,⟨(R u70 Z1097 70),Z2267,Z3446,(R u70 Z1097 70)⟩,⟨(R u91 Z1403 91),Z2541,Z3780,(R u91 Z1403 91)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1462,Z2627,Z3839⟩,⟨(R u70 Z676 70),Z1693,Z2820,(R (R Z4109 u56 56) u120 120)⟩,⟨(R u91 Z929 91),(R u70 Z1944 70),Z3293,(R u91 Z929 91)⟩,⟨(R u71 Z1155 71),(R u42 Z2348 42),Z3591,(R u71 Z1155 71)⟩⟩,⟨⟨(R (R (R Z469 u66 66) u73 73) u106 106),(R u32 Z1492 32),Z2693,Z3877⟩,⟨(R u71 Z721 71),(R u43 Z1754 43),(R Z2856 u120 120),Z4152⟩,⟨Z999,(R u71 Z1993 71),Z3335,Z999⟩,⟨(R Z1291 u58 58),(R u43 Z2399 43),Z3663,(R Z1291 u58 58)⟩⟩,⟨⟨Z560,(R Z1531 u96 96),Z2730,Z4032⟩,⟨Z772,Z1833,(R (R Z3101 u122 122) u123 123),Z772⟩,⟨Z1057,(R (R Z2060 u72 72) u120 120),Z3388,Z1057⟩,⟨(R (R u91 Z1373 91) u123 123),(R Z2459 u64 64),Z3749,(R (R u91 Z1373 91) u123 123)⟩⟩,⟨⟨(R (R Z627 u69 69) u73 73),(R u91 Z1579 91),(R Z2777 u56 56),(R (R Z4059 u56 56) u120 120)⟩,⟨(R u81 Z873 81),(R u109 Z1886 109),(R (R Z3207 u122 122) u125 125),(R u81 Z873 81)⟩,⟨Z1105,(R (R Z2271 u106 106) u107 107),Z3491,Z1105⟩,⟨(R u91 Z1410 91),(R (R Z2565 u52 52) u58 58),Z3786,(R u91 Z1410 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1421,Z2586,Z3805⟩,⟨(R u6 Z644 6),(R u32 Z1599 32),Z2788,Z4082⟩,⟨Z882,(R u6 Z1915 6),(R (R (R Z3232 u59 59) u61 61) u64 64),Z882⟩,⟨(R u7 Z1124 7),(R u109 Z2311 109),Z3522,(R u7 Z1124 7)⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1479 u89 89) u125 125),(R Z2645 u123 123),Z3860⟩,⟨(R u7 Z691 7),(R u42 Z1707 42),(R Z2830 u56 56),Z4141⟩,⟨(R u91 (R u81 Z939 81) 91),Z1952,(R (R Z3315 u96 96) u120 120),(R u91 (R u81 Z939 81) 91)⟩,⟨(R (R Z1186 u8 8) u56 56),(R u109 Z2363 109),Z3619,(R (R Z1186 u8 8) u56 56)⟩⟩,⟨⟨(R u91 Z506 91),Z1500,(R Z2699 u120 120),Z3883⟩,⟨(R u71 Z732 71),(R (R (R Z1794 u67 67) u97 97) u107 107),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4157⟩,⟨Z1013,(R u71 Z2002 71),Z3353,Z1013⟩,⟨Z1306,(R u109 Z2412 109),Z3708,Z1306⟩⟩,⟨⟨Z575,(R u32 Z1538 32),(R (R Z2751 u113 113) u125 125),Z4043⟩,⟨(R u81 (R u65 Z824 65) 81),Z1842,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u81 (R u65 Z824 65) 81)⟩,⟨(R u6 Z1074 6),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3422,(R u6 Z1074 6)⟩,⟨(R u32 Z1388 32),Z2485,Z3759,(R u32 Z1388 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1449,(R (R Z2592 u113 113) u122 122),Z3820⟩,⟨(R u6 Z651 6),(R (R u32 Z1611 32) u64 64),(R Z2801 u120 120),(R (R Z4086 u56 56) u120 120)⟩,⟨(R Z897 u66 66),(R u6 Z1923 6),Z3245,(R Z897 u66 66)⟩,⟨(R u7 Z1130 7),(R (R u109 Z2326 109) u125 125),Z3563,(R u7 Z1130 7)⟩⟩,⟨⟨Z421,(R u32 Z1483 32),Z2677,Z3864⟩,⟨(R u7 Z701 7),(R (R (R Z1741 u66 66) u97 97) u106 106),Z2846,Z4145⟩,⟨(R Z975 u52 52),(R u7 Z1968 7),Z3319,(R Z975 u52 52)⟩,⟨(R u57 Z1223 57),(R Z2381 u106 106),Z3629,(R u57 Z1223 57)⟩⟩,⟨⟨(R Z553 u44 44),Z1516,Z2707,Z4015⟩,⟨(R u32 Z749 32),Z1800,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4161⟩,⟨(R u81 Z1037 81),Z2011,Z3376,(R u81 Z1037 81)⟩,⟨(R (R Z1320 u89 89) u122 122),(R u109 Z2424 109),Z3715,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z579,Z1550,Z2759,Z4047⟩,⟨Z856,Z1849,(R (R Z3184 u58 58) u64 64),Z856⟩,⟨(R u70 Z1091 70),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3437,(R u70 Z1091 70)⟩,⟨(R u32 Z1392 32),(R u57 Z2499 57),Z3775,(R u32 Z1392 32)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1454 u61 61),(R (R Z2616 u52 52) u59 59),Z3833⟩,⟨(R u70 Z667 70),(R u1 Z1647 1),Z2806,Z4105⟩,⟨(R u81 Z925 81),(R u70 Z1938 70),(R (R Z3260 u123 123) u125 125),(R u81 Z925 81)⟩,⟨(R u71 Z1150 71),(R u42 Z2342 42),Z3569,(R u71 Z1150 71)⟩⟩,⟨⟨(R u42 Z440 42),Z1488,Z2687,Z3874⟩,⟨(R u71 Z714 71),Z1746,(R Z2853 u120 120),(R (R Z4149 u56 56) u120 120)⟩,⟨Z991,(R u7 Z1978 7),Z3328,Z991⟩,⟨Z1271,(R u43 Z2389 43),Z3656,Z1271⟩⟩,⟨⟨Z557,(R Z1528 u96 96),(R Z2725 u61 61),(R (R Z4028 u56 56) u120 120)⟩,⟨(R Z761 u8 8),Z1826,Z3098,Z4165⟩,⟨Z1045,Z2039,Z3384,Z1045⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R Z2456 u44 44) u64 64),Z3721,(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u109 Z610 109),Z1575,Z2770,Z4056⟩,⟨(R (R Z866 u2 2) u17 17),(R (R Z1874 u5 5) u45 45),Z3204,(R (R Z866 u2 2) u17 17)⟩,⟨(R u70 Z1100 70),Z2268,Z3469,(R u70 Z1100 70)⟩,⟨(R u91 Z1404 91),Z2560,Z3782,(R u91 Z1404 91)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1468,Z2630,Z3840⟩,⟨(R u70 Z677 70),(R u42 Z1695 42),Z2821,Z4110⟩,⟨Z931,(R u70 Z1947 70),Z3296,Z931⟩,⟨(R u71 Z1156 71),(R Z2353 u45 45),Z3593,(R u71 Z1156 71)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u106 106),(R u32 Z1493 32),(R Z2694 u120 120),Z3878⟩,⟨(R u71 Z723 71),(R u43 Z1760 43),(R Z2857 u120 120),Z4153⟩,⟨Z1000,(R u71 Z1994 71),Z3337,Z1000⟩,⟨(R Z1292 u58 58),(R u43 Z2401 43),Z3670,(R Z1292 u58 58)⟩⟩,⟨⟨Z561,(R Z1533 u96 96),Z2736,Z4034⟩,⟨Z778,Z1836,(R (R Z3102 u122 122) u123 123),Z778⟩,⟨(R u6 Z1060 6),(R (R Z2061 u72 72) u120 120),Z3390,(R u6 Z1060 6)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2460 u44 44) u64 64),Z3750,(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩⟩,⟨⟨Z633,(R Z1584 u96 96),Z2784,Z4060⟩,⟨(R u81 Z875 81),(R u109 Z1892 109),(R (R Z3209 u122 122) u125 125),(R u81 Z875 81)⟩,⟨Z1110,(R (R Z2272 u106 106) u107 107),Z3505,Z1110⟩,⟨(R u91 Z1411 91),(R (R Z2567 u52 52) u58 58),Z3787,(R u91 Z1411 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z1427 u96 96),(R (R Z2588 u113 113) u122 122),Z3806⟩,⟨(R u6 Z647 6),(R u32 Z1601 32),Z2796,Z4083⟩,⟨Z884,(R u6 Z1918 6),(R (R (R Z3233 u59 59) u61 61) u64 64),Z884⟩,⟨(R u7 Z1126 7),(R u109 (R u105 Z2313 105) 109),Z3524,(R u7 Z1126 7)⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1480 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z3861⟩,⟨(R u7 Z694 7),(R u42 Z1710 42),Z2843,Z4142⟩,⟨(R u91 Z942 91),Z1958,(R (R Z3316 u96 96) u120 120),(R u91 Z942 91)⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R u109 Z2365 109),Z3620,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z1512,Z2700,Z3884⟩,⟨Z735,(R (R (R Z1796 u67 67) u97 97) u107 107),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R Z4158 u56 56) u120 120)⟩,⟨(R (R Z1025 u5 5) u17 17),(R u71 Z2003 71),Z3372,(R (R Z1025 u5 5) u17 17)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2416,Z3710,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z576,(R u32 Z1543 32),(R (R Z2752 u113 113) u125 125),(R (R Z4044 u56 56) u120 120)⟩,⟨(R u81 (R u65 Z830 65) 81),Z1846,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u81 (R u65 Z830 65) 81)⟩,⟨(R u6 Z1076 6),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3424,(R u6 Z1076 6)⟩,⟨Z1389,Z2487,Z3760,Z1389⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z1450 u61 61),(R Z2593 u122 122),Z3823⟩,⟨(R u6 Z653 6),(R (R u32 Z1612 32) u64 64),(R Z2802 u120 120),Z4087⟩,⟨Z898,(R u6 Z1924 6),Z3246,Z898⟩,⟨(R u71 Z1144 71),Z2329,Z3564,(R u71 Z1144 71)⟩⟩,⟨⟨Z424,(R u32 Z1485 32),Z2681,Z3866⟩,⟨(R u7 Z703 7),(R (R (R Z1743 u66 66) u97 97) u106 106),Z2847,Z4146⟩,⟨Z986,(R u7 Z1974 7),Z3320,Z986⟩,⟨(R u57 Z1226 57),Z2382,Z3632,(R u57 Z1226 57)⟩⟩,⟨⟨Z554,Z1517,(R Z2721 u61 61),Z4018⟩,⟨(R u32 Z751 32),(R (R Z1820 u44 44) u52 52),Z3095,(R (R Z4162 u56 56) u120 120)⟩,⟨Z1039,Z2022,Z3378,Z1039⟩,⟨(R u91 Z1353 91),(R Z2433 u107 107),Z3716,(R u91 Z1353 91)⟩⟩,⟨⟨Z580,(R u91 Z1571 91),Z2760,Z4049⟩,⟨Z858,Z1850,Z3198,Z858⟩,⟨(R u70 Z1093 70),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3443,(R u70 Z1093 70)⟩,⟨(R u32 Z1393 32),(R u57 Z2502 57),Z3776,(R u32 Z1393 32)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1456,(R (R Z2618 u52 52) u59 59),Z3835⟩,⟨(R u70 Z670 70),(R u1 Z1656 1),Z2817,Z4106⟩,⟨(R u91 (R u81 Z926 81) 91),(R u70 Z1940 70),(R (R Z3263 u123 123) u125 125),(R u91 (R u81 Z926 81) 91)⟩,⟨(R u71 Z1152 71),Z2345,Z3570,(R u71 Z1152 71)⟩⟩,⟨⟨(R Z442 u2 2),Z1490,Z2688,Z3875⟩,⟨(R u71 Z717 71),(R u43 Z1748 43),(R Z2854 u120 120),Z4150⟩,⟨Z992,(R u71 Z1988 71),Z3331,Z992⟩,⟨Z1274,Z2390,Z3658,Z1274⟩⟩,⟨⟨Z558,(R Z1529 u96 96),(R Z2726 u61 61),Z4030⟩,⟨Z766,Z1828,(R (R Z3099 u122 122) u123 123),Z4166⟩,⟨(R u81 Z1048 81),Z2042,Z3385,(R u81 Z1048 81)⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),(R Z2457 u44 44),Z3722,(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u109 Z616 109),Z1576,Z2771,Z4057⟩,⟨(R (R Z868 u2 2) u17 17),(R (R Z1876 u5 5) u45 45),(R (R Z3205 u122 122) u125 125),(R (R Z868 u2 2) u17 17)⟩,⟨(R u70 Z1102 70),Z2269,Z3470,(R u70 Z1102 70)⟩,⟨(R u91 Z1405 91),(R (R Z2562 u52 52) u58 58),Z3783,(R u91 Z1405 91)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z1476 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z3854⟩,⟨(R u70 Z679 70),(R u42 Z1698 42),Z2823,Z4111⟩,⟨(R u91 Z933 91),(R u70 Z1949 70),Z3302,(R u91 Z933 91)⟩,⟨Z1158,(R u109 Z2357 109),Z3613,Z1158⟩⟩,⟨⟨Z474,(R u32 Z1494 32),(R Z2695 u120 120),Z3880⟩,⟨(R u71 Z726 71),(R u43 Z1763 43),(R u57 Z2927 57),(R (R Z4154 u56 56) u120 120)⟩,⟨Z1001,(R u71 Z1997 71),Z3339,Z1001⟩,⟨(R Z1293 u58 58),(R Z2406 u45 45),Z3690,(R Z1293 u58 58)⟩⟩,⟨⟨Z563,Z1534,Z2742,Z4036⟩,⟨(R (R Z786 u72 72) u96 96),Z1837,(R Z3103 u123 123),(R (R Z786 u72 72) u96 96)⟩,⟨(R u6 Z1067 6),(R (R Z2062 u72 72) u120 120),Z3410,(R u6 Z1067 6)⟩,⟨Z1375,Z2482,Z3756,Z1375⟩⟩,⟨⟨(R u6 Z635 6),(R u32 Z1588 32),Z2785,Z4061⟩,⟨(R u81 Z876 81),(R (R Z1901 u69 69) u97 97),(R Z3210 u122 122),(R u81 Z876 81)⟩,⟨(R u7 Z1116 7),(R (R Z2273 u106 106) u107 107),Z3510,(R u7 Z1116 7)⟩,⟨Z1415,Z2579,Z3789,Z1415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
