import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2471306 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 68726792429613) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 3195211) (lf 6644080675) (lf 6644080675)) (node (lf 103916399583387) (lf 136354072559706) (lf 103916399583387) (lf 103916399583387)) (lf 12544200348022960848916)) (node (node (lf 647185) (lf 141303419347153) (lf 647185) (lf 647185)) (node (lf 26940786663433) (lf 3359091) (lf 26940786663433) (lf 26940786663433)) (lf 4094107697) (lf 53332555767885)) (node (node (lf 1237015) (lf 141303889133792) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 11274616839) (lf 4228243495) (lf 4228243495)) (lf 1035941177416278150) (lf 123710025212121)) (node (node (lf 1286173) (lf 3211559) (lf 1286173) (lf 1286173)) (node (lf 34638441930775) (lf 131951596797976) (lf 34638441930775) (lf 34638441930775)) (lf 14832738501) (lf 1071984270166769830))) (node (node (node (lf 873787397950718084) (lf 139104396091597) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 3539285) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860061) (lf 138555109113976) (lf 68723570860061) (lf 68723570860061)) (lf 6376022039)) (node (node (lf 1187857) (lf 2039991) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 3539325) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644392003) (lf 121510733455517)) (node (node (lf 18143619768341) (lf 3383707) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288719401) (lf 15301640199) (lf 3288719401) (lf 3288719401)) (lf 110514274869385) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 3244337) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552431766) (lf 102266661453876) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448523) (lf 66527500738601))) (node (node (node (lf 1237127) (lf 16175194287) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 3408225) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 851282596235411612) (lf 136903761928345)) (node (node (lf 5570224147) (lf 141303956185273) (lf 5570224147) (lf 5570224147)) (node (lf 11745452195) (lf 11274616837) (lf 11745452195) (lf 11745452195)) (lf 55531042086981) (lf 1826911)) (node (node (lf 119307280490633) (lf 3326223) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187619) (lf 12214255633) (lf 3557187619) (lf 3557187619)) (lf 1486230763086635074) (lf 59930430971973)) (node (node (lf 6375858207) (lf 3522871) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 126456051843126) (lf 66524279119913) (lf 66524279119913)) (lf 62127843418185) (lf 136905372803301))) (node (node (node (lf 630789) (lf 13577312605488510992464) (lf 630789) (lf 630789)) (node (lf 100616656707747) (lf 3457383) (lf 100616656707747) (lf 100616656707747)) (lf 4228341807) (lf 122610245001371)) (node (node (lf 83417800140907063963435012) (lf 1153060608667254972) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 15301640197) (lf 15906218155) (lf 15906218155)) (lf 8412670172895966150788) (lf 778271)) (node (node (lf 10404368998033204142098) (lf 3162395) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638464533) (lf 16107044881) (lf 31339638464533) (lf 31339638464533)) (lf 6241755211) (lf 1062977070777794724)) (node (node (lf 6509830175) (lf 3424579) (lf 6509830175) (lf 6509830175)) (node (lf 136901614182553) (lf 125357748158536) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609906966672) (lf 16040960203)))) (node (node (node (node (lf 548883) (lf 16175177957) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 3391821) (lf 3422904355) (lf 3422904355)) (node (lf 855787295844155546) (lf 131956428636256) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531274456545656852)) (node (node (lf 647215) (lf 141303419117745) (lf 647215) (lf 647215)) (node (lf 89464347826477860678582308) (lf 3506547) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1441185969646010400) (lf 68725987057693)) (node (node (lf 2080563219) (lf 3219847) (lf 2080563219) (lf 2080563219)) (node (lf 11879702699) (lf 12214255623) (lf 11879702699) (lf 11879702699)) (lf 57729259987013) (lf 123710025179297)) (node (node (lf 6241361947) (lf 3408169) (lf 6241361947) (lf 6241361947)) (node (lf 34638307581975) (lf 100066832859176) (lf 34638307581975) (lf 34638307581975)) (lf 1695823) (lf 57731273498697))) (node (node (node (lf 303109) (lf 9298240007367613317292) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 3473751) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8389107757) (lf 188021991850006)) (node (node (lf 663569) (lf 991336) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 3441023) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 139103322218709)) (node (node (lf 31338296188951) (lf 3326217) (lf 31338296188951) (lf 31338296188951)) (node (lf 7583703085) (lf 16107044871) (lf 7583703085) (lf 7583703085)) (lf 128106595131529) (lf 9445746396616225063072)) (node (node (lf 14832607389) (lf 3277107) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813337) (lf 123157382692916) (lf 31339772813337) (lf 31339772813337)) (lf 13893198023) (lf 62129453998121))) (node (node (node (lf 40134926082057) (lf 16040911023) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 3514795) (lf 1368103) (lf 1368103)) (lf 1135011022027194524) (lf 1794139)) (node (node (lf 10134659219) (lf 68726792364093) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 12214255621) (lf 1417261) (lf 1417261)) (lf 117111478853827) (lf 53332690034719)) (node (node (lf 7969714099905612644488) (lf 3227925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405331) (lf 13422362641) (lf 3691405331) (lf 3691405331)) (lf 13893214411) (lf 13134568226422340206628)) (node (node (lf 12819112095) (lf 3440955) (lf 12819112095) (lf 12819112095)) (node (lf 8120639513) (lf 109963645616186) (lf 8120639513) (lf 8120639513)) (lf 101553901283135817486237712) (lf 136904835899561))) (node (node (node (lf 9887797121271134814212) (lf 13577312604388730732592) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875314855) (lf 3309933) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 120960977551514)) (node (node (lf 117108257235091) (lf 25636487230) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 16107044869) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 123160269373598)) (node (node (lf 120407194837147) (lf 3293467) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464594523139899412) (lf 16912449553) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315529805) (lf 57731273252903)) (node (node (lf 6509830169) (lf 3227973) (lf 6509830169) (lf 6509830169)) (node (lf 1116994424628641944) (lf 138551887888456) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 5704933395) (lf 15973843146)))) (node (node (node (node (lf 1335429) (lf 16980484325) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 3244369) (lf 11476967587) (lf 11476967587)) (node (lf 4094124085) (lf 131956697071716) (lf 4094124085) (lf 4094124085)) (lf 121510330671253)) (node (node (lf 1695889) (lf 9445818464107209818288) (lf 1695889) (lf 1695889)) (node (lf 92919941079177) (lf 3187075) (lf 92919941079177) (lf 92919941079177)) (lf 1597507) (lf 105181121531399715726917660)) (node (node (lf 87421443301523) (lf 3293443) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 13422362631) (lf 11745452199) (lf 11745452199)) (lf 12101532530700077023300) (lf 123709890961617)) (node (node (lf 4093878293) (lf 3162411) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835849238) (lf 119858042454056) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449747535) (lf 62129454243881))) (node (node (node (lf 1351813) (lf 62129856897071) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 3391835) (lf 99517413499043) (lf 99517413499043)) (lf 95509714816837451367415836) (lf 136904298930389)) (node (node (lf 1712273) (lf 8121024568) (lf 1712273) (lf 1712273)) (node (lf 1342097980676988962) (lf 57349) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 46734143692867) (lf 139103053717709)) (node (node (lf 10330428896601853558792) (lf 3260685) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030849709) (lf 16912449543) (lf 132503030849709) (lf 132503030849709)) (lf 7969930299079227113608) (lf 6913024067)) (node (node (lf 2214846487) (lf 3473717) (lf 2214846487) (lf 2214846487)) (node (lf 8120639543) (lf 136351522422836) (lf 8120639543) (lf 8120639543)) (lf 16040714439) (lf 128108608659657))) (node (node (node (lf 110512261243017) (lf 62129856946225) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003282983) (lf 3391845) (lf 56628003282983) (lf 56628003282983)) (lf 4228341791) (lf 12765570287955625001034)) (node (node (lf 1220629) (lf 1711436585126035516) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 13422362629) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 6510338127)) (node (node (lf 7969822190145161560200) (lf 3162391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 14630469649) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 130307766132933)) (node (node (lf 14966579355) (lf 3375425) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974297) (lf 125356808634426) (lf 101717107974297) (lf 101717107974297)) (lf 132505178595529) (lf 132506789159081))) (node (node (node (lf 1286277) (lf 132507192107185) (lf 1286277) (lf 1286277)) (node (lf 6715398561535624495238) (lf 3342703) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015844126878) (lf 53332555817037)) (node (node (lf 99516339658901) (lf 210014103650366) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 16912449541) (lf 1433647) (lf 1433647)) (lf 5302181955) (lf 53332690051153)) (node (node (lf 102815008776339) (lf 3211553) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 100065759117336) (lf 103915996881045) (lf 103915996881045)) (lf 100344827939109294114947140) (lf 13208364209916567371846)) (node (node (lf 123705863938201) (lf 3342663) (lf 123705863938201) (lf 123705863938201)) (node (lf 94902964506261946789871642) (lf 126458065109076) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 6107586627) (lf 15973564586)))) (node (node (node (node (lf 1597575) (lf 16980484269) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 3391829) (lf 29139809902627) (lf 29139809902627)) (node (lf 33539064504365) (lf 136354877866086) (lf 33539064504365) (lf 33539064504365)) (lf 118761551593620)) (node (node (lf 1433759) (lf 811059) (lf 1433759) (lf 1433759)) (node (lf 128104984289445) (lf 3416479) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 139103322218715)) (node (node (lf 711652314142883974) (lf 3449251) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040452263) (lf 14630469639) (lf 16040452263) (lf 16040452263)) (lf 12101532530700077023240) (lf 141302345474209)) (node (node (lf 10537361557) (lf 3309867) (lf 10537361557) (lf 10537361557)) (node (lf 12416639143) (lf 131952670539816) (lf 12416639143) (lf 12416639143)) (lf 6375989319) (lf 66528037642341))) (node (node (node (lf 188423) (lf 7449927727) (lf 188423) (lf 188423)) (node (lf 125905692598437) (lf 3277149) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021037) (lf 136903762026649)) (node (node (lf 3422724115) (lf 16712016089) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 1089553) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 9298167940976811344028)) (node (node (lf 101715094462601) (lf 3211535) (lf 101715094462601) (lf 101715094462601)) (node (lf 1080961229026328720) (lf 11274616849) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8560262142083443753096) (lf 57731139264581)) (node (node (lf 4228112411) (lf 3408183) (lf 4228112411) (lf 4228112411)) (node (lf 3825639465) (lf 116560447045686) (lf 3825639465) (lf 3825639465)) (lf 53331750412361) (lf 132506789404841))) (node (node (node (lf 237585) (lf 62129722695761) (lf 237585) (lf 237585)) (node (lf 56628540203047) (lf 3539301) (lf 56628540203047) (lf 56628540203047)) (lf 516151) (lf 12765570287405265141786)) (node (node (lf 29139004497941) (lf 141304224522429) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 14630469637) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 6376087583)) (node (node (lf 50029859659795) (lf 3408153) (lf 50029859659795) (lf 50029859659795)) (node (lf 33538661834789) (lf 15301640209) (lf 33538661834789) (lf 33538661834789)) (lf 981897982156300482) (lf 129757943210180)) (node (node (lf 8191210140627843104918) (lf 3522881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297241) (lf 138550948364346) (lf 136901614297241) (lf 136901614297241)) (lf 132506252353741) (lf 8855486620552901755048))) (node (node (node (lf 1679533) (lf 141303419363537) (lf 1679533) (lf 1679533)) (node (lf 8486322024707295297670) (lf 3457393) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228358177) (lf 68725718605909)) (node (node (lf 6641530511650192507012) (lf 141303956250849) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 1105937) (lf 7449485359) (lf 7449485359)) (lf 113812943986883) (lf 1585320401457348640)) (node (node (lf 837756402579759250) (lf 3195173) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366241058964) (lf 119856968712216) (lf 103366241058964) (lf 103366241058964)) (lf 15906480331) (lf 13208364209366475784230)) (node (node (lf 1008894837687255184) (lf 3457353) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 11584825526706189451290) (lf 123159932829786) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 51132995624981) (lf 62129722662957))))) (node (node (node (node (node (lf 286727) (lf 13429734148748914294828) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 3244363) (lf 2886000675) (lf 2886000675)) (node (lf 105015911211163) (lf 138553095848026) (lf 105015911211163) (lf 105015911211163)) (lf 1531274456545771540)) (node (node (lf 647175) (lf 141303419347121) (lf 647175) (lf 647175)) (node (lf 31339370061861) (lf 3391859) (lf 31339370061861) (lf 31339370061861)) (lf 4094107681) (lf 68725987057749)) (node (node (lf 1677910035) (lf 3162371) (lf 1677910035) (lf 1677910035)) (node (lf 7449468967) (lf 11275395112) (lf 7449468967) (lf 7449468967)) (lf 1035941177349128326) (lf 141302345490653)) (node (node (lf 2214830107) (lf 3227943) (lf 2214830107) (lf 2214830107)) (node (lf 31339772698647) (lf 136349643374616) (lf 31339772698647) (lf 31339772698647)) (lf 15906480325) (lf 1908841))) (node (node (node (lf 1089541) (lf 139104396091565) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 3359063) (lf 55528894308389) (lf 55528894308389)) (lf 4094074925) (lf 5570617367)) (node (node (lf 139273) (lf 1892535) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 3359103) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97322144410151951708749891) (lf 139103053766861)) (node (node (lf 13745439023113) (lf 3178761) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695688745) (lf 15301927012) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614601) (lf 9445746397716005191840)) (node (node (lf 14832378013) (lf 3260721) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 109963242962996) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 57731139051561))) (node (node (node (lf 1368199) (lf 132507192058063) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 3440993) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1135011022429913260) (lf 1117015867454554312)) (node (node (lf 3422773267) (lf 141303956054201) (lf 3422773267) (lf 3422773267)) (node (lf 12550791339) (lf 11275378728) (lf 12550791339) (lf 12550791339)) (lf 97926090784102505085681668) (lf 6510338139)) (node (node (lf 119309428007061) (lf 3424531) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187603) (lf 12215001142) (lf 3557187603) (lf 3557187603)) (lf 1486237360290627659) (lf 59930430971941)) (node (node (lf 86441664369572614550798358) (lf 3178809) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279119897) (lf 131953610063926) (lf 66524279119897) (lf 66524279119897)) (lf 62128917192781) (lf 132506789388489))) (node (node (node (lf 368669) (lf 13577312605488510992432) (lf 368669) (lf 368669)) (node (lf 127004935774371) (lf 3506535) (lf 127004935774371) (lf 127004935774371)) (lf 4228341791) (lf 122060556427466)) (node (node (lf 83418980732527781374738436) (lf 139104060407996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 15301910628) (lf 11879686309) (lf 11879686309)) (lf 8412670172896167501956) (lf 123710025195727)) (node (node (lf 10404369013426501156891) (lf 3195163) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608782372) (lf 16107315312) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315497035) (lf 1892455)) (node (node (lf 2214830105) (lf 3457347) (lf 2214830105) (lf 2214830105)) (node (lf 833265998702641304) (lf 126457259802696) (lf 833265998702641304) (lf 833265998702641304)) (lf 696403) (lf 16040960171)))) (node (node (node (node (lf 548899) (lf 16980517101) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 3490127) (lf 6644129827) (lf 6644129827)) (node (lf 103366643761306) (lf 136354475212896) (lf 103366643761306) (lf 103366643761306)) (lf 121510599237829)) (node (node (lf 9961593105864873607174) (lf 9445818464107210014928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826474012186542088) (lf 3539315) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1441185969645944864) (lf 68725718556749)) (node (node (lf 3691175955) (lf 3227907) (lf 3691175955) (lf 3691175955)) (node (lf 11879702695) (lf 12214919222) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 141302345490641)) (node (node (lf 2214830101) (lf 3424553) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947558) (lf 102265856147496) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465227) (lf 57731273498665))) (node (node (node (lf 565253) (lf 1957999) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 3490135) (lf 95119098552483) (lf 95119098552483)) (lf 8389107741) (lf 188022797156374)) (node (node (lf 1187977) (lf 8121024568) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 3473791) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 123709890928797)) (node (node (lf 18143619751945) (lf 3178765) (lf 18143619751945) (lf 18143619751945)) (node (lf 7583703081) (lf 16107233392) (lf 7583703081) (lf 7583703081)) (lf 128107668971721) (lf 6913040483)) (node (node (lf 8117414157133615939732) (lf 3375413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136309) (lf 125356405981236) (lf 66524279136309) (lf 66524279136309)) (lf 14966972619) (lf 66527500509225))) (node (node (node (lf 79790579942186610048679940) (lf 1080995317645164718) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239321546787) (lf 3228003) (lf 30239321546787) (lf 30239321546787)) (lf 1564735) (lf 52233044189211)) (node (node (lf 10403094675) (lf 208915598770268) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 12214902838) (lf 3288703019) (lf 3288703019)) (lf 125907571876035) (lf 6510338127)) (node (node (lf 7969822190145161576596) (lf 3277077) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840803) (lf 13422960712) (lf 3959840803) (lf 3959840803)) (lf 120410282221763) (lf 13134550210374361710628)) (node (node (lf 14966595743) (lf 3522875) (lf 14966595743) (lf 14966595743)) (node (lf 66524279021593) (lf 116560715481146) (lf 66524279021593) (lf 66524279021593)) (lf 101553901350691461298487312) (lf 128108474212521))) (node (node (node (lf 1286289) (lf 132507192107241) (lf 1286289) (lf 1286289)) (node (lf 100617059360931) (lf 3342701) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 122060489179290)) (node (node (lf 99516339626131) (lf 25636356158) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 16107217008) (lf 15906218149) (lf 15906218149)) (lf 5302198343) (lf 123160269275294)) (node (node (lf 102814874558611) (lf 3490079) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608667668) (lf 16912621692) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755205) (lf 61029808365639)) (node (node (lf 87046200935750735069642768) (lf 3342661) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (lf 745555) (lf 15973843114)))) (node (node (node (node (lf 1597573) (lf 15906676941) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 3260753) (lf 11476983971) (lf 11476983971)) (node (lf 4094124077) (lf 136354743648356) (lf 4094124077) (lf 4094124077)) (lf 120960776315076)) (node (node (lf 1302663) (lf 9445818464106941382832) (lf 1302663) (lf 1302663)) (node (lf 101716168335497) (lf 3219847) (lf 101716168335497) (lf 101716168335497)) (lf 4765294659) (lf 105181121517887267174711324)) (node (node (lf 100615582834835) (lf 3326211) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 13422878792) (lf 12819226795) (lf 12819226795)) (lf 12101424440460528091144) (lf 141302345474265)) (node (node (lf 6241361941) (lf 3195179) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579116744491030) (lf 123156577386536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5302214727) (lf 66527500755017))) (node (node (node (lf 1613957) (lf 7584211023) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 3440987) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665325) (lf 123709622493337)) (node (node (lf 1204243) (lf 17249018089) (lf 1204243) (lf 1204243)) (node (lf 1342104577880981547) (lf 1105925) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 55530236715075) (lf 139103053717661)) (node (node (lf 10330428900450345598984) (lf 3293453) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030849705) (lf 16912539772) (lf 132503030849705) (lf 132503030849705)) (lf 8560226109437932765320) (lf 6913024035)) (node (node (lf 4228128799) (lf 3506485) (lf 4228128799) (lf 4228128799)) (node (lf 31339772715033) (lf 138550545711156) (lf 31339772715033) (lf 31339772715033)) (lf 16040845519) (lf 128108608659625))) (node (node (node (lf 6198790635083801870468) (lf 62129856913489) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540153895) (lf 3424613) (lf 56628540153895) (lf 56628540153895)) (lf 516155) (lf 12765570287955625000986)) (node (node (lf 29138736029715) (lf 1711436585126035516) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 13422862408) (lf 7315267629) (lf 7315267629)) (lf 117111747322053) (lf 6510338079)) (node (node (lf 1269787) (lf 3227927) (lf 1269787) (lf 1269787)) (node (lf 33538930286643) (lf 14630920282) (lf 33538930286643) (lf 33538930286643)) (lf 13893198019) (lf 130307766132901)) (node (node (lf 12819095703) (lf 3408193) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297269) (lf 126456320278586) (lf 136901614297269) (lf 136901614297269)) (lf 132506252353743) (lf 136904835670185))) (node (node (node (lf 1679493) (lf 141303419363561) (lf 1679493) (lf 1679493)) (node (lf 8486285992611741450374) (lf 3375473) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015575691422) (lf 68725987057755)) (node (node (lf 117108525703317) (lf 141304224751857) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 16912523388) (lf 3288719403) (lf 3288719403)) (lf 6912794691) (lf 53332689952801)) (node (node (lf 120407194820755) (lf 3277089) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524836) (lf 102264782405656) (lf 103366442524836) (lf 103366442524836)) (lf 14027432139) (lf 13208364209916567371814)) (node (node (lf 725166411895472272) (lf 3375433) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 11584834534455804051498) (lf 131955623329876) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107586579) (lf 1941613)))) (node (node (node (node (lf 1335443) (lf 139104396091621) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 3424597) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064504349) (lf 138553901154406) (lf 33539064504349) (lf 33539064504349)) (lf 120960574849172)) (node (node (lf 1695903) (lf 679987) (lf 1695903) (lf 1695903)) (node (lf 101716705222793) (lf 3441021) (lf 101716705222793) (lf 101716705222793)) (lf 5033746499) (lf 123709890977949)) (node (node (lf 819742003801809030) (lf 3482023) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16040583343) (lf 14630838362) (lf 16040583343) (lf 16040583343)) (lf 12101532530700077006856) (lf 141302345441441)) (node (node (lf 12684861595) (lf 3457327) (lf 12684861595) (lf 12684861595)) (node (lf 12416639127) (lf 136350717116456) (lf 12416639127) (lf 12416639127)) (lf 7449731143) (lf 62129454227529))) (node (node (node (lf 319495) (lf 13503521126143398363182) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 3342685) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021021) (lf 136904298930377)) (node (node (lf 5570207763) (lf 16712016057) (lf 5570207763) (lf 5570207763)) (node (lf 11611234467) (lf 1187973) (lf 11611234467) (lf 11611234467)) (lf 46734412161093) (lf 9298167940976811278492)) (node (node (lf 88520954912905) (lf 3244303) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080961229026295952) (lf 11275477032) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1663051) (lf 57731139264549)) (node (node (lf 6375596059) (lf 3424567) (lf 6375596059) (lf 6375596059)) (node (lf 3825639449) (lf 119858981978166) (lf 3825639449) (lf 3825639449)) (lf 62127843434569) (lf 136904835915977))) (node (node (node (lf 368657) (lf 62129722695729) (lf 368657) (lf 368657)) (node (lf 88858040197222780681601030) (lf 3359079) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 516143) (lf 122610379350219)) (node (node (lf 46731190542357) (lf 140754468831452) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 14630821978) (lf 11879686315) (lf 11879686315)) (lf 7822338331541218279556) (lf 6376087631)) (node (node (lf 50031738740763) (lf 3424537) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834773) (lf 15302008932) (lf 33538661834773) (lf 33538661834773)) (lf 1679437) (lf 129757943210148)) (node (node (lf 1318945) (lf 3547567) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 116561655005256) (lf 101716973658265) (lf 101716973658265)) (lf 132506252353737) (lf 9150634525732254580904))) (node (node (node (lf 918828892453732484) (lf 141303419363505) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (lf 4228325425) (lf 51133398294557)) (node (node (lf 7822122132367603810436) (lf 141304157634800) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 1187975) (lf 3154468903) (lf 3154468903)) (lf 127007083520195) (lf 12986944728738600452128)) (node (node (lf 981871590655615122) (lf 3227941) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 123155503644696) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 16040927463)) (node (node (lf 1335331) (lf 3490121) (lf 1335331) (lf 1335331)) (node (lf 11584834533905444192282) (lf 125358956118106) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 46734814781461) (lf 68727060930637))))) (node (node (node (node (node (lf 548871) (lf 13429788193594314162220) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 3260747) (lf 3422871587) (lf 3422871587)) (node (lf 104466222637226) (lf 125359358771296) (lf 104466222637226) (lf 104466222637226)) (lf 1531270608053633044)) (node (node (lf 385055) (lf 141303419314385) (lf 385055) (lf 385055)) (node (lf 57727649128485) (lf 3424627) (lf 57727649128485) (lf 57727649128485)) (lf 4094042145) (lf 53332555767837)) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 7449600047) (lf 12080021511) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 123710025179345)) (node (node (lf 1946378261) (lf 3309863) (lf 1946378261) (lf 1946378261)) (node (lf 34638307680295) (lf 138548666662936) (lf 34638307680295) (lf 34638307680295)) (lf 15906611405) (lf 62129454243941))) (node (node (node (lf 73733) (lf 139104127590605) (lf 73733) (lf 73733)) (node (lf 55528894341157) (lf 3408215) (lf 55528894341157) (lf 55528894341157)) (lf 4094074909) (lf 188022797254726)) (node (node (lf 270353) (lf 16644882614) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 3383707) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 139103053766813)) (node (node (lf 31337759301653) (lf 3211529) (lf 31337759301653) (lf 31337759301653)) (node (lf 7583703087) (lf 15435874311) (lf 7583703087) (lf 7583703087)) (lf 128107132035269) (lf 9445746397716005126304)) (node (node (lf 12684861589) (lf 3309873) (lf 12684861589) (lf 12684861589)) (node (lf 3825655861) (lf 116560312827956) (lf 3825655861) (lf 3825655861)) (lf 14966989007) (lf 66528037642313))) (node (node (node (lf 1630343) (lf 132507192058031) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 3473761) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1135011022429913244) (lf 1117012018828214424)) (node (node (lf 5570256915) (lf 1153058409375531192) (lf 5570256915) (lf 5570256915)) (node (lf 12550758563) (lf 12080021509) (lf 12550758563) (lf 12550758563)) (lf 97926681079912863791333380) (lf 53332690034767)) (node (node (lf 101715631349897) (lf 3178773) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959873587) (lf 12482723857) (lf 3959873587) (lf 3959873587)) (lf 113813212455107) (lf 59930162274341)) (node (node (lf 10805829787) (lf 3359035) (lf 10805829787) (lf 10805829787)) (node (lf 3825541145) (lf 136351656640566) (lf 3825541145) (lf 3825541145)) (lf 62128917192777) (lf 132506789388457))) (node (node (node (lf 630813) (lf 13577312605488510795824) (lf 630813) (lf 630813)) (node (lf 100617059377319) (lf 3539303) (lf 100617059377319) (lf 100617059377319)) (lf 4228309039) (lf 122060556427418)) (node (node (lf 86321931657363) (lf 7449862207) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 15435874309) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 123710025195679)) (node (node (lf 87421711769747) (lf 3244315) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782356) (lf 16643981329) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448837) (lf 61029942616135)) (node (node (lf 53328528777241) (lf 3178821) (lf 53328528777241) (lf 53328528777241)) (node (lf 1116994424628740264) (lf 131954818023496) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 6107603027) (lf 15906463915)))) (node (node (node (node (lf 9518817198302440767492) (lf 16175177933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87650737709102135901454371) (lf 3178833) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 104466155389082) (lf 138553498501216) (lf 104466155389082) (lf 104466155389082)) (lf 121510599237781)) (node (node (lf 1302673) (lf 9445818464107210014896) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678582280) (lf 3252619) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1441185969377509408) (lf 68725718556701)) (node (node (lf 3691241495) (lf 3260675) (lf 3691241495) (lf 3691241495)) (node (lf 12819243183) (lf 12482723847) (lf 12819243183) (lf 12819243183)) (lf 57729796874311) (lf 123710025113761)) (node (node (lf 4093911069) (lf 3457321) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835947542) (lf 109962437656616) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436465223) (lf 66528037642343))) (node (node (node (lf 1122437) (lf 7584211047) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 3539287) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 1540282755110715414)) (node (node (lf 1319057) (lf 991288) (lf 1319057) (lf 1319057)) (node (lf 32438747504683) (lf 3506559) (lf 32438747504683) (lf 32438747504683)) (lf 1613893) (lf 139103322218701)) (node (node (lf 10330320810210796666888) (lf 3195149) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 91882494582086001678942224) (lf 16643981319) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311039013001) (lf 6778806339)) (node (node (lf 1302559) (lf 3391797) (lf 1302559) (lf 1302559)) (node (lf 3825655849) (lf 126455917625396) (lf 3825655849) (lf 3825655849)) (lf 16040714443) (lf 132506789404901))) (node (node (node (lf 79791760533807327459983364) (lf 1974385) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56627600613411) (lf 3309923) (lf 56627600613411) (lf 56627600613411)) (lf 4228341815) (lf 51133398278171)) (node (node (lf 10403111059) (lf 208915598770236) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 12482723845) (lf 3020251173) (lf 3020251173)) (lf 117111747289283) (lf 794719)) (node (node (lf 7969822186296669536392) (lf 3293461) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840787) (lf 14227767313) (lf 3959840787) (lf 3959840787)) (lf 13758980291) (lf 13134568224772871192612)) (node (node (lf 10671579287) (lf 3277117) (lf 10671579287) (lf 10671579287)) (node (lf 94300641405253634983526424) (lf 119859250413626) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 114912858317001) (lf 136905372803273))) (node (node (node (lf 1417361) (lf 141303419363565) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 3285391) (lf 127005338427555) (lf 127005338427555)) (lf 105015844192430) (lf 1810525)) (node (node (lf 117108525670547) (lf 210014103650366) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 16643981317) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 122610177917086)) (node (node (lf 120407060603027) (lf 3522847) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447589) (lf 92369177608216) (lf 103916265447589) (lf 103916265447589)) (lf 7315497029) (lf 61029808365607)) (node (node (lf 123705863954589) (lf 3162439) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638710399027) (lf 123159530176596) (lf 34638710399027) (lf 34638710399027)) (lf 680003) (lf 130857723052202)))) (node (node (node (node (lf 1204359) (lf 15906676909) (lf 1204359) (lf 1204359)) (node (lf 93469629776035) (lf 3342673) (lf 93469629776035) (lf 93469629776035)) (node (lf 4094124061) (lf 138553766936676) (lf 4094124061) (lf 4094124061)) (lf 990910679573102740)) (node (node (lf 1433735) (lf 9445818463007429755056) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 3375485) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 123709890978005)) (node (node (lf 100615985504407) (lf 3350935) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 14227767303) (lf 16040452267) (lf 16040452267)) (lf 99135754491495030974873608) (lf 141302345474257)) (node (node (lf 6241624093) (lf 3244331) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091735) (lf 125355600674856) (lf 105015777091735) (lf 105015777091735)) (lf 6375989323) (lf 66527500754985))) (node (node (node (lf 1105927) (lf 7584210991) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 3490139) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665309) (lf 136903762026697)) (node (node (lf 1543675923) (lf 17249018073) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 1089543) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 9298167940976811344076)) (node (node (lf 10330428900450345582600) (lf 3326221) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030833321) (lf 10200743953) (lf 132503030833321) (lf 132503030833321)) (lf 8560262138234951729288) (lf 13060754226330580041762)) (node (node (lf 6375612447) (lf 3522869) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136297) (lf 102266795671606) (lf 66524279136297) (lf 66524279136297)) (lf 8781650092566125297862) (lf 136905372803303))) (node (node (node (lf 7379382255801213173892) (lf 62129856913457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239724199971) (lf 3457381) (lf 30239724199971) (lf 30239724199971)) (lf 4228309039) (lf 12765570287955624935450)) (node (node (lf 46730922074131) (lf 141304224653533) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 14227767301) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 6376087631)) (node (node (lf 50029859676187) (lf 3277079) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339638579237) (lf 15033171985) (lf 31339638579237) (lf 31339638579237)) (lf 14698537163) (lf 128108474179749)) (node (node (lf 14966579351) (lf 3440961) (lf 14966579351) (lf 14966579351)) (node (lf 101717107875993) (lf 131953878499386) (lf 101717107875993) (lf 101717107875993)) (lf 123709085556937) (lf 9150666052579048063176))) (node (node (node (lf 1417373) (lf 132507192074449) (lf 1417373) (lf 1417373)) (node (lf 8486322021408760414342) (lf 3408241) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4228358201) (lf 53332555816989)) (node (node (lf 117110136316053) (lf 141304224751841) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 139271) (lf 3288719399) (lf 3288719399)) (lf 6912860231) (lf 53332555735073)) (node (node (lf 120409073901723) (lf 3522851) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442524820) (lf 109961363914776) (lf 103366442524820) (lf 103366442524820)) (lf 13758980293) (lf 13208337187768711561254)) (node (node (lf 1008894837821505680) (lf 3408201) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11584834534455804051482) (lf 136353669906516) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1744981) (lf 68727060930661)))) (node (node (node (node (lf 1597587) (lf 132507057823949) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 3473749) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860085) (lf 136355548954736) (lf 68723570860085) (lf 68723570860085)) (lf 990910679573102740)) (node (node (lf 1695919) (lf 203416228479026) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 3473789) (lf 128105521225897) (lf 128105521225897)) (lf 5570617411) (lf 121510733455565)) (node (node (lf 819742003734659206) (lf 3514795) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8781505959783715651750) (lf 15033171975) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912455614661) (lf 141302345375905)) (node (node (lf 14832345243) (lf 3178801) (lf 14832345243) (lf 14832345243)) (node (lf 12819292327) (lf 138549740404776) (lf 12819292327) (lf 12819292327)) (lf 7449862223) (lf 62129454227497))) (node (node (node (lf 581639) (lf 16175194343) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 3318163) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 123709622395033)) (node (node (lf 1812127763) (lf 16711884985) (lf 1812127763) (lf 1812127763)) (node (lf 12550774955) (lf 10200743941) (lf 12550774955) (lf 12550774955)) (lf 55530505183301) (lf 9298154428528259072156)) (node (node (lf 101715631349909) (lf 3260687) (lf 101715631349909) (lf 101715631349909)) (node (lf 3691421747) (lf 12080021521) (lf 3691421747) (lf 3691421747)) (lf 43435877294147) (lf 59930162520133)) (node (node (lf 4228112407) (lf 3473719) (lf 4228112407) (lf 4228112407)) (node (lf 8120639541) (lf 123157516910646) (lf 8120639541) (lf 8120639541)) (lf 62128917192783) (lf 136904835915945))) (node (node (node (lf 630801) (lf 62129722499121) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 3408231) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 516127) (lf 122610379350171)) (node (node (lf 46732801155093) (lf 140754468831420) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 15033171973) (lf 11611234469) (lf 11611234469)) (lf 8412634141899923931268) (lf 6376087583)) (node (node (lf 50031738707987) (lf 3490073) (lf 50031738707987) (lf 50031738707987)) (node (lf 29140480991253) (lf 15435874321) (lf 29140480991253) (lf 29140480991253)) (lf 5436448843) (lf 127558718357668)) (node (node (lf 2214846489) (lf 3359043) (lf 2214846489) (lf 2214846489)) (node (lf 136901614280873) (lf 119860189937736) (lf 136901614280873) (lf 136901614280873)) (lf 8265082710607389065360) (lf 9150666052579047833768))) (node (node (node (lf 253969) (lf 141303419347177) (lf 253969) (lf 253969)) (node (lf 26940786663461) (lf 3506545) (lf 26940786663461) (lf 26940786663461)) (lf 4228325409) (lf 68725718605901)) (node (node (lf 7822230220957683957892) (lf 141304157634784) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 10200743943) (lf 4228243499) (lf 4228243499)) (lf 127007486189767) (lf 1585320401457250336)) (node (node (lf 981886983952629915) (lf 3309861) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1499191) (lf 125354526933016) (lf 1499191) (lf 1499191)) (lf 14832771277) (lf 16040911047)) (node (node (lf 2617548835) (lf 3539273) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559979) (lf 126458467762266) (lf 105016045559979) (lf 105016045559979)) (lf 51132995510293) (lf 68727060930605))))) (node (node (node (node (node (lf 286739) (lf 13429788191944442740780) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 3342667) (lf 6644097059) (lf 6644097059)) (node (lf 104466222637210) (lf 126458870415456) (lf 104466222637210) (lf 104466222637210)) (lf 12544200348022960848916)) (node (node (lf 647199) (lf 141303419314353) (lf 647199) (lf 647199)) (node (lf 89462576903014139050622984) (lf 3473779) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1441185969646010416) (lf 68725987057741)) (node (node (lf 3691192343) (lf 3195139) (lf 3691192343) (lf 3691192343)) (node (lf 91277957943850287122169894) (lf 12080701492) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 44535120453701) (lf 141302345490649)) (node (node (lf 4093878299) (lf 3375401) (lf 4093878299) (lf 4093878299)) (node (lf 30239992635415) (lf 98967321215016) (lf 30239992635415) (lf 30239992635415)) (lf 8707854109071898132676) (lf 66527500755045))) (node (node (node (lf 172037) (lf 139104127590573) (lf 172037) (lf 172037)) (node (lf 88253503491431971867082756) (lf 3424599) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8389107765) (lf 188022797254678)) (node (node (lf 401425) (lf 2039929) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 3408255) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 123709890928845)) (node (node (lf 18143619768329) (lf 3227913) (lf 18143619768329) (lf 18143619768329)) (node (lf 3288703017) (lf 15436144742) (lf 3288703017) (lf 3288703017)) (lf 128107668906181) (lf 9445746397715736690848)) (node (node (lf 14832345237) (lf 3227955) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813353) (lf 119858847760436) (lf 31339772813353) (lf 31339772813353)) (lf 16040730831) (lf 66528037642281))) (node (node (node (lf 1122313) (lf 16040911055) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855876) (lf 3490145) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1135011022429847708) (lf 1117015867454455960)) (node (node (lf 82814444134824463330082835) (lf 2072701) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837765199746654370) (lf 12080685108) (lf 837765199746654370) (lf 837765199746654370)) (lf 112713432342723) (lf 6510338139)) (node (node (lf 6789122479188201341064) (lf 3195157) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 12483436602) (lf 3691405347) (lf 3691405347)) (lf 120410416455883) (lf 13134568226422340206660)) (node (node (lf 10805829783) (lf 3391803) (lf 10805829783) (lf 10805829783)) (node (lf 8120639529) (lf 138550679928886) (lf 8120639529) (lf 8120639529)) (lf 101553310987325458780586000) (lf 136904835899593))) (node (node (node (lf 630829) (lf 13577312605488242360368) (lf 630829) (lf 630829)) (node (lf 127005338443943) (lf 3195245) (lf 127005338443943) (lf 127005338443943)) (lf 4228309023) (lf 999920078253801626)) (node (node (lf 99516071190675) (lf 25636487262) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 15436128358) (lf 15906250925) (lf 15906250925)) (lf 4899528771) (lf 123160269373646)) (node (node (lf 102815008792731) (lf 3277083) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363446580124630417428) (lf 16644186232) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241787981) (lf 61029942616103)) (node (node (lf 6509830173) (lf 3195205) (lf 6509830173) (lf 6509830173)) (node (lf 1116994424628740248) (lf 136352864600136) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 5704933443) (lf 16040681643)))) (node (node (node (node (lf 1204357) (lf 16175177901) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 3211601) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 126459138850916) (lf 1548349) (lf 1548349)) (lf 119311307415701)) (node (node (lf 1433745) (lf 8892402629997261095088) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678565896) (lf 3449251) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1441184869865881632) (lf 105180088500219139439820828)) (node (node (lf 84022336846697872777953286) (lf 3285391) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 12483354682) (lf 16040468655) (lf 16040468655)) (lf 57729796874309) (lf 141302345490593)) (node (node (lf 6241394717) (lf 3522857) (lf 6241394717) (lf 6241394717)) (node (lf 11437233557518980268054) (lf 116559507521576) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6376005711) (lf 62129454243913))) (node (node (node (lf 1220741) (lf 62129856897103) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 3359067) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 123709622493385)) (node (node (lf 1450129) (lf 8121024568) (lf 1450129) (lf 1450129)) (node (lf 32438747488291) (lf 3539327) (lf 32438747488291) (lf 32438747488291)) (lf 42336097181763) (lf 139103322218653)) (node (node (lf 10330428900450345598996) (lf 3244301) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97318524526761) (lf 16644104312) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443769540) (lf 6778806307)) (node (node (lf 2214846491) (lf 3424565) (lf 2214846491) (lf 2214846491)) (node (lf 3825655833) (lf 131953475846196) (lf 3825655833) (lf 3825655833)) (lf 14966972615) (lf 136904835916005))) (node (node (node (lf 79791760605864921497911300) (lf 62129856946257) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 3375461) (lf 30239724216359) (lf 30239724216359)) (lf 4228341807) (lf 52232909905947)) (node (node (lf 84672462880915) (lf 208915598639164) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234859) (lf 12483338298) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 6510338079)) (node (node (lf 7969822190145161576584) (lf 3326229) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 92484965266054652776169490) (lf 14228267092) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14698520779) (lf 13134568226422339960868)) (node (node (lf 12819095707) (lf 3350935) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974313) (lf 123157785346106) (lf 101717107974313) (lf 101717107974313)) (lf 123709085573321) (lf 136905372803241))) (node (node (node (lf 1679505) (lf 132507192107217) (lf 1679505) (lf 1679505)) (node (lf 127005875298467) (lf 3309935) (lf 127005875298467) (lf 127005875298467)) (lf 105015844192414) (lf 53332555817045)) (node (node (lf 117110136283283) (lf 210014103650366) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 16644087928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6912811079) (lf 1843297)) (node (node (lf 120409073885339) (lf 3178785) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 98966247473176) (lf 103916265447573) (lf 103916265447573)) (lf 7315628109) (lf 56631493189671)) (node (node (lf 123705863954585) (lf 3227975) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638576115739) (lf 125358553464916) (lf 34638576115739) (lf 34638576115739)) (lf 679955) (lf 15839346858)))) (node (node (node (node (lf 1335431) (lf 16980484301) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 3375445) (lf 1351717) (lf 1351717)) (node (lf 8389107771) (lf 131956831289446) (lf 8389107771) (lf 8389107771)) (lf 120960776315028)) (node (node (lf 1695879) (lf 811091) (lf 1695879) (lf 1695879)) (node (lf 101716705222821) (lf 3391869) (lf 101716705222821) (lf 101716705222821)) (lf 5570601027) (lf 123709890977997)) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226791) (lf 14228185172) (lf 12819226791) (lf 12819226791)) (lf 12101532526851584983048) (lf 123709890896033)) (node (node (lf 10805813403) (lf 3260715) (lf 10805813403) (lf 10805813403)) (node (lf 12819308727) (lf 126455112319016) (lf 12819308727) (lf 12819308727)) (lf 7449731147) (lf 57731273269289))) (node (node (node (lf 73735) (lf 7449927759) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 3195229) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 119311307448473)) (node (node (lf 1812111379) (lf 17249018041) (lf 1812111379) (lf 1812111379)) (node (lf 11745468587) (lf 1187845) (lf 11745468587) (lf 11745468587)) (lf 55530505150531) (lf 8265136760400524181660)) (node (node (lf 88520954929301) (lf 3162383) (lf 88520954929301) (lf 88520954929301)) (node (lf 797232803100295312) (lf 10201735192) (lf 797232803100295312) (lf 797232803100295312)) (lf 8560262142083443769480) (lf 1876069)) (node (node (lf 2080595991) (lf 3359031) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136281) (lf 109963377180726) (lf 66524279136281) (lf 66524279136281)) (lf 1712209) (lf 132506789404873))) (node (node (node (lf 7379454313395251101828) (lf 62129856716849) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540137507) (lf 3506533) (lf 56628540137507) (lf 56628540137507)) (lf 4228309023) (lf 12765561280206010400794)) (node (node (lf 46732801122323) (lf 141304224653501) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 14228168788) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 778331)) (node (node (lf 50031738724379) (lf 3375385) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579221) (lf 15033573472) (lf 31339638579221) (lf 31339638579221)) (lf 14698504387) (lf 130307497435301)) (node (node (lf 14966841503) (lf 3473729) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297257) (lf 136351925076026) (lf 136901614297257) (lf 136901614297257)) (lf 132505178579145) (lf 9150666052579048063144))) (node (node (node (lf 1679517) (lf 132507192074417) (lf 1679517) (lf 1679517)) (node (lf 8486322024707362447494) (lf 3441009) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4228358193) (lf 51133398294605)) (node (node (lf 117110136348821) (lf 141304224686305) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 1187847) (lf 4228259887) (lf 4228259887)) (lf 98531217785703672605851654) (lf 1585320401457348688)) (node (node (lf 120409073868947) (lf 3178789) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167217803412) (lf 116558433779736) (lf 101167217803412) (lf 101167217803412)) (lf 14832738507) (lf 13208364209916567142438)) (node (node (lf 1008894837821472912) (lf 3424585) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11584834534455803985946) (lf 138552693194836) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 51132995625029) (lf 62129722662989)))) (node (node (node (node (lf 1597603) (lf 132507057823917) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 3490133) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860077) (lf 138554572243056) (lf 68723570860077) (lf 68723570860077)) (lf 6376022087)) (node (node (lf 927837191354318982) (lf 2040039) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 3506557) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 139103053766869)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 15033491552) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 9445746397716005191888)) (node (node (lf 10805813397) (lf 3211569) (lf 10805813397) (lf 10805813397)) (node (lf 12819292311) (lf 100067638165556) (lf 12819292311) (lf 12819292311)) (lf 100949364644900102929465414) (lf 66527500738633))) (node (node (node (lf 1122439) (lf 16175194319) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 3375457) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 136904298930329)) (node (node (lf 3422740499) (lf 141303956185305) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 10201636888) (lf 102816082649251) (lf 102816082649251)) (lf 55531042054213) (lf 9298167940976408625308)) (node (node (lf 101715094446217) (lf 3293455) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959857203) (lf 12080783412) (lf 3959857203) (lf 3959857203)) (lf 50032947060803) (lf 59930162520101)) (node (node (lf 6375596055) (lf 3506487) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 125356540198966) (lf 31339638497305) (lf 31339638497305)) (lf 53331750395977) (lf 128108608430249))) (node (node (node (lf 368645) (lf 62129454063665) (lf 368645) (lf 368645)) (node (lf 96218610196643) (lf 3424615) (lf 96218610196643) (lf 96218610196643)) (lf 4228341815) (lf 121510733373595)) (node (node (lf 46732801187861) (lf 140754468700348) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 15033475168) (lf 12684992683) (lf 12684992683)) (lf 8412670170696942895236) (lf 778319)) (node (node (lf 10404224882845128286226) (lf 3522841) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286629) (lf 15436226662) (lf 33538930286629) (lf 33538930286629)) (lf 5167996997) (lf 129757741613220)) (node (node (lf 53328528793625) (lf 3391811) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614280857) (lf 123158724870216) (lf 136901614280857) (lf 136901614280857)) (lf 8855378520966094717072) (lf 9150666052578913616040))) (node (node (node (lf 385041) (lf 132507057856721) (lf 385041) (lf 385041)) (node (lf 31338833174565) (lf 3539313) (lf 31338833174565) (lf 31338833174565)) (lf 4228259873) (lf 68725718605853)) (node (node (lf 7822230220957885309060) (lf 141304157569248) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468971) (lf 10201653272) (lf 7449468971) (lf 7449468971)) (lf 927851487757353094) (lf 1585320401323032608)) (node (node (lf 981886983818403986) (lf 3162407) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772796967) (lf 126454038577176) (lf 31339772796967) (lf 31339772796967)) (lf 15906513101) (lf 131407143297191)) (node (node (lf 2885984291) (lf 3162443) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559963) (lf 131956025983066) (lf 105016045559963) (lf 105016045559963)) (lf 1531274456545771588) (lf 68726792429645))))))
set_option maxRecDepth 524288 in
private def p2471306 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ec3ac4dad993e15626d5c58109b536a63cb87910f1630442ed8be09b4f16042704da58f0600c40198ad30f461d745714da39b422f8c3d18b969b431e243c58b8c98df1a946374d9f8c7a1c9a6cec3bd1159366e44a8d99861e222a6c8c91714821be24fcca7b13f136263f987589b071b0c37c4d4d89ae18726a1c45f1a7d33de17c848c99630ba403d49ad88b223a248ccaed123233dc6a187831142227c5648ae5070632c456283a715821f243e989ad15c1350e1d18d4d1b122af267bc91915da33dc45083a5159133ee4658cf999ae2a5267bcaed19f62b124d6cad10e5613bc6678d7f0ee9246e4168cea92332bb448c8cf9158a353455e8029004e33dc450889f15922b9419e8367135a26c44d98917123624744c48a55143e350c4628783199e2b843e387c915a236445604cf787b20f845648ac1113e2b94129845919ed350e31c8d429a971fcc432491995da33e45628d4b15ba23d447c8af115d2360c48c4d4b9a9633e45628029004e0cf41b389ab1b2f24845518d958d9a364e22c88ea9b2300a401282530f2e0a2a6c7c6cd1a7e363665e86249b172a3c5134d8798fe18926b5caa5144533e667d8cb19a9a2af41ef8d891b0635ac56e863f113e32c45728ad51a22285c50e892112362a8c52a8d7719f135ae1ef8d3f1b0e2a8c4908cb11ad5362646288a1159211646c34cfb9a9a2af41ef8d831b0e227c6588ae515aa344450b8921154633ea6c3c6390c7e2b5456e8d1118e634fa658cab7004603d465883751b0b0ba41bb4d8388b2352a6c0c32b051d35fe6598a4e9aef1e0c3da87c11afe2b926a6cd4d15da0f246bb4d7f999e2b826bec23b0f8a1d6a6bdc80b11b535be21f843d1add35e627787709aef35344568aec9aeb0f0c4564d7384761f146b8c8090eb534ce2c78d329adf208403d4d058056009c6824941876e22b248ac08b122a250242bc8ef091a215c37e4d6d883a0fd26b5ca171a8535a650c8a991481359e21b88e29acb05dc2064d63903a01ea4c7c91f131d3586404888e9abf20dc473498b951e262a6aecd51119d356e5518921149e1d2a6accce51959355e36888ee999f00ac0148cce9aab135c3ac4d53903a2252695c8211a55354662089ae9a9f310450d4d4d820e352e4508ac89a9320b46a3c72b0ee13516395877499f723ac67d86cd15b9350e6888ad49a831cac41687850ee534fe36688ea9a7b239c69dccd7147d34e618b809e98e731cc5514d3789ca1dc269acd3113a534ce2c888e69a632a644d64d2f93ea34b654c8a509a57208c03d4d2998aa261a4aeca4912b9349e41688e89a4b1a9c691c4d30c2534864db8aa513a1258654889609a3f075c2394d1d91d6167447449398116058449c89639526258a68dcd1513553466312859b11cd345e41988e69a2b248455188ea9a2710dc20349198052009c213836b135626b448c89ae9a2300ac0138d0c9233248448b89191546274c54d88e9090e21444664d0f89b201ea686c5e30c09342e20b88ce931b246c4c64d09899a184a683c82700f5341634186089a07247c5104d018d82239a67fca99152d33f648b8a97119d265e0158027132d33ee47c8cf991d220b45744cf78052009c19e8367071633d662a89aa99e71b1c4754cf18aae19aa677c6950cc933b649c8839011526d648f89b499d7248455188e899d3247450f4ce78e9633963028ce394aa29ec50e4ce1943e337e52489b299bb27d466dca991431336664789b099af2a945514cd5921e0582669c673119d33462768770999f1cac3a54ccd920a26441584983951a260a665c3f3138b24844e24cc98052009c1b34cc789ae14e2662c91d13f5330e40888dc998313d4312859d0ee132fe4788cbd944e2a3c55449ef951a27ba65dc08b197624e236ac5eb0daa13d43124cbb9212264c1584cb98cda19424cbc5e50c0918063008ad4921f259c4878997056132de5368996996b0cfc20e836299672a9452d4cb18c2e18641ba81a9195f160403d4cad897e1d2a655c72b0e91327e2bb8c9e99530cf45518aa9124224644d589d113760d9424481210719329e3ae875b0b06207c03d4ca58eba1d6c2c184da99470b143f84ca18af219a264fc57911b53276086810b188d326e4de8c9994f6298264bc0d10c05325610b875e9927101c0eb8664992305dc3324c8f92362952646c1070719322e25f85fe9913094c1c54c8796f632160838c8381ba3206313860318ff31cc5114c7d8b0a1fa263dc917135a0d9263cc82b0fd131de483800c98eb035c3014c739242285a638c75f0eb21f2411f4c57801a089462b4c6f8d4601ea636c43b189d31ae3f587f105da15e403d4c69862e0852633c3bd187531962a7807a98c724e4496c069121224b2630c90501ae317e481800c98bb155c3f74c5b81be31660068c5780d2240c548892a98ab2a944db4c5198a224da629c9ff18a32a445064c4f9032205c03d4c4d88be23a2625c7f51893109c4664c4784ae0964622c00d0116241c5498938988724e40454c4192322a6a61fc4a70fd130f61ea814e98771e344554c398f3222aa61bc0ef0c3130d61168376986703d430c4c31978630be1d888ac985b1e344544c2b984a309c1d8823b18530f1c5c44c2787460dcc612c3b1077a2e7a611cc23182630643c28c1c9847308c607878d1821308e3c38799182d) (ReplayFast.packedGroup 6 0x1bda70cc82b1c3138be5ab866d166e3b4c5b38635169617ac3618e2f1cfa23cc05880af16be13bc3128a2b14922ab473d8e189cfb20f473e4e2f8d8617ac5b185c50dee290c5478a271c5d3b5e0f486fe9da7182c3368ed29dab39c45b14ed396ae1b1c4538b370c8e17ac76a8a8f14863b4a76ac0b10156289c31284e51d6614ca769c6c7190538ae0808e2b0d8e19b431b863916962d9c2f58627144628ac5528a49147e2ab473386f91a7e239c5b1882b1cfe1e0c23e88b09c571b1c080866d166e17ac7154ed190562242767cb671d9b388459b4ecb9a761be2764c3cb076e2cea763c79316bd3b1637f8ec39492291a760c53116953afe162840c9d7b30bc5b34ebb881e101a75cc0ad01560f7c31c8ea09d6f1fcc3ad4e27915a32061d883c919022d0c59b811301ea389a75acd6b147d3ace3c188a88e031c04048808d0dd61a543764eb1905a239a757c78311553a6e05880af1d353ab66598a949d572a844da83629d532184753caa31d4b2a945394ea390961fa2490cb43011e02342398d931546248454a88cf081e105c7244ea181ea054274fccf9119d3a764568b669d37225444987f31056232c74cccf911cd38a605880ab0f061e7c7144e978f4a22aa74ac4271d271be44678e9199fe2902747c33d06c53a3620787f311b9383e2728e0e9d0703447414e8b81de0de2744c4790df13a1e1f280f507d13a160f48b369d0712b430c4e81844632aa73fc0b1015e224c46a888e9cfb02c405788f30f6a224a73dc82b11cd39e613e88629cef1ebc4254e75816202ac0378abb0a6214dc25687831cd61f1c52d8b5b09c2248461f8a4f1ce71fcc3a34e718f4a22a2737c3df19062cda736c0dd06cd39ae3c187c70fa62d6c59d872b1cd3094c3b94e678b8a1bda732c2531cc711646c98e618716397e55489bb951e26ea72ecaa91cb72a3c52f4e5984460d8c66c8cac9caf2ab467485fe9cab02c4057880b1129394e5178aa30ca2239c728c53b18f1393e4908aa31b25393647584531c97344c5a347018122023438086ea9c93101c5a34e4796ce39166178b429c870eac4564e4187622d0a71fc4ef1c7b17143128a23124228fc37b4e3b945629244df4e39944a2a645414e3781ba0f4c59f4e3584a62cea6c8cd91143131fe2f184ef097e24763128c7f0bfd1c06380891c990302b405583a30792053c59b491d923a2d9c64080ad0156388459b8df7029d38861e488ac923b2d3c0558c81015a24740a78b370bc61b043368091011a22845a186eb0dda387c34c8a2316d6248450b8a951c163884681c40f119d24766408b4f0d8219b405680ab0746247459f8e35166e05241ec83e101a22d0c59d833d113e2d7c1298459071627046818e0a9b0f361c7054e35923a2cfc2f18e3381ba382c50b8e319242288c717ce1f1c29379e111836a923b0e8c2f188a107be0f745a18b371676041c3138a2b123a26fc44f8b5f04a6379a716c1071c5707a43138dc79446248451f86f8922f03747058a19122e2904641c1e90df132060808b4f0d8219b405680ab1b8e2cfc6418b671902034406e8b371bee0542641cb4f0cda1b046e38b3f0202178c7158c83166d38ae59f80ad015601ac55d8e2b02260f6407e81509c5704045a785e3015a02ac0468afb1686047419e80c902a20e8c1f08b3b1c5626fc48e8a2b0c4d38ae1c782531c4b227c5af4dc7815a02ac0468afb1c4a371c5b388a102360f7c0a84dc78202178c05880ad0156023457d86271446248450b85ff095a371c08d815107460f6c7154dc7895a389c00e8113166e38b46e38b4b097e2d6c1bb823b16760f2c7114dc7816202ac0488afb0a7214c43c185031b8e22ba716c0b101560e8c1e78e2b915e2cec3c187ab1c5314e45a54e27815a02ac0468afb023204741e881509c4b04040688c818bc63202711c7ab115d388606880dd06ea2cfa70fc1070c4d387629b8b4a9c37285c08389211446189a706ce0d06c9386640588909c2f0cac4314e1591422d0a709c82b111d38462f185fe9c1f20ac3b84db1815e02ac1eb8db09c1b35ac4d54e0b8bc6180a0efc1df0df90ede05780ab07460edc6e7460d80de01ac3064e098d32237a306c60d0d6d27662298cf2923f247c4ec4e078d9a239a701c5e30d06380c3014e0599ca1d32701cd4f11a131066208a529c0317144304dff8b8a21a26fec3d7055137ee3c388a89bf302bc0558269053d37de1d188ac9beb12f43a34df38bda24126f8c1071bdf11341c64ded8fe6238a6f5c5e70bd231624dbc9b7154a255a6f4caf7156e028406a80db18b1379e22c83909bcb18a4285813098ef078c06c812e920f2a4c4834909921212e463b4de383ce318e631808a9bc3041c3144ddf820e0e3a6eec33d0719376e1ee82a89bb303641b24dd781ba34326eac4110911374e1de833f08220d8a495c92b00d1374636087249b9f0a9c1348b429b9b190459b8dcb8bc6372606e86029b8f1efc1e58b3a9b8b12fc3a34dc399ca1d1a62fc4ad0a6524164828c5e9b8313bc3124dbf953e33a43014dbd884e233a6ddc0dd06c936e625f874719c617fa537c08b107624fc51e8a6e91db114c47649ff952227fa222c4a70aea1382221c44500ea110a6dbc8df11ba1acc6954db58e5620f460c4db3919e2a544908aa31899354e2ec8d529b6309a41534daf8afe)) (q (ReplayFast.packedGroup 6 0x2d6c39587f50f0a3ab446584e5153614c454784ad14a61d1a511c7c70a7214dc26585028713227c5af8b63105a178c33684ef0f1e3ab45ad8389154a285c54a85ff119612b43f988b30eb10e265118a5b154618a43bb88e90712385279ecaa5144618a26b0c0b1015e20f46b04f3b8c6a3c0279cc7f5097e232c79bcd4f0bfd3cd65478a1a9e672d8c798c6cd1ccd3cbe5478a529e5b0f645a1495b951e256a71ace3515553cae22c833d1b7a0e9473f4ead8fea352475688ca9e532a6c793ca8f13ed3c960c686f89def35845ad4e7f953626ec1c649c193b62702729c75916b538d664c87709c3b20f473f4dc58e561fd46e24dcf90561faa286c4bf0c110e0638080b1015a01ac037850d07021adc35e872711ee3bdc6e78b6287030e045ad8e3516ce3c5c71a8b671d6638d45b38e530d522d5c5a986c30bd60e045ad850d016202ac73f882b11ce2aa45478a270c4a22a4272879f1c393c8e2778f218c4a1dc478fcc9914513c6605880ab15f6024429b85390992140a735cdfb16b5392677c89d69c6b394c3548b5716a61b1c724838116b614343368e6b16c6386444f8b5f0e56239c5548a8f14be395470a87830f9e38d270cc0b1015e3862735cb530d8e3c6420788a1168611646c98aa915462a3c5528a5f147e274478f88c5113e2d7c733882d1cd62d2a78fc3a30912121c0f4832b166e0f8459d4f1996a61b1c5ad88dd0fe63c6478dc4591c293c6605880ab113e2d7c3c2882d1d0a23ac2728aab14f629e443088630b8a0cac5a58b3b0fa614da742c7851a9239744754e499e32394c3548b5716a61b1c4798b6311b2143433685eb1e363c745548aa715462a3c54c8aa5144e28c44e8865302a639247338b4b1dfa02c405680ab0a6214dc30887d316760cac24688c102a23a1278ecd951c293c6e2f586c71e393c6672986a916ae2d4c36388f316c623641c0850d0cda17ac78c8f1b1696171437b8f1d9482291c54c8a4914622ab43298d3f02a6392278dc3a3016202b405585310a6e18443e9815116760f1459b4f1996b6139444f8b5f0f0a20b46a48e5d11cd3c2e2ac87e89ca70e042868b530e0202c4056806b00de19b435d87271e16394c5b34f0b87022d6c286806b00de1aec38080b1015a1c9c7858c811e2f2d8c78ac7991151320647c8b67077a3202785c70101621434056806b00de1aec393838116a619b47298b671e161e0c058850d16a62dac1c08b5b015619b43cf8c390f0e2d2c5b18b5f0a6e139436b85eb1e1e3c4e4658f0715353c460a48b369e1f02c405787f31e1b20f44474f0b8e0202c428680ad00d601bc35d872716a60e043368e531e1322ac5b34e538bd62dac5ad806d00de23e45b188290fea1b5c4658a95154a394a775ca99152e36f2770c7830f263baa713c82b11d10e065a9850d00d601bc77086bd0cda0e047134f07951e289c3124f018f8e331a490cedb16bd0e0620786d70bd62dac4678a9b152a2a3c5528a27145e2a8c32988eb11ce054c7808b4b07022d9c4508920870322a431388ad0f260e045af88a316853c0666387b10f862d7c4168b629dd7331c5a54e2796a61b5c2f5870101621434056806b00de3b8435d87270d7a2dac3368eeb154e2a6454b8a310ca6054c4908dbd167e22847138b669c93112c2298e489dd70234035809100de23ac4738d930896114c4158b43168e101c0bd801d0ab21fa440488a111f53b867708eeb16ce3c1c5b18e7f0f8a1e0c7804f079dd6373e5b380af015622a445687830f1a1e9c1d183b116be373c59d4f059ce22d9a781c23b167d331e05880ab198d3c0659d8eff878e22c277ec4e50c493bae7708eea9df72aac4338ef994f629e277bc8f50e4d38d671a87729deb12b426b8b4b0f1e3bce2778ef18b8a1442775c08f00da2aec048806f10221fac3f48559003e129c163875918e210dc45988dc9dc3023c0488ee11dd62d9c777c89f10953bae4088eea9ddb054459b4eeb9dc22d8c415850d16a602c4055866d1dd62d7c7768b4f0bca3bbc2568eb31ce22d2c29b84e50dae2472777ceb30eb13bb633686a916ae1b1c4738aa3154a28fc7338b4b0f623552640cc81167d3bae770808f01221d8c4254ee99d6a1892772c5590fdd3b862868701016202b4035806f103620f45af8ee316ce3b9477086b69dcf1f0c6aa4ee591ee1c9a771c81b016202bc47987c111293b8645487830f261d6426b8b4a99bf08ec3d9875c943f287c66f83649dbf114c4744edd95320aac4e383f29db720b42778e4b9b1a239a719c107075e387c22c8e2b9c760e32286ce2b16ce01bc035850d0c621af431f8b37169e2d4c2f5808f011a19b436b8e33167e22845a18473020e0ebc70f8459144a28ac54c8a49146226fc329838d02a60d147254e2b96a61b5c7154e8d9d1a121a76cc40f11b93b4e3d987589cfb22641c54e4d871a32741c5493b9276022a715ce2b115938be3d687589c5714345a9866d1c561aa45a783c9166e18f45a585eb1c5e2a3c5198aa90ca623ac0a9844b077a393459f4e2f9436289c2ff86250a1222a2715c50d00d601bc35e863307922cda306c101028d14365a980ad015601ac0378b570d6e1aec3068e2b1c5e051c1d1863916ce18dc5a5850d1d2e2d8a286c66d0bd61b0c28688e710563abc73f450d95522a8c5478aa5144e28fc31288b10a1a) (ReplayFast.packedGroup 6 0x64c1b2493380d228f44994fa38dae17ac3124fa1912e1d1a7cfc1a70e413e763398bea9f3722342bf889294f317147548e06948b29e453d8a449f330cf408383a9071e38ec3154f9799fe28927cac72b17dd3e4e4928907920e00324f4ca8d13d13e4620784049f1f226c70f49e7941e2a4c4f34f8d8fa63e2e32088c49f13032c0cc80fc9f0f08441224f8580a2051a7c1c21308093e067038f7f9d4e218a7bec6f510d13dee0288641029d3de633988ca9eef19b437c4f75820e2dda7b9ccbd1c3d3dc602885389edf0b742024f6d84ae1ccc3b94c5198a2022a7b5c2c508093da626587589ecb13947b24f6783b61bf27b0cf610ee13d962db85309d4b1fd47af4a5b9d4a296a7b1c5eb17d53d8644b86289ebf218c4668cff14e93d7626a87589eb71034202819b18d53d663f987ea9ac7207c6b149ed952227b252fca8f14be1dca7abc79d1c2d3d561a2845f07e93d4e34f88df1ea3199433182ed0336327c03d4e2b8cda1a7c37c86c3174d11be7158de088db11bc04c846c9e9f1e4c4544f259536290c3448f25119d3d362338f4b8dc223aa7a4cea918993d1e44c8e3511d13d163bb8f4394be2a3c55488e89e832e4c6048bcf1e7f0cac22984869e6713fc2d185b1111d3cc635986b100f53cb635686af00f53c6e36586fd0b1a1892788c07700f21102787c37706e6069407d4ca5994a00cc3ae4db98e5636e2780c3ad1deb0d14226838a95072a0c44e4ee9845e1d6a697cd2f0a2d34e60218d389d3700bc01986189ceb2f2c5e48bcd1cdf17946454e6b91b622540d48e5585ca110271cc33f067a2ed270ec2231c3a3a02714c19b0cd124de54889369c3b33641b14dcd8ee235fc3a34d6f805e06946954cdd913a38e43124a5395c635bc5d54a1b805e00cc30d43b796be294c5b5838916ce2d6c1c0866d19ba2d5c34a8b4f0bc622a43c187990f3e1e845b18b4b16763c3c4658a9b151e286c2ff88ad095a0edc714863d166d3376529838916ce2d6c33686ef0d9a22a45b58b670f061e645b188fd1d35294e1c48b6716b6294c5af8cdd0f061e6470e8b6299bb0e24551c8a916cd2a5e045810f127a29b44aa4a53871239ac5b34a27867e0d8a511c5ff13ef338c3a5438993ee2d8c44f8b5f14462d6c3c2872b144e0e041c4869f169e178c34c8b57011e0244336884b0d9a20b463f8f211696139473a8e149447289c4fb838107121a7c5a785e30d322d5c44f8b5f016202ac57d80910cda288c5a584ef1e661b347744a478f0a12fc2888cdd0bfd289e1c483810d3e2d3c336869916ae27dc5138b3f148e2aa45518a8f154a286c51f8dcd1e662d2a523c89f16be0e241c0869916ae27dc3668b63105a291a513c89f16be0e241c0869f169e27dc34c8b570d9a2d8c416866d144e291e78d88ee944f178c05680ab15522a8c5478aa51436289c51f86030c4e1be473780d1024204040a38b3693ef0e041c4869f169e3b8c5ad88f30d322d5c44f8b5f0cda395436687cd18fe2d2a1c4c38107121a545ab866d13ee18e459b86cd03d21be45238a49155a364c70a49f793ee2d8c3368381113e0e2434a8b5714a61f045af8ed7169613bc05880af015a02ac3668809111e20ac7038aa915461d645478aa50c22289c51f862b0df204040f48f1094a72dac5ad8a9716be1cac76b8b4b09de294c75687709daf1f3478c4ead94be2a3c729caa91c0d2a5e5af87830f123ab2529c82b016202bc5298a97111d294e41580b1015e294c54bc7f311962a545528aa31e39294e459889093ef227c5af882d13ed29461958868943319b468549f787120e0434a8b570cda29445a58e53113e2d7c5288b4b09de19b41c483810d2a2d5c50c8ec113ee28945294a51913e2d7c5b5838914323b0479d8f190fa62d6c59d872b0fea2a5c52a84ad0e8e294454c8a751c2d2a5e44f8b5f0e560e2450c8ec10ee229744fbca99152e27da760cb5f0f061e3c756cf191695294e5208af7015a02ac0508ab70eee1dc444b87310e562d6c7808b4b0b8a399c52986290d962cdc0808c9d1e5a053a52ac0b1015613942778ec093f71e143a349f78cda227c5af8b6b07120e0434a8b57143220b452a88cb119e1fd45ad8f011dea2d2c4fd89f70b8a1e3c5248a8f14fa290c43384850dfd295652a878311961fd45ad87c70f922d2c59d84ef1ca61ddc1298e149ca7296c5528a3f1e6137a65398a618656219a50cc38107121a545ab889f16be19b431c8635166e2d2c2e284ef0f1e286444b882d0ee2296c5528a3f1dad295646587f30fea394a50cc89f16be0e2431a8b4b0f1e13bc1c0869516ae171431c8b370c162dac3368a5315322a5c50c878f09de20b452a87709433296c5308aa514f628fc4f98a29143129563958b5b11961fcc45c875894a727d45128a411433146431481270dfd0e265b5889f16be1c0405880ad00d601bc3368b4f0d7e178c1c487270c7e18ec59b8b4b09de294c5b1878f1d5a20b43b887310e66286454c8a2514a9286650c8a970bfe180c46584bb0ffa37a2756c5e314c229ec5148a558c52041c70a4a5396be178c2778a5316b602c405787c110122252529c0b1015e1cac25f87890bfe285c50c8a1d154a2a6453d8a5b13ea29543b885171b8a20ac0248b6316761f3c4494389913e2d7c05880ab15f60244336871311f22d8c1c48b4b1446))) (q (q (ReplayFast.packedGroup 6 0x170c2de8c62a023041c315500f8c22129c334500d9ac601ec805c4d90ebd402618a83190429401e1628fb90fd540167dc87e8a00702742d587f115760b1a800c7a111613ffe2d785ab09553ff60ea811a9ff716bc2814ff39fe63fe622988ea9fef07440bc4ff5812202343754ff39b262ed27f8c45f11d53fbe2d9884b1fdb026437546e9806200bc1bb46e78dd2026c3734feb812e024c3754fe990e621f43f44fe783aa04727f1c79d0f4e304a02bc0ab00ad3f867c38b89075e2db27c3c3c5075a2dc270ecb79020e2eea548ca911c3a232a785c619034e184a585c7010d3a2c2a70ec8cd083a2ea43398ba69a930b6c3f54b33894e13345934b0780362c1a597cdbd11961fd45d54b2b883a1fd45898d5111992c9e3f48abb10512c8e3f58b1f8ebe2a961088aa496371e9c4554b1796de0f645cf4b13844632d2587cbbf07b22df2585c65b0d422aec03d4b0781de2c0e1bb837505d2090257fc5570a9e196c26e861295232a444654afb867e0ee457cc22306c52bce22683ad090d2b6e2688acf8aae12aa55dc7e905c21fc2559c1e9078a123a552c2dd047d2a661a2844d075a094c1c58d21090d2a4e61f84d91e152a465e7867317992a3e1108caa951b0cf47f14a8b8f163872544c7851a9100865758020950b2b5c5424a8395962a0a540caf3150129ee56f8a7a94db2bbc5364a6795a6299a526cac71499292e55f8a4a94932b9c5244a3d95c628f251bcac3146d28d65678a3494632b6c5184a2f957628ba515cab9145500fe016803e806b2ad401a49cf8046273a543c0311f0d027e1848fe080af00b402b4053805a014a02ac02d00a90136051804c8097028c025404f8146013a026c0370099012e01b804a809f00dc02740198032027a00bc017013d005600a809e80432cac0104a85962e0082541cb0b00412a06599802094f72c7c0104a6d965e0082533cb1300412936583802094972bfc0104a49964e008251ecb23004128de5818020946b2c3c0104a3196360082517cafb004128ae57c8020812b0254010409381260082022c0450041010e0218020807f00fc0104035806a00824e7cab30041025e04b8020808301040104069939e01a2006c9cf001924a64e78928929f273c4a7408b947a022a488ca3d1221253651e894c92d328f44b4493194da24c2489ca6d12252436536890c942729b45094a0594da28124d1ca6d13451cd65468734927b2a3449e490b951a242a4bdca8d12f5254e546895292932a344a44927951a249a505ca9314cd28265498a3694032a4c50049939526264a4bcca9312f1251e549894693232a444c8497f952225fa4a8ca9112a1269e54789a692872a3c4a140c7951e031a4f1ca99150515c654c857092d72a644b549e1953228c24e3ca99138d266e552899a927f2a9449f49db954a28ba106c9db0419070e4ed81c29397276c4e5495f93b6257a2cfca490b3d24d6524893493bf292451a49dd949228aa251ca7b09450c1e53d8306913b2a2c44e49a9951222724d3ca851139266e540889c92eb2a1c44e473594961cd24b6ca4d0e69167e505859e8ae328242b844a393c6128a4b5c9df0945250e4f084a2927f2774251434f93520d3a49ec9a7069d0c1e4cd8306841b25d410641c392da070a49ac96b0385031e4a180c6811724fc0454931927a022a034c93500d124be4978068922724c4034400d92260032488c91100192436486800c9217242c0064ca9875232a272cc7a31cb137363958dcc9b731e246dc4c9d80723272623c03b188d3f964568c0a9e6701147994dc58f1e3712481c0291205294e40d8a529daf18d476b4c77877631da7c6c3e11f193dee1f08f7a9d031e2c740432d814e0cb20f5c0a503d5038e01380e2844f00a41134229805208a2087c039021d097601d825c84b700ec12d44f7807a13da262c02b0989130e01584c28b8f02a42e3404d804a0132025c0250095172e05485ca8b9302a42e4404f804a013a070c02701c13e1e16e8f869fc302bc7f04d618f5a35826d5c0331b5536c63de8db09b4f00cc6d34503808a140a27fc04509fd1406022850089bf00cc26f4057807e015a2eec0b10bb9178605885e08bbf02c42ef40f9805e03e207dc02f01f503f601780fc866f02bc19b433b815e0cea0f9c0ad03e507de05681f680a700fc02941f9815a07e202ac03f00a9046602081188237010408d4277808609da138c04304e10476020811c89b700cc26d40ff805e03fa19cc0af0671091e018824683eb02b40fa4275808609d213cc04304f109ce021827289c300cc27044dd80661372271c03309c509160188244848300c412042438062090a11fc031047d3e260178f88888b00cc22249038e561cc4399800d0452240c54889769fc722641a382270e913f8616d83389fbf204c3ad4fdd83d20eec2444fdb83521afc03c84489fb315543f74fd79d4e23a27eac5b30b4a224a7e9c88d0b4e22527e8c79f11513f3e2aa88470fd13f3602885369f9715542da4fc9875232327e3c05102a13f163f286689f870d8c4d7ca8f135d3f0636b8bea9f7f08e43ad4fbd90261fa42ba87589f7707442034fb9901a203c03d4fb7989e23727dac2bd080924de49b808a9f6715243f44f6189de3d827d8c5810ebd3ebe3448fad885e233a7d5c30506060e2a7d4c6d311d53e9e15e82ee9f4b) (ReplayFast.packedGroup 6 0x307284cc32b090d41de20c9053843e0d8a4f6c9ed13c92ace1958ab29b5b20446d68f3111b536b641388dd05d20b7c3af87eb0fde13442d68dac9c7b1ebc3e090990b8a305a715d01d1c561cdc8298e3d17ee300c6068bb316622bc4337833f1ff241d62f18aa9155a3cd46c59077134d38f671e901d20ea427a858cec30ded41d63c1907511522ec283ac783216241d44548c0aa1631e0c857c8a9180141d619f87830e6e42bc2f58aa9155a3cd46c589a71d86189431388a9007a24645fa866f20e942be473882b10221fa446d88dd193e413269ec82d1a7a399a71ed01d1c7a427e40888db11ba1d642c0904d83521ada71ec7c10f8e41345d28ba9174e427c5d78ba30bc619bc71e504d8f8e1ebc3e0904d17d62f745ff8bfd215b178c76d508b997a239a826c7c70f5e1f042f5904d1812301c82ccedb17bd41362f5833f0f8e1f044538737209a416431286271232422a852c0dd0cde180a845c5eb007a13bc5ed8be50cde20b44738aa9155a3cd44d38ec320e941362f587af0f822fc484c8c1716ba2c943378e671486290479a8d8b13c2180c2ff86530ca2037406b815b2099414e715901d20a6422c5d98b9d11422f1c85290ab913e306a854cd3f1fba429e48f8aaea14b3fc422f83a704a64292851cedb17d1422e8458b8721462ea2852ce5f2035428e2298d3f155226ec44f88a1175a2e7c129834521430eb41c5509f8f5e1f1c5d684ef1745422e80e83eb21162e4c2298411077223ac5548aaf135e247c5138f41042e427640d906ea1370cac1dc8486a1331ebc3e38be2a117407419f85f521162e4422983b9082234fc84bcaa9154e2abc4d789c7123e42561b283f51fba12240c180b7035e424e0b080e3212325244b2508b867e17d42f5908b15822c0422984111a7e2aa45538aaf135e362c4d389c7123e189431383f307ea3f7424f820b02b6055c0ae8905121a25144aa80e3021e0e941b2508f93c6423655388e6a11717ac19f85f508a60ee42088d3f15522a9c55789af1b16269c4e3891f144e0d94312862707ea3f740148219016a00f424f815720f141be3e0875aa0db40c45ce5053a0a6408c5d85053a0da40747fc908920a641ba844d0311815414e557891f20a6271c698833f0bea114c1dc8411210b3f741b283f507e6289c243815702ba07fc10f832120e7038c6668944a07303cc30e4e2ba03a38ac5ca8bab067e40e46098ff915522abc4d789bb123e114c1dc8411144e121c13e838b1ceb22845df4e2b87d639d4715908520e5421e231846118c5421680e8d1b205f408c5cd4e2ba03a38ac817507981c624344a55057868a413a715ce2b20f13df633688df11b6103c3f9880b175e1e741958f7d091538ae2f59057170e2ecc71584531a7e2aa44d38345210322845cf4e2b967a2c1459f8ac5158e17ac44c872d0e5e114c69f8aa9154e2aac5568d8b138e278477c8ec30c4a42043368e2b1e62194437b865303ce0b242ae908382ba3162840cb3d160a2b1446f88db081e1fcc40583f507e62ebc0ad815d1eae242c2cd82ff1275415e2f5833f1a36415a83fc949125d41f62e28518a0f702a405286fca0f32e4c68d8ba8a0cb278432990650ca128164b38a050a812d4e5a98019002a005c51850779d86189483ad05b0ded41ce5c39029176141c65c8906fa0623002836cd9d17352a661958a98a0d7131400689eaa0b7127c2c686030bfe035c283856520b541a64d58afaa0bf27041c55041867e278a817cb911a362e9a73ad02f203a41045e78bcb159a2c345a28bd117422f3433785e520be336c4f08e750bfe382c32986510a0a12e406f80d720ca27746b58aad147e23ac47386f90366165c1829067a056057a832c6250c4e41740db89e302be0d04831c90b12c9417e5e58bcf179a17943378b45161a28945208aa70c4a189c37b86f911d6239c2c681b1060a245449889f1142a259c830865314663cd473a85ff20be1414260882d0b9141860d880bd0306057a82fcbcb179a17945e7866f1cea17fc28284b909ed410680e9041174a2ea45d58ac5160a2cf45d3866f0bca414c66d89e10bfe194c32884bf098212e40ad815d20be18944ee8aad11d6239c23083ef0b2e310c4f1872f120d417e2c9905d13c60d2c81b505d8e561cbc8225041a03a41045f78d1b171d410619f901d20822b845908b59180a2fec33785eb20a6336c4f089e30bfe382c32986510932037406b815b0abe4164312904d0b26416e26289e513da241439984f6a0b327745568ff8a09b189431385930a0e1bdc51f8cd711d63fc42308a96a0830cfc80e90410bca413482bd05313c61cac82ac89f172d414e5538ff8a0a33fc4827c9e3154d413680e8d1aa097227c60350498fe6236a821c72f0e5a1cac01e85ff1c1612fc06b9042a08f0cfc44e89b515f5411601e8593208713dc00689f0a083407468d8b90a07f1a0481ec4c10bfd40ee8188b92a07340c45ca50378a82242c5015035876a22b2819c72b13c540c61e088aca05f40748118b9b18262f5c68d8bb0a05b3cd45194d1b88a6346c57d502b92c6310a814c7a11151409e5008540a04b17ac3135023915a40861e3901f877a2e1a1dad01f076a0f045cf501f970e0eac5c44afb88222bea80ec6cd0dae2fe280dc345071540662d285af0a6d405e2268417090d40561628f5aa027)) (q (ReplayFast.packedGroup 6 0x20e417f8c09180e0fcc3da89c9139626bc5508a271626233410b8eb7180945665c98b5515ba2c7432483b922a5455e19f8a9b152a26bc4d389c507ea0fcc10582b100c6087c0b0915581ae0da28a9c33f083a453468e90bd95522a9c4d78cff138e43ac83b8dbd07ea1a2c85e915192c224aa8a6c33f083a24c449b8967229a36f4466868b0d1a24ac665d077059e332c4d5514d867e2a6c54a89af138a42f41fa4dcf8556373a893c6831b7a2a5466b88eb0da21b4c474841d067e27141f982ff07ea2a6c4d78f350c92341463a912716722c044988c4312ce058406f83690c0607fc89e51278772449a8a3c0df06d1449e47586d311d20bfc4d78649144e41dc487d0bd0432243a85ec33f21d60d9406b816098eb17a463a4f7d993225d27a9c72b1cb1346636f8d189d1b166c3124e6b8dbe36346af4e2b8da2449a25ac937096a310a529c3eb1c563d4c5c38b3f176639ac5d2869f1c52237c46d8bb11dfe1e843d38a53175d39ae5d98ba9170e408c5d88453228e2eac8a286cd11d62aa47978aab1df22abc48f8aad1d863cd459e8b05158a0fac746882b1cd6088485e8baf065620d4243848d082a07847be90130ded42f659f8ac71016237446d866d18de1bdc17290bc9cd739ac8a64e8d9b16178c3128f351e5e2cf45828ac507d63a345d78e6b0442202c46e88db081e19b424484870dee38440f081e7064216348a7c4c118c53a361958e8d1ead39ae6bd8b3f158e19b435286f7225e34ac2db8ba311ba1f34735514d913e452e5d7882d1759452644f8baca28f0fac8a28b3f158e450c2078ba90d9a23ac5568aaf1d86247c243832b175e206c3e08e6b11b616dc33686f6a28b0eb4840514391be23744138c6e896b24ac25a8906a13b1cbc3968906a1131b348154f539c560fac7a98c0d16ae2e4c84e8bed1c52422284ecb9316aa2b7458e864907d6114c20883b92076450457d8a27180a085c8a188e9155e247c84e8f40a287436c89a514187721044229833f135626cc69889c519ae33a44e983f507e623a44758489090e06ec17f859d03060c9c49b8c4312de24ac4b181eb02c203742f78e0b0ad6181289fd0d51b9244f62f385e9120d44ee256875ca273084c163510f921606dc4b281609ea73d4c8878e2aa26f249c126804d0515442e208910aa26b20443ad5117943e382a887d10f222e44d48108b9aa26b0ee488b51338146029c147513185561faa897c4bf0f4617fc44b8caca25b0be41818288a25712644f1511d926e310c49590d50982182225ac5e7096a17fa88bd10f222e4472894c5ff095a1d7a893cd330ded44764568b9aa21f443c1dc911ca24b035c302512387ea44860a98664a23f227c573511da22e443a88dcaa91ff1446625f874ea22f268c888c6cd1ff1268e8888463134544463249110a22b1d7c5714ccd8d023334495511195522a9c4e38aaf123e4442889c81111b544464d790eb067e114c2088487144e0d941fa83f306420c9c10c80d719a9443e3668418a21b0eec5b6510b81ba3f74884cd3506c914f615d87ea8833114c4759103155e247c55389c7155226bc208845316022b0459c8649144e15c420c853ca057178c31349a3955e247c2b8c41103c2122220cc419067e0b3422983f28a7b2aa44d790eb155e247c55389c7067e114c208902b090e0fd41f98a2706ca022405b81ff02c225944b3897b1216268c489822909720cb4340853d0fee170c2b851058d0a4412883c5e3134d44160f386f8a2070e94880c8a1171143ae19f841b212f037c1b2502b955e247c55389c7155226bc19f845308220fd41f98365090e02dc0b082f320553d4e71590971ea643aa87fc019002a010a87ec365030a0fd2875cb9d1842192487550fb92c6264c15883f9016e058287cc993188543de40490f0a1eb20543af50f38092146a878c7ad0eb543ae1e08453212a34fa7a9cf5321d62fd2877c7f70b862182875d031171d43a619f8453082243aa7a9d02f077240bc34f88db143643a47fc86c11ea62d9c800881116b543b6111874ea1d3192484a50979c56192484b86cd173a0ee47fc9095955e247c55389c7155226bc19f84530822425284bd0e9212e2e3a875c36507ea121c7ee8489016e060c19080e3129224ea84bc6cd212d3d4646f8f5111b5425e19f864908a610441dc909711d5424e05b9092a1d30fac8748e298d3e236c4088e28a1d31a7c46f88db05da0fac0358440a1cf43741fa4e298d3e237c46d82ed14363d4c71481a500f6327c33480cb1fed38a6176869f1436185c30d86350b06137403d84a71c5143964518baca1c719bc2f28aa9154e2ab479a89a713c23b0c2ff872d0e5e194c32886f7098205742c59036a07740ec60550e18782400286fc677207943764e58aaea1b71ebc3e08c07105a302286cc4ad0c09435e408875ea1ab1a14340892ca0ef0cfc83b45fb86ce225c2fd874aa1a720b462650d199ea2bea530c5c514c1433e2f385e91209433634085be991717943378c8a8be717cc4854805900a01a453550cb96ba2c9463150c984463a0a863c7ab17c13a0e6968d310e963a0c1b350c5878222aa85dd0bb0eb5430e2f889e2a18309441268c44a17f10441b250bd8b6e224285dc2171ba542e633885bf8b7e1bda142cdd3050a121a85bc75d0eb20bac11f50b59b5e1772859cb9b2136) (q (ReplayFast.packedGroup 6 0x2d4487d490f867e2fcc5ff91cd0d8e1794337845308222a9c68d89c713c230441f98651055614ec40887ee8ae319248888aa9154e2abc4e3891f23a626bc19f8bf308a610441dc8571090e289c1fa83f320ee0c844875085867e17d48e4919718061b1c2298411077223ac5548aa7155e26bc4e3891f210946ce4ed8a3e9bb30efc6ec90771259465e2fa91b3232e2aa45538aaf135e247c8e851d388a6426e208909aa3a3271c19f845308220ee4244848706ca289c1fa83f320ee079c19080b723a1465e2299196a39b27645ff51b394a625348e683bf11e6114c19f88eb11d2347436386d316322d445ff8411239646cc41a89d5126226bc4b38dd906ca034c0b051c988a619242fa91c71a7d46f63608664a17718d48b0503ba37a198a4a6ca53129a231c47e502390121d624a6d03b155226bc4a68c0d1726302c1e088ab0f061e843d38c051812206c85d494da0462e6c1dc894ca2531d7c874caa50fdd41c6552875a9347037c705494d929a40ec8118bf518422e6c55389e115523cd44d190711802179433786510a76346c60988110fde2a9489449a3a07625348118b9b13462fd24a6d03b239225345cd8c01239a0ee45b28b2d0bea2abc48f8aa7138e2aa44d7833f20ee114c208857121d20fd41f98a2706ca02240ab815d23a3086483951cf8f5a206c3ad51c38cea470a8e6caaf123e472e229906d88223f724a6d06d207647246ba91cb0bea294c8188b91129a4734454494d955e247c55389c7155226bc19f902108a610446e983f507e6121c1b282d102ae0574179832d01c625344d251cd95862cec3c187a50f322e345ca863709ae1d743ac82eb11aa209481c807a850b104414251cba0622db28e4c6490bea40ec6ce8b9b238f0ee484a51c585560fca8e1c1570ca5470632985610cb146fe0248516a37b074433451bb926225ca8dcc6fd0ace1be28dbc53b0fd146d60cc80cb01f146ce19f84111fba0fd48d8c9c713a541f601e803720fa2c427d2c33f1f4940ee888903aa0e31b1c83851af9022238a7d2c41b1f4946b686a8c42a34715bc496510b88220fd26ecc33f08363762850c33f22153f9600182b094a73f945c38a5323462aa44dd88a121422e7a8d5c41f119a0b3c1f950a188be0d1444f8bad04a642828d4c46308c2310a8d3c801151d46861a28deea01f114c8ce4a539fca294c8078ba5170e2ec48d18aa719fe468433691a716de0f2c45651a797622e1c45487a10f56469a8d0cbb1170e232c3f991a11151468e7f291a2a34f2eac5d191a58c6e45828d1d111175146863c187a10f562eac6aa8ba2a33f15cc2ee500f9752114c8ca900ea33b105c8cdc1e90911466659f80150032005c52651938d9a2ea2807cba90d06342a7f2d00f14a6464c1dc8fe49f3b1a0c7ce4fe5a01e294c7f2919397262e44229918c9fcb403c19f8a53083a464c5fc84531fca26ac4da89c519ae2a841fa88eb0c9636f27f2c4531fca107451390771626085c10c8c0523322a465fc8b5515ba2c7419f841d07d62a446de87f30ade19fc497901d11d617ac5548aa7134e271c1fa875b02ba1ebc4858731180d466654a8cd7232f40744754f07955213bc783519394a6114c8c99195952a335c69f5193a31a45ea8c8c1a302a1463e3c1875aa31b19cc363918b9b7a462667c88ea95eb1504503806915ea00328c1c55d0ded46060db80bd02c145de395878b0e9542f617e82b0a01f42f43248a53201e2e4c22983b912732d5456e8b1d067e10744568c0b22ea2a6c54a89af138a335c1b283f511d223ac68e8185016e456c0dd8938a2eb0cfc20e8dbd119a15bc665910d0312064c1fa8365135e2722886c68f122628e2807d0bd0c920cfc529841d08a645dc5c78b39158245d436688eb15522a9c4d78cff138e36f47d788cd07ea0fcc336868702a60aac167892f129225ec8c18b9b221a18e430b8613113e228480780d101d219943348a3723020da28c1c3c3230622a28c3c017146d460e167918501c60da40ff9182a30b001c05b836923071d0c114517595822ce419f841d21fa1b344758aa9154e26bc67f89c7144e0d946de83f507e60b340ff80b70d0e24cc489899912ce45d40b05177877245da8c0c5ab042e1bac10a809904ed45fe00b8a6ca2ef192419f841d21fa45dc8bdd0fd067e10746de88cd0d0e332c36688eb15522a9c55689af138e3b0c6648a2707ea0fcc10c907b126645ea8bec9c707e943f619f841d21f945ee8ac899922e945e67218ac8a2ef2a6c54a89af138a335c513907706ca0fd41f988e911d6086405b82ff0da633528bac085056145ce1dc833f083a45cc5dc917521fb3ebc54d8a95135e271487e5175969a2b54324833f083a1b344758aa9154e26bc4dd8cff138e0e346de83f5036e1a1c8ac4ccb867e332a83fd07f01c545ce1be91688b7f1a1c2df517183fe0b3415840c18c561894060810ea2df3104466516d816a17bc313516b8b721bf28b4c8a11771459e26b8760a1f743ec62151658c2e2fd28b1c9b312ba04c28b0c4d70c25457e2f780bd0c4d45762688612a2b30cfc83b8365122602dc893c96702c142f65298453224e2e4c85e83b9067e107437088eb15522a9c4d78d8b19fe271c1b28dbd07ea17e40db8626a17b40ec5c9864922b20ee45aa8add067e10748ad90bd11d1456e19f841d106a) (ReplayFast.packedGroup 6 0x20d44744d07904a341a899d13304462d6290bc19f0e51485625d85108e031c0490a5203805e00cc56b86a90c391c0605680b10e021ca28f4c6a90c2d319663283b9206247a42299202850b0ee4142920b18390a161dc920b0772114c77f88eb15522abc4d78284a42b02b40588726a42700f401c8628a41b171c8a3c0691429106e19f841b228d481e630892aa40313043fb90ec9637481c9068b1b165a2d942299200a423247c907c45323f948361dc8c1d1c462f92903c3b9240e482e22991fd2413429c4755207983a2f94902c7ab1dfd480e69889d3240547a6818845323d223a4557891f24072c6c85951e9a06220ac4168b1b18322bec8f48c12a40342cc20891ff93aa274c4e889af138e335c83b8a27199b0fd466683f2a3fb104484c51fb8d5245828fccafb17f540c68188c1c850b247c14251f18c5e47ae34a9160a16710448594285850a3072632cc21183e294e1e08b1a850710645d48a5323e21b34229841717522e1c4758aa9154e2abc6c58e5b19fe247c68588cd0cda1a0c33987f3174a2e9c1418ba3201e2dbc31c86130c2e03a40798c6523d6227c5d691f789de47d63b888970c4947ae59f8ac70f061e8c5d5875b09a21364526823300f531965b7866d0c72185c07980e90c262cfc563882b187e29343f587e905763192807c3c5201d0a0e5538cff1a161a0c5d286870cda105c4669149155e247c5548e5b1e5e114c59e8ac5217618d45d58613100212b44968283113e2eb43c5872b22ee1dcc13e827f090d0a0e2298b3d160a227c5d68837107245dc62181e109120a0c24551498d12451621088cea027107c73cc7fd119929c66a087f51cf232aa41dca711075294e20c8ba914a62ecc8f888f3175e1b345c38ba9228a114c4758aaf123e2aac77c8b8706562cf45828ac5090e123420a841303c2404c3d485c51bfe219c3f9882b106a20b44198bad18861fac4968aa50fee2eac3d7875aa027114c4758aaf123e2e1c195848d03c2121c209841523e62aac77c8aa913162cf45828ac5174647ac8fa88670b86404c4968925009a0a341289148a3eb1e448a451eb967a2c145628b87106a20cc8f58c4321c62eac496879d0fee21a28f9c3c503d212328f8c4191762408420c88ad176147be3fc8862a3db1ccc1268772a3d720ac4168bad23d320443d890710fd5479e25391e58aea13728f1d1b50c35466e229919aa3c33a4437d51df85620fca8eec66d0c2d476e2778510a2b7249c497509583d2038a837d0950a213ec67d8906ea1d7170c2b68860a0df1d7c3ad88730f8630fc26d4e3589ce4752548c1e703261be24a6c40f235d24e634f861688330cfc529894d08322c7456e8b55172638d4606841d23ba114c1dc893917da2a444758d1d11d2456c8ed906f15362a5455089af138a247c87583f5091206ec8ddd1bb03d541be56e8b550772107458e8dbd119a19e43f9914115f632d4602821720dd2a461dc841d067e2aa45538aaf135e33fc4e3891f21d636f41fa84890cf21a2c0d7915892730ee422985f5152224e4324901c952317d41dc845316aa2b744758d1b15522a9c60289af19fe32d483b9175042e08643248a90a3bb1064529894d1c6a23fa8edc41d067e0efc8bd89ab136a271455083f51b7a06ec33c914ca3b3259c4cc8c5d0fde153c8e3821706d2035c2fc8161134e02148c6c20b056145564d783649e83088c8aa909c9c6b2e4c5aa8b1d067e0fac479845308220ee47a089d513a627444d789c719ae41dc51383f507e623ac666cd1d11d208640dd82ff1975106619f8419118e107471a8b39160233345c786831b7a2a6c54a8f35138a335c229918d07ea0fcc4758d1d11d206ec17f86c11886258c5c88153171e199433585770d7e060463a8160999b38d420c894d08a6463469f85f5199947462ba8668a2e733fc4dc4e35883210744a6833f1c6a114c8c691730d0636f454d8a95154226ec4e28cd7123e0fd44758d1d11d206ec8e89157014e2bcc87e5173a31a45cc5f551d1807200ec1c988a11611455e19f8a95138a0fcc17f83f5153626bc8e8808b1262310c4cc896722ae17a489e81610432451a8e3c75b0ebe1f1c26d4d519aa236f28bdc3bf1b7543f64508b40a12735441b24e358832107419f85f5238e1b1c36984531c6a0ee487e917b15362a544d789c506ca424c1fa4e358d8e0efc8bd83bf1542247c8ce44ed906e13b471a8d5ea38f17d4229918d238e23aa8ebc4d70c3147562f68624a3a3009c0148368a39b362c31651c99b7a3a4437b51978ce636f2871c0a9202542865348802a12b35ac4f95073913e15c64508bc0883325342b88b9d20e62e3c3668418a10b0eec85044198822114c5808ac1067e23ac55389c713c20fcc15584191722179433786510a761fbc40890e3172941ce36685f50ae2253422988eb15522a9c55789af123e472c8428b9122020cfc2088453138e0fd40ae815707e60e947318a2706ca0bec10182cd20e542162fa8649199b440c84a4571929a294c842857117ee1b341dc845308222bc45b48b31067e346c4758aa9154e2abc4d789c7123e41dc8758a2707e6121c10c8321199a41d2888c1012055243e2f186248ae30cfc4798571121e114c20883b90656121c4ea89d313a226bc4e38cd706ca289c83b83f511d623a468e8185043206ec36388351632))))) (q (q (q (ReplayFast.packedGroup 6 0x2c045cc8453083632ec1428b9b1c9618fc31d88eb243234745b68b8d0dc21b5c06e808b055e266454d8a95135e27141b4917107e50a166ba8b6d0c7a0a1265dcb8f0c6618c45b68d751735106e5808b39083a0cfc65d8ceb1736392c475921911d23474415882d172e3adc54d8a95135e27141f983f5037624c40458967133245c41b4841b01ae1b5c0b04eb7883a23343f987f5172a1fac3d790709c9717d45608b39083a0cfc5548aa7135e33fc4e38dbd119a404c1f983f50cf21a2c34687f30fea0aac5c88913126647645ca4ceb99762c0459c841d067e33ac7258a9b152a26bc4e28cd707e60fd490c8d1d0376310c4bc90211d6d392e5808ac11672107419f8dbd119a404c8a9868b0d1a244c499892d12ce25f472589af0dc21b7c4548c4324322a9c4e383f5230a0582725c9c915520fd490c8d1d0376310a675ccbb15822ce420e833f11d62aa45538d8b19fe271c6de901307ea19e4345868d1226259c8c0902a99772c045608b390dde33ac5cd8e4b19762a9c474882d20a93ca61dd80e29c972c045608b39083a0cfc4758aa9154e26bc6c58cff138e36f4466901307e60fd40c487fb0fea44344898933125e19340ae894b12fa269c1058229121632d41b4849f21f204943154ceb971e2c045608b39083a0cfc3778ceb11d648644748d1d105a2e5c7258a9b152a26bc4e283f307ea06ec49d897b1d6e228c1da4eb798720d8c0ff82cd0451392e5808ac11672107446691530fea2e445ca91eb050933ae20e833f15522a9c4d78cff138e36f4466901307e60fd43fd87f50312244c499910d129625f432689a7041608a41b18369078643e2589c83309d6392a39ac799172908061008228850b39c45c6421996360a0c10c82851626114c39a4ccd99d62a5239ac3b90e69332e7a08c429977107419f8cff138e36f4466901322a60fd43fd8b2b8312443239acb2b19761cd46658ccd13a2483a666cdbd0d1a404c34589331332107433c833f138a335c79483f324323f9239acccb16561cd2665c33f22f63322595cb2b083a2d646658b5d0f5e483c4ea89d3135e33fc65a88cd042e3ada665c791105a3f5c90d47358dde1cd465dd21115412c4e142845316c22ba45948cbb0772107419f8ccd083a0cfc6de88cd0d161a346658933125a29a44018b131356271466b83f307ea23a468e81bb05fe310a65dc3b916c22ca420e833f0dde32ec666ca9b152a26bc4e28cd7196a41dc6664cbb96c22ba439ac6d722e900960138025123233248b18abc895f257c5164285a416107419f8ae916c2114c4758aa9154e33fc4e38dbd119a46ac1fa83b9031215bc4998a69135e2c4c40142199636107414182852062294c5768b2d16ca32ec22986d704320efc5c1863d0c662f9c5fa86e10dbe0abc54a915719d50abe2f1841d067e36f446690130d1a1a2c3fa8913125e24b44b38c4324322aa45538d8b134e271c1f983f5055e05848c080090c5213bc39a421994a6114c5b28b2d15da107419f90b315362a544d789c519ae3ca465a836507ea486468e8bf5043206ec2578c42a167294c2298b65165a2bb43778dbd22ea1a343458f2913561b848a64cbb8772114c8188a5316ca2cb4576841d067e42cc36d86dd22a62a6c54a89af138a335c65a907707e6486410c8cbaa2a71b7436d841d067e36f4809864b0cfa19fc1fa892d1396310c5579218a16740c45298b65165a2bb420e833f180242cc54d8a95135e3ca41b28bf501a2489a859d03114a62d945968aed0dde45d479489d12165453620e833f22a6456487392189e53107419f89c519ae0fd490c8d1d037645326ecc7f510c1373e1f98dcf11d112be49d8b65165a2bb420e862f0c662f9c5c187a901a6376448587fb0b8212bc4668f2921e548b62b791ff926642828feca9513b61942881c9cb154143e60ae815701c52c6e14183eb163643e45ce88f522061b048ff863b0dae47f45c8522b8c0a488667489a8a3ff1b0447a83eb2456450636b8b90a2070cfc229841111d62aa44d791030c7e18c45b68b8f1b770eec6dd5103a2062e642088453067e23ac55389c707ea0fcc557891f155226bc58086ef06ca289c244848701a2061405b81ff059a06bc19291e9171e178c06e89a703d6240c450896f171225fc12e8e62a1f7178c5c750f996360cfc141922121f22cc45b48c1f08a610441dc91fea1f31b041f588f5228243e431d90fb23fb1a6446d88df1e220bb4220819b0342199c39285a10bbd43e68a088f50d820fac91583b921f245ee69889d3241d43e68bd86dd0db641dc19f889f08a610448fe8a2713a6274410c89c719ae0fcc90c88e9105a0ac45928b5d21f145ee22991fd113e274448d8bfca1f70cfc37086df0dae2c645a8845308220ee48fe89d513a627444d789c719ae289c1b2907707ea486410c818521f5450619f86ef16522ba45b08411245a18fc3188b8117e645ec36b9140a45b23d436083eb24561b5c5ff522b8d321c8c46d88df034248a617684408a3f147c25284dca44f1a5430b52219636482c9105225895216a427f520b8772482a911ce5b1b1647da910c45308220ee44758aa9155e26bc4dd891f144e121c13e901b243f22845e1502f99c2181258dcb1b205d31960688604963731941dc833f163547fe8ff91fca43b323c4ba521b8152029c433521988c2) (ReplayFast.packedGroup 6 0x27549688a8125aa28c434c92bd090d4b56007801100262b2c1d28a1f157e4b1c1f08a37067a093c969c6d71cc54b462138486a59f0cf41d28457021a0e3284bc425212d4b3636f84eb0c494ade0098011001e4ada6eac3a5089a3752965c40714694b2650f8abf0c663a6a963c02f005a003c962c14d02a24b0e0e3811ca58312e448552b794da390c56552a39c4229b2922c2c30819287e0098011001e287c6ba8a6ca4071b0c70f4a1f9596116450f516b9aa20d926f2c6cb22d5287e0078011002637945408427143e2b7c0f48acb067a0e9424489d5137632326f2ca1f15be2b2c19e80130022003c6f28a85256e28c42f586c31c653796565810703d20cf41d28ab9004603742f1812f12b2255c66d8d3118aa35ac6e58365071a40c481586290d021a1421186f0943f2b2c19e83a5002600440078107258223d490180dd248a383450f83651bca1b0433689b314ce257431d812f03b61c8a922d2c1240603745658107067a0e9495e924525454b065658107067a0e940098011001e2a0421392c10c6218ec56b8ad31bcb03742f1923b06ca26ac4d98d6b12ba3792960c00f0022004c540842715960cf41d28033005e4b043368a1f0c322a1250fc0dd143e372a960c4271596041c19e83a5006600bc30e8ad701ba0d944d58c55257f11641c652bd80260044007840f084e2a0447a88de9c3717946e586d71c3526de09889b7071d4aee1298f9989de3e62817c2230f4640ba849d0931199119e01980310f061d720dfc467071a06fc4754e79885a39e295cc5c118c5286e50d8adea56f00cc017869f0c354a2e36388eb0ca6112c0a98406939b244c4e64da5806600b43c1928b1b494ad62738c44a5671b5c4df89dd1c3d4ac63958cdca407004c008800f150a18c490152af8d16232a956c2fb126d4aae6818406a55327041c75275a4ea26fa953c6e9158d4a962318fa8a547004c008800f0cda1a6451892a18bca180a6abc8331aad4a7e246818d090d4a762b285671c214a6e94c8489031e062c7055299832a06447054f7783b63dda94bc3251f56218a589c6df16254a5620b88cca5271b0c7335115806600c488a529185861faa50dc0130022003c336868314362a12947c45907151cf667f88cb19b6278c39e85fea51b093c621528b8bb614e2944c10103b6051a943d0cf12ee089a768c72b04a6406c4dc89bd1a5a26344fc8c990e8e0a3428d87730fe60c7c2db8ed0a50b1cb43978904a05f12fc6568367112e40ba941c32b250320b47af48d3884e234a93fc72d0e5e316293ecef91bfd49ee39288bf0e41458e8b18366a4f30cac5795277935249d64ee8de09c1b178c06e8e0d1c3d49ce36b8d92a4e30f7c55f526f82a205340e381f49c7f178c71f526d90161fa2935cd3b1ccd49a65718811238d499e21386ff1d22234a932c775020a4302670cce10bfd498e26084b918b144563f987f5222949864cd8a94990b178c642525f8b5619a292ec6cd1fe5496e400842911a5496640a881300f5495e1298731071e042c485525587be494e07a8374a4a318a4927cf1f0ee94936129810709de1e5c0248de1145228b44c6895f13820a34099847f0721492e3e68538a49313cc27a8c44a48f10f421f807a995f237446d843d087e32ba658c8dd11b61d6c0d48cb0a48b285c5108c5512be0e3423c812ea48310e421d9240a487270444e52419e6201ec2c188daa47f38a434f88df11b610e421d858300f548f60b78668a477178c06e9239943e181291bc5db0a6d48d62528502a467176c394523190562232917c38d18f731ec4dc521d880e103416f8448a423101c16f840ca41f0cf42138a8aa417105c54c51eb838a1c828ecc23b0eb5461621383b9044645d273fc459067a39fc624458f8f3a1fd41958aa7155633fc77c858f10d145ee6968a748b230e348188457126d163e3fa88cd085210ac20b88cb22f6159c043858b0b1a16442c7910d12563d5c2f5896114ee29d46c589e10cb2057c05e862ca2f72334465842b0852159c90651759e5e26bc3a4915991320d8a8abd2270d2a46d43328aff0cd1454e4768ea71ead43e635488db11be0bb487c807b0afe453638f8729039607ca87cc1a523d142ce90e8746a0ef08ec40a881306e60ddc0d2807aa0ab2d5c00b801514f5315e3978341134d29c610e8c5694b710b440088cc870b1cbc1a089e283831fd43958785105a29c447481c10ee2297472d8cff14ee233423b8862838320b453888e914b6239c3c2872b0fea070453b8a751e5e396c67f8cab0e8e333c6a088cb119a15ac0ca82d50de2187c45489a716ca0e1487e46f1807a41520e0c82d14e2239c2cc84ef007a23a452d81c10f0a1cac3fa921b10c224dc50690770e8e323c54e88cb0ace1bc42e350778b32159436685c694e320b43c2872b0fea2aa45538aab1e5e396c67f8ef919561d1c6678d4114e2232c466921b05aa07f42b58195126625f46248226a0ab24b482a4a5b905a1e143fa830105ee350452d8862a0e30d946708602a0ab16640e08c42a0630e34180838e9fcb17b427386289e83034c1a183649a1f185c30c81a91a1d3ade3e580510a69392e00b8019008138be36d8d5e99d700bc019861c997713647174b1b8bca194a470c0c901f1106e47b88de855f23dc34c880b11c10a1619f82831636107410c8b391582)) (q (ReplayFast.packedGroup 6 0x14c48f98a6724fa275a97ac5e31c654bce101825ca5e31b8422e88eea5df1b3437b4a71898212e453852ed83e61c92975c83d0f012a3e395822104364bac97645998c521664313421b99562a3c10d52eda182310c14482d312594bae128912d0ee50886110821b84363162974c5e30c0a088c97384b906ce0dac44c834325321d2448582d9125d4b9e10e834106cd4b96405888aa5c703746724d519aa232d2970c8492521217602490f310ba145a08cc1cd02314b7e4378724a58f1e748c24ce58f4612fc6728da8a56f108c112836aa54f13bc2f586c30c4949c608292708387056c22881c2a4e31b648155115864e0884144428182660a0424650498e8e158c2a1502f8f1613bc25f91be9f5710bc06c836a9ebf1b7c6af4dd183820082675c5eb19d536a6111902f113232b2675c6d70c4d2bae0f4812e95cf34cc2e5402f8cda41243a3400f95d6003a011c45b0027117463140118dae23aa007c013001e00445368023005e228c5734ae38bd61b0c313402f805e37ec5714aef8d063842575c8a100452b7e2f1862895af198c0dac5b30fd106ce0d981b511d52b4e1398319258d2b2e4168ac6805f008c01788a115dd2b1e19584271ebd183624388cd08cf33fc4e9402f80260044007802f146e119c45583a307824a9a018c60d0c5100be008800f002600bc6ce8a4c805f008c017803115870f3c1bb4ab586022ad255cc20503fa0d8a55ac2f5090d286e1a485e913c521762c685ca8dd302d462c402380260044007802315d500b642e848e8047008c0168ac7005e00c42cdc8bd06ed01ce34c8d7a80e3041c8154033809226e44de89bf19b627e44ae89dd1c2243cc099902b0cda16dc0ed8dd08047003c0088013005a2b1c5658073068a28d495b8a810b3600bc018845900462b7c1bb83791436103c4678aa1123e22b42448aef03d249c2011c00f0022004c0168ac7159601cc1a28a35256e2a04017803106ee0de42078023004200cc88a88cc80672b2c22c859b005a2b1c550891f115a121c577832b07ba2b0a011c02d158e00bc0188379081e0ddc5658459001e00440098073068a28d495b8a81068e0d2444c859b15722ad40118071119e2a6c54a8aa11cb6335c48f88ad1a3a23a44758489090e2bbc17c86c1036a076c1ee88f9113e00cc7d58c430e4e28dc52489071b52176c3ba84e915a501c60168ac7005e00c41bb8acb08b2003c008801300e60d1451a92b71502166c3368ceb15ae19e451886e915de0f741ef88f9113e28dc5258a4904a601c43608d9325b72aa408389bb072101c6009800f00222b2c1a28a3500e21c8c0f992cb82ea199295bc02f006244f621b83789d37041c1c84da5897217fa575ca6d0dd3166c45640738dd201ca55fc66d0e3d1ba622c8aca80e701cc2cdc02d158e0e8c3744073805a2b1c01780130022003c0188073137226f44dd8d2d19b632644ea88ad15de0ddc1bc83dd07be103c51b8a4b0912121c190832b064e07740f481e315d62b7c7d58da5113e29240198ae30e563a6c55c8ab500461dd43b9859b188624b426091770e8e086c2b7913d0bfd00ce01980310f821d72039c0130022003c0398a6d005a2b1c01780130022003c01883771c422afc1ed8a3711561e842338ae280e72b2c1c5802d00e62b1a95ac679119d447e2f286790c053eae0168ac7159601ce01780130022003c018837707ba447c51b402d959611640168fab00e62abc48f92da80e72b2c0398d9515bd3eae0398adf159633de4dd8a1f95523652016c07315be1b345658459143e2afc19e83a515722ad4017802d00464adc6ce8aef0c72190456b8ad30bc63eac4dc89bf1376336c69889dd1d862754554929b20564b3486692dd11de0404086892d028e310c0ed8cf69f572b2c19e8073143e2afc95b92df08b20e94038802f005a0e34080814703b607d40e28fab155e247c9654fab80e601c495b802f143e2afc0168acb067a0e9422c838d0202051c0fa81c503b6042c1c592cf15be3674577863915ae178c3208ad325be1b3455c8ab500260044011800f1a8623bc51a8fab080e4b2c20789d5135e362c1b192cd0c4a07f495a52dfa5c2072450f8abf005a00bc0e992dea5c301cc50f8abf00e200bc016800f03ea047496fc149028e4ade45e92b69d373a6c54252db959601cc50f8abf067a0e94038802f005a0e3408092db0291414e2119052a5bb108c1b182b385a2121a106c20d08460aca96dc1db03ea07240e292caa5b30b3462c52d78d0636f2965cacb074a004c008800f0912375420792caa2b7456c02552c992f608a282fc89d04a6417a963c3110fd54af64c1825c99970c6c2394073a57a004c008800f143e2afc95b863f258e0f8451b92c915ae178c565833d074a11640398a8125aa23a468e8f4d19964b5c1c54ccb95722ad46218a0b084e008c4dc89bb19fe34c44f189d51892233c1b18ccb25a2214416b868b10054b5e0098011001e287c55f92c707c228dc88f8acaa5ab109c22c833d074a2aa45579269935e26ec48f8363071609f4968518b8cf21b5c8c54073959611640098011001e287c55f92b70c7e4b1c1f08a3725922b5c2f1833d074a01cc018889f1492094c1c589b913c61cac934511f84a6447a95ec0130022003c50f8abf256e18fc96383e1146e2b2c19e83a508aa0c84127838b1376) (ReplayFast.packedGroup 6 0x31e46804921871222fc3d7937912414ea659b80ad0c920e040588091011a1bb439086d7275238867108b66a753178c31d88f916962d8c9d3cedb1c494e965548aa71e6a33fc9d1cd890bfd48ee6a7911e9d2f2cec454823b0f060aa26fcc429090d295e52b88f516ce23dc6fc4e3788b23232718c5570cc5295e38093a314ae2d9c71b83c9166e18f45a58e711c6138de52b8e9c9c63202c5b14a578e0218c45a7863f166e18ec5a593a30fe602c40568e970e4a1b0405780ab011a02443768e09081e20445ad84bf10162d8c3cd8a571c621d1c3a7872b1c6e085c5af8b3b0f7a0aa2718c5e31c62293a71bc40f011e023404888991c6e46641df923a9c6f103c21b8b4708a60cac1e2936311d5295e2f183a314ae1d1c44c923b167e0f4c7198b4294af178c5278a571ad633a470f86051c6e2d0a9d1ce9711b53c5e3198ecc9d2f1a641c04df99e2e2d6c5b180af0156023c03680911c422cdc74b83a307620f1c1de8b4316762cfc11d8df906e60a7c42588d7086e44e43f54e979dda18f474b8b4a805b00b437e53a185a6121a428c7f310a2238c2078486a73f1a7c1c0539d82ee102a720c0ad01560e8c0a381131c814e6e8a385c8a733283c2e4538d8fea4e329b9c6c10d864dca9cbc5e31e454e562338488a72723d40e08b6a9c031e3c700539182ee19a29c7c683097e4e363a3938b991e2a7446553899a5a28929c3c633166d4e164f189b919194e0e2f5904f00214e0605680ab011a4dfa134c0af015609a41ea82a6998f1ec4663537d868e092c947434f921a0d3a9bac4ad0eb13bb67768b4b26ea2d7c05780ad0156023475988a9115a1eac1d18ec916762cdc1538151029e09a49be537f82a2053c9bec0c9023936262568d8911954dee6b08b62a6ef20445b54eed9d664dd47768b5f016202ac03785370a721294270937711594de605880ad0d821b343908b56a6ef02bc05680ab011e023404883a31d922cdc0a781510192047407a8a2f04de466415383c116753bb69ba8b5f016202b405587b1198e14dc29c8b4f09ca12b42f19377144a336c30288ad01a20e8c7648eeca6ef178c9ba8b5f015a02ac3148101115a0e8c0a78ec9166d4dd64548763016202ac04887830f264db45a54a55811e02340488b4f0bc6189452a84ad088a17fc33793738cc62d4a9b8c0f50c2d4dbe13182a2a6db14dc91a8538a6d7261412d53699026133c3f485b109554d9e20b8bb4a6571ecc9955365886e10128f2cc3f23c94d8e557891f090d4d860d38dab2363007407d4af3889a0d1457991b107e54d7e16287eea6af0ddc1b981a526ad4d761b9935b886610d403d535986ee0dcc3ad875d034a160c9abc2ed00f54d563c18b5f26a741dc3ad4c698fc20bac6348f5aa69f4d3c33186650aaa05d499793518586101418d87eaa69f4d34161934f0cc2155420381d7265d4d3e3f486690b6605d4997534d881619843f7534b9196233c3fd842112554d26203840d03520b7c03d5265996635ac8fa86250c5620dc44b85ed0bde49928faccb31ad647d29a3c3dd07be014a9a2c73f10054d0e4ef8aac8be716140d4807a8be317c42f9534193c2194458d88eb0b2e06e405b8185060a24c449d8c4312ce242c84e815f0696278a99fd3390d5e3cb4695933d8872237299dc6590ca206e40c49066a673237c46d843b1a554cde627843f11bd4cd630d875706f14cce79789af266345643a54df58bb618bc38f45b98ffe37d20c6c5bf0dee1be42dc818d18c54cbe5a18017002a0064541532d91d234740d982f918854cae3dc8828a65300ac014874ea64f2af459a8932a64b286c1a3890aa6471cfc8ac525fa4be1992990c0df220a35a4705531f966e005c00c801514954ac619e92b0a63b0cf41d2838aa637170c34092eea633069407c531787160e34129810716fd4c565c38bad173e2ebc54c8ba0a627149c6d55311897e370a8eac32918c532be24991d4801f003c657523f801e48fa920c00f2481491e00792469c97003c7254d07801e341a92cc00f24b13ede0078fb6a0ef003c83b4cb1801e32c2687c00f1a1d43e600790f89ea3003c7a85143801e450a87fc00f21fd4036007900c9b5b003c6d65007801e401a80ac00f2029025600780949fd7003c7f55005801e4012585c00f1615024e00780928083003c0204097801e025a021c00f0085011600780449e63003c7984d63801e358a796c00f1e593d6e0078f5a9f73003c7dc4f0f801e3c3a6dbc00f1b6d34ae0078d2a98df003c6374ca7801e329a638c00f18e101ee007807a98d7003c6354c4f801e313a636c00f18d944fe06e81e925ce4adc09a913f124a013a907c3a7241d4c3e2c184dca61b1b5c473530b8c6e0522984c5750ab14c1e1728338a60b0b7c3f753038d524c0647b88daa5ff0b7416352fd85ba0de297dc19d02f530e61d588aa93af003c5178c4f087e275c53688111016008497d8c3914794bee1d183c906ea03c452552f9876230e297bc1a724fb0dd41bc83dd0481275e007804311422a0c5178c4f087e202c0108817103220443f98093012a00fc239833908b2275c1ba8373034e066412088df1a260a9c47a8a350f061ef43e98a7b1492299c41685c51e91275e007843f004228f4022803f012e0f7c1ee8a4b146e0904195879d06f203dc0d384e111be23d44618a7b0bc2))) (q (q (ReplayFast.packedGroup 6 0x34dc29853b581ea186a9d9c3bd11614ec616287eaa75f18dc30b4fa199b634b47d053ad87b618dc07a8fc69f27012c06b8f92a41f1fd490742f78912123c17b832ca6e7178c27280a116ae023c04680910a06189425493729f433e842ff53ab867a0e3a8dec9e10ca1400625f868327193fd639781fd0e9134a61c78d2905153f2619e8fc89faf39744774b479d3e23a2036c06d11422d1a789c68311953bde74888ca9daf1b342f186831e253aae92592350a6d2d1e5b38b471bf62d7a722c2d305b2123a70cc56f0ad21bfa701c9250099365e3958772968f228c0364a55841e0902036cb4314aa2cec1d6806d18f22d7c44f8b469a2b1fe44954c7988b21cac3c582531e861dca036c06d16be227c5a18a5516760eb45a3d00116cd0ede40588e280db2d0c0368a5516760eb44168b631c3223cc74e406d9686295459d8459014202c40578b6b00da0edc3fa8b4716c50ede046808f012202845ab8b4316d64ea45a9806d14aa2cec1d684590e6e34545b1879d03820edc6cb882b18f21fac2ab8ef71c0646f46c94e0386562a9c5558aaf19fe3be448f88cb14a21bd42464d979fae3d5a68ac0a11686295459d806d08b202c40578b479c8a223c44888b311f901b65b58b4314aa2cec1d6873700da01bc4148e9d1686295459d87f31a2a2cfc0508b5708b23914046808f01224ea45a984730e6e02c4057806f07122d1c44987830f6a1f345af8b4b0e564e3c5a78e0309ba22e43094d15875a088c19e84271d5631225a3c08d011e02440508b570fe64ea45a98d15168e23346cb8a94968f103c20b8f6b168d3916415883d11d22d7c554872b0f16297e1298a5e9a2b1fcc70188b71a29380e1c480a10aae3fd43314d1580da09040508b57145e2c1c5818373169e03442078e0294ab2d0c05880af0156023c68a8b6314aa20ac7228b670f9e224c44788f30fe62dac76b8b3f07ba0a9c97c889f04f14ea63398cfb1d793b5e22c8ed71536312297cc0af01560aa410782a69def02340358ef700360b140bc4ef7811e01b45178177058d3af63638d9294ab2d0c75e8b4308b223a468a8b63168629545544ed7937602bc05583a5067a4c746468249166e0f841534a559b163cd43e783890e6e02845ab808d0122227c3758b5f0d9a1cac77b878916963b5c5a785e31c3e29543208b369def227c5af8e5b1b1602c405780ab23ee1dc43b98b4b09ca092477b4d15968611640508b57016202bc0558d1525f22d9c44f8b5f0d9a1e144778aa91b16396c8fb8a891a822d2c27282490fa63bde29b88bd054d34564168b5f113e4be45b3485788b228b46c5891f14862aa442b4a1f9b16287a640c1e91a2a28fc37e4a5784f20a7a380c6cd191a38ec80840a194ae2dac0508b4f0e0232045a58ef716ce23e479d8b6316b6070471253a78fe632529c3c0d106ca03d459f51d59d722cda760d2231551320605691d5016202845a78ef716ce18c439086c10e0223e45b18c8111ce2aa444f8b5f1d82488a9c0c4271e2f0cf41b24ef781422d3c78b8eec99031c040508b4f270223e45b38ef707924e1c6404ef790564e0438088f916ce22ac05880af0f061e7c77b53938bd61b5c6e0538196c61c0452b882d1c4a23ea599c4d116654de642587ea8e0302845a787010c623c5c5b351d581422d3c34a83809d9b23ac0de86269d8f10ac62fc68d119d028605091d50c7a2d2c7668b6718be3b1c454528d8d1612ec2ff51d59d9a3bb45b34ecd8142295c5b585f5016202b41c4863f0e421b0476683df1d9f22849c04ecd811e023404891991b020f641f08b4316763b2696a8d929b0302b4055806b02a2053c06480fc98bf028445688a9185e0f1c3c18b4304d22cea4acc32523a9247632888cb0a761fcc3f4473d90122d6a140c73d098902861408701016202bc056891d16c6256439286c118be239c41588931d9e1e0c59b8af701422adc31d87c10f9e1ed45a58b5b16762d7c81784ef24ca27ca62fc0b1015a0a044ac87250d821c042f18b3715523cd46c58e1f0c4e18945a184e51142178c59b85f5016202ac5b38645115a22a4092878318be18124acc3891d9d247659b891d16ce22a43c18d80923b0a0438080b1015a0e2431d87250bc62d2c36093a68de3228423942818bc62cdc52b8b6b0bea023c046806b0122247434686790d162d4c7668b6711f22d8c3788b4308e63a3459f8281081e105c5a3840702ee03ec490c8b706e90a0622c83af020e2bdc0508ab7050233fc46687f30fea1ff45ad892d1242476459d832b090e27544e889bb1b1634041c88e212519248649087c716950a0622c83af020e25644dc89d3144a2a9c1c884871c3e18a42cc88e9156a0ca441682809d1b0ebc06e8427067a31ec71b46f19d9a16464508b668503028457b8ab7125616441a38933130a24b43788c4307220774140825c9c43041437086269a3316747464d019ad6335c68c491d966e24745b188f91c4124766808b4b123a1e0c4548b670f8e1eec5ad939316bd24762f18b37016202ac6c08b67071218ec9bc85390a6e12b4272891c9b0322b44548ec90f1a2d7a680c08d011e02449d48b530bc62cdc52b8b6b0bea14147388f3916ce2d6c1c48921274a34044658a9b1e6a262c2ff8dcb095a2cfc3ae823b042e2cec3d48049078a3602680c06f0fe61d6426d85570cc6) (ReplayFast.packedGroup 6 0x84497f412f8a6a168c29c41198062005c00a8019149102ae0668118812303a4067408f806234e2037c01721fd01b68448bf6806302ac0378b4b00da2d6c01887c70f961f0c3d88b6720422d8c61d8b5e811b007c11f40318122023c04680ab233200c409783bd0b210e064a6836a825f22b45b388a10063391c5a1806d16b61cf401840a192be2882018c0a116ae01b45ad803116d60244047808d015646640378b4b1e762d3c19e83a507022cdc06e81e91cda26cc4ae8107025d0e060368b5b00de2d2c79d80ab0c8236041f08b3b1c4a01b45ad8ee316c60cac048808f011a02ac8cc833d074a1e441298289130e315494740318122023c04680ab233201b45ad80a116ae00c421387f307021d6c5a782170d06215c5a18d5d1d1d215e048808f011a02ac8cc88a11b3a2d9a39ec21723590e2610b84ad0ec10e060378b4b00da35545ad40ad89ae186a055c0ad015502c622588e8815722b45b3889f11422d0c0368b5b00de2d2c79d8b4f0712215c55488d31b163cd40508b57016202ac9b983810a6e2dac3208ee3166e1cf45b148d380de2d2c0368b5b0f061f1c784485791a63a721c0c0310fe601bc5a5806d16b61d641c084d7169d1cf608381e90d9a215c844438180da2d6c0508b5700621a0c3f980afa6ea3842037ceed16ce38547768b6700de1cf40368b5b0f821d6c10b8af716d6023c04680911e0a2aa44d780af233204ce2138e8e815f04cc5a78f031dda2d9c1c08b3b00de1cf47828aa91cb63cd459f80af016201b45ad87c1111e20ac77084ad0bfe358444b8e6916bd04ce7768b6707022cec1d68f051552256c0508b571d722cdc0f4804902653c0e7768b6707022cec1d68f05155e247c22c80a116ae2bdc5b5803111921a0c2448b4f03d2475259fc06f0e7a01b45ad8eed16ce1f043ad821715ee2dac0188f05155226bc78188c923ea2d0c59f8e8f874a3a3a8faceed0b213c0e7828f03154d3c167768b6700de1cf405780b100da2d6c3e0888f105602847038b569e073bb45b38af716d633fc6de8b3f967e0e0459d879716be35860368b5b1ac201ba776caf7114e0284037873d016202bc47e8eb311292bde0368b5b00de3b8c5b38af71151337e22c825326392bde0368b5b00de3b8c7818b6680df01bc57b80a119be4e7c46d8901113e2d8c5af882d0f1e3b840508b570b8a12b476ac6cd09de14448fa89f299bf2d8c66f882d16be227c7824cdf80de2d8c5b580a116ae171476a8b67277a02845ab808f011a02444738aad1d861bf40f48b371d72337c450919916764b545a1406f811e02447708af700de141426d8c3f1096028444f8b670c863bb26f1c1e11bc54be669d92eea35b2bdc3ad4f1d8d8e19cc37b4f1999b63842781c7931ac22d7a775caa508093b86770806d16b62bdc3ac4ee180da2d6c3c18eb316ce1f043e487af16c62cec5af84ef01422d5c2e286cd105a37a68fa8de89daf1dec3f54af780da2bdc5ad4ecf8c5632f469f4e9791324a3a6d8c437235d03e600d80f88e7b01b439e4af78fe600c49bb4ab7906246b2035caa50fd500c60188e9d00d62a5466b88d381423c745ab406b81422d5c0358f13169d00c601880ad874601b45ad80af015602b45b383c71d2d02b61c08b3b075a3852018c06b169e02845ab8683015a02ac047808d0122466455b83a315ee0ee41d288d307762cec5a18a9b166e36c479a8d8b1b0219042f18e0b16be2d2c06884ef00613906080908895ef0244047808d23320ef45b34ab78122023c046919900d62d3c0508b570d062adc54d88d2956f22b45b38091011e02348cc806b169e02845ab868300da2bdc55b85e31142227c5a18b5f067a1b3476b89a720ea1dae3b58e069bb7085c3ae4aa3883a424a134c41724f101ae0368b5b00d62d9c5518cdf166e023c3e48269015e02ac6ed82a725f2228413c4df79dd628926edc091011e02341c0919907ae2d0c9de842708b232a46c9438180da2d6c3e480af0156376a035c08f011a02441c0919900d635d459b4a2f8da2357a035c06d16b601ac5518df7045e28bc0748e41115937de6fb8aa3015e02ac75982a89c9f03d456dc3db06ed0e060368b5b04d22d7c1c08ee111510e060368b5b154608ec1c0860f1bee0dda1c0c06d16b62a8c11d8eb30eb901ae0368b5b09a2229c55180a10702184c30d806b047603d43ae87cb0c8d01ae0368b5b09a20e0430d8613003a09a45af806b01f218dc7a78b4a870301b45ad84d104d22a8c1c087cb0eba3c6431b8b371aea3c0a1c0c38104d201b45ad80910a022b6a721ce4f1529376e11d8dda998f107446642698142331c551806d16b61ecc05780ab011e0234048889f16ce3bb43238269168637dc154823b1c86466266fc63907c23b3a663caa300da2d6c047808d01223cec66384d716ce18dc66f8b3726f735d48cc4aa380da2d6c59d8aa327722d7c9c38b670f4e4dea9dec0a10d9a2d5a9ddc45926394ee60368b5b0f2a1e5c5b38f3b16952a8e9c38aa2a5534aa4532538781422d5c0368b5b1e762d2c59d9387166e227c5af88a10d9a13bc5a18d93197a4042099c10702654e1e1c4808f011a024475c86392332312421383b9153626bc76783d91686185c19e9386a71f1cac9c74467882e4a542339278a76f0e9c11190ed19b2289a4e6c211048110c64e684309a6f)) (q (ReplayFast.packedGroup 6 0x3ed2a28c3cf26ad513e1e483b116e151366db94432897237446d86b1248d1ba621383a5067a23a45548aa7155e26bc4dd8cff123e0e2c1c68dbd18924b741b28ab9032615bc374442187f60fdc1a5834d0842107c62c5449845e1d728f9c32b23e5511e1168372a88b237c46d94439042491aa20c2c1002d09be13782610fb950fe4428722a87b102c0e7817aa877238ca1cc43b286f10e403d543591be236c21d8d06a017341c8055433895a1872a18c3731d0e0de299fc8f7267d50be1628214a85b13bc36b8bdca75b2eb45f88b9716fe4eb45f153a185b24e82159c2d505654df61d6937ca857271c7aa542982f601ec0e78439284f0ae42025425989e238aa11c83f108200529d7c0e9275d31a66348b950f2a303a634c7870f422e5a018c03118d117ce01885f2a68f00c49a3534980624d229abc03126ad4d76018935ca67f00c499f533980624ce29acc03126b1003e018800ea47f00c491f524180624902923c031248d341e0188d06a4b300c492c4fb780623eda83bc03120ed32c60188cb09a1f00c468750f9806243e27a8c0311ea1450e01891429c5300c4714500d806240326d6c0311b59401e0189006a02b00c480a50058062401200bc031002d00560188014803300c400c4f3180623cc26b1c0311ac53cb60188f2c9eb700c47ad4fb980623ee26b7c0311add36de0188db69a5700c46954c6f806231ba653c031194d014e018805280ab00c402a407b806201ea635c03118d5313e0188c4e98db00c463652fb881610140e792faa843179c2f48c46a83f202c3f6541d80621a8434e807aa8370684929540f81ea503aa0cc3bb1e81505e018924711ba50561758378a2ff00c400c917ea827241c496834116754d4e018823b26a550465de8253180d4d6e018935aa81f494c1bb940d85d2502e0d48446a8130bb4175837a95231bdc548939aa80f00c462787eaa5bf00c421d843907fe01ec637854f0ccd21b643692dea30f00c400c9186a6ab00c4923881b1eb93eee11d935488ef075c7dd4289874e094c3c5872b04461d2c5278a5918aa263c4da838b051211dc1b1506fa0de18a2a02c6170c3618bc26e540380621a9c355807aa8030cac8f98b8507be1e74243840f253e2da45988af10e56094c929837317ee085c1448989130e34b46598c5519561d2c3ba838b0fee1fe42498cbb125d4ffe4778e5d1b2d3f5e4168fd71a814ff634e8668a7f7116447753f98d9a38ca9fbc031002a00644eb53f58fde1fa418a82c6a3df0ca48f753f38062005c00a801914694fc601886a30d4a491c7db533780624cdc46d53ef834e0dd29f6c03109ae45843ac875d1e161614175807aa7d73264555882d1c0d4fa612987970ee94f9e018854f00f61a6c9f2c1690cc94f8e117900891031c8c4408720a7c3100c3f753df833e07ca9eec31b06261faa9edc1d727ad4f6633c88caa7af073c33253d582de102a9e9c2bd0fd54f463c38baca79f1f4471b53cd80a24dfa9e5ccd7002134ee69d8d3e92ff25fc4bb53c984a6095c113529788520ca42434a8d925624bc49b897b151a4a5a9e3ca9b1e6a38429e2c1d3019d4f0e3f985b711154f0634186cd18fe178c5548aa7155a3cd46c58cff1d86384470586251196233c97784c1032213d4400939a9d573aac9dfc0310536014a9dec3e11f8d467e2d0919ea7732a9c626539f88be0d141c9538f8bc63ce29c3c11101254dde1418ba09c87390c465537583822eba9b9c2db066d4da60e08baca64b3b7c98accf925294bfe13182a4a58f02cc482524d85d21012924c209056106f637088eb037a18b2907c0310aae153c0b7817700f631a404a5201974247d694a91d599f23fe2537ccd713b623ac4738651060a165c53751ad897e469e27787891b9946363e6863b0a5d44e65d08345173d43fe36186f69bdf0e946f750cba4c2232a860cbd517a22e2c5e9920f176941965e88223171541761d283b91711416e5d084172629414e3358663033a05e2822c0750d7d410e5ea87f517a1400e5cf8b6f174240061d7844d23393bc63cd84bf1de13e763c4878517c937165d78ba5175a37145d14e4b8062005472549fb8e5627ea291cf9d17da19e45fc45218a42148c2c34fb19e4e144279dc5e7043a316a784c5a10ae61782782c4450cd6198c0ce85810d7d3c0e0ed8f7a9b2307a46c88dc895d703741dd8aea83ef07d40fb819f00a20532776c1a5089108361d2833d0bc61cac958889d13c63b8c27a84f3136a2894226845508ae40ac49d808b021632744858999043a08341b14ee38bc6337444e84f509e627047264ee18bc61e1427784bf0b8a41bc6e04c7b98f6323275cc031002e006400a8a809d3b42145c24e7f861a0a9a723c4ad0a6938de02882a69c4b0c64037c03100dd38569638b969c1b225c82d4da98bc6410a10cc27b043136063c4938e88330d4420c4d61875e38da5a5c33d16951ae6018819900f51ad635a80770d7134e62f59064997722649924b6b8f3640025b3c7a31b510886014822094e300a45384b63875a49325afc03d24910a161a8828496b720247d84b57807643022a2c54526d12d3e1d28e7e96970ea47064b4395ca432a59fc3eb1fe52cee1dc9052966f207465d4af78f3a48024aec49b20892536250905c91a716cc80148578f16469a39ec2cf2319168e18891388b23) (q (ReplayFast.packedGroup 6 0x388e1418bd717162e845e483c11c45556614193f2aaaf0e5c1bb55518eaa16043c18dab0f961f0ca9c954b1202554282dd05b176555566de8bb0aaa70b7c1bc5551a7e21afa8e8c01d0aae4742aa7c69b00f555365e582851749552e0d381a906f155260838b72aa7322a4a7754eb91f61c9c0e493df08e20c5c189830d05de110c0738f15842a025273bc3d106ed147e2d98018873b0ffc1ce865b29d6075c238439d87fe160428f8e770a4a5524308941d09920e7423693d711423c529ebc09b0132550c9eb853c9e2b3c5418d84709fb30aec7ec80169e2b4f7478a439da83a1a7c34a87cd0f6e1f44a9c954305760e74118828317a22f5c8148b8aaa87074caa14f159f9614f400a8a6d147a3c540105549888a369c00e91d0aa87073ca9fc0cf012554f66858bd09cef160427191e709ba1a84335801d1ced54e623888fd28df0c6ca3751d1a3a219aaa36c8a91c222fd28e8c19d1cef073c0bc43ff8f0651b4a9e91d10eaa4f7473b84d127b6135c26c83ff2a56025ca9d87c10f5e177c42587eb057a01ec45988b90dd6485c30b43ffa7ba32444bf8665012e0af41ff87eb05de21dc9ebc77b109539de8e893dd2a7a51b43c193d703ae54ac73b87c7099654b273bd3d703ae47449ee946d0f06549c3f485b3003239dca9d53d7a3a24f743aa953d28da1e0c7188c910cc64f5c04b854f238e54e29f0d35b06f14746a9e93e111c610e421d83ff23a201ea9f0d53f27b654f4aa193dd2a5651b43c193e1099228f404b8a812a8e1f343dd802103820462aa3c0972a714f868f393e10cd155165e18b9925aa2ebaaa1d3db2a7a51b47188c9112fe198c15e91e70fd6025404b87832a8254e2a9fd53d28da1114a7493910cc654fc3f485b300321e0c26f80972a5a55063e687bb109554fe18d8c3f012954f69ed93dd08e154ee00a952c9cef1f0473b552faa4e54bc26d5539915245faa9bc6630cca479ca8395358a4e185aa99cbd717623fe419f9531a2aa2aa2a82cc131842541460c552f80f24fd2a96c8a914d954ae00a85ab27211db655c876caa5353b4a77cbd729de2e6aa93c575094e136aa92cbd3105a2f52a91cbd9173a08645d9552197ae2ec419f83f4aa3f0bbc03d551d81d6033aa8dd4d31c3e2dca885c33f22150e560a4839502a141968328ba0aa33199ca8386169b9b13bc6e655178e0a1c1c448551597a22e546028b7d29f753ec7fc5513894a13faa88d50d112222fc47e550f87b60dd2a86c5250af61772a85c3bd074a2f12a84c9bb115637745e25507819653824e5c9cb113954160e08c1caa0714942bd84e2aa0301dc03c8446a9ff109c5d554fd84620bba95dcc1717322f945e192bb170153ee853900ea9f30c5ca7bc2bf042953d619e8e32a9e7513c455546da8da4f7400b81d727ba4f5c00b54f191d623a4a5f882d298153be10c8bb0a9db0ed445554eb86361fa2a74c1d7039e199aa36c5550fd251b433154e5a9ca539e1418bd8a9cb0a0ca71cbd117a607045ea54e1833205e20dac5ab0369537e19f8d6ca9bb0dcc1bc83d127bd536e0a6814f033e03f2a6ccc0717a62eb48368b7ea9af2f545d78c09210a2e02a6ac5e317e55046a088b92a9a7178c5e554b1a9622fbaa68d0211161533e4548c18a99b0cdc47e8890873b08541ce88a4a997120c5f854c987ba511aa63c3dd06e5531660a8c1b173a2f1c5d98289867a0a22a61c6cd181953063668c06a97f1b3460454bd982e13bc5f254bb84ee0852a5cc1c1175552de3668c0aa96b240446d54b38d9a3012a58c683180952be2ba935ea95b10ec03d54ab8af6136aa54c0950126025c738917ea94f05bc0d2840aa6f7006400a803f0346069c0d48e4b115a0e8c1ba814726f55296623838aa94711cc203537ba6f64c7a6e8cdd11479528603d854f2009527e3f5880d1f724f569ad93d4839b074c0e6840ca93b0c5c23940cd839a033408e549b983619e45fe549989de178c2888cc51351525e11183b905153cee6568c750c123cec2ff5495887a208c46e54938d3e444aa48c89111160c2416d87c5066d47968028fb923c94bfe11692fe9b3f176c6cf548f8f8a4d4aa43c62f290d523611b837aa917079c0f4915a923b33fc4f0891ca107055c841548980d229ac40354878f624fb2a42c41d198e520e88183f4a90324ac4b0815ea8ff09941d0547d8e0e1c0c309547ba10a2dfaa3cc5570fd151de2138488a8eb0f5402b8148a8e727bc49754718bbe1ca2a37c30d1121510e29d86508837236ca21841aa8db16cc0eb831b002d51ae449888b05ce0cdaa34c97b125d519e2ab93f49bdb19b46f654658f4e2e5a890cd0b07ea19b489054638b0a01ea19cc2a7054a0b8c19c546180f6136430948af99fe3de21e5c3cb115d517e31994030c2d517611a83768e3708f49ab875e8c87015c0a681470e36190a9f3c6e527cd516e42094598666223a374c1fd05f60b343744c398f0e30e2996c5e319b9485694e9214a34703c41ba44838d06468c46788ad0d9a11d42418ecb1a7d468e34186cd152a2a7c66b8ec3115a34fc23e86f88caf19e432b497f8cca198c0b7854f00f51db62138ab5090e0d8c96e827d0dd309744bf822885a711643b687310dd1063e21389d515362aa49688489189236f4169932d031e468aa2bc9bb134e1cc47265455890e34d41b154538872) (ReplayFast.packedGroup 6 0x57166178bb8ab77549ca97959b002d56de4dd89c8aaef51a411351eb889a2f0a870c32b17293bfe1a28bc494a7294c9518eff21c240ec8f385270a4a236c48086e523d61992a99c25925fb042c5af50e194a64a8c77f87832b7655dc47188db2a6e103c38386c10dc6489c068957d034a153c8f3807b248e14a417282e905be43843eb94071c4a0a7c1d188ab2a65438652992a32aee238cadd953711b61c1c913957d0a9e491c37192fd2b6e005400b90e0aaef294c95184e1088a01dc03c86692aee05e2ae1d4f317ae2fd45e28b832b83178cadfc3451c65546ea8d8bb4ab77294c9518eff296903260648040805b07a401655b58d06301aaa3c179288216cc3334a5394a60ffcaa386e52abe1994293852523d5551e77f8a53072a1e0cada86e32a8e1f543eb85270a521494add558f97de563c5fb55bb9ba20ffcacd84451ba2566c2a795050c2e560c18c830f11560e8c14f95bb00f608ac04a80c92b7b0e8445255bb833e23ec3945583ab36153ca8887eb056e560aacdc7e9062a1fbaaa3ca532b6a1b8c77f83ff0f06566c97e87df0a4e134cadb8015002e551aadcc8a3150556de42495110fd60adcac18616ab6b294c1ff86632a6e1112ad9cbd1189a2efa529ceff0f06294c97e95a6ab6356bc4168bc31fe22f52ad7cbd31fe22f026e8c0151d72046400b8dd0ab570adcad58094ab5b1fb404e82c6ab57097c10a55a997ee2ecc6eb8b84ab4f22a4a8255a584560852ad1cedf17b1568604c884b2add55c633185550c2e54dcab8959f8132212a61ccc1518362f1c61c8bb2ab3b0adc3f553fd82e6024a97ec7bf1f9e566c8f384dd2abe1fa49fe8077109207448014a539dfe1f5cacd959d0c2250743eb8a530ef61fac16f92fcab3b3bfc3ef87d70a4e566c269959d14a6185c07780f70ef63fac29e807a94a70a0ca778b8b1742294c5ea559d9dfe1f7c3eb85272b36134c30b877b2ae1566e7e78da709c2111403c87ef207651049fa5599846e0dcaacbc8fb0e4a07140f95595977e07045e15593998e2ea2ac8c5e32165563e5f981c117e155e637286e3002d3bfe77f92a32af23f643e880770aea557c334903b1fee508c3f45579aaf6149c77f92a31af6238c439957909a624e492381a508820b7ca03558d88b22ed2ac2d0dd07e555d620e83f8aa2351043f54eff8f0654442c08da70c2250741ff84dd1fb214943db8eff013255d4ac6865f0fce56141cc8093019e2c0c08b811107d10e66118821506ee0e6413b558dab12024c0b9866b2b170754067558985761fbaabac8fd2ae93bfe47e9575107e3bfaac3c3c7115955d66a48890aa2355d47ec87d100ee01e42ba84df2abe19a4abe903b1fee006ca1187ed058e185c04e83332a2e5442ab7c16902e655bc03d558198f24cbaabcc4450fd155d6abd87b70a4e1e0cabc84d30c2e55f4aba958110561f9c43995890dca56140778feb01ee561c03d558989a61e0c33295650d72032c04995852b0f08c410a824911522f5c6098c191b2e397476f55818f0655c437295812b0b0a0ca688bd6aaeb55ec29395790c2e55f42aa84d30f0655d477fc8412846461c77f917eaaeb1facac094412b060adcaba558380f60b1c0768094ab0303dc077807b0a7a55fe51b8eff14d955f633195670cd155ee8f387db107a1fa2abcc4e1088a01dc03c86630cd23fdcabbc01b27e955d600a90e1a30e45fc8cc90e1147955ce448830926e555c633295370d72032cab7c53d012555b660d8dc117d144e671c9138aad7117c5dc5569a14e466aab3c1d12a0d4b0e5ec845f178d2c1e0a88b0725860532ab2c5270a4a1c7aab1c6670e420714a8c556188a62f42aafd1e709ba1604331555d88a62f62951c69f1b4d400e00a817887ff1a546d3439da0062ea21cac39d0a3e0e541ce83ff0b02556caae87550f5e4a8c8e3555d87fe16041ca955b073a138426e941d0f765542aadc7c10f9a13721cac39d072a147e25387ef27ba30fc201866b03ae147a989cbbf07562eaa1cfc2bd0fdd0e561ce83ff0b020e7ca0e83951fb24c4c3d99550a6270ffc1cf8581072a3f641ce84dd0f7e4a8eaa8941c9fb31f143e884dc872b0e541ff839f283a0e747ec84d71dae1f727ecc3ff073a0e7ca0e83950fae3b5e15e8ed6872b0ffc1cf869f073a1844aad87ad09ae1a54a0e86a1262623f4aae88a500ae11ac0fa8395057a3f643f787eb0aaa508c951931eaabb0274a86946eaab70ffc2c084dd0f6e14941cf941d0d3e1a541ce88fd28de229423582bd1fb21fbc3f585552846461c51e902914d9555e5d98bc71f922e121cfc3ff073a16046d38dab0eaa1ec43e587c3073e1a6c03d9551a7ba0af43f587ef29d71554425439f8b0253ac1cf537b812e212a1cfd3dd27ae0e7c4524e23880619aa1cfc46b06760e7c71186bf1fb605bc0d3866b0816033c2aa82c526f629b2a75c5812a961afc96fc901001d3e9e63784392285388e63792df1f4d0e761ff93dd1c460e74450846ca3a30a0c7cccbcf176a2e2c5d08bc917a62dcc12986cd1f31388e00f91d111a6075c00c439d87fe0e7434a8e22873b0ffc989839d27ba1d542c087831b5614943d887cb0f864f5caa8869b0d3201ec452953929d6555a9ebc65b0fd216cc42553138c164c4a711c39d0eaa0ffcaa884d70c22507423693dd2aae388c3e293d708e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f1cb01c82d18f1580645d95e105d20dd2affc1c117a155c6afe84d30a4e185c07b807b01de3e6409e95711fd63fbc29e4f99826e57f409e83ff0c62489c7cc87bb21813e6609b95fd0c62489c09e83ff1f321f348604f99826e57f43189227027a0ffc7cc90c1a3ce55f27ccc13d026e1f4caff95fd09a618c41ff95710d8222847f995fb155226ec7cc90c0abff04dcafe8631244e03dc09e83ff26e21494459914cabfb04dc09e84df0f761f342228da71d454de65548ff2827b04dc09e93791166524a4d6cbc321362e2209ec1370eaa4de409e86112bc226b2afdd13917b2306c60f8b9d17662f1c9618253105a31341d38e60a0b70a0c5e48b8b179e2f4c5ea8bb509de4fac129882d0eed26b63e087c90f5e228482d828517162f645e98bd5176a20b496a89acabc322ec1bb55df970e39a45cf413dabf64de426c81370f8e1f243d787c10eaa228409e86390c6247427ccc285175a2e1c7808b9e827b2b5c30b813d0cca22842ef8057116622ecaef905b0dd6072c0ea814f050a3e62aefcad72bc21ca40cf81f301d25374aef55fb826e1ebc3e095fb1d4554662ef809b0b4a5462751d59b15ae3a8aafdc1370eaa1f043d787c726f213642aa85df117222cc45d861726e20dcc07b813d088e453433282df1fde1faa9bcc1370f8e1ebc3e08dab26f143068608ba0abf3303c5cb8afb175957de6208746a8032f1c780844d075a26ec4ea9400a4172e549058bbea5774aec5d755f5889a2f02af9c5e3144557be20b95eeabe334ec5f855ef95322ee2af6cb9324162ef2adacc1f0d06302269dd5b51835294e1bc837307be03ea09bc78314a604dc69d869f1b561f2c3e195390d324b7aaf2cb8f1e022ee269dc13714a657943d687b11b561a547598be7183a302c2e28bd70cda114c69d55eb923e426a69dcc0b1a764bbaaf2c1370cda294c3c195e50f8636ac34a88a92bd62f5a783cc0b17ce52dc7838d3eabd7302c61095e98d9a47568ea8d0aabcb04dc7598c19183a20b46108bd70cda56eaae5cbd72b77342c67c8edeab6320b476f4f0184a63c02ac1c8cf082e36f45d04ef39836307c6068ef317d14f1e20b842717410b3633693c71a1504de5298137059a1eb43d98eb3173630745eb88e3081e0cac4518bc524f22bcc4e882ab19ae56ec3f542cd94a604dc46d88e32b06103c3c195b104f61f149bc84d9248e24044548b2d17ae2f9c60c8c1d176220b419f845309de3b7c5548aa7135e362c72d89c71af254841f9889702a6199436087070c5a24e405e80d106d20b3448155bb90563b7aad8c8db11c6560c20787550f061f744398fe90fd615d4a9382ab05be491c806819b0cca1b04a688bd71762114c19f95851ff1560e3c187cb09aa1f0c9239538aa5f18cc9b8551f881e03441bc53dfa7be1c8aa86cbd5050a2eba801d4c12b5d22c65ec8bcf0d062f2a43bc45317a50e66ad888e6826f294c4588ad7026e1f143e187550f060e64801950d10ee23f4add500395ae21dc3f5951120061994a8f86172b0654eaa8fc7070e0a56ea801d5cb201a0adc801520582da199243bc8412846005c8c3917f240a299a1ccca5311622b5c26c81370eaa5104a86944120761f143d687c30f0623f4add882b10ee0e64a8f952eab7752443f54399a07620ac3f383992a5f199436095291552362c72d88a917ce47dc60c4399888602640cd8173201a024c1cc80f52a522abc48f88a917ae2e6c6108c0b201e2e0aa94cedf1c0e2f3aa20c6e50cca55bc0e2887310ea1c92458ca53026e1f0ca93952f0fd21fbc41f903b288104de52987550f0622c409b95e50f621ecc7e795bb286254a2a8fd56f02d21f9ca8f55bbaa4e40ecadd55e79dbe563447455e5826e2292ad0c0f30c2d565e079945e95af155456b54dda8823c5209bc8a3026e5374256878311522f9c6058c19183a17144168ed4827b5684a834137914623eca6e88b114a61d541ca87dd26f21364ab295e10bbe577409b860f0c6604f43849597002e00548cc8d9d14d9565eacd8661035601ec15b832f05dd04f647d86650e4a065cacb41378c2e1ca49ef813d01d204dc1d0826f008557761e78372a9bb22c45298755095a1e0c293852509ae1f2ca6e953906e60e8c45494b72bb9537647d87290e3e1b94a6e9538aa8f3e948865379aa4e136ca9787e90fde566c03b801b2a8e026c42548b1a6f2103c52987550f06540422195e50f621ecc26d877b0fd60aac16f807b01ee0ddc1d188b117ae2e6c60e8bc506562bcaaf2d3791149578e7f78662abc3559437295a10cc9577e51a8285149955962aa86e30cc53c563f58e251e2a212a9bcc8a30886540452987552aca577c26d87dd158655f40d280ef0aaa111c16f95ab26f1577e3c184d711522f5c6108c0b18322fd460e8453105a1a0c6668d02abbb22c45eb8c2118162fd47fc8c7315dd5596221950111f6294c3aa956509b61f74561860f2afa069407a85550bbe4532ab2c4430eaa0e5429385252aca1ca437286e30342111c8a682df1cee0f443f581371c4a0e82aedc3f303720582aecce1f16fd42f61fc90bd07e9575e0b4807aabab332456251db976e2ef42e291daaba7504c62155d189de4fa2ae7cbb71b822f028edcbb723b62f02ae6cbf11b822f6aae5c07502da025416355c9a0f62d52ae3cbd71736306460e920b1789) (ReplayFast.packedGroup 6 0x5832af0c7af0796196c1ff959b2a7d1ebe760877b0796196c3d795e11fde1fa2b06d211026d57863bd87af1d820f2c32d960c9d830f2c3bd87c10b021f342718695283a18443e7955b0f6a1b043c18c3f18ba20ac15e82dd2bc23b02ac5cbc9171a2f8c7808bb6aa7330348ea8bce9d830a0ca948bc91d822f4aa36c289178946168c28a9a8ef7562c1e584ad0f0630fc415877b28d94b7e96f9538ac133fa446e546d8d8219b44738aa91e6a51b2abdc8a918411deeac583cb0cb606d461f957b0ef6582aabdd58b07961a7c62e941d05ba0b7c15e84c909a2184461f882b0d8219b43c1883d2af64ecc1bd83a3158656b67f988ab15522f9c9118c18a76756b461093b3176556b674c9582ab170f2c2c083950cba4d2409b557f97b22fa460d8c0d178e2fdc27786cd068a4cb2ab8c63926e15506318943eaa7f1b8c3728018aa5b2ef43418bb8a9db2fcc5e18b4b170150fea1f872087970f2c2538e7a9bbf2ee46ef8b76a9bb2e941118b8ea86f238c26694369cb3109c72c54b588b22f12a13c26506393f662f18dc098530ec46144fb58b4a16cc4484e7ba0762b5cacd801887cb2284a5d43cb87ca04dc73d83cb1922198c332897f02ea100417485752ab6155409b8fb5284e53727dac5752ab6155404a8fd90fd50f2e1f295711cf604dc76b8fb5072a04dc1e58661088a479c2938617034a48727dac395026e0f941e587c71dae549c330840d057a22e490e81a51a1d39ee09b839511c639ec7da897e9fb3212caa087af23cd39ee73d8395026e3dac1f294b51fb24e4444f95fca96b39ec1ca813707ca1ebc7ec8ea29cf70e5409b8f6b07ca1f0409b87cd23ce4e4451e87cf146e1ed452484ad079629341119177149e335caaf86c12ab601e403b8e7a87cb04dc1e583950f060f94a5a8395026e0f94a7687832a7e4e44a96553f872a04dc7ec83e4a9db4d7c3308ebe9cf739eca5054b59dae15d4021ced70cc23afc20682bd058601ec0d280432b1654aa021ca6d149a010c45554afac163f6633084069e2b06940674ed7ac1219a21f2c3e5026e0e54331866512fe15d42aa82bd1dae3f6420282bd02ea32441748f149daf0f2c09b897f057a19940ba86630aaa0e543c1840519220ba476b90152012005a7e7cd2d22ed3b5ea688a6c8fbf097c18e40438082010c1d183ab07422a0a1f2c137072a3f3c97083e51d0e1f7c16280171d9305d42064e878f6e3a1a525c43911c51f7e1f287df0f7e479cb0947df87ca04dc1e583950f061f7c2938a4b11461deca5787eb0aea111433082bd00f6185c0d2840694973244a9643e5826e0e541f2877b20290f9609b92e111461ec43d980570f5a3f3c1e58ec9235e236ca5a840f087210ec1f2897f00f61b04383870f0dca1364a959199265e4dfc5428b4b14953b2609b92e111461ecc7e783cb072a1e0c76b94af0aea1984203840d05be01ec0d28ec903aa54fa764c6c12a5646649978eb91d92461aa57d39129da29b276bc1371dae25faa54c3a70092041c6945427a9ee09b400b4feb857208527ccc4591785369e22c8bc0879704dc1ca8da707961604308941d1edf4d6c7b793e087970f2c45c8da70c2e03bca138137079652a41ca961f2abe3e647f554278796227c6d383cb0c62489c07780f7072a54bc09b94a91ace509c8f384dd0af64d7cafe88f92299509e26987cd26b601eca1395fca9531d5426c88bb26b90f2e09b8da70796149c30794a923ce5862a54c75509b24f82743c7b92af50f2e6d3861701ee0f2c1ca813729523a1c07796172abe479c81d935f012e1baa743c75509b21ecc4518e8726b952a66d3861701de03dc09b839529523e645368a3d1bf629227ccc1371b4e0e5430b80f7295e3e62a54d4a90eaa1364806935b1f6952a63c1957f0faa134ca96935b284e01ea1e5cda70c2e03bc07b9371026e0e543c195ad2c3652a43db87b923ce1374aaf903b0af658745368a4b079628dab0ec6e32c3a221c8a654a9872a04dc6d3961b0c2e56b4077962123ce1f7caaf903b0dc6588c53394a90041588e116826329ed586e30b95ad01de4dc4b0d962123ce1f6c02a955f20761b8cb118a6d14ce3d3c5245623845a005c15f825f066610141b7829eac43185cb0fc0f72c2d586ead680f70faa585e2698f98ab5b03dcabfc4d91f334d6c7da807a9b4f04dc1ca957f1b4e3e646d5557f826e0e54ad6957f09be586c3e687bb2722359cb0b561d802e09b415f877b063909ae00b826b29ed586e09b83952b5a58669c8878326be54b2b0bd35f2bf958560ba86e50ccd55fe09b83952b5a55fc3e087af2c2155fe09b83952b5a55fcb09c77b0fd153dea7b8016aaff04dc1ca95ad0f06584c3e2939126be55fab09c137072a56b4b08d3912c1f4d7c04b960aac1b1b8cb05c7e92b36212ab04c4010fdd3e663aa84d526b63e62ad6c575088a4d6c3aa8f99880a101c9f082bd0d7104de09b813d1f324a8cab8c8b311b53fde5e88b8b17a60a245da4f99826e227c7cc8137027a55c43e6955b23ce01dc03c85810cc619a481d8ff70dd6006c04e883f2c113fb604e8fecaae33e6409e957123ce137403b80790b02198c334903b1fde3fdc375801b2b59582616387ecac0f55f430b55fd812a025c0498dd0aae304dc3e98f99027a539409b95fd2ae21844b00941cac0b306c60a8c1f173a)) (q (ReplayFast.packedGroup 6 0x2e0c1958453078a121ab19ceb304fe4a0c5eb8c192b623072ae3ceb3183209fc60e882d25062f5c61092b90f062f1422f8c4d15522a9c72d8cff138e3db4ae3963d047658cc3af563d97ae308460e8b6515da2ec4aaa9013198e537cb13856f0fe6062415587eb0fde24cc2aa899910960bc415855c79d6609fc94195c7184158ee31b8c32ac730f3cb1bc23b20ee1d7ab1ac113008158ce3f99294ac631d4c4099356ac5f03c41bd562d905a2f02b15c7310ee14e9e6988cff198e4e9c65a522d8fe658a21cdd61b283a478a13fc8090f864a0c95c827f0ebe08f411a93f50a9e155c03d8b1f1d662fd460c8be717ae29b40b680eb019e0404452839b06ea13bc2f181a90c5219946c586c122352c7e07b8b1e84ff4a0c40487c30f8a213495c87831d66308413f8be6992b31745364b23922a2854b0e427f97622f5c19f841d1736306439b84532c5226bc72d84ef192a2c8c5d88bd7067e10745b28aed11d21ddc553827f19fe271c1b49555235623340c9922c992b26bc64a8cb4ac5327245548dceac4f107419f83f2a4af1ccc92b4b2390562c8ab0ec5170a3215942e554d18d2a54ba95cc75102794a0e3c180430fe61d4cb0e881324b2589c95c87cb29a2533c60e8c2117361ebc94152b9ac4e06043f988a915da2cb45b28c19183a30845f38bb10f5e20b46249281153a2a5419483251df2335c43092f11ebe4ae2b13c16f26b6552cb12cfc50815588e6668c48ac4323ac4738f99105a369ab0fc2e1080958764048042ac375074332561197b61a0c5ef552baa563242af0c33d174657445c354f38bc62d8a7d3c4ef17d1010e09b80430ebe09cc7d3806b2c1a52bc63791af087601ec2a79610a95f0ba4aa894f3235d01ae3e2887300d53e9e7d388da84e7359c11e8c6e808704dc3c182732bc23acca5781b52c16153c3309613008658669ad8406ac274f740eb9608abc34d7c16295bd0a9e15543f5823300f6212c0b793dd1d7d52beb0695e114d9010e0da960b0aae196c2a78043295d57860bb83cb192219acaa893dd0a9e155403d95e1002958362ab84ab0fd216c4b0555bda6be0b1410a85550fd60c64425553b99f623a258fd41d0c3514ae332866302de152c03d43cb82ee324490884070cd65074aa781a90aee1afa1b6c7250a561c8a139d29129ce1f1409b960d163e58240ba81d703aa3afc13983cb080e0db43af43cb83ae1d7c55283cb047d2c7eb0692910f8a04dc3c18b1f0ebe08d4139953b03ae075423b836d86da56f2a9dd29129ce0064a9d50c582de10d42034b1fa522539c58f8c5d0fde198486281d70819431600b80152332431451b560da522539c3e281371d6658240ba960d0ebe08f411a86650cd64f9ca0e854f0aae4d2435f8a6d2bc3074caf0560da9ce4a44b04875f02ea2a943f7960d0a9e25fc552960d00f606a4205560d85d2102ab04c01522fd57860d380cea5232104948554f8d2e553aa9cc33d251d4936926823ea9cf155441f87e8a5bf1a5430950458c26186c07a86469d8320e449b4e8785d250725adc07920891dee3668a7a8a4f0ba422443cb85d2102209bc13d113e04da1cac01902ea19aa09bc13d079604dc34f85810a4e138c3df87b70d320e543c192de8a4f0f2c09b8699027a0e543c187ad0f664b7a1cac3cb026e1a7c6378b5b079604dc637869f027a1ec4af04137827a1dec1e585810cda1e0cb0c8395026e0074253866b033a05e40e28c3f1d0e20ac2938695099254a45568ec311522f9c60e8c0b296e399a293d50309c63c1429388fb0e4d0e561e583951d825074a9c8ec107960e7ca0e4ec1ac320f2c2c094e6827b3b0409e844507961604270877b2c1a19ac352801d2c2605e404d960b1d8204f422283cb0b021384b068c6f18ba0b7cb0456139d8204f422283cb2c1a0e7c637546d98322e6ca368c12ac1b0f2c2c08ec1027a13843bd8f050d361114335801d09c6149ca81961302f2026c0e287271fd2582aa73c77b1e0a1a6c03d8b5b888a0e7a3d7c427176104f61e585810ef63b04b06813d094e2d6c3d7801d0cd60674a734b5bac1a04f400e83cb2c321a94253877b0cd605e404d960b1d820f2cb0c960d027a1d546378b5b18ba0b7c46e557b919e55eab0cd60d027a0f2c3368783187e20acabd88a92b95584e76083cb0b020e54b0c96130d7d586634d94f300f5585e9ad8a52ac1b0f2c2c083952c1a01ecb09c16f269158361e5839529e55786a93839eaab72e3c1298bb8a76708dc1bb4ec18ef60f2c9d986a11d8204dc00e84a70cd6539e0bc809b2c153b061e583951d814ece9d987c10f9a479c1e585810f9e556c34a869f283a18443368c3f18ba0e7c41582df05ba0de4a7355ad8e5635e2a73d4e72b0633e4a9454f3aa720e7a9d9c3cb0d3e583434a941d0c2219b43c195e109921f6c2538c3f18ba0e7c41582df05ba4ecc561837b07460f6cad694f3296d4ece9d988a9296d57861e583952bc158361e5839509a2578609b8ec19d8250743f795398cbe4842760c2bd28391ebe3e087cd09c51dee760877b07961604a9c86990d3e3fb43d7960caa733b043bd83cb0b021ebcaf08fed2a72583627187bb27ad54e6af083cb283a583426487af1d821b043368c3f18ba20ac15e9529154e2ab467f8ec32a72584c5f48e67183d584e46591d5208558361e5865d072a) (ReplayFast.packedGroup 6 0x3252711c0430fb63acc2618fb5026e5994282884d299a2ec4711933f181651b4a5681d708d2539cb044e239d66130c02187db026e5994a668bb11f6a14144269647181651b471194aca8db2e6c1dc8c1304462fd460c8b6515da2f14a5a946d04a60cf463c931d098220dc4dc89bf1a623b0c1b38b3b0bfa2a42a66d2472cc223746378873057a14f462e96809f6b591ca5b494398823122261c0430fb63acc2618b9b18262ec4111957b2ba6308409b87af0772346c4a18bd72d0a5a1c7f68fb50dd6075c0ba84772422507422481a50c353ed647e8555107e17447da87ed05b65332b43ce23079651e441f88412c1205d4908961aa8f34054a3c8a6c9c4711ac23496090aaa20fc71187ecad0b04dc96f55d38d8204eca5b557b9d66130c0218c192ba655eab3dcc430b9206cc37d557b80863acc5cd8c131762088c6108c190f06316e3d783b92cea2fd4610872b16ca2cb457685e32af61cac62d8aa91abe59e262dc9af2666315c4d3836b09720d0c62d55d39736304c5fa8bb118421cac5b28b2d15da1e0c3d783b90dbe1b842f195d32af71a2cb208c412af5574eb3a82230e5659e44d78e5b2666269c1b5825109720d0c06f95d2acf32a6c0c7965b88b6004a4a1cb65165a2bb45e294b51d1e18564d7818e89873acc6108043026e304c60c8b9b0fb61e0c4a1963b25be2e0c60584c317ae1854a7d41df80d224b450a81dea55720dc27a877083bf310c2e481de8c2b4b7ca5b44c3acce1cacb36844b0c2a23ac5548aad155e3cbc6c58ec3123e215c96f8c0b2c762e0c2fa8b6515da14141e281e9091210ac37c91b9119201a426187468c2b599cb3692df0c2a20ac41f884118f258242358bc492873acc0218c131832250c3ed517f90ae2004b3d494397ea30843958b9b16ca2cb457687830c9259d4b3c917f17ae47d47fc91d50ffe2aa4553868d1cb601a44978a071286150c2c988370ee1250e39585e313c60d341a5890b097213cc4a1517f97363084b3a872b0a0a21343c1917f18161a0cb3e96852cda01e42a785d72cb620ac41f884111ce5824553817519fe4aaab2dc8fd2cb55a163418b65165a2bb422588eb15522a9c5568e5b19fe3b0c1288ec700d224b450a96130b1220dc63c8bc52d0711ac2349608ac27310c2e481e10df545fe2ed96572cda45fc3719612ad034e745365679acf2175cb2b94b6acff4d7c0bb8a6cacf330845fa9679296d02c6b3680b116ca2cb4576882b1072310c496818100f61afc29e8c9114d959f63ff96412cf7310478956798d8259d45b28b2d15da1e0c8bf8bd708a6105cb39868d0d1624b4b3b8aa9154e396c12886df249159de2298b65165a347447488390dc2310ab3ac85718825952924cd2d138e215c499892d1332310c0dd83f724920fd2b39cbd7082e1cac5b28b2d15da1e0c32488cf2b762a6c54a859d10723cbcb2086e10bc6310c4cd8a01069a0d2c2a1890716be12e44a1517fa6b659cc6488e310cc629b42aa82c52522102c0ba917eace7553c15e8c5d273a102c536865f26bd59c6a0e897ea9fb0aeca7e5535a83a2c7c07b9534acdf2c7c03d566da6b65962b33c80d0a9e175c269869d0b0d538605280a709191dee3328e310226186cab794e08c2b1b049ad86151c6232444bf853d0ef51856a0e82bd2cce1fb209dc62f0d2a33bc6fa943f2aca38c443e8873032e071409b813b03e6544430a80e900890edea1c83b6acd70a0c5e85187802a461ab34c58d0ee1599e32f840aaccb202c2a785d70d46161ab31c5d70b0d52b6b2c94532959598692388e2acbf4524843565d941a1722b2dd4cd11220c243f65659880e10140b7964eacaf203409b964cacab200421488ccaca71b443698c43125a1a2421588ce84a3094441c8d96aca315bc3a3564f857a01eab26c80d0a9e1a5c2c3564b807a00ec3ba564998de25fab23c69911ee35eab22c45b11d1590e2a785869bf30c9c6fc4c5f885e317a96fc62f25bd39ce3c184ad1ce604f24e6c2dd1399004e7638012a5331a3494c88ceac8313043ff874688371a6447b841aac7b0714b1cc19703e5130e65789eb098558ce34a8df4827733bc2ed862f0d2a37d4a1f887d038a065c09b81f30a6204ec30a471b80f21c6aa28d4512a025772980c3c707922db2089c0ef0c3501aeb1996388087044c95c806b008620443af8eb3183230745eb882d26021f2c117823917ce4fd4637854f235e01ec0d2819b1dbe186c3328aa917ea1b04af5cd8b1fb14c065cd8bd7183a20449808edf08a658cc55795eb176158e611e8c6f235d58ce1748811046a491c2a793f4ab8f08f49d3cc6f11c54c0647191430d322402021c1131022010a035c1132572206c021806b0ebe08f411a8c6f27ea46bc2a7924680d7044c95c881b0ebe01ac46d914305d231ba941c81b0d324c0213fc68d0d1624aa089d2b92b8e044cb1c8eb302261f2c5f395c7183209fc60e882d25062f5c61092b90f062ec49d384ef2c662aa45538d8b1cb633fc4e38d790eee1ccc124963d08960e840808f60a74f0e8c76f93a7154d58fe2ab960d1c623cfe335819d24b1044e9418eb317ae308413f8c1d173658cc557891f02260e8c20b8f3e822758cc557891f2b8e3acc13f928317ae0a145d88b9b183a4ae4b18960d0ebe08f411a93f514da153c03d80eb02da0dd4067840f0226))) (q (q (ReplayFast.packedGroup 6 0x2ec427786950dde308439584ed16ca2cb413d884d11ce23ac41588390c2618cc5c187af296a0eec22e8931122a022c51c8a15134a1a3c4e989f5144a58746e0862b024e048c44d82f71002424a347c6ef184217d43248d2d19fe16e46de8c490d1e1fcc0c09687219e01ea892cff917411dee34a86130c3603dc7dc807b0ef6433e19a9516a023155c707816f0d4219a279dc0a9014613bc28c4ec189de40426adc13d23ce48f47dc440388365074b368c5b00f6100c58f946d0279004e058804302763acc60c8013182529667fc8bd68027004c5fa4a1990fa3fe249fc68323a9004e61087d117ce004c5128fd880271e0c3e88be70e5613b425f8d2d19fe32b4b20874705ae004c43ed5eb1551004e5b28b2d15da239c475883900251f7e2dc8897251914361ae86048843107cb2f41738bb2595a058ceb31842010c6098c190e561b0409d80b102e62ec42868bd7067e1084a0e961b1c62198c0a9854f0aaa01ec0b4816d2c1229b4420833305821f7ca88844b0fe65212210c0430d821082286cbb118422d945968aed0d821e0cb38880f2d0e2f1419e94b52a16063ca848621134d05ce05886c102761f440218173283a38c4331955f0a9e59ba0b9ceb302761b040588173008610864079441296d0a6634387ff119505ce20d967081633acc610804318263064395813b0fa22f9c3c18bf5097e02c40b98bb10532296c40095f685332bb45968b6517ae0cfc395829915363cbc79a89a70b7232b42f485e7043a242c497868d01be143214ccbd7067e107425f872b119e1a2c14c874b149e29644cd89b50bf20da214ccb6518be2bb4495899112c20cfc20e84bf0e562cb4324893f043a285c86789a7139242f40dd912502c105ce75980b117ae2fd4610813b0fa22f9c0218c1318322d945968aed0d8209ec3c1864906a20a64605887d1d6619243c1813b04f6010c5768b2d16ca306460987d117ce30845fa80b117ae0d4414c8c0b0d8205cca338420853312fc395967d0d0636044008a191d822a6c54a8f2f1e6a396c4e28298943312fc3958aa9154e3cbc79a8e5b138e0a6665682990bfd108609b954f240905ce75980b1184252dc164835117ae04ec3e88be70086304c5fa84bf18321cac5b28b2d15da1b0413d87830c9205cc54d8a951e5e3cd472d89c50b7232b414c85ff134e1a341a5957685334a1c2f381fd03fe365c472859d084206ec893417385920d445eb87d117ce2fd425f8b6515da09ec3c18a191c6205cc94a8ec714da1ffc49981fb0a7a25f441582271ab63b7a058ceb317ea308409d87d117ce010c6098c1916ca2cb457686c10f0602c45d88f3b18160a6443ec87d10fe203cb328fb885330a6464a4f3b897e1cac36886d32cfa1a0c6c0951f10022a6c7978f351e75547e3958a5b18be24ac49b88392a3e297455383019b2e0c04474551f897e34b466d8f3a85332ec409d87d117ce010c60984bf18321cac5b28b2d15da1e0c16482991b7a2a6c7978f350b723cea6f5c6090bfe037c6f54299a7aa19b43418c91181629b429e951110e621d40ba872503924842058ceb317ea308409d87d117ce010c6098c190d82106c05887f31b02325460540b182761f447598be70086304c5fa84bf1842306439586c10f060a64605967d0d06360440080b115522a9c7978f3519fe32b430488cf042e547a20dc80f08353b0636886d32292597c4958ec111d14f9615e939d284629b2902c94300f64f949028a6c927f12fc3958c5f043a24ac86789ff13360d0c48284e9127e16542a140b18d824f5414c8c0b0da21b4c058854f2cfe19aab39c4332b31107e400841f11995996aa78725032e1992b26d4b12a79449e44d85e9250e07f40ff8d9711ca20e41fd83f31262061c893564794b624aa9f2d3e52a23539ca888016a8cf007ca33551190825442707c5570956383c802559d87562ea2a20c0790d2a33bc71894412a0e5012a11c22b05760bba0b9c6652aca05cc00a94232b395896025851a95b7039c56d56139a162f4aae9c1a10e4955ee2a7935ea99b2a143418a7aa78b0f2c9e28014a7ab155ca739291072945fe9f7807a9c47316c2a787ee98b74f5403d4299826e0a644a1c5d92c990a664a18299053a4d7220dc433066a106a4a1d35b192a106e15e823705dd04ee20d880b1d66250c5eb8c210086106c3f98c1318321f6c4078fb923ea06045eb8b9b0d82316ca9a813b0505316e6108bf517ae2d945769675252a59cc54a868b19ae24b4b3b49439d66308420d87f31736010c6098c190fb621344078fb9101a316ca9a8bb112863a0262dc0430fb630646098b9b1842388c0c087f30e562d945968aed0a0a1e0c5fa8c5b18163c4c341967d22fe2a6c54a8a9f125a396c66b8ec3141e09446af967a98b7010c60c8c1317363084711816f0f06553ca368bb10446316c610546da6b65892711c16f03021fcc3958b65165a2bb43c186c12c362fd464a8c0b0da21b4c789967d22fe2a6c4968e5b04a2310a64ad54f12fd130e50796128837130c09b8eb31736010c60987db2cca3ed420d869f11c6598430d8bb1034a346c03d843917ad106e75980430fb630642618fb5026e59945cd8c131c462f5c68d8ff917622aa4556841b248e598446e89bb1d86302c3368c6f10e63c0429e8bc5192a320c5c14c9587a20dd41b980e705ba) (ReplayFast.packedGroup 6 0x55f430d4043955226ec6b04013852a010c00987d70faa356c6098529210e2eac6078c1118ce304a294cc11181e14a46338baa8a53481491e8b7d079230ea14aceb31832004c14a8d5b00861f5c13d8529290a34da6e1c72b1b8552165d88c1d1202574ca36cc4f0d4a449e63688de9b8732ac53887469a6f14a40098eb3183a306414a8d5b00861f5c13d8901290a103ca8f849c94db178c84645299d6630640098c1d105a0a545d8946d1ab6010c3ea91270fe6313c6e1862f244e4b7c8da80ed0a5213246778a6d1a6e1b0476f88ef17ae112c75f4dc3989e06043f986ef17062d945968aed118e1e0c3248bf501ba1cac2f18dc3098220b4af58a2514ba29d47108d4110c60bd4194892b255624daaf5c3bb01ba336c6988dcb256e383aae9cbd708221272893cd5b0d323acc60c8013183a0a5402187d704f61f5409b912711c6103ca1c849cab8724a44f555a79e1217842d387e8aadf0af49ce55558d4650e446e55358622084c13c508da082423269bc7831a6d542622d90e2a8db0a546ad804300261f5c13d87d51d66306460e8bb128da103ca848901093a31b4a8f449d905a1cac5d88b2d15da2f5c229833f1dbe2aa455389af1cb6269c4e38d4115121274a9083f3018a080c17d8911130a266412d91711d1d547ea1c95178d46236aa84c82d00a21e0c34c863d2a121fcc46b8c4f18da07c40d28bd70e5205442db83d51e922f12a84c699105a1cac09b912725be50e45fa8bd7067e3b7ca56d107155151b60098eb31ab651b44809485189e1a9446f548591ba356aa36c013183a306441680430faa1f5c0288d5b0f061a6431e946d0fe6313c40c948517ae3b7c69bcaa915563cbc72d8ef91a6d52160b7897f0dc61b94b0494798586102aa36cd5b0d32238aa20c2e905ca0a7a9fbc6cd27f54fc607992269a6f21842db87830e5620b47398d36a7cb0ef45d6432f9032027c19794070fde16b442552a588a6104419f9628852b3acc9528c1900263074416872b1ab6010c3ea87d70f06417c4808699240a01dc03a93e52cc254d45eb87f31dbe2aa47978749042e0a52952c04300261f543eb8d5b20be4a944804fc582de3f1462d4295887e1e0caee95c30d8238c403b9661087e0dcc1bc829501d606644eb86670fca08529f2c69900ee598403a94ad18b625fc18982c50dc61b949fb52a5a47a481634c8c4f026e4814471523d8c7a0f6c07881f11f8d481634c9337248e235c893c5d52c85433e471950f01e2313a843c90120bf4fc499b5055846e01ea09ec9a501ea58ec09e941ca0230d743a54fb583823022707c06914761a426b7cc1f2b622f626b6c19f03420dd26adc0430f06004cad34a5997e607045fb4a399ade236a4d2c63726e104f6a04813c910b2034abd477b84820844711468f89e625aa304c2bd081517ee43f95d31a5516fe19f899a8807034470543b7856a101214ec34520bd063634f8d7a8277006482a41279a5a34c42fd89e281232494b124013802604ec3e880430f06202c09b829d1d6630646098be70e56049c1db8bd7031a100c5548aa7155e396c4e3891f0c122ec42df8bf511c63c4446d861b08a6442c43988f7034a054c605807b1c1e472c29e8a6d170603240484609901604dcb309337110a590a2dfc33f220d100e1db8a58831b1a7c2018bf4824f04ec3e88eb317ce010c609829d0026202c3c1812717ea06345eb840314b22a9c4e386650cc6054c2a796611762114c8854403897e2d9457688c7109a19b463786990592302c7fc8aa9154e2ab479a8fa11d86182486686f9031620120c6c18d2c910ede405813708060edc03b80792c8621d4a50440398de196c1cf429d80263acc7da41e583d203820c6c33510164f5421c93e4824f202c09b869f0cca198c4718e3111b6186c2a788730d7255bc21c950682472f3c19f8ba881631b345ef40138162010c09d87d10f06004c7598aed165a2d9460c8c1317ce308439584ed0246302c0938bd709de03047fc8aa9154e3cbc6c58e5b19fe271c14e8e730b7247dc315841f2292411441c892d1762310c0db94de818313bc336941d059203045548aa7155a362c72d8cff1d8647dc31588cf0df220e40d8818c818313bc39584ed11ce23ac7f892a510720a744988a25148225542df86f901820794843429d9a5a33fc2dc8420824f3acc0918c0b0f0604ec3e88be70162308460c804318261cac2768b65165a2bb4009812715522a9c7978d8b1cb633fc73985b920220a7482291f71b8238d45d888390bde3ebc52d892f1256242c49b81fb035a29b4a958fed19210a76336941d119e203c19a840f27c9049e0918eb3002602c409d87d10086239c475882b0896049c0bb83cb24223fb4a0e952b1ab6075404886470c25049e80a947914da203c7dc8557283a48f2091c78302761f447598be70162308460c804318261cac2768b6515da004c2fa86490dde05cc277812317ae3fe45548aa71e5e26bc6c58e5b19fe271c73985b91a8a35e4124882b083e1dec6e08e350c562ec4aaa889b020232748868bc51f4a06241d18d6d08960e82091c13b0fa23acc5f38c190086004c27786952aca05cc3c180b118261cac2768b6515da356c20181231552362c72d8d451af24044124882b1c6a18ac0808c9d178a5a0c80a8613074229b414e83cb27223d6c3f295168247)) (q (ReplayFast.packedGroup 6 0x31460198c1117a2004c5ca8417153239d20dec0131de61f4c3958a470dde00cc3c1951503822ca45b08bf329aa2f94a5e95b5097e39ac5e19677068a289452e8aa721665264ad681bd0ffe172c41c8c50ab6b228400954018a9e1a5c3314ef3802600cca8a872b11422ade0e095fe948f00cc00987832b6a30545fb86cb0fa65002365cc0d0bc61cac60f8b6916622bc45f484bf09de17147708ef3148e1b2c36789f513e634b46598cad0e8e56b416b8ab6a80356d46068c150066307c5ec8013173a2284a0056ad91422f1aa42c015290957fe5cc8bc32cee26e478055ef97e657bc5c755b58066004caa0c7012a2b57fc5ea5317a62e2f846088bef180a52c4a598e3ea62f29640e095b517ca52fc63f470191425b2c52c81c115d22d8460494bf2d862f0a019c0130f9a1f043e780570e022f4c5cb80332a82530414188a117822c1cad7845f068a2dfc55483b313764c5a019c701183600cc00987c10f9e18565d68b5d164a2b945cb8bd310ee57e41dc86148067004c3e08701181e1f345f18bf1097e306c3e78b9717a6015c3c1951511f222845e0845f00660f7c31f965f0cda199439180cd03de541c0a6565f9c22353cb09553da166269c916403397a60d145bf83b3020e00cc98b55158e0252a660d95f117a641a6a6091d491cb13bc6068c150e562e7445096bf178d1c0638080130f82305439587cd0f9e2284b2f470180261f343e780570f822394aa0870117a252cc141951511422c1a380c7cf0f821f34395870117162f245e784ef0d9a22845da96bd1fe51c0602b828311422c1c3808b8d17be02c4a7d8b748e03114c277906917122db45c983451fc21c02834c4ef0e5652a4b2b8bbd1d071b34a7d4b0781ea0f7c31c8b0698cb397c1c84abf9d062972472c0130f8223945e887c10f9a2f8427787cf172a1e0c4508bbf08be0d141298f011e8a26e4415913091cb004c3e6953d0f821f3c3c1872b18ca23945668b4517162f2ca698b0d17922e8483284ef097e59d41dc8427144639ac999868b2cf1239639587cf0f9a23945c685bf20d22e8a472c7cf24921cac47c8783097e178c450913911ca269ca4c863f153616dc55f9582a4932b545a68b15171e2e9457d83b908a61852632c0132a7a1cac3e687cf00ae1e0c4509249176a2e2c5e594d31792094c5b184ef097e49443ba8b73020229741ef863f029a336c632524980261f3ca9e87cd11421cac3c1924917b6562c5db85e32a6e26e2924c4530e5623e427795172d925ad441592491da22e245b6834524ed40be4ee89a89da312fc27784530e5652a48178ed113ea27cc4fe8ac91a5a336c66b8cb31ad6247c7f096750b724a6c0de96baa953595c5b8524987be18fcb5696810d3607c439148e58e561f3c3c184ef249212fc2f18e6b2d66266c4728a171bae2e1a924cb8f1772556c5d294dd29522dda472c5e3097e1cac3c1902f13ea27cc6968cdb208232cc6b58d770b721d1c7088b05167a56b41288dc10d1a23244729248ad672dbc5b6833f0446266c5278cacad5b1cac27796ad21f6178c5dc96b727d2299464c89c115565acc7f856ad8e5635645c796ad1771356625f837506e6034410b8d58ad9752c4b60d4b323a954f600987cd2a7a5b1439587cf2c222284b6096c72d93178ca8b5611ac2202c48ea56c788a6363e2778d8ead8b2f2c5e48bcf11625ae2b61d3c11fe15b065c98bed177a13bc2f196acad7f350cb5ece5d27d15aee395825109de592c9f48771168220dc631553d80261f043e794b1172a2f44009953d153626ec7808e749da3012422f83b31da15ae63668c7ead63336cb588e10ac872a6c46655418d2a33bc31895412c86185ab5bd56b17955ac6b588604ad6b3d0c6bc56b397962ee4aad8345072618844ba45478d2e151c331565f97b22fa45ce965f178d545e5ed8bb92cbe2e3a412c8252a2d5ac60c98e0ead5f32746a256ad868a3df49f4452981be14a2917c10b01ae48baa41c345082e4a542269482ad5708f43af56a997aa385c5c556a7982e5a965e18f0117312b0e11d8ac28aa3026c00e855102f219aab51c3c916dd5a868d7866519ab0ba40cd807a85e7121c24482f3035e3352b4fcbb9173e37245b8569dacc2153c3f456518ad65942b4dcbab0e562eb2b4cc2372bb95a5e2088baead2b16c42d684ab012d5a3e92c87e10d365a3ab49c8152d23553c9f38662ad1f05a4333568d83e21c8279fce3116b63cfab45c2dd18b93cfe2ab8e311e7e519ab44c5551575587692c961cad0f13d4b42c4f319395a0663582df088d59fe0e481d3029d59f63fa9294a087232c4678417208559ee60b8c0f2be21fd44655677a9aa54dc5e14c7d8a9e31f2b37c5850cc559965fb8dcb1765574eae98c18acbf13bcb2bcf0119364fa2b24c68317e1590e0e295069ab72f4c5e084171ab558965e5955b20362ee2b0ed3dd2bef1fac2c8875e904731bc411933cabd73ee4a7355d39e022f12898c41719fe271c94a83f30fe644c2a9bc34513c53cee5ae8f3b1691547e0868b5ea90b005c00c8a3ca40b2f846078fd917dd16fe5ed8ba30bc616fa843cbd31792534c6e04e7b97e256b45ed4d5b868a0fd269bd5370cca541c30d4c678aae39ea58fc075163d29c694a88b08faf342c5e742f599323be44188d9705ea218a294c0d714e106c60d881ea852b) (q (ReplayFast.packedGroup 6 0x4b7e1418bcb17925ae45e741138066004c3c193b32b6a4b7c08987d307ba50ac5e98bf1181e301c5e08be32982117c25f85c50bc634fc5548aad1e6a3c9c6c58ec30c0a146caec9289a1121bf40688047251150ae13d90f482274b7cada801300664ecc06087830fb2044c2828bd317e2303c5e08b97068a117c6038b5d164a2b94a6094f10bc62aa45568f351316362c4d38ec3207e422470f872d0e5e042c483892506560eb4882804d04420a3a96fd5b5002600cc0608bd5182e3044089872b0fa64b7c5f253b391ea1a6470488db248e15e4b3750f5a7660d4482f88f521ea42b65f094b3215a2fba87ac82d250e2f2487a8bcea50f20b43958edf15523cbc7938d8b1cb63cecb258e7b0ee21dcc667928701622edcb43902aa50f3c9c79784bf195a476c3a382d703fa0d1494389a6a76703045ea8c1117ca1cac96fc0c117e659dc5128fd9297e456647a905ea2a7178c6c751478d9a3b8287ad3eb2b59044e00980330182417c47a811311420936126905b97a22e2cb018bb4849b09346028b932c062ef2126ce3d18a20934779c82d0d9a454a71ecb9521f62e244168edf0e56415a126c24d18a352cc5df8525868a094c233c3ad1cc509363c187f90fee09341298f01137a32646a0424d8e562ee45648b41161220b42298edf0d9a178c9ff8f2115522ab412684f31b16269c7619089017e441462c411397aa304439588a12bfd0306479949518de5112019c01308ce03045e9803325721f24b59811308322eb2089cc51006700cc0608c1b08ce305c5e98013181e1fd42928113175a331c54a8cd729823fe2292c6950c625acc29291e7026e160ca8c95628227119c089963b08cd34de5f88c1b2be24e3a573c2691781119e0608bf108ce2eb401980c117a6004c5738ef3181d2b9e0608c1b17a600cc60b8b5d164a2b9400987830fea331c54d8f2f1e6a0a143e98be3097e44643a382250bc64e3c94686050d1a035c93f44678066004c5738467257258fa233c0c117e2303c009803317a6306cada8bc108ce1f4c5f184bf182e1fd41a28b5d164a2b943c185e321662c4c396872f264a520c8fa9295106a06ec54d893b1e6a242c05b860488cf306c60b8c0f0fea119c5cb4ae781822f4cada8bc108be00cc0098c072be22b9c71e92f929e12b9e0608bd32b6a2f0422f8033183659ec54a8cd729e106f61d383bf16e1030600980c10f921f1c95c81bd00661e0c57396b31142416a573c01301821f240de80332a4600cc0de801301824ae43e387c90f065534a8685e315ce34dc7798acd168a2c345c58bc9105a2c4c1dc84270d962b1c3f987fd0ff61d7cb3c8217135e4562779c7c9050934de2f18899067e2b345a28b0d17162f244168b1307722b1c6bc87fd0ff6396cb3c4ae78bc62e848a58b8717462b145828b3d082e56c422993252b7613bc5548aa71e8e1ff43fd868d1b16396c4d389c7125e18a48f6873107ea02f448546cb9efa35e2060c013006606f436580c10fa65394292c69525be149493d8cef038a34da1c1c21d05e5030600986cb0066030460f8c1517d21cac2778a8914ba4fac6968c0d1ce65aca060c1bd2b6a44e401995150d96004c3c18ae7018230445f08bbf29d6301422f93eb0706225c6bc40c183822f0c5d794bf018210747f88665154e349e0a9942a95cf1a54b598d3723ce40ea060cae916522d845f294bf01823022365c01321ea1f4c0de80330f06192436586ef27661bbc3c18ae6870713bc5df8b5916422b84ad98aa916260e0a573cae703822fbc5f085e31de52b9ea8a8ae916c22fcca6a8c1117ca2ebc39584bf08a60cfc82090b31a4e526455388010ad21a348a38ae6ab575434a9195ab2a2957ee5788b69183e30545f4959f1b9956ae0e082851755567e4168c1ea9d720b46084a57950e0adc04f8a56a813026cacf53b395e22da460f8c1517ee2fa44168dcc9a4f5454ac18a9b152a3cbc66b8dc5067e269c69394d49b8b37145d55317acca2e12905c58510511b2e98b8c150d962fda87ac033037a56d4a8695fb0382482a2a8c23d21e906f662896b5037a044e00983dd0fa600cc08991e72abe04dc33184cd10521844a04411380261f4c1ee8033163e154408995fd045a532445c86130d3a50749ab95ab2b1253acb404113822603bc9d9941c8aa32b3c2a88500a417482c5e856b5837a58ee01987d9002658ec09b84d310520bac45d9356ac7700cc00987d90c6a5accb1d86130c32014c34e941d01de22ecb5a837326ae0b7cad3960d0fde14c42aa8502ad6b0bac118960d2bf95ace34a96b18c62184aaf7d5ef179558fe3e388bb116622e438d954f0cc61c7c2b9c5a10ae6177a0dec1bd18a300cc6284f1f9e3e1dda628c01311421f243e38057257222ec45c963f0e3658c43af823527ea15542a78c5100f6026404a8d6d01d605b49bf95f78236033a956c82d2649314642595f6948f396c6c58bed0d9a47da0deca47037a2fdc60a8033183e2da457886ef00261e0c324882d1b9a2fa43e98c509b9b178c25f95ad1b9a29743fc87f72d6131460198013114258120dec1bd17de178c0198c1100261e0c62887d317c23bce2778edb16261b8477943839b16396ca2b862907061dda779c82d17a22d645908ae12ac2105c9928edf2b763d1c3fe87fb15522a9c3468e5b138e24ac3bb92ad07e5) (ReplayFast.packedGroup 6 0x2df45f0844d075e178c083834509de11ba2dfc64911ca1bbc01988f9118a18ec31f95a30b7e2dfc5e08be3082e11341d783450bc6323425f89b91376597c66d8cff138e278c4ea868d0c0a356c8d583f30e5e035417945bf91f2231431f85bf19aa199433687112c7655341d79016aa9b2b245a08b092a99405e68595bb154220ac48f8893063e405ab1dcabd15fa2cd4aa645bf8e5623e4462863f0c76229c89c85bf173e2dbcb08c5e32b6516fe20b85bf074a2dc45648b41161257b622991028b7f105c39580252bda03741b289b1135632649e185beabdb2bf459a8b7508a6063c72d93c2ab472fc456a8b4d17de2ddcab58bb917b61cac20b8345075e1e2464689b91a5a33fc4e385b91a162cae8d58b2b07e9550610b8caca81757b460453efabde2fc25adc66b16b615dca0593ef0d7d400e1a292431e01239680188e5114255045ec8bf7182a567c5e395a30e560d14a564fb5981a30147da8c06a007239460d967b152a335c8014b6b96d6225c79c50039142400aaa0c8e52a81296652c8beeabe7269c0c755c1831e26ec6f75103877603744e5d155031d23964729103179e30346038c050e56105c5f685e3114219945de8153068a272c7aa55b3868a278c4dc8d60aa9b178c3958d0b2b76475454d883710721b8479a89a7127617fc1a5834d2581548e2f191959ff241045535123938e448a881d103183657c443b91952c253356834837506ee540466a551985d201ea881d10317b22fdc60a94c30e56178c7fc94e59552269ca3dc3452d59440e472910311622284944c66502a6439a881c8e5109a548c450866502a6440c5668b452511440eb6094e5082e342c8818f54a1cf1a0ca96956b068a365420b90e6a787178c3958975191e12fc3c495ad29321d1c41593c2a0d3032c0cc80fa91cb2d6ca05866d20d223946068c0517da2f3c3eb872b15363cd48838123068a2ef41e98c96a0d319b48344c979136325c1ba52df96be1892472c84d0cda2394450952325be5464a9148e5909a553433695232b6623941ef83e1050523964728b5b0cda00cc4508f052b820a0ca3d8051249614d42e888890a060aa400f8244ab832d6ca05837506e6069c35f85850aee19aca8380992b6b16443f7554d8cda548caa695b3959a2d145ec8bd10d9a4f047c3c8a11fe53a0ead8833f1d063e1aad8d5e91765553633688a12a9955feb639610aa474c8c5e54e9daaba3a727c3d4c3122e2e12741d583220e2a6a472c66d109a00cc47290691142548c8348e831f0e30345c98bbd0fae45cc7804f8785060f7c7c3554da64651ec320951891cb2314450906911ca3a0ca91cacd168a2f2c5ec8bd1176a43ec5e74e83a0d2548c6068c051d062fb2a91d32328f63e34a8cd5e9178e530ca8bd5c1170953965648b4127824972a6bc72b097e4882a3dd069264645ec1a2947b182a1cacabf547bac225b0439584bf0bc64882991d5e917ed23964729068a5bf2b345a292dea0d32f4c8348c1a91cb23946068c0517da2f3c741cbbd0fae1cac2f18e8291cb23943208f87159a2d145e592df97b24a265e88bb521f74f046ca4f879b0257a45788b3116d230545e38b9d29861cac96183451f0e3b8a741c34524c136065fb8b8f1d062dda472c8e52d8a2f42472cd8111ca2fa26c0d14322f65b041a2961108a63604b6387f3082e43ecb1489bb1e0145ee5db96b9177d450e5e58bef0e56545a889cfb90d7e15f444a50d18f2e2e5245fd4c32ad900ce0098033022638a434f88bf0c2e19943098199189e04da832cb9917aa305c6088baf21a25a9276acbab1eae2e1a2fdd4d717e5044e0098033022617ec6f4c8f50d32444a2fdc0330026044c1b6c7c10f921f1c3c1836d2a1a254c416828317162f245e784ef0d9a17146f4436d916609368a18825248d044e00980330226093447a86991c12236c2fd82ed1e2211040cd81a10cce1c942aa836d0bbd39eea3d8c06951b580ca86424dab6a044c89c803300261e0c126827b0fa61f3c1578e7b17a62b945928b5d17e2303c5e08bad180e2f8c22f85e31a862c4c5548aab155e3cbc79a89af1376269c77c891f08220e9481f929b25ba4b3c9918a8c9cf744e41578e7b17a22f845f78c05177e117c8a94e7b918e192405842af982e2fcc608872b29c90936ada811300260abc3e68e7b049a254a73dd2df182d0abe08982af17a6303c5cb8bad2982346a545cbd117562fbc6028b7d08a64212536cf351e4e362c76186052512146a058c72b105a2a2c5368e7b016212fc2e28ed49cf7451c5d14a6d95ba2d546e68bde81632f240588a6c95172fb49f58e7a92a70a0c5e94023909a1caca8c937705062b345a294d3161a2e2c8328bcf105a1b341958f2109e613d44a98023081e238c3f996a922f63a02011c32b07721b344168a8b0d0a1a040114a8b86560ee4366882d0e5657cc99084c10047548c54594550ff2008aa91c3430682239c4858aa9125e1fe48ba495387721b343368c6f2be6245c99082c9098224bc4938953009a0a3c4c4898719b6335c6b58c7525e2043c8445519909a55327a8c8f50d323d42a72d4bf297a4cb2910d2210bfd4b7e0898013055e1f345ea8c11175e2e64a6a90478e56411a157c03300261f6447992df055e1a642fd88daa5bf004c01987d911e6044cb358d7b0cda4b7a9d9c4bf1445))))) (q (q (q (ReplayFast.packedGroup 6 0xe941d78b6e9c9b23e431d85db118a1c9c38f8eab03e2553c28ccca71ac60b8c44a439d88de00cc1ce8bd918362fdc60685e30a32530caae8ff91b1e2aa45f489bb1b16189427984f511422f1c1a28e331e0239345c28b9d11fe3e32726c5e316d22cc457883451c663c047268b85173a0e8c11d8f8d00a20aa44418d7c8a330e745fb85e3183630345988af117b211bc39b864917660cfca61955d1ff22aa455390751b16269c4e3868500da1cc4399910b017a443a228c82b10cd113e208833f0bc607a406e83bb210a36ec88b8451089e26ac4d98d311ad63b0c4e98f1b091e310c19490d4873b52a41ce948b0a322f2c5e788b117922f543668e3e8a3300cc79f948b114211bc28c940b25130f749a9451988de0e7479f948b11421464944548b9e7e0e742378033278720243ac875b2a4e08f411a93f49e7f22849e1839d291644e49448f3f15ba2c745aa8ba9177a2f7c60485e308a60e945899457031d3cfe3418f3f2b054f0e1ce846f006622849e1548b979e22c4ac186cd1536362c84353c3a7862f3ca698bc9176a51ee22c8d8ea7870a0c96cc8090eb21d6ca938239045e4fd237fd5270eb1146601985e30d06342c54d8a9d153e3cd44dd8f271df23b0c6828aef095a1d743ac823b0fe6562cb5284ef0b8a1e3c946851914a221a437f8f3b0652522a6e4c23519493686a938b5bab3656d21cec46f00660e746e48b5b179e22c44508cd58d9a534c9d28ff296b700cc237839d1b92335432083df118a228447f935316b6054c0578bbd1726105c7aa95b71e0102be3418d0b15363cd440480ae99ab0e746d083d319aa2d6e5ad86649b4300cc237839d1b92467496c8bbd082e114c1a28da124594b663418d0b1e7f2a5466b925c9b932f2c5f684531a7e2aa44dd8dc907be2284741d3532bc937265f68bcb1b3e36041e99352873b3e1c1418f3f11fe3e3485388a1233a44e48f586832b063a0c54d8aa1112e3cd448f8dc907393e1e5e788b12b061b3454a8cd71f0d3cfe23780330506048c32083e100a23e344048f3f29ce1d6c28182390a6e21e444487eb0b464f3a944cbed264619b49444123a14e467496c812323d54b663418e831012225c3ac84ad1e6d47ae20b8add163a2d54af68ba8a33b2dec34195e8a14f2fb45d28b7708a6472c8538d3ea277085c89d4f379e6e560a72cd22d16f5367eab58bb916ee0ebc5f68bb916ee4674472cd21245911be2378bf70bc6306c60a872b17b223940198d9f29ca35ba6cfcc15183623e467e8be928f616fe2f1872b0b7d33f647c863b118a367c7554ab7868a0e94ae0446f99fa2adc2f18c0f17a2105c2378c1116b22b8432494eb2ac223a499295bb15522a9c3fd87fd0d1a271c489893312ce266473a8d5b93760d147aa89a707e6460439e8259273d2ade23794e319fa11bc55b8d5b15ca2c945ae8c1717c61fd42f1879b097e4e3c94a868d0d162a6c7978f3522321d1c30288990e5a1cbc2b89295152a271420b844d29060fcc05b92d89ab722843958ab719fa11bc0e08e59178647ac5f28417068a12fc3c4953c956f11bc47280331ab62adc60b88a10fea4a54550891f0c762f041348b9707c20144ad188c4956f22846ad88e50c7611bc01993c3156e0144ad1d54d07ff1c541ff8538aa9b198c3328445019a553255bc72b156d553631d80511ef61c7429c53c39ab6239431d846f006623141f083df2b55356e2378d5b182e2dfc3fa8417119a2a6c4dd922d20e549d620b833f220548b61a283af1be1356e4508d5a9cb30704a6a4d5b8e5639643958cfd08de356c1ee8ab69cb3239431d8cfd08de00cc4628d5b00663354332866b0e2a12a6222852f095216a42814d5b8bc644e44d38a9b252a1fd45c08bc31d1a2eba67ec46f2b1d185627285b70a5d11be45088e508de33f41d180330c2a2f4c5e894d3176a1cac6ad863f07be0f846cf8ba122722e2c72c8bc89ab72f4c0198b731ab62f2431d8eaa9ab712fc2778b631bc22e2c51283dd19b6375c5d0461588de0e8c6ad8bc1089a0d149168c8d16fe0f7c1f08614a45b105c6d0c9b9137633fc91688cc9ab723942378cfd074600cc6ad8ae116422d645df844d068a36841ef83e117562e547808ed19376063a6d0c3a30bc636845be8107191a26fc4ee862909de3aac5f04da18c7618fc5f08b7d09de49d46464d5b91ca11bc768872b19fa23e401985e31ab60f7c1f0913913c626e452e8d9f2786562a6cfc8f90bb6367c38f814524960ffe29b84a507fd356e2f183a311f200cc7558da11ab53aae47c85db0e4e1c7c0d1954f03e6026c75592e3901e2252768c8e508de33f401988f90c7618fc6ad83a30bc63686229924922720d141ee8bb71712368476852498bc61cac4f189b914ba32349e18bb699fb2f2c5f7954d1796568c20b83a311f21bbc5dc956b068a492497185db0e3e19b467e524997de2f2c1ef83e1249133f65bb8c8d19fa26e2ad1cbef0dde18ec31f92e32a9b0f4c1eb9248a5c71924ad1446f91ca00cc2378bd317962f44a6988f9118a18ec5e4863f16e60154971954191422ed2971c78909de1cac0838de116c649445128b8b049234b4aa082a4a02f0efc9714f7d8e8a0da26adcb71068a356a237c8a108dd356e3958b750bc616fe7be93c288df239401988f9118a18fc31d86ef0c92568c2df8c0f177e) (ReplayFast.packedGroup 6 0x457c8314a6d9036236a4c3cc211b3a2eca1cec80929cd0abe6ce8ba4827302dc85e4023873a3d44011403397be2e8c8e58b7480470e7409c88c70066192401185fb055e261c5468bd317e2301c43b94c117c6303c6d085c50bc653c43cd84bf07be2aa45368aac951b04e41ce80230c9200cc46385fb055e22844c38a8d105a0d4476f8aa91e4e396c72c878f148e50ac87a82930e5612fc73491da9cb320b45db8be118f23e749434da182720e740118987006617ec45388a112a52a365e58bcf1792451c5e849879e12305a157d0dd023e0abc0588bd315ca2c945f88c07175a21dca608be3181e178c10c94f10b8a12fc3cd8aa91e6a3c9c6c58c570c0a146c71a8f92816342b47ce80b0855f0abc5d745fb90221d64254cda10eb5008e09c839d0066008c82f8a570bf60f7c2548c6f11b223541ba837301ce0b741188c5d0fd602549bd45fb80660e740118a570a0a04e445385fb1142254c5e98bcf29a62dcc5da882d0d9a3dcc9fd495388a60bd4a788bf129822f0455485e31b16576217ac82d1dbe114c55489bb27de20b476f8aaf123e2ab47618aa915564a8c4dd8e591b16178c9098e5b137620b4366908926361a1483d8625123213d42798c5103d248b47108103177e1cac3c289a706962d7c485832505ea24bc16c848a8bf730245ea8ae91652305c5f994d5170252fc608872b03d23fe45548aad1e6a362c4d38ec3207e18941a5834d0dfa3c6c27989072731008e1ce81390066008c40887590eb6135410b95a707020cbc320950d154a1fac3f7882b0b5a48d429b804711420a0c5e78b8b176a1b3419593fb19ae254c9bb83b90f22261c147438190221d643ad8217095a17ec1c08a8d214e452c41684531cf50e065e58bcf29a62dcc5d086cd01ba0eec6eb8d91144219b44da8380951b20443ac875b042e12b445090a71dbe2aa479a89af1b16538c6eb8b7108223a3a011c505073a04e401993f9065e59aca86828312a62e2c3c28a8d00454fe609c90dd9516228489c93f908a6429ca788aa9155e178c4d3891f0e5653622fdc5fb17a9295e408806b0eb50cbe19788110eb21d6c26a823918de5a82197c3e10c8222840288f8d09521a8c3528c6f11b2235419794232b4e295c29c84450fdd3c266048bd529aa5b1c5f24e8388a63b7c86e910a9bdf26ec1ef8e82895319043318f09095114b64dd9139174a2ee42968a471bde37545ed81011e05538e5d48b6f173e041c8445401abb22f029f7cb77245a2ee2951cedf155a3b0c5548e5b1b1626ec9518e599cb22ef2951c5e30d9a4224977907b0df2189448c85bd03d231465bf8b7116fa1e14b428d96855f2f5419f82ae8bf7114c2fd452d974a4174b12429398a22e5209cc39d006623cc9de80ff9142202c47988dd1af631bc16f8c5d0d32538c1728fd30a06223442082e9254603fc7c6864104ee231429a8139027e1fbc10a865f019e00fa07fc8f31af6202c46e8c6f05be317495180c122721a64a7182e51fa6140c174840f0d4a19b407f93f908a61fbc32f8283111a20ac44a8c5d0a5a0e8c45e85350526085401f80cf02024fbcb1494011e6a26ec44b838d2d3d14b6462852d0551538e35186a518de34ac46e82e5291722547e985dca80352b447453f9979e534c5b993f917694fbe5dc8bed174a2ddc836d06d1a423f229dec825103632c264dcc9b0eed4d669ac87970f1e2e629accbe50f222e3296cc23b2bb937ce2f78df2a46308d49ac50858ede0e4a523c82d0f1e291a63dd5a90ad6383a54cc0dd075231ea237c64127790e762378033073a2a645ec8c1b17ee178c84292312b3e3b7c55489bb2d5a4b1e9168f01170a2e741ef9352a463306c47c8e4d114236cc5f48bc7170a4a245b18b9ca10b2a6484288a117b22ecc208833f17ee178c60d8b31178e11341d2922f1ade08645548aaf135e269c48f8a2725ba240a891d2d921d1389e31f911695332284237839d153248c40198e2717a62f545da882d08b223a455489bb1cb64a245c587911cfb094c1d68e7d1cd1389e019846f073a2a64918928927de114c8918bc1182e2e5c1a2826913a627448988cd71c4d448e229912311320d141a5834d2bfe2b245a08b09171220b43c893252b763d1c3fd87fd0d1a24ac2798904a247114c891882b105a44c44dc96a4a247105c8915231806639349e1513b88a6105c4ea8a9b1552121c94a88e9063e1fcc9184db38c7e0f7c4624ab781ba3cd44d78dd722760daa54cc8a1210a0e74237913915322b345a28bd3161a534c5d08bb508b2500254cc0331532105c89c8ae5164a2d745f88bad1782443c43b8285074a2dfc55b818f0c7e0f8408089af1d1e0d9410b80d10eb6052c0f892589533105c89c86ef006619246d985e329162ebc5628b05167a2e7c4168a991dbe4c94add8b8715521fcc3fd87fd0cda1a344d3875b1c6224ac3988733045e4b1c526548b8c921bbc6d985e3082e44e4229948b105a448e76f95bb154e19b4891548b95d22ca45b094011785502e5b88abd15fa2cd4a00c3a5031e26ec4d382d3263936ce20b8ad5169a2c545d28bb92ad62fcc4168db3074a063c992856f135e1ff4aa352758e4a58e43335085873a421423750e990121d643ad952721d142160198e4d2109445e1f088c4a21f114c93a508590124b64a0087590eb6136c5528c5c9e7f)) (q (ReplayFast.packedGroup 6 0x396c66b8747294a4aac978914e89630bc45a28acd161a2f647068bc909de3f649968713144a362c1a0834319b62aa494688eb08ba24546218a07120e150c258896a9c1b0d447068bd5105a239c74ecaa9134e228489c4e0d8c762f641788b45159a2c341a888f91b361f343f988c518922a6c54a89a719ae0d0489c834311d60f641eb845d10122dcc5c58b5f17a21e2c9324073822600bc3608e0d11ea1a6446d88df05da103c1a88441034206940398f871d3a3e1c2f1833f113a278c4e08aa721462284229908d2d490f8e46288a107c5428e23788a108a653b4846c82d11e13e1e5f98453105a23c45548aaf1376396c48f91d3171e3e1c5ed90598f1e35e27c3c46f11424fba039c8f500e53cde31d92329c1b044c01786c11c193a7619f85e319ba4234a5e4e0d8dde1924a9180b09b3723e43e685db1b352cae6dd8b7c893b0ccc24e40b1867e2d3456a8bf70822475422991f51ff215bc5538cff138e2caa017c1130d8219240178897113202c45928c0717e22b945e9841110ee3fe49908aa9154e362c4e390890c4a0fd41f9849f22be460410590629697225c8518c1e951720b45c0444f8f82448a091ce3b1f9102c639588970d820d440588bd12b464ef47c38bd881630d4409182830e56192422788c71516569c05887c90bf502c60588c1095170d441418a8b0f920e02227c3510506225c706872b0d82113cad38453169641646044b4b8e56225c5a58d8f17d1113e44c8351089e46745a591ea82471cac44b835102464ef4ab5966a82470d4470682830f9e048cad39123182a55fc602412386a22a2c0918e9c9c1b2f2c5f68283214e114cad38d8f17b52d2e44b83510d06560c79b91c9153600ac79a8d8b1c1a1892296cb85178e10445a5402f822600bc5f885e317a61b048ca44b5802a006425a402f82261b04017852d29a6568e5ea88a1105a2d145668e39176a11641d293fb155226ec6c592cf07160e3431292fd84b2095c97e452d822600bcad1852cab4f190402887d320321bac0ea81cb1ef555d600a8019002e299a83cc3a507762dc2227cc0d15e22da460f8b31089e2e12296c6c106a22fcc2298ff9214e2aa4557891f114214b225ac017150903fe1d28e8f06ca087483c402f822612d4360957517b22f2c47993bd17a203fc8438bc9144a12fc3c48c7f1a5a00ba07fd3bd0f9a03faabac1132aea568e36095229d3b3a746065575896a2fdcaba93bd91e61f049de557586a20a0cab5c7cf01fd558e63a8dc2a9cb1f24462511b8afe178225ac8c706a23e1c360833f096a2a362f189a7223512d619f86c10c922d345f68ad523aa3fe48fa84530cda15bc3448aa9154e269c67f89c70bde537c8d58153125619a44b085ab02c206b4375449d8f9e22321c4c0dd1bae0e241b44113951a008c60c811306a212d434c849d0e56304c89a91af1e225a8224eca8d096a008c5eb8bf50bc6306424e8c1325063074820882d154e3b7a24eca8d096a008c5eb8bf51832044ca728c1d17ae10441a882190939539634c8411067e178c47b85bf13362f9c4d585db1b761c7c31e8b82896b008ca7284b51841246e34d9258896b008c60c87330e621cac5eb8bf50bc62cb45b28aed0c9212d460e891b01be1a346df8ec692371ccc398872b12361ff4956491b88220cfcab1868b2a8e26ac229891aaac7104419f85e31b7a2a6c54a8f351b16271463a890b12ca265485e918102c206ec31344b58046304c5eb8bf50bc630645968b6515da202438992a51e6a26bcab184b501be1a3430144b588220cfcaa3868b2b7631d48ea88390dc212d2ab1c80900462f5c0898a8d254a26bc5fa8b6515da2cb48878b83073a0cfc1a882c91676519c5cd850322463f3631e85db1f99551e495892f120a25ec06b836506d20ee4114553d92ce4602a72c0231842008c5eb841117ea178c19f899b152a23343f989a708a658a286ecbd706a24372342c0df0d0a180a846c82d2119435681f94a5125a435406f8602a94b1fe41128caa951b0d445465495984217ec6094a8d8c92008c5468bd69ab7117c6ad53418bca4d02548c0271521440e213910284371e2c10d534ba0264d2a0bfc01b02fd39ae47a8e6a95330cf454c53558f864d52a49c819073d51d63c495ac8caf179432b4dada92636b2a22c8f7292a3cb4a225429871a043408594a4951f1e2c547513f877644fa9a0c02726814ba668892e883bf41ec0ef50ad814a42b2548d07b152137363cd8dcc84374ca410d43e5913e0f927e2cfc500f54f160bb93c485a700ec1694e0d807a3832a0bc8992bc143e603a8c9482ff50a40bf4e6b8c6243e2389c4f51cd50ffe38983fea7f31a54ab14dd180323742907c7e5241d4fc603c941680630b1401853218d0a4c8210cc35104314dee372968e84a31e2c1284f6f80f23dba9bbd47502954d8633790fe95470cfc551525d87d6497284fcdad213d4c2631993f0a5bf0cfcaba518d8bb64632951c69f0c2513fe2d784fea50f18449b051db894e4c222f9c2ed0be5451e87584c4a1eb0294053848ea1bb192454650ad83c21bcc96f46cf8d9e3e4e0f086f8906320c455a87729ea33674784cbad1cf730b45d74da188b620e44774a8d95da2cb460c8bf518162ec4a5b85e3067e10442298ff915522a9c5568d8b134e271c76190890e621ccca9091052302) (ReplayFast.packedGroup 6 0x2cfc6108381049a240440d875b26aa571a1c0c4f3138e2fd42f18b2d16ca2bb4609903f13c60d341a58905121624ac4b2841323020fdc16582ad091607845af436d847648c417ac2a9054a0c2c13c429397a62f0482b95ae822729749f440af80461b0405886490712225c0578b25180e2fc45728b5d17a62eb40898c1729523fe45548aa7155a2abc4dd8d8b138e3b0c48f90890c4a4c6c882849f11422f040858293181e367c5cb937d24f2242c209892e85271cbc942890b1256259420991811ea9044e06094a8815f0e2444b80230d8202c439580af17422f2c5e8811317aa20b476d88e717921f1c52b8bd911624e92089c8a108cd02be1c4872b112e008c05880af06da044c6f78c112ac230146c78be111420bd4149411380463fbc360811311421cac38188ff1132114c1c08c0d1ff244c4553438188a6226444b852515e22da45988bc71ade2d2c38992f515521f1ca2b8b8507463e2a1b6c023174a113c141969b06da17ecad383808a4b1ccc398872b112e105c34188cf15362a7c79a8d8b1d862bbc6888e0b1fb2484c81586f7016a4a7483540af80461b0438080c10226228439587030f82226444b880923b202bc5de8525172502be22987c1015e2bc45b48b31178e2e747fc8713075a24fea2b8aa88e07305449f8c048e032e9422793bd2d350e2601186c107122fc45e985e31ff22a9c450953717810e260588389174222845e58bcf168a2b34a6980230d822ed42338bd5105a11644778aa91b16396c8448e1f210e18945b984f509e6569c64e8b8b0f221dca233cbcb179e2d1456680230d8221340608bd911623fcc9e08bd10f8233521c4c8a100461b046c08389177a2e4ca08834508cd0e26058802307121c0c38089531bdf0db452b49539b0202c4011838912a61c0c3808fef1fda1b041498a8d1c7a3bcc3f993d72d39360605880230712254c38187011b02367e1ee80231fda0db411d923104f20a8498383729b0302c4011838912a61c0c38086c1151a0bd4a15878f1cb10bd6ad382f4951b5884b3b8aa68e07178c3609139209e4492380c95300461b0447f844f0e062a341ef95a70c8223143e387012c09340e5be95bf177d325e66d8cff13c6340c64b4b3f8d06178c6858a9b153e3cd46c589a71d8634445778e0b242632bc1a6834b220a1be448281e9128a0382597ce911ccd254e01186c112a6030489285e31d39254e45086c10e062a34ad38953178e2e7459f8e5f1e012a362298953181a454c5f44953951a0d144a947038e06545c5e34703a33a178c3818953aa5a4752381c345205e387a227cba917661a0cad8438980461b040588ba51ff22aa408980c107122fbc1b688a1137637bc9f743899142114c5f986c11fae1cdc7fc8aa9148e2f6c4a995a72ab5044e01186c11ff22aa45fb811317e629645238bdb0f8e22846f78d9e82272fb4011811317de1f049e18809073a1d643ad91d90dd613542658235047a36040ea81cb012601ec1ef864101ca052a089cbf7082e008c3608ff9154e271c67f8aa915aa2fb45a686492caa233499191490ade24cc49589991142258420b89bb08a62c5456a8bed1772439c1a28d5b23020fcc6f98203273d02c601781130162004c5eb833f17ea178c60c86c10822465439587310e66304c22788c70d324a0c408949518ce236c7fd87070e160a1495285371e6a26bc02883891705113e2298411067e2cb45b28aed184247d48ea8ff90ade1a345548aa7135e33fc4e391ab2a8d02c601790dc80e70f54a3f402f82261b0401786e50dc601cc44c80b117a64fcc39587310e662f446f48bd917962d145668b0d06a20f5c5ea882d11ce2aa455389af19fe109c6248ec71b7a39e42b7954687af383422740b191321b8c360835101621a6447a8e0911b6103c1768f11088206846bd83d717e23fe41428aa9135e36ec5bf863f1f1a51c21ebc8990e560f5c3818811156f1cac44b8c111db62f82381c8f51e6e2044a7588ed15520a144d78f8d16550f5e4088bee8163226437186e50dde1b0432480b107ae2b945ae811918360bc443b91d523ea23ac345868d154e33fc4e391ab2c4e24cc4cc873c87af192436086ef01621b8c1a8872b07ae113c7fc82850e062aa43e48d8b156e2c3e7ec8be8956f3fe45538cff252a1fcc3ac95272c15113e2278703aac22f84296c87d11d50f5e39586490d821bbc05883510886226444b86e30dca18ec5878ff9050a2aa455387d3135e33fc4e383d70e1e1c0c385852d156e10446dd8b8511420f849e64ab7883a4a543f987590eb6135491a84cb042e08e4117853706d201ec01f80d102da06aa296c7330e621cac44c8351182a55845ac8b2115c23044597841d18be46ac345954687af26bc3e9863b118a3e341d183d708a64234296841d156e502a846cc15083a2caa587c63b06a223e43e688c5161e0a5e404863b11f21f3446285db1b3622543ad801705c60a5c11f4b0f87461cac44c8c1516b22c84570910f22762c3c4dd8f8785a64a3a706c8091b3501ce08986c100e62fc4a918bd289631f3c88b4073822600bc37186e50d8201cca6993f305e22f2c1a8864909621a6447a88db11be0bb42208181034238345e48fd9145232644058bd5105a4162706c7f311ea2d145668b0d0c763cdc3948bd50b6e20b44088bd10f0a218453b8a731e5e))) (q (q (ReplayFast.packedGroup 6 0x3a663c582230e562d845748f2f1376396c3a592ab09723a620efc44f1d223024a5f9321182e1cac5b08ae90bc609ec77189d514862aa40ef94bd1f3a2f9431284bf219a28945148d2d19b627e43a38cad1bae145c16b915a83bf113ca5f8c171b422ca45748c091046141477988ef106e0cbc5c081e91fba46e421181de865f1f4cad3832e9de722847cc4ee396c22ba42f189bb1b163a7631284f509e63a6672c921e9d23113c5f88bed17de2fcc41686cd0f0a1cac5a68ad51c7a2aa44dd8e5b15124aac27991691cb30cf422c83a5285138f69fd91689c2b51b46c44def9e6a256c4d7913e9b3f00f401c803b24a13626aaa88da9047113c4118d81975a2eac9ba8bb29047113c7da882318362fdc5788b3116d2567c60a8c1f2986178c395878526423c8445884f509e6362c72d806d1a82327445082929a6f36f4573ccf91c0d25a62ab839491631cac2f187851e4213d45218a7715524c6c6d092f1126e47bc49548239f6a23fcac786831046303ca5994eb1d3236f2411c68315ce530460b89171b7a1fd469b8b7f15362f8c7c68e148987396c4dd833d259e269c2f685ef16be242c3b8882f1275113e45380af089e23cc4119338889f213471e8d9f1162113c2f184c3180a52cca588dbd122e2a6c5be8f351b162bbc9028625095a1f342e8864109ca14ba261c5e30b1221342618c0715ba2c745aa872b1b01130e2f186831b7a2a6c54a8f3518ae335c26148b1909a22844588b9f167a2b145d68ba517522eac87d8bb2916325a445086c11b12306c60a872b11613626426844f0bc636246f78c049b13178c6c4444f97e22fbc39588a1084e2fb458a8b4d15aa2ee4227833d1b2a116459f8ca90d122aa42f685ef135e03fa4b4c84d12d238f659e8ac5175a2e945d48bab17664f046ca908092d325a46cfcd9f182938361d289bb1b164b3c98e838d2a6618926cfcc1b0e562284458496992d2178c6cf8c05296637bea588d911b7a2df454d8a9f1e6a362c7618aef240a189437b84ad0f9a190430a4d9f8bc621346c4cd89180e57c46de8a9b152a3cd462b8cd71a02130e5778c751a7e12fc22d84c29b13178c3958ae715ba2c745aa8d81967e356e4508bbc9a0b23ac473844b19ab20ac80a4b3f867a11641d295f295cf1b3434185e31b7a2a6c54a8a9f1e6a362c62b8cd71d86341463a8da10dee2a3685686f892d3229c05788a117da1b345dc844f08b219b44848c911c621fcca6686bf2a21254e29483629213462462444c38d9a1a0c2f18dbd15362a7c79a8d8b1d8640fc5778d11242641ec48484c29163306c5fb8bc715e22cc45b494c308b20e9419e8ee28edf3ae400a8119096a006400b813b265e28f44e78a2b21f51afe04c81750cca19ac2bb8fdb0d7e102c0d393c50d1f155c1628092889f2fb45fb8bb91b2a33e46de43d78c761f1c4624293ab2a2f1a126c10d02163112011c0230dca09345e98ba129a62f2c14983d711421b045ea882d11ce2aa46c58fd917921f1c31d89bb176a387c5b983df1b661c3c9bf844f00a222645c58253075a4a3a227ce5b26a62e2c3c88e6887af008c458829380462f2c37186c122b22f4c5e8872b168a2b345868bd92a2a0a4c5e48fd918fe1e245128d8b0d1613b467f8aa92caa0bc6b2d88ea85271f34380424d80461b8c36083d7052609341788c1b08a647548fa88eb0cda1fcc557891f12a6305c633960b0a9e471c11d8b9711422b9a126c8f504990bc6450868f12a6008c3608ff9155226ec22786c11ff22aa46c589bb0dc63f643b782f1258e2f1a178c4530d823fe45538aa91b1626ec178476f8f8e1f24ac542f1938e33fc44c91ab112e1b043248d0b252a105c76391310cda1a2c3f983f307ea212c633960b0eb6054c178854f047a08d439e807b012a26644c880eb0166033c4b4810102c218b403e876f12564e7c564468f9142254c01186c11ff22aa44dd86e3089e178c7fc8aa91b163f645538cff071259dc4f18ac916822c245e38bb7069a0d2c68592951d8e404c3e3868b0fe624bc3ac960b121612b429d868e889f2fdc9f795ef07be113a4a9c02311631b8c3e093c30e0323e431d85db118a4d1c9b6446787ba113e3e4935285270f5c227829322b2306a149cbf1181e008c2f186e50dc604645ae8ae5164a1b048ea91f50cda1a2c34687f30fea20044958c172a22319c04a88a101664a14149444f87ae4564011844f0d8219242f1846711321cac60a8b5915c2105c8ea91f508a63fe4345868d15522a9c67f89c7235624ac4b089911ab639d2233c44f0bc6008c360846711421c02381c8670fee171a380ca8d07122f1c0e08bbe88cf113c01186e30dca1b04450845308cd14963e78b9c88cf178c475838915524cbc5e38d8b23ea3f643f98d9b176d113e8ac80230dca1b8c25a86c117ee29648fa88f910821fcc24e8d9b1142450a1ebc0230dc61b943608ac5167a2eb45d2919905e2114c22788990e561cccb4d8de907ae2ecc5d7914b082e47548fa88ed0ffa1a2c3468aa71256271c4c891de889f008c3608ba50bc642041c4c34520a10e063418cdb19fe362457740b18f964d4a057c0af181602c45d88bd718322fd400994b707021cac2928c1314ae30821c0cbb1002652dc60c8bf50bc6114c7838ff9154e2aa46c58625181642245568ec3220a2abc48f8f350c92) (ReplayFast.packedGroup 6 0x87e2f1833d074a362c4dd86cd251e1da431240c781b21a4c42689bb018e087c4508b9307722ef4a089538843f2d5456e8e5b11de362c4dd85e302c64b3472c8d5a82c72d5458e8add1376178c5ef88a1177a0cf44128d61181a0cbc5bd40c781b21a4c6c5804b018e31dc39b81630bc6362c9098f351a221a1472d88ef131612bc88085c321fa0ee419591ed0d02213c10f8c610c0923be279962a843f248c495804d043e0a3a427ce5b135e1cdc47784c5148a27ac1a18b3b00d1170e72d910123da0cac1dc85e31b16484c79a8d1113161cdc2ff8c7511de29142e18905121a01740f0892312aa0134087828d0b322d5a257c5e31e6a344472d89bb067a0e947b684af04a64a3a257c33d1672213a23ccec325dd058e2f18d8b24263cd46888e5b12b603741dd81e91b962bac6eb81350d02040c4778c7718a247b483540c781b2362c63b88a1009603642f18693109a3cd468888a7015e2b9c25783eb018e0cbc5db40c78bc6362c9098f351a221a1472d8f2713761cdc324833d259e3db423c866d0d02031c30280d102c63cec427c6cd08b238320b1c3e100a2569c3208665019a0532063ce5b1eda178c47785fd098a41ac4f2810b018e25840b144799cb63db41d2833d0f92178c6c592131e6a34444dd87370bfe31d425688ef0b8641ac05290eb109e29cc23c8cd71aae50a2257cd8b24263c9c4dd88ff095e3e344508f3b104a2eda573c27b1cb6362c4ad8f350e6e2b9c06e83bb03d2372c6eb81350d0223bc6288c778d9a3f62628c04f2b861312573cf351a22362c4dd85e3166a1b3431284f509e63964523c8a116e1170e48289e520d6451c2e18ec514f9291639b906b23da3db488048ef89e612643b8484f935e376c74746939e6a0364025869317522ebc9de8bb311de2bba349c9bb01b2178c025884f01b2362c4dd8f350bc6012c6888a450d2612be6c589bb095d2916213868315ce233a51dc16f081923be256885f8f82408a427cadd163a2d5460493bd181a356c412c33d074a3e1c59f4693a77a2d84a5f8e9c895f2da4a618625114213d42798e59178d113e19e89a681b3012c5f884af01b22aa4416869317d903660258bf1095e20b44d7804b17e212bc5238bdb089e03645f68bf10f222e3c3498aaf123e2ab47618a4717b61b344268ba5162a2b54412832f16ed20961dd81e90dfa217c247848d0846109422e95088d271b3471e40d997e226ec5d280d911422e3c1dc8bb92ab654e206cc04b17e212bc4d78a4717b6113c4268ba5065e2fb45bb81e90776231c366895b0e6e03643498825109e31dc0839168909f2d3456a9488904b31448dc46939c8a29144e840d997da2ddc0f483bb148e2f6c3e389af12b61a4c2128c7701b2213c083836b026a0c7c5dc8217008e37f2349c8c717da1b345a68ad50c922ddc0f488ef104a108c0348a3b0d261be4628ca3f148b335c71e482597da1b345bb81e911de0eec13d8737109e0ca4450882491df170c8dc8a4510c1113e3e38bed174a2fdc2138e07154e33fc62487f3089d213e4318e49091d20965a68ad51226252c499897d1b1626ec4d78bb9067a0e947478365045245b412b80e3023e377a411c825287112be5d28bed095e2aa46ca9168895f2fcc9de8bf7084e1f044d78809089f1d6c10b8e8f22d1012e227804b167a2c145628bad174a2ea45d5969b175e1e142f1914b0d9a3c842578a43220a22c2257c4f309ea2b1459e8d8b1cb642246a08c9d2101012e2278e910096303ca5994eb095e2aa49fd8e74895f178c5ac8ae1181e26ec6c5862509ea13cc72c8e7483bf0424485404b9d22113c41181df18a22b945928c070d9a4c840258b9707720cac3ce84af1982290c53b88ef263637fc41a8833109d330625f82231e5e3cd4999912f2232103c6f644af972e1b349908b5d164a2b942578aa91981213e3fc884f1686367e0f086fc99832284b1048ef955229dc3ce832b0d9a4bc447788671c2e116c3fc90e2895f1e7419582230772178c7978f35131626bc6c58af725d20a3c31280d701ba01344918925250a504c249874a8097301c3669321164a2b9413d84af0b8a1e6c0258a4314ee2aa498d86fd03c2330441a883316860ca43fc8dfe998323bc23f8866809712fc2f18f2f1e6a3c9c6c58dd70c0a146c71a80d70096248c9428905043a32b2257cc070d9a2f8c1978b7f095e041c8394c519d22113c6288cc1155253c4671c4591ab5330639585e3134e0cf46ad4c5183be1e143958e910bc6367c6288ce30d9a20b49908ee11982290cae488b099c734446718cce99831e14797898b199e330459c83b9226533064dd87850e56178c366882d1e4213cc27a8e5922020ee419582230e56178c3c28d9f1e5e3cd44c589af15ee4ba486a828f01ba380a628c72b1d22178c0ef87851b3e31446608a430d9a20b49908ee12b922b444584cc18f0a1cac2f18f2f1e4e362c72d8ccf1e7633046f79089151235042798c9d1d3322845db4def89de3bc2628c72b1d22178c0ef87851b3e113c41188a718a2290c19786cd105a4c84ae488b112322af4257caeb095e40aa628c5050f0a3cbc6c58ccf065e1b34844882d0bc6362c39587851cb6330413d8d9f0ee22284628907b148a486a628ce5b1bde31420efce91089e077c74c8b989dc74e246564e99982e3a645548ef329e1)) (q (ReplayFast.packedGroup 6 0x31de3e483dd06d931be037833898c34d6460b8b970f522f8a628c3a5075a2e1a5abc8e30b0e50e2575c3a51bb92b9e234846b1ba12a2e74f962094f70c3c1534a4585da11224f2c4591109248e75182550cd1221673088e88ef72734202476f8e561a3e3c48d588a3f563c7da8c0f182e306caf887f51c16353c78943fd867a41d21cac6830d9a23ac1b7cc731c1509560b7925882c708eca6340c19e6a269c2ff8349068e4b02025c8a7015e012c28f80c102230b1445f949f107e005c0ba840b110a4d6a060c04b0a3e030412a88a7015e228445f83fd072a05dc3bd868f013604443b780eb02c622dc1b788bb2ade101c19b911327b5058e45f877b013605dc088876f01d603449ae837300f2153c20794a1272220ac336816317e22fbc5dc8c79171d213e2f18d8687fb229c057804b0a3e22fc45080c107ba106c1ca81770ef6026c08883fd0ede531c9ae80d1034a103c406854f29423b5c415866d02c62fb45dc8bf71d3e36520b1ce0b142e3cd466b8a9b02c51dee0bb8473002a54ac20385f329cd0ff60bb809b02221dbc1b8939d08ee0ff23b7c177019e3ff49e2411181ce04440674395914e02bc025851f117e22840608255109a1dbc2ab877b109e026c81d85e3072a19b45f68bb917ee11dc6ca840f1d3d22fe42082c3293d213e2ab804b0a3e030445380af0ef6026c81d83950cda1b0423b840f26b631f42c0882b159e13943128a251b1633fc5548163919e058c5e3477b803211cc86295ea8edf025404b80930edd1bc61ee87d306710dbe0bb935b06de153c0678ffd0cd51a3e4e6824105d24e72267c437099e55bca29809501261bc228fc255114e02bc025851f058a1a3cade82150ef6228413b831706323d6a3bdc8a7015e531c21984350be6213c635468f914e02bc02582550a3e1a3c162822d04621dec62d920b0af2328c427cfef12fd1a3e162801b086e4d94a64840b02de313c52995510ef5147e45380af0096228428f884f117e0dcc1bc83df20d2102c20382bd058611cc347809b01264f6c42580eb18fa01ea45fd35b0866153c34795fd02ee1afc33581b52c15213e45380af109e09044e682eb05d25544202484f914e02bc1ee82370d1e57f40bb86bf1c460ff40da86eb2c1611dc2a7935a8d7f20a49058ca087fb05dc4bf83cb0cd60ff42a7917e8d1f155c34788292416160c718903b1ffe1baa347c5571d465834acd93d71e09147e21b905f0a3e22dc1b9451f8a3e0904175955128a5147e11b84cf98de359c40b8fc4892720747ae427380ea08f46534255914e02bc02580d9114209543e0839d10be2024948875b046a08f4139966d26b601ec28f847308ee024c07593c484e713542a784cf0b024e445428a7b1506299c52485e328f5095602588a7015e119c06c88a104aa12bcb36844b09e21a3c1d1849304e62fcc5c78b770d9a48248f94493a8222dec96d94f084e7178c139849316fe1b3471644938bc61b342498e2d1515124e2f186cd092638b45c0468fa6b659b49ae8375047a41a462d807b0586069c07584730d1e19a2278c3df090912be409854f2b36582c75193d70a8a19ac0bb960e8927178c36693f71c5a38fc5538b8516ea1f1c1c04485a6b64d741ba823d01e201ea139c5e311fe34ec341959f2986058c5548d8b1c3e22fc5c287c707be3e2a12acbc717722f045de8bc30d06178c3668edb2c422edc3e393a4843f204c62d40d9902209cc063c75f026e1d6a025c04b01b2031c5d68c070bc6229c0578255043e306caf88dbd152a335c6808d3f060a1a4a10fc82b10221fa43f5854f057a087a12acc0704aa306caf88d3684ab4ef460b90730d9a4c845ae8b2515ca178c9fb8459067a0e945548aab155a2abc79a89af1376362c77c8ec3123e4b3c98e838d0c4a4c6c96e810b125e121412a8325121612bc2498e10890b2d74572892f0c4a2c945a190e309e23c6c37b890b095e121455c45c3868241aa257c66d090e123420786f51a96238a063c04b114e02bc06384af0b8620ac41690db181220241ce875b25221fa43f5813b05ba05d434794a10d7e11dc0ea8f148b87036402580c70b861a0c2f186cd106e20e4349914b0f824e946c990808d271b3434185e31b7a245c54d8a95153e3cd46c58cd71d8631d490990891b261b3c83d8a968b87229c057804b018e12bc41580d90bc62eccacf94c30f823ef442f8809073a4a443ad8c3f0fd63ae426d8aa511421afc5e395a7067a38cc5c244af90564ef440884af0fd21faca9382bd058a31c2257c8110f8e44d43ac84d5295e087ea1c93a6818f031c554821f19c623a2197c455064a123210fc0c71ca5058ea6193fa818f362c06c85e300961a4c42680c717521b348448dc10c4a04045d184e50f8e087c3c88163170d087e4268e5b1376087c5c388a1173e577c1d682531d2d087e2f18d8b17521b346e08ba30f8e189427290890202058e25788a129c5031e349884d01b2031c3c8878f043e058c5c9421f8d26031c3c880d91b1626ec79a85e31a22087c59c86cd0c4a13d42798e592201087e06c85e31b161a4c063878f0f062134025832f043e1b3484486250202139474c84af87c201443208f7b1d6e14dc0fb84d501361782197c0d90d26031c3c787911b16256c79a804b0e6e087c52380dd077607a46e58dd7026a1a0462886cd195d) (q (ReplayFast.packedGroup 6 0x1e0c45084df1492012c4b485b70ba65214aba84b502324cbc8cc872b097e0cf4a4c496980960bc44a1c8f90a5a22422bfcab70c7e1c7a296d0f91f71137e12f82bf005e012c99f8d8905e31b0437186e52a7e005475c9187002e5214aba84b5023259d43c589cf006a28ac3958c7f1fb213b43458a251b1633fc55482f0876f0afc017804b076e2284296847312d2044426f93db0126250caa7935b2add14b6025802f11f20edc6d988a104be4cfc524852d1b1220fc638452d9f3659b21dbc25f057e00bc025933f11f215fc1f188a1076e11cc0ba86650cd6553c388946b25c61f9c172840a876f29241db882b1b1212742e98fd30a5a2ada2bfc25f00ae00bc025933f057e23e431f88a11a9615fc225847302ea07bc0e98665029219b434d954f01fa55bc7dc840f05ca22344158b468aff15fc524c33705b61a3e17284048aff0edc4158d89093a174c7e9871f0a5b553c2f9961e893b461ca42958102310ede7cd888d149205bc7dc425f805e012c47c87cf1142389c02a825f0d821b8c372852d06660edc1ee88c5054e1c1418c8892876f00bc025933f11f222843e78e2704be1b0437186e50a5a0ccc02a82bf076e112c665949d062612744498f9b05460a9c3f985b705d60e8c03d816f0816103c2bf8bb917ee2e947ba8b4e8aff31dc6a985e31c8a178c97a8b7f28162dba1dbd33f11f20ccc3e7868f093a3e6c1db92448a5b55d425a8119265e1164296425f809600bc47c87cf1c4e0154450933f0afe02641998a6707ba0a9c154949d04be08dc1e580952a9e14aa533c02f0afe0ccc04c804b11f21f3c71380551142299c665949d093a0a8c1758c9494cf00bc2bf804b11f21f3c7138055267e0ccc3e7868f093a3e6c52483b782de01ec52283b694934d24332468f8132027418a8e25081a1014151816f0a4d15fe025802f11f21f3c71388a1267e0afc2bf83dd118a366423983cb1e1e08dc116954f0a5628f45428a671492371439585e30d1d36660ba86652a9e1c4419a92e28aff012c01788f90f9e389c450933f0afe11cc57385d3156e1a6caa783351fa60b8452284048aff012c017857f101e5a4263bcbc717722f045a08b0915922edc5df8b9f031e13bc25f87891f6115fe025802f0afe112c0ba88f90f9e389c02a88a1057e4cfc33296910cda0cd415e92e3111a102c2db87111056103c17488c505460e8c1248c771aa636645d28f751e5536662f18d99067a2212722c33d1b332dbc5d18bad1756041c27784bf0f1241ba6a9cbf717662a645c24c7797722f045db8bbf16e2492427787891e8d15fe99f8d88857f012c01788f90f8222842bf86e30dca31dc7228c71057e3664665830d0626354c446881f18b5366673a816f20d2358c7b7807b0bb236646a94e75880e10349ad83091aa50afe37287c111f20f8c38282bf1996398618688929c8b31dc025802f0f8223e46d990e8857f4cfc15f816f194e149c77542bfa43a103434d82bf0cd2549c85b4c77805e012c99f88a10afe1b9437188f90f82389c02a8c7715ce20249484ab78e4a58f4332457f809600bc2bf8ab69bdb324415f82b50a5602526e2d35b086a17649764c71aaea12d408c932f263e53cc8c34ae79d7212d4997931f1d1a466255bc8f910be2024a9393d51b56136c2ec871f0c7e49d22bfc04b267e217c4b48d892a4e36aca74402f8096229c2bf8023805e008a2bfc04b0afe1b9437186c10dde192455b866d0cba1a64aa78c711ba2563c6f68ae71516103ca3c4ae795ce4842638c04b156e553c2bf869b0cb62c3e15e92590fdd2ade4508c71009615fc37286e30d821bbc3248e151ba2563c6fe82c31bda588455b8aa90bc6362c70f8a4d07be2c3c9ad8c5b26ba0bac9a64b0f80f2153c71187f10fe6332c7c88b0e956f37f4ac7962115522a9c2f18f2f19fe371419e89a7156e303c6258c169c2b23d470a4c719142012c411857f0dca1b0425789232a4e1984638847327ba51e43f9840f161f58845548aa71b1633fc4668bf7161e306a411c8f51046237a71ece030eb215e403d4a4d96fe2e040e08b7c84ab38c4648960f04aa199a2bfc04b0afe38f44508a4d1c8a1a5caa782bd1ca6332c23995511c12483c5934e53acb24d242f9865f0fdd391664886632aca25fc722801700624d4417495bc949b228471e804b0afe012c526847327ba205464a4a4d895e012c1e596592cda39245268ebf02de496429391c6949b29345428a811506299c01089cf006a2924515878f105a13bc2f18459167e0b4c7a24e498aae38c4aa785f3073d3916afe85571c621a5c2718b27159e5a5428041b383661222638cebf2cda484420687e518e138f602581750cca1a5caa793491c13554415e85f30815380e3ae82eb0eb137b660d8c151f3a37b26fec293178137be19e83a522d537b6afd8c1a9b1325a40ba83cb1d7e024a4b4c099013625a22bfc8f50d3238246c4843b287215fc64f87250e3e585431f81f29bbf01dc03a88289bbb0c643f84c6395c22c845ac8c6284cb0ccc13282a69bb7356472f8ff29b0f2f3c5de8f01172535665ec8b9d1e022f1a66fcc1b17662e7466f8bc69aaf2254445830f066d352e5fb8c1517d212fca624d3b86660a9a122c24505e934de19e910299c714dc29a857b0bc13306b538bd499432efc7808b9498fb2e2c5e88c791769) (ReplayFast.packedGroup 6 0x1f3447c88a1118a4cfc2ed8275048e33f4371936d04be0f8c0a28f370d2e19749a4425f8f9a3e3414d8ae71082224a123c39d052d090e12188a1048e012c70a825f05de0c4c9ad882900ea55bc26f43138d2e153cb0a8ccb08e60c4c3f8425f895e0bbc40a954f18b60b0c3f2961508e5091e450825f0486012c18b8247081e10dc9ad84330d2e58142a79391076e1fcc6fe8459057e23343608a950a56335cafe8cd511d10ede2a793912af6319cafe4317862e090a19dc7911c2d0c5e257966c84bf090c025802f0c761f4c45083dd118a119c47a825f05de0cec18d830d062e0c4c15087f1046e153c414433b88e61b940ba92cb1c125a42177d3dd2aa211ccaa786e512fd097e121802f1142012c31d84670fa60f7446288f52b1e097c6fe966d04ea01e434b854f12fe5594b0586690d820cec3f9906906ea103c15fc4590939097e3e9863b07ba231447a85e308ce37f4b36827500f21a5c4bf95650d820cecb108f731709090e025802f0486228412f857f0a5a112c70a8dfd2b1e1c742f183cb057e14a4177914b18920cf42138a9b135e26ec4d38e8f076e1cac1118b968a531fcc9ee42f1967e2eba15fc6c10bc6112c239809b10964b2c336954f057a3d6417788cb22962a6c550833d1e5631442138f35135e26ec48f909306c600e470883b729c214a212fc52d1142090c225802f00961bbc324825f057e0bc4a7f842726d22eba296c8a10486112c025852d0e1a1c74225870f0e091c7660d8bc717662e74acf8c51067a1c4612988848e1b192402586ef0486112c450852d005e15fc15f870d0e1f4f743f9881524b2553c0b786650d8212d4a3c470d8096090c450870588e61b94b4986e52aa2553c96542bf95e22da45e38bb3170a0afc7e48425084626e466d8c7b262d15fe31d805107c259fc239809d06750ffe3c88ac685df23a45538aab19fe3be446684271daa2eba12ac33d209d090e025802f05de097c12182c3114209547c882f19bfa563c15f8a4d08b22a645d794b917590bbe1218099013a228412a802f00960bbcac7833b0bc60f2c36082f0879737f4b0284592c422aa4aa289bb076e1fd40e0849d084e2eb21dbcc0f15c22c845ac882517550bc6161840505860bc434b8e5285e30f2c718809505e2402480a433b8c761f4c0288e2707c24db438e937e85df385402542bf88b2354a121c04b005e090c12f825504ea3744371855507960afcafe8f6b1d7e0edc9af42bf80961b8c7188e490d2e5962121c8a104aa00bc0258e151bfa0afc13b960508b20cec13a8dd10dc60f2c1218f6b058a0bc410a42438b9e1b8cafe824309f238c47e58e490cda553c41582bd05de23a43f98cfa857f012c3e980511c4e0f841ff83392a9a55e413c425f8c7623d434c88df087650e42ea914c84ab012c01787c70a5a097c12a80990afd097e025802f04aa0b0c12f82bf1aca025215fc5570996583448d892284bf4f8c80a42558096228412f852d04ea0954573425f809614b401787c704be09d415f857f813a0b0c18e83190afe3594382457f8afe3daa382d0b7099602522bfc2f129ed0afe450852d04ea0afa296c69910450afe6f484af057e596437185552aca39242f983cb2c1d0956371855504aa1a6c587954e85e32a9451d8526857f006400b919902320054997918720ba008422c833d056b094c416888484eb1b946c4425f91421f1c025863b00a2389c1f088f504be02649bf870f07960474a6d425f867209e41178f83260e0aa2017c04b114e00bc01141739b4605cc5f040fd97c2303c5df95d1172900be01780fd117e0bc2123c407080a05bc0bb89cd14a505ce8688c0e81fb0bc4017884105e2097c017804b267e0afc13a86c1056a112c234830d062e0c4c6a580fd11d62a9c67f87eb013a14043f988cd081e4e740b984e3048d03f6025933f1a961b0402b88f91126223438687050fe60f8c07e939d096b103c24ec8eb19f2233207ecfe702923e2407e81a528f10c761618f5a856b0bc401782c30fd628ec7dc427585e200bc02588f904ea0ad4189831d10fe1faa18ec52d28dd0ad613a82f1013a1404017804b267e0afc1e582b52a0612d215ac8f90afe553c15a8331112217cc202427585e2097c02b802f009623e413a830d0a5a2232123c099013a2b3c4078095048e53da13ac04b093a17644508099267e23e41e5811d04ea1a6c38b871101fa05241f142759bda19940b7807b0662223418e8a451f0609d225ad015159e025224ec8f911260cc4aa7857e876f05bc52242f184be0afc017804b267e23e417883b7093a228425a8875128611cc1e5857f0d2e1a6c9ad877b2c2d250e435813710ea026c6c48501039204440b98acf24f64d6c049956f2a9d12d6025802f057e097c24e88a1267e0bc41db84b50bb2250c239966c92874d6c0ba92cb08160af4aa744b591f212d226fc2eb2c2d12d608881730a5a4d6cb36889127aa11cc19b956f01251276025802f267e0afc12f82f1076e23e424e84b510ea228423981c911721c9a25ac49d009600bc99f82bf04be0bc41db88a108e605d40e484df24f612d4aa782e505b6102a26fc25f057e00bc025933f05e20edc450849d08e621fc96593d32a9d12d64a1804a893b012c017933f057e097c17884b510563624450883f093912d6025802f267e0afc12f82f1076e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x45d4b21532d8c62489a991cb71173e2ee406e911f052e2eea98bc6c723a94c1e54a8cd71fe54bb614b8c029e333c6451252c1a5822e12974cbbd16f648b45e752c1a5822f1a96dd52d178d4b06a6192c11b254b2e36692c11b294b1e66b8ebca5832aa44dd8d8b1f1f3e3c6b052af8ce648cc24e42bf977a0afc60652a98d8e3b2c75e528d93c2194441e91b689bf23cc99c843711ba34acaa5819d09bd4a0e70f8d8b1552004293fc6cd1a7e49ee65e890ea4f31b5c4875275a6ce2f1a665c40b080a073c665526988961014924c4532b1948fe80d9549072148ce22c8bba9ec7178c7b15109813a0cda85fc1652a39375619e8dd4a127567c4734eed884e424a6a9d2111dda101a0fac6a91aa507160d081c503e914ae6c984590a562aa26eac4112212375278ac39915522abc72d891f2416114c78a90bf17563a145d7520b97aa2f445448bd2a17f482c1cc8aa9135e44e485f51cb977a2e7c5b891cb176948765d48bbd08b22baa905cb7f16fa2e045b984531d094826acc807aa17f0eec85f4b2f8ce62cbc7bc49438c72250a901c8dd11be20647984d158fee34528f9c8df10323cb2623ce5b1b1626ec62351ef93e635ac95351eb847a01ea168c2230f3a1fd48ba427d9956218c7fa82d104fa55da8efcc091d62301a8e4cbef17f619bc60251bb8a46300c606866f17ed467647a917f91ba236c21c8f2ca2d34a1440149cb884e272a8add25326e245662f9944a9c8f13947235153a4aa03d446c9247229f134c30e51479c2e450e7538ede9bbb168c6ee4a9783aa1baa4f8c91513e2178c8158625152e002427b513f89f6132c299513b80f6341c7ae4d8397ee300c3378d82a26708b413082a4a2631ec43ac512f8b4e16cc39351238f8e448631a93eca22f03dc1ef863928360542889c8f511ba236c881c6ad248d33961118a2319ca035c06f927e988f1e3c623510186ea4d7407b82eb00f543ee7f98cf92b0543e621384591b7a063c9348aa0a1d70eec22c8ed11ac143a62f59202a1cf49643af823d046a4fd42bb807aa1bb069468350dbad16519a86ad05317e943461d78b829a93203c6a4888ca19b08f43ad50c58b9e3dc20d7c7b323b1060e0d78183237542b619f8dbaa14f08e465350a391de1312848c7fb255d42361a0822906d5294eaa58a52a1032774314507ba1220382809c81f111d3c56afa94d89b0f361c603495399b634c44a985fe84ff1554b4487f11e2a006c1634271a02609fc9a54213842609c2837c253051940c610782788b3324bc495890b0b32042c818506d82c20fe282fd21b1a22218c430929d12b12b7e01e803915bd166649b8905021616623d2c7a50f4e2e323d0c0d122791cd639a8c1d0f42304239acfe30e6a2e6a82bc79b183a3486608879f17c91e6e690879b17cd414e5f384bf1825414664c8d44a09f105c8904d218f323482817c05106d940066178bc69fdf4d4c5cc4e919d2237ec45683b1177d3f9e6fd8bf09fcb329c209c23900f50fc6209848705960fc27edd4e112b224b420984869f9700e454b4fb1985e2ed26f6cded17c61e7c6074dff96da56fc5c44dc58b8a13ac6ff8dc50df939367268be30f4a305a7cecc0717da3f645ef4f9b9c162fb2730c2db0fd9220e4418e609aeb22b49f28d751bf62eaa6bacdfb1aea2df2151c05105453e461ea805104c93e2e19994269f0f32845e84f8380a24db23d0c7a117313d86aeb961a82f301ec52581789e3730546a38c1a9e2b026c2aa905287cf0f9c150452f8a0614ba612d50b184a2ec2787c7cb28913c1e3d88e029e0b08d43af4d659aca2f4a778d661248e5052775c56b0aca1bda76ac4fb09553b165e4947517a13aae2c895529d3f0edcb384e9d9be6278a74bcc2511593a466178bc094971a7c40c8a4a9ceb226c1fa4e6186121faa729cd9d175939363c6879317c9311e27781071bc23f947b08897113617bc4178775191a115c6234e498e4a18ccb1e4e45866a08dc1544e3780aa0a8a704c2330eb537b63c3879317c137a6683807b11c60ba43ad4dc583c225626d1c33505520bac4474d9987b64d4a6b2cbad083a306a6a9d24111bd352ea2788ac9a431e945f0479b8f36304a67ec751026d3356ac98bce98f703bc62d4c778f3e1e845c64c7183ce122262dd3e108660b7420549239246307a595ca7b26fd2b9e91a8ce2958f0ee45b64abf884e37ba55bc0d123b929ee0fa819f0346185a533c72b067a4fa41118abe94771cac3bd497f8f3a4e324b4cc6f1c4a29ea4a1c0e90c31248e5c08bc318122f54472c8e52001246e5ec8c0d178e2e148368bb2917f479c3f8487f87ba59ca411c38d1a4251da3bdc57f11362d8a387d5f917a51c3691f92a28e0b0344098465d8afe13bc44b8de08aff13bc12983b3020e4aa49f4452d90921fc21e5c3cb175514ae4dd8aea8a533a7c47344e38b02138a26fc9cd081512be22c8bc687972fbc1778b2a876f0af440787ea862f0ae42054313a8f24f12177cbab067a2efa14dcbef2966243a14bc89f004509d626a943884bf1f4c1f08e36848f13bc958402f91f21f3c71340238096229c0178022848729345c2402f809600bc31d824311f21f3446282470e0236cc3718eaa848f012c01782430f9a23e445085db04be091c67e86e51996398423942478f9a3934372824684bf012c017863b0486) (ReplayFast.packedGroup 6 0x29ec0bc8019002e005401f8e4b0c224c2c965931e82f3006400b80151456273c01a86650c2e0664068950702f259b49828eb880df006400b801511120934aba87cd007e011431a853509ae481c09d85370b6e01bc450932f1d7a2aa45568d8b1d8643a478e92ef263e2a043368b0711e64ce4aac488991424cbc00b8019002a011401f824d2aea481c09d8a851112190450f931e9113005c00c8015150a011401f824d2aea481c09d87cd11424cbc29b889f0b6e008c5a9866f25f23af2037c24d2aea1f3400b8019002a011401f806f146e4c7c3208f8d04be222429b4a37802e006400a8a37150a011401f824d2aea481c09d88a1265e287e0838a1f211128de00b8019002a011401f824d2aea481c09d87cd11424cbc31a85370b6e116436682f519024c7a17ac7cd113e40c2126c8a10032005c00a803f05ea2a3c98f8639049a28dc0178cde849b0bd4547931f0c72005400b80191476521444f811909de1f04450932f08b2094c126965727d228d453289c1263a466461984d909e109361298797075a13bc00c8017002a28ac4e78035112e22643998731251e26f44df8809131a32644ee875b0eee18a49668217225a0932547c89f023222849978ce1230e1dee3bd889716c528ee450932f151e4c7c67091871476365a670c2f511424cbc00c8017002a041c6dc8a8111e606345a985eb0dae33acadf8d8b146a2aa499f8ce09b731f3c17a88a1265e006400b80151456273c01a92cb027623e431888c507ba4664652c33d21d52a3e39b82f511424cbc00c8017002a00fc31c8a8f11e623e475c813b1b2a329466fc3e11655329600a801700320bd4450932f007e461c58392d523312a3e00a801700320bd431c873711424cbc01f889f02321e2427784b1230e2c1c1d68a67233129b63618e2c85eb005c00c8015150a0bd43da802316a617945368a3d02321cac450932f0f9e461c5478a8111e632943369339200628d2652c5e5097e006400b80150b7e535c09d834519bd2a3e2f283ad0e5612fc00c8017002a28ac4e780350cf231e46dc85ff29ae20dc3ff8a17143a3cd41a48cd71966323c4c68a9b1b264fa476386dd09d22a3a17ac017003200545428a6d147a12fc450932f05ea23cc47c8eb90276533487985bf8bca3d4a17ac019002e00545368a3d150a329414b8b53113e04643958789114200fc2df919907ba0bd410b8ee3272516fe00c8017002a29b451e8a85113e0464450932f067a16fa652c019002e005465290f3852e28c2652c019002e00545368a3d150a12fc450932f0bca329409d866f1ea717fc9638a16994b005c00c8015230e3294540933f146a3d4ca2291989ea722849978345075a006400b801514da28f454284111ea6365e44f8118994b005c00c8015150a17945368a3d230e1e8c450932f075a12fc33c85ff143a288464789b5194a466411184272661329650e89f9142e32cc00c8017002a29b451e91870f462a1425f88a1265e227c6d98119263e094c6cb90f3105616dca354a6d8a0a217c00b8019002a2a1444f802316a629b48cc87c111424a246528eb90cf2179499784ad09b615ec2c185ff00f2285c6ab8cd711f2338675e813a994b1f04479881b0eb2136c2bd80791aad29b600b8019002a227c0118b53150a32943368679150223cc5364ca5802e006400a8ca5150223cc40d88db1b56217a652c01700320054542889f00462d4c2f288a1265e1f042138ca5042e217c74784ad19c1197612983a7067a041c32e8e3b275535c63e08d70a40f18ec903533591ee1aa46bd5305a33248de22c83a5067a272a903c7cd246d47ee2088f52a2d3006400b8015007e01bc45688a907461e0c8b483c7077a046451b91990f0e0a9411d9484a2d3006400b8015185e56e277dc6d7105a3bec47350ab8c5e47ea6edc075057a501a66fd33f146914961be8c0d183642ac5548d8b1cb6337c5f494c32ada13bc44b8ddb27d21492855cd9518193dde08086c10a55376e8558897178e36545568ec31552396c8b486390d9a11643b18cdf17d213bc9f48ecf173a04041f08ddb0c2e3ddc0a54ddb8bda226c72d89bb135e2da457880d101e603d45d983a51cb20d9c41b821728ea329c60a4cf790560eda66fd1690c721b343778ddb19be3e3447f87d32061337e5e38cf719bd40c631c80511f1a0f84595809b01324db444493cf20620aa26edc0f50c32481c44f8c1b07be03d426484d3150249541bb935b045a376a903c3df01ea4ebc4a1925506ee16040d49518a2d31bbc9604af783521af2543c63322b9108e543809f053d092e1dc832b044611646c9833d1cc62aa4a2a824b1e5e26bc4d38423084a2bdc1b3872d240d39965d185f516ea0a5c5ee85e50cde1b1c6c84a6ba682239a4f5c0f72669200e55488f08e030d147198dff1cca2dfa0f9d36d0136406438f8727034607ca1ebc89f0c761f1c2ed88f90e020f5c04e934728d6195e2d88536850317cc0d4875f0b02129c982807a801333fc66d85e5256a232c2ff82d9032215b4495891300d2252c4f58a6b0cae0024070835b22d2278a004c00901720a0232bccdb0bca17fc2b684bf1005165600480b70cae2c6c2ca8540a16342c45565359978220b436388e6a6ab20b43c78ead0d9a225c76d534d99fa5aca9a5c07b0aee184a756cead1af11aee2c086baa2eb)) (q (ReplayFast.packedGroup 6 0x2ebc5c08c09183e1b0c0f486731d290a8e15183e69d1703dc03d4e4b8c5e4582310ccd718aa3fc431091a0807f18f4028803e9c2b485c8a64dd181ea36e631991e89b63004465e8cea9b1b1b5c6c680109b2f50744d24d69843a001c9738363032241fa681c7cb1b310a56a0e829499c300e401d93ab1611337e473830511d532c63e58d54990341045cf46afa2fe341c357843b11bd31ee2fa802317762f0439585e509de4cfca2291390dae3372637d27524924d8caf34a8f9b6654bc07a9601280529ee40888db0eb216046584a3797862efc3c28bc093df2f945c08f8d1731248659a8b3916ca3e345a448c391be1abc7db45e1a3f22e421e9c8f500321aa473591e92a5e237c46d80f324510dbe4dd89a70e563e1a0b1cd0317a1005600a876302c603dc1e9807924aa17841b783732b320bac02988dd11664db21b7c76302c603dc1e980790bc24d1c45d936c802b1d8c0b180f707a603bc1b7801504620dcc40c88b711b90f4e798807b11c60e1e2c1861286df1d8c0b180f724aa132427c86131e620dbc1b9959905d6014c46e88b30a690dbe26493470a6a23047db4163a4aa03ec1ba83791272185c30c93471e621acc26493f10462230400a8ae7013605f4afb40fb886e29ec47a88f301f6006c00e83870ec6058c51b836f01de0dd493e83d3268e230446180790c3231ec26e817115ce133e04e847286df058c51b844b14f60e1c3b184cf11e623d453289ef01a222841b74163870e1d8c07d801d14f623cc47a8a65086e058c5478053124251e420391af1022228445988b508e61d6404d8ae71b55248653d843701f6032c4904b539ad2180a4f7c4cf01f6006c53d88f5086e49f403c80750d6e3bc21c3c9ef070e2a3e07d8a7b086e03bc7458375047a230c7988616870f10dc5328a7b11ea03ec267901d016623cc1f58b5306ea41a4203844b070d27be53d88f5099e03ec4798a65086e28dc22589ee899f03ec00e801b099d28de07d801b086e344c0658f6f24f927be80e80b307d627bc1c3c8a11ec60e1c5fc8b7b25062ef21c3cf63070e2de45f58a1f177527be00e801b01de3a2c1ba927d07a601e417582dd18b6332c0b88473013a15643f6438780222aa45538aad1b16278476186250c4e0e1c7ba8bf111462ee21c3d1050cde4d8436786530ca21be42c6815f093607a44b28b8113de4a4c27b40fb94f623cc47a8a65086e28dc07d8b5306ea034483484071142112c14b889f06df2a3c80e8f6318660dbc1c34c3396f62ef47b991de870f2fac5f98bb91eea20b451d436f870e2eec337836f00210e1e50f8b7d16f22e047eb872b270620b41c38a3a951f2a3c5bf4b53916e29ea547cbf11782287c60340fb81f636c2542c7570c3928de53d80fb1ace10dc45b8a369503184c30b85830d7103ee53d8a65086e235454192fb01f6294e15e8f3081f7294c10882dd01f6069c49040fb81f601ec1ba927d0b0223043ac4a7b886e237c5408a7b15071a7c14b4a81886e237c4eb801b1f6e01d497b4a7b886e237446f858513ae4bec1708f3100f6294c0d3821124f9299621b83df24a60dcc1ba829701e2039c52f82dd00f6299446e858511bd299621b83df06ea03c4929829701ce297c1b9821105ba22845328099189e005403d809b11e6153477787e894cb05eca3c94a2802b025c04a80930029297e21b943d26c928de40b9100946b24e407b8c4e9463335c4ed928a9457290451f89e119ae4a2a4ebc4371985273e5e48b752b7e2eda09dc7f51ef1046677585fe80df01245914045902244a200cc01922fd00fe2ed87d10a6d00d63dc92ea804300548b49608803331b48f94015802e005400c8045027600d48cc80211502275c889402191424cbc22c8017002a00640378021118e00fc8c383ad113e046441687911113094c47488850f7b2aa444c8a5e807f00d48cc806f0032005c00a803f07ba31bc3e487bd2bf900d6022813b0032005c00a8a2b007e273c01a8e4b146223d475c888911424cbc19e923721d6034498f83e10c7e0532444c017002a00648c383b9146a2222518c017002a00644448a31230e0ee451ac33d08b2461c00b8015003201bc010889f056a0462518c351008a04ec00b8015003201bc010803f1c962284997889f023228dc4168a35263e3e341f08e272aea536c3e4824d1ba21c345184a35867a1164022813b0032005c00a8a2b139e00d40838fc921d626fc4dd8a8113ba2aa46758c4d1462385451a4a3d8f9220448ce85fa947733ac36b908a849b17ac1264a37802e006400a8045027618c454285e30c7655d403780210232008c5a9824d8dae3b6a022c017002a00640378021113e046441686ef002a005c00c806f049a55d444f81190d9a011401f8a3711ce1e0c5548ce31e5e362c32088a114764c7c70f932e946f1b3412695750dde1d8c4738aa91e5e28ec72d8a36947701bc00b8019002a011401f88970bc617ac5428a310c6a338c3e38a3d1ba239cc9514a3791de1b341268017002a006451589cf11ce1c4c5548d8b0c4e28dc3b98c9d111128deaba86ef00de005c00c8015008a00fc39594850f8e338c320931f1c3e22264508a82849b005c00a801900de008444f9355023105e63608ff080df005c00c8015008a00fc1269575240e04ec3e688a1265e1bac44486350a6a11cc269806f1462) (ReplayFast.packedGroup 6 0x20243f08841107e008415f81c90fc6073c205846c8393112c3f9882b10d621c4292886d08d620ac3f9844b039223a45d08aa719fe3122436c82b0fe6112c98a88e8839307240eb81cf10561fcc225953b0cda06aca74886d01ee148a292cc15183622843958c2111d21e1c5548f2f1cb632ac3b990291156085c1248b9d07460a8215fc1c903ae20ac3f9844b081e17cca74886d057e228466688cd184230546fd8c1a857f103c22585251872112c15f91bb168d30e66018c0d182a306c5e386c711e21cac55385eb13c60d1419e8bd9086a2eca292c40f089611b421a8525199a2332292cc3918410afe225901d057e14949578b468a4b14945e34f038fd616b43f74ee18fd61fc42bc855884ab09546c94ed98c4a18a43618e1c9d6b11a49224e9981e606a430b4e33a87223cc35893389b2318e41ef80f50299338e04d809d08e1140e6278ea30aea37a48f341f78c8201443e994db1ef600740fb809b0a06338a515c72b097213040158e5b0bca35044168a89134e592c4738205154e278458d86510186164c81b457193f61fdc2a04359840a1e1439586770cf609f4497926313061d2cabb83590ae109f63c294a50ff209f22b8c2052aee0cf41aa883104b5091699b9103118508365f28be917c207045f14025852e1ad401288d911e603ec336901d1ec60914719820d17da2fac5158b76841b40741f592eb0ae208345bd8dcb142e335c45191de8ae30fac2b88aa91e6a372c50f8b808ae34c3400884591b2215c45c088a3105a2dfa719cf6316de2ea45d38a2b83d228ac37c4245852e3d8c35a8025203a23cc07d866d048a2ebc5d48ba71c663af49868b9f1146452a719caa9155a362c76186271cce1be40808f03174538b62058405039e11ca122c8a104892816416930c848b0f8414b8f630d6a009480e88d511e603ec3368a0517da2fac5f98bb91d7a14ac5538aad0202278476186511cce14ec5ed935f2926227c3e980510c823dec122814d033e44ea502c2970d6a00947b1901d11e619b41f5820d140a2f0c5dd8a1f113e4d6250fd32115522a9c5568f351b1627847618e1118ea32bc58d86512636287a502c3eb052e19b401286b511e63d8c106901d067a281456c8b5117fe0e9499084591c5a336c6988e111b262aa45568aaf1376362c761891f0c4a32bc733931b0dee4b742c68e5928e613da716caa711d528161f582970cda009435a88f31ec608345028aa71d7928161f582970cda009435a88f31ec6083480e83a519b61a1463a8e111a22278419e89e31636194424c855f143e290c4dd8d8b259e3384312815f25ee13ac5024a1f8d9e1bdc0af89178b162812106d01d163a2b745fc8bbd181214ac19e83a525a6412c22c93831b260434085820713562a9c84b89e1163619440af84a120c5009614b86b501f619b4966820d11421f3c7b18917004a2ef46438f8d113e2f7c6038c7f14f63012012c917052e19b435a80fb259a22847168571052e1ad407d8025143e2dba012c2970d6a03ec79f866d07d6229c19e8c85004a2de457e833d1d7a16fc990852b15522a9c83a84b90216362c25f8d389c5b245c14b866d0d6a03ec966820d1ec61f3c45083eb1f1a227c716907314f645ea716c55d17ba2ff463f8a7b17f5157675e8aa9154e2ab45578f35135e362c4f08ec3123e2c6c32895c9220a1bdc37c855d1c5a4a245d64e2d88b20cf41d2852b132e4b748a89060922f0a5c35a80fb259a3d8c4508ba517da2fac5dc89171f1a227cae68d5b9b162aa475e4917867a38cc5bb457197762e7c5b885e51b2108361068d5b041a3ad496682970d6a03ec3368917113e15c248bcf8d11422dc448b8b9e8ae308342b88297041a3ad496686b50cda3a6490f8ee1213e4be2106ceb5259a0a5c35a80fb0cda227c7168f8d1ec63b641068bad175e38fc5d1420d9f1a3b649828b4916222b445f1820d17b9254e66d92fb12a6382a982d09f25f212fc7088a1719b635ac5208dc117fa4a4c60b52f9982238fc6074ed9980e2f7c63f8ed91809427e3e48a7a9db31f2484f4e2d913e3ad496682970d6a03ec3368f63190e4be47168b6f16f22af459a8afd041b0cf475e820d20e9254e3f98ed912a54bee6968cdb2ac54be65d68c8516fd4bde4f089e3163612640af896513d2242c1c284c4990f321c5d452eb974e2fe46c88b789d6b227c14b92cd25ce2fcc3368bf117b62fac5f68f6325263ad46e052e797da19b47c688a116ee2ee47b18e2ca59b0a5c80e504b88b2335c474882d20954a267ec8ba2a5071a84011523b8c6245cc30b915d245303b40494c919c6232440495093a126306a7c4cf891aa5485e91d93d8a3f30b1420551f390721184474519d8ce647f47bc50c38e62430a8c3c339013225a2787c4d71e1d45feae58c20986f137461b8092a2e7500ca305169838e1c82896d0eb22534964879c75b0eb208f426c807aa1d703dc3558616a0ff3cb499b50038f664d4a6c6c6c717bd3486423884900411e6e5dd866f177902562f58d8c8127024c04a409791521e6c6904095812e02540104f878dae17acadf4f73a2e64a527a9c1690cd139b640685d91115336607b861a96cf037411183a7067a39b466c8b669e3b2fd433c8c009de3211442180209ddf1b5c6014ee397a62f049168b7e9d7314a46104e95982a1e745ce43e797fe))) (q (q (ReplayFast.packedGroup 6 0x4cda4a9c5f50cde39bc50b8cd71ad62764843480581f6063401287b50f9e0c644508c0f17a22fec5df8ca113762aa475e944518091a16450818d004a1ed43e787830632058c144c6d717f62e445dd8bfd174e0cf412983ad05124a3a2aec18d0aba3d8a30fcbfd0bca2fc22becbfb0bca2fba2aec8a1031a00943e687cf00ae1ed43c183190aba18e458385eb02c62fec5ee8b91174e2eec5fe861f074e299a2aec0250f9a1ed43e7818d0a17226c44b85eb17ba2e445bc8bbb0afe2ff214ec5eb17750a264de8c99131a26e4696872b04a64fa411194970a1645da0b1c18d004a1f343da87cf0632058c719913905122f845ee8be32b1617ac39592428513058c719818d004a1ed43e7831911e60a245e88bfb181e32844df89dd254e35ec3548c048513058c7199139004a1ed40c687cf063223cc1448bad17a62ff438795f50bd610444d589c513b60fcc1558d7b10161fbc33694428513058c7198025031a1f3c1448b9f17122ed45dd85eb208d0a2618c80250f9e06340b18e33051213bc39593e917222e1c123c5eb048d0a2652e8d31051217ac5d385e117990a2653189dd1b81058e01287b5031a1f343e7878306323d8c0b18bef17b62e3c5f88bb92b9a094c27790511451058e479829d267219b401287cd267e06347b18163023e1ed43e7878306322134463855d16222b445f08ba3171a2d245db8be317be0cf41d38253051213042be89b11366323c4c68ce91d02445434288048afb13041118b3b212e0d9c4a980d7131233322aec8f3053a4ce433680250f9a1ed43e78783063215745708b2116b22eac1778b95177e303c90283a709de28945148a2d109e336c69889f91932270406f9215167603f492b892e8abb23cc14e93390cda00943e6933f031a3d8c3da8783097e384450b8a1d144235ac64789f9136a2b7cae78f3b1b8200946bb84bf031a1ed43e7878311e62eb45cb833d21da2cec62887f319ca156c826429d863200943e787b5031a3d8c924836f155223c441589c90f9a273c2ae8783053a59ac25f857d1fee28e471b429d804a1ed43e687cf06320a745ca8bd1177e48146078e3b1e010a7618c80250f9e1ed40c68f630f9a273c2ae836f155223c441589c90f0631ec51c8b8717425a6c5d683ad053928e625f91391fee091c5cb8411238a12fc7ac93b6939f2f845d18bc9171a411c5f1455d97de2f2c5c78bf1208e2e920c6c0250f6a23cc0c6802282c700943e787b50f9a0c644798fd302c638cc8e88db70d5228e48f441639ec62d9c0b183eb267e4ce4642866d202e15745ed8b77171e2fc432e8ba48abb15746434163939e058c80b91391bfe2dbc5bb8b7316da2dfc1d291fa9bff44e40b18e1f144a34c4387872b0afe37fc5c55017973e2e245dc8b71202e2eda5b3cb6717753f4e45c80249c6723cc7198db69c6f2e7c68d8b888b7f19bc2df4b6797f62f745c88ba716f22d9c5f54c8597562fbc5df8b7d23923212012c80b00492be62298bcc8afb00445d34117819e024a020c11700810c2e44f8bad067a41ca012c31911e6236c46e81a9113e00942c0807b05be0b9444a8fd306160634271d1db0fdd0c2e2c084e30046176c35b402591e6236c46e830b00f21ab4358857d111600946ab88a101f6492441588f311b61ac43518f630d5a407444f866d063223c45548aa71e6a362c4f08af915ca2fc48398c0f17a62ff44878627021639bc328894d07112be607d88f311b61a8c356901d249220ac4788aa91b163cd41ee80fb11b61ac43518f630d5a407464f866d1b822be40688e0b25ce2f6a57ccb5b06ed009647981a91aae0094220430b9142227c47988db11ba06a4207831900f6491ca1c82df05d20b949249139112a22347e9882b15f21aa434c85db1ec60c2c71b836f155223c477292eb0e5622744f189c114ba51d4ac552eb8dae2ff2772c6d717f50dbe89c89af06de1c3a71bc02f1c6d0c2e1858279003e3b9257cc8f3111a20ac45091392492227c18c948b25d61adc80e8635118a18641d180d111e22aa455789af1376247c57c82f523960d946b08b6e95f344e43878af919120d945c34af9973e2efc57c8b88a5d7227c479818d00950c663e088f314f50c2e18c830b1119124e3e18492a59b266c5278a17195a0d84302520d8e66278c1028774a3230f6cb1751378b164832889c1db091541fe47a907ea16342c47fc507fa22641fc17688c29c4f23d4713509fa13e44da71fc6c31c7d440e07891908f531ea48814dc9803e3722957d3430ca142063e3917b210210fc8a1528983ae1baa380cfe10e01413646d904d11b9491619b888ea3fb19b432951eb81e2439e1e88374801f275c40893371986003c0d490e6a3bf237446f88271e59471e0758092a2f7209c8664daf9b5e355a28ec51d295529863d48a608b6716cc3754043808623a28a8d1eb06e5450e1ef91a2a26f204466188db035201ec1748281238d440e8a18a60a13f205c46d8c9f0b020112840c7c722752fb69538beca0c742044d450618eb21d6c5ad8aa52097476c2d687eaa06f20fc4208020a0534f9c81d4ccd8f1624bc89b9262987347f4465482f8f0a20bcb348860969f1cac397825c90db2e045e1886b820e36c2267c09b099d1f8e5d38b9f174a149636b86791c8512de70e8b4f17750afe48384b71259072641e880b1f72) (ReplayFast.packedGroup 6 0x18e4785861901a20d941b39697042e088c5ea8c11100a341c46087608a4b071c5cc801b175e22845e18b6116522ba4292866d0cb9149600d8baf11422f0c31c8b6116522ba4292861c838f22845e1801b175e18e409e8be5113e305c3098f0b0c3219b40688581182222240e38c1e911313bc35492a3297e2ffc2f592b08b031f2470194630eb1071e00d8baf11422afc5e1401b8c7203d430c813d1142047400d80f507be18e47279253111208dc04984cd1d3201ea00dc639003600744a18adb26e208ec2c08c36823b03d41ef8057222e047458384d924a654641bb411d9b220f7c31c8ea1038e250c08e462181ea39da237d1cd15510db68f38b33261e1fa2178c33d0e560e9c3c590c8827b487c09e87d300a23e341f0889f06fa299c5ff82f10e6e0db48918baf17e63e6419e89e485e3299c5ff837d027a0144310889f182e304439582f108de2ebc7cc93830dae0d147218a8b2a2a1fcc207935129921bc613c86f088df0bc444f8c1718221cac3108a6717fe04f413d8b2915d2109c19e83a51b7a37bc4d98a9b15420344112821d134e247c23785f103b6268417b4a67827a3e3431088c70c82227c5b08b2915d2008c53388fe85e304f47c68621118e190444f8b6116522ba447f82f117fe008c533d4d1244e2ebc292c0d1246d0bc6310866d113e305c608872b0c822d845948ae90cf22fcc2f5937105e104f65cc889f182e22845e18253075a299c3108b6116522ba47cc813d0f8e2be45d784f1224613545f980230eb22ffc3f9852495f33b4498e413d91423e643108b99113e305c5e18253075a2d845948ae918221e2c63c883913822ebc1ef8af9027a2b1c5ff4af995d22ca45b08621173222845e18f991822231c4e08baf113e305c63c88390f16094c1d68641118a23fc5638bff29a2008a563c72b00224e0c5548347069226ec72d83912a3e35124e0c3ad067a2702546c6530ca2061424a8c5894cf18845ea8417113e047c4508cc114ce397c92e413d827a008a533cbd508a62e6460b8b6116522f0c6608345075a094c44289b9137620dc41c89c713aa0fd40c1848893df305c5e18f992c4224fe72f8c888c43307c282889f182e047c5328baf0c42535449f8f8d13de228482e8bc304a62ebc19e928f1372278c395909f182124fe44f8a65175e1884a6a8c1716c22ca457488f5297e1c4c4508bc31f32588419e83a5127d2996320889f182e42045328a6718222f5447a872b297e3fe45539153114259da533c89f182e4204608872b14ca2f541ef86411f1a228466089b922b659da310c8a122460d4444f86211f1a419451cd203087231b479888da8c432f0c1d2833d113e305c8918c110e56190447a8f99297e4e0c5ff89392546273c06884d3081e50e41b28bd5135618848ca4a2d887e0dd2511cd691be527965948ae90dae462c0088c1f11ea30243379074939f18e434f893901e650924e0c223131d26ce6ae8362931f063c2138fc2931b2f0c37794bf020e14aa4c4c0f524dd254e1ee863901ea4dc4a878e8706ed08ae11582a89213116448449299de21e02479cf3f16e20eec5cf489d8d9a2ef2444c3dd1869209e0d282e906e21102402d4351e62209c99e46af91ea1aba3dac82d13c91a163b18b8722961164444465d867a15fe1dc90f885a30ee4625842705a22a6a2aecd6f18350e3e3fe842925010c9e1938ac716dd0c9e1dd83c5170d0c660b3840c8517085c89a428996fe2ff460390a5175900964508024831b0a0c5c5416389de493c6e040258aba00943e687cf00ae1ed418c828b064e38cc58389cf064e00943e783190f9a015c1458b0702c61ed40c6878305110c9e1c78327031a00943e687cf06322fbc5ed8beb171e2ee439584ef27d2595c5318bcb13ba4cfc5f6438f864e00943da8bf1051606343e687cf00ae0c64583838e851715fc01287b511e60a2c193944d17e115fe14588f3289a0a2c07d8327004a1f343e7831917de2f6c5c78bb916ee2f2c39583450afd0a2e19380250f9a1ed43e787830cba0a2c7198bdb171e2fc45dc8b77174a5374aad83bf00920cf47ba8d288517063401287b505160e3e9758162851719742ae80250f9e0a2c5c48bb5208e2e7a145c0250f9a197439591390aba1f3c1458b8d16da13bc93b428b804a1f3432e872b22721574129828b17462dd408383a724860e3a145c65d0e5644e4145857f16dd0a2e012865d0e5644e42ae878304460e9c145904716e50a2e12980490516263c44e465d804a1f343da87cf06322eac5ca8be1181e2efc32e8b7c89bf40b43284327831a00943e6868517ba0c9c5ba84df17be363433781e91cca1be407d8a3f1792335c4ec44df804a1f3c3e686850f6a0c642ae84de864f00943e686850f6a15743e78319064e137e99f9445139d0c9e08f80250f9a06343428bdd0f6a2f8c18c8be10e562d243e78b8d15a22c442ae8783109a2f7c6c6866f100a0fac26f8ba30446288c38993210972130419385c926c2290c5208f351b1631d469c43278772283c50a892d12520c9c026828f1312336c6988c75282520165ef8be317c21cac5c68ad117923fe45548aad1b16396c4d38ec3216209441a6834b15191a162ae818d004a1ed434280fb100a2ff457c94451b1e2fe2402c685100a03ec0c680250f9a1ed44799445203a254c6038c7f0cda)) (q (ReplayFast.packedGroup 6 0x2284233804b0cda17cc0d3954b06ea1d5c45e92491e1609fc08d81b52a7602be41692ea8097005c92c8813102220243f9804b26ae1d5c66c8d6d08ce02ba0f6d4f1237633ea057c8a12492046c0da86c125d640740f685b704fe02bc41695e7154e2aac67f8ef9119a1204432427f9142006c07641ed8e4a22d439041b591420e6424e8aa9154e103c6c58cff22864a54a8d404b88ce2284408801724b220243f983a307be4d1c45e88bb116e492402590eb01da046c05785b703e61c7c3948dc911a607b4376411b9836356472f855c815f02bc5e992eb23e903b64368bfe815f20b4af38aa9154e2aac4dd8cff1df2589443093d90f222e42025c811101249243f992c1124653c45548aa7137633fc6c38ee326aa3c4cac591212c49005e92c801701da02bc08d804b25062c7c07b87570b36185a08dc89f015f046c4518013002e03b440481b524b202bc45688a9074609fc3d393530f1a2e5a057cc19015e30746058b1f09ae4d545f3411b8236005c0da87f306262f5ca5b91f4862703b440488ad07460ec45e188a90f061e9c9a98b88823720448008c2081db0c4c40880ed036a228c00b87f31d2e52dc08d4313913e03b20b6cd9d114630bc5cf40ed90123d444088809002e06d43f980ed183e30745ea8baf198e2a5466b94bf11420e62076c0ed02d90b06961955682db005c0da80ae81db20444048017036a20543f9941d01da05b460d8d65298221dc24e416da1760c4c0b682c0862720b460694c317d22d2c9f5905885832f249aa8bce82db20b485d816d154e2aac67f8ef9198e33547008ba282db239c62688a11139033eaa79028802f0abc00b80131012033c0b68c1d04fe0ef45d7427f87460f1c7f7416d855e005c40881b50fe605b4076426da4320c8c7bf416d819e0e8c1578017185a533c3d38b971f76394a076cc2117ae4ab460c40cf855e202406788ad183903ae0b68092819f005c15780cf115a3062067c2af036a033c61d8bd6819f1fcc40882af255a30ec610401790120abc0da80cf01d615543f280ed002e09b44518215046a08bc2c040ed81d620549f340eb819e2054aa781b501d603b416086e304fd0b0681d801681db033c423937b002d03ae160852c819f20540da925901d64c24189809302da03b467788a31ffa033a189c55709a20a52075c2af102a553c0da925901d6024c71885572a7e1b043348ddd1092066c1da88a306250ed65678cfd0f010c4e0da84e506262f5c5fa8bc524f63fc2189cc2b1159046e2a28c2081d72054aa7925902da199415786c1102206d440987f301d61e0c99588a3023622ac61091f517ad046e40481b5074658c41da94ee81d705b4aa786650dca1b04451831301d6033c08d81f11b3206ac924840f100a230661488ac900b12746104581a06a53ba189c3131d2e15165d88bd7178a117c20e849c855f49642a282af113e008c07b932c8a8b205440986b9265a0a5a157c8152a9e496433286c11142227c0119309265a03440da881110121fcc44f821f24022eca10fc3991c7249244798aa91dda26ecaab41b5902a49640b781b5043e0a5ca0e854526124cb491d80ed263247e210fc21f055e1b94371925902de2054aa780210cd23ad40da88110d8212d4189cbb31842542c45642af843e1b0492c88130fe616042a282af18162fd47898a9519ae2014360816f11d6112c18996590352497a402d4b511d50abe2a28581102206d410f9259055e201436087f3115a23044758aa719fe232c789959d25b52306360816f0fe60c4c92f888991d619b467d487da4be214ea3c8020900b49640b7844b1d7620240da821f0d8216042a282af0fe6233454a8a9f19ae3b0c6ce8baf17521a0c45488e710a61bda25ac7f30fca1034205844b0969151610f925902de20542a24581836a20444c34545a83a19a492f87e525121032189c16f1d6a008423b846b035210343f28f52843f49640b7821f23f206a4332421fa4b205bc6788815102232442a280930be6069c18941b5a4b205bc40a821f0fca19ac40a925902de204c9ad947908ee06d4010421f843e388a0dac1b5102649649ad966d1f8a069c1ba8397099d151664885550cd606740bb807b0a8a024a281c1a71e621a7c07782dd14bd04f632c91c10a81006e44f801b00462ffc5f9813d17ca305c77981c78dae21f4008401b913e305c5b08b2915d218e44508bc300362ebc0e383a50b022ffc2928f990a0604dc95c8c110e5639cc6278f2f031e307a281c63911422f0c44f8c1700362ebc2c08bff0fb23e641d28b6116522ba42818c1f11fe2be4462825307c22e62281c6390b022ffc29281c7027a227c34f85028fb32d845948ae9244e034491b8c1f11ea1c322c0c01b175e22845e183a5067a227c60b8b6116522ba42c087d9181217ac36b962113de2aa45cc89bb1c4e209460f47d991422f0c09e8be5113e305c6ad92a68b03006c450889f178611645d783a5067a305c2f586d7002227bc5538b990f9240cc608452581e61a8430b41c78c72149460f92a317fe006c5d788a11786071c5cc83a7027a015c4a1833d113e160496280f3111223143ec8d07100a1d7c41388dc911323d460486c713dd16060e3801b175e228444f8889137234c42c0488997862e641d38c1704a654e22c0c525183e006c5d788a11786071c5cc83a7067a) (q (ReplayFast.packedGroup 6 0x1cac3c48c7f272e19e441689ef17b106464ff8bd915962f3c55f8bcd07c22f4c363854515222aa455386391e6a33fc4f08191179527fe5658bcf157e2f345e980250a8a2aa46c58adb254e2f24891908113fd2b6e5e98abf179a2b2c5e780250a8a2aa472d8bd5105a2f449058d4109ca092456583e117a63b1402886410fa614d4573809d06712b2e55f8bcd17a600bc5ea882d15962f6445088f51c4e579c7c687c91552396c7624acb918e00bc5ec8bd5159a2d145869515105a2284af38bb508ce2aa45d089bb0bd6209255fcacd168a2c3401185df0c722e845518bd9157e4cb406888a1246e2ed255fcba117b22b345a28b0d179e22845da92370d9a03448ee90fa954718e429283e1139e1a7c95189392c0e313c4138441026e0b9489a82a900a2479a548cbd911fe5394a8a45df92a6008a2d2c5df013616949ef471187720cf422c87108a8b1b1c2a249ff97961bbc1f08e4103ed279e8c28c48824f087409383848b3b167417c89368a37170428d45958bea227c01189e71799064656685e50cde180c46781910bfe232c2b68b4505b224ac4ff89610ca212542ca49e78dde17940128bd90a0a2f3c339884d159a2d1444f8bd313ce285c66d8f3513b6290454d8f250ca21bdc46788cb0ac6162c16c939a93cf00945ec85e5179e19cc2ff87cd0a0a21345488aa3152a2a7c4ed8ec30ca21bdc77584950b1613144f385c895472f445ec85e5179e19cc9d14a91804a2f642f28bcf0ce617fc88f85f50a0a21345668b45207e12e45098ec724b624ac4b089ff0b2a27845208aa71c5e2a422cac5e50ca619442ca815f010e1502509cbcb0cf217944268a9b152a2a7c79a8d8b13b63b0c88f85ff095a12fc2608bc90dae194c32880b7030a2a8c5e783e70dee057c2c585c91426259a551cefd23192a3611c8f2c950b2f34360963294e311747a54a6d906a5912533ccdb0012447a52fc34301ae0d9a093c8971136049a4f7c02517a927964c2825c857f42743a48747043a0afa3cccbbf0f322f0a0b2c6d723a901060208165022d2686319861722ba03a24c3c72b02c5250e0138a8c84fb019c13e4923874a2be2441c8c714e121de1d78c46905f07049e048239a2236a2402c72b105d1f8e3668ece85eb00bc17a4097914e025a392c3a51ba9160619e922e8abb0d146f8430f861e220a0bdc785294903be41e9004812703bc049416b82d6024a0b2c165012505c60b8809281cb039404940e981d2024a073c0e7012505de0bb80928197032c04940b38166024a00ec01d02f512de5bb8b79256a2e12240cb910cf22e3a22bd59f095e23a21f3c66f1f250c8e07986ab1a990c4e0288c3c8097005c92c881110121fcc02580af06260c8c1f38bb31836300c5fb959f0dae4c345548d8b1fb22fa445084af178e14ac193810103e23dea1f3c3e7003622843f18481105a312454a8cd707fb23a4986923287cf22843a987e3090220b46248a9b152a3cd466b88e908b24c8a191d1bb0e6e22841f388cb152a335c19143e7a03a46ec5788b3117662fdc606909307fa2f1a189c0af0f92205492c881110120c4c31c80f307c2517c47f88c4862702bc402804b002e205492c881110121fcc1f386ab0c620ed430b8a81114203440d291f911e60c4c2c085eb096d0f9e45080af100a012c00b92590302204440487f311e60f9c43b855d15b22d445d38c0317fa2c645dd8bdd1c3a2de419e85c5084e07a4623926710462754521868708ae123c6f289588abb17ac361852d1b16290c392855d17d11c9636185c525261bf4339872490ef23cc5d48c0d15ba2d546038bbd17be2dec6248c47153521b62f58a6c90c31e3c8fb44b790c21b5c25b8ba690c358845548d8b0a5920163e491208a8b239c7fc952487ff006c5c040af914202ba15acb91056a2ff2193cf6318062f1caab92b317090a261448bf0815f20443f98809002e012c2a28c61015e12bc3d383ff1f3102be38e80af15d22ca45b08c1700362ebc5cc8bc3064e094c57c40af815e2e7c5c48acb178102be62880af0d0a2eb2057cc49084e2a5424e8cd7015e23a22a2c8091022012c3f991230ea6151425787a707ff0ffc6d347a788b22e7a1ffc82d08b20ffc5c445459012204402591230ea6005c3f985448ea72ba45948b61183e006c5d78b811786116469b8bf28e4b30340f48b848b3737045ee4581974e2a8c5e6455d97be2f745ba8bb70ce629b2296d4012b9e189c6e0810716e90ed6355923a83db08d410a404b9142012c233881309e2005c92c881110121fcc0f683b50aba48cc36b855d1f321204416852d2c4115760768545890220b4474852d954e2aac67f8ef906762e745c793d91721120660d8bc117e2526c9758e42876b03dc3558631150a4f820f6c813009613c4408935b076a4b0400b901d1012205492c87f303da101c202819d0d7205ac3f289eb27c2024c8dd8f630eae232c2558a9b186613946c58ed883db012c40984f110224d6c1da92c11012005c92c87f30896133c24082c30fca11cc0e990bf012614b49f080f703d914b640892c1002e20243f987570ea612ac280912103d912062258813009613c4408935b2582202400b92590fe6102c0ce89eb03d90ed616282351ed653e47164323a03a5882189cc1f1836300c1268be8836b526c5f8404b9022005c92c88090fe6) (ReplayFast.packedGroup 6 0x4cb4a2f872710e2335604e80990dd921c6a35912f0ab24b8c43882db0fdd334691a809d0b6251aa0f9c5db11f21f3431d8053113e07ca49fc5db11f2366c52488948f4f0df45d68ba70f4e2e1c49f8010999b03ec0214cbd813a544a649cbbb17725a7c70893610c82014425685b70a71324678c890e991b33fc95a4c0994e232f471041c388ba0774a3b412387fe2ffc6048baf1786048c8744105820a070a643d59f183527065928b5d15ca2f046d389c0990b20f43f5498da38e045a43ec87d02ea324a3ecc2970fb20ffc60488a113191f6631887d9243d31f68da8d5298f70ddc11e8d0f06e904e60718007027131ce5028e5d1a813196798843d1e6208f4632837898db13443af4c659e6208f43598d070c221d7a342cbad170e2ebc3c88684988f1e2c1298251158d0b460e082d1172d30f647a80188d0b2eb45cf8c510d091c76257871c986f105c54d8aa11376247c660848706562e245b68345191930d61e29098986719e46854c2daa6e2eda0dec1bd16de0ecc5cf4c2b852e2e949ec8ba697db385c5efcea726192f6647c863111892f565c4878b113e2f025e9c7cd0bb618ec44a88c517a34efc0f94bcf8bd61b64082862694cf19e45334bcd891e0c7c448498987b626225e5c45d1f512f2602891330bb618f47e68539094a039cb1a814c86071dd41818770836711740d94bb587a2494a5b9d395119d04de09b96b296cf33145558f5f00dd2d2e074814c96474e6c37e4b0d8cfe3eb2047cef1011e1e0257cc5eb0ce637dc3124ae79cbe350a56dccbd1c0d2b363708ecc95971edc2e8888a957f1bdc37c85691bc5159e4958d15044a1d3a048c0670ade159c15f90ed01212a463d98012950b20dc6684a658c661872515c6dd08ba23aa43bc427256916561c08a408a8b1d6c879823d046a0ed2107c20f047d0646207848a8087227c02140d58da6367a050c10301aa1814050813081831b7c68b40438182010c5e58023179a21dc3e381910cf219bc5ec8bcf11ea29ea1ebc6c71d9615120c8c19116e60f5c0608bd3105a16544508bb52492579c1d78aa91376396c3de846717151ef63c88c89113239a22cacbd307ae06445b9804300462f345e58ba11b9631cc50241918b2a06423dac0af20c1165602180230dae2f320c8c8a1176a0f5c426819117160eb45e982530f2220b46c987bd0f690f5e0218023179a2f2c5668b45161a2f5401286d717b219e41eb811f11423fcc5338aa687af010c0118bcd179621dc36b8b7307ae16545e743d78086008c5e68bcb004a2f6433c80c110ee1f1c31d88f9118a22845da8e1b17420f741eb4877914221da509c66f1c7d21de5e4804300462f345e58bd32492071a021c8a1008519d6080862c8087010c5c58bb50cea2f4c43b80c08ceb2f4c0218b8b0cea2f545da8ba10e2320b438846758cea2e840608bd300862e2c5da8877a2462f2408e877b16e519d60128bd917a6010c5c58bb504a62ed45668b45161a49244914043914219d41ee913917420f845b98bd3176a21dc5ea9249105a010a43bcb73159a2d145868025194a2f6233ac8a1176a03045e991231792284c33a88f924922f3c9658d8f16e617ac55f8bcc8ceb03048918bc917a622845da8acd168a2f5433a8bcf15962dcc41695e710ee2aa233ac8a1176a064433a4a13818222845da87c9118a18c431c8675179d27fe3618dc7254d1b569019159266d077e27785eb13ea289431486d5020a2c8a060c8a1176a077c0128bd901822b345a28b0d13fe2f3c31888f914261f3c01788c516e60f746528ba09427077c4ff8bcf11f2030431888a1176a00945ec8bd31716094c51587cd142623149248aa925aa0e8c4dd8ba107be48fa515cbd317a2030431888a1176a1cac5e484ef27d2298c4ee9393179a489cb5986952181284e0ef89ff179e23e406088a124923fcc0088a8493ff22845e881df018228ac5e48a651716284c5e98bb504a61e2c3668acd168a26ec72d825113fe4df4086810b16be3512532c7cd0dde2ed4818867494571b344508bb517a62f443958acd168a1e2427784ed1426362c72d862b1c6a5aba509c6cd11424de24ffcbd3176a094c9248ff3075a31920efcbd317aa54545ec81df179a2f4c41688a1018238a447a8bcf17a62ed463e8abf0ceb4b2c5b941df97a654545ec81df179e2f4c5ea882d018239ac5e988a1159631f20efc6c717a62f5441688e71552362c4dd81df16e63e3caa041df97a22f545e9951517b21b1c41688e71552396c5558ef9155a3b0c50986750f0a43bc6c58acd168a2c344ff8b8b2d520cac12891ed0ff2219c871892f15c623bc0ef4a1397a620b43c290ef159a2d1458686f90dee07a40f381e10b7a2dcc4ac89ff10c62e2c3fc825121c527be363866f0bca1e145028aa91e6a28ac2ff40c1aa822f4c0118bcd13de2f445e5837d0bca1cac5668b45161a29940128bd90cf2284c4658ec72caa1ffc497892d01822aa47178ff32bce1b746764a6586fa2dcc5e585e517a21cac5668b45161a2f543c2882d2bce580c5548aa715562abc7978f351cb6269c50d8ef9123e35047b683590c0617fc06d827d24c527beaa08bd317a22f2c0118bcd13de2f2432086d70bca1cac1be8d9304aa2e841ef8a9117b200944ff905b14c92a465e88acd168a545441787cd179e23e446249ef8dae))))) (q (q (q (ReplayFast.packedGroup 6 0x4c9c85046bd87760e9446385f50c96291c01788a125b5192e450905c875733fc6de89c708a6537c0c48c490ade589c19f91ab052e34c420e83ab004e02dc499892f125625f44cc894912c21af43928c4b0c96289c1dd80e3186617e40b080850e7a278a325c1ff0c9608a2392cbf31b760ffa325cdbd0312114c1a883eb04f6543484d917113a2021441a8cd702c2192c47646bd99fe31246de856f138e114ca6f8189067e46ac14b841d1a62589c1d58027125e2524499897d125602dc2fa80e3077632d40ff8219045208043fa8b291d390eae1b2836907720eec01481ff07fe24cc6258d38852f0a5c5a683ab16ca029c052841d08a6122c4e88cd70d7a034439290fc8d7b34fc0088b55265a2d4227bc64d13c50eae02e805900fe020402d807d09ee318c456808100fe01f402e805900b60eac5a088a31bf62d0a2afc0d106d2085c06344f799fe107446687f3077a34c465a82171d5e1d6a14bccff1b7a17d433c8b5109ee0a5c5b244f78bc613dc59c833f083a19e467f8cc70fe6229c5a88d3119b6278c2af80d706d2085c39f8b59152243643b0455f867e278c67f8cc700fe01f402c89c70abe25944ca81610e7a4b7a2afc33f13c6016c698897b1ba6080639f820089ef33fc33c8cc700fe01f402c89c71a62107419f83c108a60d94b1394df01ae17e40b089e312ce32dc39e4497892e44aa262c07900ea1af224cc4990ca2243c2af894d0b2613144f684f69ad31f3c4a980551c8935960bb840a9abb507435090a69ab74b840104d5987460dd2305c6110c1631ea362c5bd0d8a1bda28fc51f018d353681d86eb0cc5004e3d880128d9331949da43e78d920f9a6a1c72f0696266a69cc97d045134de4088cc314f6435c46d82810f9636aa697ccc1287133e689388da9983153c40b86a31dad304634a817516bb1b943324a3b803e2f7a3ddc2e9034a01ea28fc22f047201ec075961a82ab21043f582b7294103b6450829702aa40748dd80af14761eec7da80ed2c0a37f428f92cb15160344121840f07be0dd251dc29702aa40748dd80af113e563c7da96211bfa4b2c5548aad04863cd46c58ec30c8218524bfd3072085055644f81548c3f3b945be8071177d15f65c28bc7020e28ec97641558dde02bc28280232b1e3044076861f11ce2aa45538aab1cb633fc4f08ef90afa2bc45988b69173a30546018c1b1d2a3c6c1958e171a52219c3fb87f90b1a171c5068a0f126e24b433d8155163515f67639091191a2d645fd8c0f172a2b84870857d0cf21e441c78867226e194230fd58f190e20b430f949b172e2ff45728b5d164a303c3fa897f191903b6011801b114203b2608c0af2b1e008c6608b2915d22d845cc8c1107fe2ffc60f8c170f1659d439583c50dba1b6c33c8d111a5224dc4958ef319f134a6128883908b63d0a688c7ff2716590267cc1e308562dca660c0af004632be77292eb0dae07046014c8d83821fd4a4d88ca98df232c4bfcc39152a276c32987f511962a5466b8a9b1e6a239c4758cdf106606e46218a0112fe157c25c854092ff25fc30380b72139147e80e851f1d6246ec7b18aa719fe2aa479a86031f362fdc5f5813b17dd148e67c93d882cb19e40b240af815e3442240cb81245a2f0a076cf9901d902be450889f015d046e2ea84d50a7102be05787c70eb61d6411e823518de135403d84cb099e046c9ad816b080d046e6948caf015e1f1c3ac8c6f0046014c021848102361fac41585b10b4e56ec29b863b0a4531be01191db2c1512060218023055622847f0811b082e12046608bf317fe32344dc4481882e31bc5cb8481105a56ea637c32b15e658b46374d298f8e344444f80af00461d6c3ac84d5099613c45ef8b5b0b2202748ed4d11913e1f1c05780230eb61d6455284d509962f7a657c7c71a520a5c89a8811154a1d6482587ee8c2b384425686f70c2a243a2e1caad1d862aa46c58f351c22344498d8caf18ea170c83a4d298f8e03ec52b80fb1a2f1f1c687d13510222d6c3ac91db09aa132c04e859117bd33f607a92530c32134c9ad4cfb87be008c6cb80f51b0a494a55cc7ff100224bc2138f411572242a678c23300f533b630b861301e6313ca1b4ce98506010a672c0f518f530de2ec8c3683bf13bc4d88d3119320c0c0ef4cd98f2e34bc8bb4cd1a7d2325c52e4c378d4e45325efc7eb0fde16b42ac4af78a7a2926804884a90e3476c1cf48038cf21b5c294470d97be219a1ecc70d004500763f9882900ea0bac17082ed06f249a41ec8405199638b420594f915760264065920f00390f66021811b186e4a520f9c40508d611a40104145850a1a1209fc7cd11f2176c438813f00f2160c6ab413f90e204fc0f9863b0f9a23e446285db07b23cdc38f814503de07c480c9207004212946cd8d6309c10f66438813f0c761f3447c88c503e60f646d985db004a227c0118af70d7a01d40f88d570e4e20242708803003e234c04e8fd5099e2922401c6c11ec61bb404c847728d620ac401493f80f216146ab4871a31a23e42ed863b0f9a23140f9924b028a1c9c2d786c10e5204fc1ec8db3113e008c7fd8f630dda007c04c81d703a242dca35882b100624fc4069348900749241b78802827f07cc31d87cd11f223142ed88710c3204fc925487191f21f3444f81f30c7623142ed84c909a63344903813f028a) (ReplayFast.packedGroup 6 0x16c040805900ba12dc5a1828716d200945b0882d0f22486c53b8e5b0e5639a487e428780fa01fc02d808100b2017425b8b4304f6231c1438b61051a2cf41d380ed0382448c5ac43a7850e2d8403e807f00b6020402c805d096e2d0c3c88b49074e4d545aa43a780fa01fc02d808100b201745a184ef014e028c054882d24361c3453b8b511e4e008cb5984ad0a290a361438b6100fa01fc02d808100b2017425b8b430f22029c054828d14ee20b4433428d850e2d8403e807f00b6020402c805d096e2d0c3c8898b21fa01f403f805b0102016402e84b71686029c05183a720dd0a1e14383ad21f90a1e14394e1114211645a0428780fa01fc02d808100b2017425b8b43014e028c4ea898b051a1e2c5ac8d711142085c5a08253050d0a364c5807d00fe016c040805900ba12dc5a180a701460a3412990fc8c9b1324309455f884e2cf227bc809190912de44f80d9ab0e2d92035d13500d645ec408875916b6343c2ba95271e625982035c0d900d5118e44f8b6488c31fac4468d4906120cda1fcc2df1e590f0e47a88c287834c3458c43bfa7fa2d72170c01708160b8435f4013802e004c6aa43b5876a19fc33e8932876b233c465842b0ffe24ca1d5c62f1a490bf603d94031a450b3e0b7887c852f1d643ad84d9045e08e41da807a84571f4c1f0852500a203a4115807a84030f8407a925326e2254c0ffc6191d321aea092c02512a6149407484431f7201ec19a9422818b28e471440bb9ac6207cacb408599fe331c20e88cf0ade02ec16b8029024a0a5c4e3833f08a6589ca6f81ff031224cc53480c513c6193404240c585ae4d12042c0bb19fe331c16b841d119e15bc14b8029126626644898967138e0cfc85e80c502c202140dc87248273051c0a5863d00ad02ee698833f083a0da40138125052e33fc66388cf0ade064c05d873723fe0cfc4e38cff08a646aa05dcd31067e10741b48cff119e064c0138a27027217e405d82011e5108a681b87ea840333fc20e88cf198e15bc14b89c7067e25144a5896112260b3c8d583f908c619340b041399a620cfc20e836919fe233c0c98cc70ade009c5138033052e278c09c83c301a62cb460992852c8d04e619f89e319fe331c698841d06d2233c0c9856f004e289c0928033052e271c1a8813918262c848ff9313059e46ac45183f9181e02dc3998731121a24444b3894b1332118495a80e2827333fc20e88cf0326331c2b78027052e271c19f8a5b070a244c49989671296266409c90bd0cf20eaa092c033052e271c6988cff083a0cfc66388cf1cf21fcc2b787f5045217d41e0867f0402289c1b48027125a244c499894b133204e41e18125077e2cb46098b9b19622f9c2f58b13235236c2100c3c1138e33fc20e884d1cf2233c663856f052e19fc014893313320bf4326897d067e278c10c8200878308a42fa8cff083a233c663856f1cf20a5c698835109ee1cf401484b704f60f041418fa50dde443225bc4f70e7a33fc66387f5083a233c73c89c7096d13de1f5835119fe00cc4268cc70fe61fd420e88cf0cda08a42fa856f1cf20a5c4e38d31067e2bb46008c1329de32c4548875b0abe085c8b283690326244c499910d129626643778139023e191a114ccff052e00cc4768aed109a2fd4138899112c2317c27b841d119e331c4e38d31067e086411486bd06d123b627b8cff109a331c3fa8e79083a233c4e3873d043212de114818925be0bf40ff92c9132908a60148cff198e1fd420e88cf0ade39e414b89c7067e244c49984b712ce25f44cc89e304520bf406281ff2bb50eae67f8c5f083a233c66389c7067e17e406b89e302c206e41d5473d99fe10744678cc70ade39e414b89c71a620cfc51383690786009c0c989131266259c4a5899902721af62fc80d713c60eac230c46108c61cf483643abac4e537c1d5873c89ef33fc20e8033109a233c663856f1cf20a5c4e38d31067e192495a867f1e3a2b5458a8913126624bc4a58999043213dc5138369078604e227bccff083a233c33f8cc70ade0a5c4e3833f09ee1af2392d1712c4d0bf620e833f07ea4b7c17e91708d7b12dc4f1464b97de19e45fd45e1965a2bb462244f78c9a17c40ff92de896f0b5ca348200875332241298c9a837b0d440de8b8907522db21d5c08502c100ce4e38cff067e31242298dbd0fe6589ca6f82ab0756192c39b84b7113e00cc5f880230e5613dc5f54033867e33fc6de8c490fe6271c229962705560eac3258737096e34c457d94df031215bc8d5829706a20fac35e864900662b0488686ef031900ce22989c719fe312432586bd067e413ca6f81531b7a19b433487f32c4e0aac1d5889f1a621f3c360873708a6107419f835111421fac9528ff9105640dc72d8aaf0dca247c019861715fe034481885e080670fac31a8639006651d4a6c46bd867e33fc6de8c490fe6271c229962705560eac3368d31083a22843f587ef107e476c309861b0c7203442f0d07906c912de6988cff083a0cfc2fa92d71b764ad425b8c85004512de6988cff083a231c2f08bf9005e12da325c3ab109a33fc6de89c708a6537c0c48c490ade0cfc8d582971a62192c66491fe8c97192c67f8dbd18921fcc1d586bd07760e9442689c708a6537c0c4856f0cda0cfc8d58d31083a1c9401788a117722efc5de8639232e2eec2af86168e4b)) (q (ReplayFast.packedGroup 6 0x601b8b2d115a00045928037165a0ec44518b08806f000444f8b24800b20fc80a400385b247fa000c03702ce0004596878d0f2a1e1c5948b01164220241464001807a04c458c85eb00721b5c3168d8b155228944f08cff010600140018001156200ec58e8eb11652009459886730ca2194c1e08f79119e20043ff818715e90f060988b190bd600e401e86d70c5a362c554803b163a3ac45948025166228944f08cff1562118a01dc03d02622c642f580390dae18b46c58aa9078204c401b81670ec620ac4168b2911f200ec59087890f162c44580863b0bb600bc1ebc8c517a2224a01dc8f90096217c44585d323b61fa201bc131163217ac0b38763007600dc01c8ab1007a22a459683d716621b5c3168a25145233fc4f089f9193235143bb8b211056012c3ac84ad105a2ca42318b1d11f2222c2db85db0a2a2c42231c0590ce63de446786510ca60b642b1818723fd0f5e4548b2d07ae00945948131163217ac01c803d11ea40742378a0487af04c458c85eb02ce00ec01c803d14f62c843959250826304c459688a902622cb46fd8b21002e059c3ca8b01051b47646ce8b048263059c3b1803b006e00f4011828d0c625acc34a84ad02622ca441683d70eee298c66283d91662070459091610a2e2c421ecc0230c6223d41ec43d78f0a1e3c5909161162104c6011932d01a21a540128bd916620e8c4508b09026254bc5828ce119ea4e02098c02311422c245ec83a3265a034401d8037007200f457e89b70262226c79e8956858323e40118695265a18c42ed8f37033e4532146cb1d051a362c55488a11b2a2c22146cb1d0d9a00e401e862a82cf1d8c01d8039007a1e0c7598b2d051a2c843958d4514ba298c69689dd15be2c540b38b191ce65acc58e86cd0c55059e01e803b0f060a345908d4514c6277401c8166851b3acc5968783007600f43e087c716520a3458e907d13e632cc6b58775112e484a146ceb3165a1f045948783007600e401e882d0eee298c4ee8adf162a4d3458c81678bd61b5c316412d892a409a06cc0eb022d02a616282bd02e2059c2a6807a814f026404d81f31c5902965ff80251801028e80e927b11d50206021807f15522a9c4dd8033058101fe626889d11cd01f6503854080bb1dfc8c3405b8d1640f202cc05b00b2017403e807f0102036459c828d16ca118c5a183d716d212c45a880230bbe18c40518b490fa647c42af86bc814712c45a8828d16ca118c01185df2d6612b499680d1014e01f403f805b0102016402e8b430146029405484ef0a2627f44af812d020e43f22efc28d16ca1ea4053455f851a2d9406c8b3917b222841ee86be89630a345b290fd014e080608384591b61029e1eb8b6900fa01fc02d808100b201742318b43051a2d9406c8b39166a029c5a6802316a219e436b820116aa00bc5b081c1105a2d6429484670abd08061468b6508c62cd4053802316a21b5c5a683d716d219e403e807f00b6020402c805d1686036459c80a501524d844ff8a4316923cd46c587d30c8201445778e47121d029e2ef828d16ca18e406c8b3907ae12c40538b6111f2228410086bf96821cf459e40a787ae2da403e807f00b6020402c805d08c62d0c1468b6503821afc05344b18bbe0a345b2863901b22ce41f088c509621e0c0538b608bbf118c1468b6501b22ce45a885df167a18e487e873d87ae2da421380a5074a116439e8ab716e51cf61eb8b69084e0e9487a8d3527010f5e231828d16ca036459c83d70e7a2d4434f80c510da2cd42ef89cf0c722a8ca1c88d7127233b4abd80e890db0a345b2873d16a20f5c06288f50f532d5496590fc8e7b0f5c1468b65004a2d8403e807f00b6020402c805d08c62d0c05387850d7f1e3c5ac91231691029e03e807f00b6020402c805d08c62d0c05380a91df50f5e1468b650d7e2cf41eb907f16a90f5e5a683d7051a2d94231802316a219bc43690fc87af0a345b286bf167a03ec231802316a22d3401280a50e7a2d5433783d68d7f0a345b2846300462d445a6802516c201f403f805b0102016402e8b4301b22ce405483510d7e037459a873d07c22d5436693611426290c5a48d8b222207da35fc28d16ca118c0118b511ec62d340128b6101521afc39e8b550cde2d4c9b0473d851a2d94231802316a22d3403e807f00b6020402c805d1686036447a88a112422d04392c459038d1afe1468b6508c6008c5a8807d00fe016c040805900ba2d0c05180a5077604d44ab8cd714091af663181c116c1118e14684628d77319430d84d9248e0de225bc40702d705ac03d43a78c66517c0799172851b0a3445640b1879e02c2146c3b11682020403f807d00ba016402d88a3168622a43c183bd167a0e8c06c8b391bf64d4c5ac428781ea393c11b945e81b303641438b69004a2d8425b83a700462d4403e807f00b6020402c805d16861e44416828d24362d645398cd71dbe239c5a286c70d5e2d521d3c28716d20e9c5aa88f5096e18c41ec8b5100fa01fc02d808100b201745a1802516c220b43c880a701521c321d3c3a716920a1c5b4802516c201f403f805b0102016402e84b716861aec5a8869f105a0a343d48b59168a34bc8d746bb874e2d2403e807f00b6020402c805d096e2d0c1438b69004a2d843c891ef1e750e9e1438b69004a09ec1468b59224602ba146c07d00fe) (ReplayFast.packedGroup 6 0x18d48f344218d4201d416380eb1fda19921f7ce9f058a2a5c91480d8877f0014450800305262f0c09b889d0fe63ee43508d4d0752010c0b784b48753228409b889d23e90016450800305262f0c18a883f000a539caf596890aaa203435086690cc61ae40b78a810c36234c31a81b9803e4c3a002c059000222841498bc3062a20fc2c49073177e1cac09b8bbd113a2eec14e8673000a40143f481810fe6232c8658a9519ae276c69f8cdf0ca60fbc06181b920cd00160008059114204dc5de8bbb0ce60a741498bc3062a20fc2c48bbf113a2b2429d85530a92194461c89e113be1ffc5538a9f1a7e233c2258421081e010c1db8005096d0c564508137113a2ef41498bc3000641cc44f9123176e012c18a94e7107e2eec14e87e9272619cc29d91bd14490c5644f88a100960a4c5e1885f0006448c5db87c1026e2ef483990b507520c5423382b9219a03dc3508d57116a185a1d4cbbb15264e4c4158ada862b228400182931786217c268889f009635c43e08137062a3574a0e8283154a38241748d6500850c56450800305262f0c42f84d109b2227c0258d71026e353410d8283154a010c3f5903727b60ea210dc51f047208bc54b866100f648a408b4137913e04dc025813709be22841498bc311f2000c3188fb9101e1aac785861701e606940cf88810e523cdc2e9886f261e455c37688bf003e335423b82c6826f22841498bc311f2227c09b81bd89e22f4a09bc1371142137c1498bc3000606f43ac875b052e136426880cf954a227c5ef87eb0bbe40dc1df8e09019d06f64508bb7026e0a4c5e188f9000606f410d8e6d1a9201ea10dd07311422efc3c4800305262f0c27784df173e20ac81b8d4714ba32640428aab098a010a0dec63100ee01d43558f0b0c2e13748f381a50332067c00f8c67187e4fd4203831503ae1c8a09bc8a109be2e7c1498bc30dde000c83987830f9e1f043e6813717122efc5db8bbb053a1b5c0de8d1b008612c41db9597043512c6450889f096240da10dd1e5076e500cb5841bd80b2000436b84ef0e562e241118ac9037a2dc402481df19b2261c66e92651f5612f42598343149e2ae410d44df91420a4c5e180030c6241cc87582b9177e1cac7dc84df0f061f3409b8bb717760a7436b93931e46289441589e1200a479429d8cb92d61137e02c800111420a4c5e180030c6243ac15c8fb9177e23e45478b710dde41cc44f8bd907ba2f4c61b8bd517122edc03d8d2909de352441590371a8e06b45318c9916cd0ae63e08d6321e50a4e00188c7114241cc426829322462edc9aa8bbd0c620ae45cf90eb049a2eec9a691288573000c4509073118e21341499123176e4d545de8631105a227c1a884df1776177c99696b3269a457426c84e311d2239c360866501961ae40cc924905723824522926889c722844639073109a0a4c0019123176e4d545de84df17765acc26c932d113e177c553803300860abc06387bb269d137e00188a120e6231c4268293224609345db4003918e2284839889f00462ee45dd86790dae000c5db84df05262f0c057882d08ce14a42138b9e89bf0164450889f0046000c5db8bbb17723d8c564907309c62e7c26f8bbf0a262ef441784ba8a272ee40118bbb11f213c45b880dd242e1fcc5e944f1805e04fa26fc8a100062edc3e6889f00462ee45dd86791ec64e944508bbb0dae227c986882b10be012c25687e91c2214ec26f44e39142000c5db87cd113e008c5dd86d7177219e48ea804309c62efc249846709e204fc5b88bbd0b2a320a271c05920e61cac450889f0046000c5db8bb9177619e47b18ac909762a9c4178c97177a0f7409f44bb80b2000438986d70cf24c344758cdf1456245450384bb109e243c6488a25097229aa25dc05900021cac36b86790eca13cc68885411872194440089df153e596a001c8a1113e008c5dd86d7177219e47b18ac920e613bc63f8fd909c6324451284bb19fe2784329818500b2093446780031195138e277884e898b0ff47038c1117790f963cb8d78875322845c49073118e20ac44f9123176e1e5c1d48bbd113a381c7568aa9112e362cae743a98c625ac430b915d09b2354c06586b9057208cc80483e4862b44bc3768722811b23e43e083e309620c5489786ed01190c5638b81a3127e146403d408d91f21f041f184b1118a00948978727004221bc18a87590eb60ea4262808d1b550ea610b866d0afe047c1d1882b28060ba466592692272010c2718b9d178e306c7d387970751138e1d18d510f4e2c5a258c63f00ae23e4012882b013607bc28984b111761454393872310de177c28b8d710eb22a9427145df8d2a008a28bc02511f21c8c33682ef0afe20ac28b457f80b200045d18be915a22e3432e8bb685df01640008bab177e0bbc5708b950afe305228bc5170abf2eb45cb89c11835145ea3a8c9915560ff228ac8a50c7e015c0f786c10dca075c0ea81d10292354c924804311e22aa44d789bb1cb6562c3da870f28ea3282258c1ef11f218fc0a784b11189144e0f788f90c7e0f7c6d9814f096321d40ea872688df220c465434f80020d3a231cc77218e2e521e0d4031d165012146ceff17ad059e5eb8c1918262f14395838882631e5460b4083a34601ea01ec24f04b22e5a01dc0e706e900e61f983fb030e460201bc059000219e42f287f518dd))) (q (q (ReplayFast.packedGroup 6 0x45c0748b472581049644f8023000a18d4062912300062284453861701a204940dc8033249253c434280430006228444f8aa9154e26bc4dd870f19420bc40c64033913e008c1678032837301640008fb51b025814366852b123248da092c89f0046001431a8617224600941418043062a40dc0ba93db1aa5031634e8d2281032e5c5ca81c11731005e26c875726ad0016002889f0046005c0638081283a319c56b8d4d0a9e01ec06280f7046a03640758a972c35031644f8023000a005c040941d15ae35342a78c67018e086c03d823f19d259c40b792891d7d02060028017018e08e411e82dd04660ba462e8d6519d1001644f8023114203140dc883f0a02020403c880f0bba00146a6839f0fde56240218b5b2a6a0b7c16d812500ae0a0c5838379250e2b3c04941258f9e225445b82a0800b03140dc90371056001444f87e7024a05d4206840b0896075c20786650cda2d1c60d94c3182a2fa447381379cba51d2092c1b90fce479c2ab80c5107e020403c85dd101e21044158005113e008c00188a10086117c6268aa719fe04dc30986190cda0a5414181252b06246a14ac89f004622840498231042a09dc1ee8d68826f22d445c88bd112a0cd417182e506e60a0a040c0c5037240dc4158005113e008c00188a1283a40ec2a791e70fce12d403d8f61163e03cca5386c1008602047f88ba3175a04dc55441b9818a227c0118315063250741cc8d4d0cc61fa414a81b911a50e6606283192942227c011941d00060c54021845f000a22848cf91e7096a3c2c58f80f3116a22e41cd888b0d821fcc48d841709390c664078abb0fd6467c16d88911166223a18ac89f00463a7c1db8b0b294205bc334887d034a12d214ed2cb16e904de72d8d8b1d8251d45be40c5800a227c7da820d0046000c09b80c50c720a4e9658242826f1b3444f8003114219b4b108aa9155a362c7618e67182e3b041ff40c5800a227c011861306da479caf14005913e008c012869f018a22d495191e71d4619a440c8a808007228444f907300062f1c0128bc3105a0014021813700460f6434f80c51dbe22cc45a8aaf2546581c48f84a70526295c18a8aff2abd0a4e0218453004a2e7c8e58aa3135904de4508bbb0dae00148398003178e00945e1882d113e0e645548d8b1cb604dc5de88f505262edca3a8fd9177e36b45dc4293914200140018bc71a2e22840018bc7004a2eec36b889f000a010c1cc8aa7053a41cc5df872b190222840018bc7026e41fc5de41379142000c5e3802517761b5c44f800500860e6455389e11552362c14e8bc320e61bbc95391c3176e04dc5df8293173e0c544f78bb8862b22840018bc7004a41cc00ac0150c6a10f49238f311a45005631a8014826f22845dd8003178e009436b889f000a0e645548d8b20e64a9c5db86ef155a3b0c79a829d22461f1c0578bb908ce0c52002c8a100062f1c0128bc320e6001461e8bbd059e2eec5028aa91b1604dc83988a100062f1c0128bc3000a0b3c5dd8a05155a3b0c5548f35113e03ec5cf8181187a2ef414e829322461f1c0578bb9062b1e6c649429397862b245df8a3705250b3e21d8a83059d0a4e02c80010e5620b45028aa915563cbc72d89a718ae3be40bd88ef068643bc62c40059142000c5e38025178641cc002866d187a509467c8bbd287222d46608bbb0f3628145dc8aa90c26362c2698137a54e2eda002c8a100062f1c0028137053a2eec36b9073004a2f0c5028aad1d8603ec5cf83eb113e30f46279493177a1fa4b05807b1cce169c5db8a1f17721ac42698586826f009444f8a83189e3a8a002c8a100062f1c0128bc320e6227c29d80050046153c019ca4b00f500165dd829d0dae4abc5024003914241cc0018293178604dc5de889d062a2efc395800500662eec14e8673063214ec8ed8651146627844ef8d8b134e2a9c54f92a71a7e381c4678bb707da20ac31a8043076e3c2c9a5431980b2228409b8bbd00662eec339829d000a41cc18a8bbf0e560a4c5e1889d15920ea402181c9057a0b0c01081ad0632401403d882b0ab6381c2948aa9154e269c67f89e11ef2194c40080c3030e520218cc8a100060a4c5e183150752010c0e482c5057a04dc5de8033177619cc18c88cf081e109c5cf80f724f90c664508137177a00cc5dd8673053a000c8398a9b152a362c66b89db254e4a2c5db81a9034a18d430b41c98fde1fc47dc81c9063240da1d4c8a1026e2ef40198bbb0ce622748ea4033800a22840018137177a231c1df80331056381c5538cff075235343f7866d283a233c15e9274875322840198293178640dc3f383a927b60fbc764804287df01640018315075212d44508293178600cc3f38557177e20ac8398137177a381c5548e5b28ea2edcb338aad1d862a9c67f872b113a2b2444f8085083e45245cf809301ee33ec03d8b7104620854124877909ea07a48dc8b228753228401987e7105604dc5de8e07154e33fc463866d0cbe233c207840b24e900ce1df88a1062a000c09b889d0fd61fa42a78557075201ec29e82dd05be0af401984b506f219b487d40338086024c0748b9f0066274c8e543a980b20004450800305262f0c18a83bf0fd2155c3f5800520e62efc39581371592060435083ef00860ea43ff8801125610840fd8df3096a03dc5cf9139134e4a9225ac61b0c2e) (ReplayFast.packedGroup 6 0x1dcc3824017800a18c4875917300f21c6c11e84d1002e0dcc16f8bde856b18c445d912d05691dce1298772856b22ec45b83a3113e001400188a10d0a0f8c38e833d00361dfc41683fd155226bc6648459105a0cf415a888505a64e0a3bfcda7172e2ff496a80108ef32e445cb8b99049a2e323b9c50b0dae50b45ff8b791bc220b478f4705a24609ec00188a1113e1dcc4168ae907fe2f9495d94bd020e0ecc024829518f6255c382477384a6239c5548d8b1cb61dcc44b852c8e7b1b5c6578bfe876b041c1d9839080b301641da45e180b217822e1c05923fd000600085c28123000402c80908e4f000402c8a6683bf016400081de8acf01642b347178002016455f470f80b2311a15fc05900020afa2cec0590002167235fc00100b2250a35ec00100b2248a35cc0590002263a330c059158d09f602c827c86b3000402c83588cbb016468a400980b2000400445f18002016453545df800201644f845998002016493145958002016491b458f800201644e5406f80020164037454580b20004652424b80b200041254183800201640c1452f80b255da293c00100b21662292c0011fb5147e02c80011b891466000905e84e30164138451780b250a228ac0591f95144e0008df289c7016470644df80020164aa340ff800203fa262c00120d5130e02c9488896f000402c88b0896b016472c44a780020164261443180b2000459f442180020164412441f800201644ac43ef8002016488743ed80b237321ecc0591c1d0efe02c80011b850ebe00080592cf10ea600080592cb50e7e02c80012ca50e6e02c80011bd50b4e02c82d28733000402c9082831f0164000818e87270004942431980020164a2b431580b220ba173c05928410b86000805914dd0b4602c8430859f000402c933a858300042f842af800232ea14ac05900024992110c00100b20882149c05916bd0a1602c858e84ef000484e423380b2000488e422b80b2443210fc00112210036000800c8437000448641d78002241a0e6c0011215072600089048373000402c8c42831b000402c893a82ab01640008936828b000402c8914824b000402c89308117000402c808a8223016448940cf80b224ca034c05900d1032e02c892e818f016449640c580b224aa03fc00120e900ce00089028047016464e4005913e008c002932d01a20f64001803300fe031c0658d81067a033c0628043074a4a942089154819f01fc0028033113e177cab280230c625acc1ec858310520bb4067884b0fc20c6cb2c9606819f0014019889f07b201fc01196b30b0620a417382ed0fe6031c0658d81265a034431885df11420db4599822b236a33bc43e86c1043d032e44f80230c625acc87583dd0196160c82a935681970f7444f80230c6243ac01985df2aca4cb41ec8c671d46024c2a7822d29924d745249680818f01fc0028033113e177cab280230c625acc99683d9018e43aca68801d18ce3a8c049854f00f608c457b401d9142227c2c1807b05da0bac1b983a30039031e03f80050066227c2ef956500465acc99683d91b020a140218c1100420b0ca5380c50b0601ec17682e12cb2483c18d8b26818b227c2ef95650046304401082c300664cb41ec8c671d464f749a887eb0a9e354c3dd8a49019501fe0028033113e177cab280232d664cb445082af269a136414b80c70a8a2a943dd87eb10964d440a280428067227c01186312d66177c01982af269a457426c8d71052e15140674033913e008c3188033005e1f3c5ec82c107ba455a019c89f004618c4b5980330a4a13c425891e48067227c01196b30bbe559491a863100a6481c8ab91e721d640ec81b9004800b227c0118003114200148918635018a00cc67d812500fe04440c6866d0c26185c26480f7012601ec7dc82bb04620554a5d418d913e001401980030046448c67d8635018a0494088807f11424b040c68b7b16fa2dfc5b686cd18f247544158315008506360018107113e008c0029123006633ec31a80c5024a0444450807f1fc24b0422c92cb180e30145c9941118f20e4441589b9062a33fc3eb411185263ed203fc89f0046001431a80c5006604943e983dd118a23fc03f9283283a57ac7dc887f2b3208dcb4082df06ee21e462e86110a5d01fe44f8023000a18d43e9803307ba2314062812511fe228467d91230006184c30b84c901ee024c03d8fb905760444a64853d2b4a010c924840f105609241a2807f110a2aa455389bb1cb6271c1c983f502a6199436083af16fa2dfc39587790c460e22092c69f146a5982019c059113e008c0028635018a448c00188a1024a0634012869f127200cc0689139249255f455194f10aaa23cc8da8aa9155e19944d789bb123e1b04375838d0716536478a81ad2baa4bf20c6c125113e008c0029123000606347da88ff1f1a0a4a0c6c003113e22840118005224604940c687d320624b04479800100b2000c0dc8add194a2dea0dcc003224617d444f80590002109c22c833d1b2a1b349658aa9154e127455e8b7d16fe26bc4dd8cff0ffe20044128faf144624aa0c6c7d31752360481892cb16dd049644f8023000a448c45081250cda1a7c177818d2c0a360416887d8831b227c0118125283a1a7c1418043057a4a0c33688a11f720edc0e4929118ba20ac81b8ccb0cb6197c13b81cd081e149c6c48feb0896)) (q (ReplayFast.packedGroup 6 0xf45f58f751b6100f60018459000a00f40018459000a005c45080fd06a23a3454c8327036b103c1e140fd8006041c13d80051ec6080456c8bfb17ba2e9c395878909de0f743b795b31bc249440218a2504ae03ec9ad8d2d19b633fc601855b2532023625f8cad0e8e0b5c297405988ce00bc00b80050006228422c8059064e023407e8b6f23162de207ec459020e3a346d88ba6811b2b545bb85451749016600b8a3c807b2de40e38b74805f00f4017801b01fa20b400280171ec6000c450889f036a2b545f58bdb08b24c343c784ef15523d1c4dd808d147a119c02c8421174906d601e802f003603f44168005002e3d8c00188a1113e06d45ee84590dae4c34553820d0f92119c7138ba323160162106c20d17c21cac12a8c2d199a2e8a0dac03d01fa000c22c84ef005e006c4168005002e3d8c377889f036a08fc46382b50dae32fc93c42b595b20fb45fd423f8e7a3b6a0dac4ef005e006c3c7882d000a005c7b1800308ce1c4c47481c71e8e2aa456c8ba7074a0c6207ec03d005e006c1f08005002e3d8c00188a1113e2ff45f18bf11b4e2c4c6d88011020204345548aaf1e6a247c07e8c0f0f92119c7138bad2316306a07ecbf117fa2b9431f84bf1c2218140da86770cf603441e1841f0296103c889403d8c7e047c00b80050006228444f803d07be08fc426802511f2231402c80fd15ca2ff45f88da700221c9c55340fd8006116444f88a1000a009402c8003000a05cc1d687830f820ad441b883904a63d8c450889f01fa2b645fd8bdd17d61cacb3a84ef24a23344086868d0d160ae60aa80c481fb1f040088aa91e5e26ec72d8d7719121c3c44c80fc856b23a455489bb1cb639f40b9423f8036318411f845902e620b412983ad1e8a50b49fd8aa91376396c3de423f80ae2ff49758da7172e0eb41958db12c420404557814f123e076c246403d802e001400188a1113e00f400d8685056a08fc5fe8bf11b4e2e5c8c5821918361abc02142b582260a5c11fc459047d0a5e7b18ae525d62fc41258b96847f1c440b9cb91171a071c5c74113981e2e543888baa807b001400b8f630006228444f8025007a05cc02c811308b20a5c395823f17462b44218423f847e2e9c0e38ba4852f192c177423f867a3d8c395899b149e333c21841138abe303a046d383038e3e5202ccc1b095e300c5f481c717ed00f66b8889f00961f0447c80170eb200f41718d57047e176400f84da807b23e43e084b11119005e00288a1113e18c400b88f900b2448c3e08113007a00bc05d83a70eb21d6c70484d105c603a4446808d0c2d00f6089801700b21f0447c8631113e00f41f1411380b2005c31890eb0571016600b88f9000a000c450889f00b22a3c089811d97fa2dfc0838da71b61044e00b805902261f3c1ee8bd88227005c47c8059151e00140018113172208045b64113802e04fc47c8059151e000c0898b7d0ef62f82089c00304a6227c00b813f02e6228447c8059151e3f84002811d17ba2b44089411d8e56094c7f0850b09de4fa452e8a631a5a27746678de116f2044e22c8d290cc101660028017004a18c400188a1113e0164336811d005e13c417781730afe157c0898ba7158a11645c38c511a52094c330411389de1cac002800302262e448a085eb04a9044e39582f10225047600b80250006227c08e8ae518362eb42a28b7e823b005c0128003113e0474395969b15c230542a28b7c823b228402c866d002e0014001889f004a116408e8ba710d62dba08ec459067a04749c18e1c823b1164795829680b3005c00286310006228444f86130c2e12b4068802500b23bbc36b8ad90b2a2e9a02cc459004a047414b88eb0a562aa45538ba7175a2b14b4d8bab1e5e26ec6c58cff0bd65954316805909de25f45d182b509e223cc1c842b58ed24f243a54297983630546018bb30e5617ac19e924315d5047608388a71232116401288eb1552396c00e8595174e2eb4b4d8b6f270600bc2789416803b306c60a8c0317661cac2f5844e802f18c400280031142227c4538017052e1cf4b108459154e33fc00e8d8105a60cf429583a50cda246430b80d10b1e0ad200ec297113e228400280170e7a58845548d8b1376000c00e95711f1e090a00ec2eb003a0a5c44f88a1000a005c39e9621154e33fc55489bb000619b4a018611023a090c916804305da21fcb02411d8c62228414383df023a33f4a0742ed800a22848218f6f099e21c2175c01d052e227c4508005002e1cf4b108aa719fe2aa44dd863100065ac430c866d28060b4c07a8243245a010c21982bd26a238b2169c4591b020cf46de82b598363054601872b2705007614b889f1142001400b873d2c422aac77c8aa91cb626ec553800308b218c43f98ddf056a0bac176801d0cda0f4c6c082d3067a3f24484802b092e0ffc60d8c15100a12d21e9d4c71c86581200ec631002e0a5c6ef82b505da0bac3f9889f000a1cf400188a10c2612b41699571298e0072169d621155226ec79784591b023f2448483ff183627ec60a42b5a8060e1c03d42978c620f4a00bc631002e47a447a86a923be437446d4017913e005c3e4803d80960a5a00bd123113e318400286310006228415a80170d0a1c743bf8705003620b41fe8aa91376396c7b693bb007a094c56082d3094d1c16891889f18c2001400188a10ef2) (q (ReplayFast.packedGroup 6 0x9600b8005002a46ec7b18aa91b162a9c001889f0692042c4f19089005e2fc2004c017002a001480e800311424b0404c8f63237601f45bc8b7716f62af422c8d95072a028c55380250011026604c88a1002e00549608005203a000c44f8b7916fe2dec55e85eb08b236543398d8f154e0a7467f89e12246194c3288a4d16fa14ec395965527524e0c8ea88cf0fe61ffc1a4842b0fd2031481b8961035a057a04cc017000a000c03ec20125962fe2025d25501ea07fcab8403d8b4e195a017c5eb000a005c80e802f144a2a9c3b5862c805f17ac0028017203a000c67f89e1119e194c20781532516101c554844b1376362c076402593c233fc8dd88cb119e194c32887fd0ff6061c24d859300d201f200dc017002a2ecc44f8bad175236048a58baf1c0e4d545538ba322461f1c1c08ba4802b000c00a8345008603ec19e8017175200145d3889f004a452c80e88e71552362c8748b6f0616226c6e08ba30c822ab47618f3511421a143e9801b174a19bc30a401b800600541a2804301f60cf40028017203a0c2c5d4889b113e00948a58baf11ce2aa46c58dc11746228434287d3174e43a45b7805107c219048918b2b175602646398249067100560128005002e407400188a1113e229cb108aa91e6a362c00a8f63134e00bc31389190036041c1448b6f08b21ccc271401b914e4074b108aa91b163d8c31389190202269c5568ec3003600f4ae68f9d0c4a012c33792930d8a2e8c5548f35104601fa025c59b17f900f600d803d015e1a14089872b052d00f61f081f6805f009400b8005114203ec924827f1ec6407444f9621155a3b0c55389e11552362c001802f15ca301c5fe8bf1211219bc2df810b25261262017c02501f600bc00b80051142492413f8f63203a227cb108aad1d862aa46c589bb1e6a000c39987310e5600f423390811b0e363cac5403d980a47245f78ae117f6284c844931b1c22042c262402f808600147b188a1002e407444f96211552362c4dd80031dc64fbc380872b08ce187a00ac8a1004a001400b901d113e588455489bb005e03ec01e8ee325d22aa46c58025137603ec02188a1007a120472d8017000a40740018015105a218414e403d8c720f7cab8925511b2456a00ac025002e228400a402f804a000c22c88a1000a005c80e889f2c422aa4001802f134e17d4557891f137626bc5538123007a2b746038ba9243a04747e483a50e22042c4a292dd00663a3c1b3842501c500f64d38d8b002e001480e8003114e012c01e89190a5500f64d38d8b137626bc00b8005203a000c44f803d023a2ff49dd8aeb040e042c0e4849f1f4504766c589bb0e661cc40e4810b01db4214316404b800a005c80e889f2d362eb48918dc1174500f61d28fc90bea27841c5838d040e0434085894525ba00f406280e306ca0d9c208804b17fa19c48e0865102be1284052c21b12cd012e6448032805f5884557891f155a3b0c55489bb135e00bc2f585ef0bda2fe456c8bfd24662ffc9dd8aeb074a12d441682570c464b7401e85bd0392031497785610b3d00f62128c70805f17ac5d34017800a005c7b18003005e00f40258ad508b202945fb8059174a04fc076846714b1029600b80050096000c7e0803d005e009447a907f17e62e94388852b171e3e347ba404b807a00bc00280031142229c0259233023a23d40528173174e1c445c88f8d16f206d454c4173a0fe047600288a124662b6401e802f002e3d8c0018c0300b22e9c09f8bff01da07042338bfa80b30e940c789bb0841012e0018459007a00bc31d8017000a000c450889f00b2012c09f80ed08ce047439e827f140a19e40e08aa912fe390c5458d8b0fe6103c30f94c926a20144378411d823a305209fc63b11f21f3409f83dd118904763958af11dde3d8c60f8457190e03b4b018fd71d0a4e0c5548aa715562abc2be87d300a2139427984f506923cbc72d89e11df2247c29a82af06b219442568a030ae1012e02c803d005e005c00280031142227c025811d064e00742788aa908ad04760258059007a00bc31d8005113e19e408e882b105a09fc47c87cd0bb613c41eb411daa762d1c3f984271b0223e40de404b80b200f40178017113e047447c84f100962f4a08ec7c70006228444f8753015e20b44748aa9154e362c67f811d067a44e45d98c2b0dae4ad43f98071081e1d6c5b79351045e0f840288279067104764508753105a23a4557891f154e33fc55489bb135e02bc3e380051ec6227c4d390c30e66012c3ac875b09aa132c11c822f01662f7c03d9535013e060412f88f32aae4a5caea909101fb07240624059805e001400b8f630006009447a907f01fa01643e38a7a81fb0ffc5d786d729e9016683f88f5007a00bc00280171ec6228444f882d11d22aa44d78019078644e41b7840f134e3e3439583ca807b00bc00280170006228444f8da7007a2dfc278801b00b223d47c680af181e0a5c1228bac80b3227c0028bfd17e200f45bf801b00222a9c67f8c1b191a462c6078bad08ce02ba01ec005113e2ff44358002805f001400188a1113e00bc08e802f000a005c7b180031142227c01e80fd04a601645ee8b7508b21b5c1da8e3b0a5903f6001800508b205ca02cc003002e00147b1802f007a01645b1872516f101665c78b7716c62f6a01ec02f000a005c001805908b2) (ReplayFast.packedGroup 6 0xf0e40487eb1dce1fa48cf9490833b0a4c1a1819c817302e41e14561a48e47ac904455f87a2491c8f591508a6718dc8eb452d81ea543a290c8e314a61012285c343039913c6979803889c718dc233417f8d6605fa14ec811053a08d4b3084d921ad131e9ad84d90ebe0dc430d44c58eee1ccc0da44bf8c660f4467244b180ee18cc079861d19da1372233c64d08cd12be1db9402823b193408e44a7828a20ea24fc88d0e16223a24dc4270d7a0cf43b6419d8bde278a0b5c07900ee18cc8b940a985860af405480210a92154c0b540ad815a0672210c7ff018d09c6684811c848b48640aa8270815b000c60080ad078e2e42056c49b015a2fec0018c0107922de47598d98815b0914056842117750a5e31b82971349126e0018c01077a2e9a1afc74906be233224cc3db0f9640ba24bc7cb27d912064ce832c8843000c600878711462ff2107c7330399067600188ad180102b600183b11801004e3d88d550fe6521c9f686350c6e004c787881124b2228c1079229015a06742258420833b083c45187b11aaa004c92c881310224fb431b8635290e1fcc0ce420f8f62355440484d71daa1f84107419d833a3c3c91480ad08424d24924420f80261ec426b875d09f6083c1488780833b06740cc80ac884319b4350901d0842462446540138f62355440487b127da18dc31a84d71aaa004c89480f70c3617cc1ba88a307d1083ea4384d70f62355489f8ed50b42446a009c7b127da18dc02984d71e0e1d7410790b7154a007c3d893ed0c6a521c26b8d55002612043c084fd1dc11206423911b0efa14ca238c7ef0fd650242d68e2483ab07548b444678c26185c269922900f5115e35d860f0ebd11563958d45060606d2069c3430206034c8b140478e5620b43ce8aa915563cbc4c58e5b1df21d2c1478a8910ce12b40238f64889f185c30980f309b237a2210cc21178e25045c2440389b21b221ffc3db1f0a040457143fd87464d4c98042d99196233c76382d90ada170a12cc25908aa0e2a1f6c5c521610f8e0018c1887c31f0c26b862f0bb60f7c29c823900a50f7e317940322c10f76a1c91af151a44d21ebc319128e36f454f8ec3153626bc21383d7000e0d041b28c8301c50f5e6de8a9513b623ac22e8cdf084e0c640c689630582194c0c2916b0686057a1e9caa91b164e4a128c4590d7903b636b872b196635ac4ed829504a24aac710865109e603b21c7c329071d00de36b80368797148c00843c3816a0e321dac7eb26e622420a7c1ef022a053a1cac6d719ae276c68083190ca6258c0af438193b62c6a1b7c5e515362a5454f8f3513b63b0c30186531906441405b80e0830b02dc0c2815e86cf1a0c5548aa7155a3cd476189970df207a4393419f833e07e21acce150af6169219cca251b16336c5548e110c0612e42f84327954e27845548f350cf6180c0c28652863328ac66f81b8862f0984a1743118fe6321217ac2f503d50c2e41a824f11090c1e69981552cb90bd6092897285e32b9c8d042efa53e0bb62e380691429084e188821285d70f140f542d781ae037c07e42d3a52a520c54d864f134d0ad610f89e4855f01449b742a58d6634aa0bfc6b11e621a7ca1c817f062d0a763588f310d3e0aec51d427984f254d442087ea852f01441ed9103131109fe27e85d10a6d04be02883d504fe01ec09784c905120984b1a8b4a85130a9417182a684ff134c2e6853884db406454b86eb0396053a12fc7d11791091600190ae847f20d413642118fea0cac306420d906606e2104cef725dd0806552924c83ff396c6c5886083ef069c51641bd840a082418341b5831a260c12d418783de4e1c0a441838d82199c80e40ed81da15020b9d40908e1052e07a8f3111b2048a09fc82d17d9048e1ed948c823b024c30b411391aa568462740fb8d622084269966281db28040dc40af81ea0f6c11d83768147355ca4591090bb9005e26c8016813301d480982e3194d01f63e2806d879e4d4a025c261288100ee0c18488805f03dcb55807a804b209c3af401d8f86459a00dc6370c39005e40e8760802b4d6ca3c400985d208c41e8803a800b0a344cd4003913e22840018005002e407400a80090036306c6068c03095e36542f58d8f15522ab45f48f351b163b0c320801d23762fdc0368d831c16185408081db01a222ec0a5401d802a006c44f8c1b002e30340028c030bd622842578d8f17d2000c6ca8aa9005e448c00e401b802e0014001889f00362b745fc8c070bd61164012802f00b22ea2012c005002e407400a80030036364c55389e119fe2aa46c589bb17f217ac44f8c0715ba002445091bb0d6a3e7472184210fae233c32986510c821fcc5d4840f02a614ec1ef9143080e51e4205837506e611cc16e821101ce59fc03d84c70a4212aa00dc0090006228444f84591b2a2aa45538d8b1cb633fc012802f009619cc6de801b158a2eb49538ba322460bd45d58b8718a21c3a025c02f001218e4002800315b22e9c6de8ab70b2900be0048639002a005c002804a804b000c6ca8aa719fe2aa479a8009002e0054002901d2376475472188cf1b7a103c214842b004a2e9c5f583df08060dd2012c017002a00145538cff2376233c20780431ec627845548f350012047c80e88a10ca619440a98563080e51e423981ad004a057c4b2896712920444070802b0c01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b2350d3fd015905de0bb80ac81d703ac056465b8cb602b234ec69d01591a7e35080ac8d371a94056465f8cbe02b20b4c169015905be0b780ac82eb05d405646998d3e02b22a5c54b01591a5e35180ac8d2b1b9405646578dc602b231fc69b0159189634c80ac8ad71a5c05645578d2a02b22aac5550159153e2ab80ac896f153c056446591321892048c56b0121116641684b686731a1c31f427d8bd60ce202fc05f04f9016622c80588617119418542bfa6520afa2ccc673262d0c9e2f28326825f18dc09741058db204120b9c31b02e5070e1dd81c2814317a4050457b8cae1c6a17ec62f05f915b63e28fe485af31942bd4027804e0b5a297c56d0259097e1e8825e805700ac2cc4029805214ba3e9c63d21891f3e03c8c5a8ac30f442b0427f8f6e09fa3e6c84315951f261e79132864718dc19147c78fa23e423ccd1790e3519ae40a90cc8ccf1e64385464da7ca0f8a28ec4a50a39180680f87248a8f087c9b5403d877a00f229bc667015900f600183c916de14dc5d188a3007a4f9229bc0031e9e439223acf4f174500f601e8e7a873b228c001426d8cd602b206cc261074100f600190210fa23e4402893e5074600f406c826d029e176c7e688f7233216c4972426d8746000c810803d27ca03641368ba90d9a01443e88ba1224a114c5548aad1b163b0c6fd8bab0f8e2e9493f902b09ca040429b83130b6e3d9a06cc00320420e8c06c826d8c96202c02887d1226a408c249822f099650e47f2963511c603940d1814681b3202c31b8ba50c7a464c3e891251552362c815864b020244d42498d0f045e436c7f280e501b100f6300803d0c7a18dc1368ba8807b11d401e8ba1073a114c00880ac88eb180400190210fa23e449f287c91752192c4048ee704db120c5d2403d8c02408402887d1074600f45d4826d0d9a120c7038d3f174a20ac23a847d1d26193474f80ac807b000c81087d11f2201441d1814f0bb63f3401e91991b4613e42d787cf0896004464a80ac873b000c81087d11f2201441d187cd224a1b048c9814f0bb63f348cc853909f216a42a3839d27f213823e6c60127ca2a9c3e48cff1752560c341866d0c9645845d247c9807a000c81083c916de4f941d18aa9154e2abc79a8cff123e3d3c5d180510c7a053c8cc85cf07922dbc31e902100a2000c30083a30f9240648628537095a13e42d487cd194658d40a680d101d234345d247cf80060e8c80a9635029a03a47c447cd97424f1cac18453252a19b43f9871f0e421cf40ed888f063e122a01ec00320420f245b793e507463d3c5d180510c7a1f240a7803d23311f263e887cb1b011f1e77384d70c6e3c2c6b147c18d062daa3dec4112b09000e0018c248e6b000c39a47b5800652da002c00300090a36001828c8bc3000c2f041678006059a3d7c00322fd0a8e00182a28f53000c75c47a78006415a3cdc00321a91e1600190528eff000cb41477d8006574a3bdc00329691de600187ae8ee7000c822476f8006542a3b6c0032a091dae00195208ed3000ca184761800653ba321c0030c8509be001826e8ebb000c7f14753800636d21f4c00307d11cf600188fa8e4b000c5cd471d8006302a38dc00315d91c4600189008e17000c5e2470580063072380c00311f91bc60018c208d93000c5f346478006191a322c0030c891af60018bf48d77000c5d846b580062e0a357c00311491a4e00187dc8d0b000c3ea436f8006304a1b3c0030fb50c560018c2285b3000c6058c2117ea1a0c576884d296e178c32091d500860d9c056858d08520dbc03b855b0a9e03140778c190e2619845548aa7062a3cd467f82d915dd19865e58cdf02a916362f18683119e3a4c54d8a9503d2078479a8d8b19ae3404301862722da364c66f851486df000c3418aed0f5e10a4b36844b11d649fc5548aad1e6a3b0c5778eeb0dee141c2c6857086cf178c341884d06ce2f2c475836f05c22a5451f8e89119d0dbe001868323aa010c426836711d6112c986882b1a0a337c2f18aed0e260c6425d8693128e304c1b78809119e02a475d465795c237ec572465597e237ec5f7464f9bf6301a326cbb30ce62ea2325c8ad1bf60ef45d546418856079c749463f8ffe22bc8ce8a41230518ee81285eb017e457c4d489df0ca518e663488a889bb186c4d284dc8c6b3f445db421b821e13cc10d89548c6314ec32a46258e5a1cbc29346238fa23e0a30fc7d100a218f49b646158006513c8688bc4848f000c5f38bb1048e304a306c3d50fa2014413640a98fd602a43f44601800630841de8bb28be30b0c2348f8a8bbb22b42ecc3bd2d4517365d08d9d00850d6600188fb06b116fe3c4898683ff20b40ff45bd89de17ac66e45ad88a642a2156c0f11459082e1a28f5507e6082c0e68399055a06322c2cff9010a2a9a212c4ef012903fe19e80fe874b0cf41d28d930a5609547318aa9154e246410389af13c2194c32880bd036e12840e68965030a10940af43878b0a0e1a2d3d35b220101be4fc806e8b4b3ecc03d43199c5e0c621ebc4271b7a14a47498a95106e079c66b83d708fa23aa2d0c1e108ba12221b4c0e306d1010e0218bd68b373cc4233457fa6a21fbc3f58e2d0b5a07ca212c42506c915f62079439091e156c0f380c48af7186c35d84d90eae5982263d0151eb6202426387e90152101a2b8c0c72731) (ReplayFast.packedGroup 6 0x10c207919b13a627444e38cd707ea3af40a984b7015905f663291af0253204416b829d086e491c413845704e1043e40d8c652cc20b5c471807700f20dc480640fb9a561c42066c3a3019a03ec0be93010252043c0e288a30162141403b81f906a217d4980827b07922df46fd93ac8523114c6d841c58d620154323877304e20e1c26c8261045a1f2414f88a30d0a221ca25417d821e1ac40948077019a0e8c31080f50dea2ed41bb822d0c3615d42669635022e07140a382910742550c671817d0dd6198a1bbc10f0d6203d400d80fb0806118c454401b89a6006a0ccc7110da904a66e880fb079203ec99a8b81021e01dc03c82fd1ce22dd2087c0fb019a0e8c9238bb506ea0dcc07b807b046e4c0207dc0cd03320e8c07d8101025218845da82e9248e3cc40878a550742228c225952f0f4a0f8c1bb871d0d9217ac6c7410f825203d40668bb50c420ba4798843f248e1bd408f819901f604041be835104f6269411683cd0c36270c26689510166045c08781ad02fa0dda094c0cd07461ad41e287250a0604a4923807b01ee0dd2094c3a3019a1ad41e287250a063cc409483750af210dc2268042825301dc06686b5078a1c942818f31284a10dc02185830252134c226458380ee313a094c4370086209c20780770746033435a83c50e4a066407d85031e6204a4226845305fa1c743da8d3f155a2abc761891f0dfa122c2db831f0b0e236c38882a104c21534049444d88a61b24066819911460f8c21283768333201435a83c50e4a2b0c11d92d901ee402c92340fb819a113407d8725078a1ad431080f5176a18dc17492471e62453a07dc44d019a0e8c2818f310af203dc17e807b0332160c38884b701f5160e46f8c9f086e1f5a2bcc3750c36134c9234503887a5a62226c3a306ee06666d8844b08a6010c21b840706ea0dcc0cc850328490dde1d1869906ee03dc07a86b5078a1c9422685790fae509425b92468af303dc34c84372ce6213c46f890700f615e4266947d0cc5113607a86990c8e1dcc8f387d7015a59cc5408d6686ef1a641d183750c2e186c92391e70b0602b433188db03a21c1c2d987e8819b0e8c30a891501ea0eb435b8919123a3cc430d91e712361c2c0218921089a0ddc6d880cd015924860808376923b10f4091491b8c2a0eb435b89150c6922763da83b111390dde1d1861512320eb46e886b701ea245431a870b0f6a364c55389c700860ddc0918f3111be238c405871086ef103c9238f550d62054c30d84cd06ee08b408b4919886e494a31ac3b10c6a2efa48ac615015e0eb2275c6df09d5078e0f1841e922724448da80ad0cca15d4a3e49118c2e186c38385750cc5243603d8f310c2e0694471490b89923b52127c45f1fe20e24554872d1376406c8d0824f118924263a987ea85430a7c15087d100a9241ea238092920b12dc3f7490382de240480381769203153c3f448ff853231042dc48fd810a4ee2469cd2701591bfe46986ff0cc523ee131942e800f001c0af48f9ab36008434a866291eb155435288b0841b20d410646899f5e1a248f048b3908e22ca476c8ed0fd123ce3f483b711db12dc03d48d3903e3ba443a462b8e8e1d3c39782d5005113ae275862a918b043408585e08b7716ec4198ea9018122f637886c90e0a1c743da8b2e91771cac1f148b98e5620b484748b78d3622da1afcd2d19fe0d7a45bc16f23f206ac072854f015905a60b48664916b01443e585cf0c7a3f1c80c8f9e916715543f448b190da229e2aa86570cc5229625b8662914305bc056489f8f221e3439248978aae392a449c4f30391220ea1c84068703073450841578cf6055c1c085fe91031894331487f8cda4a843124823904642b243ec3e50d910f4e364887507a64c3243ac1770cc90c6e6be85db0f8609cc6ab430d861a0c6c24f487183260f62437c6d71fb112161e8848490db15ac31f807a90c3549c71e485f82ea101a427c6251acd0b6e16d83311c592116360866490871044021483b99061c722dec7b50b7a1b22417c65123661be228ec7b3108a099c1998781111e14743ac4825866a404a411c40f08224b6435d4821a86a237434b9438903f13443ac481d8f663efa40ac6c90e3a1c6c71a90b90731109e207842711c61bc2402c4030abd1266001849907591f7666b8d010cc11f6e636817687030e0450b47d9886e4d94689906906ea0de41e789cc8f7b1c2c22f83eb0f7a3fca3ebc6632ace02b23eac6bb0e16000c78b47a58c6e348a37ac437176907860f381e105711bce451876e87c327844e391c302ae39d21efc4f309723242191c7a517321eac5f2412d8aca078437a86f3037204b4328401d803a0c8c6b18ee6803b0f841ef881f0039125e31784968eeb19e42f2891c8ddb1d643af87cb15491b9e61d8bae8dcb179493092b4875b30a438583ad0e491b8e431856910cd1b660f8863f0e410c0e3ba8303036a001c28a45319512397450244658aaa198a117c22f062d07ce31e80510a623adc2ea85cf084650e40f94459858607ca048c89708c90186030809084fb1b3422c40638dae09f202fc06300bd1b0e3618af88c831a24320413f8f2204fa082c1dd020902a69d880a88d6f0a1c14b46a580ea2c3a324c6490dd91a8e32486b68ab319242ac417d8c9205f2334c6490dcd02b633480ac8cc7198c05646658cca)) (q (ReplayFast.packedGroup 6 0x175c0fc81e30c3503b631b87a50c2e50e407980ec828705bc20341418d3228e4388880b11c6052ca1c40f98282060c07c80cd00ea202c0fa86bb06de010c3da833f0822114c7fc9383154e3b7448441418d32060c07c8075019a35ec40588e30482110472a82df05d2071430d86130c8e05040a18c6b10e60aa414185cc830703e40c18f31057a0a9434c8075019a07d436486bb06de1c743da89090bd6095438588a328a60f8c2258d8e83eb0334089418381f201d4066880b11c6103ca1c843b0296044c36486bb06de1c743da85eb0306034430d84ad23ce03bc1f192a71b1e091c39587130b7e16f4512845d08b608140da835d1f9d060e2f580750f6a1c7406686bb0d92060c1be88a307c64a9c6c7872b0e2616fc2de8a2508ba116c10281b51a620ee46f341838faa1c2c96389aa82fb15343f4414b896e02b4095c90302ea40da07dc7b904c61e0207cc075019a03ec095866d022603e2095c0fb0f4e01d438880cd2406236c3f98c4f030209040d2819b0c36479c0c181130e361b2438280430e3a114c7fc85c5012a2aac55690b11df23b0c338851e822700f445640fb80ea1c4451c40f98d921c14021871d0f6a0fb203ad3350d5203e407d862f019a42ac8f48613099201d408980430ec21aec19f841108a604ac07980e900a20f5417e826108465692095c6bb01a21ad48da83bb06ca26ac66b8011108a23aa089c0cd01f203ec03a86a90c5e184c26491e92156044c07980e905fa228ca128c4f0576209c23882148227033407c88a31ae901d6354862f23d2044c03a40fb819a09bc07c86a901f61c14364829d0086114c35d84110e0a1b240958aa9154e271c3b581530cca1b0445181ff07c504ae3828edf105a09c207dc7050d921aa409588a307c603ec126814a82571c1436486a906de05f43198db90c2603cc45184ad03ea0f8c41691a709de1fcc29888e3286e04aca1c417d8e0a1b240be829d849a09c645183e284df025c07c86a904e218cc5438db9089e184c07480f30ea21d541379173042a0b7c4714271819a177207dc63301f5052e354814b235d09060d2819b0407186c8f380ac83c7238c21d9439236a183c4708eb516ae1524010819988d607620beca390d52052c0be942481f31aa407c86330332078c47b85db0e5207c4695930283c7080c06686bb033203e431986a91b72044c06880f30086509417e841105be1f54a0381e31355080e0cc80f90c66033400186a92156044c31986a9019a36e43d2861301e601ec264942505d203a472a88ab0f060c541578734822728e43d281132875078e66b882b2bcd066606681990d7603e43bd80030e16078c0218203019a1aa48d78f1110222a1c208833d0c66000c6dc890d01a203a415d87eb105654c4af342038d76010c208833d0c661aa46dc861301a2479c1b287d7279626aa0f1c70b0c66033400186a901f628e431986a919da1aec19e871b023e17d41b784b1284a313c20794390256004436b938315522abc295872d135e247c08580ff06ca062c24441c5a3ce1fba095c4b712224d7c07440fb8c26113c26c8751287503e607d80cd0006352c38586bb067a1ad431786a91ac226e469891e901a201d4421836480eb46d403a81a5087203e42cd4075a84a47e403a859a81f74cd40cc877b019a1aec385833d0d6a1b243548fc9020e26e44de89bf137636c469889c713f227744ea8aa909d603ec8d78811081e052c6e7804281f7033435d870b067a1c14364871b00061e9c1b781c5081e12241b280fb025612f428d41c5819a1aec38586a9284a480c0be81c50086034420887d48333033474b417d914205bc8f3947d0cc9052e35494391226327c92091e3015904d638586b51f0e010a094c0ad03a240dc3f4410f91460c5207dc487091207740f140ed91be03ec47140cd81da033445640ed819a052c36a80ed081e10dc92388d90252235c08792470daa236400d86b5086e010c21f843d081e04d417e871c826b114cab48d3e803703d400d410f8daa043c99a87050d92228c1f1824d096e1f5c488410f8086114c38e8d3f155e247c8cd86b50c4203d430d91e716b503b609a80ed0d5218bc875942481db052c5da86b50e3a07a436a871b0e22202c08788e306de19b434c8f310d8e5a64451872507c61cac3c585eb18121be45218a3f1b16335c076863b13b201941ca41358296033409a81990d52238ca1291af1032205c07b837906ea0f3c120801f280904d63648bb50d6a4cd4405871d11c607a433686991e621b1cb4c86f90e4a290c51f804912b6335c09a89d911d60344021844b1edd0096012861a8297052c6e8814b0d5205f4317811d040610f421f82fc8407509407b837906ea08b41f4417d8d6a1b540a5877b0d5205f438581c501ee509421b9247020e36c425b87d6838b1aa40838db123d2186c38391e70cc5052e0cc86d50e16033499a880b0e3a1dec0e280f5040619b434c8f310d6623640a58ebd0d8e1c945548aa71376278413880430efa20f4a0382dd0ed109c615e87cf1996054c318941e840703d438e870b1ace5984471828d0086006c20787b524ba0bc45548aa7155a2abc08589bb1b16271c761891f07163d541f98489090e080c0f382cb102a0bca0e2c77b266a1c74405870b019a1ad40f481c50cda4aa434c41c58e16359cb3088e3051a) (ReplayFast.packedGroup 6 0xd342a342218762228c33340a7868206d204bc5e3134e0cf40fc4029941a091a011c025012e00a4053802281db10dc07640238e0a0f8c41686c90f1e204435e871b0bc60934277814101fe17ec021840f16263b6c34984531dbe1b8413d8f4715522a9c3658d8b1cb6271c90687310c521ddc1f9802305f606d2053c029012e0094053812191461dea053c6bd0d92178c4088705014e17ec3c187b30ec21c94007832b02ae004404a8db115522aac55781011e6a3be448f82211c22181433680d1235e103c245848702420e8c32186b484431c9419584ad0a0e154452888671e5a2144105c8a30759055e021862501fe5984207890505562bcc0fc40a78bc620440a080110dae02545548aab064e139c79a8ef9014e055c708867711461aec0088aaf123e2aa46c589bb135e36c436b871b0e16000c19e8255263a043496e82070a4d055e40884ad0a12141c86b8ed3154a1c943f5832b08a103b66b38f2d057a15fa05ac72d0e5e179450b89d11356181413192dd004d00a604b836f004a1af43c287a70e0a1b242f1802908961dec229804328a63cb417186bb11460f8c416872b28ea2974030cd2d19b6278c2868cac8053009404b86bd0d92178c1b787850e0a1c6c37788c700520f8c41681c728ea46b452e87f90fee336c70888710c0900a601280970d7a1b242f1836f0f0a1e9c382871b01da010c589806100220a4436b80951552055c2738f2f1e6a181413180b500521aec62b82408053010c35e82910bc600445548f350c0a02d40688e110cda0dbc1318aaf123e3cbc04a84e7266e00a4471840f1146004455389c700861c6c146870b27060434105402986a21fcc46b874722321cbc10b822100520dec1d182b280c3025c01286c90e0a1af43d3878506de03b4021823f0d760864379824f0fee1fe401286c90d7a03b402186bb08220cfc2f1871b0dde231c91c806101be0f64910424f804a1b2435e80ed00861aec19f85e321661bcc030c0250d921af407680430d76104419f85e32472037c451872d0e5e010c35d84110bc62c4c38d870b00062a641768581149e285c4f981c91c2201842b3423f8c4a009436487050d7a1e9c3c2836f01da010c99b823f081e235c923843f087a22cc25b89050402566c155882b00423b7c34a8aa70a6e271c0a983f6847f189401286c90e0a1af43d3878506de03b437788c701fe50943f98181053a228c0218725047e0cac2f18b13051a1c2c1d6914721661cbc396824f118a1b848d0820d137226f45048fa11df209bc348429d914609ec2f18b1300860a3438590b30e5e0bb452789d12232085c14e91910c2a0aca176c72d0e5e010c66b8c5514e229b40c688c513062d3c9cf429d84f606041a882170052089c8c885c112f21ad47a48c09041903b62f1871b01da1aec10a80110dae0254554832709ce3cbc79a8d8b18ae1814131916d048307242b342158c4a0902076c5e3086e08540088aa91e5e3cd470886050cda034447180ed06f1085621b8625053a509434a8657042909be2e0856f10d109061378ddb053a080434a8240814f029c6b342e3886e1f648f5942484df2124423818304dd0b5e75a80208597197428c41838d2a008204bc183012e204473888a9115a1e0c19183bd23b22e8a157c0eb0cc90a9628c841f0ff20a7e1768866853b18941378ddb03e909be4248847004205d429b84b70fc250ea123c65d048d098e2f290de848f171c20f88688483195c21d821582de214a100cc4f11d907fe13b820c83eb189444084b70a9e50e403d887502de47e20c1c0250306025c75985fa830730c445683c707920ef45cc8b81175e10dc2b086ad219d050640888f50c4a03fc47c84b7287103fe31288e281db1fcc10b9118819b388435a40a79e5a21fc11e87a080eb16a429b402581da01d401288111b5a3b9c388402583ea01d438e80cd0d7603b44088dad0e22029c021833f0822114c01289d9154e271c1f982ab0fde1fac7818873103e1d6426c8558804b03340fa80a700ea03b46d6871110221a6407f91af07c63c4401284d10086114c35d841110221b2438e84ef0b5a34fc3f186b5154e04044e382830ed61f142b681531dd203cc08b40a780ea07d438e81410d8e03b46d68711014e0f8c40886c9019a13bc95380951b16112c55481832619078e0a98844830720ac0c18d05087250e421d900d1f7a1f14100417f8682142a053c0ed0f5a206c40f91cf166e004c06688a32872238c798817f103a0b8c16e8201014e3ccc267808e81ff1eb440d881f239e2cdc009869911c637a4174819b190a20f433284ff0b461e0207cc72d056903b606681f50d7603b4021841108a60cfc03a871d06de1c6c07c85f50f6a0a0c7fc90a915522a9c35a89af138e1dac0a981e327060f840ae872b0e5a0f8c07f81f991461c2a0f1c637019a1aec02184110d3202b433286170aaa1bac54b80d103960c4c3ea41c58a9e242a0c1c8eb08961482076c07503ea1c741b780cd0d761c6c07c87b51472050438886690bd6202c0c18aa9154e2abc6c58c5713c2247c0e2870b11460f8c39581e301da109c35a8bcf1fba3e8c22d819c83c728e43368f3111b2194c15e81530815071640592cb04aa1ad43a986371bb64ec42cd418380ea28e4388880b019a23ac682844b0ef61484a29943908762364271859b09a6))) (q (q (ReplayFast.packedGroup 6 0x2abc29583a504aa1ccc398833d135e247c085867b0cee4b7407e404f9022376c3f58f2d0dda09d48d7404d8032204407680230f6244c489a84d528720f74552857e80531b6c2c986508033008c28286ef004a0064127871b0e0a1af41b780430bc600a476f8aa9154e2aac72d8ef9009a013c02e87350e4a0cac43386e311460f8c39588ef23da4aac4f185c7069a0e0202ec37d0e0a3b7c5558ef91552396c7978aa706de1c6c282827b11460c541f1872b1a8223bc02f92ab13c641041a5834d0392087c4bb8a0d130a089c12d8cab064a1c0a027c3a306de009414680030c2a0eb44d3804f0c7a01443958c4f07c61efc05a87eb0fde111429a8f0300b902d604f82a7055208dc2d1404d849e1c1400c804300523b7c557891f15563be401286bd0bc60dbc38d80230a0a1bbc02680cd016a02240878204819b1c140218edf155e247c5558ef9154e2784229836f0e361bbc39a87250656385c4338487253e1fcc3fc840f03ea03fc47186df0b1632e205ac37d0e0a3b7c5548e5b154e1af42f1836f0e3609ec451831507c61cac6a088ef047e278a026c0431dbe2abc48f8aab1df22aa44dd898b08a61c6c146870b110a269c95f8d61040e1cac396810b04ee24944b8804d016a0ad43ce832b1c2e1cfc14740b5864a0cbc94f81b08053093c1b787050032008c415882d106620d41f18029155202d445186f30d760e8c4dd80250d7a178c021828d0e1618541d6804f134e01443df94070e5e1cb404f88c5054e09249cf40b5804a1af42f1836f1146011e4dd828d0e16269c95f872f019900a6382882d07c620ac02184530046004431280290de61aec02388a3009f185491e83ac80531c1441a883314e205544b7818d124e010c1068453105a009435e85e306de1c6c01185050dde09c43858103005227443ae8855091a4a7c292804f03d6130405082772b6500a63828835106629c40aa804308a60044312820d105a0f8c41580250d7a178c38d80230a0a1bbc05a827b06561d84023815703021fcc0818a1714e600a494e8a5082071c2c146804318aa350c4cd92bf019b1cb446240b58086114c2f1871b016a293c50b89d112f2178c94d865d0a4a019c26087470c0a1d3c397827701ae089a05ac70b051a0bb44cd4097915208844564073862a22a2023cc4f040201e4b304019804614143778025049e1c6c38286bd06de178c14e80190d7601cc5548aa715562abc79789bb1cb63be448f8097062a0f8c3958d471a8223bc95584e5049212d438580cd040a02d41c2910702060d0c31e81d71302096c1958223008d033635d836f004a0e8c1dd83b90d6a1c9402881f3084612b422287470fe61fba05ac6bb0e0a009435e85050dde02d205fc6bd0bc6033205ac71b1cb60f8c39592ab040a23bc4dd84b51a823cbc0bd85e3070a02fc883845d0686075c4c0825b0656090204bc24f053a00640398aa919ae1aec01286bd06de008c37782150de6067404b88a311321ce43bd80b4833b1af42f18aa7070a1b5c3b18aa913761c140ce808901f3228c07c41038dae2aa46c589af1e6a1af435a8ceb064e03746eb8103256e00aa07cc5e30e361dec3858aeb263a092c12a810b01f1067655489bb05c6141438d87050dae067435e420588b60c9494f88630ff207d20cecaab1df22aa479a8263064e0a92039c6bb004a1af42f1836f0e0a1c6c011930d042a0c541f1872b033a0e8c1dd876f07721ad4392863d00a2053c10285890dbe4aac27a877f0042298c03989dd0ce90816011930d07461dbc10a83150c4a00941028a5d1a8e3504272824903e6111444088a10cae313cb054205a5e24c3453680be833b1c6c9868215033a0f8a0fac6e3053d067639592f1261a178c53680c102aa063405f8a5d14ea23bc0bf899b142e26ac84b82ca817f06e4500818d0e56178c696838513c606740bf84b9209225aa00cc29d004a093c35e85e306de1c1438d83eb00460d4421b81f5048e006436b8aa9154e2aac5578f2f1376362c72d89e11df2247c156831507c6350447788b900be0814159837f069e02fc67542b39a821b5c2f188b9040a1cac95588ef1a8e0d4438d88c7056604f40d6845d24e21ad4168870b069e47ac06191fd28490b4631e871b06fa1c3c39290cf07b6014438c937e8567116c1928831253e1b8c168413d852606e40618a0102790ab60fa86d7003210dc38280ed0fe623547ab82ef0e490a76012824f0d7a178c1b787050e360fac01186ef105a20d41f182150dae0a7455489af055a1aec62b86f305661d7404b88a311321cb439d870b1cc6297c15a42b395521aec4dd8705105a0f8c15982e3a59e07e2159caab1df22a9c4f08aa91e6a1b5c38286bd0bc61c6c282832705650ab6011824f10561c1441683e3042a376c796829d15563be455389e11552362c4dd8f351e5e1b5c01286bd0bc60dbc38d83eb0a0a1bbc21b80ed284a1fcc0c082f105660b8c93883a3055a1ad2178c4370e6a0bbe86788a30d6a3e3c38542e3830210dc36b85e30e360fac159845d24e21ad48f580f10e1644f40868217071a22643a442b3906a20cc106815512c600a4260867723820614303429d87c60a46090801084df12dc2c3424f915222b41108314848f4c340fa424190ce1b8c17741f5886e18944279425103205bc0fa947908ee195c010423f8696) (ReplayFast.packedGroup 6 0x67a0d1c8a30c9d067e0729660833b2fbc4518fe682e7202c095817302f71a5c0a541739d6a50e4203840b08d60af4010807b0aaa1a6c450414381ca19940a0c69b00f504fe0f38415091104b608980c91d210466405812b086e359c205869b0d2e593a064c0011016006441e88b324da24043f584b7248e598434d865b0cbe080447982bb05ba0adc23683790042039c064819f03b1043e76183e681f31a0408c40b58cde1b1c67983191456258c02e8a410df211f4456405d8bca336c02e40978bca33cc3378e56812322b46178d4b09322f047a78bb680bb278430181851635000600c80250e22025c38e87050d7a050404883e3016a204446d866d01f2017436388e71a7a000207cc0190e2202d440888db198606a40078097004a1d84087844081cb1a5c45240b5812e02441f1836f0e560c540a080250d7a1c1400c871d0e361c443da85e313de3c8407284f30d764c8413e8f2f1e6a05ec81f80cb02fe22e2048c141012e1c1400c871d0e2202440078a7b0d761ec43d986c90e4a17145308a7d14fe3b0c48f80b523a6010a048c13f012e0dbc3b18141004a1af438280190e3a0244337812c8123069c09f8aaf123e2ab47618aa91b1626ec4d78aa7012e05cc35d836f004a1af438280190e3a44142f190892636315c07c80910ef6114c0a18042812334840d685e3138e1aec38d80910286010c885904122be460439680a48287348442381750efe068a048c6bb0e361c2c001833d04aa4b7404840f9812e03e422584530286010a07cc019012e009435e81730ec606740d3813f155e247c55486bb06de1c1438e80f9064a121c246840f0822076c0f480430d6a376c45b8200834f025c0a4c0190f69050600c8711105605040a4413f829204fc47341a3880e1034a1c87e70d2e02b209fc14911d2006404b871d0d8e1c44229813f008505ce3b18149012e0dbc012870500321c4499b80e50cda05cc096c6bd0bca1c743638aa713c2194458d8aa91e6a322c5568ec31b162aac38d832704c60f9c87f8fa30df217fc362915f083e2534096895d134e116c0de417380321c4498680e48293025c1b78705003220b441a81490f6a05cc55480970d76009435e870501f326ec1f185e318ae03e20cec39d07c505ce00c80970f6a025c382882d07c6055e6c981f88287376c100843b0285052604b8705003220d4419882b06de009435e871d0e224cdc072866d0bca1b1c0a48aa9154e2ab479a8d8b13c23b0c645865110761b2429d86b50fd21fc462788170be6069c0d191eb07fe27349f083ad008d05260728705105a0f8c75e81f8821f0ba469b409780321c4408780968283204446d8cc303521fac3f482df193e01ea09fccf90d361a5ca1c8fb6812f01cc00c8711012e043e0078a7b007a3aba085c8110fd61fa4552952721ad03f63cc8ac481db22a4617866681cb4cdc34d8697248e3eda000c737286a275c33680010d7502d6a1a805d0cda43fa03bc43711b90176a1a88210d36341a00cc025003203f435e80b506de03b402e94450d76010c19f845307c61cac40588f7220e178c5549041208e289439280e500ed040e3c38b7c81fb006407e80b5288a040a05ac80b11ee02d2081c8ad0c96193205ac8db016a189207fc6950451039636b886f11e21b2441585db0fa2222a05ad445101623dc99f8cc311b6039478880b51e5903f600c80ed901620f43f580e591ee35ec1fc88c2819b4f445d540b585d23c0c3f782810ab101de47b86251af5017699f8018809f1ee41da404d8746000c9a983ac806705d434a866480470ec45db879f177d006600c8023004a017401983a3009a2044451804f0e0a1af402183e308a620b44748aa915562abc4d78ef9123e01dc3b086bb0f96208c77491350eb21ad411c84cb0c7a014489d963501ca053203bc811074601ac05887830e4a0f1419586b510ce157c2db80770d5a1354a1290d71e0a161c20783710a9a122cb1a81db0271013e011801900ba013401988a3009e0ef4784404f914620441d180b12602157c03b86ad0baa1354782858715a61534b1a83a102e65872026c0330032008c40880cd01da180481083b90d7500ce02e80190046009445687050d7a178c026804308a6228c1f1882d1dbe2aa45538aab155e26bc77c891f009e02d435d8411067e086451390411d064b740ae8032816b20b402184530e361cdc463806b01621e0c392832b027e4a7c37193a10985013e40880430c4a03fc02f840f248e1aec05a8760809b009445686bd0bc61c1438d805d00321cdc01185050dde231c4088141009a033407686d707c61c9444f86bb009e20b4502832b027e2aa4553870d135e396c4f0856911de03f42e385890b16212c32c81531d6903f65078a11141605fc59d8806819b20443e58f5d07b902d651387cb0515017600c802300ba000c30a8d030759017600c87370046009445686bd0ef61c2c02e8043051a02d400886d725a64e0c5548aa7155e4bd44d789bb138e247c35a91a10216033435d841104324b7451383f300661ba2066c04300d6340c3d8877d0e4902d600c8811004a1af4011862501fe103c02f92470d761d8454c87cb0d6a44d46f4863d00a2209c0d0819b02923ddc332405f8baa1354137405d804a1af42f1870b0ef61c6c00c83eb1022050402680ed00221b5c1f186bb1552)) (q (ReplayFast.packedGroup 6 0x334883899b1536293c52d8c5f2c820312066c5e30e561c6c19e834106860a4c2f0862908aa12e428a822313ee375a064c839060102de6968cdb19fe049c4f18a5b18be0d0c01590110c0902d603480c5142a07242e584b309d21442052c16f1f7204aa04bcd9d004e01e606688a8804f00040b686bd0bc61aec1b786f10e36228c001870b067a1dec2c7818f08621ae479a8c570e5a089402d802680ef198c2a7887480d7228c6a540678d1a00aa022c36f0d7a1e6cac84039a1a63bd48d0834508be13c2012c4650cca05d40104019831a3fd495e400fa186083c4f14009879e400a000c025003200040048039001e025c38e86bd0cde1b1c033836f008a1b1c4ec806b008501162f2880b15522a9c79a89e10bfe1944256853b0eb21f14022406b9016239c475882b089601ac03b40678bca1aec38e871b109a0294033804313b20cfc4518aa71176278a033c66f0d8e0fac0338aa7155a043c03c406787d619bc2f286c71456337c475807913a6290471586f90dee198423f830700ce098c50b8a3108fa15f203cccdb18ea01e2052c66f0bca1b1c6458a17143a336c66b8c8f148228ac66f8e2b0df242e417081e10e561e241128cac812f003c089407999b617942ff84b9070a029402e40778152220a035c4931f7a1f14085400f812e003c004802500ee1af42f280190e3a19bc363800100f2010c03589d91fd22a9c29d91bc812f01dc1b78009004a01dc35e85e500321c7433786c706a201e402189d921622aa45538aad064e3cd44f08ec30c0617fc81f8b1b0ca220ec25c80b70b161504070894f140d01e6004802500ee1af42f280190e3a19bc3638039086e28c450b8a3f0c0620ec06890e70d6901de45683c700720024000884d0032009403b807f172635cc03c407f8bca1b1c337807f08a6276485888a9012e2a9c2b2850f13c2194424a858b0a82314c2e4407f8cde1b1c2f2807f15522a9c5568f3513c23b0c07c86030bfe194458d83e70dee125448b818480ff19bc36385e5145633cc66f88e7016a11f42538597105d01e600c80390346301203bcb8f1ae6067201cc0090032009401c873700ee01e438d871d0d7a1c2c35d86c70cde3af419e807e80f33a5c03bc0390012000400c802506a235cc1d680790e3a1af43bd870b0e4a1b1c3378ebd0bca2aa45538aad137627847618651107614ec936883d206e1df40d6807680f3000401c8d73118100e600480011016006401280c90072035438e86bd06de1c2c363866f13b217941c48079154d035645695c50bca0ec45de8bbf1bf61b1c33789d917824a3455340c99d2e1c7435e836f0e161aec75e86c70cde1794553825500f327843a991b70ca100e60048019004a0d4401c871d0d7a1dec38580430d8e19bc2f28ebd086e2aa45538aad1e6a278476186531076054c689947908e606b4301807701a2356203bcaa913763cd455385e5064e180c02e80b920f500e67d88001101601dc6b384370012006401288ad07460eb430a8c2706ea07dc11686a301ce15dc0be80ef04f221ec9e7800d9bda22a2004c00100320094004803902e60034064828300f2010a064c17310161f1477485fb226a1d642498b5b0472132c2b685550d3603ac47181430f76024602086ea80f300940008009007205cc006811280730024000880b00320094064800d00721aec001870b0086104420c87c51dd217ec89a87590926085c11c84cb0ada289c07589ab0286335c0bc4039804a000440580090192003400c8fb105061f1489a809109ee14742c8400d9016003c03587c31fd212dca9396610aa20502004c001004a01e435e836f007205cc021845300121aec19f80e511460f8c475872b2959002603c8001007205cc021837d06de213400c802511460f8c39587b50012156c22988eb155a3b0c55483e30d7a1c7438d91070bc649fc6c78713069a0d2c279800d142a172406a86fd03d223ac5548d8b07c61af438e871b220e178c93f8627069a0d2c10d400980f2000401c81730086006422988eb155a3b0c40592472cc219b434d883b00f61ad41e883730012153c5ad403980f20dbc01286bd0002202c3bd870b00721aec001833d01ca0324021841111d61ef45548aa7155e0aac4d789c7123e2424747909725ba3d5450d838281930004405817b0002202c09580c902324f7468f4119a872102415e814111c5039603c81488193202c09594390c12050a01cc0790e161dec000880b0232010c01c83a3075a032434b84b711c6103c07288eb11a62a9a072c6c101c9032640592472cc21a6c904403980f2000408c804306de03241f1872b051a1c2c3bd80250d7a006438e871b025223ac1c48aa9154e2ab455785e70bd226ec4e38ec3123e3bd48d08259220a095c0e68965132a00e48c083f1056104a603c80010232010c1b780c907c61cac14683510e161dec01286bd00321c7438d880b0d821b4436980e52cc219b434d807b059204a44e489d514862aa409f91f30e5605540dc894512c6264c06284c1244217a417381611dea0fec4dc91711a5a336c3a6823303ca3862094c9bb134e0b9c77a407980f2192c03c8001025a202c45683c7079237ec5ca8b7d0ac21a5c25b8129033d01e60898001025a05cc40588a3115a0f1c1e48b9716fe158403c84b711521e0c6f680510f924fd20cfc6971016) (q (ReplayFast.packedGroup 6 0x2762ed8df50e5207bc81b8649112202742d58e61066d068609085eb0dae0df41f1817b0ef21aec13d81df03420786319862f0e261ad43648c0909de3c8c0b18cdd014f20e405341df8cda500c67b81bc834309ec09085eb0dae0df41f1817b0ef21aec0ef86b503421b2427784ed1e4630240b18cdd012a0c1405341a18bb61f446fa914d0e52065c0d081cb080e40dc225888b0fe612720efc1df042a043c0f0421588d604540f793770e4607440d841e1a06e00842e987290e3e07c42d5900483bf176c01f8df50b5e188a090c5570066029445382d681a70cfc042845313a62a9c47592d111d21ae40d9859d05f2088c1128480816b1b2427785eb0dae088c395817b0e361ad40248f23052a33740ef80d3106e293c4f983411f56215c2dc80b481c322b41b780e1034605ec35d870518962a5466b812081c307840c288ad02f61de438e86bb06de009c10a80e1004e22b41b781e102420856426817b0ef21c7435d871b0bea0f8c3c5821515522a9c55789af19fe247c52d82991f5e233410781110e86267c4a5836306d60bdc1a19094842b0f8c3c5872502f61c7435d871b0bea1ed46c98ff911d6239c3858043089620ac80a85f1012219cc1eb4091823202940d89211080e01ec0d48025015a153c2aa809083c30614456817b0ef21c7435d836f0e36009c3da81e107c60854070caa719fe02144668dbd00861fcc33980e1009d08561f181218e3a048469f41e18e5607845548aa7155e396c67f891f2556083c2d081b908b620e455a93fe83c31cac4268a2f1796364c66f82150cc206344f38c4922ea267454d8aa1044a08741968e5b123e115424784f3052607840bf85ef0d0e432a027c83d25c21fa405b919f009d08563ff88010fe62f2c5178da111ce19840f081b9105603141078689154216dc48f8bcc841f296c14c8faf018d081e79785b90e921d1c065821d09660b040bf89a68003000445e420580020b62100c00106b107e60008c7c83ef00047d341f3800250320f3c00106d90796000824283b300047c441d780021eba0dec0010f5106c60008d5283570004b4041a7800251420d1c0010ed9067e000955c833b0004a80419580021cf20c2c0010e0105f60008bc682f70004378417980022e120b9c00117ed05b60008c1a82c30004606414d80022fa20a4c0010885050e000844882830004223413f800220a2096c001182904ae0008b9c8253200421041278aae198a08cc69d101a052a087d0370be1042e40088cd05aa1d22074c8b31ab502de05b888a81c3071441e87cd11e602a49d8869f0cca48a454b811681bb0ccc24f40d58fe620f43f587e908c21edc8cf9572805720f43f587b70bb600ac447830f26e503360d587090cc903262a787f0816f467c3f44097832606541b5406781d21872015c5db0f6e222a013c0010056044c013876c80c329b40d981b9041a34cc6ec402b8002044c01582d880b7000438e86f10f6a1632015c09706de009c1f1872b0d7a1aec01586c90f361e2402d80610bc64b32030c3e300022134377871b0de2178c3c4872b00c2535c066899b216648ac4fa8a5d0d16293c40080d7150a32b410e80b480b71e2439586bd00b6226c1aa835719cd016e00087890e561af444d806114ba2a144fa86f10e36213402d93110c0a20043ff8f35075d016e00083430682226c3c4872b0d7a1bc438d86ef01be0d741ad93b326661a2c54d8a5b016900ae013809707c61af435d836f00b600ac2f1806680eb0eec35a406787461af435d806700021cac4cd8a950de21e2c392807524561d04624407581a2037435a863d00a200fc0a684e50202418a033c0010de21af4395899b13562a5452786bb00ce48ac3bc8f7d1199019e000872b0de20d843a585fd1b7900ae00085db07c61cac35e86f111360cfc1a0834306aa0d5c1a98043016e1e0c3c587250056200470284ad07761ad431e87d30c4500ae00083e30f161c942ed872b0de21c6c01587f30ffe1d043028a171e6a1c4c1dd8cd715360ea435a84bb1b7a23ac31e803f0c4604ac33686c100e900ae0338a9b11a21a340158e0480cf3cbc79a874d00ce180a05bc00106a60d5c1aa83430682226c39586bd0de2339c05b802b100245bc1df40b78002226c1ab80d50de1016e0008027012e0dbc1f1872b0d7a1aec37880b700b62004216822506c626c44d589af191e266c54d874d0bee234202dc0b7012e009c1b786bd0d76000437883e30e561c6c88385e30e26266c50b805b075d02de0008097004e0f8c1b786bd016e1e2c39287830bb61cac35d86f101922004216822514b62a6c79789af0e9a0dac25680dd0d6a18f47b840c9812e1aec01383e306de1af405b878b0f06000438d86f106de1af4064889b07c61c4c08540c98682226c0328c5f0d1a037c06480e0821700041a1834111361c941b786bd0de21c6c015810b0c0a3cd454d83af0d1636f2085c001067a1c2c44d85db0d7a1bc438d80d101ba1ad431e8051007e188c1ea814d0a72139427c810109c218a42ad8d8b075d03e63458d1081df10bc34680df22d50326217868d0192180a072c42d044a45d205bc36f016e1aea070cd4f0735035662f868d1b7d0336217868d01be41c2064ca211e6a26d454d836b0e8a234205bc0010bc60f8c39586f10e361c4c05b8a2514ba2a9c56680c902aa) (ReplayFast.packedGroup 6 0x27601e801c811f202481b888e803b02cc00e808f115a05ec35d86bd0ef6462a00ec09d003a0394059809d003a2cdc070856d0d5603ac07e8d4b02f61aec35a85450e1502ce451801d811e038404e80bb115a05ec35d83e30ef2202436b85eb003a1af433c880310ee20ac54a87e913b6510a00ec71b02f61aec2f580590e161b5c404877907d6007436484ef016603cc35a93930e2602545128d8b08b634c44f08aa928324c3472882ce81e711ac04d817b0ef218cc0f7811526ee03cc0d880a902d620ac03d81bd0d4a19b454385588167007436484ef0bd61b5c404929107d6043481b802128064ec43f485890a76154c2d580b307a64e4c04a8839144a278416741498a46239a0a1c7c30bb618f40c5803f00a20f542d8811b1b4601ec0f888b4821b40dc1db40cd81d61a9c355856c8177023c456817b0d76010c0428aa708a60042047c0e1013a0334456817b0e361aec05d808f0d6a15140e140bb915a1aec066817b0086021455389d3137210743b1884d11461c2c22f91a11dea0434af38d1d156a129a04cc2671a75023e3d680bb011e1a540ba8099006609b431f8860813307bc0ba86950f5a176c31e86d90e42358c436921108d60754786408f81761eb4778814901320084047863f10da358c198888d0e2a223a047cef10f5a008445181cb03a2050c0b788a1244a1e0404782130819050e3d68d63093e0c3419883090286101204cc7ad0ba6195c0e8809910d9075617282da83a31994331816f10c1072e77887ad03960084133851d1252358c912863f1141072e3d685d30cae072c412886c83971eb437f866502de358a0a4c0bb01ca18f42ed87ad114600fc02884fd0a720084133851d06661d5c15140bb966e155c31980bb0c2e43c44d080f319e10336070809d019a0524456817b0e361aec1f186bd0bc601640e1c70b0367202405288f525221dfc010921110da00ca0ccceb500421a540f781150331062e2ed861e8293033407086ef115a1aec1f186bd008603be0bd8085154e274c20e833f0e3603bc1f784531dbe06cc2448d1d10720bd207fc8090952408a066c0e1115a062c0bd809d003a1b241f186bb0e36155c0218149067e114c04286b90b1e27d410b80d10c2e18cc2778809019a463c07f41978f2a1e4c5c6418b82421aba075c0bb03162682066c7c50aae2024811818b103e13642b6922901d6033430b418b8f8a3ba207fc8090e4a007436485570d6a46fc256861b0ebe46d455280ff0cc9016e02d86bc81c322b435d871b02f6027407088a30e161dec19e86b9042e43da0b8c83d08c105363f9804e81cb13dc55290f681c30384456820481c7336c33c8dcb0e4d038604e88ad02f61c6c35d83e301c21c941418043030a038c385871d0d7605ec4048ee707861b2441f884109de1dfc36180a51d7e0242071c25304a103860c280b7901232c405b86ae81a71a7c03d40b78f8a2024811875b016e3ba440f84d9047240dc03d9229008102e60b68f4f0299029e34f869d00f5027604e88ad01c21aec0bd80270ef2228c38d817b06de213406980e30085027645683e300c21aec1b7817b0e360274385833d0ef6094435c87670e86588a04ec0e1004e22b4030836f07c61e24364878b02f61de435d87250c5e027402183e30e561c6c09085eb0dae058c05a86b502e2312424e8a9b08b611744d78d8b18ae50641498fa2813b21340bd871b083a034a030c8ad0d760dbc0bd8779013a1c140d187f51896039454d8a9d152a2a8479789af13763be466b891f00c2228c385877b0faa02e4a3b818b057d0276456817b0ef2038435d836f0e36009c42680d30086027405380e38e161c6c0bd859501a220f41db945f0a8a1ad2053c8a3013b22b435d836f02f61c6c1f1872b013a1c2c3bd833d00b2063c2f689bb1cb64aac28b409d915a1c6c0bd836f0d761de442680d307c61cac02180e1004e17d409086d70bd602740b180a70e4a088c4f38d292cea1ffc0cb867f0252032c18c894915522abc4d78e5b134e247c6f392ab0686038c0e181b8814f22b401380e10e3605ec1b786bb0ef221340698043024217ac36b837d07c61cac13d81e1014d058e021817b0cda500c46781bd101e0af454d8a95105620dc41c87ed134e335c4ed853b06860b3c47540a784f622b401380e10e3605ec1b786bb0ef221340698043024217ac36b837d07c61cac0e586b503a205c436484ef09da3c8c66e81631812029a0e8cc49093a2a6c2258f2f03f250cc3a341718bb604843f981d1013611ac0ea81f90c3a1324269855926be05c408b41d18fa2176c3f990372762223c19a84668397009c07088ad0e3605ec1b786bb0ef22134069804302420f8c39580b50d92043c3f98fb9189203940c082071535043e013810f08d604540f793770362074405488790e41043e81b810f00421fa40e591e72071072e1db85a4816b176c3e880510c4604bc80c968c813b22b401380e10e3605ec1b786bb0ef221340698043024217ac36b83e30e561bbc0d087250446279cb3a87ff032e19b404e86330c5e02d20cbc8cf13662a6c54a8341068626bc99989db0d7e0daa04ec8ad06de1aec0bd802701c21c6c3bc884d01a6010c1f1872b03421c944f387f302421bbc04e80b50bb637d48a68729032e072c75a9037076902760138121013a0d9c10a903708c1))))) (q (q (q (ReplayFast.packedGroup 6 0x20f40728fb9101e03dc34f861b261e22fc25285a300690396001883d0fd21fac480922501f600d404982671d56168a071c2730005038600185db0f6e18f41ed8051007e4bfc13f84fb01ae039c0c340df90da3c3419a883d11661fa406b84b702d201ea00dc0032806006c03d40d79de2516401040cf89ae392c001855128050306a9780028177000c07a85328167186c26896348153523c001408f800612fc11d80b115861d7c307820080db000c3c187950f1a01b45cc405f90da0abc03d40418006176c3e1880900be408c335831b0eb6132c03d8235238e22c40208021061e023a04fcd73000502760988b98810b065c5f187ab172d01e60018557024e153c25b83c1280a203c29e809280cf0d340e44065800654bc02c85db0c5e0bf4a7e914d26da21cc0d540618ade170a02cc0030c5e047201ec68d228900ce60396492c2500762aa85b4801f0d44001c00f0066000a007c03300b21cdc089801d0e0a1aec38d817b001e1d8c385877b0b2a063c4d789bb09364b3c4e989d119fe335c6248dbd1cf20304536803c80b3044c00e87050d761c6c0bd800f0ec60dbc030875d18962a6c54a89af19ae29c40608a6d031a260c019870b04a201e4099403d8ff6064c15c40339146003a016c67d0cfe03141cc80ba801f0074016803d02f61c6c35d87790e0a0f8c0d1882d001e000c385877b067a01642ca825111fa23a45a386b90bf209240218ca90cda085c35e86b5285e2682007c03d003a1c141f1882d03461aec016800f07460ee41dd87250d6a00cc03287830f1e1b24028863d0236053c0338a9519ae3b7c4748043089607640a881f100f608e4154809f0d1d019e0bd86bd0ef2200c00e87050d761c6c46680670fe6025c5538085008623d40cc89690151019601e80330d7a003c00e870507c620b435d871b02f60e3c04e8a9b153a2a5479a8ef919ae29b497888e9018211ec0aa86e3018a1a344d14033807a1aec00783bb0d6a0ee4392801d0e0a0f8c41681a302f600b40ca80b300662a9c67f8dbd0cda08bc4d0400f807a007438283e3105a05ec0e081a30ef21aec38d802d0dde003c35e80ef0086033c3c1878f0f22227c36480d715362a7454a8aa11e6a26bc77c8cd7123e29b497888e90182025c225815503b225bc50680df0ab601943458dcb0d6a07ac02883d50c7a123c0a8831f03e2104c15440df8b8e037c3fe832910c9037e4bc80c7212e037c84640d7807a00b437783e30d761af40778043003a1c14416817b0ef2200c0d1871b119a39e484880670fe6216c42c809711ea582c5568aaf0a76247c96883a909ea1b7c2cf40cf807a007438283e3105a05ec3bc86bb0e36027454d8a95135e396c66b88ef14da4bc4060818d02fe441c1b2873301ae073204ec03d02f60f8c00e8705071e20b40e087790d761c6c763909100ce032c04b8aa9135e396c477817f220e1ccc26f409794da4bc406081b8801f00f400e870507c620b40d1802d032a02cc0198aa7001e1e3c44f84970d9100ce00e88e7261a1b042ab88970cc619942b98e490e3d003e2fa86bb02f61bbc67f8d31189236f43f9866d001e2c3404b88f5004e085c019826b0fb63ad2007c17b003a1c1435d8cff18921fec6de8d31071e20b43bc871b0456032c36b85eb140a2aa46c58e5b11de05fc1b2916d001d00b600e803d034605ec3bc805b003a1c141f1882d0e3a05ec3bc86bb005a0eec35a86cd0a520274066d3550d9100b61f1801d0e0a20b438e817b0ef21aec3da93551c0e14a43648aa7155a2abc04e8cff1d86247c35a802d189100f601e8d9d003a1b9c5d640bb932242f2003c6790bca1d8c0a488e70ff61ff45548aa7019e04444d389e10eea259c58d86511a4212840d6800712d902de2b58813096e23d447c405f8ad6204c02f40b5a4462aa447340b3803a1c141f1882d03461aec0bd8761008609ec24b808511fa1b2452e8aa70f1e13bc6bc8a7124320304262409d8cda4692048c0c7041901e60fe825c80eb0af443640679cf2424462f80c6804f00cc4538020803b007400188a3003a01e435d807500f20f8c35d8091003a000c1dc8725004e050c06686bd0d921f140338a2510de06cc07f40678e3605ec426808501c606cc021402780f20f8c00e800301221aec1dc8725004e02cc36484ef06de1e24395863302f61de41be80670086068409085eb0dae058c276810f0fe631241af849d1536297422d845d18ae06d46a240678e5618cc229833f010a16149c18a5d0d821b8436f8557024e11548f3854f03f6019a03cc01d0bb202745d68091003a000c8108079028611d203cc09d00f102ce319818b0fa204bc35580b4813b0ef400e4091803a027435d8075013a1aec0bd801d01220ee43bc81850e4a02dc02d4091823e02743da871d07c61aec38d817b003a000c013836f0bea1cac05986c90f1213bc47f8ead10560ee43bc87250d86161432080430be202445548aa71e5e26bc6c58e5b19fe042c6e08d450222031444d85ef0a2607f44a583688123007400188eb1a0a112c04840b386de009c3da871d0d761c6c0bd801d0006141431b83b90e4a1f1c3068585008602cc5538cff1b7a19b4339802481671cac00e8003109a2f2c6d088eb1abe34140dc818d089611f4048820f0ce617ac54d8a95153e269c4ed8ec302fe194437d853f060d) (ReplayFast.packedGroup 6 0x6ae0d98611005d04ce451808502d6204c92c812702de04cc0d2d4790049067e3d6809f101200540c28170832f02dc08a846908d623d401041698d3a152c3314115824e101c202816f2c9d03b605b8557024e03b200bc0850f8a06bc00b8d6301ee04ba025c0a5002a04640c283c302d211ac81b4015802a043c02540ed914e116401340ad810223ea012c025015a347c25b816881c3046405281270816101c4e6812d072e045204ec07f00da065c089807701ee06ac23b807b099a15347ff84ab0dd60164280400d801a0384460400d813a003400f819f01da0386451809d9152003418a8e4d034a038404e41b38d3a1a7c09780f100f500260a880a70405000e0048002801f003c31541b19e0a000a0d7cd7d000506ae48380028353131c00141a78a5a000a0d2cd03000506861fe8002833f400c001419d897e000a057c0af000506662a880028247048c0014197ad32000a046c00f0119065614b8002816302c400141938d6e000a0c7c60b0005061e007834e830719ac001417f84be000a049c093000505f60f6800282f3188400140e781ce000a0b9d0eb000505b6879800282d706bc0014169ac32000a0b1c9eb000505862d3800282a31f3c001414f934a000a0a5d23d0005051e20d8002828759cc00141418ee6000a09cd637000504ceaa580028263543c001412fa7c2000a096c769000504ae97f8002824f4d6c0014121a4a6000a08ed0770005046e007893c81ef03dc00140f581ea000a08ac3730005044e1ba8002821f10cc001410b886a000a078c23d000502a611a8002810b08ec0014081845a000a03fc3cf0005007e1ed8002801b003400f807f1152021445188c080ff000c1ed80a880eb000c40492910cd6491200ac86d00290036001800d003e340c460800309261212039c0030aae54ba00dc0030c422ed417484350035012e052804b002b005400140578fe600aa00ac0a50029012e03a840a803f007c46088a9114631a2011c00301ea18dc4d286190d3e1a74264807b27c208c40bb87ce803f007c02588a900e6008a025c04b000602e412f8e90809701fc02b804a80ff03c402bc0570216213408f8081021e213403f410f95ba2ef439386d7154e364a03fc07f1159042e0018057052e1414426811f06fa228c32a857b11521c9c5128aa70bd6004498686d7159a3464182810b0bbd015e02b801f825a043c00f88ac821f228c6fd816c80af003402b8003083602944368015815a009c25b801480af015c087804a8047008c456410f80ae03c64548073914637b2036c003045a0c5a02bc06d0fa20614001800d014a01cc00680a500ae102ca3c84071a3e11cc13681d30fce153c3f280fd11e5020600182972b8901ce16291f926b62034482406d8fa21f1c0c2800d014a015c203844b08d6008481b85d10aaa222c13680ad0fe61b04444405780060034207935b0bae0034052880d096e052c445826d0cda20ac3608528809718d4456400d801a22b40258080801b22b40258c2900ae0034039806d1151015e456800d0096015c040c8a3185101ce1e38b9880af015c1e380808097000c45683a300e6185402580f115864b640ce81a52362043c26d9636821f000c45680730c2a02c4078404b800622b40398615074603c411d8ac301624b640d38c6d01ee0154049804b028103c645680730c2a003445183c903c901ce00188ad074601cc80188ad01e2003445483b10ccd03c64518073800600340398d031c9a22a2039c00d00e503863c6946480db01b4a324099908e155455d400d800622b41d1800d01e230a480188ad01e2003404c8c290c2a18d405cc003247a3ee40704099800622b4078801f1852003404c889d017218d47f981af154e1fcc67f846e8133000c4568c290f72007c30a83a3052e014444e809925fe39147f982c7154e33fc188846e81fb263400140f19146003600188ad001a30a46b98e908173000c4568615185202bc14b863481070a1c001401f876205f2006c8ad003e003402b8003115a02e498083a30c7222a43c180850f2a48c413985db0c7a124c5c5807b010603c40f881a902721c84b1a86c101fa1fcc8fa410d8d821b6205cc3c7172d02ce00180f5176a1884174945e80fb3264181400d800622b4006807d11521e1c6b980b2801b000c00f88ad0746097c054800c81670f245be407d87922dfa019c003050e18bc08e90eb04c208b417e83350541007e4568033003e015e1e3812a803f22b4019801f078e2e4c2418b8e803f000c4569301074603d45da862105d207cc0a08d6d003e02eca2e80570166051a00fc003115a4c045da862103e6067407a83a31606007c26e4033800622b4019816d02c2067c1e4817900fa05cc93f88a903ee1e1c681812c80fb000c0bc8297017100ce001807d11520434019407d800622b403e88a91bda0a5c081c3c902062dfa086d2d9158606740d2856c806700cc54d8a951b16335ca94810b2996301a085c7870eca0a6a019c0330f0e593207fc657030503f63e18f6881f7174441f888e807b33fc01e40f3822254f2051c1851b5e028a077c185014500be0018551005e034c30d40eb8f5a038c41e84f721ee408c2d18591197a1e02033c67f0cfa0314033802c806b20f43dc88b30fd21fac480922501f600d413385a300420cd46a486a11e1a1c5433240e58006)) (q (ReplayFast.packedGroup 6 0x18200dc103001a05ec0218453082e00141f1882b1012027c3f587e91dce1c9415584b70d9200bc3cb84ef095a002c03985570d6a46fc4fa89f3138e0a540f183f6801706141e14005801a040c0bd83e306de1cac00283eb007a17ac36b801b0d7a19e401987250f1659d469480f90052002c5548aa71b1633fc4f093d91d8e2c6c328812900d206e450381b70a8213cc316400b820605ec00686790dae17ac1f18d9314e2004418c818d0752280454d8a95220e276c58d800b0ca100ce081817b001a006c1b7803d0dae1af433c820507c631fc36485db000a0fac39587d10066200c9868149081e10a42158aa9154e1fcc3ff81111b16441c4f0945b12ce2c6c0a980c3080e057c0d680bf02fe11ca019c00d02060dbc01e86d700361af433c85eb000a0fac1f1872b105620dc41c803f0d6a302403183df024a05147d18967140e1d9402e80f9154e15040088c39100200ca01fc103001a00f436b83e306de006c35e867918fe1b243e88205000a007c0bf818b007e01440a5863d0e161dec04d87d3094a3ee48038d9326fe03ec0738aaf03b60c7c098891f0321006e006803d000a0f8c0bd800d0dae17ac1f5836f0e56213403387250f1634a4032807d261a31e45548aa7155a1c2c72d89a713c20f948f688ef0ee24aac3648187027a006c0ac810908ba1ad40ee893480fb0034426836f00ce019436b85eb105601b403e866d2806043c15e840b080a054c225865326860042036c4af01810196006836f0e4a34a438e81030dae19040324067801a21340a380670106500c35a807d261a2aa44dd8e5b28ea1b2402c806d010250bc38586150ef6092474d407d82060224b2a85eb106e20e403c88cb119e10ac03e4079820605ec33f867d018e01e2044c00d0dae2a6c54a8d8b19ae341402c93930d9101e600686b50bd601e203ec00d020605ec35a812900f330240dc4067801a040c0bd86d70bd61c7419c86730e261904032845b107236845a38d8f155a10a42b8847880cb040c2f587130ce61b5c19c8065115e28945208aa7254e1b3c18392ee80cb040c0bd88010e2e03143ee8a3e807b001401e805280ab040c0bd868b0d1a031a029c00d002a081201ec00501c2001400a800d000a00ec35a871d25961c2c03f81430232034c08c8127013900ee07a8023014a0022005c0c30236002c2a040299c5e20dc5548aa71cb627840148770806705ec081845d0cf217941d481b915362a540948f3513b6036c303852f0ca100866c98775154d0016006810302f60f8c1b7872b0086114c00287250f1659d469480210d6a00cc36b801123ea47545548aaf0ffe19fc72d8105018e4aac0dc4033801a001401080530e4a0224021836f07c600cc35e855700f2229c2ed862f26da05cc7dc914d110e0192010c00d0206001439280890dde010c1b7811f004202cc35e81650067040c0bd800d0bc60f8c3c5872b01f234a4021803303ae475468588370dc22a6c54e8a95028a441c6a18a07069a0a4c2f085430972128a019c00d020605ec1f1878b0e5603e469496750d1a031c03386e10dbe06e2010c103001a0f8c3928d2908a6105c38583ad0efa31e44dc89bb106e271c4ea803b1ea90016006804307c60dbc39580330d7a001435a80212c221c2a010c00d02060f8c1b78033000a00f435e80890086019c360808d0f36015432282cd00fe229c33186650a9e58f4055943f00fa0994010408d801a176c3e8808d0cda21b40eb880f066a384a046c7d10bb601fc45386630cca153c83480ab00fa0084a2d8fb90336044a03ec07f039e03643504067820600340bd83e30e563fe48fa91d5155220043ff868d1b16441c062890f069a0d2c449403d8206003435e8043082e1cac37286790bca4ad41a6834b03ae475454d883710721b7479a8da50bc10016006810302f600cc35e80890086114c20b83e306de1cac2f1803d051a00140b39107152a1b8436f89c915524a5476383f32bce04a417f81b8807b003408185e3023e09ec1b7872b06fa05fc364878909de03e43898a190dc201f41a5845500ce00f452e407d801a0dbc395897500fa418a033c00d02f60dbc3c4872b011a35fc22a403382f6040c00680890086114c20b83e306de1cac07985eb0dae4e0c00891f523aa059c1a58aa9154e2004336807f1b16271c01980671c6a1b22079c00d008602241f1855700f21abc03f803280f300342fa86ef06de1b2407986c100f220ac09b8ede81e7040c0bd8453082e3fe48fa91d515522a9c2b788010456362c4e381891cea3702044c00d02f6040c0218453082e0f8c1b7872b0e3a081404487250f1659d469480f30d6a403ca7d81e9078a27544e98b731e5e33fcb28839e81e7040c006872500861c7422980f50f6a34fc8fa91d515521fcc33689bb029e186c3be91e716b605e2044c00d02f6040c13d80430e3a0614229841706de1cac42680f30d6a07a43da8d3f23ea47543208aad155e1fcc2b78801018e3b0c48f899f141e1bf424585b7063e0cb444a808905f21e0c75685c881e70034081817b00861c742cc8453082e0dbc39581950d921e2447f87b51a7e13bc6c791f50c822a9c3f1889b100203cc8be417b801a1c6a081c00d02f501ae1a389e4801b0034035810311521e0c00681a1115905b607b8d6302d9040e45688a9001a040a07ec1d301f9) (ReplayFast.packedGroup 6 0x71404981770052054405340358022040c006800b000a228c38587bf06de00ac021828d2cfa105c99291f515362a5441587b5137627146b083f30d6a0aac028801f02961fc40648c6b0fd604ac25b80e7024604fa017c011020605ec54d8aa91e9a0912015c0110206002c00687f30fea05ac1b740218ec6002e357800d002200bc38e802b00161b2401083e3049a065a017c011001a0f8c00580cc80570044081817b001a0f8c00586c90f1e00ac1c786bd105a010c0eb841708a63b7c345868d15522a9c0628d8b1cb6271c7ec84ef0dbe1b847a3877702aa0bec1f9402b801a00ac021800d0022002c364802107c64d5438e824d01d900ae0818011001a0f8c4168021082e114c76f8aaf123e00ac0ce86b5006a1c9403f811d005d00d661a8010805f001403f808f031e04e2015c011001a0f8c00586c926aa1c72005c00d002200841f1882d00561af400580b10e4a0cac19d8a7514e633fc66b889f020605ec008800d07c620b4848838f250210ac063809680170034081817b002200ac35e800b0dde0f8c416850500421ff40588725113e0cac2f1802f032e19e436b930d10061c345538aab0856278477c86510b1607d2017c00d020605ec008832b0086075c20b84531dbe1a3402a8aab155e25c477c891f03ea121c245808705d500ae00580cf0041002e008800d07c61414010800b005602c444f402b8206003438e86bd005600b67898a95153e335c761803280570044006817b02060f8c1c786bd0e3a20b401087370ff61ed470386411552032c79a8e5b13d2428c577400b8022003438e83e3105a00840588725113e0cac7c0800d0022040c05d86b50e4a1c747038aad155e3b0c48f800b11922aca010c005001a068a00ac011020604ec7cb90e8802300140068704800b00340818015000a1eb400886bd0bc6008433c86d7274a055a010c021000a00b400a4021807600540028809013e00aa00ac00d020605ec017870b002a004435e884d0ef649cc6d88aa7020e1c9a00bc00d0206008435e4015801a0dbc008803b007a1ad4017877b007e1e6c00686c90dde005401a80170e4900fe006803d0d6a00bc3858615007600fc0208015008501060818f730ab900fe01d85db000a1edc3f980571166035c7868695066a037a01ec00d020600ec1b780110d7a00143b1884d0bc600f4017870b0ef620f400a803500861c941d6803f05561fac3f9948323ea4c940dd86df05fe129a01fc103001a010c20b828d0e162bcc1f983211392271c0238aa71a3900d600681030e1600143b1884d002a010c1468417006a1fcca41929523ea4c940dd8a950dbe129c4e282ff07e500d600a8005107a1ee401a80dd01fd00f601d80050172015c0068103000a02e431e85db002a00ac0218fb9021a47d201dc00d00220812019c103001a1af438e86830f6a016c7448d3e802f00340bd810300221af438583b3009202843d185e3109a010c146845f0aba4e144dc89bd072634b466d89f9141a1f7c42e4011801a004400287ad01c6005c01985eb02da1b5c017870b24e62aa46c58e1f28be1ad200bc00d02061c7400880050f5a038c00980170e1600cc75e8aa7115e1fcc0b580a2806700140088013005b067c0754017802200143d680e3166e004c001880901dd004600680170d6a0044017870b00371dec4354011803600540084029801a1dec0148177034900a6081840f024e1274360816910e9006e00680170d6a1c7401792cb0e150046006810302f6005c35a836f0bea010c00d86ef082e114c017870b245a26e44dd8cff138e2aa494a96551a163d5400887ff031208aa00dc103001a1c7402180170d6a00bc472870a802f006c00b8005107a01b200dc00d020605ec00b807306de010c20b845300361c2c14686d7270649cc8ea91f50e5a1cbc5538801138e00b200dc0b3002f040c0068017000a1c740c2801b005219cc363802f0e16390c3f9804f0f6e05c2017c8a3000900a601d801b8206003400b804308a6105c0c2800501aa1ed424e40178106040c006801f000a06540c28017114604843bd840f0f6a053424e4017801a040c0ca871d000a010c20b8017154e33fc66980e4802f003402184531a7e1c72005c00d0f6a1c7464186b4800b00341f18005003600a400586bd002e0034081817b0dde1794426809f0e4a00bc364879710de13bc0e38713144a28a422e845b00de1c9a017c10302f6027c36b86790bca1cdc42687c30bb6124c0c1807500f620ac0c08803261a05242148aa70b8627842b18650802f0034102800b801a00a400280170e4a006c1f188091dce1b243cb86d709de002c017882b016900be1db94030352112c04a400b801a1b5c4048ee70d921c7400592a71056422a014c00d0206006c021802902ca1af2014c00d0086006c00283e310123b9c36484530849006e00d8053000a006c02586ae803705ec081800d000a1cdc1f1884d0086105c229801b0d7a016c04f8725005220ac76f8b47264a2aa4553868b0d1a26ec72d8cff138e170c3be91ab0082226443e402982060034021801b000a202420b805b0d7a0f8c3f489010d5e12dc02086c92a4e28640cc81b10d82017a00dc00d0086114c00283e300363b7c5548aa71cb633fc4e3800d020605ec20b8737109a202404f8ee70e4a1b241f288991a164a548d583f50312))) (q (q (ReplayFast.packedGroup 5 0x641d68211081e006c07f8e2d057a0b1400ec86d00ed006e00588490016001497082c328f203243f88177096e00c409f4019801a002c234877f01fe13f442385cf00390056002800d0016004408180010e4a0cac39a836f002a20ac6908ea5081e217a00ac1150ad63d6c16180268013040c006801100121af41b787f5005a1c72004c00b0022040c006800306de1fd400087251146008c38586b5076600ec3bd83e925960844162871d081e332c3f583ab02c1000e008800b001a040c021836f00021c94229841704160842000c00b001a040c01580010f6605ac0428fdf24b2000c099812f01a203dc90b86bc8007040c006800b0002000c3bd802b00120064006800b0012000400180af02690026005800d020600440008043082e000c38587b3005609ec4669325290647d454d8a95106a20cc0dd89bb19ae2714092808b12ce261402680388003040c00680090056000435e93d9152a335c007c03324e61c2a000c005001a002400780330e1600ac00a80010106006c35a40158016003408186d700661c2c056836f0056064c35a80150e3a01643368e4280330f2c35e400f801a010c004836f005600cc385828d020600440bd9325290647d40ad815d03fe0b4a004c005001a040c1b7802b04f6007c36487a70032002435e879b00661dec007953b004223a2007c00b001a004408180ad06de00cc385802b04f64e3c01e866d0d161a347978077001e1b0424e4029801602644584009801a002c08180190056228c3bd800910563484424953b02ea19b401240098016003400f801911461c2c056802b00121ad4965871d0aae00a401382c30191002607a81a70012042c2008c6a80330014006801f0f4e010c019870b051a00d435e879b00320034081845f06de00ac13d953b189a0086345868d15522a9c7978cff001e233200cc005002200340108833106a1af43d3836f005609ec2f18045005e1cb43978f2f1376362c4628627273e1b8400c4035820600343858043005647d4a4186c102a619942ab87b48067228c005401f8206002c006802b11461c2c3bd8035015a00ec35e80332a7623a43368683155201dc38e8d8b0d821a540388d21003e1ad2019c00b00220034010802b11461dec01a80ad00761af4385836f04f620ac41a8833007a26ec6c5801f017e1ad430a808b020e35840358390803f002c006802b114602b401d86bd0e161efc028801f007e2a5454f8cd71d86364c01986c10c7a01dc2b5886d022a0a24b3f949c807f040c006800b003e01443df802b1e26232c38e866d004e0c741338e7e807b040c0bd801115362aa4763965521223d34048403b8016) (ReplayFast.packedGroup 4 0x14451870b01d24b840ba800f0d92005405b80ff024e38b48fc82bd00390056006810300221c743da8d950d0649aa007c00b000a03a40ba80030f6244c40c1875b09aa132c03d80a901fa0452004c005000600244099259024e1a7c0b140098016001400188a301d24b840ba80250d3a06aa002c011020605ec00680430006000439280330e160a3422f83ad082e0cac134830b15e627544e989d1055626ec67f89c719ae4df48d0928f1eaa34740df81010492054c05e824502fa178435e84910126045a001c00d020600441b780090d92000c00a800d0022040c00280330e16000c007871d00121b241b787f500021cd439286d70b761dec5f68e43093a20ac41a866d0852079c03c80f514c9005635e85e50cf23ce2001c00d0022040c00486c900060dbc000872500320054225801f0d7a4e3c33680290efe006a00fc00d00160044081801508960dbc00087251146155c00dc3ad004e0844207801a80330034008800502060024364836f0fea000439a871d0f82171435e8a791056079c0a0866d04110026006801102f6040c00c86bd00120dbc00080370e4900660bd8011020600340058009001e14141b780010e4a17d41428290801f0034008810306de1fd44578aa7001a003a004c00d0022040c001836f00021c9400480150896)) (q (ReplayFast.packedGroup 2 0x2c6c0888007035a259c1a4815e801f002c0068103002200cc3bd8001075a1c9419580090e1649cc557891f090e103c5568ec31552362c2f586d70006004c09686c901e2387c35a83a70e3a19cc94940098016001400188a30012204c92c8127022a05bca3c840b1a3e1f9413640098016003400486bd0006) (q (ReplayFast.packedGroup 1 0x40c005817b002200141f580030e6e0004392832b00121b5c019870b0ef60eb49398aa7155e33fc4f0891f253e37e400786bd002e19e4848882b1a42) (ReplayFast.packedGroup 0 0x1a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471306 : (runProg 6 (evenMask 217) (s2471306,get4 s2471306 0) p2471306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h43 h44 h58 h59 h61 h63 h64 h117 h122 h123 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471306 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2771,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3663,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1462,Z4137,Z1462,Z1462⟩,(R Z2139 u44 44)⟩,⟨⟨(R u7 Z287 7),Z2899,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z957,Z3833,Z957,Z957⟩,(R u32 Z1598 32),Z2340⟩,⟨⟨Z474,(R (R Z3315 u96 96) u127 127),Z474,Z474⟩,⟨(R u7 Z1127 7),Z3945,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1797 u107 107),Z2462⟩,⟨⟨Z633,Z3500,Z633,Z633⟩,⟨Z1328,Z4028,Z1328,Z1328⟩,(R u70 Z1949 70),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2793,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z858,Z3715,Z858,Z858⟩,⟨Z1491,Z4165,Z1491,Z1491⟩,(R u43 Z2183 43)⟩,⟨⟨Z315,(R u123 (R u121 Z3029 121) 123),Z315,Z315⟩,⟨Z999,Z3879,Z999,Z999⟩,(R u1 Z1659 1),Z2362⟩,⟨⟨Z528,Z3341,Z528,Z528⟩,⟨(R u32 Z1168 32),Z3965,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1829,Z2483⟩,⟨⟨(R u70 Z673 70),Z3547,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1369 u89 89),Z4049,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u71 Z1988 71),Z2662⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u117 Z2836 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z894,Z3759,Z894,Z894⟩,(R Z1528 u96 96),Z2269⟩,⟨⟨(R u1 Z383 1),Z3096,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u117 Z1043 117),Z3905,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1710,Z2382⟩,⟨⟨Z568,Z3390,Z568,Z568⟩,⟨(R u57 Z1225 57),Z3985,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1875 u5 5) u53 53),Z2553⟩,⟨⟨(R u7 Z706 7),Z3579,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,Z4071,Z1390,Z1390⟩,Z2023,Z2684⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2880 u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z926,Z3789,Z926,Z926⟩,(R u63 Z1549 63),Z2317⟩,⟨⟨Z442,(R Z3208 u125 125),Z442,Z442⟩,⟨(R u70 Z1093 70),Z3925,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1744,(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨(R Z602 u5 5),Z3441,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1283,Z4007,Z1283,Z1283⟩,(R u6 Z1914 6),(R Z2593 u122 122)⟩,⟨⟨(R u32 Z749 32),Z3625,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1421,Z4106,Z1421,Z1421⟩,Z2061,(R u117 Z2729 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u117 Z2780 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z809 1),Z3672,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1478 u125 125),Z4143,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u7 Z297 7),Z2905,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z973,Z3840,Z973,Z973⟩,(R (R u32 Z1610 32) u64 64),Z2345⟩,⟨⟨(R u43 Z487 43),Z3320,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u71 Z1139 71),Z3949,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1802,Z2468⟩,⟨⟨(R u6 Z642 6),Z3509,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1339,Z4033,Z1339,Z1339⟩,Z1958,Z2650⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2805,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3721,Z868,Z868⟩,(R u32 Z1496 32),(R (R (R u43 Z2194 43) u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z3883,Z1003,Z1003⟩,(R u65 Z1679 65),Z2367⟩,⟨⟨Z533,Z3359,Z533,Z533⟩,⟨(R u32 Z1178 32),Z3971,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1841,Z2487⟩,⟨⟨(R u70 Z679 70),Z3559,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1378,Z4055,Z1378,Z1378⟩,(R u71 Z1997 71),Z2666⟩⟩,⟨⟨⟨Z161,(R u117 Z2845 117),Z161,Z161⟩,⟨Z898,Z3763,Z898,Z898⟩,(R Z1533 u96 96),Z2276⟩,⟨⟨(R u65 Z396 65),Z3178,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z3909,Z1057,Z1057⟩,Z1721,Z2386⟩,⟨⟨Z575,Z3415,Z575,Z575⟩,⟨(R u57 Z1232 57),Z3991,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u117 Z1881 117),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3593,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1394 32),Z4078,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2034,Z2688⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2885 u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z933,Z3816,Z933,Z933⟩,Z1571,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z451,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z451,Z451⟩,⟨(R u70 Z1100 70),Z3931,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z610,Z3447,Z610,Z610⟩,⟨(R Z1294 u58 58),Z4011,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1921 6),Z2604⟩,⟨⟨(R u32 Z758 32),Z3635,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨(R Z1426 u96 96),Z4111,(R Z1426 u96 96),(R Z1426 u96 96)⟩,(R u57 Z2074 57),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2784 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3691,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u32 Z1482 32),Z4149,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2161⟩,⟨⟨(R u71 Z303 71),Z2909,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z980,Z3866,Z980,Z980⟩,Z1640,Z2353⟩,⟨⟨Z501,Z3325,Z501,Z501⟩,⟨(R u71 Z1148 71),Z3955,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1820 u44 44),Z2472⟩,⟨⟨(R u6 Z650 6),Z3517,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1347 u59 59),Z4039,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1968 7),Z2654⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2813,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3735,Z876,Z876⟩,Z1506,Z2261⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3895,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1695,Z2372⟩,⟨⟨(R Z551 u44 44),Z3376,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1193,Z3975,Z1193,Z1193⟩,Z1847,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z691 7),Z3568,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1382 32),Z4060,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u71 Z2003 71),Z2676⟩⟩,⟨⟨⟨Z187,Z2863,Z187,Z187⟩,⟨Z905,Z3776,Z905,Z905⟩,(R u32 Z1537 32),(R Z2297 u61 61)⟩,⟨⟨Z421,(R (R Z3183 u58 58) u61 61),Z421,Z421⟩,⟨(R u6 Z1069 6),Z3915,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,(R u63 Z2390 63)⟩,⟨⟨Z579,Z3422,Z579,Z579⟩,⟨Z1269,Z3997,Z1269,Z1269⟩,Z1889,Z2579⟩,⟨⟨(R u71 Z727 71),Z3614,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1404,Z4083,Z1404,Z1404⟩,Z2043,Z2692⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2889,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z945,Z3825,Z945,Z945⟩,(R (R Z1584 u96 96) u127 127),Z2331⟩,⟨⟨Z459,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z459,Z459⟩,⟨Z1110,Z3935,Z1110,Z1110⟩,(R u43 Z1757 43),Z2437⟩,⟨⟨Z618,Z3470,Z618,Z618⟩,⟨Z1312,Z4017,Z1312,Z1312⟩,Z1926,(R Z2615 u59 59)⟩,⟨⟨Z778,Z3651,Z778,Z778⟩,⟨Z1449,Z4117,Z1449,Z1449⟩,(R u57 Z2081 57),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u117 Z2788 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3708,Z847,Z847⟩,⟨Z1486,Z4155,Z1486,Z1486⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z311 71),(R u57 Z2927 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z990,Z3875,Z990,Z990⟩,(R u1 Z1650 1),Z2358⟩,⟨⟨(R Z522 u107 107),Z3333,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u71 Z1155 71),Z3961,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1824 u44 44),Z2477⟩,⟨⟨(R u70 Z664 70),Z3524,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u123 Z1357 123),Z4044,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u7 Z1976 7),Z2658⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z2824 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z3746,Z884,Z884⟩,Z1516,Z2265⟩,⟨⟨(R u1 Z376 1),(R u123 Z3086 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z3901,Z1035,Z1035⟩,Z1701,Z2378⟩,⟨⟨Z561,Z3384,Z561,Z561⟩,⟨(R Z1213 u96 96),Z3981,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1851,Z2544⟩,⟨⟨(R u7 Z700 7),Z3574,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u32 Z1386 32),Z4066,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2016,Z2680⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2871,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z916,Z3783,Z916,Z916⟩,(R u63 (R u32 Z1541 32) 63),(R Z2302 u61 61)⟩,⟨⟨Z433,Z3200,Z433,Z433⟩,⟨(R u6 Z1077 6),Z3921,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,(R u43 Z2395 43)⟩,⟨⟨Z593,Z3433,Z593,Z593⟩,⟨Z1274,Z4001,Z1274,Z1274⟩,(R Z1900 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z735,Z3619,Z735,Z735⟩,⟨Z1411,Z4088,Z1411,Z1411⟩,Z2051,Z2696⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2893,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z950,Z3829,Z950,Z950⟩,(R u32 Z1590 32),Z2335⟩,⟨⟨Z468,Z3307,Z468,Z468⟩,⟨(R u7 Z1120 7),Z3941,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1773,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3489,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4023,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1941 70),(R Z2620 u59 59)⟩,⟨⟨(R Z791 u96 96),Z3656,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨(R Z1453 u61 61),Z4132,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2124,Z2766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2776 u53 53),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3665,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1468,Z4138,Z1468,Z1468⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u7 Z294 7),Z2900,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z962,Z3835,Z962,Z962⟩,(R u32 Z1599 32),Z2341⟩,⟨⟨(R u43 Z478 43),Z3317,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u7 Z1129 7),Z3946,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1798 u107 107),Z2464⟩,⟨⟨(R u6 Z635 6),Z3501,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1330,Z4029,Z1330,Z1330⟩,(R u70 Z1950 70),Z2647⟩⟩,⟨⟨⟨Z35,Z2794,Z35,Z35⟩,⟨Z860,Z3716,Z860,Z860⟩,(R u32 Z1492 32),(R u43 Z2185 43)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u123 (R u121 Z3040 121) 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z3880,Z1000,Z1000⟩,Z1661,Z2363⟩,⟨⟨Z529,Z3351,Z529,Z529⟩,⟨Z1170,Z3966,Z1170,Z1170⟩,Z1832,Z2484⟩,⟨⟨(R u70 Z674 70),Z3548,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4051,Z1375,Z1375⟩,(R u71 Z1991 71),Z2663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2838,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z3760,Z895,Z895⟩,(R Z1529 u96 96),(R Z2270 u107 107)⟩,⟨⟨(R u1 Z385 1),Z3097,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1045 117),Z3906,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1715,(R u43 Z2383 43)⟩,⟨⟨Z569,Z3405,Z569,Z569⟩,⟨(R u57 Z1226 57),Z3986,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R Z1876 u5 5) u53 53),Z2554⟩,⟨⟨Z709,Z3581,Z709,Z709⟩,⟨Z1391,Z4073,Z1391,Z1391⟩,Z2025,Z2685⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2881 u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z928,Z3791,Z928,Z928⟩,(R u63 Z1550 63),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z443,(R (R Z3209 u122 122) u125 125),Z443,Z443⟩,⟨(R u70 Z1095 70),Z3926,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1745,Z2410⟩,⟨⟨(R Z604 u5 5),Z3443,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1291 u58 58),Z4008,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1915 6),Z2594⟩,⟨⟨(R u32 Z751 32),Z3627,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R Z1422 u96 96),Z4107,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R u57 (R u43 Z2067 43) 57),(R u117 Z2730 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u117 Z2781 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z811 1),Z3686,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4144,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2154⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2906,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z975,Z3841,Z975,Z975⟩,(R (R u32 Z1611 32) u64 64),Z2346⟩,⟨⟨(R u43 Z490 43),Z3321,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u71 Z1142 71),Z3950,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,Z2469⟩,⟨⟨(R u6 Z644 6),Z3510,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1344 u59 59),Z4034,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1962 7),Z2651⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2806,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3722,Z872,Z872⟩,(R u32 Z1497 32),(R (R (R u43 Z2195 43) u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z3884,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),Z2368⟩,⟨⟨Z538,Z3372,Z538,Z538⟩,⟨(R u32 Z1181 32),Z3972,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1842,(R u57 Z2490 57)⟩,⟨⟨Z682,Z3563,Z682,Z682⟩,⟨Z1379,Z4056,Z1379,Z1379⟩,(R u71 Z1999 71),Z2667⟩⟩,⟨⟨⟨Z162,(R Z2857 u127 127),Z162,Z162⟩,⟨Z900,Z3769,Z900,Z900⟩,Z1534,Z2280⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z3910,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1722,(R u43 Z2387 43)⟩,⟨⟨Z576,Z3417,Z576,Z576⟩,⟨(R u57 Z1234 57),Z3992,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1883,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3596,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1395,Z4079,Z1395,Z1395⟩,Z2035,Z2689⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2886,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z935,Z3817,Z935,Z935⟩,Z1572,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z453,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z453,Z453⟩,⟨(R u70 Z1102 70),Z3932,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u43 Z1751 43),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z612,Z3465,Z612,Z612⟩,⟨(R Z1295 u58 58),Z4012,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1923 6),Z2606⟩,⟨⟨Z761,Z3641,Z761,Z761⟩,⟨Z1428,Z4114,Z1428,Z1428⟩,(R u57 (R u43 Z2076 43) 57),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u117 Z2785 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3692,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u32 Z1483 32),Z4150,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 Z308 71),Z2910,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z985,Z3868,Z985,Z985⟩,(R u1 Z1644 1),Z2354⟩,⟨⟨Z503,Z3327,Z503,Z503⟩,⟨(R u71 Z1150 71),Z3956,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1821 u44 44),Z2473⟩,⟨⟨(R u6 Z651 6),Z3519,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1348 u59 59),Z4040,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1971 7),Z2655⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u63 Z2814 63),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,Z3737,Z878,Z878⟩,Z1512,Z2262⟩,⟨⟨Z368,(R u123 Z3083 123),Z368,Z368⟩,⟨(R (R Z1028 u5 5) u53 53),Z3896,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1696,Z2374⟩,⟨⟨(R Z552 u44 44),Z3378,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1196,Z3976,Z1196,Z1196⟩,Z1848,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z694 7),Z3569,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1383,Z4061,Z1383,Z1383⟩,(R u71 Z2004 71),Z2677⟩⟩,⟨⟨⟨Z188,Z2865,Z188,Z188⟩,⟨Z907,Z3778,Z907,Z907⟩,(R u63 (R u32 Z1538 32) 63),(R Z2299 u61 61)⟩,⟨⟨Z424,(R (R Z3184 u58 58) u64 64),Z424,Z424⟩,⟨(R u6 Z1073 6),Z3916,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1730,(R u63 Z2392 63)⟩,⟨⟨Z580,Z3425,Z580,Z580⟩,⟨Z1270,Z3998,Z1270,Z1270⟩,(R u117 Z1890 117),Z2580⟩,⟨⟨(R u71 Z729 71),Z3615,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1405,Z4084,Z1405,Z1405⟩,Z2045,Z2693⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2890,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z947,Z3826,Z947,Z947⟩,(R (R Z1585 u96 96) u127 127),Z2332⟩,⟨⟨Z460,Z3301,Z460,Z460⟩,⟨(R u7 Z1113 7),Z3936,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u43 Z1760 43),Z2444⟩,⟨⟨Z619,Z3472,Z619,Z619⟩,⟨(R (R Z1317 u89 89) u122 122),Z4018,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1935 70),(R Z2616 u59 59)⟩,⟨⟨(R Z786 u96 96),Z3652,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨(R Z1450 u61 61),Z4119,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2083 57),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2790,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z3710,Z849,Z849⟩,⟨Z1487,Z4156,Z1487,Z1487⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 Z312 71),(R u57 Z2928 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z994,Z3876,Z994,Z994⟩,(R u1 Z1653 1),Z2359⟩,⟨⟨(R Z525 u107 107),Z3335,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u71 Z1156 71),Z3962,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1825 u44 44),Z2480⟩,⟨⟨(R u70 Z667 70),Z3540,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u123 Z1358 123),Z4045,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u7 Z1977 7),Z2659⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2829 u53 53),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z886,Z3749,Z886,Z886⟩,Z1517,Z2266⟩,⟨⟨(R u1 Z377 1),(R u123 Z3087 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1037 117),Z3902,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1704,Z2379⟩,⟨⟨Z564,Z3385,Z564,Z564⟩,⟨(R Z1214 u96 96),Z3982,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1852,Z2545⟩,⟨⟨(R u7 Z701 7),Z3575,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1387 32),Z4068,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2017,Z2681⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2872,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z919,Z3784,Z919,Z919⟩,(R u63 (R u32 Z1543 32) 63),Z2304⟩,⟨⟨Z434,(R (R Z3205 u122 122) u125 125),Z434,Z434⟩,⟨(R u70 Z1086 70),Z3922,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1741,(R u63 Z2396 63)⟩,⟨⟨Z596,Z3434,Z596,Z596⟩,⟨Z1275,Z4002,Z1275,Z1275⟩,Z1905,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z739,Z3620,Z739,Z739⟩,⟨Z1415,Z4102,Z1415,Z1415⟩,Z2054,Z2697⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2894,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z951,Z3830,Z951,Z951⟩,(R u32 Z1592 32),Z2336⟩,⟨⟨Z469,(R (R Z3312 u96 96) u127 127),Z469,Z469⟩,⟨(R u7 Z1122 7),Z3942,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1775,(R Z2459 u64 64)⟩,⟨⟨(R Z628 u69 69),Z3491,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4024,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),(R u123 Z2625 123)⟩,⟨⟨Z792,Z3658,Z792,Z792⟩,⟨(R Z1454 u61 61),Z4133,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2126,Z2767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z2777 u53 53),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z806 1),Z3666,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4140,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u7 Z295 7),Z2902,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z964,Z3837,Z964,Z964⟩,(R u32 Z1601 32),Z2342⟩,⟨⟨(R u43 Z481 43),Z3318,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u7 Z1130 7),Z3947,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,Z2466⟩,⟨⟨(R u6 Z638 6),Z3505,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1333,Z4030,Z1333,Z1333⟩,(R u70 Z1951 70),Z2648⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2796,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z863,Z3718,Z863,Z863⟩,(R u32 Z1493 32),(R (R (R u43 Z2191 43) u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R u123 (R Z3050 u107 107) 123) u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z3881,Z1001,Z1001⟩,(R u65 Z1670 65),Z2365⟩,⟨⟨Z530,Z3352,Z530,Z530⟩,⟨(R u32 Z1172 32),Z3967,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1837,Z2485⟩,⟨⟨(R u70 Z676 70),Z3550,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1376 32),Z4052,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u71 Z1993 71),Z2664⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,Z3761,Z896,Z896⟩,(R Z1530 u96 96),(R Z2273 u107 107)⟩,⟨⟨(R u1 Z386 1),(R Z3104 u122 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u117 Z1048 117),Z3907,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1716,Z2384⟩,⟨⟨Z570,Z3412,Z570,Z570⟩,⟨(R u57 Z1229 57),Z3987,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1879,Z2560⟩,⟨⟨(R u71 Z714 71),Z3589,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u32 Z1392 32),Z4074,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2028,Z2686⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2883 u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z929,Z3792,Z929,Z929⟩,(R u63 Z1552 63),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z448,(R u63 Z3231 63),Z448,Z448⟩,⟨(R u70 Z1097 70),Z3927,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,Z2412⟩,⟨⟨Z607,Z3445,Z607,Z607⟩,⟨(R Z1292 u58 58),Z4009,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1918 6),Z2600⟩,⟨⟨Z752,Z3632,Z752,Z752⟩,⟨(R Z1423 u96 96),Z4109,(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R u57 Z2070 57),(R u117 Z2736 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u117 Z2782 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z3689,Z814,Z814⟩,⟨(R (R Z1480 u89 89) u125 125),Z4145,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2156⟩,⟨⟨(R u71 Z301 71),Z2907,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z976,Z3854,Z976,Z976⟩,(R (R u32 Z1612 32) u64 64),Z2348⟩,⟨⟨(R u43 Z493 43),Z3323,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u71 Z1144 71),Z3951,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1805,Z2470⟩,⟨⟨(R u6 Z647 6),Z3512,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1345 u59 59),Z4036,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1965 7),Z2652⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z2811 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3724,Z873,Z873⟩,Z1499,(R (R u43 Z2196 43) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1006,Z3885,Z1006,Z1006⟩,Z1693,Z2369⟩,⟨⟨(R Z549 u44 44),Z3373,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1186,Z3973,Z1186,Z1186⟩,Z1843,(R u57 Z2496 57)⟩,⟨⟨Z686,Z3564,Z686,Z686⟩,⟨(R u32 Z1380 32),Z4057,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u71 Z2000 71),Z2674⟩⟩,⟨⟨⟨Z163,Z2859,Z163,Z163⟩,⟨Z902,Z3773,Z902,Z902⟩,(R u32 Z1535 32),Z2283⟩,⟨⟨(R u65 Z405 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z3911,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1724,(R u63 (R u43 Z2388 43) 63)⟩,⟨⟨Z577,Z3418,Z577,Z577⟩,⟨(R u57 Z1235 57),Z3993,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u117 Z1884 117),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3602,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1399,Z4081,Z1399,Z1399⟩,Z2038,Z2690⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2887,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z3823,Z937,Z937⟩,(R (R Z1582 u96 96) u127 127),Z2329⟩,⟨⟨Z454,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z454,Z454⟩,⟨(R u70 Z1103 70),Z3933,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z613,Z3467,Z613,Z613⟩,⟨Z1306,Z4015,Z1306,Z1306⟩,(R u6 Z1924 6),Z2607⟩,⟨⟨Z769,Z3642,Z769,Z769⟩,⟨Z1429,Z4115,Z1429,Z1429⟩,(R u57 (R u43 Z2078 43) 57),(R (R u117 Z2750 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z2786 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3696,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R u32 Z1484 32),Z4151,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R Z2165 u105 105)⟩,⟨⟨(R u71 Z309 71),Z2911,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z3873,Z986,Z986⟩,(R u1 Z1647 1),Z2356⟩,⟨⟨Z506,Z3328,Z506,Z506⟩,⟨(R u71 Z1152 71),Z3957,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1822,Z2475⟩,⟨⟨(R u6 Z653 6),Z3521,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1354,Z4041,Z1354,Z1354⟩,(R u7 Z1973 7),Z2656⟩⟩,⟨⟨⟨Z88,(R u63 Z2815 63),Z88,Z88⟩,⟨Z880,Z3739,Z880,Z880⟩,Z1513,Z2263⟩,⟨⟨(R u1 Z370 1),(R u123 Z3084 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z3897,Z1032,Z1032⟩,Z1698,Z2376⟩,⟨⟨(R Z553 u44 44),Z3380,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1202,Z3979,Z1202,Z1202⟩,Z1849,(R Z2511 u53 53)⟩,⟨⟨(R u7 Z695 7),Z3570,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1384,Z4063,Z1384,Z1384⟩,Z2005,Z2678⟩⟩,⟨⟨⟨Z189,Z2866,Z189,Z189⟩,⟨Z909,Z3780,Z909,Z909⟩,(R u32 Z1539 32),(R Z2300 u61 61)⟩,⟨⟨Z425,Z3198,Z425,Z425⟩,⟨(R u6 Z1074 6),Z3917,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,(R u43 Z2393 43)⟩,⟨⟨Z584,Z3427,Z584,Z584⟩,⟨Z1271,Z3999,Z1271,Z1271⟩,(R u117 Z1892 117),Z2583⟩,⟨⟨(R u71 Z730 71),Z3616,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1409,Z4086,Z1409,Z1409⟩,Z2048,Z2694⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2891,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z948,Z3827,Z948,Z948⟩,(R u32 Z1588 32),Z2333⟩,⟨⟨Z463,Z3302,Z463,Z463⟩,⟨(R u7 Z1116 7),Z3939,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u43 Z1763 43),Z2450⟩,⟨⟨Z622,Z3486,Z622,Z622⟩,⟨(R (R Z1318 u89 89) u122 122),Z4020,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1938 70),(R Z2618 u59 59)⟩,⟨⟨(R Z789 u96 96),Z3653,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨(R Z1451 u61 61),Z4120,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2117,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2791,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3712,Z854,Z854⟩,⟨Z1488,Z4162,Z1488,Z1488⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z313 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z3877,Z995,Z995⟩,(R u1 Z1655 1),Z2360⟩,⟨⟨(R Z526 u107 107),Z3337,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1158,Z3963,Z1158,Z1158⟩,Z1826,Z2481⟩,⟨⟨(R u70 Z668 70),Z3545,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u123 Z1366 123),Z4046,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u7 Z1978 7),Z2660⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u117 Z2833 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z889,Z3756,Z889,Z889⟩,Z1525,Z2267⟩,⟨⟨(R u1 Z379 1),(R u123 Z3088 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1039 117),Z3903,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1705,Z2380⟩,⟨⟨Z565,Z3386,Z565,Z565⟩,⟨(R u57 Z1220 57),Z3983,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1853,Z2547⟩,⟨⟨(R u7 Z703 7),Z3577,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u32 Z1388 32),Z4069,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2019,Z2682⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2875,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z3786,Z921,Z921⟩,(R u63 (R u32 Z1544 32) 63),Z2306⟩,⟨⟨Z437,(R (R Z3206 u122 122) u125 125),Z437,Z437⟩,⟨(R u70 Z1089 70),Z3923,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1742,(R u63 Z2398 63)⟩,⟨⟨Z599,Z3437,Z599,Z599⟩,⟨Z1277,Z4003,Z1277,Z1277⟩,(R u6 Z1909 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u32 Z745 32),Z3621,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1416,Z4104,Z1416,Z1416⟩,Z2059,Z2698⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2896,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z952,Z3831,Z952,Z952⟩,(R u32 Z1593 32),Z2337⟩,⟨⟨Z472,(R (R Z3313 u96 96) u127 127),Z472,Z472⟩,⟨(R u7 Z1124 7),Z3943,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1778,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z630 u69 69),Z3495,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1322,Z4025,Z1322,Z1322⟩,(R u70 Z1946 70),(R u123 Z2637 123)⟩,⟨⟨(R u1 Z795 1),Z3660,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1456,Z4134,Z1456,Z1456⟩,Z2135,Z2768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2778 u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z3670,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4141,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2142 u58 58)⟩,⟨⟨(R u7 Z296 7),Z2903,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z972,Z3839,Z972,Z972⟩,(R (R u32 Z1609 32) u64 64),Z2343⟩,⟨⟨(R u43 Z484 43),Z3319,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨Z1132,Z3948,Z1132,Z1132⟩,Z1800,Z2467⟩,⟨⟨(R u6 Z641 6),Z3508,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1336,Z4032,Z1336,Z1336⟩,Z1952,Z2649⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2797,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z866,Z3719,Z866,Z866⟩,(R u32 Z1494 32),(R (R (R u43 Z2193 43) u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3052,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z3882,Z1002,Z1002⟩,(R u65 Z1673 65),Z2366⟩,⟨⟨Z532,Z3353,Z532,Z532⟩,⟨(R u32 Z1174 32),Z3968,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1839,Z2486⟩,⟨⟨(R u70 Z677 70),Z3557,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1377,Z4054,Z1377,Z1377⟩,(R u71 Z1994 71),Z2665⟩⟩,⟨⟨⟨Z141,(R u117 Z2844 117),Z141,Z141⟩,⟨Z897,Z3762,Z897,Z897⟩,(R Z1531 u96 96),(R Z2274 u107 107)⟩,⟨⟨Z391,Z3158,Z391,Z391⟩,⟨(R Z1051 u69 69),Z3908,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1720,(R u63 Z2385 63)⟩,⟨⟨Z574,Z3413,Z574,Z574⟩,⟨(R u57 Z1231 57),Z3988,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1880,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3591,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1393 32),Z4075,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2033,Z2687⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2884 u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z931,Z3811,Z931,Z931⟩,(R u63 Z1553 63),(R Z2326 u125 125)⟩,⟨⟨Z450,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z450,Z450⟩,⟨(R u70 Z1099 70),Z3928,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u43 Z1748 43),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z609,Z3446,Z609,Z609⟩,⟨(R Z1293 u58 58),Z4010,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1920 6),Z2601⟩,⟨⟨(R u32 Z755 32),Z3633,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨(R Z1424 u96 96),Z4110,(R Z1424 u96 96),(R Z1424 u96 96)⟩,(R u57 Z2072 57),(R u117 Z2742 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u117 Z2783 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3690,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,Z4147,Z1481,Z1481⟩,Z2158⟩,⟨⟨(R u71 Z302 71),Z2908,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z977,Z3861,Z977,Z977⟩,(R (R u32 Z1613 32) u64 64),Z2351⟩,⟨⟨Z495,Z3324,Z495,Z495⟩,⟨(R u71 Z1146 71),Z3952,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1811,Z2471⟩,⟨⟨(R u6 Z648 6),Z3515,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1346 u59 59),Z4037,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1967 7),Z2653⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2812,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z3733,Z875,Z875⟩,Z1500,Z2260⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1015,Z3886,Z1015,Z1015⟩,Z1694,Z2371⟩,⟨⟨(R Z550 u44 44),Z3375,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1190,Z3974,Z1190,Z1190⟩,Z1846,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z688 7),Z3566,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1381 32),Z4059,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u71 Z2002 71),Z2675⟩⟩,⟨⟨⟨Z164,Z2862,Z164,Z164⟩,⟨Z903,Z3775,Z903,Z903⟩,(R u32 Z1536 32),Z2289⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1067 6),Z3912,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,(R u43 Z2389 43)⟩,⟨⟨Z578,Z3420,Z578,Z578⟩,⟨Z1237,Z3994,Z1237,Z1237⟩,(R u117 Z1886 117),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3613,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1403,Z4082,Z1403,Z1403⟩,Z2042,Z2691⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2888,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z939,Z3824,Z939,Z939⟩,(R (R Z1583 u96 96) u127 127),Z2330⟩,⟨⟨Z457,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z457,Z457⟩,⟨Z1105,Z3934,Z1105,Z1105⟩,(R u43 Z1754 43),Z2435⟩,⟨⟨Z616,Z3469,Z616,Z616⟩,⟨Z1307,Z4016,Z1307,Z1307⟩,(R u6 Z1925 6),Z2610⟩,⟨⟨Z772,Z3645,Z772,Z772⟩,⟨Z1440,Z4116,Z1440,Z1440⟩,(R u57 (R u43 Z2080 43) 57),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2787 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3707,Z845,Z845⟩,⟨(R u32 Z1485 32),Z4154,(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 Z310 71),(R u57 Z2926 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z988,Z3874,Z988,Z988⟩,(R u1 Z1649 1),Z2357⟩,⟨⟨Z512,Z3331,Z512,Z512⟩,⟨(R u71 Z1153 71),Z3958,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1823 u44 44),Z2476⟩,⟨⟨(R u70 Z661 70),Z3522,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u123 Z1355 123),Z4042,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u7 Z1974 7),Z2657⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 Z2823 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z3743,Z882,Z882⟩,Z1514,Z2264⟩,⟨⟨(R u1 Z373 1),(R u123 Z3085 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1034 117),Z3900,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1699,Z2377⟩,⟨⟨Z554,Z3382,Z554,Z554⟩,⟨(R Z1210 u96 96),Z3980,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1850,Z2541⟩,⟨⟨(R u7 Z697 7),Z3572,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1385,Z4065,Z1385,Z1385⟩,Z2011,Z2679⟩⟩,⟨⟨⟨Z190,Z2869,Z190,Z190⟩,⟨Z913,Z3782,Z913,Z913⟩,(R u32 Z1540 32),(R Z2301 u61 61)⟩,⟨⟨Z431,Z3199,Z431,Z431⟩,⟨(R u6 Z1076 6),Z3918,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨Z590,Z3432,Z590,Z590⟩,⟨Z1272,Z4000,Z1272,Z1272⟩,(R u117 Z1895 117),Z2586⟩,⟨⟨(R u71 Z732 71),Z3617,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1410,Z4087,Z1410,Z1410⟩,Z2049,Z2695⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2892,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z949,Z3828,Z949,Z949⟩,(R u32 Z1589 32),Z2334⟩,⟨⟨Z466,Z3304,Z466,Z466⟩,⟨(R u7 Z1118 7),Z3940,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1769,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z625,Z3488,Z625,Z625⟩,⟨(R (R Z1319 u89 89) u122 122),Z4021,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1940 70),(R Z2619 u59 59)⟩,⟨⟨(R Z790 u96 96),Z3654,(R Z790 u96 96),(R Z790 u96 96)⟩,⟨(R Z1452 u61 61),Z4121,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2122,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z856,Z3713,Z856,Z856⟩,⟨Z1490,Z4163,Z1490,Z1490⟩,(R u43 Z2181 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 (R u121 Z3027 121) 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z3878,Z998,Z998⟩,(R u1 Z1656 1),Z2361⟩,⟨⟨Z527,Z3339,Z527,Z527⟩,⟨Z1163,Z3964,Z1163,Z1163⟩,Z1828,Z2482⟩,⟨⟨(R u70 Z670 70),Z3546,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u123 Z1367 123),Z4048,(R u123 Z1367 123),(R u123 Z1367 123)⟩,Z1979,Z2661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u117 Z2835 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z3758,Z892,Z892⟩,Z1526,Z2268⟩,⟨⟨(R u1 Z382 1),Z3095,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,Z3904,Z1041,Z1041⟩,Z1707,Z2381⟩,⟨⟨Z567,Z3388,Z567,Z567⟩,⟨(R u57 Z1223 57),Z3984,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1857,Z2548⟩,⟨⟨(R u7 Z704 7),Z3578,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,Z4070,Z1389,Z1389⟩,Z2022,Z2683⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2878,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z925,Z3787,Z925,Z925⟩,(R u63 Z1547 63),Z2311⟩,⟨⟨Z440,(R (R Z3207 u122 122) u125 125),Z440,Z440⟩,⟨(R u70 Z1091 70),Z3924,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1743,(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨(R Z601 u5 5),Z3439,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1280,Z4004,Z1280,Z1280⟩,(R u6 Z1912 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z746,Z3623,Z746,Z746⟩,⟨Z1417,Z4105,Z1417,Z1417⟩,Z2060,Z2699⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2897,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z953,Z3832,Z953,Z953⟩,(R u32 Z1595 32),Z2339⟩,⟨⟨Z473,(R (R Z3314 u96 96) u127 127),Z473,Z473⟩,⟨(R u7 Z1126 7),Z3944,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1794 u107 107),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3498,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1324,Z4026,Z1324,Z1324⟩,(R u70 Z1947 70),Z2639⟩,⟨⟨(R u1 Z798 1),Z3661,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1457,Z4136,Z1457,Z1457⟩,(R (R Z2138 u44 44) u58 58),Z2770⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471306 ok2471306)
